import Ockhamist.RaySemantics

/-! Transport back to the *fixed* source. The receiver and the initial
    type may be computed afresh in any exact stage, not just the first. -/
namespace Ockhamist.Rays
open Canonical Temporal Construction Cut Foundation
universe u
variable {M : Model.{u}}

variable {K : Family M}

namespace Stage
variable (S : Stage K) (sat : DomainSaturated M)

theorem same {p q : Occ S.model} (e : SameType p q) :
    DomainSaturated M → SameType (S.read p) (S.read q) :=
  fun s a => (S.truth s a p).symm.trans ((e a).trans (S.truth s a q))

include sat

theorem flow (p q : Occ S.model) : Flow p q ↔ Flow (S.read p) (S.read q) :=
  ⟨fun h a ha => (S.truth sat (.future a) p).1 (h a ((S.truth sat a q).2 ha)),
   fun h a ha => (S.truth sat (.future a) p).2 (h a ((S.truth sat a q).1 ha))⟩

theorem index (p q : Occ S.model) : idx p=idx q ↔ idx (S.read p)=idx (S.read q) := by
  have e (p : Occ S.model) : (idx p).val = (idx (S.read p)).val :=
    funext fun a => propext (S.truth sat (.anyTime a) p)
  constructor <;> intro h <;> apply Subtype.ext
  · rw [← e,← e,h]
  · rw [e,e,h]

theorem settled (a : Form) : Settled S.model a ↔ Settled M a := by
  constructor
  · intro h p q pq
    obtain ⟨x,ex⟩ := S.surj p
    obtain ⟨y,yx,ey⟩ := S.current_lift x.x q (pq.symm.trans ((congrArg Occ.x ex.symm).trans (S.here x)))
    rw [← ex,← ey,← S.truth sat,← S.truth sat]
    exact h yx.symm
  · intro h p q pq
    rw [S.truth sat,S.truth sat]
    exact h ((S.here p).trans ((congrArg (fun x : S.tree.Moment => x.val.y) pq).trans (S.here q).symm))

theorem before (p q : Occ S.model) : Before p.x q.x ↔ Before (S.read p).x (S.read q).x := by
  rw [before_tests (S.saturated sat), before_tests sat]
  exact ⟨fun h f sf hf => (S.truth sat _ q).1 (h f ((S.settled sat f).2 sf) ((S.truth sat _ p).2 hf)),
    fun h f sf hf => (S.truth sat _ q).2 (h f ((S.settled sat f).1 sf) ((S.truth sat _ p).1 hf))⟩

theorem order (x y : S.tree.Moment) :
    Sub (node (M:=S.model) x) (node y) ↔ Sub x.val.d y.val.d := by
  obtain ⟨g,a,hx⟩ := S.model.covering x
  obtain ⟨f,b,hy⟩ := S.model.covering y
  let p : Occ S.model := ⟨x,g,a,hx⟩
  let q : Occ S.model := ⟨y,f,b,hy⟩
  change Sub (node p.x) (node q.x) ↔ Sub (node p.x.val.y) (node q.x.val.y)
  rw [← S.here p,← S.here q, sub_up (S.saturated sat),sub_up sat]
  exact ⟨fun h f sf hf => (S.truth sat ((backward M).test f) q).1
      (h f ((S.settled sat f).2 sf) ((S.truth sat _ p).2 hf)),
    fun h f sf hf => (S.truth sat ((backward M).test f) q).2
      (h f ((S.settled sat f).1 sf) ((S.truth sat _ p).1 hf))⟩

theorem eqrank (x y : S.tree.Moment) :
    node (M:=S.model) x=node y ↔ x.val.d = y.val.d := by
  constructor <;> intro h
  · exact sub_eq ((S.order sat x y).1 (by rw [h]; exact le_refl _))
      ((S.order sat y x).1 (by rw [h]; exact le_refl _))
  · exact sub_eq ((S.order sat x y).2 (by rw [h]; exact le_refl _))
      ((S.order sat y x).2 (by rw [h]; exact le_refl _))

theorem ltRank (x y : S.tree.Moment) :
    Strict (node (M:=S.model) x) (node y) ↔ Strict x.val.d y.val.d :=
  and_congr (S.order sat x y) (not_congr (S.order sat y x))

omit sat in
theorem read_node (p : Occ S.model) : node (S.read p).x=p.x.val.d := congrArg node (S.here p)

omit sat

def trace (h : S.tree.Hist) (x : Point M) := ∃ hx : Active K x, h.val ⟨x,hx⟩

theorem trace_here {h : S.tree.Hist} {x} (hx : h.val x) : S.trace h x.val := ⟨x.property,hx⟩

theorem trace_ordered (h : S.tree.Hist) : Ordered (S.trace h) := by
  constructor
  · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact (h.property.1 ha hb).imp_left (congrArg Subtype.val)
  · rintro x y xy ⟨b,hb⟩
    exact ⟨b.down xy,ancestor_mem h (y:=⟨y,b⟩) xy hb⟩
  · rintro x ⟨⟨r,_,hx⟩,_⟩ t tx
    exact r.ord.closed hx tx
  · rintro x y ⟨⟨r,_,hy⟩,_⟩ xy e lt q eq
    exact r.ord.renew hy xy e lt q eq

theorem not_above (h : S.tree.Hist) (z : Point M) (later : ∀ x, S.trace h x → Lt x z) :
    ¬ Active K z := by
  intro hz
  let y : S.tree.Moment := ⟨z,hz⟩
  have ext : S.tree.Chain (fun t => h.val t ∨ t=y) := by
    rintro a b (ha|rfl) (hb|rfl)
    · exact h.property.1 ha hb
    · exact .inr (.inl (later _ (S.trace_here ha)))
    · exact .inr (.inr (later _ (S.trace_here hb)))
    · exact .inl rfl
  have hy := h.property.2 _ ext (fun _ hx => .inl hx) y (.inr rfl)
  exact Lt.irrefl _ (later _ (S.trace_here hy))

theorem not_sub (h : S.tree.Hist) (bad : ¬S.model.allowed h) (r : Ray M) (kr : K r) :
    ¬Inc (S.trace h) r.path ∧ ¬Inc r.path (S.trace h) := by
  have no : S.hist r kr ≠ h := fun eq => bad ⟨r,kr,eq⟩
  constructor
  · intro i
    exact no (Attachment.hist_eq_of_sub (show ∀ x, h.val x → (S.hist r kr).val x from
      fun _ hx => i _ (S.trace_here hx))).symm
  · intro i
    exact no (Attachment.hist_eq_of_sub (fun _ hx => (i _ hx).choose_spec))

end Stage

/-- The cofinal condition quantifies over all source colours beyond every
    point. An occurrence in the receiver is required explicitly. -/
structure CofinalAt (b : Line M) (D : Node M) : Prop where
  hit : ∃ x, b x ∧ x.d=D
  often : ∀ x, b x → ∀ q : Occ M, node q.x=D → ∃ z, b z ∧ Lt x z ∧ ColourEq z.y q.x

structure Prefix (b : Line M) (D : Node M) (i : TimeIndex M) where
  lab : ∀ x, b x → Occ M
  here : ∀ x hx, (lab x hx).x=x.y
  index : ∀ x hx, idx (lab x hx)=i
  forward : ∀ x hx y hy, Lt x y → Flow (lab x hx) (lab y hy)
  past : ∀ x hx q, Flow q (lab x hx) → ∃ z, ∃ hz : b z, Lt z x ∧ SameType (lab z hz) q
  low : ∀ q, idx q=i → Strict (node q.x) D → ∃ z, ∃ hz : b z, SameType (lab z hz) q
  future : ∀ x hx q, Flow (lab x hx) q → Strict (node q.x) D →
    ∃ z, ∃ hz : b z, Lt x z ∧ SameType (lab z hz) q
  across : ∀ x hx q, idx q=i → Sub D (node q.x) → Flow (lab x hx) q

/-- If renewal does not hold cofinally, the natural copy levels at the
    highest node are bounded. No cardinal regularity is needed. -/
theorem level_room {b : Line M} {D : Node M} (ord : Ordered b)
    (up : ∀ x, b x → Sub x.d D) (bad : ¬CofinalAt b D) :
    ∃ k : Nat, ∀ x, b x → x.d=D → x.i<k := by
  classical
  apply Classical.byContradiction; intro no
  have higher (k : Nat) : ∃ y, b y ∧ y.d=D ∧ k≤y.i := by
    apply Classical.byContradiction; intro none
    exact no ⟨k,fun x hx e => Nat.lt_of_not_ge (fun ge => none ⟨x,hx,e,ge⟩)⟩
  obtain ⟨x,hx,xd,_⟩ := higher 0
  refine bad ⟨⟨x,hx,xd⟩,?_⟩
  intro a ha q qd
  have next (v : Point M) (hv : b v) : ∃ y, b y ∧ y.d=D ∧ Lt v y ∧ v.i<y.i := by
    obtain ⟨y,hy,yd,g⟩ := higher (v.i+1)
    refine ⟨y,hy,yd,?_,g⟩
    rcases ord.chain hv hy with rfl|vy|yv
    · exact (Nat.not_succ_le_self _ g).elim
    · exact vy
    · have eq := sub_eq yv.1.mono (show Sub v.d y.d by rw [yd]; exact up _ hv)
      rcases yv.same eq with lt|⟨e,_⟩
      · exact (Nat.lt_asymm g lt).elim
      · exact (Nat.ne_of_lt g e.symm).elim
  obtain ⟨v,hv,vd,av,_⟩ := next a ha
  obtain ⟨y,hy,yd,vy,ge⟩ := next v hv
  obtain ⟨z,vz,zy,col⟩ := ord.renew hy vy (vd.trans yd.symm) ge q (qd.trans yd.symm)
  exact ⟨z,ord.down zy hy,av.trans vz,col⟩

end Ockhamist.Rays
