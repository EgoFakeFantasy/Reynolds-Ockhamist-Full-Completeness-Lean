import Ockhamist.StrongConsequences

/-! A common, set-sized universe for exact bundled extensions.
    At each condensation node the natural number distinguishes copies.
    A point records its tag and the tags of its strict predecessors. -/
namespace Ockhamist.Rays
open Canonical Temporal Construction Cut Foundation
universe u
variable {M : Model.{u}}

abbrev Tag (M : Model) := Nat × M.tree.Moment

def rank (t : Tag M) := node (M:=M) t.2

theorem sub_eq {a b : Node M} (h : Sub a b) (k : Sub b a) : a = b :=
  Subtype.ext (funext fun x => propext ⟨h x, k x⟩)

def Prior (s t : Tag M) :=
  Strict (rank s) (rank t) ∨
  rank s = rank t ∧ (s.1 < t.1 ∨ s.1 = t.1 ∧ M.tree.lt s.2 t.2)

namespace Prior
variable {s t v : Tag M}

theorem mono (h : Prior s t) : Sub (rank s) (rank t) := by
  rcases h with h|⟨e,_⟩
  · exact h.1
  · exact e ▸ le_refl _

theorem irrefl (s : Tag M) : ¬Prior s s := by
  rintro (h|⟨_,(h|⟨_,h⟩)⟩)
  · exact h.2 h.1
  · exact Nat.lt_irrefl _ h
  · exact M.tree.irrefl _ h

theorem trans (h : Prior s t) (i : Prior t v) : Prior s v := by
  have a := h.mono
  rcases h with h|⟨e,h⟩
  · exact .inl (lt_le h i.mono)
  rcases i with i|⟨d,i⟩
  · exact .inl (le_lt a i)
  refine .inr ⟨e.trans d,?_⟩
  rcases h with h|⟨f,h⟩ <;> rcases i with i|⟨g,i⟩
  · exact .inl (Nat.lt_trans h i)
  · exact .inl (g ▸ h)
  · exact .inl (f.symm ▸ i)
  · exact .inr ⟨f.trans g,M.tree.trans h i⟩

theorem time (sat : DomainSaturated M) {x y : M.tree.Moment} (k : Nat) (h : M.tree.lt x y) :
    Prior (M:=M) (k,x) (k,y) := by
  have le := time_sub (M:=M) sat h
  by_cases back : Sub (node (M:=M) y) (node x)
  · exact .inr ⟨sub_eq le back,.inr ⟨rfl,h⟩⟩
  · exact .inl ⟨le,back⟩

end Prior

structure Point (M : Model.{u}) where
  tag : Tag M
  past : Tag M → Prop

abbrev Point.i (x : Point M) := x.tag.1
abbrev Point.y (x : Point M) := x.tag.2
abbrev Point.d (x : Point M) := rank x.tag

def Lt (x y : Point M) :=
  Prior x.tag y.tag ∧ y.past x.tag ∧ ∀ t, x.past t ↔ y.past t ∧ Prior t x.tag

namespace Lt
variable {x y z : Point M}

theorem irrefl (x : Point M) : ¬Lt x x := fun h => Prior.irrefl _ h.1

theorem trans (xy : Lt x y) (yz : Lt y z) : Lt x z := by
  refine ⟨xy.1.trans yz.1, ((yz.2.2 _).1 xy.2.1).1, fun t => ?_⟩
  rw [xy.2.2, yz.2.2]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans xy.1⟩,h.2⟩⟩

theorem unique (xz : Lt x z) (yz : Lt y z) (eq : x.tag = y.tag) : x = y := by
  have ep : x.past = y.past := funext fun t => propext
    ((xz.2.2 t).trans (by rw [eq]; exact (yz.2.2 t).symm))
  cases x; cases y; cases eq; cases ep; rfl

theorem same (h : Lt x y) (e : x.d = y.d) :
    x.i < y.i ∨ x.i = y.i ∧ M.tree.lt x.y y.y := by
  rcases h.1 with v|v
  · exact (v.2 (show Sub y.d x.d by rw [e]; exact le_refl _)).elim
  · exact v.2

end Lt

abbrev Line (M : Model) := Point M → Prop

/-- The last field records renewal between different copies of the same node. -/
structure Ordered (b : Line M) : Prop where
  chain : ∀ {x y}, b x → b y → x=y ∨ Lt x y ∨ Lt y x
  down : ∀ {x y}, Lt x y → b y → b x
  closed : ∀ {x}, b x → ∀ {t}, x.past t → ∃ p, Lt p x ∧ p.tag=t
  renew : ∀ {x y}, b y → Lt x y → x.d=y.d → x.i<y.i →
    ∀ q : Occ M, node q.x = y.d → ∃ z, Lt x z ∧ Lt z y ∧ ColourEq z.y q.x

structure Ray (M : Model.{u}) where
  path : Line M
  ord : Ordered path
  lab : ∀ x, path x → Occ M
  here : ∀ x h, (lab x h).x = x.y
  forward : ∀ {x y} (hx : path x) (hy : path y), Lt x y → Flow (lab x hx) (lab y hy)
  past : ∀ x h q, Flow q (lab x h) →
    ∃ z, ∃ hz : path z, Lt z x ∧ SameType (lab z hz) q
  future : ∀ x h q, Flow (lab x h) q →
    ∃ z, ∃ hz : path z, Lt x z ∧ SameType (lab z hz) q

abbrev Family (M : Model) := Ray M → Prop
def Active (K : Family M) (x : Point M) := ∃ r, K r ∧ r.path x
def Present (K : Family M) (x : Point M) (p : Occ M) :=
  ∃ r, K r ∧ ∃ h : r.path x, r.lab x h = p

structure Stage (K : Family M) : Prop where
  onto : ∀ y : M.tree.Moment, ∃ x, Active K x ∧ x.y=y
  linked : ∀ x y, Active K x → Active K y →
    ∃ z, Active K z ∧ (z=x ∨ Lt z x) ∧ (z=y ∨ Lt z y)
  anti : ∀ r s, K r → K s → Inc r.path s.path → r=s
  current : ∀ x, Active K x → ∀ q, q.x=x.y → Present K x q

variable {K L : Family M}

theorem Active.down {x y : Point M} (h : Active K y) (xy : Lt x y) : Active K x :=
  let ⟨r,kr,hy⟩ := h; ⟨r,kr,r.ord.down xy hy⟩

theorem Active.mono {x : Point M} (h : Active K x) (kl : Inc K L) : Active L x :=
  let ⟨r,kr,hy⟩ := h; ⟨r,kl _ kr,hy⟩

/-- A chain union is exact without any assumption that it is full. -/
theorem exact_union (V : Family M → Prop) (ne : ∃ K, V K)
    (ok : ∀ K, V K → Stage K) (lin : Nested V) : Stage (UnionFamily V) := by
  have inc {K} (h : V K) : Inc K (UnionFamily V) := fun _ r => ⟨_,h,r⟩
  have both {r s} (hr : UnionFamily V r) (hs : UnionFamily V s) :
      ∃ K, V K ∧ K r ∧ K s := by
    obtain ⟨A,a,ar⟩ := hr
    obtain ⟨B,b,bs⟩ := hs
    rcases lin _ _ a b with ab|ba
    · exact ⟨B,b,ab _ ar,bs⟩
    · exact ⟨A,a,ar,ba _ bs⟩
  constructor
  · obtain ⟨A,a⟩ := ne
    intro y
    obtain ⟨x,hx,e⟩ := (ok _ a).onto y
    exact ⟨x,hx.mono (inc a),e⟩
  · rintro x y ⟨r,kr,hx⟩ ⟨s,ks,hy⟩
    obtain ⟨A,a,ar,as'⟩ := both kr ks
    obtain ⟨z,hz,zx,zy⟩ := (ok _ a).linked x y ⟨r,ar,hx⟩ ⟨s,as',hy⟩
    exact ⟨z,hz.mono (inc a),zx,zy⟩
  · intro r s hr hs sub
    obtain ⟨_,a,ar,as'⟩ := both hr hs
    exact (ok _ a).anti r s ar as' sub
  · rintro x ⟨r,⟨_,a,ar⟩,hx⟩ q e
    obtain ⟨s,as',hs,p⟩ := (ok _ a).current x ⟨r,ar,hx⟩ q e
    exact ⟨s,inc a s as',hs,p⟩

end Ockhamist.Rays
