import Ockhamist.RayRepair

/-! End extensions. A new ray restricts to a *maximal* history in the
    smaller stage. This property composes, also through limit stages. -/
namespace Ockhamist.Rays
open Canonical Temporal Construction Cut Foundation
universe u
variable {M : Model.{u}}

variable {K L N : Family M}
namespace Stage
variable (S : Stage K)

def Restricts (r : Ray M) (h : S.tree.Hist) := ∀ x : S.tree.Moment, r.path x.val ↔ h.val x

structure Extends (L : Family M) : Prop where
  inc : Inc K L
  whole : ∀ r, L r → ∃ h : S.tree.Hist, S.Restricts r h

theorem refl : S.Extends K := ⟨fun _ a => a,fun r kr => ⟨S.hist r kr,fun _ => Iff.rfl⟩⟩

theorem trace_iff (h : S.tree.Hist) (x : S.tree.Moment) : S.trace h x.val ↔ h.val x :=
  ⟨fun a => a.choose_spec, fun a => ⟨x.property,a⟩⟩

variable {S} (T : Stage L) (E : S.Extends L)

def embed (S : Stage K) (T : Stage L) (E : S.Extends L) (x : S.tree.Moment) : T.tree.Moment :=
  ⟨x.val,x.property.mono E.inc⟩

/-- Every later actual history has a maximal old trace, even if it was
    never designated. If a new point is present, its entire old past
    agrees with that of any designated ray through the point. -/
theorem trace_maximal (g : T.tree.Hist) :
    S.tree.MaxChain (fun x => g.val (S.embed T E x)) := by
  classical
  by_cases fresh : ∃ y, g.val y ∧ ¬Active K y.val
  · obtain ⟨y,gy,new⟩ := fresh
    obtain ⟨r,lr,ry⟩ := y.property
    obtain ⟨h,eq⟩ := E.whole r lr
    have same : (fun x => g.val (S.embed T E x))=h.val := by
      funext x
      apply propext
      rw [← eq x]
      constructor
      · intro gx
        rcases g.property.1 gx gy with e|xy|yx
        · exact (new ((congrArg Subtype.val e) ▸ x.property)).elim
        · exact r.ord.down xy ry
        · exact (new (x.property.down yx)).elim
      · intro rx
        rcases r.ord.chain rx ry with e|xy|yx
        · exact (new (e ▸ x.property)).elim
        · exact ancestor_mem g xy gy
        · exact (new (x.property.down yx)).elim
    rw [same]
    exact h.property
  · constructor
    · intro x y gx gy
      rcases g.property.1 gx gy with e|lt|lt
      · have eq := congrArg Subtype.val e
        exact .inl (Subtype.ext eq)
      · exact .inr (.inl lt)
      · exact .inr (.inr lt)
    · intro c line sub x cx
      apply FO.maximal_comparable g
      intro y gy
      have old : Active K y.val := Classical.byContradiction (fun no => fresh ⟨y,gy,no⟩)
      rcases line cx (sub ⟨y.val,old⟩ gy) with e|l|l
      · have eq := congrArg Subtype.val e
        exact .inl (Subtype.ext eq)
      · exact .inr (.inl l)
      · exact .inr (.inr l)

theorem Extends.trans (A : Stage K) (B : Stage L) (f : A.Extends L) (g : B.Extends N) :
    A.Extends N := by
  refine ⟨fun r hr => g.inc r (f.inc r hr),?_⟩
  intro r nr
  obtain ⟨h,e⟩ := g.whole r nr
  exact ⟨⟨_,trace_maximal B f h⟩,fun x => e (A.embed B f x)⟩

/-- Once an omitted old history has received any point above it, a
    later history containing it must enter the intervening new part.
    No well ordering, birth dates, or least later point are needed. -/
theorem no_delayed_bypass (V : Stage N) (F : T.Extends N)
    (h : S.tree.Hist) (added : ∃ y : T.tree.Moment, ∀ x, h.val x → Lt x.val y.val)
    (g : V.tree.Hist) (follows : ∀ x, h.val x → g.val (T.embed V F (S.embed T E x))) :
    ∃ y : T.tree.Moment, ¬Active K y.val ∧ g.val (T.embed V F y) := by
  classical
  apply Classical.byContradiction; intro none
  let r : T.tree.Hist := ⟨_,trace_maximal V F g⟩
  let b : S.tree.Hist := ⟨_,trace_maximal T E r⟩
  have eq : h=b := Attachment.hist_eq_of_sub follows
  obtain ⟨y,above⟩ := added
  have old (z : T.tree.Moment) (rz : r.val z) : Active K z.val :=
    Classical.byContradiction (fun f => none ⟨z,f,rz⟩)
  have ry : r.val y := FO.maximal_comparable r y (fun z rz =>
    .inr (.inr (above ⟨z.val,old z rz⟩ (by rw [eq]; exact rz))))
  exact S.not_above h y.val (fun _ hx => above ⟨_,hx.choose⟩ hx.choose_spec) (old y ry)

variable (S)

/-- A packet is attached to one whole maximal old history. -/
structure Packet (h : S.tree.Hist) (J : Family M) : Prop where
  has : ∃ r, J r
  over : ∀ r, J r → S.Restricts r h
  anti : ∀ r s, J r → J s → Inc r.path s.path → r=s
  current : ∀ x, Active J x → ¬Active K x → ∀ q, q.x=x.y → Present J x q
  old : ∀ r (kr : K r), S.hist r kr=h → J r

variable (sat : DomainSaturated M)
    (zeros : ∀ t : Occ M, Before t.x t.x → ∃ w : Occ M, node w.x=node t.x ∧
      ZeroAt (node t.x) (idx w))

include sat zeros in
theorem packet (h : S.tree.Hist) (hit : ∃ x, h.val x) :
    ∃ J : Family M, S.Packet h J := by
  classical
  by_cases bad : S.model.allowed h
  · obtain ⟨r,kr,rfl⟩ := bad
    refine ⟨(fun s => r=s),⟨⟨r,rfl⟩,?_,?_,?_,?_⟩⟩
    · rintro _ rfl x; exact Iff.rfl
    · rintro _ _ rfl rfl _; rfl
    · rintro x ⟨_,rfl,hx⟩ new; exact (new ⟨r,kr,hx⟩).elim
    · intro s ks e; exact (S.hist_inj e).symm
  have none (r) (kr : K r) (e : S.hist r kr=h) : False := bad ⟨r,kr,e⟩
  obtain ⟨d,R⟩ := S.receiver sat h bad hit
  rcases R.repair sat (S.trace_ordered h) zeros with ⟨r,eq⟩|⟨G,eq,⟨A⟩,y,ky⟩
  · refine ⟨(fun s => r=s),⟨⟨r,rfl⟩,?_,?_,?_,fun s ks e => (none s ks e).elim⟩⟩
    · rintro _ rfl x
      rw [eq]; exact S.trace_iff h x
    · rintro _ _ rfl rfl _; rfl
    · rintro x ⟨_,rfl,hx⟩ new
      rw [eq] at hx
      exact (new hx.choose).elim
  · obtain ⟨s,js,_⟩ := A.active ky
    refine ⟨A.family,⟨⟨s,js⟩,?_,A.anti,?_,fun r kr e => (none r kr e).elim⟩⟩
    · rintro r ⟨g,rfl⟩ x
      change G.path g.val x.val ↔ _
      rw [← S.trace_iff h x,← eq]
      constructor
      · rintro (a|⟨y,yes,_,e⟩)
        · exact a
        · exact (S.not_above h x.val (fun z hz => by
            rw [← e]; exact G.across (eq.symm ▸ hz) yes) x.property).elim
      · exact .inl
    · rintro x ⟨r,⟨g,rfl⟩,hx⟩ new q e
      rcases (show G.path g.val x from hx) with a|⟨y,yes,_,rfl⟩
      · rw [eq] at a; exact (new a.choose).elim
      · exact A.present yes q e

/-- Old predecessors of any fresh point on a ray are exactly its old
    trace. Hence fresh points of distinct packets cannot meet or compare. -/
theorem below_fresh {r : Ray M} {p} (rp : r.path p) (new : ¬Active K p)
    (x : S.tree.Moment) : r.path x.val ↔ Lt x.val p := by
  refine ⟨fun h => ?_,fun l => r.ord.down l rp⟩
  rcases r.ord.chain h rp with e|l|l
  · exact (new (e ▸ x.property)).elim
  · exact l
  · exact (new (x.property.down l)).elim

theorem fresh_separate {r s : Ray M} {h g : S.tree.Hist}
    (a : S.Restricts r h) (d : S.Restricts s g) (ne : h≠g)
    {x y} (rx : r.path x) (sy : s.path y) (new : ¬Active K x) :
    ¬ (x=y ∨ Lt x y) := by
  intro rel
  have sx : s.path x := rel.elim (fun e => e.symm ▸ sy) (fun l => s.ord.down l sy)
  apply ne
  exact Attachment.hist_eq_of_sub (fun t ht =>
    (d t).1 ((S.below_fresh sx new t).2 ((S.below_fresh rx new t).1 ((a t).2 ht))))

include sat zeros in
/-- One simultaneous step, including every history of every retained
    cut. The old histories are precisely the restrictions of new rays. -/
theorem sweep (ne : Nonempty S.tree.Moment) :
    ∃ L : Family M, Stage L ∧ S.Extends L ∧
      ∀ h : S.tree.Hist, ∃ r, L r ∧ S.Restricts r h := by
  let J (h : S.tree.Hist) := (S.packet sat zeros h (Attachment.hist_nonempty ne h)).choose
  have A (h : S.tree.Hist) : S.Packet h (J h) :=
    (S.packet sat zeros h (Attachment.hist_nonempty ne h)).choose_spec
  let L : Family M := fun r => ∃ h, J h r
  have kl : Inc K L := fun r kr => ⟨_,(A (S.hist r kr)).old r kr rfl⟩
  have anc (x : Point M) (lx : Active L x) :
      ∃ y, Active K y ∧ (y=x ∨ Lt y x) := by
    by_cases old : Active K x
    · exact ⟨x,old,.inl rfl⟩
    obtain ⟨r,⟨h,jr⟩,hx⟩ := lx
    obtain ⟨y,hy⟩ := Attachment.hist_nonempty ne h
    exact ⟨y.val,y.property,.inr ((S.below_fresh hx old y).1 (((A h).over r jr y).2 hy))⟩
  have comp {x y z : Point M} (xy : x=y ∨ Lt x y) (yz : y=z ∨ Lt y z) :
      x=z ∨ Lt x z := by
    rcases xy with rfl|xy; exact yz
    rcases yz with rfl|yz; exact .inr xy
    exact .inr (xy.trans yz)
  refine ⟨L,⟨?_,?_,?_,?_⟩,⟨kl,?_⟩,?_⟩
  · intro y
    obtain ⟨x,hx,e⟩ := S.onto y
    exact ⟨x,hx.mono kl,e⟩
  · intro x y hx hy
    obtain ⟨v,hv,vx⟩ := anc x hx
    obtain ⟨w,hw,wy⟩ := anc y hy
    obtain ⟨z,hz,zv,zw⟩ := S.linked _ _ hv hw
    exact ⟨z,hz.mono kl,comp zv vx,comp zw wy⟩
  · rintro r s ⟨h,jr⟩ ⟨g,js⟩ sub
    have eg : h=g := Attachment.hist_eq_of_sub
      (fun x hx => ((A g).over s js x).1 (sub _ (((A h).over r jr x).2 hx)))
    subst g
    exact (A h).anti r s jr js sub
  · intro x hx q e
    by_cases old : Active K x
    · obtain ⟨r,kr,hx,eq⟩ := S.current _ old q e
      exact ⟨r,kl _ kr,hx,eq⟩
    obtain ⟨r,⟨h,jr⟩,rx⟩ := hx
    obtain ⟨s,js,hx,eq⟩ := (A h).current x ⟨r,jr,rx⟩ old q e
    exact ⟨s,⟨h,js⟩,hx,eq⟩
  · rintro r ⟨h,jr⟩; exact ⟨h,(A h).over r jr⟩
  · intro h
    obtain ⟨r,jr⟩ := (A h).has
    exact ⟨r,⟨h,jr⟩,(A h).over r jr⟩

include sat zeros in
theorem extend_once (h : S.tree.Hist) (bad : ¬S.model.allowed h) (hit : ∃ x, h.val x) :
    ∃ L : Family M, Stage L ∧ S.Extends L ∧ ¬Inc L K := by
  obtain ⟨x,_⟩ := hit
  obtain ⟨L,T,E,cover⟩ := S.sweep sat zeros ⟨x⟩
  obtain ⟨r,lr,over⟩ := cover h
  refine ⟨L,T,E,fun back => bad ⟨r,back r lr,?_⟩⟩
  exact Subtype.ext (funext fun z => propext (over z))

end Stage
end Ockhamist.Rays
