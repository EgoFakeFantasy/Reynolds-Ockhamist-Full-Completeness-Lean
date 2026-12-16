import Ockhamist.RayExtension

/-! Maximise a set of complete rays over a fixed carrier. The only
    stopping argument is the common carrier and the strict extension
    theorem: nothing is inferred from a union being automatically full. -/
namespace Ockhamist.Rays
open Canonical Temporal Construction Cut Foundation
universe u
variable {M : Model.{u}}

abbrev Zeros (M : Model) := ∀ t : Occ M, Before t.x t.x →
  ∃ w : Occ M, node w.x=node t.x ∧ ZeroAt (node t.x) (idx w)

theorem Stage.full_extension {K : Family M} (S : Stage K) (sat : DomainSaturated M)
    (zeros : Zeros M) (seed : Occ M) :
    ∃ L : Family M, ∃ T : Stage L, S.Extends L ∧ T.model.Full := by
  let P (L : Family M) := Stage L ∧ S.Extends L
  obtain ⟨L,⟨T,E⟩,max⟩ := maximalSet P ⟨K,S,S.refl⟩ (by
    intro V ne ok lin
    refine ⟨exact_union V ne (fun A h => (ok A h).1) lin,⟨?_,?_⟩⟩
    · obtain ⟨A,va⟩ := ne
      exact fun r kr => ⟨A,va,(ok A va).2.inc _ kr⟩
    · rintro r ⟨A,va,ar⟩
      exact (ok A va).2.whole r ar)
  refine ⟨L,T,E,?_⟩
  intro h
  apply Classical.byContradiction; intro bad
  obtain ⟨x,hx,_⟩ := T.onto seed.x
  obtain ⟨N,W,F,larger⟩ := T.extend_once sat zeros h bad
    (Attachment.hist_nonempty (T:=T.tree) ⟨⟨x,hx⟩⟩ h)
  exact larger (max N ⟨W,Stage.Extends.trans S T E F⟩ F.inc)

/-- Full representation over the same universe. The old history field
    specifies the exact physical image, not just agreement of theories. -/
structure Exact (M : Model.{u}) where
  target : Model.{u}
  full : target.Full
  sat : DomainSaturated target
  read : Occ target → Occ M
  truth : ∀ a p, Holds target a p ↔ Holds M a (read p)
  onto : ∀ q, ∃ p, read p=q
  image : ∀ d p q, TypeRel d (theory (read p)) (theory q) ↔
    ∃ v, d.reach p v ∧ SameType (read v) q
  old : M.tree.Moment → target.tree.Moment
  inj : ∀ x y, old x=old y → x=y
  order : ∀ x y, target.tree.lt (old x) (old y) ↔ M.tree.lt x y
  down : ∀ x z, target.tree.lt z (old x) → ∃ y, old y=z
  atoms : ∀ n x, target.val n (old x) ↔ M.val n x
  history : ∀ (g : M.tree.Hist) (ok : M.allowed g), ∃ h : target.tree.Hist,
    (∀ z, h.val z ↔ ∃ y, g.val y ∧ old y=z) ∧
    ∀ y (gy : g.val y), ∃ p : Occ target, p.x=old y ∧ p.h=h ∧ read p=⟨y,g,ok,gy⟩

theorem full_of_zeros (sat : DomainSaturated M) (zeros : Zeros M) (seed : Occ M) :
    Nonempty (Exact M) := by
  let G := Graft.start sat
  let I := Graft.initial sat
  obtain ⟨L,T,E,all⟩ := (Graft.start_stage sat).full_extension sat zeros seed
  let old (x : M.tree.Moment) : T.tree.Moment := ⟨G.point x,(I.active trivial).mono E.inc⟩
  refine ⟨⟨T.model,all,T.saturated sat,T.read,T.truth sat,T.surj,T.image sat,old,?_,?_,?_,
    fun _ _ => Iff.rfl,?_⟩⟩
  · intro x y e
    have eq := congrArg Subtype.val e
    exact G.point_inj eq
  · intro x y
    exact G.point_order trivial trivial
  · intro x z lt
    rcases G.below (y:=x) (p:=z.val) trivial lt with f|⟨v,_,_,e⟩
    · exact False.elim f
    · exact ⟨v,Subtype.ext e⟩
  · intro g ok
    obtain ⟨a,ha⟩ := Attachment.hist_nonempty ⟨seed.x⟩ g
    let b : G.Good := ⟨g,ok,a,trivial,ha⟩
    let r := (I.pay b).ray
    have lr : L r := E.inc _ ⟨b,rfl⟩
    refine ⟨T.hist r lr,?_,?_⟩
    · intro z
      constructor
      · intro hz
        rcases (show G.path g z.val from hz) with f|⟨y,_,gy,e⟩
        · exact False.elim f
        · exact ⟨y,gy,Subtype.ext e⟩
      · rintro ⟨y,gy,rfl⟩
        exact G.mem trivial gy
    · intro y gy
      have ry : r.path (old y).val := G.mem trivial gy
      exact ⟨T.pair r lr (old y) ry,rfl,rfl,
        (T.read_pair r lr (old y) ry).trans ((I.pay b).copy trivial gy (G.mem trivial gy))⟩

theorem full_representation (sat : DomainSaturated M)
    (lc : ∀ p : Occ M, ∀ c : Cycle, Holds M c.schema p) (seed : Occ M) :
    Nonempty (Exact M) :=
  full_of_zeros sat (fun t cy => zero_from_original sat ⟨node t.x,t,rfl,cy⟩ lc) seed

end Ockhamist.Rays
