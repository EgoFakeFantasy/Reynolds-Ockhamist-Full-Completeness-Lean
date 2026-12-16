import Ockhamist.CompactRays

/-! A uniform graft for both kinds of cut and for the initial copy.
    The strict past of a new point consists exactly of the entire old
    trace followed by the retained strict source ancestors. -/
namespace Ockhamist.Rays
open Canonical Temporal Construction Cut Foundation
universe u
variable {M : Model.{u}}

structure Graft (M : Model.{u}) where
  sat : DomainSaturated M
  stem : Line M
  ord : Ordered stem
  keep : M.tree.Moment → Prop
  level : Nat
  gap : ∀ x, stem x → ∀ y, keep y → Prior x.tag (level,y)
  renew : ∀ x, stem x → ∀ y, keep y → x.d=node y →
    ∀ q : Occ M, node q.x=node y → ∃ z, keep z ∧ M.tree.lt z y ∧ ColourEq z q.x

namespace Graft
variable (G : Graft M)

def point (y : M.tree.Moment) : Point M :=
  ⟨(G.level,y),fun t => (∃ x, G.stem x ∧ x.tag=t) ∨
    t.1=G.level ∧ G.keep t.2 ∧ M.tree.lt t.2 y⟩

theorem point_inj {y z : M.tree.Moment} (e : G.point y=G.point z) : y=z :=
  congrArg Point.y e

theorem across {x y} (a : G.stem x) (b : G.keep y) : Lt x (G.point y) := by
  refine ⟨G.gap _ a _ b,.inl ⟨x,a,rfl⟩,?_⟩
  intro t
  constructor
  · intro e
    obtain ⟨p,px,rfl⟩ := G.ord.closed a e
    exact ⟨.inl ⟨p,G.ord.down px a,rfl⟩,px.1⟩
  · rintro ⟨(⟨p,hp,rfl⟩|⟨e,ht,_⟩),lt⟩
    · rcases G.ord.chain hp a with rfl|px|xp
      · exact (Prior.irrefl _ lt).elim
      · exact px.2.1
      · exact (Prior.irrefl _ (xp.1.trans lt)).elim
    · have bad : Prior x.tag t := by
        have h := G.gap x a t.2 ht
        rw [← e] at h
        exact h
      exact (Prior.irrefl _ (bad.trans lt)).elim

theorem out {y} (b : G.keep y) : ¬ G.stem (G.point y) :=
  fun a => Lt.irrefl _ (G.across a b)

theorem inside {x y} (hx : G.keep x) (xy : M.tree.lt x y) : Lt (G.point x) (G.point y) := by
  refine ⟨Prior.time G.sat G.level xy,.inr ⟨rfl,hx,xy⟩,?_⟩
  intro t
  constructor
  · rintro (⟨a,ha,rfl⟩|⟨e,ht,lt⟩)
    · exact ⟨.inl ⟨a,ha,rfl⟩,G.gap a ha x hx⟩
    · have h := Prior.time G.sat G.level lt
      exact ⟨.inr ⟨e,ht,M.tree.trans lt xy⟩,by exact (show t=(G.level,t.2) from Prod.ext e rfl).symm ▸ h⟩
  · rintro ⟨(old|⟨e,ht,lt⟩),pr⟩
    · exact .inl old
    · refine .inr ⟨e,ht,?_⟩
      have eq : t=(G.level,t.2) := Prod.ext e rfl
      rcases M.tree.pastLinear lt xy with f|f|f
      · have en : t=(G.point x).tag := Prod.ext e f
        exact (Prior.irrefl _ (en ▸ pr)).elim
      · exact f
      · have inv : Prior (G.point x).tag t := eq.symm ▸ Prior.time G.sat G.level f
        exact (Prior.irrefl _ (inv.trans pr)).elim

theorem below {p y} (hy : G.keep y) (lt : Lt p (G.point y)) :
    G.stem p ∨ ∃ x, G.keep x ∧ M.tree.lt x y ∧ G.point x=p := by
  rcases lt.2.1 with ⟨a,ha,e⟩|⟨e,hx,xy⟩
  · exact .inl ((G.across ha hy).unique lt e ▸ ha)
  · exact .inr ⟨_,hx,xy,(G.inside hx xy).unique lt (Prod.ext e.symm rfl)⟩

theorem point_order {x y} (hx : G.keep x) (hy : G.keep y) :
    Lt (G.point x) (G.point y) ↔ M.tree.lt x y := by
  constructor
  · intro lt
    rcases G.below hy lt with old|⟨z,_,zy,eq⟩
    · exact (G.out hx old).elim
    · exact G.point_inj eq ▸ zy
  · exact G.inside hx

def path (g : M.tree.Hist) (p : Point M) :=
  G.stem p ∨ ∃ y, G.keep y ∧ g.val y ∧ G.point y=p

theorem mem {g : M.tree.Hist} {y} (hy : G.keep y) (gy : g.val y) :
    G.path g (G.point y) := .inr ⟨y,hy,gy,rfl⟩

theorem read_mem {g : M.tree.Hist} {y} (hy : G.keep y) (m : G.path g (G.point y)) :
    g.val y := by
  rcases m with old|⟨z,_,gz,e⟩
  · exact (G.out hy old).elim
  · exact G.point_inj e ▸ gz

theorem ordered (g : M.tree.Hist) : Ordered (G.path g) := by
  constructor
  · rintro x y (a|⟨x,hx,gx,rfl⟩) (b|⟨y,hy,gy,rfl⟩)
    · exact G.ord.chain a b
    · exact .inr (.inl (G.across a hy))
    · exact .inr (.inr (G.across b hx))
    · rcases g.property.1 gx gy with rfl|xy|yx
      · exact .inl rfl
      · exact .inr (.inl (G.inside hx xy))
      · exact .inr (.inr (G.inside hy yx))
  · rintro x y xy (a|⟨z,hz,gz,rfl⟩)
    · exact .inl (G.ord.down xy a)
    · rcases G.below hz xy with old|⟨v,hv,vz,rfl⟩
      · exact .inl old
      · exact G.mem hv (ancestor_mem g vz gz)
  · rintro x (a|⟨y,hy,_,rfl⟩) t ht
    · exact G.ord.closed a ht
    · rcases ht with ⟨v,hv,e⟩|⟨e,hv,vy⟩
      · exact ⟨v,G.across hv hy,e⟩
      · exact ⟨_,G.inside hv vy,Prod.ext e.symm rfl⟩
  · rintro x y (a|⟨y,hy,_,rfl⟩) xy eq lt q qn
    · exact G.ord.renew a xy eq lt q qn
    · rcases G.below hy xy with old|⟨z,_,_,rfl⟩
      · obtain ⟨v,hv,vy,col⟩ := G.renew x old y hy eq q qn
        exact ⟨_,G.across old hv,G.inside hv vy,col⟩
      · exact (Nat.lt_irrefl _ lt).elim

end Graft
end Ockhamist.Rays
