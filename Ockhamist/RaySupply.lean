import Ockhamist.RayGraft

/-! Exactness is local to one complete ray. Different rays through an old
    point can have different labels at that point, but not different atoms. -/
namespace Ockhamist.Rays
open Canonical Temporal Construction Cut Foundation
universe u
variable {M : Model.{u}}

namespace Graft

structure Pay (G : Graft M) (g : M.tree.Hist) where
  legal : M.allowed g
  up : ∀ {x y}, G.keep x → M.tree.lt x y → G.keep y
  lab : ∀ x, G.stem x → Occ M
  here : ∀ x h, (lab x h).x=x.y
  forward : ∀ x hx y hy, Lt x y → Flow (lab x hx) (lab y hy)
  across : ∀ x hx (q : Occ M), q.h=g → G.keep q.x → Flow (lab x hx) q
  past : ∀ x hx q, Flow q (lab x hx) → ∃ z, ∃ hz : G.stem z, Lt z x ∧ SameType (lab z hz) q
  owed : ∀ q : Occ M, q.h=g → ¬G.keep q.x → ∃ z, ∃ hz : G.stem z, SameType (lab z hz) q
  future : ∀ x hx q, Flow (lab x hx) q →
    (∃ z, ∃ hz : G.stem z, Lt x z ∧ SameType (lab z hz) q) ∨
    ∃ v : Occ M, v.h=g ∧ G.keep v.x ∧ SameType v q

variable {G : Graft M} {g : M.tree.Hist} (P : Pay G g)
namespace Pay

noncomputable def label (x : Point M) (h : G.path g x) : Occ M := by
  classical
  exact if b : G.stem x then P.lab x b else
    ⟨x.y,g,P.legal,by
      obtain ⟨y,_,gy,rfl⟩ := h.resolve_left b
      exact gy⟩

theorem old {x} (hx : G.stem x) (h : G.path g x) : P.label x h=P.lab x hx := by
  unfold label; rw [dif_pos hx]

theorem copy {y} (hy : G.keep y) (gy : g.val y) (h : G.path g (G.point y)) :
    P.label (G.point y) h = ⟨y,g,P.legal,gy⟩ := by
  unfold label; rw [dif_neg (G.out hy)]; rfl

theorem exact_copy (q : Occ M) (hg : q.h=g) (hy : G.keep q.x) (h : G.path g (G.point q.x)) :
    P.label (G.point q.x) h=q := by
  obtain ⟨y,f,a,b⟩ := q; cases hg; exact P.copy hy b h

theorem ray_forward {x y} (hx : G.path g x) (hy : G.path g y) (xy : Lt x y) :
    Flow (P.label x hx) (P.label y hy) := by
  rcases hy with a|⟨y,ky,gy,rfl⟩
  · erw [P.old a,P.old (G.ord.down xy a)]
    exact P.forward _ _ _ _ xy
  · erw [P.copy ky gy]
    rcases hx with b|⟨x,kx,gx,rfl⟩
    · erw [P.old b]
      exact P.across _ _ _ rfl ky
    · erw [P.copy kx gx]
      exact real_flow ⟨rfl,(G.point_order kx ky).1 xy⟩

noncomputable def ray : Ray M where
  path := G.path g
  ord := G.ordered g
  lab := P.label
  here x h := by
    rcases h with a|⟨y,ky,gy,rfl⟩
    · erw [P.old a]; exact P.here x a
    · erw [P.copy ky gy]; rfl
  forward := P.ray_forward
  past x hx q qr := by
    rcases hx with a|⟨y,ky,gy,rfl⟩
    · erw [P.old a] at qr
      obtain ⟨z,hz,zx,e⟩ := P.past _ _ _ qr
      exact ⟨z,.inl hz,zx,by erw [P.old hz]; exact e⟩
    · erw [P.copy ky gy] at qr
      obtain ⟨v,⟨vg,vy⟩,vq⟩ := realize_behind G.sat qr
      by_cases kv : G.keep v.x
      · exact ⟨G.point v.x,G.mem kv ((show v.h=g from vg) ▸ v.through),G.inside kv vy,
          by erw [P.exact_copy v vg kv]; exact vq⟩
      · obtain ⟨z,hz,zv⟩ := P.owed v vg kv
        exact ⟨z,.inl hz,G.across hz ky,by erw [P.old hz]; exact fun f => (zv f).trans (vq f)⟩
  future x hx q rq := by
    rcases hx with a|⟨y,ky,gy,rfl⟩
    · erw [P.old a] at rq
      rcases P.future _ _ _ rq with ⟨z,hz,xz,e⟩|⟨v,vg,kv,e⟩
      · exact ⟨z,.inl hz,xz,by erw [P.old hz]; exact e⟩
      · exact ⟨G.point v.x,G.mem kv ((show v.h=g from vg) ▸ v.through),G.across a kv,
          by erw [P.exact_copy v vg kv]; exact e⟩
    · erw [P.copy ky gy] at rq
      obtain ⟨v,⟨gv,yv⟩,vq⟩ := flow_image G.sat rq
      have kv := P.up ky yv
      exact ⟨G.point v.x,G.mem kv ((show v.h=g from gv.symm) ▸ v.through),G.inside ky yv,
        by erw [P.exact_copy v gv.symm kv]; exact vq⟩

end Pay

def Touch (G : Graft M) (g : M.tree.Hist) := ∃ y, G.keep y ∧ g.val y
def Good (G : Graft M) := {g : M.tree.Hist // M.allowed g ∧ G.Touch g}

structure Supply (G : Graft M) where
  pay : ∀ g : G.Good, G.Pay g.val
  recover : ∀ g k : G.Good, (∀ y, G.keep y → g.val.val y → k.val.val y) → g=k

namespace Supply
variable (A : Supply G)

def family (r : Ray M) := ∃ g : G.Good, (A.pay g).ray=r

theorem anti (r s : Ray M) (hr : A.family r) (hs : A.family s)
    (sub : Inc r.path s.path) : r=s := by
  obtain ⟨g,rfl⟩ := hr
  obtain ⟨h,rfl⟩ := hs
  have e := A.recover g h (fun _ ky gy => G.read_mem ky (sub _ (G.mem ky gy)))
  rw [e]

theorem present {y} (ky : G.keep y) (q : Occ M) (e : q.x=y) :
    Present A.family (G.point y) q := by
  subst y
  let g : G.Good := ⟨q.h,q.allowed,q.x,ky,q.through⟩
  exact ⟨(A.pay g).ray,⟨g,rfl⟩,G.mem ky q.through,(A.pay g).exact_copy q rfl ky (G.mem ky q.through)⟩

theorem active {y} (ky : G.keep y) : Active A.family (G.point y) := by
  obtain ⟨g,a,b⟩ := M.covering y
  obtain ⟨r,kr,h,_⟩ := A.present ky ⟨y,g,a,b⟩ rfl
  exact ⟨r,kr,h⟩

end Supply

/-- The very same operation on the empty stem and the whole source embeds
    every original moment and every designated history literally by tags. -/
def start (sat : DomainSaturated M) : Graft M where
  sat := sat
  stem _ := False
  ord := ⟨fun h => h.elim,fun _ h => h.elim,fun h => h.elim,fun h => h.elim⟩
  keep _ := True
  level := 0
  gap _ h := h.elim
  renew _ h := h.elim

variable (sat : DomainSaturated M)

def initial : Supply (start sat) where
  pay g := {
    legal := g.property.1
    up := fun _ _ => trivial
    lab := fun _ h => False.elim h
    here := fun _ h => False.elim h
    forward := fun _ h => False.elim h
    across := fun _ h => False.elim h
    past := fun _ h => False.elim h
    owed := fun _ _ bad => (bad trivial).elim
    future := fun _ h => False.elim h }
  recover _ _ h := Subtype.ext (Attachment.hist_eq_of_sub (fun y => h y trivial))

theorem start_point {x} (h : Active (initial sat).family x) :
    (start sat).point x.y=x := by
  obtain ⟨r,⟨g,rfl⟩,hx⟩ := h
  rcases (show (start sat).path g.val x from hx) with f|⟨_,_,_,rfl⟩
  · exact False.elim f
  · exact rfl

theorem start_stage : Stage (initial sat).family := by
  refine ⟨fun y => ⟨(start sat).point y,(initial sat).active trivial,rfl⟩,?_,
    (initial sat).anti,?_⟩
  · intro x y hx hy
    obtain ⟨z,zx,zy⟩ := M.tree.commonPast x.y y.y
    refine ⟨(start sat).point z,(initial sat).active trivial,?_,?_⟩
    · rw [← start_point sat hx]
      exact zx.imp (congrArg (start sat).point) ((start sat).inside trivial)
    · rw [← start_point sat hy]
      exact zy.imp (congrArg (start sat).point) ((start sat).inside trivial)
  · intro x hx q e
    exact start_point sat hx ▸ (initial sat).present trivial q e

end Graft
end Ockhamist.Rays
