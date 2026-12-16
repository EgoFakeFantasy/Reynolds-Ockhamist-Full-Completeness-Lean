import Ockhamist.CompactRays

/-! Every stage, including a nonempty increasing union, is already a genuine
    bundled model with the original spectrum and exact modal images. -/
namespace Ockhamist.Rays
open Canonical Temporal Construction Cut Foundation
universe u
variable {M : Model.{u}}

variable {K : Family M}

namespace Stage
variable (S : Stage K)

def tree : Tree.{u} where
  Moment := {x // Active K x}
  lt x y := Lt x.val y.val
  irrefl x := Lt.irrefl _
  trans := Lt.trans
  commonPast x y := by
    obtain ⟨z,hz,zx,zy⟩ := S.linked _ _ x.property y.property
    exact ⟨⟨z,hz⟩,zx.imp_left Subtype.ext,zy.imp_left Subtype.ext⟩
  pastLinear := by
    rintro x y ⟨z,r,kr,hz⟩ xz yz
    exact (r.ord.chain (r.ord.down xz hz) (r.ord.down yz hz)).imp_left Subtype.ext

def hist (r : Ray M) (kr : K r) : S.tree.Hist :=
  ⟨fun x => r.path x.val, by
    constructor
    · intro x y a b
      exact (r.ord.chain a b).imp_left Subtype.ext
    · intro b line sub x bx
      apply Classical.byContradiction; intro no
      obtain ⟨s,ks,hx⟩ := x.property
      have eq : r = s := S.anti r s kr ks (by
        intro y hy
        let a : S.tree.Moment := ⟨y,r,kr,hy⟩
        rcases line (sub a hy) bx with ax|ax|xa
        · exact (no (ax ▸ (show r.path a.val from hy))).elim
        · exact s.ord.down ax hx
        · exact (no (r.ord.down xa hy)).elim)
      exact no (eq.symm ▸ hx)⟩

def model : Model.{u} where
  tree := S.tree
  val n x := M.val n x.val.y
  allowed h := ∃ r, ∃ kr : K r, S.hist r kr = h
  covering x := by
    obtain ⟨r,kr,hx⟩ := x.property
    exact ⟨S.hist r kr,⟨r,kr,rfl⟩,hx⟩

noncomputable def chosen (h : S.tree.Hist) (ok : S.model.allowed h) : Ray M := ok.choose

theorem chosen_mem (h : S.tree.Hist) (ok : S.model.allowed h) : K (S.chosen h ok) :=
  ok.choose_spec.choose

theorem chosen_eq (h : S.tree.Hist) (ok : S.model.allowed h) :
    S.hist (S.chosen h ok) (S.chosen_mem h ok) = h := ok.choose_spec.choose_spec

theorem path_iff {h : S.tree.Hist} (ok : S.model.allowed h) (x : S.tree.Moment) :
    (S.chosen h ok).path x.val ↔ h.val x :=
  Iff.of_eq (congrArg (fun g : S.tree.Hist => g.val x) (S.chosen_eq h ok))

theorem hist_inj {r s : Ray M} {kr : K r} {ks : K s} (e : S.hist r kr = S.hist s ks) :
    r=s := S.anti r s kr ks (fun x hx =>
  let a : S.tree.Moment := ⟨x,r,kr,hx⟩
  show (S.hist s ks).val a from e ▸ (show (S.hist r kr).val a from hx))

noncomputable def read (p : Occ S.model) : Occ M :=
  (S.chosen p.h p.allowed).lab p.x.val ((S.path_iff p.allowed p.x).2 p.through)

theorem here (p : Occ S.model) : (S.read p).x = p.x.val.y :=
  (S.chosen p.h p.allowed).here _ _

def pair (r : Ray M) (kr : K r) (x : S.tree.Moment) (hx : r.path x.val) : Occ S.model :=
  ⟨x,S.hist r kr,⟨r,kr,rfl⟩,hx⟩

theorem read_pair (r : Ray M) (kr : K r) (x : S.tree.Moment) (hx : r.path x.val) :
    S.read (S.pair r kr x hx) = r.lab x.val hx := by
  have e : S.chosen (S.hist r kr) (S.pair r kr x hx).allowed = r :=
    S.hist_inj (S.chosen_eq _ _)
  exact (show ∀ s : Ray M, s=r → ∀ h, s.lab x.val h = r.lab x.val hx from
    by rintro _ rfl h; rfl) _ e _

theorem current_lift (x : S.tree.Moment) (q : Occ M) (eq : q.x=x.val.y) :
    ∃ p : Occ S.model, p.x=x ∧ S.read p=q := by
  obtain ⟨r,kr,hx,e⟩ := S.current x.val x.property q eq
  exact ⟨S.pair r kr x hx,rfl,(S.read_pair r kr x hx).trans e⟩

theorem surj (q : Occ M) : ∃ p : Occ S.model, S.read p=q := by
  obtain ⟨x,hx,e⟩ := S.onto q.x
  obtain ⟨p,_,ep⟩ := S.current_lift ⟨x,hx⟩ q e.symm
  exact ⟨p,ep⟩

theorem forward {p q : Occ S.model} (lt : p.later q) : Flow (S.read p) (S.read q) := by
  obtain ⟨x,h,hk,hx⟩ := p
  obtain ⟨y,g,gk,gy⟩ := q
  obtain ⟨e,xy⟩ := lt
  cases e
  exact (S.chosen h hk).forward _ _ xy

/-- Both inclusions, with a single representative witnessing its entire type. -/
theorem image (sat : DomainSaturated M) (d : Domain) (p : Occ S.model) (q : Occ M) :
    TypeRel d (theory (S.read p)) (theory q) ↔
      ∃ v, d.reach p v ∧ SameType (S.read v) q := by
  let r := S.chosen p.h p.allowed
  have kr : K r := S.chosen_mem _ _
  have hp : r.path p.x.val := (S.path_iff p.allowed _).2 p.through
  constructor
  · intro pq
    cases d with
    | f =>
      obtain ⟨z,hz,xz,e⟩ := r.future _ hp q pq
      let y : S.tree.Moment := ⟨z,r,kr,hz⟩
      exact ⟨⟨y,p.h,p.allowed,(S.path_iff p.allowed y).1 hz⟩,⟨rfl,xz⟩,e⟩
    | p =>
      obtain ⟨z,hz,zx,e⟩ := r.past _ hp q ((typeRel_future_past sat _ _).2 pq)
      let y : S.tree.Moment := ⟨z,r,kr,hz⟩
      exact ⟨⟨y,p.h,p.allowed,(S.path_iff p.allowed y).1 hz⟩,⟨rfl,zx⟩,e⟩
    | c =>
      obtain ⟨v,pv,eq⟩ := (exact_image sat .c _ _).1 pq
      obtain ⟨w,wx,e⟩ := S.current_lift p.x v (pv.symm.trans (S.here p))
      exact ⟨w,wx.symm,e.symm ▸ (theory_eq_iff _ _).1 eq⟩
  · rintro ⟨v,pv,e⟩
    rw [← (theory_eq_iff _ _).2 e]
    cases d with
    | f => exact S.forward pv
    | p => exact (typeRel_future_past sat _ _).1 (S.forward pv)
    | c =>
      exact (exact_image sat .c _ _).2 ⟨S.read v,(S.here p).trans
        ((congrArg (fun x : S.tree.Moment => x.val.y) pv).trans (S.here v).symm),rfl⟩

theorem modal (sat : DomainSaturated M) (d : Domain) (a : Form) (p : Occ S.model)
    (ih : ∀ v, Holds S.model a v ↔ Holds M a (S.read v)) :
    Holds S.model (d.modal a) p ↔ Holds M (d.modal a) (S.read p) := by
  rw [d.holds_modal]
  constructor
  · rintro ⟨v,pv,hv⟩
    exact (S.image sat d p (S.read v)).2 ⟨v,pv,type_refl _⟩ a ((ih _).1 hv)
  · intro ok
    obtain ⟨q,pq,hq⟩ := (d.holds_modal _ _).1 ok
    obtain ⟨v,pv,e⟩ := (S.image sat d p q).1 ((exact_image sat d _ _).2 ⟨q,pq,rfl⟩)
    exact ⟨v,pv,(ih _).2 ((e a).2 hq)⟩

theorem truth (sat : DomainSaturated M) (a : Form) (p : Occ S.model) :
    Holds S.model a p ↔ Holds M a (S.read p) := by
  induction a generalizing p with
  | atom n => exact Iff.of_eq (congrArg (M.val n) (S.here p).symm)
  | bot => exact Iff.rfl
  | neg a ih => exact not_congr (ih p)
  | conj a b ih jh => exact and_congr (ih p) (jh p)
  | future a ih => exact S.modal sat .f a p ih
  | past a ih => exact S.modal sat .p a p ih
  | dia a ih => exact S.modal sat .c a p ih

theorem saturated (sat : DomainSaturated M) : DomainSaturated S.model := by
  intro d p Γ fin
  obtain ⟨q,pq,ok⟩ := sat d (S.read p) Γ (by
    intro L incl
    obtain ⟨v,pv,hv⟩ := fin L incl
    have rel := (S.image sat d p (S.read v)).2 ⟨v,pv,type_refl _⟩
    obtain ⟨s,ps,e⟩ := (exact_image sat d _ _).1 rel
    exact ⟨s,ps,fun a ha => ((theory_eq_iff _ _).1 e a).2 ((S.truth sat a v).1 (hv a ha))⟩)
  obtain ⟨v,pv,e⟩ := (S.image sat d p q).1 ((exact_image sat d _ _).2 ⟨q,pq,rfl⟩)
  exact ⟨v,pv,fun a ha => (S.truth sat a v).2 ((e a).2 (ok a ha))⟩

end Stage
end Ockhamist.Rays
