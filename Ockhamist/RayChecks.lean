import Ockhamist.RayCompleteness

/-! Regression for the two independent ways in which accepting an
    unextended boundary can fail. The test refers to the very same
    prefix labels, not merely some other path in the same model. -/
namespace Ockhamist.Rays
open Canonical Temporal Construction Cut Foundation
universe u
variable {M : Model.{u}} {b : Line M} {D : Node M} {i : TimeIndex M}

theorem Prefix.endpoint_iff (P : Prefix b D i) (sat : DomainSaturated M)
    (ord : Ordered b) (up : ∀ x, b x → Sub x.d D) (ne : ∃ x, b x)
    (w : Occ M) (wd : node w.x=D) (wi : idx w=i) (zero : ZeroAt D i) :
    (∀ x hx q, Flow (P.lab x hx) q →
      ∃ z, ∃ hz : b z, Lt x z ∧ SameType (P.lab z hz) q) ↔
    CofinalAt b D ∧ ∀ q, idx q=i → Sub (node q.x) D := by
  constructor
  · intro exactFuture
    have adv (x : Point M) (hx : b x) (q : Occ M) (qi : idx q=i) (qd : Sub D (node q.x)) :
        ∃ z, b z ∧ Lt x z ∧ ColourEq z.y q.x ∧ z.d=node q.x := by
      obtain ⟨z,hz,xz,eq⟩ := exactFuture x hx q (P.across x hx q qi qd)
      have c := type_colour eq
      rw [P.here] at c
      exact ⟨z,hz,xz,c,node_colour sat c⟩
    obtain ⟨x,hx⟩ := ne
    obtain ⟨z,hz,_,_,zd⟩ := adv x hx w wi (by rw [wd]; exact le_refl _)
    refine ⟨⟨⟨z,hz,zd.trans wd⟩,?_⟩,?_⟩
    · intro y hy q qd
      obtain ⟨r,rq,ri⟩ := component_at sat w q.x (by rw [qd,wd]; exact le_refl _)
      obtain ⟨v,hv,yv,c,_⟩ := adv y hy r (ri.trans wi) (by rw [rq,qd]; exact le_refl _)
      exact ⟨v,hv,yv,rq ▸ c⟩
    · intro q qi
      obtain ⟨v,wv,e⟩ := idx_image sat (qi.trans wi.symm) (t:=q) rfl
      have through : w.h.val v.x := wv ▸ v.through
      have same := node_colour sat (type_colour e)
      by_cases ge : Sub D (node q.x)
      · obtain ⟨t,ht,_,_,td⟩ := adv x hx q qi ge
        rw [← td]
        exact up t ht
      rw [← same,← wd] at ge ⊢
      rcases w.h.property.1 through w.through with h|h|h
      · rw [h]; exact le_refl _
      · exact time_sub sat h
      · exact (ge (time_sub sat h)).elim
  · rintro ⟨cof,stop⟩
    exact (P.finish sat ord cof zero stop).future

namespace Stage
variable {K L : Family M} (S : Stage K) (T : Stage L)

/-- Old designated occurrences persist with exactly the same labels,
    and the same whole history image, at any extension. -/
theorem preserved (E : S.Extends L) (p : Occ S.model) :
    ∃ q : Occ T.model, q.x=S.embed T E p.x ∧ T.read q=S.read p ∧
      ∀ y, q.h.val y ↔ ∃ x, p.h.val x ∧ S.embed T E x=y := by
  let r := S.chosen p.h p.allowed
  have kr : K r := S.chosen_mem _ _
  have rp : r.path p.x.val := (S.path_iff p.allowed p.x).2 p.through
  refine ⟨T.pair r (E.inc _ kr) (S.embed T E p.x) rp,rfl,T.read_pair ..,?_⟩
  intro y
  constructor
  · intro by'
    have a : Active K y.val := ⟨r,kr,by'⟩
    exact ⟨⟨y.val,a⟩,(S.path_iff p.allowed _).1 by',rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (S.path_iff p.allowed x).2 hx

/-- Precisely the dichotomy paid by each packet of a sweep. -/
theorem exhausted (h : S.tree.Hist) (covered : ∃ r, L r ∧ S.Restricts r h) :
    (∃ r, L r ∧ r.path=S.trace h) ∨
      ∃ y : T.tree.Moment, ¬Active K y.val ∧ ∀ x, h.val x → Lt x.val y.val := by
  classical
  obtain ⟨r,lr,eq⟩ := covered
  by_cases more : ∃ p, r.path p ∧ ¬Active K p
  · obtain ⟨p,rp,new⟩ := more
    exact .inr ⟨⟨p,r,lr,rp⟩,new,fun x hx => (S.below_fresh rp new x).1 ((eq x).2 hx)⟩
  · refine .inl ⟨r,lr,?_⟩
    funext p
    apply propext
    constructor
    · intro rp
      have a : Active K p := Classical.byContradiction (fun no => more ⟨p,rp,no⟩)
      exact ⟨a,(eq ⟨p,a⟩).1 rp⟩
    · rintro ⟨a,hx⟩
      exact (eq ⟨p,a⟩).2 hx

/-- A later continuation actually enters this packet, not just an
    unrelated piece of the intervening tree. -/
theorem entry (E : S.Extends L) {N : Family M} (V : Stage N) (F : T.Extends N)
    (h : S.tree.Hist) (added : ∃ y : T.tree.Moment, ∀ x, h.val x → Lt x.val y.val)
    (g : V.tree.Hist) (follows : ∀ x, h.val x → g.val (T.embed V F (S.embed T E x))) :
    ∃ y : T.tree.Moment, ¬Active K y.val ∧ g.val (T.embed V F y) ∧
      ∀ x, h.val x ↔ Lt x.val y.val := by
  obtain ⟨y,fresh,onG⟩ := no_delayed_bypass T E V F h added g follows
  refine ⟨y,fresh,onG,?_⟩
  let a : S.tree.Hist := ⟨_,trace_maximal T E (⟨_,trace_maximal V F g⟩ : T.tree.Hist)⟩
  have ha : h=a := Attachment.hist_eq_of_sub follows
  intro x
  constructor
  · intro hx
    have xx := follows x hx
    rcases g.property.1 xx onG with e|xy|yx
    · exact (fresh ((congrArg (fun z : V.tree.Moment => z.val) e) ▸ x.property)).elim
    · exact xy
    · exact (fresh (x.property.down yx)).elim
  · intro xy
    rw [ha]
    exact ancestor_mem g (x:=T.embed V F (S.embed T E x)) (y:=T.embed V F y) xy onG

/-- In an actual increasing system the union extends each stage, even
    when it has more maximal histories than the union of the bundles. -/
theorem limit_extends (V : Family M → Prop) (ok : ∀ A, V A → Stage A)
    (lin : Nested V) (coh : ∀ A a B, V B → Inc A B → (ok A a).Extends B)
    (k : V K) : (ok K k).Extends (UnionFamily V) := by
  refine ⟨fun r kr => ⟨K,k,kr⟩,?_⟩
  rintro r ⟨A,a,ar⟩
  rcases lin K A k a with h|h
  · exact (coh K k A a h).whole _ ar
  exact (ok K k).refl.whole _ (h _ ar)

end Stage
end Ockhamist.Rays

namespace Ockhamist.Native
universe u

/-- The syntactic finite-list criterion, including the empty list. -/
theorem finite_test (Γ : Fm → Prop) :
    (∀ L : List Fm, (∀ a, a∈L → Γ a) → ¬R (Fm.allOf L).neg) ↔
      ¬FromPremises Γ Fm.bot := by
  constructor
  · rintro ok ⟨L,sub,proof⟩
    exact ok L sub (lift1 proof (fun v p h => read_false v ((read_imp ..).1 p h)))
  · intro ok L sub bad
    exact ok ⟨L,sub,lift1 bad (fun _ n => (read_imp ..).2 (fun h => (n h).elim))⟩

theorem source_exists_simplified (Γ : Fm → Prop)
    (ok : ∀ L : List Fm, (∀ a, a∈L → Γ a) → ¬R (Fm.allOf L).neg) :
    ∃ (M : Model.{u}) (d : Occ M), DomainSaturated M ∧
      (∀ f, Γ f → Sat f d) ∧ ∀ f, R f → ∀ p : Occ M, Sat f p := by
  obtain ⟨M,d,sat,all,_,global⟩ := source_from_premises.{u} Γ Fm.bot ((finite_test Γ).1 ok)
  exact ⟨M,d,sat,all,global⟩

theorem theory_iff_simplified (Γ : Fm → Prop) :
    (∀ L : List Fm, (∀ a, a∈L → Γ a) → ¬R (Fm.allOf L).neg) ↔
      ActualSatisfiable.{u} Γ :=
  (finite_test Γ).trans (consistent_iff_realised_simplified Γ)

end Ockhamist.Native
