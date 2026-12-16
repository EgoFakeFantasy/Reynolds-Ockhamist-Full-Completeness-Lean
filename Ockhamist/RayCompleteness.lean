import Ockhamist.RayRepresentation

/-! Direct strong completeness in the unextended native calculus.
    Finite premise fragments and global theorem tests are realised
    simultaneously in bundles; no prior weak completeness is used. -/
namespace Ockhamist.Native
open Foundation FO
universe u

/-- One saturated source for arbitrary premises, the failed conclusion,
    and all global theorems. There is no countability or decidability
    hypothesis on the presentation of the premises. -/
theorem source_from_premises (Γ : Fm → Prop) (a : Fm) (no : ¬FromPremises Γ a) :
    ∃ (M : Model.{u}) (d : Occ M), DomainSaturated M ∧ (∀ f, Γ f → Sat f d) ∧
      ¬Sat a d ∧ ∀ f, R f → ∀ p : Occ M, Sat f p := by
  classical
  let frag (S : Fm → Prop) (n : Nat) :=
    ((List.range (n+1)).map Fm.nameAt).filter (fun f => decide (S f))
  have sub (S : Fm → Prop) (n) : ∀ f, f ∈ frag S n → S f :=
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have eventual (S : Fm → Prop) (f) (sf : S f) : ∃ k, ∀ n, k≤n → f ∈ frag S n := by
    obtain ⟨k,rfl⟩ := Fm.nameAt_onto f
    exact ⟨k,fun n le => List.mem_filter.mpr
      ⟨List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le le)),decide_eq_true sf⟩⟩
  have prep (n) : ∃ A : Presentation.{u,u}, ∃ x h, ∃ hit : A.incidence x h,
      (∀ f, f ∈ frag Γ n → Sat f (A.occ x h hit)) ∧ ¬Sat a (A.occ x h hit) ∧
      ∀ f, f ∈ frag R n → ∀ p : Occ A.model, Sat f p := by
    have nr : ¬R ((Fm.allOf (frag Γ n)).imp a) := fun r => no ⟨_,sub Γ n,r⟩
    obtain ⟨M,p,bad,all⟩ := finite_global bundled_complete.{u} nr _ (sub R n)
    have pair : Sat (Fm.allOf (frag Γ n)) p ∧ ¬ Sat a p :=
      Classical.byContradiction fun h => bad h
    let A := reify M
    have re : A.model=M := reify_model _
    have found : ∃ p : Occ A.model, (∀ f, f ∈ frag Γ n → Sat f p) ∧ ¬ Sat a p := by
      rw [re]; exact ⟨p,(sat_all _ _).1 pair.1,pair.2⟩
    obtain ⟨v,yes,neg⟩ := found
    obtain ⟨h,hit,e⟩ := A.onto_occ v
    refine ⟨A,v.x,h,hit,?_,?_,?_⟩
    · intro f mem; rw [e]; exact yes f mem
    · rw [e]; exact neg
    · rw [re]; exact all
  let A n := (prep n).choose
  let t n := (prep n).choose_spec.choose
  let b n := (prep n).choose_spec.choose_spec.choose
  let hit n := (prep n).choose_spec.choose_spec.choose_spec.choose
  have facts n := (prep n).choose_spec.choose_spec.choose_spec.choose_spec
  let U := freeUltra
  let Q := ultraPresentation U A t b
  let x : Q.tree.Moment := pack U t
  let h : Q.H := pack U b
  have inc : Q.incidence x h := (binary_pack_iff (U:=U) (fun n => (A n).incidence) t b).2
    (U.up U.top (fun n _ => hit n))
  have at_pair (f : Fm) (k : Nat)
      (ev : ∀ n, k≤n → Sat f ((A n).occ (t n) (b n) (hit n))) :
      Sat f (Q.occ x h inc) := by
    let ψ := translate (m:=1) (h:=1) f.tr 0 0
    apply (translate_spec Q f.tr 0 0 (one x) (one h) inc).1
    apply (presentation_los U A t b ψ (one t) (one b)).2
    exact U.up (U.tail k) (fun n hn =>
      (translate_spec (A n) f.tr 0 0 (one (t n)) (one (b n)) (hit n)).2 (ev n hn))
  refine ⟨Q.model,Q.occ x h inc,domain_saturated_of_FO (ultra_twoSortSat U A t b),?_,
    at_pair a.neg 0 (fun n _ => (facts n).2.1),?_⟩
  · intro f gf
    obtain ⟨k,ev⟩ := eventual Γ f gf
    exact at_pair f k (fun n kn => (facts n).1 f (ev n kn))
  · intro f rf
    obtain ⟨k,ev⟩ := eventual R f rf
    apply (global_uniform Q f.tr).1
    apply transfer_uniform U (fun n => underlying (A n)) t b _
    exact U.up (U.tail k) (fun n kn => (global_uniform (A n) _).2 ((facts n).2.2 f (ev n kn)))

theorem bare_sound {a : Fm} (r : R a) (T : Tree.{u}) (V : Nat → T.Moment → Prop)
    (h : T.Hist) (x : T.Moment) (hx : h.val x) : Actual T V a h x :=
  let M := allHistories T V
  let p : Occ M := ⟨x,h,trivial,hx⟩
  (actual_iff M (fun _ => trivial) a p).2 (sound r M (fun _ => trivial) p)

theorem strong_completeness_simplified (Γ : Fm → Prop) (a : Fm) :
    FromPremises Γ a ↔ LocalEntails.{u} Γ a := by
  constructor
  · rintro ⟨L,sub,r⟩ T V h x hx all
    exact (actual_imp ..).1 (bare_sound r T V h x hx)
      ((actual_allOf ..).2 (fun f m => all f (sub _ m)))
  · intro entails
    apply Classical.byContradiction; intro no
    obtain ⟨M,d,sat,all,bad,global⟩ := source_from_premises.{u} Γ a no
    have lc (p : Occ M) (c : Cycle) : Holds M c.schema p :=
      (quoted_cycle c p).1 (global (NativeCycle.quote c).schema (.lc rfl _) p)
    obtain ⟨A⟩ := Rays.full_representation sat lc d
    obtain ⟨q,eq⟩ := A.onto d
    have truth (f : Fm) : Actual A.target.tree A.target.val f q.h q.x ↔ Sat f d :=
      (actual_iff A.target A.full f q).trans
        ((A.truth f.tr q).trans (Iff.of_eq (congrArg (Sat f) eq)))
    exact bad ((truth a).1 (entails _ _ _ _ q.through (fun f gf => (truth f).2 (all f gf))))

theorem original_full_completeness_simplified (a : Fm) :
    R a ↔ ∀ (T : Tree.{u}) (V : Nat → T.Moment → Prop) (h : T.Hist) (x : T.Moment),
      h.val x → Actual T V a h x := by
  refine ⟨bare_sound,?_⟩
  intro valid
  obtain ⟨L,empty,r⟩ := (strong_completeness_simplified.{u} (fun _ => False) a).2
    (fun T V h x hx _ => valid T V h x hx)
  exact .mp (all_intro L (fun f m => (empty f m).elim)) r

theorem full_iff_simplified (a : Fm) : R a ↔ FullValid.{u} a.tr := by
  refine ⟨sound,?_⟩
  intro valid
  apply (original_full_completeness_simplified.{u} a).2
  intro T V h x hx
  let M := allHistories T V
  let p : Occ M := ⟨x,h,trivial,hx⟩
  exact (actual_iff M (fun _ => trivial) a p).2 (valid M (fun _ => trivial) p)

theorem consistent_iff_realised_simplified (Γ : Fm → Prop) :
    (¬FromPremises Γ Fm.bot) ↔ ActualSatisfiable.{u} Γ := by
  rw [strong_completeness_simplified.{u}]
  constructor
  · intro no
    apply Classical.byContradiction; intro bad
    exact no (fun T V h x hx all => (bad ⟨T,V,h,x,hx,all⟩).elim)
  · rintro ⟨T,V,h,x,hx,all⟩ e
    exact actual_bot T V h x (e T V h x hx all)

theorem actual_compactness_simplified (Γ : Fm → Prop) :
    ActualSatisfiable.{u} Γ ↔
      ∀ L : List Fm, (∀ a, a ∈ L → Γ a) → ActualSatisfiable.{u} (fun a => a ∈ L) := by
  constructor
  · rintro ⟨T,V,h,x,hx,all⟩ L sub
    exact ⟨T,V,h,x,hx,fun f m => all f (sub _ m)⟩
  · intro fin
    apply (consistent_iff_realised_simplified.{u} Γ).1
    rintro ⟨L,sub,r⟩
    exact (consistent_iff_realised_simplified _).2 (fin L sub)
      ⟨L,fun _ m => m,r⟩

theorem local_consequence_compactness_simplified (Γ : Fm → Prop) (a : Fm) :
    LocalEntails.{u} Γ a ↔ ∃ L : List Fm, (∀ b,b∈L → Γ b) ∧
      LocalEntails.{u} (fun b => b∈L) a := by
  constructor
  · intro e
    obtain ⟨L,sub,r⟩ := (strong_completeness_simplified Γ a).2 e
    exact ⟨L,sub,(strong_completeness_simplified _ a).1 ⟨L,fun _ m => m,r⟩⟩
  · rintro ⟨L,sub,e⟩ T V h x hx all
    exact e T V h x hx (fun f m => all f (sub _ m))

end Ockhamist.Native
