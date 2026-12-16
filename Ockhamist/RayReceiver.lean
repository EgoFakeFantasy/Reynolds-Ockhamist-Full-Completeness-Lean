import Ockhamist.RayPrefix

/-! The exact pre-boundary past and the partial future on an omitted
    history, for any receiving parameter. -/
namespace Ockhamist.Rays
open Canonical Temporal Construction Cut Foundation
universe u
variable {M : Model.{u}}

variable {K : Family M}

/-- Single-history receiver contract, expressed entirely in the source. -/
structure Receiver (b : Line M) (d : Occ M) : Prop where
  cycle : Before d.x d.x
  upper : ∀ x, b x → Sub x.d (node d.x)
  pay : ∀ q : Occ M, Sub (node d.x) (node q.x) → Nonempty (Prefix b (node d.x) (idx q))

theorem Stage.receiver (S : Stage K) (sat : DomainSaturated M)
    (h : S.tree.Hist) (bad : ¬S.model.allowed h) (ne : ∃ x, h.val x) :
    ∃ d, Receiver (S.trace h) d := by
  have s := S.saturated sat
  obtain ⟨d,cy,lub,_⟩ := omitted_receiver s h bad ne
  have de := S.read_node d
  refine ⟨S.read d,(S.before sat d d).1 cy,?_,?_⟩
  · rintro x ⟨a,hx⟩
    rw [de]
    exact (S.order sat ⟨x,a⟩ d.x).1 (lub.1 _ hx)
  intro q qd
  obtain ⟨r,rd,ri⟩ := component_at sat q (S.read d).x qd
  obtain ⟨v,rv⟩ := S.surj r
  have same : node v.x = node d.x := (S.eqrank sat _ _).2 (by
    rw [← S.read_node v,← S.read_node d,rv,rd])
  have vc : Before v.x v.x := before_in_cyclic s cy same same
  obtain ⟨t,tv,tn,init⟩ := initial_kernel s v vc
  have td := tn.trans same
  have ti : idx (S.read t)=idx q :=
    ((S.index sat t v).1 (idx_history tv)).trans (rv.symm ▸ ri)
  have et : node (S.read d).x = t.x.val.d := de.trans ((S.eqrank sat _ _).1 td).symm
  have path := path_of_lub s (h:=h) (D:=node t.x) (by rw [td]; exact lub)
  let pt (x : Point M) (b : S.trace h x) : S.tree.Moment := ⟨x,b.choose⟩
  have total (x : Point M) (b : S.trace h x) :
      ∃ u, Boundary h t (pt x b) u := boundary_total s t init path b.choose_spec
  let lab (x : Point M) (b : S.trace h x) := (total x b).choose
  have bd (x) (b : S.trace h x) : Boundary h t (pt x b) (lab x b) := (total x b).choose_spec
  have loc (x) (b : S.trace h x) : (S.read (lab x b)).x=x.y :=
    (S.here _).trans (congrArg (fun z : S.tree.Moment => z.val.y) (bd x b).here)
  have param (x) (b : S.trace h x) : idx (S.read (lab x b))=idx q :=
    ((S.index sat _ _).1 ((bd x b).idx_eq s)).trans ti
  have useLabel (x : S.tree.Moment) (bx : h.val x) (u a : Occ S.model)
      (bu : Boundary h t x u) (eu : SameType u a) :
      SameType (S.read (lab x.val (S.trace_here bx))) (S.read a) :=
    S.same (fun f => (boundary_unique s path (bd x.val (S.trace_here bx)) bu f).trans (eu f)) sat
  have low (a : Occ S.model) (lt : Strict (node (S.read a).x) (node (S.read d).x)) :
      Strict (node a.x) (node t.x) :=
    (S.ltRank sat _ _).2 (by rw [S.read_node a,et] at lt; exact lt)
  refine ⟨⟨fun x b => S.read (lab x b),loc,param,?_,?_,?_,?_,?_⟩⟩
  · intro x hx y hy xy
    exact (S.flow sat _ _).1 (bound_flow s path (bd x hx) (bd y hy) hy.choose_spec xy)
  · intro x hx a ax
    obtain ⟨v,rfl⟩ := S.surj a
    obtain ⟨z,hz,zx,u,bu,eq⟩ := bound_past s init path (bd x hx) hx.choose_spec v
      ((S.flow sat _ _).2 ax)
    exact ⟨z.val,S.trace_here hz,zx,useLabel z hz u v bu eq⟩
  · intro a ai ad
    obtain ⟨v,rfl⟩ := S.surj a
    obtain ⟨z,hz,u,bu,eq⟩ := mark_range s path t v rfl
      ((S.index sat _ _).2 (ai.trans ti.symm)) (low v ad)
    exact ⟨z.val,S.trace_here hz,useLabel z hz u v (.below bu) eq⟩
  · intro x hx a xa ad
    obtain ⟨v,rfl⟩ := S.surj a
    obtain ⟨z,hz,xz,u,bu,eq⟩ := bound_future_below s path (bd x hx) hx.choose_spec v
      ((S.flow sat _ _).2 xa) (low v ad)
    exact ⟨z.val,S.trace_here hz,xz,useLabel z hz u v bu eq⟩
  · intro x hx a ai ad
    obtain ⟨v,rfl⟩ := S.surj a
    have tv : Flow t v := (init.all_future v).2 ⟨(S.index sat _ _).2 (ti.trans ai.symm),
      (S.order sat _ _).2 (by rw [et,S.read_node v] at ad; exact ad)⟩
    apply (S.flow sat _ _).1
    cases bd x hx with
    | below m =>
      have low' := mark_low path.upper m
      have lt : Strict (node (lab x hx).x) (node t.x) := by rw [m.here]; exact low'
      exact flow_trans (flow_strict s m.parameter lt) tv
    | cap _ _ c => exact flow_trans c.2 tv

variable {b : Line M} {D : Node M} {i : TimeIndex M}

/-- With zero at this very parameter, recurrent colours give the whole
    boundary fibre in the strict future of every point of the trace. -/
theorem Prefix.cofinal (P : Prefix b D i) (sat : DomainSaturated M)
    (cof : CofinalAt b D) (zero : ZeroAt D i)
    (x : Point M) (hx : b x) (q : Occ M) (qi : idx q=i) (qd : node q.x=D) :
    ∃ z, ∃ hz : b z, Lt x z ∧ SameType (P.lab z hz) q := by
  obtain ⟨z,hz,xz,col⟩ := cof.often x hx q qd
  have eq : ColourEq (P.lab z hz).x q.x := by rw [P.here]; exact col
  have nd := (node_colour sat eq).trans qd
  exact ⟨z,hz,xz,same_colour_same_core sat eq (zero _ _ (P.index z hz) qi nd qd)
    (zero _ _ qi (P.index z hz) qd nd)⟩

/-- A cofinal zero trace can be accepted directly only when its parameter
    has no higher node. -/
noncomputable def Prefix.finish (P : Prefix b D i) (sat : DomainSaturated M)
    (ord : Ordered b) (cof : CofinalAt b D) (zero : ZeroAt D i)
    (stop : ∀ q, idx q=i → Sub (node q.x) D) : Ray M where
  path := b
  ord := ord
  lab := P.lab
  here := P.here
  forward := fun {_ _} hx hy => P.forward _ hx _ hy
  past := P.past
  future x hx q flow := by
    have qi := (flow_rank sat flow).1.symm.trans (P.index x hx)
    have le := stop q qi
    by_cases rev : Sub D (node q.x)
    · exact P.cofinal sat cof zero x hx q qi (sub_eq le rev)
    · exact P.future x hx q flow ⟨le,rev⟩

end Ockhamist.Rays
