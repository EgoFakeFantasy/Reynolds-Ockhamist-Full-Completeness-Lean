import Ockhamist.RayReceiver
import Ockhamist.RaySupply

/-! Three exhaustive repairs: a cyclic core, a terminal zero component,
    or the complete strict cut, including *all* its good histories. -/
namespace Ockhamist.Rays
open Canonical Temporal Construction Cut Foundation
universe u
variable {M : Model.{u}}

variable {b : Line M} {d : Occ M}

def Repair (b : Line M) :=
  (∃ r : Ray M, r.path=b) ∨
  ∃ G : Graft M, G.stem=b ∧ Nonempty G.Supply ∧ ∃ y, G.keep y

/-- An upper cut whose omitted part stops strictly before the receiver,
    except possibly for a recurrent zero fibre. -/
theorem Receiver.cut (R : Receiver b d) (sat : DomainSaturated M) (ord : Ordered b)
    (A : Anchors M.tree) (n : Nat)
    (inside : ∀ {y}, A.up y → Sub (node d.x) (node y))
    (gap : ∀ x, b x → ∀ y, A.up y → Prior (M:=M) x.tag (n,y))
    (renew : ∀ x, b x → ∀ y, A.up y → x.d=node y →
      ∀ q : Occ M, node q.x=node y → ∃ z, A.up z ∧ M.tree.lt z y ∧ ColourEq z q.x)
    (late : ∀ q : Occ M, A.Touch q.h → Strict (node d.x) (node q.x) → A.up q.x)
    (edge : ∀ q : Occ M, A.Touch q.h → ¬A.up q.x → node q.x=node d.x →
      CofinalAt b (node d.x) ∧ ZeroAt (node d.x) (idx q)) : Repair b := by
  classical
  let G : Graft M := ⟨sat,b,ord,A.up,n,gap,renew⟩
  obtain ⟨y,py⟩ := A.ne
  refine .inr ⟨G,rfl,?_,y,A.picked_up py⟩
  have hit (g : G.Good) : A.Touch g.val := by
    obtain ⟨y,ky,gy⟩ := g.property.2
    exact ⟨⟨y,ky⟩,gy⟩
  have supply (g : G.Good) : Nonempty (G.Pay g.val) := by
    obtain ⟨a,ga⟩ := hit g
    let p : Occ M := ⟨a.val,g.val,g.property.1,ga⟩
    obtain ⟨P⟩ := R.pay p (inside a.property)
    have same (q : Occ M) (h : q.h=g.val) : idx q=idx p := idx_history h
    have divided (q : Occ M) (h : q.h=g.val) (no : ¬A.up q.x) :
        Strict (node q.x) (node d.x) ∨
          node q.x=node d.x ∧ CofinalAt b (node d.x) ∧ ZeroAt (node d.x) (idx p) := by
      have touch : A.Touch q.h := h.symm ▸ hit g
      have pre := A.touched_outside _ touch q.through no
      have low := time_sub sat (A.before_all pre a.property)
      have above := inside a.property
      by_cases ge : Sub (node d.x) (node q.x)
      · have le : Sub (node q.x) (node d.x) :=
          Classical.byContradiction fun bad => no (late q touch ⟨ge,bad⟩)
        have eq := sub_eq le ge
        obtain ⟨co,zz⟩ := edge q touch no eq
        exact .inr ⟨eq,co,same q h ▸ zz⟩
      · exact .inl ⟨(past_node_linear sat low above).resolve_right ge,ge⟩
    refine ⟨⟨g.property.1,A.upward,P.lab,P.here,P.forward,?_,P.past,?_,?_⟩⟩
    · intro x hx q h ky
      exact P.across x hx q (same q h) (inside ky)
    · intro q h no
      rcases divided q h no with low|⟨eq,co,zz⟩
      · exact P.low q (same q h) low
      · obtain ⟨x,hx,_⟩ := co.hit
        obtain ⟨z,hz,_,e⟩ := P.cofinal sat co zz x hx q (same q h) eq
        exact ⟨z,hz,e⟩
    · intro x hx q flow
      have qi := (flow_rank sat flow).1.symm.trans (P.index x hx)
      obtain ⟨v,pv,eq⟩ := idx_image sat qi (t:=q) rfl
      by_cases keep : A.up v.x
      · exact .inr ⟨v,pv.symm,keep,eq⟩
      have rank := node_colour sat (type_colour eq)
      rcases divided v pv.symm keep with low|⟨atD,co,zz⟩
      · exact .inl (P.future x hx q flow (rank ▸ low))
      · exact .inl (P.cofinal sat co zz x hx q qi (rank.symm.trans atD))
  refine ⟨⟨fun g => Classical.choice (supply g),?_⟩⟩
  intro g k sub
  apply Subtype.ext
  apply Attachment.hist_eq_of_sub
  intro x gx
  by_cases keep : A.up x
  · exact sub x keep gx
  · exact A.prefix_in _ (hit k) (A.touched_outside _ (hit g) gx keep)

theorem Receiver.ordinary (R : Receiver b d) (sat : DomainSaturated M) (ord : Ordered b)
    (no : ¬CofinalAt b (node d.x)) : Repair b := by
  obtain ⟨n,room⟩ := level_room ord R.upper no
  refine R.cut sat ord (cyclicAnchors sat d R.cycle) n (cyclic_inside sat d R.cycle) ?_ ?_ ?_ ?_
  · intro x hx y hy
    have xy := le_trans (R.upper x hx) (cyclic_inside sat d R.cycle hy)
    by_cases rev : Sub (node y) x.d
    · have xd := sub_eq (R.upper x hx) (le_trans (cyclic_inside sat d R.cycle hy) rev)
      exact .inr ⟨sub_eq xy rev,.inl (room x hx xd)⟩
    · exact .inl ⟨xy,rev⟩
  · intro x hx y hy eq q qn
    have yd := sub_eq (eq ▸ R.upper x hx : Sub (node y) (node d.x))
      (cyclic_inside sat d R.cycle hy)
    obtain ⟨z,zy,qz⟩ := core_colours_before sat d R.cycle ⟨y,hy⟩ q (qn.trans yd)
    exact ⟨z.val,z.property,zy,qz.symm⟩
  · intro q h lt
    exact (cyclic_trace_range sat d R.cycle _ h q.through).2 lt.1
  · intro q h out qn
    exact (out ((cyclic_trace_range sat d R.cycle _ h q.through).2
      (by rw [qn]; exact le_refl _))).elim

theorem Receiver.strict_cut (R : Receiver b d) (sat : DomainSaturated M) (ord : Ordered b)
    (co : CofinalAt b (node d.x)) (w : Occ M) (wd : node w.x=node d.x)
    (zero : ZeroAt (node d.x) (idx w)) (higher : ∃ y,w.h.val y ∧ Strict (node d.x) (node y)) :
    Repair b := by
  refine R.cut sat ord (strictAnchors w (node d.x) higher) 0
    (fun h => (strict_inside sat w _ higher h).1) ?_ ?_ ?_ ?_
  · intro x hx y hy
    exact .inl (le_lt (R.upper x hx) (strict_inside sat w _ higher hy))
  · intro x hx y hy eq
    exact ((strict_inside sat w _ higher hy).2 (eq ▸ R.upper x hx)).elim
  · intro q h lt
    exact (strict_trace_range sat w _ higher _ h q.through).2 lt
  · rintro q ⟨y,qy⟩ _ _
    obtain ⟨a,⟨wa,da⟩,ay⟩ := y.property
    have qa : q.h.val a := ay.elim (fun e => e ▸ qy) (fun lt => ancestor_mem q.h lt qy)
    exact ⟨co,wd ▸ zero_of_shared_above sat w q (wd.symm ▸ zero) a wa qa (wd.symm ▸ da)⟩

/-- No trace is directly accepted on the basis of a zero fibre alone. -/
theorem Receiver.repair (R : Receiver b d) (sat : DomainSaturated M) (ord : Ordered b)
    (zeros : ∀ t : Occ M, Before t.x t.x → ∃ w : Occ M, node w.x=node t.x ∧
      ZeroAt (node t.x) (idx w)) : Repair b := by
  classical
  by_cases co : CofinalAt b (node d.x)
  · obtain ⟨w,wd,zero⟩ := zeros d R.cycle
    by_cases higher : ∃ y, w.h.val y ∧ Strict (node d.x) (node y)
    · exact R.strict_cut sat ord co w wd zero higher
    · obtain ⟨P⟩ := R.pay w (by rw [wd]; exact le_refl _)
      have stop (q : Occ M) (qi : idx q=idx w) : Sub (node q.x) (node d.x) := by
        obtain ⟨v,wv,e⟩ := idx_image sat qi (t:=q) rfl
        have wvx : w.h.val v.x := wv ▸ v.through
        have eq := node_colour sat (type_colour e)
        rw [← eq,← wd]
        rcases w.h.property.1 w.through wvx with h|h|h
        · rw [h]; exact le_refl _
        · exact Classical.byContradiction fun bad => higher
            ⟨v.x,wvx,wd ▸ (show Strict (node w.x) (node v.x) from ⟨time_sub sat h,bad⟩)⟩
        · exact time_sub sat h
      exact .inl ⟨P.finish sat ord co zero stop,rfl⟩
  · exact R.ordinary sat ord co

end Ockhamist.Rays
