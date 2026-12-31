import GeneralDeltaIP.RouteFinish.Results
import GeneralDeltaIP.RouteContract.Results
import GeneralDeltaIP.RouteRestrict.Results
import GeneralDeltaIP.RouteCross.Results

/-! # A complete rooted model with additional branches -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}

theorem routeReady [Fintype V] [Fintype I] (D : Set V)
    (ready : Ready G C Z) (domain : Covers D G C Z)
    (large : 2*Z.ncard + t ≤ Fintype.card I) : Routed G Z t := by
  induction D using WellFounded.induction (show WellFounded
      (fun S T : Set V ↦ S.ncard < T.ncard) from (measure fun S : Set V ↦ S.ncard).wf) generalizing G C Z with
  | h D ih =>
    by_cases edge : ∃ u v b, G.adj u v b ∧ Eligible C Z u v
    · obtain ⟨u,v,b,adj,good⟩ := edge
      rcases contract G C Z D u v b ready domain adj good with
        ⟨A,B,tight,_,hit⟩|⟨child,sub,lift⟩
      · have lt : (D ∩ B).ncard < D.ncard := by
          refine Set.ncard_lt_ncard ⟨Set.inter_subset_left,?_⟩
          intro incl
          have subset : Z ⊆ A ∩ B :=
            Set.subset_inter tight.1.2.1 ((domain.1.trans incl).trans Set.inter_subset_right)
          have eq : Z = A ∩ B := Set.eq_of_subset_of_ncard_le subset tight.2.le
          exact good.1 (eq.symm ▸ hit)
        obtain ⟨child,sub⟩ := restrict G C Z D A B ready domain tight
        exact reroot G C Z A B ready.free tight t (ih _ lt child sub (by rw [tight.2]; exact large))
      have lt : (D ∩ {v}ᶜ).ncard < D.ncard := by
        refine Set.ncard_lt_ncard ⟨Set.inter_subset_left,?_⟩
        exact fun incl ↦ (incl (domain.2.2 (G.symm adj))).2 rfl
      exact lift t (ih _ lt child sub large)
    exact finish G C Z t ready large fun u v b adj ok ↦ edge ⟨u,v,b,adj,ok⟩

theorem routeAll : RouteAll := by
  intro V I _ _ G C Z t full free large
  have ready : Ready G C Z :=
    ⟨full.1,full.2.1,fun i ↦ .inl (full.2.2.1 i),fun i _ ↦ full.2.2.2 i,free⟩
  exact routeReady Set.univ ready ⟨Set.subset_univ _,fun _ ↦ Set.subset_univ _,
    fun _ _ _ _ ↦ Set.mem_univ _⟩ large

end GroupOptimization.GeneralDeltaIP.Routing
