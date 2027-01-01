import GeneralDeltaIP.Paper3.SpareLift
import GeneralDeltaIP.Paper3.SpareFinish
import GeneralDeltaIP.RouteRestrict.Results

/-! # Rooted sets and adjacent spares (Lemma 3.12) -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Signed Routing
open scoped Classical

theorem route_spares {V I : Type} [Fintype V] [Fintype I] {G : Net V}
    {C : I → Set V} {Z : Set V} {t : ℕ} (D : Set V) (ready : Ready G C Z)
    (cover : Covers D G C Z) (hz : 1 ≤ Z.ncard)
    (large : 3 * Z.ncard / 2 + t ≤ Fintype.card I) : WithSpares G Z t := by
  induction D using WellFounded.induction (show WellFounded
      (fun S T : Set V ↦ S.ncard < T.ncard) from (measure fun S : Set V ↦ S.ncard).wf)
      generalizing G C Z with
  | h D ih =>
    have nonempty := (Set.ncard_pos (Set.toFinite Z)).mp hz
    by_cases edge : ∃ u v b, G.adj u v b ∧ Eligible C Z u v
    · obtain ⟨u, v, b, adj, good⟩ := edge
      rcases contract G C Z D u v b ready cover adj good with
        ⟨A,B,tight,_,hit⟩ | ⟨child,sub,_⟩
      · have lt : (D ∩ B).ncard < D.ncard := by
          refine Set.ncard_lt_ncard ⟨Set.inter_subset_left,?_⟩
          intro incl
          have subset : Z ⊆ A ∩ B :=
            Set.subset_inter tight.1.2.1 ((cover.1.trans incl).trans Set.inter_subset_right)
          have eq : Z = A ∩ B := Set.eq_of_subset_of_ncard_le subset tight.2.le
          exact good.1 (eq.symm ▸ hit)
        obtain ⟨child, sub⟩ := restrict G C Z D A B ready cover tight
        exact reroot_spares ready.free tight nonempty
          (ih _ lt child sub (by rwa [tight.2]) (by rwa [tight.2]))
      have lt : (D ∩ {v}ᶜ).ncard < D.ncard := by
        refine Set.ncard_lt_ncard ⟨Set.inter_subset_left, ?_⟩
        exact fun incl ↦ (incl (cover.2.2 (G.symm adj))).2 rfl
      exact lift_spares adj good nonempty (ih _ lt child sub hz large)
    exact stopped_spares ready (fun u v b adj ok ↦ edge ⟨u,v,b,adj,ok⟩) large

theorem rootedSpares : RootedSpares := by
  intro V I _ _ G C Z t hz _ full free large
  have ready : Ready G C Z :=
    ⟨full.1, full.2.1, fun i ↦ .inl (full.2.2.1 i), fun i _ ↦ full.2.2.2 i, free⟩
  exact route_spares Set.univ ready ⟨Set.subset_univ _, fun _ ↦ Set.subset_univ _,
    fun _ _ _ _ ↦ Set.mem_univ _⟩ hz large

end GroupOptimization.GeneralDeltaIP.Paper.S3
