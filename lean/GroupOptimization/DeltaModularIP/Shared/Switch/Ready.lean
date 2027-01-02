import GroupOptimization.DeltaModularIP.Shared.Switch.Star
import GroupOptimization.DeltaModularIP.Shared.Switch.TestBasis
import GroupOptimization.DeltaModularIP.Shared.TableRegion.TableLocal

/-! # Localizing an excluded-clique display under the geometric dichotomy -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open TableRegion PotentialTable

theorem localize :
    open Relations Replication in
    open BoxGrid Subdivision in
    open TableEdit TableCut in
    ∀ m, ∃ h n s, ∀ {F V W C E : Type} [Fintype F] [Fintype V] [Fintype W] [Fintype C] [Fintype E]
      (U : Relations.Rel F E) (a z : E → V)
      (own : V → W) (ok deep : Set W) (near : W → W → Prop) (col : W → C) (k : ℕ) (o : V),
      U.map (marks F E) = tension (ZMod 2) a z → ¬ HasMinor U (Clique.gradient m) →
      Coloring near col → own o ∉ ok → Ready a z own ok deep near h n s k →
        ∃ (H : Type) (_ : Fintype H) (T : Relations.Rel F V) (t : F → H) (B : Set W),
          Faithful T ∧ EvenMarks T ∧ B.ncard ≤ Fintype.card (C × C) * (4*k) ∧
          distance U (display a z T) ≤ localCost k (Fintype.card (C × C)) ∧
          Localized T t own ok deep near B := by
  intro m
  obtain ⟨h,n,s,ban⟩ := obstruct m
  refine ⟨h,n,s,?_⟩
  intro F V W C E _ _ _ _ _ U a z own ok deep near col k o proj noClique colors outside geom
  obtain ⟨faith,_,even,back⟩ := recovery a z U proj
  apply displayEdit U a z own ok deep near col k o proj colors outside
  exact basisTest m h n s ban a z _ own ok deep near k faith even
    (by rw [back]; exact noClique) geom

end GroupOptimization.DeltaModularIP.Shared.Switch

end
