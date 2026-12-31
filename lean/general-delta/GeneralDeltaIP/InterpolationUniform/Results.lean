import GeneralDeltaIP.InterpolationTransport.Results
import GeneralDeltaIP.InterpolationMinimal.Results

/-! # A uniform choice between sparse differences and laminar supports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem uniform_of_tables (tables : BetweenTables) : Uniform := by
  intro I J L _ _ _ W H d k ker alt
  by_cases all : ∀ D, chart W D → low W (d.comp H) D k
  · exact Or.inl all
  push Not at all
  right
  intro R start w base
  obtain ⟨D,minimal⟩ := findMinimal W (d.comp H) R k start all
  have lam := (alt D minimal.stop).resolve_left minimal.fail
  choose! v mem unit using (onUnits W D).mp minimal.stop.2
  have idn : IdentityRows W D v := ⟨minimal.stop,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  obtain ⟨l,fixed,moved⟩ := relabel W D R minimal.stop start
  have bound := tables W (d.comp H) D R k minimal v w idn base l fixed moved
  rw [uniformBound, Nat.add_assoc]
  refine pullLaminar (H ∘ v) (H ∘ w) D R l _ _ (lam v idn) ?_
  refine le_trans (liftRank _ _ d ker) ?_
  have eq : (d ∘ fun i : R ↦ (H ∘ w) i.val - (H ∘ v) (l i).val) =
      (fun i : R ↦ d (H (w i.val)) - d (H (v (l i).val))) := by
    funext i
    exact map_sub d _ _
  rw [eq]
  exact Nat.add_le_add_right bound 1

theorem uniform : Uniform := uniform_of_tables betweenTables

end GroupOptimization.GeneralDeltaIP.Interpolation
