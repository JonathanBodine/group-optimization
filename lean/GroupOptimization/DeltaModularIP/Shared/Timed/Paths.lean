import GroupOptimization.DeltaModularIP.Shared.Jump.Extraction
import GroupOptimization.DeltaModularIP.Shared.Timed.Band

/-! # Reducing the bordered width bound to exclusion of admissible paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Timed

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

theorem fromPaths_of_repeat (extend : (
    ∀ {S T : Type} [Fintype S] [Fintype T] {h d t : ℕ}
      (B : Band (Fin (d+1)) (Fin d) S T),
      Fintype.card S ≤ h → Fintype.card T ≤ h → Jump.path B → valid (tile B t) →
      ∃ D : Band (Fin (d+1)) (Fin d) (Fin h) (Fin h), Jump.path D ∧ valid (tile D t))) (chooseOne : (
    ∀ h d : ℕ, (∀ t, ∃ B : Band (Fin (d+1)) (Fin d) (Fin h) (Fin h),
      Jump.path B ∧ valid (tile B t)) →
      ∃ B : Band (Fin (d+1)) (Fin d) (Fin h) (Fin h), Jump.path B ∧ enough B))
    (read : (
    ∀ {I J S T : Type} (B : Band I J S T), enough B → admissible (fromBand B))) (paths : (
    ∀ {S T : Type} {d : ℕ} (B : Band (Fin (d+1)) (Fin d) S T),
      Jump.path B → path (fromBand B))) :
    PathBound → Border.Bounded := by
  intro bound h _
  obtain ⟨r,small⟩ := bound h
  let d := r + 2
  have obstacle : ∃ t, ¬∃ B : Band (Fin (d+1)) (Fin d) (Fin h) (Fin h),
      Jump.path B ∧ valid (tile B t) := by
    by_contra all
    have many (t : ℕ) : ∃ B : Band (Fin (d+1)) (Fin d) (Fin h) (Fin h),
        Jump.path B ∧ valid (tile B t) := by
      by_contra bad
      exact all ⟨t,bad⟩
    obtain ⟨B,hpath,freq⟩ := chooseOne h d many
    have size : d ≤ r := small (fromBand B) (by simp) (by simp) (paths B hpath) (read B freq)
    unfold d at size
    omega
  obtain ⟨t,fail⟩ := obstacle
  obtain ⟨w,find⟩ := Jump.extraction h d t (by unfold d; omega)
  refine ⟨w,?_⟩
  intro R C S T _ _ _ _ A hs ht good
  apply le_of_not_gt
  intro wide
  obtain ⟨p,q,B,ip,iq,eq,bpath⟩ := find A hs ht good wide
  exact fail (extend B hs ht bpath (uniformValid A B p q good ip iq eq))

end GroupOptimization.DeltaModularIP.Shared.Timed

end

/-! # From the path bound to the bordered width bound -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Timed

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem fromPaths :
    open Relations Border Track in
    PathBound → Border.Bounded := fromPaths_of_repeat pad chooseBand readBand readPath

end GroupOptimization.DeltaModularIP.Shared.Timed

end
