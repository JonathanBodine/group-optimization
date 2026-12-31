import GeneralDeltaChallenges.WallRegionBelt
import GeneralDeltaIP.PerimeterBox.Results

/-! # The four overlapping strips of a square annulus -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Tracks Wall Perimeter

theorem belt : Belt := by
  intro r u c hu deep w step
  unfold WallRegion.depth at deep
  let L := col c - 6*u
  let R := col c + 6*u
  let B := row c - 6*u
  let T := row c + 6*u
  have point (x y : ℕ) (hx : L ≤ x ∧ x ≤ R) (hy : B ≤ y ∧ y ≤ T) :
      ∃ v : Site r, col v = x ∧ row v = y := by
    apply (wallPoints r).2.1
    unfold Point
    dsimp [L,R,B,T] at hx hy
    split_ifs <;> omega
  have lr : L ≤ R := by unfold L R; omega
  have bt : B ≤ T := by unfold B T; omega
  obtain ⟨sw,swx,swy⟩ := point L B ⟨le_rfl,lr⟩ ⟨le_rfl,bt⟩
  obtain ⟨se,sex,sey⟩ := point R B ⟨lr,le_rfl⟩ ⟨le_rfl,bt⟩
  obtain ⟨nw,nwx,nwy⟩ := point L T ⟨le_rfl,lr⟩ ⟨bt,le_rfl⟩
  have strip (l h b d : ℕ) (bounds : L ≤ l ∧ l+3 ≤ h ∧ h ≤ R ∧ B ≤ b ∧ b ≤ d ∧ d ≤ T)
      (side : h + 2*u < col c ∨ col c + 2*u < l ∨ d + 2*u < row c ∨ row c + 2*u < b) :
      ∀ p ∈ box (col (r := r)) row l h b d, ∀ q ∈ box col row l h b d, w p = w q := by
    dsimp [L,R,B,T] at bounds
    have sub : box (col (r := r)) row l h b d ⊆ ring c (2*u) (6*u) := by
      intro v hv
      simp only [box,ring,Set.mem_ofPred_eq,far,within,close] at hv ⊢
      omega
    exact rectTied r l h b d (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) w (fun i a z ↦ step i (sub a) (sub z))
  have bottom := strip L R B (row c - 2*u - 1) (by unfold L R B T; omega) (by omega)
  have left := strip L (col c - 2*u - 1) B T (by unfold L R B T; omega) (by omega)
  have right := strip (col c + 2*u + 1) R B T (by unfold L R B T; omega) (by omega)
  have top := strip L R (row c + 2*u + 1) T (by unfold L R B T; omega) (by omega)
  have across : w se = w sw := by
    apply bottom <;> simp only [box,Set.mem_ofPred_eq] <;> unfold L R B T at * <;> omega
  have up : w nw = w sw := by
    apply left <;> simp only [box,Set.mem_ofPred_eq] <;> unfold L R B T at * <;> omega
  refine ⟨w sw,fun v hv ↦ ?_⟩
  simp only [ring,Set.mem_ofPred_eq,far,within,close] at hv
  have cases : col v + 2*u < col c ∨ col c + 2*u < col v ∨
      row v + 2*u < row c ∨ row c + 2*u < row v := by omega
  rcases cases with h|h|h|h
  · apply left <;> simp only [box,Set.mem_ofPred_eq] <;> unfold L R B T at * <;> omega
  · refine (right v ?_ se ?_).trans across <;> simp only [box,Set.mem_ofPred_eq] <;>
      unfold L R B T at * <;> omega
  · apply bottom <;> simp only [box,Set.mem_ofPred_eq] <;> unfold L R B T at * <;> omega
  refine (top v ?_ nw ?_).trans up <;> simp only [box,Set.mem_ofPred_eq] <;>
    unfold L R B T at * <;> omega

end GroupOptimization.GeneralDeltaIP.WallRegion
