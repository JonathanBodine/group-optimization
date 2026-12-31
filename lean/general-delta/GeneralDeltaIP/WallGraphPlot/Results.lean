import GeneralDeltaChallenges.WallGraphPatch

/-! # Separated rectangles along a translated wall's diagonal -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks

theorem plot_of_coordinates (read : PatchRead) (chart : Coordinates) : Plot := by
  intro n r l
  let step := l + r + 4
  refine ⟨r + 4 + n*step + 2*l + r + 4, ?_⟩
  intro M V a b X h g t W R large high aligned
  let i (k : Fin n) := t + r + 4 + k.val * step
  have room (k : Fin n) : t + r + 4 ≤ i k ∧ i k + 2*l + r + 4 ≤ t + g := by
    have bound := Nat.mul_le_mul_right step k.isLt.le
    unfold i
    omega
  have gap (k j : Fin n) (lt : k < j) : i k + l + r < i j := by
    have bound := Nat.mul_le_mul_right step (show k.val + 1 ≤ j.val from lt)
    rw [Nat.succ_mul] at bound
    unfold i
    unfold step at *
    omega
  obtain ⟨values, _, contains⟩ := chart a b X h g t t W R aligned
  have bounds (k : Fin n) (x : Tracks.Mark R.d)
      (hit : R.nodes x ∈ patch W (i k) (i k) l) :
      i k < t + col (owner R.d x) ∧ t + col (owner R.d x) ≤ i k + 2*l ∧
      i k < t + row (owner R.d x) ∧ t + row (owner R.d x) ≤ i k + l := by
    obtain ⟨z, hz⟩ := aligned.sub (Set.mem_range_self x)
    rw [← hz, read] at hit
    obtain ⟨cx, cy⟩ := values x z hz.symm
    rwa [cx, cy] at hit
  refine ⟨i, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k v hv
    obtain ⟨z, rfl⟩ := Set.image_subset_range _ _ hv
    have hit := (read a b X h W (i k) (i k) l z).mp hv
    have margin := room k
    apply contains <;> omega
  · intro k x hit
    have pos := bounds k x hit
    have margin := room k
    unfold inside
    omega
  · intro k j x y hx hy near
    have first := bounds k x hx
    have second := bounds j y hy
    unfold far within close at near
    rcases lt_trichotomy k j with lt | eq | lt
    · have apart := gap k j lt
      omega
    · exact eq
    have apart := gap j k lt
    omega
  intro k
  have margin := room k
  omega

end GroupOptimization.GeneralDeltaIP.WallGraph
