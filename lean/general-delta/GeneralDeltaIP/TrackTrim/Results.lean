import GeneralDeltaChallenges.TrackGuard
import GeneralDeltaIP.TrackMesh.Results

/-! # Collapsing the periphery of a rectangular mesh -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

private theorem trimBands (m n d : ℕ) (h : 2*d ≤ m) :
    Bands m n (m - 2*d) (fun x _ ↦ min (m - 2*d) (x - d)) := by
  constructor
  · intro x hx x' hx' y hy le
    omega
  · intro x hx y hy
    exact min_le_left _ _
  · intro i hi y hy
    exact ⟨i + d, by omega, by omega⟩
  · intro i hi y hy
    exact ⟨i + d, by omega, by omega⟩

theorem trim : Trim := by
  intro E V R a z m n d S x u v hm hn bounds placed
  obtain ⟨F, mesh, fixed, move, outer⟩ := placed
  let clip (s : ℕ × ℕ) := (min (m - 2*d) (s.1 - d), min (n - 2*d) (s.2 - d))
  refine ⟨fun b ↦ clip ∘ F b, ?_, fun b y hy ↦ congrArg clip (fixed b y hy), ?_, ?_⟩
  · intro b
    have cols := coarsen a z m n _ _ _ _ (mesh b) (trimBands m n d hm)
    have rows := coarsen a z n _ _ _ _ _ (reverse a z _ _ _ _ cols) (trimBands n _ d hn)
    exact reverse a z _ _ _ _ rows
  · intro b i
    have limits := bounds i
    simp only [Function.comp_apply, move, clip, Prod.mk.injEq]
    split_ifs <;> omega
  intro b y hy
  have near := outer b y hy
  simp only [Function.comp_apply, Periphery, clip] at near ⊢
  omega

end GroupOptimization.GeneralDeltaIP.Tracks
