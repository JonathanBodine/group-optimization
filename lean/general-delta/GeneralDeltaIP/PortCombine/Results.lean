import GeneralDeltaChallenges.PortMatch
import GeneralDeltaIP.Binary.Duality

/-! # Reconciling two choices of signs and passing to perpendiculars -/

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Binary
open scoped Classical

variable {ι : Type} {K R : Submodule ℚ (ι → ℚ)} {X : Set ι}

private theorem twice (X : Set ι) (x : ι → ℚ) :
    PortSign.flip X (PortSign.flip X x) = x := by
  funext i
  by_cases hi : i ∈ X <;> simp [PortSign.flip,hi]

private theorem preserves (h : ∀ x ∈ K, X.indicator x ∈ K) : Matches X K K := by
  have into (x) (hx : x ∈ K) : PortSign.flip X x ∈ K := by
    have eq : PortSign.flip X x = x - (2 : ℚ) • X.indicator x := by
      funext i
      by_cases hi : i ∈ X <;> simp [PortSign.flip,hi]
      ring
    rw [eq]
    exact K.sub_mem hx (K.smul_mem _ (h x hx))
  intro x
  refine ⟨into x,fun hx ↦ ?_⟩
  simpa only [twice] using into _ hx

theorem combineOf (s : StablePair) : Combine := by
  intro ι _ K R U V f g X Y linkedK tri eq sub left right
  subst R
  let Z := (X \ Y) ∪ (Y \ X)
  have changeX (x : ι → ℚ) : PortSign.flip X (PortSign.flip Z x) = PortSign.flip Y x := by
    funext i
    by_cases a : i ∈ X <;> by_cases b : i ∈ Y <;> simp [PortSign.flip,Z,a,b]
  have changeY (x : ι → ℚ) : PortSign.flip Y (PortSign.flip Z x) = PortSign.flip X x := by
    rw [← changeX,twice]
  have inc : silent K f g ≤ inactive K Z := by
    intro x hx
    have mem : PortSign.flip Z x ∈ K := by
      rw [left,changeX]
      exact sub ((right x).mp hx)
    refine ⟨hx.1,?_⟩
    have eq : Z.indicator x = (1/2 : ℚ) • (x - PortSign.flip Z x) := by
      funext i
      by_cases hi : i ∈ Z <;> simp [PortSign.flip,hi]
      ring
    rw [eq]
    exact K.smul_mem _ (K.sub_mem hx.1 mem)
  rcases s linkedK tri inc with all|stable
  · have keep : Matches Z K K := preserves fun x hx ↦
      (show x ∈ inactive K Z by rwa [all]).2
    refine ⟨Y,fun x ↦ ?_,right⟩
    exact (keep x).trans (by rw [left,changeX])
  refine ⟨X,left,fun x ↦ ?_⟩
  exact (preserves stable x).trans (by rw [right,changeY])

theorem dualMatch [Fintype ι] (h : Matches X K R) : Matches X (dual K) (dual R) := by
  have adj (x y : ι → ℚ) : x ⬝ᵥ PortSign.flip X y = PortSign.flip X x ⬝ᵥ y := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ X <;> simp [PortSign.flip,hi]
  intro y
  rw [mem_dual,mem_dual]
  constructor
  · intro hy x hx
    rw [adj]
    exact hy _ ((h _).mpr (by rwa [twice]))
  intro hy x hx
  simpa only [adj,twice] using hy _ ((h x).mp hx)

end GroupOptimization.GeneralDeltaIP.PortSign
