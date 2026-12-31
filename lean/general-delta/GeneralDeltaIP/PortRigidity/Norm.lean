import GeneralDeltaChallenges.PortRigidity
import GeneralDeltaIP.PortSplice.Results

/-! # The three unoriented directions have the same quadratic norm -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

private theorem three {u v c : ℚ} (hu : u = 0 ∨ |u| = |c|)
    (hv : v = 0 ∨ |v| = |c|) (hd : u-v = 0 ∨ |u-v| = |c|) (ne : ¬ (u = 0 ∧ v = 0)) :
    u^2 + v^2 - u*v = c^2 := by
  simp only [abs_eq_abs] at hu hv hd
  rcases hu with h|h|h <;> rcases hv with k|k|k <;>
    first | (rw [h,k]; ring1) | (exfalso; apply ne; rcases hd with d|d|d <;> constructor <;> linarith)

theorem triangularNorm : TriangularNorm := by
  intro ι _ K f g tri x atx nz i hi
  exact three (tri.1 x atx i hi) (tri.2.1 x atx i hi) (tri.2.2 x atx i hi)
    (fun h ↦ nz ⟨atx.1,h⟩)

private theorem parallelogram {u v p q a : ℚ}
    (first : (u+p)^2 + (v+q)^2 - (u+p)*(v+q) = u^2 + v^2 - u*v)
    (second : (u+a*p)^2 + (v+a*q)^2 - (u+a*p)*(v+a*q) = u^2 + v^2 - u*v)
    (both : (u+p+a*p)^2 + (v+q+a*q)^2 - (u+p+a*p)*(v+q+a*q) = u^2 + v^2 - u*v)
    (ne : ¬ (p = 0 ∧ q = 0)) : a = 0 := by
  have eq : a * (p^2 + q^2 + (p-q)^2) = 0 := by linear_combination both - first - second
  exact (mul_eq_zero.mp eq).resolve_right fun h ↦ ne
    ⟨by nlinarith [sq_nonneg p,sq_nonneg q,sq_nonneg (p-q)],
     by nlinarith [sq_nonneg p,sq_nonneg q,sq_nonneg (p-q)]⟩

theorem rigid : Rigid := by
  intro ι _ K H f g inc sub dim x p q hp hq first second both
  by_cases h : p ∈ silent K f g
  · exact Or.inl h
  right
  obtain ⟨a,ha⟩ := normalize inc dim hp h hq
  have fe : f q = a * f p := by simpa [sub_eq_zero] using
    (show f (q - a • p) = 0 from ha.2.1)
  have ge : g q = a * g p := by simpa [sub_eq_zero] using
    (show g (q - a • p) = 0 from ha.2.2)
  simp only [sizeSq,map_add,fe,ge] at first second both
  have z := parallelogram first second both (fun w ↦ h ⟨sub hp,w⟩)
  rw [z,zero_smul,sub_zero] at ha
  exact ha

end GroupOptimization.GeneralDeltaIP.PortSign
