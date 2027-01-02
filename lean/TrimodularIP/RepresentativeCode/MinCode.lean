import TrimodularIP.RepresentativeCode.MinSpec
import TrimodularIP.Toolkit.StepCode

/-! # The two minimum-cost row programs used in Proposition 4.1 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical


open Toolkit Sites
namespace Minimum

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {V : ∀ u, Submodule ℝ (Fin (n u) → ℝ)}
    {C : ∀ u, Mat ℤ (n u) (m u)} {x h : ∀ u, Fin (n u) → ℤ}
    {a : ∀ u, Fin (n u) → ℝ}

theorem signedCode (hc : SP E (fun u ↦ .integerMatrix (C u)))
    (hk : SP E (fun u ↦ .idx (m u))) (hh : SP E (fun u ↦ .integerVector (h u)))
    (hp : SP E (fun u ↦ .mask (plus (a u)))) (hn : SP E (fun u ↦ .mask (negative (a u))))
    (hx : SP E (fun u ↦ .integerVector (x u))) (ht : ∀ u, (C u).IsTotallyUnimodular)
    (he : ∀ u, columns (C u) = V u)
    (ha : ∀ u, ∀ v ∈ V u, a u ⬝ᵥ v = realVec (h u) ⬝ᵥ v)
    (hb : ∀ u q, Circuits.Circuit (V u) q → |h u ⬝ᵥ q| ≤ 3) (hx' : ∀ u, 0 ≤ x u) :
    ∃ r : ∀ u, Fin (n u) → ℤ, SP E (fun u ↦ .integerVector (r u)) ∧
      ∀ u, Conforms (realVec (r u)) (a u) ∧
        (∀ v ∈ V u, realVec (r u) ⬝ᵥ v = realVec (h u) ⬝ᵥ v) ∧
        (∀ i, |r u i| ≤ 3) ∧ cost (realVec (r u)) (realVec (x u)) ≤ cost (a u) (realVec (x u)) := by
  have hw (u) := signed_exists (UnitSpace.of_columns (ht u))
    (h := h u) (a := a u) (by rw [he u]; exact ha u) (by rw [he u]; exact hb u) (hx' u)
  have ex (u) := (hw u).imp (fun _ h ↦ h.1)
  have h3 : SP E (fun _ ↦ .rat ((3 : ℤ) : ℚ)) :=
    (Run.const E 3).castQ.congr fun _ ↦ by norm_num
  refine ⟨_,solveCode hc hk hh hp hn h3 hx ht ex,fun u ↦ ?_⟩
  obtain ⟨hf,hm⟩ := solve_spec (ht u) (ex u) (by decide) (hx' u)
  obtain ⟨w,hw₁,hw₂⟩ := hw u
  exact ⟨permits_iff.mp hf.2.1,by rw [← he u]; exact rep_iff.mp hf.1,hf.2.2,
    (hm w hw₁).trans hw₂⟩

theorem magnitudeCode (hh : SP E (fun u ↦ .integerVector (h u))) :
    SP E (fun u ↦ .rat (magnitude (h u))) := by
  refine (hh.len.sumQ (x := fun u i ↦ ((|h u i|:ℤ):ℚ)) ?_).congr fun _ ↦ by simp [magnitude]
  intro D l hi
  exact absProgram (v := fun u : Steps n ↦ h u.1 u.2) ((hh.pull l).entry hi)

theorem absoluteCode (hc : SP E (fun u ↦ .integerMatrix (C u)))
    (hk : SP E (fun u ↦ .idx (m u))) (hh : SP E (fun u ↦ .integerVector (h u)))
    (hx : SP E (fun u ↦ .integerVector (x u))) (ht : ∀ u, (C u).IsTotallyUnimodular)
    (he : ∀ u, columns (C u) = V u) (hx' : ∀ u, 0 ≤ x u) :
    ∃ r : ∀ u, Fin (n u) → ℤ, SP E (fun u ↦ .integerVector (r u)) ∧
      ∀ u, (∀ v ∈ V u, realVec (r u) ⬝ᵥ v = realVec (h u) ⬝ᵥ v) ∧
        ∃ z ∈ V u, -realVec (x u) ≤ z ∧ z ≤ realVec (x u) ∧
          cost (realVec (r u)) (realVec (x u)) ≤ realVec (h u) ⬝ᵥ z := by
  have hw (u) := absolute (UnitSpace.of_columns (ht u)) (h u) (hx' u)
  have ex (u) := (hw u).imp (fun _ h ↦ h.1)
  refine ⟨_,solveCode hc hk hh hh.len.univ hh.len.univ (magnitudeCode hh) hx ht ex,fun u ↦ ?_⟩
  obtain ⟨hf,hm⟩ := solve_spec (ht u) (ex u) (magnitude_nonneg _) (hx' u)
  obtain ⟨w,hw₁,z,hz,hl,hu,hv⟩ := hw u
  rw [← he u]
  exact ⟨rep_iff.mp hf.1,z,hz,hl,hu,(hm w hw₁).trans_eq hv⟩

end Minimum

end GroupOptimization.TrimodularIP.RepresentativeCode
