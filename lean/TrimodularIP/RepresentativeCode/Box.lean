import TrimodularIP.RepresentativeCode.SectionCode
import TrimodularIP.Toolkit.Circuit

/-! # A symmetric box optimizer with a real optimality guarantee

At the returned integral solution a real improvement would contain an
improving conforming circuit. The ternary bound allows one integral step.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites Toolkit

variable {T : Mat ℤ m n} {x c z q : Fin n → ℤ} {y : Fin n → ℝ}

theorem conform_step (ht : T.IsTotallyUnimodular)
    (hz : InBox T 0 0 (-x) x z) (hl : -realVec x ≤ y) (hu : y ≤ realVec x)
    (hq : Circuits.Circuit (null T) q) (hc : Conforms (realVec q) (y - realVec z)) :
    InBox T 0 0 (-x) x (z+q) := by
  have h (i : Fin n) : -x i ≤ z i + q i ∧ z i + q i ≤ x i := by
    have h1 : -x i ≤ z i := hz.1 i
    have h2 : z i ≤ x i := hz.2.1 i
    have h3 : -(x i : ℝ) ≤ y i := hl i
    have h4 : y i ≤ (x i : ℝ) := hu i
    have hb := abs_le.mp ((UnitSpace.of_null ht).unit _ hq i)
    by_cases e : q i = 0
    · omega
    have hpos : 0 < (y i - z i) * (q i : ℝ) := hc.strict (i := i) (by simpa)
    rcases mul_pos_iff.mp hpos with h|h
    · have h5 : z i < x i := by exact_mod_cast (sub_pos.mp h.1).trans_le h4
      have h6 : 0 < q i := by exact_mod_cast h.2
      omega
    · have h5 : -x i < z i := by exact_mod_cast h3.trans_lt (sub_neg.mp h.1)
      have h6 : q i < 0 := by exact_mod_cast h.2
      omega
  have e : T *ᵥ (z+q) = 0 := by
    rw [mulVec_add,Toolkit.null_iff.mp hq.elementary.mem,add_zero]
    exact le_antisymm hz.2.2.2 hz.2.2.1
  exact ⟨fun i ↦ (h i).1,fun i ↦ (h i).2,e.ge,e.le⟩

theorem box_real (ht : T.IsTotallyUnimodular)
    (hz : BestBox T 0 0 (-x) x c z) (hy : y ∈ null T)
    (hl : -realVec x ≤ y) (hu : y ≤ realVec x) :
    realVec c ⬝ᵥ y ≤ realVec c ⬝ᵥ realVec z := by
  have he : realVec z ∈ null T := Toolkit.null_iff.mpr (le_antisymm hz.1.2.2.2 hz.1.2.2.1)
  obtain ⟨l,h⟩ := decomposition (UnitSpace.of_null ht).stable ((null T).sub_mem hy he)
  have aux (k : List (Term (Fin n))) (hk : ∀ t ∈ k, t ∈ l) : realVec c ⬝ᵥ total k ≤ 0 := by
    induction k with
    | nil => simp
    | cons t k ih =>
      obtain ⟨hp,hq,hc⟩ := h.terms t (hk _ List.mem_cons_self)
      have hn := hz.2 _ (conform_step ht hz.1 hl hu hq hc)
      rw [dotProduct_add] at hn
      have h0 : (c ⬝ᵥ t.dir : ℤ) ≤ 0 := by omega
      rw [total_cons,dotProduct_add,Term.value,dotProduct_smul,smul_eq_mul,realVec_dot]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le (by exact_mod_cast h0))
        (ih fun u hu ↦ hk _ (List.mem_cons_of_mem _ hu))
  have h0 := aux l (fun _ h ↦ h)
  rwa [h.sum,dotProduct_sub,sub_nonpos] at h0

theorem box_feasible (T : Mat ℤ m n) (hx : 0 ≤ x) :
    (boundedActivities (K := ℚ) T 0 0 (-x) x).Nonempty :=
  ⟨_,box_int_iff.mpr (show InBox T 0 0 (-x) x 0 from
    ⟨neg_nonpos.mpr hx,hx,(mulVec_zero _).ge,(mulVec_zero _).le⟩)⟩

def optimize (ht : T.IsTotallyUnimodular) (hx : 0 ≤ x) (c : Fin n → ℤ) :=
  optimum ht (box_feasible T hx) c

theorem optimize_spec (ht : T.IsTotallyUnimodular) (hx : 0 ≤ x) (c : Fin n → ℤ) :
    BestBox T 0 0 (-x) x c (optimize ht hx c) :=
  optimum_spec ht (box_feasible T hx) c

open GroupConstrainedIP.Certificates

theorem optimizeCode {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {T : ∀ u, Mat ℤ (m u) (n u)} {x c : ∀ u, Fin (n u) → ℤ}
    (hT : SP E (fun u ↦ .integerMatrix (T u)))
    (hX : SP E (fun u ↦ .integerVector (x u)))
    (hc : SP E (fun u ↦ .integerVector (c u)))
    (ht : ∀ u, (T u).IsTotallyUnimodular) (hx : ∀ u, 0 ≤ x u) :
    SP E (fun u ↦ .integerVector (optimize (ht u) (hx u) (c u))) :=
  boxProgram hT (zeroProgram hT.len) (zeroProgram hT.len) (negProgram hX) hX hc ht
    (fun u ↦ box_feasible _ (hx u))

end GroupOptimization.TrimodularIP.RepresentativeCode
