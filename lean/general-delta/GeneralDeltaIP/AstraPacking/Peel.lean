import GeneralDeltaChallenges.AstraPackingMarked
import TrimodularIP.Toolkit.Circuit
import GroupOptimization.Circuits.Bound
import GroupOptimization.Circuits.Duality

/-! # Peeling a marked primitive circuit preserves the support bound -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

namespace Marks
variable {p d : ℕ} {w : ℝ} {a : Fin r → ℤ} {c z q : Fin N → ℤ}

open Circuits TrimodularIP.Representatives TrimodularIP.Toolkit

theorem entry (hT : Full Tᵀ) (hq : Circuit (null T) q) (j : Fin N) :
    (q j).natAbs ≤ normHeight Tᵀ := by
  apply (circuit_bound (stable_null T) hq j).trans
  change mu _ ≤ height Tᵀ
  rw [← hT.mu_eq,mu_orth (stable_columns Tᵀ),orth_columns,transpose_transpose]

def live (q : Fin N → ℤ) := univ.filter fun j ↦ q j ≠ 0

theorem peel (hq : 0 ≤ q) (nz : q ≠ 0) (hz : 0 ≤ z) (sub : live q ⊆ live z) :
    ∃ i ∈ live q, 0 ≤ q i • z - z i • q ∧ live (q i • z - z i • q) ⊂ live z := by
  have ne : (live q).Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨i,hi,best⟩ := exists_min_image (live q) (fun j ↦ (z j : ℚ) / q j) ne
  have pos (j) (h : j ∈ live q) : 0 < q j := lt_of_le_of_ne (hq j) (mem_filter.mp h).2.symm
  have vanish (j) (hj : z j = 0) : q j = 0 :=
    by_contra fun e ↦ (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,e⟩))).2 hj
  refine ⟨i,hi,?_,?_,?_⟩
  · intro j
    change 0 ≤ q i * z j - z i * q j
    by_cases h : q j = 0
    · simpa [h] using mul_nonneg (show 0 ≤ q i from hq i) (show 0 ≤ z j from hz j)
    have m : j ∈ live q := mem_filter.mpr ⟨mem_univ _,h⟩
    have e := (div_le_div_iff₀ (show (0:ℚ) < q i by exact_mod_cast pos i hi)
      (show (0:ℚ) < q j by exact_mod_cast pos j m)).mp (best j m)
    rw [sub_nonneg,mul_comm (q i)]
    exact_mod_cast e
  · intro j hj
    refine mem_filter.mpr ⟨mem_univ _,fun e ↦ (mem_filter.mp hj).2 ?_⟩
    simp [e,vanish j e]
  intro l
  exact (mem_filter.mp (l (sub hi))).2 (by simp [mul_comm])

theorem residue (hT : Full Tᵀ) (hp : p.Prime) (large : normHeight Tᵀ < p)
    (hz : 0 ≤ z) (ker : T *ᵥ z = 0) (mark : ¬ (p : ℤ) ∣ c ⬝ᵥ z) :
    ∃ y, PositiveMarked T c p y ∧ live y ⊆ live z := by
  induction hn : (live z).card using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    have nz : z ≠ 0 := by intro e;apply mark;rw [e,dotProduct_zero];exact dvd_zero _
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
    obtain ⟨y,circ,co,ne⟩ := conformalAt (stable_null T) (null_iff.mpr ker)
      (i := j) (by simpa using hj)
    have bound (i) : 0 ≤ y i ∧ (y i ≠ 0 → z i ≠ 0) := by
      have := sign_agrees co i
      have a : 0 ≤ z i := hz i
      omega
    have pos : 0 ≤ y := fun i ↦ (bound i).1
    have sub : live y ⊆ live z := fun i h ↦
      mem_filter.mpr ⟨mem_univ i,(bound i).2 (mem_filter.mp h).2⟩
    by_cases dv : (p : ℤ) ∣ c ⬝ᵥ y
    · obtain ⟨i,hi,g,e⟩ := peel pos (fun t ↦ ne (congrFun t j)) hz sub
      have k : T *ᵥ (y i • z - z i • y) = 0 := by
        rw [mulVec_sub,mulVec_smul,mulVec_smul,ker,null_iff.mp circ.elementary.mem,
          smul_zero,smul_zero,sub_zero]
      have m : ¬ (p : ℤ) ∣ c ⬝ᵥ (y i • z - z i • y) := by
        rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
        intro h
        have u := dvd_add h (dvd_mul_of_dvd_right dv (z i))
        rw [sub_add_cancel] at u
        have b := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd u).resolve_right mark
        exact (entry hT circ i |>.trans_lt large).not_ge
          (Nat.le_of_dvd (Int.natAbs_pos.mpr (mem_filter.mp hi).2) (by simpa using Int.natAbs_dvd_natAbs.mpr b))
      obtain ⟨v,t,l⟩ := ih _ ((card_lt_card e).trans_eq hn) g k m rfl
      exact ⟨v,t,l.trans e.1⟩
    exact ⟨y,⟨circ,pos,dv⟩,sub⟩

end Marks
end GroupOptimization.GeneralDeltaIP.AstraPacking