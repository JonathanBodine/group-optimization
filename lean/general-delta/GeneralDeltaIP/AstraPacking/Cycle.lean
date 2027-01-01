import GeneralDeltaIP.AstraPacking.Compress

/-! # Testing a cyclic subgroup with a bounded interval of multiples -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing
variable {A : Arm G} {m q J : ℕ} {t s : Transfer} {z : G}

variable [Fintype G] {S : Set G} {H : AddSubgroup G}

theorem unmarked (groups : ContainsGroups S H) (z : G)
    (test : ∀ i : ℕ, i ≤ Fintype.card G → i • z ∈ S) : z ∈ H := by
  apply groups (AddSubgroup.zmultiples z) _ (AddSubgroup.mem_zmultiples _)
  rintro _ ⟨m,rfl⟩
  let g := (Fintype.card G : ℤ)
  have pos : 0 < g := by unfold g; positivity
  have ge := Int.emod_nonneg m pos.ne'
  have lt := Int.emod_lt_of_pos m pos
  have eq : m • z = (m % g).toNat • z := by
    rw [← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg ge, Int.emod_def, sub_smul, mul_comm g,
      mul_smul, show g • z = 0 by unfold g; rw [Nat.cast_smul_eq_nsmul,
        card_nsmul_eq_zero],smul_zero,sub_zero]
  change m • z ∈ S
  rw [eq]
  exact test _ (by unfold g at *; omega)

theorem valid_multiple {I : Finset (Fin 3)} (h : valid I t) (i : ℤ) :
    valid I (i • t) := by
  refine ⟨?_,fun j hj ↦ by simp [h.2 _ hj]⟩
  simp only [Pi.smul_apply, ← smul_add,h.1,smul_zero]

theorem multiple_box (small : Tiny t) (i : ℕ) (le : i ≤ q) : Box q (i • t) := by
  intro j
  rw [Pi.smul_apply,nsmul_eq_mul,abs_mul,Int.abs_natCast]
  exact (mul_le_of_le_one_right (by positivity) (small j)).trans (Int.ofNat_le.mpr le)

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
