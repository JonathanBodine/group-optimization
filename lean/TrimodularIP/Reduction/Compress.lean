import TrimodularIP.Reduction.Unweighted

/-!
# Short integral objective, existence in Proposition 2.3 Step 2

This finite test matrix is only a proof device. It is too large to build
as part of the strongly polynomial program, for which the manuscript
invokes Frank–Tardos.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset
open scoped Classical

variable {ι κ : Type} {n r : ℕ}

/-- The magnitude of each test vector is bounded coordinatewise.
Singleton rows recover the compressed vector from its readings. -/
def tests (n N : ℕ) : Matrix (Fin n ⊕ (Fin n → Fin (2*N+1))) (Fin n) ℤ :=
  Matrix.of fun
    | .inl i => (1 : Matrix (Fin n) (Fin n) ℤ) i
    | .inr v => fun j ↦ ((v j).val:ℤ) - N

theorem tests_full (n N : ℕ) : Full (tests n N) := by
  have he : (tests n N).submatrix Sum.inl id = 1 := by ext; rfl
  exact full_iff.mpr ⟨Sum.inl,by rw [orderedDet,he,det_one]; exact one_ne_zero⟩

theorem tests_height (n N : ℕ) : height (tests n N) ≤ n.factorial * (N+1)^n := by
  unfold height normalizedMax
  refine (Nat.div_le_self _ _).trans (Finset.sup_le fun f _ ↦ ?_)
  have hb (i j : Fin n) :
      |(tests n N).submatrix f id i j| ≤ (N:ℤ)+1 := by
    simp only [submatrix_apply,id_eq,tests,of_apply]
    cases f i with
    | inl k =>
      change |(1 : Matrix (Fin n) (Fin n) ℤ) k j| ≤ _
      rw [Matrix.one_apply]
      split <;> simp
      omega
    | inr v =>
      change |((v j).val:ℤ) - N| ≤ _
      have ht := (v j).isLt
      rw [abs_le]
      omega
  have he := Matrix.det_le (abv := AbsoluteValue.abs) hb
  change |orderedDet (tests n N) f| ≤
    (Fintype.card (Fin n)).factorial • ((N:ℤ)+1)^Fintype.card (Fin n) at he
  rw [Fintype.card_fin,nsmul_eq_mul] at he
  unfold magn
  rw [← Int.ofNat_le,Int.natCast_natAbs]
  exact_mod_cast he

theorem tests_recover {n N : ℕ} {y}
    (hy : realVec y ∈ columns (tests n N)) :
    (tests n N) *ᵥ (y ∘ Sum.inl) = y := by
  obtain ⟨v,hv⟩ := hy
  change realMat (tests n N) *ᵥ v = realVec y at hv
  apply realVec_injective
  rw [realVec_mulVec]
  have he : realVec (y ∘ Sum.inl) = v := by
    have he' : (realMat (tests n N)).submatrix Sum.inl id = 1 := by
      ext i j
      simp [realMat,tests,Matrix.one_apply]
    ext i
    have hh : ((realMat (tests n N)).submatrix Sum.inl id *ᵥ v) i = realVec (y ∘ Sum.inl) i :=
      congrFun hv (Sum.inl i)
    rw [he',one_mulVec] at hh
    exact hh.symm
  rw [he,hv]

def WeightCap (n N : ℕ) : ℕ := n * (n.factorial * (N+1)^n)

def Preserves (w u : Fin n → ℤ) (N : ℕ) : Prop :=
  ∀ z : Fin n → ℤ, (∑ j, |z j|) < (N:ℤ) → (0 ≤ u ⬝ᵥ z ↔ 0 ≤ w ⬝ᵥ z)

theorem compress_exists (w : Fin n → ℤ) (N : ℕ) :
    ∃ u : Fin n → ℤ, (∀ j, (u j).natAbs ≤ WeightCap n N) ∧ Preserves w u N := by
  obtain ⟨y,hy,hb,hs⟩ := short_image (tests_full n N) w
  refine ⟨y ∘ Sum.inl,fun j ↦ (hb _).trans (Nat.mul_le_mul_left _ (tests_height n N)),?_⟩
  intro z hz
  have hz' (j : Fin n) : - (N:ℤ) ≤ z j ∧ z j ≤ (N:ℤ) :=
    abs_le.mp ((single_le_sum (f := fun i ↦ |z i|) (fun _ _ ↦ abs_nonneg _)
      (mem_univ j)).trans hz.le)
  let v : Fin n → Fin (2*N+1) :=
    fun j ↦ ⟨(z j + N).toNat,by have := hz' j; omega⟩
  have hd : tests n N (.inr v) = z := by
    ext j
    change (((z j + N).toNat:ℤ) - N) = _
    have := hz' j
    omega
  have hn := hs (.inr v)
  rw [← congrFun (tests_recover hy) (.inr v)] at hn
  change 0 ≤ tests n N (.inr v) ⬝ᵥ (y ∘ Sum.inl) ↔ 0 ≤ tests n N (.inr v) ⬝ᵥ w at hn
  rw [hd,dotProduct_comm z,dotProduct_comm z] at hn
  exact hn

end GroupOptimization.TrimodularIP.Short
