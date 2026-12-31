import GeneralDeltaIP.Pricing.Weights
import GeneralDeltaIP.Lattice.Bits

/-! # Binary pricing budgets before and after weight compression

The group is encoded by indices. Its order contributes to the dimension
sum, while the matrix, demand and pins supply all numerical registers of
the nonobjective input.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupSFM GroupSFM.Machine RationalTape Matrix
open Lattice.Bits

variable {K : Center.Data} {Δ r W g : ℕ} {w : Fin K.n → ℕ}

theorem labelling_width {n : ℕ} (L : Labelling.{0} n) : L.input.width = 0 := by
  simp [Labelling.input, Value.fixedTable, Value.labels, Value.groupIndex, Value.width]

private theorem register_size {z : ℤ} {b : ℕ} (h : |z| ≤ (b : ℤ)) :
    ratSize (z : ℚ) ≤ b.size + 2 := by
  rw [← Int.natCast_natAbs, Int.ofNat_le] at h
  have := Nat.size_le_size h
  simp only [ratSize, Rat.num_intCast, Rat.den_intCast, Nat.size_one]
  omega

theorem BinaryBounds.box_width (h : BinaryBounds K) :
    (Value.pair (.ends K.sys.lower) (.ends K.sys.upper)).width ≤ 3 := by
  have he (j : Fin K.n) : (Value.endpoint (K.sys.lower j)).width ≤ 3 ∧
      (Value.endpoint (K.sys.upper j)).width ≤ 3 := by
    rcases h j with ⟨l, u⟩ | ⟨l, u⟩ | ⟨l, u⟩ <;> rw [l, u] <;> decide
  exact max_le (Finset.sup_le fun j _ ↦ (he j).1) (Finset.sup_le fun j _ ↦ (he j).2)

/-- All displayed matrix entries and demands are collected in one bound.
An empty equation system or empty vector needs no exceptional case. -/
theorem nonobjective_width (h : BinaryBounds K)
    (hT : ∀ i j, |K.sys.T i j| ≤ (Δ : ℤ)) (hb : ∀ i, |K.sys.b i| ≤ (r : ℤ)) :
    (nonobjective K).width ≤ max 1 (max Δ.size r.size) + 2 := by
  have ht : (Value.integerMatrix K.sys.T).width ≤ Δ.size + 2 :=
    Finset.sup_le fun i _ ↦ Value.rats_width fun j ↦ register_size (hT i j)
  have hd : (Value.integerVector K.sys.b).width ≤ r.size + 2 :=
    Value.rats_width fun i ↦ register_size (hb i)
  exact max_le ((labelling_width K.L).le.trans (Nat.zero_le _))
    (max_le (ht.trans (by omega)) (max_le (hd.trans (by omega)) (h.box_width.trans (by omega))))

theorem replicate_pins (K : Center.Data) (w : Fin K.n → ℕ) : BinaryBounds (replicate K w) := by
  intro j
  by_cases h : w (label w j) = 0
  · exact Or.inr (Or.inl ⟨rfl, by simp [replicate, upper, h]⟩)
  exact Or.inl ⟨rfl, by simp [replicate, upper, h]⟩

theorem replicate_width (w : Fin K.n → ℕ)
    (hT : ∀ i j, |K.sys.T i j| ≤ (Δ : ℤ)) (hb : ∀ i, |K.sys.b i| ≤ (r : ℤ)) :
    (nonobjective (replicate K w)).width ≤ max 1 (max Δ.size r.size) + 2 :=
  nonobjective_width (replicate_pins K w) (fun i j ↦ hT i (label w j)) hb

theorem replicate_size (hg : K.L.m ≤ g) (hw : ∀ j, w j ≤ W) :
    (replicate K w).size ≤ K.p + K.n * max 1 W + g :=
  Nat.add_le_add (Nat.add_le_add le_rfl (total_le hw)) hg

/-- For the shifted box the demand can be bounded by the distance to a
rational point in the kernel. In particular this works before knowing if
the box contains an integral solution. -/
theorem shifted_demand {p n : ℕ} {H : Matrix (Fin p) (Fin n) ℤ}
    {y : Fin n → ℚ} {ℓ : Fin n → ℤ}
    (hH : ∀ i j, |H i j| ≤ (Δ : ℤ)) (hy : overQ H *ᵥ y = 0)
    (hℓ : ∀ j, |y j - ℓ j| ≤ (r : ℚ)) (i : Fin p) :
    |(-(H *ᵥ ℓ)) i| ≤ ((n * Δ * r : ℕ) : ℤ) := by
  let z := fun j ↦ (ℓ j : ℚ)
  have he : overQ H *ᵥ (y - z) = fun j ↦ ((-(H *ᵥ ℓ)) j : ℚ) := by
    rw [mulVec_sub, hy, zero_sub]
    ext j
    rw [Pi.neg_apply, Pi.neg_apply, Int.cast_neg]
    exact congrArg Neg.neg ((Int.castRingHom ℚ).map_mulVec H ℓ j).symm
  have h : |(overQ H *ᵥ (y - z)) i| ≤ ((n * Δ * r : ℕ) : ℚ) := by
    rw [Matrix.mulVec, dotProduct]
    calc
      _ ≤ ∑ j, |overQ H i j * (y - z) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (Δ : ℚ) * r := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        have t : |overQ H i j| ≤ (Δ : ℚ) := by
          change |(H i j : ℚ)| ≤ _
          exact_mod_cast hH i j
        exact mul_le_mul t (hℓ j) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by simp [mul_assoc]
  rw [he] at h
  dsimp only at h
  exact_mod_cast h

/-- Width budgets for the original equation data can be in bits. Only
the numbers of rows, labels, copies per label and group elements are
charged by their values. -/
theorem replicateTime {Ω : Type*} {J : Ω → Center.Data} {N W g Δ r : Ω → ℕ}
    {w : ∀ i, Fin (J i).n → ℕ}
    (hp : Time N (fun i ↦ (J i).p)) (hn : Time N (fun i ↦ (J i).n))
    (hW : Time N W) (hg : Time N g)
    (hΔ : Time N (fun i ↦ (Δ i).size)) (hr : Time N (fun i ↦ (r i).size))
    (hw : ∀ i j, w i j ≤ W i) (ho : ∀ i, (J i).L.m ≤ g i)
    (hT : ∀ i j k, |(J i).sys.T j k| ≤ (Δ i : ℤ)) (hb : ∀ i j, |(J i).sys.b j| ≤ (r i : ℤ)) :
    Time N (fun i ↦ (replicate (J i) (w i)).size + (nonobjective (replicate (J i) (w i))).width) :=
  (((hp.add (hn.mul ((Small.const 1).max hW))).add hg).add
    (((Small.const 1).max (hΔ.max hr)).add (.const 2))).mono fun i ↦
      Nat.add_le_add (replicate_size (ho i) (hw i)) (replicate_width (w i) (hT i) (hb i))

end GroupOptimization.GeneralDeltaIP.Pricing
