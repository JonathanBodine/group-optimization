import GroupOptimization.Minimization.Vectors

/-!
# Products and powers of rational registers

A bounded loop uses the existing charged accumulator on the additive
type synonym. Partial products cost the sum of the input widths plus
a constant. In particular a dimension-sized exponent is permitted
regardless of the size of the rational base.
-/

namespace GroupOptimization.GroupSFM.Machine

open GroupOptimization.RationalTape Finset

theorem ratSize_prod {ι : Type} (s : Finset ι) (x : ι → ℚ) :
    ratSize (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ratSize (x i) + 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (ratSize_mul _ _).trans (by omega)

private theorem prefix_width {n : ℕ} (x : Fin n → ℚ) (k : ℕ) :
    ratSize (Additive.toMul (upto (fun i ↦ Additive.ofMul (x i)) k)) ≤
      n * ((Value.rats x).width + 3) + 3 := by
  rw [upto, toMul_sum]
  refine (ratSize_prod univ _).trans (Nat.add_le_add ?_ le_rfl)
  calc
    _ ≤ ∑ _ : Fin n, ((Value.rats x).width + 3) := by
      refine sum_le_sum fun i _ ↦ ?_
      split
      · exact (Value.rats_entry x i).trans (Nat.le_add_right _ _)
      change ratSize 1 ≤ _
      rw [ratSize_one]
      exact Nat.le_add_left _ _
    _ = _ := by simp

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {P : Ω → ℕ → Prop}

theorem Run.prodQArray {x : ∀ u, Fin (n u) → ℚ}
    (v : Run E (fun u ↦ .rats (x u)) P) : SP E (fun u ↦ .rat (∏ i, x u i)) := by
  refine v.share fun D _ hv hw ↦ ?_
  have hp : SP D (fun u ↦ .rat (Additive.toMul (∑ i, Additive.ofMul (x u i)))) := by
    refine hv.sumArray (G := fun _ ↦ Additive ℚ) (x := fun u i ↦ Additive.ofMul (x u i))
      (enc := fun _ a ↦ .rat a.toMul) (.oneQ D) ⟨.const 1, ?_⟩ fun _ _ a b ↦ a.mulQ b
    have hb := (hv.len.idx_time.of_time.mul (hw.add (.const 3))).add (.const 3)
    exact ((hb.pull Sigma.fst).restrict fun _ _ h ↦ h.1).mono fun i ↦ prefix_width (x i.1) i.2.val
  exact hp.congr fun u ↦ by rw [toMul_sum]; rfl

theorem Run.prodQ {x : ∀ u, Fin (n u) → ℚ}
    (count : Run E (fun u ↦ .idx (n u)) P)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .rat (x i.1 i.2))) : SP E (fun u ↦ .rat (∏ i, x u i)) :=
  (count.vec (x := fun u i ↦ .rat (x u i)) body).prodQArray

theorem Run.powQ {x : Ω → ℚ} (h : SP E (fun u ↦ .rat (x u)))
    (count : Run E (fun u ↦ .idx (n u)) P) : SP E (fun u ↦ .rat (x u ^ n u)) :=
  (count.prodQ (x := fun u _ ↦ x u) (fun _ l _ ↦ h.pull l)).congr fun _ ↦ by simp

end GroupOptimization.GroupSFM.Machine
