import GroupOptimization.Minimization.Finite

/-!
# Register bounds and programs for finite sums
-/

namespace GroupOptimization.GroupSFM.Machine

open GroupOptimization.RationalTape

open private height height_add from GroupOptimization.Computation.RationalSize

/-- Accumulate from index zero, excluding k. -/
def upto {n : ℕ} {A : Type*} [AddCommMonoid A] (x : Fin n → A) (k : ℕ) : A :=
  ∑ i, if i.val < k then x i else 0

variable {m : ℕ} {A : Type*} [AddCommMonoid A]

theorem upto_zero (x : Fin m → A) : upto x 0 = 0 := by simp [upto]

theorem upto_full (x : Fin m → A) : upto x m = ∑ i, x i := by simp [upto]

theorem upto_step (x : Fin m → A) (i : Fin m) :
    upto x (i.val + 1) = upto x i.val + x i := by
  unfold upto
  calc
    _ = ∑ j : Fin m, ((if j.val < i.val then x j else 0) + if i = j then x i else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j; simp
      · have := mt Fin.ext h
        simp only [ite_eq_right h, add_zero]
        exact if_congr (by omega) rfl rfl
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Additive rather than multiplicative growth of the maximum component width is
essential for the complexity of a loop computing a dot product. -/
private theorem height_sum {ι : Type*} (s : Finset ι) (x : ι → ℚ) :
    height (∑ i ∈ s, x i) ≤ (∑ i ∈ s, ratSize (x i)) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; decide
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hh : height (x a) + 1 ≤ ratSize (x a) := by unfold height ratSize; omega
    exact (height_add _ _).trans (by omega)

theorem ratSize_sum {ι : Type*} (s : Finset ι) (x : ι → ℚ) :
    ratSize (∑ i ∈ s, x i) ≤ 2 * (∑ i ∈ s, ratSize (x i)) + 3 := by
  have h := height_sum s x
  unfold height at h
  unfold ratSize at *
  omega

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {P : Ω → ℕ → Prop}

/-- Abstract addition of one entry at a time. The caller must implement both zero
and addition, including the zero for an empty vector. -/
theorem Run.sumArray {G : Ω → Type*} [∀ u, AddCommMonoid (G u)]
    {x : ∀ u, Fin (n u) → G u} {enc : ∀ u, G u → Value}
    (v : Run E (fun u ↦ .vec (n u) fun i ↦ enc u (x u i)) P)
    (z : SP E (fun u ↦ enc u 0))
    (store : Storage E n (fun u k ↦ enc u (upto (x u) k)) (fun _ _ _ ↦ True))
    (step : ∀ D : Env (Steps n), Lift D E Sigma.fst →
      SP D (fun i ↦ enc i.1 (upto (x i.1) i.2.val)) →
      SP D (fun i ↦ enc i.1 (x i.1 i.2)) →
      SP D (fun i ↦ enc i.1 (upto (x i.1) i.2.val + x i.1 i.2))) :
    SP E (fun u ↦ enc u (∑ i, x u i)) := by
  refine (v.len.fold ?_ store ?_).congr fun u ↦ by rw [upto_full]
  · exact z.congr fun u ↦ by rw [upto_zero]
  · intro D l hi hs
    have hx := (v.pull l).get (i := fun i ↦ i.2) hi
    exact (step D l hs hx).congr fun i ↦ by rw [upto_step]

theorem Run.sumIdxArray {x : ∀ u, Fin (n u) → ℕ}
    (v : Run E (fun u ↦ .vec (n u) fun i ↦ .idx (x u i)) P) :
    SP E (fun u ↦ .idx (∑ i, x u i)) := by
  refine v.sumArray (G := fun _ ↦ ℕ) (x := x) (enc := fun _ ↦ .idx)
    (.zero E) ⟨?_, .const 0⟩ fun _ _ a b ↦ a.add b
  refine (v.words.pull Sigma.fst).mono fun i ↦ ?_
  have h : upto (x i.1) i.2.val ≤ ∑ j, (x i.1 j + 1) := by
    apply Finset.sum_le_sum
    intro j _
    split <;> omega
  simp only [Value.words]
  omega

theorem Run.sumIdx {x : ∀ u, Fin (n u) → ℕ}
    (count : Run E (fun u ↦ .idx (n u)) P)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .idx (x i.1 i.2))) :
    SP E (fun u ↦ .idx (∑ i, x u i)) :=
  (count.vec (x := fun u i ↦ .idx (x u i)) body).sumIdxArray

private theorem upto_size (x : Fin m → ℚ) (k : ℕ) :
    ratSize (upto x k) ≤
      2 * (m * ((Finset.univ.sup fun i ↦ ratSize (x i)) + 2)) + 3 := by
  refine (ratSize_sum _ _).trans ?_
  gcongr
  calc
    _ ≤ ∑ _i : Fin m, ((Finset.univ.sup fun i ↦ ratSize (x i)) + 2) := by
      apply Finset.sum_le_sum
      intro i _
      have := Finset.le_sup (f := fun j ↦ ratSize (x j)) (Finset.mem_univ i)
      split
      · omega
      · rw [ratSize_zero]; omega
    _ = _ := by simp

theorem Run.sumQArray {x : ∀ u, Fin (n u) → ℚ}
    (v : Run E (fun u ↦ .vec (n u) fun i ↦ .rat (x u i)) P) :
    SP E (fun u ↦ .rat (∑ i, x u i)) := by
  refine v.share fun D _ hv hw ↦ ?_
  refine hv.sumArray (G := fun _ ↦ ℚ) (x := x) (enc := fun _ ↦ .rat)
    (.zeroQ D) ⟨.const 1, ?_⟩ fun _ _ a b ↦ a.addQ b
  have hb := ((Small.const 2).mul (hv.len.idx_time.of_time.mul (hw.add (.const 2)))).add
    (.const 3)
  exact ((hb.pull Sigma.fst).restrict fun _ _ h ↦ h.1).mono
    fun i ↦ upto_size (x i.1) i.2.val

theorem Run.sumQ {x : ∀ u, Fin (n u) → ℚ}
    (count : Run E (fun u ↦ .idx (n u)) P)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .rat (x i.1 i.2))) :
    SP E (fun u ↦ .rat (∑ i, x u i)) :=
  (count.vec (x := fun u i ↦ .rat (x u i)) body).sumQArray

end GroupOptimization.GroupSFM.Machine
