import TrimodularIP.Reduction.SplitMatrix

/-!
# Counting ones in each block, Proposition 2.3 Step 3
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset
open scoped Classical

variable {ι κ : Type} {n r : ℕ}

def group (p : Fin r → ι) (i : ι) : Finset (Fin r) :=
  univ.filter (fun j ↦ p j = i)

def Private (p : Fin r → ι) (k : ι → ℕ) : Prop :=
  ∀ i, (group p i).card = k i - 1

variable {p : Fin r → ι} {k : ι → ℕ}

theorem Private.lower (h : Private p k) (d : ι → ℤ) (t : Fin r → ℤ)
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1)
    (hd : ∀ i, 0 ≤ d i - ∑ j ∈ group p i, t j ∧ d i - ∑ j ∈ group p i, t j ≤ 1)
    (hz : ∀ i, k i = 0 → d i - ∑ j ∈ group p i, t j = 0) :
    ∀ i, 0 ≤ d i ∧ d i ≤ k i := by
  intro i
  have lo : 0 ≤ ∑ j ∈ group p i, t j := sum_nonneg fun j _ ↦ (ht j).1
  have hi : ∑ j ∈ group p i, t j ≤ ((group p i).card : ℤ) := by
    simpa using sum_le_sum (s := group p i) (g := fun _ ↦ (1:ℤ)) (fun j _ ↦ (ht j).2)
  have hh := hd i
  have hc := h i
  by_cases he : k i = 0
  · have := hz i he
    omega
  omega

theorem Private.fill (h : Private p k) {d : ι → ℤ} (hd : ∀ i, 0 ≤ d i ∧ d i ≤ k i) :
    ∃ t : Fin r → ℤ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧
      (∀ i, 0 ≤ d i - ∑ j ∈ group p i, t j ∧ d i - ∑ j ∈ group p i, t j ≤ 1) ∧
      ∀ i, k i = 0 → d i - ∑ j ∈ group p i, t j = 0 := by
  choose S hs hc using fun i ↦ exists_subset_card_eq
    (s := group p i) (min_le_left (group p i).card (d i).toNat)
  let t : Fin r → ℤ := fun j ↦ if j ∈ S (p j) then 1 else 0
  have he (i : ι) : (∑ j ∈ group p i, t j) = ((S i).card : ℤ) := by
    calc
      _ = ∑ j ∈ group p i, if j ∈ S i then (1:ℤ) else 0 := by
        refine sum_congr rfl fun j hj ↦ ?_
        simp only [t,(mem_filter.mp hj).2]
      _ = _ := by
        have hh : (group p i).filter (· ∈ S i) = S i := by
          ext j
          exact mem_filter.trans (and_iff_right_of_imp (fun hj ↦ hs i hj))
        rw [← sum_filter,hh]
        simp
  refine ⟨t,?_,?_,?_⟩
  · intro j
    unfold t
    split <;> omega
  · intro i
    rw [he,hc,h i]
    have := hd i
    omega
  · intro i hk
    rw [he,hc,h i]
    have := hd i
    omega

/-- An indexing of the new variables, one for each private row. -/
theorem private_exists [Fintype ι] (k : ι → ℕ) :
    ∃ (r : ℕ) (p : Fin r → ι), r = (∑ i, (k i - 1)) ∧ Private p k := by
  let J := (i : ι) × Fin (k i - 1)
  let e := Fintype.equivFin J
  let p : Fin (Fintype.card J) → ι := fun j ↦ (e.symm j).1
  refine ⟨_,p,by simp [J,Fintype.card_sigma],fun i ↦ ?_⟩
  let f : Fin (k i - 1) → Fin (Fintype.card J) := fun j ↦ e ⟨i,j⟩
  have hf : Function.Injective f := by
    intro x y h
    exact eq_of_heq (Sigma.mk.inj (e.injective h)).2
  have he : group p i = univ.image f := by
    ext j
    obtain ⟨⟨l,a⟩,rfl⟩ := e.surjective j
    simp only [group,p,mem_filter,mem_univ,true_and,e.symm_apply_apply,mem_image]
    constructor
    · rintro rfl
      exact ⟨a,rfl⟩
    · rintro ⟨b,hb⟩
      exact (Sigma.mk.inj (e.injective hb)).1.symm
  rw [he,card_image_of_injective _ hf,card_univ,Fintype.card_fin]

end GroupOptimization.TrimodularIP.Short
