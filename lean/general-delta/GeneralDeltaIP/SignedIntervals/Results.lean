import GeneralDeltaChallenges.SignedIntervals

/-! # Signed interval sums over an ordered ring

Each fiber can be filled independently. Set one coordinate to the
least value that leaves enough capacity in the remaining coordinates.
Only subtraction and comparison are needed, so integer totals admit
integer preimages by the same argument as real totals.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Gain Matrix

variable {n m : ℕ} {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem fill (l u : Fin n → K) (ord : ∀ i, l i ≤ u i)
    (S : Finset (Fin n)) (y : K) (lo : ∑ i ∈ S, l i ≤ y) (hi : y ≤ ∑ i ∈ S, u i) :
    ∃ x : Fin n → K, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ ∑ i ∈ S, x i = y := by
  induction S using Finset.induction_on generalizing y with
  | empty =>
    simp only [sum_empty] at lo hi
    exact ⟨l,fun i ↦ ⟨le_rfl,ord i⟩,sum_empty.trans (le_antisymm lo hi)⟩
  | @insert i S fresh ih =>
    rw [sum_insert fresh] at lo hi
    let a := max (l i) (y - ∑ j ∈ S, u j)
    have upper : a ≤ u i := max_le (ord i) (sub_le_iff_le_add.mpr hi)
    have small : a ≤ y - ∑ j ∈ S, l j :=
      max_le (le_sub_iff_add_le.mpr lo) (sub_le_sub_left (sum_le_sum fun j _ ↦ ord j) _)
    have large : y - ∑ j ∈ S, u j ≤ a := le_max_right _ _
    obtain ⟨x,hx,sum⟩ := ih (y-a) (le_sub_iff_add_le'.mpr (le_sub_iff_add_le.mp small))
      (sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp large))
    refine ⟨fun j ↦ if j = i then a else x j,fun j ↦ ?_,?_⟩
    · by_cases h : j = i
      · subst j
        simpa using (show l i ≤ a ∧ a ≤ u i from ⟨le_max_left _ _,upper⟩)
      simpa [h] using hx j
    rw [sum_insert fresh,ite_eq_left rfl]
    have same : (∑ j ∈ S, if j = i then a else x j) = ∑ j ∈ S, x j :=
      sum_congr rfl fun j hj ↦ ite_eq_right (show j ≠ i from fun h ↦ fresh (h ▸ hj))
    rw [same,sum,add_sub_cancel]

private theorem bounds {s : ℤ} (hs : |s| = 1) {l u x : K} (ord : l ≤ u) :
    min ((s : K)*l) ((s : K)*u) ≤ (s : K)*x ∧
      (s : K)*x ≤ max ((s : K)*l) ((s : K)*u) ↔ l ≤ x ∧ x ≤ u := by
  rcases (abs_eq zero_le_one).mp hs with rfl | rfl
  · simp [min_eq_left ord,max_eq_right ord]
  simp [min_eq_right (neg_le_neg ord),max_eq_left (neg_le_neg ord),and_comm]

theorem signedIntervals : SignedIntervals := by
  intro K _ _ _ n m π s l u hs ord y
  let L := fun i ↦ min ((s i : K)*l i) ((s i : K)*u i)
  let U := fun i ↦ max ((s i : K)*l i) ((s i : K)*u i)
  let F := fun j ↦ univ.filter fun i ↦ π i = j
  simp only [loSum,hiSum,← sum_filter]
  constructor
  · intro hy
    choose w hw total using fun j ↦ fill L U (fun _ ↦ min_le_max) (F j) (y j) (hy j).1 (hy j).2
    let x := fun i ↦ (s i : K) * w (π i) i
    have eq (i) : (s i : K) * x i = w (π i) i := by
      rcases (abs_eq zero_le_one).mp (hs i) with h | h <;> simp [x,h]
    refine ⟨x,fun i ↦ (bounds (hs i) (ord i)).mp ?_,?_⟩
    · rw [eq]
      exact hw (π i) i
    funext j
    rw [totals,← sum_filter]
    change ∑ i ∈ F j, (s i : K) * x i = y j
    rw [← total j]
    exact sum_congr rfl fun i hi ↦ by rw [eq,(mem_filter.mp hi).2]
  rintro ⟨x,hx,rfl⟩ j
  rw [totals,← sum_filter]
  have h (i) := (bounds (hs i) (ord i)).mpr (hx i)
  exact ⟨sum_le_sum fun i _ ↦ (h i).1,sum_le_sum fun i _ ↦ (h i).2⟩

variable (π : Fin n → Fin m) (s l u : Fin n → ℤ)

@[simp] theorem totals_cast (x : Fin n → ℤ) (j : Fin m) :
    ((totals π s x j : ℤ) : ℝ) = totals π s (realGain x) j := by
  simp [totals,realGain,Int.cast_ite]

@[simp] theorem loSum_cast (j : Fin m) :
    ((loSum π s l u j : ℤ) : ℝ) = loSum π s (realGain l) (realGain u) j := by
  simp [loSum,realGain,Int.cast_ite,Int.cast_min]

@[simp] theorem hiSum_cast (j : Fin m) :
    ((hiSum π s l u j : ℤ) : ℝ) = hiSum π s (realGain l) (realGain u) j := by
  simp [hiSum,realGain,Int.cast_ite,Int.cast_max]

end GroupOptimization.GeneralDeltaIP.Terrain
