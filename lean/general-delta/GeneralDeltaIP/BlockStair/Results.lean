import GeneralDeltaChallenges.BlockTable

/-! # Triangular differences from a large binary table

A column is determined by its values on the coordinate vectors. Distinct
columns must number at least the input dimension. At each split we retain
the larger class and place a column from the other class last, so earlier
columns agree with the final reference at every later splitting row.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Function
open scoped Classical

namespace Stair

variable {X Y : Type}

theorem bit {x y : ZMod 2} : x ≠ y → x - y = 1 := by
  intro h
  fin_cases x <;> fin_cases y <;> first | rfl | exact (h rfl).elim

/-- The doubled size threshold makes the base case exactly nonemptiness. -/
theorem split {n : ℕ} (S : Finset (X → ZMod 2)) (large : 2 ^ n < S.card) :
    ∃ (T : Finset (X → ZMod 2)) (i : X) (d : X → ZMod 2),
      T ⊆ S ∧ 2 ^ n < 2 * T.card ∧ d ∈ S ∧ ∀ z ∈ T, d i - z i = 1 := by
  obtain ⟨a,ha,b,hb,diff⟩ := one_lt_card.mp (lt_of_le_of_lt (Nat.one_le_pow n 2 (by decide)) large)
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext diff)
  let P := fun z : X → ZMod 2 ↦ z i = a i
  have size := card_filter_add_card_filter_not (s := S) P
  by_cases h : 2 ^ n < 2 * (S.filter P).card
  · refine ⟨_,i,b,filter_subset P S,h,hb,?_⟩
    intro z hz
    exact bit (by rw [show z i = a i from (mem_filter.mp hz).2]; exact Ne.symm hi)
  · refine ⟨S.filter (fun z ↦ ¬ P z),i,a,filter_subset _ S,by omega,ha,?_⟩
    intro z hz
    exact bit (Ne.symm (mem_filter.mp hz).2)

theorem triangular (n : ℕ) (S : Finset (X → ZMod 2)) (large : 2 ^ n < 2 * S.card) :
    ∃ (a : Fin n → X) (d : Fin n → X → ZMod 2) (r : X → ZMod 2),
      r ∈ S ∧ (∀ i, d i ∈ S) ∧ (∀ i, d i (a i) - r (a i) = 1) ∧
      ∀ i j, i < j → d i (a j) = r (a j) := by
  induction n generalizing S with
  | zero =>
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨Fin.elim0,Fin.elim0,r,hr,fun i ↦ i.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  | succ n ih =>
    rw [pow_succ] at large
    obtain ⟨T,x,y,sub,size,mem,apart⟩ := split (n := n) S (by omega)
    obtain ⟨a,d,r,hr,hd,diag,off⟩ := ih T size
    refine ⟨Fin.snoc a x,Fin.snoc d y,r,sub hr,?_,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using mem
      | cast i => simpa using sub (hd i)
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using apart r hr
      | cast i => simpa using diag i
    · intro i j hij
      cases i using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
      | cast i =>
        cases j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact sub_right_injective ((apart _ (hd i)).trans (apart _ hr).symm)
        | cast j => simpa using off i j (Fin.castSucc_lt_castSucc_iff.mp hij)

variable (E : (X → ZMod 2) →ₗ[ZMod 2] (Y → ZMod 2))

def col (y : Y) (i : X) := E (Pi.single i 1) y

variable [Fintype X]

theorem expand (x : X → ZMod 2) (y : Y) : E x y = ∑ i, x i * col E y i := by
  have h : (∑ i, x i • (Pi.single i 1 : X → ZMod 2)) = x := by
    ext j
    simp [Pi.single_apply]
  calc
    E x y = E (∑ i, x i • (Pi.single i 1 : X → ZMod 2)) y := by rw [h]
    _ = _ := by simp [map_sum, col]

theorem count [Fintype Y] (inj : Injective E) :
    Fintype.card X ≤ (univ.image (col E)).card := by
  let S := univ.image (col E)
  let read : (X → ZMod 2) → (↥S → ZMod 2) := fun x z ↦ ∑ i, x i * z.val i
  have h : Injective read := by
    intro x x' eq
    apply inj
    funext y
    rw [expand, expand]
    exact congrFun eq ⟨col E y, mem_image_of_mem _ (mem_univ _)⟩
  have size := Fintype.card_le_of_injective read h
  simpa only [Fintype.card_fun, ZMod.card, Nat.pow_le_pow_iff_right (by decide : 1 < 2),
    Fintype.card_coe] using size

theorem of_columns {n : ℕ} (a : Fin n → X) (b : Fin n → Y) (r : Y)
    (diag : ∀ i, col E (b i) (a i) - col E r (a i) = 1)
    (off : ∀ i j, i < j → col E (b i) (a j) = col E r (a j)) : Stair E a b r := by
  have neq (i : Fin n) : col E (b i) (a i) ≠ col E r (a i) := by
    intro eq
    have := diag i
    rw [eq, sub_self] at this
    exact zero_ne_one this
  constructor
  · intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact ((neq i) (by rw [eq]; exact off i j h)).elim
    · exact h
    · exact ((neq j) (by rw [← eq]; exact off j i h)).elim
  · intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact ((neq j) (by rw [← eq]; exact off i j h)).elim
    · exact h
    · exact ((neq i) (by rw [eq]; exact off j i h)).elim
  · intro i eq
    exact neq i (by rw [eq])
  · intro i x supp
    rw [expand, expand, ← sum_sub_distrib, Fintype.sum_eq_single (a i)]
    · rw [← mul_sub, diag, mul_one]
    intro c ne
    by_cases zero : x c = 0
    · simp [zero]
    obtain ⟨j,le,rfl⟩ := supp c zero
    have lt : i < j := lt_of_le_of_ne le fun h ↦ ne (congrArg a h.symm)
    rw [off i j lt, sub_self]

end Stair

theorem staircase : Staircase := by
  intro X Y _ _ n E inj large
  have size := large.trans_le (Stair.count E inj)
  have bound : 2 ^ n < 2 * (univ.image (Stair.col E)).card := by
    cases n with
    | zero => omega
    | succ n => rw [pow_succ]; simp only [Nat.add_sub_cancel] at size; omega
  obtain ⟨a,d,z,hz,hd,diag,off⟩ := Stair.triangular _ _ bound
  obtain ⟨r,_,rfl⟩ := mem_image.mp hz
  choose b hb using fun i ↦ (show ∃ y, Stair.col E y = d i by
    obtain ⟨y,_,hy⟩ := mem_image.mp (hd i)
    exact ⟨y,hy⟩)
  refine ⟨a,b,r,Stair.of_columns E a b r ?_ ?_⟩
  · intro i
    rw [hb]
    exact diag i
  · intro i j lt
    rw [hb]
    exact off i j lt

end GroupOptimization.GeneralDeltaIP.Block
