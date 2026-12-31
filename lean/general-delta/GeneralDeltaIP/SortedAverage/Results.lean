import GeneralDeltaIP.SortedAverage.Bounds
import GeneralDeltaIP.SortedScore.Results

/-! # Simultaneous doubled feasibility and profit from reflected pairs -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset Matrix

variable {N t n k : ℕ} {D : Site n k} {x : Fin n → ℤ}

private theorem close (a : ℤ) {j k : Fin N} (le : j ≤ k) :
    slice N a j ≤ slice N a k ∧ slice N a k ≤ slice N a j + 1 := by
  refine ⟨Int.ediv_le_ediv (by omega) (by omega),?_⟩
  obtain ⟨_,hi⟩ := slice_spec a j
  obtain ⟨lo,_⟩ := slice_spec a k
  have small : (k.val:ℤ) < N := by exact_mod_cast k.isLt
  by_contra! bad
  have gap := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt bad) (Int.natCast_nonneg N)
  linarith

theorem center_layers (h : Fin 3 → ℤ) (j : Fin N) :
    layer 2 (center N h j) 0 = layer N h (min j j.rev) ∧
    layer 2 (center N h j) 1 = layer N h (max j j.rev) := by
  have eq (i) : center N h j i =
      slice N (h i) (min j j.rev) + slice N (h i) (max j j.rev) := by
    rcases le_total j j.rev with le | le
    · rw [min_eq_left le,max_eq_right le]; rfl
    rw [min_eq_right le,max_eq_left le,add_comm]; rfl
  constructor <;> ext i
  · have := close (h i) (min_le_max (a := j) (b := j.rev))
    change (center N h j i + 0) / 2 = slice N (h i) (min j j.rev)
    rw [eq]
    omega
  have := close (h i) (min_le_max (a := j) (b := j.rev))
  change (center N h j i + 1) / 2 = slice N (h i) (max j j.rev)
  rw [eq]
  omega

theorem center_score (D : Site n k) (h : Fin 3 → ℤ) (j : Fin N) :
    D.doubleScore (center N h j) = D.score (layer N h j) + D.score (layer N h j.rev) := by
  rw [Site.doubleScore,(center_layers h j).1,(center_layers h j).2]
  rcases le_total j j.rev with le | le
  · rw [min_eq_left le,max_eq_right le]
  rw [min_eq_right le,max_eq_left le,add_comm]

theorem sortedAverage : SortedAverage := by
  intro t n k N D A h x pos ok total
  obtain ⟨feas,price⟩ := total.price ok pos
  constructor
  · intro j
    rw [place_center,Site.doubled,(center_layers _ j).1,(center_layers _ j).2]
    exact ⟨feas _,feas _⟩
  simp_rw [place_center,center_score]
  rw [sum_add_distrib,sum_rev (fun j ↦ D.score (layer N (place A h) j)),two_mul]
  exact add_le_add price price

/-- If an exceptional argument is fixed to an integer, both words of every
reflected pair have precisely that argument. -/
theorem fixed_argument (A : Placement t) (h : Fin t → ℤ) (j : Fin N) (i k : Fin 3) {a : ℤ}
    (eq : place A h i - place A h k = N*a) :
    lower A (center N h j) i - lower A (center N h j) k = a ∧
    upper A (center N h j) i - upper A (center N h j) k = a := by
  have fixed (q : Fin N) : layer N (place A h) q i - layer N (place A h) q k = a := by
    obtain ⟨lo,hi⟩ := slice_diff q eq.ge eq.le
    exact hi.antisymm lo
  rw [lower,upper,place_center,(center_layers _ j).1,(center_layers _ j).2]
  exact ⟨fixed _,fixed _⟩

/-- All sites use the same layer index. The extra linear price on global
heights is averaged exactly, so some pair attains at least the mean. -/
theorem common_center {J : Type} [Fintype J] {n k : J → ℕ}
    (D : ∀ i, Site (n i) (k i)) (A : J → Placement t) (h w : Fin t → ℤ)
    (x : ∀ i, Fin (n i) → ℤ) (pos : 0 < N) (ok : ∀ i, (D i).Valid)
    (total : ∀ i, (D i).total (place (A i) h) N (x i)) :
    ∃ j : Fin N, (∀ i, (D i).doubled (place (A i) (center N h j))) ∧
      2 * (w ⬝ᵥ h + ∑ i, (D i).w ⬝ᵥ x i) ≤
        N * (w ⬝ᵥ center N h j + ∑ i, (D i).doubleScore (place (A i) (center N h j))) := by
  have part (i) := sortedAverage (A i) pos (ok i) (total i)
  let p := fun j ↦ w ⬝ᵥ center N h j + ∑ i, (D i).doubleScore (place (A i) (center N h j))
  obtain ⟨j,_,best⟩ := univ.exists_max_image p ⟨⟨0,pos⟩,mem_univ _⟩
  refine ⟨j,fun i ↦ (part i).1 j,?_⟩
  have upper : (∑ q, p q) ≤ N * p j := by
    simpa using (sum_le_sum best : (∑ q, p q) ≤ ∑ _q : Fin N, p j)
  apply le_trans _ upper
  unfold p
  rw [mul_add,mul_sum,sum_add_distrib,← dotProduct_sum,sum_center h pos,
    dotProduct_smul,smul_eq_mul,sum_comm (s := univ) (t := (univ : Finset J))]
  exact add_le_add le_rfl (sum_le_sum fun i _ ↦ (part i).2)

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
