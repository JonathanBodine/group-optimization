import GeneralDeltaChallenges.FarmLP
import GeneralDeltaIP.SortedAverage.Results

/-! # Clearing the relaxation denominator and recovering the unique optimal heights -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm

open Matrix Finset

variable {n s N : ℕ} (F : Farm n s) (lo hi w : Fin n → ℤ) (m : ℤ)

def scaled (N : ℕ) (h : Fin n → ℤ) (x : F.Word) : Prop :=
  (∀ i, N * lo i ≤ 2 * h i ∧ 2 * h i ≤ N * hi i) ∧
    ∀ i, (F.site i).total (place (F.path i) h) N (x i)

def value (h : Fin n → ℤ) (x : F.Word) := 2 * (m * F.price x + w ⬝ᵥ h)

variable {F lo hi w m} {h : Fin n → ℤ} {x : F.Word}

theorem realize (w : Fin n → ℤ) (m : ℤ) (ok : F.inBox lo hi h) :
    ∃ x, F.scaled lo hi 2 h x ∧ F.value w m h x = 2 * F.tilted w m h := by
  choose x hx eq using fun i ↦ Site.doubleScore_attained (ok.1 i)
  have price_eq : F.price x = F.score h := sum_congr rfl fun i _ ↦ eq i
  refine ⟨x,⟨fun i ↦ ?_,hx⟩,?_⟩
  · have := ok.2 i
    norm_num
    omega
  rw [value,price_eq]
  rfl

theorem scaled.round (ok : F.Valid) (pos : 0 < N) (hm : 0 < m)
    (point : F.scaled lo hi N h x)
    (best : ∀ z, F.inBox lo hi z → (N:ℤ) * F.tilted w m z ≤ F.value w m h x)
    (sep : F.Separates lo hi w m) :
    F.Opt lo hi w m (fun i ↦ 2 * h i / (N:ℤ)) := by
  have member (j : Fin N) : F.inBox lo hi (center N h j) :=
    ⟨fun i ↦ (sortedAverage _ pos (ok i) (point.2 i)).1 j,
      fun i ↦ center_bounds h j i (point.1 i).1 (point.1 i).2⟩
  have profit : 2 * F.price x ≤ ∑ j, F.score (center N h j) := by
    unfold price score
    rw [mul_sum,sum_comm (s := (univ : Finset (Fin N)))]
    exact sum_le_sum fun i _ ↦ (sortedAverage _ pos (ok i) (point.2 i)).2
  have value_le : F.value w m h x ≤ ∑ j, F.tilted w m (center N h j) := by
    change _ ≤ ∑ j, (m * F.score (center N h j) + w ⬝ᵥ center N h j)
    rw [sum_add_distrib,← mul_sum,← dotProduct_sum,sum_center h pos,dotProduct_smul,
      smul_eq_mul,value]
    linarith only [mul_le_mul_of_nonneg_left profit hm.le]
  have equal (j : Fin N) : (N:ℤ) * F.tilted w m (center N h j) = F.value w m h x := by
    refine (best _ (member j)).antisymm (le_of_not_gt fun lt ↦ ?_)
    have strict := sum_lt_sum (s := univ) (fun i _ ↦ best _ (member i))
      ⟨j,mem_univ j,lt⟩
    rw [← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at strict
    exact strict.not_ge (mul_le_mul_of_nonneg_left value_le (Nat.cast_nonneg _))
  let j : Fin N := ⟨0,pos⟩
  have p : 0 < (N:ℤ) := by exact_mod_cast pos
  have common (i : Fin N) : center N h i = center N h j :=
    sep _ _ (member i).1 (member j).1 (member i).2 (member j).2
      (mul_left_cancel₀ p.ne' ((equal i).trans (equal j).symm))
  have eq : (fun i ↦ 2 * h i / (N:ℤ)) = center N h j := by
    have all := sum_center h pos
    rw [sum_congr rfl (fun i _ ↦ common i),sum_const,card_univ,Fintype.card_fin] at all
    funext i
    have e : (N:ℤ) * center N h j i = 2 * h i := by
      simpa [nsmul_eq_mul] using congrFun all i
    rw [← e,Int.mul_ediv_cancel_left _ p.ne']
  rw [eq]
  exact ⟨member j,fun z hz ↦ le_of_mul_le_mul_left ((best z hz).trans_eq (equal j).symm) p⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm
