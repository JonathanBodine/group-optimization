import GeneralDeltaChallenges.Paper7Longest
import GeneralDeltaIP.WordExchange.Types
import GeneralDeltaIP.CutEquivalence.Results
import GeneralDeltaIP.Halving.Results

/-! # Choosing longest conformal partitions in an arbitrary sublattice -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Matrix Finset Gain
open private conformal_sum from GeneralDeltaIP.Halving.Results
open private inherit_sign from GeneralDeltaIP.CutEquivalence.Decompose

variable {N m r B : ℕ} {Y : Submodule ℤ (Fin N → ℤ)}
  {W : Matrix (Fin r) (Fin N) ℤ} {x : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

theorem Parts.subsum (hf : Parts Y x f) (A : Finset (Fin m)) :
    Conformal x (∑ i ∈ A, f i) :=
  conformal_sum hf.total hf.signs A

theorem Parts.subsum_ne (hf : Parts Y x f) {A : Finset (Fin m)} (hne : A.Nonempty) :
    ∑ i ∈ A, f i ≠ 0 := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hf.nz i)
  intro he
  have eq : ∑ t ∈ A, f t j = 0 := by simpa [Finset.sum_apply] using congrFun he j
  rcases le_total 0 (x j) with h | h
  · exact hj (sum_eq_zero_iff_of_nonneg (fun t _ => (hf.signs t j).1 h) |>.mp eq i hi)
  · exact hj (sum_eq_zero_iff_of_nonpos (fun t _ => (hf.signs t j).2 h) |>.mp eq i hi)

private theorem count_le (hf : Parts Y x f) : m ≤ (∑ j, |x j|).toNat := by
  have one (i : Fin m) : 1 ≤ ∑ j, |f i j| := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hf.nz i)
    exact (Int.add_one_le_of_lt (abs_pos.mpr hj)).trans
      (single_le_sum (f := fun j => |f i j|) (fun _ _ => abs_nonneg _) (mem_univ j))
  have bound : (m : ℤ) ≤ ∑ j, |x j| := by
    calc
      _ ≤ ∑ i, ∑ j, |f i j| := by simpa using sum_le_sum (s := univ) (fun i _ => one i)
      _ = ∑ j, ∑ i, |f i j| := Finset.sum_comm
      _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        have he : ∑ i, f i j = x j := by simpa [Finset.sum_apply] using congrFun hf.total j
        rcases le_total 0 (x j) with h|h
        · rw [abs_of_nonneg h,← he]
          exact sum_congr rfl fun i _ => abs_of_nonneg ((hf.signs i j).1 h)
        · rw [abs_of_nonpos h,← he,← sum_neg_distrib]
          exact sum_congr rfl fun i _ => abs_of_nonpos ((hf.signs i j).2 h)
  omega

theorem single_part (hx : x ∈ Y) (hne : x ≠ 0) : Parts Y x (fun _ : Fin 1 => x) :=
  ⟨fun _ => hx, fun _ => hne, fun _ _ => ⟨id,id⟩, by simp⟩

theorem cheapest_longest (W : Matrix (Fin r) (Fin N) ℤ) (hx : x ∈ Y) (hne : x ≠ 0) :
    ∃ (m : ℕ) (f : Fin m → Fin N → ℤ), Longest Y x f ∧
      ∀ g : Fin m → Fin N → ℤ, Parts Y x g →
        ∑ i, energy (readings W f i) ≤ ∑ i, energy (readings W g i) := by
  classical
  let P (m : ℕ) := ∃ f : Fin m → Fin N → ℤ, Parts Y x f
  let m := Nat.findGreatest P (∑ j, |x j|).toNat
  have start : P 1 := ⟨_,single_part hx hne⟩
  obtain ⟨f, hf⟩ := Nat.findGreatest_spec (count_le (single_part hx hne)) start
  let cost (e : ℤ) := ∃ g : Fin m → Fin N → ℤ, Parts Y x g ∧
    e = ∑ i, energy (readings W g i)
  have lower : ∀ e, cost e → 0 ≤ e := by
    rintro _ ⟨g, _, rfl⟩
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨_, ⟨g, hg, rfl⟩, hmin⟩ := Int.exists_least_of_bdd (P := cost)
    ⟨0, lower⟩ ⟨_, f, hf, rfl⟩
  refine ⟨m, g, ⟨hg, ?_⟩, fun u hu => hmin _ ⟨u, hu, rfl⟩⟩
  intro t f hf
  exact Nat.le_findGreatest (count_le hf) (show P t from ⟨f,hf⟩)

def LatticeCuts (Y : Submodule ℤ (Fin N → ℤ)) (W : Matrix (Fin r) (Fin N) ℤ) (B : ℕ) : Prop :=
  ∀ x ∈ Y, ∀ p q : Fin r → ℤ, ∀ n : ℕ, q ⬝ᵥ p = 1 → W *ᵥ x = (n : ℤ) • p → B < n →
    ∃ (v : Fin N → ℤ) (j : ℕ), 0 < j ∧ j < n ∧ v ∈ Y ∧
      W *ᵥ v = (j : ℤ) • p ∧ Conformal x v

theorem gain_ne {n : ℕ} {p q : Fin r → ℤ} (hn : 0 < n) (hp : q ⬝ᵥ p = 1)
    (hw : W *ᵥ x = (n : ℤ) • p) : x ≠ 0 := by
  intro he
  have e := congrArg (fun y => q ⬝ᵥ y) hw
  simp only [he, mulVec_zero, dotProduct_zero, dotProduct_smul, hp, smul_eq_mul, mul_one] at e
  omega

theorem LatticeCuts.splits (cut : LatticeCuts Y W B) : LatticeSplits Y W B := by
  intro x hx p q n hn hp gain
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases le_or_gt n B with small|large
    · exact ⟨1,_,single_part hx (gain_ne hn hp gain), fun _ => ⟨n,hn,small,gain⟩⟩
    obtain ⟨a,j,hj,hjn,ha,ga,box⟩ := cut x hx p q n hp gain large
    have hg : W *ᵥ (x-a) = ((n-j : ℕ) : ℤ) • p := by
      rw [mulVec_sub,gain,ga,Nat.cast_sub hjn.le,sub_smul]
    obtain ⟨k,v,hv,vok⟩ := ih j hjn a ha hj ga
    obtain ⟨l,y,hy,yok⟩ := ih (n-j) (by omega) (x-a) (Y.sub_mem hx ha) (by omega) hg
    refine ⟨k+l,Fin.append v y,⟨?_,?_,?_,?_⟩,?_⟩
    · intro i
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]
      · exact hv.mem _
      · exact hy.mem _
    · intro i
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]
      · exact hv.nz _
      · exact hy.nz _
    · intro i t
      cases i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact inherit_sign (box t) (hv.signs i t)
      | right i =>
        rw [Fin.append_right]
        refine inherit_sign ?_ (hy.signs i t)
        have := box t
        rw [Pi.sub_apply]
        omega
    · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,hv.total,hy.total,add_sub_cancel]
    · intro i
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]
      · exact vok _
      · exact yok _

end GroupOptimization.GeneralDeltaIP.Paper.S7
