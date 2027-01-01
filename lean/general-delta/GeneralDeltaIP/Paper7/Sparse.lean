import GeneralDeltaChallenges.Paper7Longest
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Tactic.Linarith

/-! # Minimal-support nonnegative combinations

A dependence eliminates one positive coefficient without increasing the
sum. Since the right hand side and the independent columns are integral,
the surviving coefficients are rational.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Matrix Finset Gain

variable {ι : Type} {m r : ℕ}

private theorem shrink [Fintype ι] {v : ι → Fin r → ℝ} {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    (dep : ¬ LinearIndependent ℝ v) :
    ∃ (u : ι → ℝ) (j : ι), u j = 0 ∧ (∀ i, 0 ≤ u i) ∧
      ∑ i, u i ≤ ∑ i, b i ∧ ∑ i, u i • v i = ∑ i, b i • v i := by
  classical
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨a, ha, i, hi⟩ := dep
  have aux : ∃ q : ι → ℝ, ∑ j, q j • v j = 0 ∧ 0 ≤ ∑ j, q j ∧ q i ≠ 0 := by
    rcases le_total 0 (∑ j, a j) with h|h
    · exact ⟨a,ha,h,hi⟩
    · exact ⟨-a,by simp [sum_neg_distrib,ha],by simpa [sum_neg_distrib] using h,
        by simpa using hi⟩
  obtain ⟨q,hq,hq',hne⟩ := aux
  have ne : (univ.filter (fun i => 0 < q i)).Nonempty := by
    by_contra hn
    have nonpos (j) : q j ≤ 0 := le_of_not_gt fun h =>
      hn ⟨j,mem_filter.mpr ⟨mem_univ j,h⟩⟩
    have zero := le_antisymm (sum_nonpos (fun j _ => nonpos j)) hq'
    exact hne ((sum_eq_zero_iff_of_nonpos (fun j _ => nonpos j)).mp zero i (mem_univ i))
  obtain ⟨j,hj,low⟩ := exists_min_image _ (fun j => b j / q j) ne
  have qj := (mem_filter.mp hj).2
  let t := b j / q j
  have ht : 0 < t := div_pos (hb j) qj
  refine ⟨fun i => b i - t * q i, j, sub_eq_zero.mpr (div_mul_cancel₀ _ qj.ne').symm,
    fun i => sub_nonneg.mpr ?_,?_,?_⟩
  · rcases lt_or_ge 0 (q i) with h|h
    · exact (le_div_iff₀ h).mp (low i (mem_filter.mpr ⟨mem_univ i,h⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le h).trans (hb i).le
  · rw [sum_sub_distrib, ← mul_sum]
    exact sub_le_self _ (mul_nonneg ht.le hq')
  · simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hq, smul_zero, sub_zero]

private theorem minimal {A : Finset (Fin m)} (v : Fin m → Fin r → ℝ)
    {b : Fin m → ℝ} (hb : ∀ i ∈ A, 0 ≤ b i) :
    ∃ (D : Finset (Fin m)) (u : Fin m → ℝ), D ⊆ A ∧ (∀ i ∈ D, 0 ≤ u i) ∧
      (∑ i ∈ D, u i) ≤ ∑ i ∈ A, b i ∧
      (∑ i ∈ D, u i • v i) = ∑ i ∈ A, b i • v i ∧
      LinearIndependent ℝ (fun i : D => v i.val) := by
  classical
  let P (k : ℕ) := ∃ (D : Finset (Fin m)) (u : Fin m → ℝ),
    D.card = k ∧ D ⊆ A ∧ (∀ i ∈ D, 0 ≤ u i) ∧
      (∑ i ∈ D, u i) ≤ ∑ i ∈ A, b i ∧ (∑ i ∈ D, u i • v i) = ∑ i ∈ A, b i • v i
  have ex : ∃ k, P k := ⟨_,A,b,rfl,Subset.refl _,hb,le_rfl,rfl⟩
  obtain ⟨D,u,card,sub,hu,le,eq⟩ := Nat.find_spec ex
  have nz (w : Fin m → ℝ) (hw : ∀ i ∈ D, 0 ≤ w i)
      (cost : (∑ i ∈ D, w i) ≤ ∑ i ∈ D, u i)
      (vec : (∑ i ∈ D, w i • v i) = ∑ i ∈ D, u i • v i)
      (j : Fin m) (hj : j ∈ D) : w j ≠ 0 := by
    intro he
    refine (card_lt_card (erase_ssubset hj)).not_ge (card.trans_le (Nat.find_min' ex
      ⟨D.erase j,w,rfl,(erase_subset _ _).trans sub,fun i hi => hw i (mem_of_mem_erase hi),?_,?_⟩))
    · have h := sum_erase_add _ w hj
      rw [he,add_zero] at h
      exact h.trans_le (cost.trans le)
    · have h := sum_erase_add _ (fun i => w i • v i) hj
      rw [he,zero_smul,add_zero] at h
      exact h.trans (vec.trans eq)
  refine ⟨D,u,sub,hu,le,eq,?_⟩
  by_contra dep
  obtain ⟨w,j,hj,hw,cost,vec⟩ := shrink (b := fun i : D => u i.val)
    (fun i => lt_of_le_of_ne (hu i i.property) (nz u hu le_rfl rfl i i.property).symm) dep
  let w' := fun i => if h : i ∈ D then w ⟨i,h⟩ else 0
  have val (i : D) : w' i.val = w i := by simp [w',i.property]
  apply nz w' (fun i hi => by simpa [w',hi] using hw ⟨i,hi⟩) _ _ j j.property
    ((val j).trans hj)
  · rw [← sum_attach D w', ← sum_attach D u]
    simp only [val, attach_eq_univ]
    exact cost
  · rw [← sum_attach D (fun i => w' i • v i), ← sum_attach D (fun i => u i • v i)]
    simp only [val, attach_eq_univ]
    exact vec

/-- Transfer a rational linear equation in real variables to the
rationals, using independence for uniqueness of the coefficients. -/
private theorem rational [Fintype ι] (g : ι → Fin r → ℤ) (p : Fin r → ℤ)
    (ind : LinearIndependent ℝ (fun i => realGain (g i))) (b : ι → ℝ)
    (eq : ∑ i, b i • realGain (g i) = realGain p) :
    ∃ u : ι → ℚ, (∀ i, (u i : ℝ) = b i) ∧
      ∑ i, u i • ratGain (g i) = ratGain p := by
  let f := Algebra.linearMap ℚ ℝ
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective
  obtain ⟨L, hL⟩ := f.exists_leftInverse_of_injective hf
  have h1 : L 1 = 1 := by simpa [f] using LinearMap.congr_fun hL 1
  let u := fun i => L (b i)
  have he : ∑ i, u i • ratGain (g i) = ratGain p := by
    funext j
    have h : ∑ i, (g i j) • b i = p j • (1 : ℝ) := by
      simpa only [realGain,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,zsmul_eq_mul,
        mul_one,mul_comm] using congrFun eq j
    apply_fun L at h
    simp only [map_sum,map_zsmul,h1] at h
    simpa only [u,ratGain,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,zsmul_eq_mul,
      mul_one,mul_comm] using h
  refine ⟨u,?_,he⟩
  have he' : ∑ i, (u i : ℝ) • realGain (g i) = realGain p := by
    funext j
    have h := congrFun he j
    simp only [ratGain,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    simp only [realGain,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact_mod_cast h
  have zero : ∑ i, ((u i : ℝ) - b i) • realGain (g i) = 0 := by
    simp only [sub_smul,sum_sub_distrib,he',eq,sub_self]
  exact fun i => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp ind _ zero i)

private theorem unsigned {s : Fin m → ℤ} (v : Fin m → Fin r → ℤ)
    {A : Finset (Fin m)} (hs : ∀ i ∈ A, |s i| = 1)
    (ind : LinearIndependent ℝ (fun i : A => realGain (s i.val • v i.val))) :
    LinearIndependent ℚ (fun i : A => ratGain (v i.val)) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro q hq
  have h : ∑ i : A, (q i : ℝ) • realGain (v i.val) = 0 := by
    funext j
    have he := congrFun hq j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,ratGain] at he
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,realGain]
    exact_mod_cast he
  have signs (i : A) : s i.val = 1 ∨ s i.val = -1 := by
    have hh := hs i.val i.property
    exact (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hh
  have hz : ∑ i : A, ((q i : ℝ) * s i.val) • realGain (s i.val • v i.val) = 0 := by
    rw [← h]
    refine sum_congr rfl fun i _ => ?_
    rcases signs i with e|e <;> ext <;> simp [e,realGain]
  intro i
  have eq := Fintype.linearIndependent_iff.mp ind _ hz i
  rcases signs i with e|e <;> simpa [e] using eq

/-- Drop the independence restriction by reducing support. -/
theorem compress {s : Fin m → ℤ} (v : Fin m → Fin r → ℤ) {A : Finset (Fin m)}
    (hs : ∀ i ∈ A, |s i| = 1) (b : Fin m → ℝ) (hb : ∀ i ∈ A, 0 ≤ b i)
    {p : Fin r → ℤ} {L : ℕ}
    (he : ∑ i ∈ A, (b i * (s i : ℝ)) • realGain (v i) = (L : ℝ) • realGain p) :
    ∃ (D : Finset (Fin m)) (u : Fin m → ℚ), D ⊆ A ∧
      LinearIndependent ℚ (fun i : D => ratGain (v i.val)) ∧
      (∀ i ∈ D, 0 ≤ u i) ∧ ((∑ i ∈ D, u i : ℚ) : ℝ) ≤ ∑ i ∈ A, b i ∧
      ∑ i ∈ D, (u i * (s i : ℚ)) • ratGain (v i) = (L : ℚ) • ratGain p := by
  classical
  let g := fun i => s i • v i
  have eq : ∑ i ∈ A, b i • realGain (g i) = realGain ((L : ℤ) • p) := by
    have cast : realGain ((L : ℤ) • p) = (L : ℝ) • realGain p := by ext; simp [realGain]
    rw [cast, ← he]
    refine sum_congr rfl fun i _ => ?_
    ext
    simp [g,realGain,mul_assoc]
  obtain ⟨D,w,sub,nonneg,le,vec,ind⟩ := minimal (fun i => realGain (g i)) hb
  have target := vec.trans eq
  rw [← sum_attach D (fun i => w i • realGain (g i))] at target
  obtain ⟨a,ha,read⟩ := rational (fun i : D => g i.val) ((L : ℤ) • p) ind (fun i => w i.val) target
  let u := fun i => if h : i ∈ D then a ⟨i,h⟩ else 0
  have hu (i : D) : u i.val = a i := by simp [u,i.property]
  have cost (i) (hi : i ∈ D) : (u i : ℝ) = w i := by rw [show u i = a ⟨i,hi⟩ from hu ⟨i,hi⟩]; exact ha _
  refine ⟨D,u,sub,unsigned v (fun i hi => hs i (sub hi)) ind,?_,?_,?_⟩
  · intro i hi
    exact_mod_cast ((show 0 ≤ w i from nonneg i hi).trans_eq (cost i hi).symm)
  · rw [Rat.cast_sum]
    exact (sum_congr rfl cost).trans_le le
  · have cast : ratGain ((L : ℤ) • p) = (L : ℚ) • ratGain p := by ext; simp [ratGain]
    rw [← cast,← read,← sum_attach D (fun i => (u i * (s i : ℚ)) • ratGain (v i))]
    change ∑ i : D, (u i.val * (s i.val : ℚ)) • ratGain (v i.val) = _
    refine sum_congr rfl fun i _ => ?_
    ext
    simp [hu,g,ratGain,mul_assoc]

end GroupOptimization.GeneralDeltaIP.Paper.S7
