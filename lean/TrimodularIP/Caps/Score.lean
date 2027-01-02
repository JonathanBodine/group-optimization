import TrimodularIP.Caps.Heavy

/-! # Equality cases of the free minimum in Claim 7.H -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}


def heavySites (T : Finset ι) (k i : ι) : ℝ :=
  bit T i + (if i = k then 4 else 0)

omit [Fintype ι] in
theorem heavyNN (T : Finset ι) (k i : ι) : 0 ≤ heavySites T k i := by
  unfold heavySites bit; split_ifs <;> norm_num

omit [Fintype ι] in
theorem heavySum (T S : Finset ι) (k : ι) :
    ∑ i ∈ S, heavySites T k i = ((S ∩ T).card : ℝ) + (if k ∈ S then 4 else 0) := by
  simp [heavySites,bit,sum_add_distrib]

omit [Fintype ι] in
theorem heavyScore (ht : T ⊆ I) (hc : T.card = 3) (hk : k ∈ I) (S : Finset ι) :
    score I S (heavySites T k) = ((S ∩ T).card : ℝ) + (if k ∈ S then 4 else 0) - 7/3 := by
  rw [score,heavySum,heavySum,inter_eq_right.mpr ht,hc,ite_eq_left hk]
  norm_num

omit [Fintype ι] in
theorem heavyLarge (ht : T ⊆ I) (hc : T.card = 3) (hn : k ∉ T) :
    (∑ j ∈ I.erase k, heavySites T k j) < heavySites T k k := by
  have hs : T ⊆ I.erase k := fun j hj ↦ mem_erase.mpr
    ⟨by rintro rfl; exact hn hj,ht hj⟩
  rw [heavySum,inter_eq_right.mpr hs,hc]
  norm_num [heavySites,bit,hn]

theorem heavyValue (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hf : Free D I (centered F r)) (ho : Optimal D I (centered F r) x)
    (hn : 0 ≤ realMat D *ᵥ x) (he : Over D I x (heavySites T k))
    (ha : Admissible D I (centered F r) S)
    (hs : ∀ W, Admissible D I (centered F r) W →
      score I W (heavySites T k) ≤ score I S (heavySites T k)) :
    centered F r x = score I S (heavySites T k) := by
  obtain ⟨y,W,hy,hy',ha',hw,_⟩ := freeValue h hx hf (a := heavySites T k)
    (fun i _ ↦ heavyNN _ _ _)
  have hm : y - x ∈ kernel D I := mem_kernel.mpr fun i hi ↦ by
    rw [mulVec_sub,Pi.sub_apply,he i hi,hy' i hi,sub_self]
  have hl := ha.dominant h hx hf x hn
  rw [score_over he ha.1] at hl
  exact le_antisymm ((ho _ hy hm).trans (hw.trans_le (hs _ ha'))) hl

theorem tightScore (ha : Dominant D I P S) (hx : 0 ≤ realMat D *ᵥ x)
    (he : P x = score I S (realMat D *ᵥ x)) (hb : Below D y x) :
    P y = wt D S y - wt D I y / 3 := by
  let Q := P - (wt D S - (1/3:ℝ) • wt D I)
  have ho : Optimal D ∅ Q x := by
    intro z hz _
    have hl := ha z hz
    simp only [Q,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,wt_eval,he]
    unfold score at *
    linarith
  have ek (v : Fin n → ℝ) : v ∈ kernel D ∅ := mem_kernel.mpr (by simp)
  have h1 := ho.tangent hx (ek y) fun i hi ↦ (hb i hi).ge
  have h2 := ho.tangent hx (ek (-y)) fun i hi ↦ by simp [hb i hi]
  rw [map_neg] at h2
  have ht := le_antisymm (neg_nonneg.mp h2) h1
  simp only [Q,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at ht
  linarith

/-- For the row through all four sites, every two of T together with k
give equality. -/
theorem heavyThree (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hf : Free D I (centered F r)) (ho : Optimal D I (centered F r) x)
    (hn : 0 ≤ realMat D *ᵥ x) (he : Over D I x (heavySites T k))
    (ht : T ⊆ I) (hm : Marked D I T) (hk : k ∈ I) (hk' : k ∉ T)
    (hi : i ∈ T) (ha : Admissible D I (centered F r) (insert k (T.erase i))) :
    centered F r x = 11/3 ∧
    ∀ y, Below D y x → centered F r y =
      position D k y + (wt D T y - position D i y) - wt D I y / 3 := by
  have hs : insert k (T.erase i) ∩ T = T.erase i := by
    ext l
    by_cases hl : l = k
    · simp [hl,hk']
    simp [hl]
  have hv : score I (insert k (T.erase i)) (heavySites T k) = 11/3 := by
    rw [heavyScore ht hm.1 hk,hs,card_erase_of_mem hi,hm.1];norm_num
  have hv' : centered F r x = score I (insert k (T.erase i)) (heavySites T k) := by
    refine heavyValue h hx hf ho hn he ha (fun W hw ↦ ?_)
    have hlt : W ∩ T ⊂ T := ⟨inter_subset_right,fun hn ↦
      hw.2.2 T (hn.trans inter_subset_left) hm⟩
    have hc := card_lt_card hlt
    rw [hm.1] at hc
    have hu : ((W ∩ T).card : ℝ) ≤ 2 := by exact_mod_cast (show (W ∩ T).card ≤ 2 by omega)
    rw [hv,heavyScore ht hm.1 hk]
    split <;> linarith
  refine ⟨hv'.trans hv,fun y hy ↦ ?_⟩
  rw [← score_over he ha.1] at hv'
  have eq := tightScore (ha.dominant h hx hf) hn hv' hy
  have hp : k ∉ T.erase i := fun h ↦ hk' (mem_erase.mp h).2
  rw [wt_eval,sum_insert hp] at eq
  rw [eq,wt_eval D T,← sum_erase_add _ _ hi,position_apply,position_apply]
  ring

theorem heavyOne (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hf : Free D I (centered F s)) (ho : Optimal D I (centered F s) x)
    (hn : 0 ≤ realMat D *ᵥ x) (he : Over D I x (heavySites T k))
    (ht : T ⊆ I) (hc : T.card = 3) (hk : k ∈ I) (hk' : k ∉ T)
    (hs : Through D F I s k) (hm : ∀ i ∈ T, ¬ Through D F I s i) :
    centered F s x = 5/3 := by
  have ha : Admissible D I (centered F s) {k} := by
    refine ⟨singleton_subset_iff.mpr hk,by simpa [Through] using hs,fun U hu hm ↦ ?_⟩
    have hh := card_le_card hu
    rw [hm.1,card_singleton] at hh
    omega
  have hv : score I {k} (heavySites T k) = 5/3 := by
    rw [heavyScore ht hc hk]
    norm_num [hk']
  refine Eq.trans (heavyValue h hx hf ho hn he ha (fun W hw ↦ ?_)) hv
  have hdis : W ∩ T = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦
    hm i (mem_inter.mp hi).2 (hw.2.1 i (mem_inter.mp hi).1)
  rw [hv,heavyScore ht hc hk,hdis]
  split <;> norm_num

end GroupOptimization.TrimodularIP.Caps
