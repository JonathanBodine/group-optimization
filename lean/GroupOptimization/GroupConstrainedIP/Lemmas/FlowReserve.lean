import GroupOptimization.GroupConstrainedIP.Lemmas.FlowTest
import GroupOptimization.Local.Sumsets

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Decoding

open Finset Positive.Local Ports
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {n e k m : ℕ} {P : TableGraph G n e k}
  {a : ℚ} {I : Finset (Fin k)} {H : AddSubgroup G}

/-- Greedy selection preserves every prefix sumset, and each selection
strictly increases its cardinality. -/
private lemma scan (A : Fin k → Finset G) (hz : ∀ j, 0 ∈ A j)
    (hr : ∀ j, j ∈ I ↔ sums A (Iio j) ≠ sums A (Iic j))
    (J : Finset (Fin k)) (lower : ∀ j ∈ J, Iic j ⊆ J) :
    sums A (I ∩ J) = sums A J ∧ (I ∩ J).card < (sums A J).card := by
  induction J using Finset.strongInductionOn
  · rename_i J ih
    rcases J.eq_empty_or_nonempty with rfl | h
    · have h0 : 0 ∈ sums A ∅ := zero_mem_sums (fun j _ ↦ hz j)
      simpa using card_pos.mpr (show (sums A ∅).Nonempty from ⟨_,h0⟩)
    let j := J.max' h
    have jm : j ∈ J := max'_mem _ h
    have eq : J = Iic j := Subset.antisymm
      (fun i hi ↦ mem_Iic.mpr (le_max' _ _ hi)) (lower j jm)
    have lt : Iio j ⊂ J := by
      rw [eq]
      exact ⟨fun i hi ↦ mem_Iic.mpr (mem_Iio.mp hi).le, fun bad ↦
        lt_irrefl j (mem_Iio.mp (bad (mem_Iic.mpr le_rfl)))⟩
    obtain ⟨he, hc⟩ := ih _ lt (fun _ hi _ hu ↦
      mem_Iio.mpr (lt_of_le_of_lt (mem_Iic.mp hu) (mem_Iio.mp hi)))
    have ins : Iic j = insert j (Iio j) := by
      ext i
      simp [le_iff_eq_or_lt]
    rw [eq]
    by_cases hj : j ∈ I
    · have H : sums A (Iio j) ⊂ sums A (Iic j) :=
        ssubset_of_subset_of_ne (sums_mono (fun _ _ ↦ hz _) (eq ▸ lt.1)) ((hr j).mp hj)
      have si : I ∩ Iic j = insert j (I ∩ Iio j) := by
        rw [ins]; ext i; by_cases hi : i = j <;> simp [hi, hj, le_iff_eq_or_lt]
      rw [si]
      constructor
      · apply Subset.antisymm (sums_mono (fun _ _ ↦ hz _) (si ▸ inter_subset_right))
        intro g hg
        rw [ins] at hg
        obtain ⟨f,hf,rfl⟩ := mem_sums.mp hg
        rw [sum_insert (by simp)]
        apply add_mem_sums_insert (by simp) (hf _ (mem_insert_self ..))
        rw [he]
        exact mem_sums.mpr ⟨f,fun _ hi ↦ hf _ (mem_insert_of_mem hi),rfl⟩
      · rw [card_insert_of_notMem (by simp)]
        exact lt_of_le_of_lt hc (card_lt_card H)
    · have si : I ∩ Iic j = I ∩ Iio j := by
        rw [ins]; ext i; by_cases hi : i = j <;> simp [hi, hj, le_iff_eq_or_lt]
      rw [si, ← not_ne_iff.mp (mt (hr j).mpr hj)]
      exact ⟨he,hc⟩

structure Reserve (P : TableGraph G n e k) (a : ℚ) (I : Finset (Fin k)) (H : AddSubgroup G)
    (m : ℕ) : Prop where
  outside : ∀ ⦃j h c⦄, j ∉ I → (P.table j).offers 0 h c → c < 3*a → h ∈ H
  bring : ∀ h ∈ H, ∃ (u : Fin k → G) (b : Fin k → ℚ),
    (∀ j ∈ I, (P.table j).offers 0 (u j) (b j)) ∧
    ∑ j ∈ I, u j = h ∧ ∑ j ∈ I, b j ≤ 3*m*a

theorem reserve (hr : Reserved P a I H) (ha : 0 < a) (hm : Fintype.card G ≤ m)
    (hz : ∀ j, (P.table j).offers 0 0 0) : Reserve P a I H m := by
  let A := fun j ↦ univ.filter (fun h ↦ ∃ c, (P.table j).offers 0 h c ∧ c < 3*a)
  have mem (j) (h) : h ∈ A j ↔ ∃ c, (P.table j).offers 0 h c ∧ c < 3*a := by simp [A]
  have free (j) : 0 ∈ A j := (mem j _).mpr ⟨0,hz j,by positivity⟩
  have corr (J) : corrections P a J = ↑(sums A J) := by
    ext g
    simp only [corrections,Set.mem_ofPred_eq,mem_coe,mem_sums,mem]
    exact exists_congr fun _ ↦ by rw [and_comm,eq_comm]
  have hr' (j) : j ∈ I ↔ sums A (Iio j) ≠ sums A (Iic j) := by
    rw [hr.1, corr, corr, Ne, Ne, Finset.coe_inj]
  obtain ⟨he,hc⟩ := scan A free hr' univ (fun _ _ ↦ subset_univ _)
  rw [inter_univ] at he hc
  have per (g) : g ∈ H ↔ g ∈ periods (sums A univ) := by
    rw [hr.2,corr]
    constructor
    · exact fun h ↦ mem_periods.mpr fun b hb ↦ by rw [add_comm]; exact (h b).mp hb
    · intro h b
      rw [mem_coe,mem_coe]
      constructor
      · intro hb; rw [add_comm]; exact mem_periods.mp h hb
      · intro hb
        have t := mem_periods.mp ((periods _).neg_mem h) hb
        simpa [add_comm, add_left_comm, add_assoc] using t
  constructor
  · intro j g c hj hg hcost
    refine (per _).mpr (mem_periods.mpr fun b hb ↦ ?_)
    rw [← he] at hb
    exact sums_mono (fun _ _ ↦ free _) (subset_univ _)
      (add_mem_sums_insert hj ((mem _ _).mpr ⟨_,hg,hcost⟩) hb)
  · intro g hg
    have hg' : g ∈ sums A I := by
      rw [he]
      simpa using mem_periods.mp ((per _).mp hg) (zero_mem_sums (fun _ _ ↦ free _))
    obtain ⟨u,hu,eq⟩ := mem_sums.mp hg'
    choose! b hb using fun j hj ↦ (mem j _).mp (hu j hj)
    refine ⟨u,b,fun j hj ↦ (hb j hj).1,eq,?_⟩
    refine (sum_le_sum (fun j hj ↦ (hb j hj).2.le)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hle : (I.card : ℚ) ≤ m := by
      exact_mod_cast hc.le.trans ((card_le_univ _).trans hm)
    nlinarith

end GroupOptimization.GroupConstrainedIP.Decoding
