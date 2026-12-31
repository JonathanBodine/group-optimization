import GeneralDeltaChallenges.MosaicTangle
import GeneralDeltaIP.Grid.Disjoint
import GeneralDeltaIP.Grid.Color

/-! # Concentrating the minority color on the intersections of mixed lines -/

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Grid Binary

variable {n : ℕ} {S : Set (Edge n)}

private theorem incident (e : Edge n) : ∃ i j, e ∈ sides (n := n) i j := by
  have adj (i : Fin n) (j : Fin (n+1)) : ∃ k : Fin n, j = k.castSucc ∨ j = k.succ := by
    cases j using Fin.cases with
    | zero => exact ⟨⟨0,Nat.zero_lt_of_lt i.isLt⟩,.inl rfl⟩
    | succ k => exact ⟨k,.inr rfl⟩
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · obtain ⟨k,hk⟩ := adj i j
    exact ⟨i,k,by rcases hk with rfl|rfl <;> simp [sides]⟩
  obtain ⟨k,hk⟩ := adj j i
  exact ⟨k,j,by rcases hk with rfl|rfl <;> simp [sides]⟩

private theorem uniform {i j : Fin n} (pure : ¬ Mixed S i j)
    {e f : Edge n} (he : e ∈ sides i j) (hf : f ∈ sides i j) : e ∈ S ↔ f ∈ S :=
  ⟨fun h ↦ by_contra fun hn ↦ pure ⟨⟨e,he,h⟩,f,hf,hn⟩,
   fun h ↦ by_contra fun hn ↦ pure ⟨⟨f,hf,h⟩,e,he,hn⟩⟩

private theorem off_line (A : Set (Fin n)) (h : Nat.card A < n) : ∃ i, i ∉ A := by
  by_contra! hn
  rw [Set.eq_univ_of_forall hn] at h
  simp at h

theorem minority : Minority := by
  classical
  intro n S large cut
  obtain ⟨hr,hc⟩ := mixedLines n S
  obtain ⟨a,ha⟩ := off_line (rows S) (by omega)
  obtain ⟨b,hb⟩ := off_line (cols S) (by omega)
  let f : ↥(rows S) × ↥(cols S) × Fin 4 → Edge n := fun ⟨i,j,k⟩ ↦
    ![Sum.inl (i.val,j.val.castSucc), Sum.inl (i.val,j.val.succ),
      Sum.inr (i.val.castSucc,j.val), Sum.inr (i.val.succ,j.val)] k
  have size : (Set.range f).ncard ≤ 1600 := by
    rw [← Nat.card_coe_set_eq]
    apply (Nat.card_le_card_of_surjective (Set.rangeFactorization f)
      Set.rangeFactorization_surjective).trans
    rw [Nat.card_prod,Nat.card_prod,Nat.card_fin]
    exact Nat.mul_le_mul (show Nat.card (rows S) ≤ 20 by omega)
      (Nat.mul_le_mul_right 4 (show Nat.card (cols S) ≤ 20 by omega))
  have color (e : Edge n) (out : e ∉ Set.range f) : e ∈ S ↔ Sum.inl (a,0) ∈ S := by
    obtain ⟨i,j,he⟩ := incident e
    by_cases hi : i ∈ rows S
    · have hj : j ∉ cols S := by
        intro hit
        apply out
        rcases he with rfl|rfl|rfl|rfl
        · exact ⟨(⟨i,hi⟩,⟨j,hit⟩,0),rfl⟩
        · exact ⟨(⟨i,hi⟩,⟨j,hit⟩,1),rfl⟩
        · exact ⟨(⟨i,hi⟩,⟨j,hit⟩,2),rfl⟩
        exact ⟨(⟨i,hi⟩,⟨j,hit⟩,3),rfl⟩
      exact (uniform (fun h ↦ hj ⟨i,h⟩) he (by simp [sides])).trans
        ((col_color hj i.castSucc).trans (common_color ha hj).symm)
    exact (uniform (fun h ↦ hi ⟨j,h⟩) he (by simp [sides])).trans
      ((row_color hi j.castSucc).trans ((common_color hi hb).trans (common_color ha hb).symm))
  by_cases hit : Sum.inl (a,0) ∈ S
  · right
    exact (Set.ncard_le_ncard (show Sᶜ ⊆ Set.range f from
      fun e he ↦ by_contra fun out ↦ he ((color e out).mpr hit))).trans size
  left
  exact (Set.ncard_le_ncard (show S ⊆ Set.range f from
    fun e he ↦ by_contra fun out ↦ hit ((color e out).mp he))).trans size

end GroupOptimization.GeneralDeltaIP.Mosaic
