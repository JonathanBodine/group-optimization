import GeneralDeltaChallenges.BorderPivot
import GeneralDeltaIP.RepairBasics.Results

/-! # Exchanging pivot rows for silent columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Border

open Relations Block PairRepair Function Finset
open scoped Classical

variable {I R : Type} [Fintype R] {U : Space I} {A D B : Set I} {v : I → Bits I}

private def comb (v : I → Bits I) (p : R → D) (x : Bits R) : Bits I :=
  ∑ r, x r • v (p r).val

private theorem at_comb (v : I → Bits I) (p : R → D) (x : Bits R) (i : I) :
    comb v p x i = ∑ r, x r * v (p r).val i := by
  rw [comb, Finset.sum_apply]
  rfl

private theorem comb_mem (fr : Frame U A D B v) (p : R → D) (x : Bits R) :
    comb v p x ∈ U :=
  U.sum_mem (fun r _ ↦ U.smul_mem _ (fr.basis.2 _ (.inl (p r).property)).1)

private theorem comb_off (fr : Frame U A D B v) (p : R → D) (x : Bits R)
    {i : I} (hi : i ∈ D ∪ B) (off : i ∉ Set.range (Subtype.val ∘ p)) :
    comb v p x i = 0 := by
  rw [at_comb]
  apply Finset.sum_eq_zero
  intro r _
  have ne : i ≠ (p r).val := fun eq ↦ off ⟨r,eq.symm⟩
  rw [(fr.basis.2 _ (.inl (p r).property)).2 i hi, ite_eq_right ne, mul_zero]

private theorem comb_on (fr : Frame U A D B v) (p : R → D) (x : Bits R)
    (inj : Injective p) (s : R) : comb v p x (p s).val = x s := by
  rw [at_comb, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · rw [(fr.basis.2 _ (.inl (p s).property)).2 _ (.inl (p s).property), ite_eq_left rfl, mul_one]
  intro r _ ne
  have diff : (p s).val ≠ (p r).val := fun eq ↦ ne (inj (Subtype.ext eq.symm))
  rw [(fr.basis.2 _ (.inl (p r).property)).2 _ (.inl (p s).property), ite_eq_right diff, mul_zero]

theorem enter : Enter := by
  intro I R C _ _ _ U A D B v p q fr inj _ obs D' x hx vanish
  let w := fun r ↦ x (p r).val
  have eq : x = comb v p w := by
    apply fr.basis.1.1.agree hx (comb_mem fr p w)
    intro i hi
    by_cases hit : i ∈ Set.range (Subtype.val ∘ p)
    · obtain ⟨r,rfl⟩ := hit
      exact (comb_on fr p w inj r).symm
    rw [comb_off fr p w hi hit]
    apply vanish
    exact hi.elim (fun hd ↦ .inl (.inl ⟨hd, hit⟩)) Or.inr
  have zero : w = 0 := by
    apply obs.2.2.1
    funext c
    have h := vanish (q c).val (.inl (.inr ⟨c,rfl⟩))
    rw [eq, at_comb] at h
    exact h
  rw [eq, zero]
  simp [comb]

theorem cancel : Cancel := by
  intro I R C _ _ _ U A D B v p q fr _ _ obs D' i hi
  obtain ⟨w,hit,silent⟩ := obs.2.2.2 (⟨i,hi⟩ : B)
  refine ⟨v i - comb v p w, mem_cut.mpr
    ⟨U.sub_mem (fr.basis.2 i (.inr hi)).1 (comb_mem fr p w), ?_⟩, ?_⟩
  · rintro j (⟨hd,off⟩ | ⟨c,rfl⟩)
    · have ne : j ≠ i := fun eq ↦ Set.disjoint_left.mp fr.away hd (eq.symm ▸ fr.terminals hi)
      rw [Pi.sub_apply, comb_off fr p w (.inl hd) off,
        (fr.basis.2 i (.inr hi)).2 j (.inl hd), ite_eq_right ne, sub_zero]
    rw [Pi.sub_apply, sub_eq_zero, at_comb]
    exact (congrFun hit c).symm
  intro j hj
  have hz : comb v p w j = 0 := (at_comb v p w j).trans (congrFun silent ⟨j,hj⟩)
  rw [Pi.sub_apply, hz, sub_zero]

end GroupOptimization.GeneralDeltaIP.Border
