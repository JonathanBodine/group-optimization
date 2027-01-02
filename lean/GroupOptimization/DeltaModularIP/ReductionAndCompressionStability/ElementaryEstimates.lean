import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.BasicProperties
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

private theorem elementaryEstimates_aux_extend [Fintype E] [Fintype F] (V : BinarySpace E)
    (W : BinarySpace F) (ex : ZeroParallelExtension V W) : dreg W = dreg V := by
  obtain ⟨f, rfl, cols⟩ := ex
  apply le_antisymm _ (Replication.regularDistance_copies_le f W)
  have each (i : F) : ∃ a : Dual (ZMod 2) (E → ZMod 2),
      (a = 0 ∨ ∃ j, a = LinearMap.proj j) ∧ ∀ w ∈ W, a (w ∘ f) = w i := by
    rcases cols i with zero | ⟨e, eq⟩
    · exact ⟨0, .inl rfl, fun w hw ↦ (zero w hw).symm⟩
    exact ⟨LinearMap.proj e, .inr ⟨e, rfl⟩, fun w hw ↦ (eq w hw).symm⟩
  choose a kind eval using each
  let g := LinearMap.pi a
  have back : (W.map (read (ZMod 2) f)).map g = W := by
    ext x
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [show g (read (ZMod 2) f w) = w from funext fun i ↦ eval i w hw]
    exact fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, funext fun i ↦ eval i x hx⟩
  obtain ⟨R, reg, eq⟩ := Binary.exists_closest (W.map (read (ZMod 2) f))
  have rg : Binary.Regular (R.map g) := by
    apply Shared.Device.copyBits R g reg
    intro i
    rcases kind i with zero | ⟨j, copy⟩
    · exact .inl fun x _ ↦ DFunLike.congr_fun zero x
    exact .inr ⟨j, fun x _ ↦ DFunLike.congr_fun copy x⟩
  have le := Binary.distance_map_le (W.map (read (ZMod 2) f)) R g
  rw [back, eq] at le
  exact (rg.bound W).trans le

/-- Among at most six nonzero columns in three rows a direction is missing.
Send it to the all-ones column so that every column has weight at most two. -/
private theorem elementaryEstimates_aux_small [Fintype E] (V : BinarySpace E)
    (small : Nat.card E ≤ 6) (low : finrank (ZMod 2) (Binary.dual V) ≤ 3) :
    Binary.Regular V := by
  have dim := Binary.finrank_add_finrank_dual V
  have quot := V.finrank_quotient_add_finrank
  rw [finrank_pi] at quot
  obtain ⟨g, inj⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank (ZMod 2) ((E → ZMod 2) ⧸ V) ≤ finrank (ZMod 2) (Fin 3 → ZMod 2) by
      rw [finrank_pi, Fintype.card_fin]; omega)
  let f := g.comp V.mkQ
  let col : Option E → Fin 3 → ZMod 2 := fun e ↦ e.elim 0 (fun i ↦ f (Pi.single i 1))
  have miss : ¬ Surjective col := by
    intro sur
    have h := Fintype.card_le_of_surjective col sur
    rw [Fintype.card_option, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
    rw [Nat.card_eq_fintype_card] at small
    omega
  unfold Surjective at miss
  push Not at miss
  obtain ⟨w, hw⟩ := miss
  have nz : w ≠ 0 := Ne.symm (hw none)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nz
  have one : w i = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hi
  let h := LinearMap.id (R := ZMod 2) (M := Fin 3 → ZMod 2) +
    (LinearMap.proj i).smulRight (w + 1)
  have apply_h (x) (j) : h x j = x j + x i * (w j + 1) := rfl
  have twice (x) : h (h x) = x := by
    funext j
    simp only [apply_h, one]
    exact (by decide : ∀ a b c : ZMod 2,
      a + b * (c + 1) + (b + b * (1 + 1)) * (c + 1) = a) _ _ _
  have ker : LinearMap.ker (h.comp f) = V := by
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr
      (show LeftInverse h h from twice).injective), show f = g.comp V.mkQ from rfl,
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr inj), Submodule.ker_mkQ]
  rw [← ker]
  apply Pair.graphicKernel
  intro e
  have exists_zero : ∃ j, h (f (Pi.single e 1)) j = 0 := by
    by_contra! all
    have eq : h (f (Pi.single e 1)) = 1 :=
      funext fun j ↦ (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (all j)
    apply hw (some e)
    change f (Pi.single e 1) = w
    rw [← twice (f _), eq]
    funext j
    rw [apply_h]
    exact (by decide : ∀ a : ZMod 2, 1 + 1 * (a + 1) = a) _
  obtain ⟨j, hj⟩ := exists_zero
  rw [Nat.card_coe_set_eq]
  refine (Set.ncard_le_ncard (t := ({j}ᶜ : Set (Fin 3))) ?_).trans (by
    rw [Set.ncard_compl]; simp)
  rintro k live (rfl : k = j)
  exact live hj

/-- Lemma B.15 (Elementary estimates). In `MinorOn V F M'`, choose D with F ⊆ D.
Take the section on D by pinning Dᶜ to zero, then delete D ∖ F to obtain M' on F.
Any lift of a minor cut bounds its order from above. An edit changes the order by at most
twice its distance. Both sandwich inclusions have codimension the cut order and give
distance bounds. Distance to regularity is subadditive over direct sums and unchanged
by zero and parallel extensions. All spaces on at most six elements are regular. -/
theorem elementaryEstimates [Fintype E] (V V' : BinarySpace E) (X : Set E) :
    (∀ (F : Set E) (M' : BinarySpace F), MinorOn V F M' →
      ∀ (Y : Set F) (Y' : Set E), Y' ⊆ Fᶜ → conn M' Y ≤ conn V (Subtype.val '' Y ∪ Y')) ∧
    |(conn V X : ℤ) - conn V' X| ≤ 2 * (dist V V' : ℤ) ∧
    (let S := cutSum X (sect V X) (sect V Xᶜ)
     let P := cutSum X (proj V X) (proj V Xᶜ)
     S ≤ V ∧ V ≤ P ∧ finrank (ZMod 2) V - finrank (ZMod 2) S = conn V X ∧
     finrank (ZMod 2) P - finrank (ZMod 2) V = conn V X ∧
     dreg V ≤ conn V X + dreg (sect V X) + dreg (sect V Xᶜ) ∧
     dreg V ≤ conn V X + dreg (proj V X) + dreg (proj V Xᶜ)) ∧
    (∀ {F : Type} [Fintype F] (W : BinarySpace F), dreg (directSum V W) ≤ dreg V + dreg W) ∧
    (∀ {F : Type} [Fintype F] (W : BinarySpace F), ZeroParallelExtension V W → dreg W = dreg V) ∧
    (Nat.card E ≤ 6 → Regular V) := by
  refine ⟨?_, ?_, ?_, fun W ↦ Binary.regularDistance_directSum_le V W,
    fun W ↦ elementaryEstimates_aux_extend V W, ?_⟩
  · rintro F _ ⟨D, h, rfl⟩ Y Y' sub
    let S := Subtype.val '' Y ∪ Y'
    obtain ⟨Z,rfl⟩ : ∃ Z : Set E, Zᶜ = D := ⟨Dᶜ,compl_compl D⟩
    let f : F ↪ ↥(Zᶜ) := ⟨Set.inclusion h,Set.inclusion_injective h⟩
    have eq : Y = (Subtype.val ∘ f) ⁻¹' S := by
      ext i
      exact ⟨fun hi ↦ .inl ⟨i,hi,rfl⟩, fun hi ↦ by
        rcases hi with ⟨j,hj,e⟩ | out
        · exact (Subtype.ext e : j = i) ▸ hj
        exact (sub out i.property).elim⟩
    have cut := (basicProperties V V V S).2.2.2.1.2 Z f
    rw [← eq] at cut
    exact cut
  · rw [conn_eq, conn_eq, dist_eq, abs_le]
    have := Binary.cutOrder_le_add_two_mul_distance V V' X
    have h := Binary.cutOrder_le_add_two_mul_distance V' V X
    rw [Binary.distance_comm] at h
    omega
  · dsimp only
    rw [conn_eq, cutSum_eq, cutSum_eq, sect_eq, sect_eq, proj_eq, proj_eq]
    refine ⟨Binary.cutSum_sectionSpace_le V X, Binary.le_cutSum_project V X, ?_, ?_, ?_, ?_⟩
    · rw [Binary.finrank_cutSum]
      have := Binary.finrank_sectionSpace_add_finrank_project V X
      have h := Binary.cutOrder_add_finrank_sectionSpace V Xᶜ
      rw [Binary.cutOrder_compl] at h
      omega
    · rw [Binary.finrank_cutSum]; rfl
    · rw [add_assoc, add_comm]
      exact (Flag.split V X).2
    rw [add_assoc, add_comm]
    exact (Flag.split V X).1
  intro small
  by_cases h : finrank (ZMod 2) (Binary.dual V) ≤ 3
  · exact elementaryEstimates_aux_small V small h
  apply Binary.regular_dual_iff.mp
  apply elementaryEstimates_aux_small _ small
  rw [Binary.dual_dual]
  rw [Nat.card_eq_fintype_card] at small
  have := Binary.finrank_add_finrank_dual V
  omega

end GroupOptimization.DeltaModularIP.Reduction
end
