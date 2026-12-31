import GeneralDeltaChallenges.DetourCount
import GeneralDeltaIP.Binary.Metric

/-! # Rank loss and the number of missing physical observations -/

namespace GroupOptimization.GeneralDeltaIP.Detour

open Binary Relations Subdivision Switch BoxGrid Module Finset
open scoped Classical

/-- On a tied graph a potential with zero differences is constant. Even
rows cannot detect the choice of that constant. -/
private theorem no_hidden {E V I : Type} [Fintype V] (a z : E → V)
    (A : I → Bits V) (even : Switch.Even A) (tied : Tied a z Set.univ) :
    system a z A ⊓ LinearMap.ker (phys E I) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨⟨w,rfl⟩,hw⟩
  have zero : diff (ZMod 2) a z w = 0 := LinearMap.mem_ker.mp hw
  have const : ∃ c, ∀ v, w v = c := by
    cases isEmpty_or_nonempty V with
    | inl => exact ⟨0,fun v ↦ isEmptyElim v⟩
    | inr h =>
      obtain ⟨o⟩ := h
      exact ⟨w o,fun v ↦ tied w (fun e _ _ ↦
        (sub_eq_zero.mp (show w (z e) - w (a e) = 0 from congrFun zero e)).symm)
        v trivial o trivial⟩
  obtain ⟨c,hc⟩ := const
  rw [Submodule.mem_bot]
  funext j
  cases j with
  | inl e => exact congrFun zero e
  | inr i =>
    change A i ⬝ᵥ w = 0
    simp only [dotProduct,hc,← Finset.sum_mul,even i,zero_mul]

theorem near : Near := by
  intro E V I _ _ _ a z U A b dim dist even tied lift
  have proj : (system a z A).map (phys E I) = tension (ZMod 2) a z := by
    ext y
    constructor
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨w,rfl⟩
    rintro ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,rfl⟩
  have rank := finrank_map_add_finrank_inf_ker (system a z A) (phys E I)
  rw [proj,no_hidden a z A even tied,finrank_bot,add_zero] at rank
  have common : U.map (phys E I) ⊓ tension (ZMod 2) a z ≤
      (system a z A ⊓ U).map (phys E I) := by
    rintro _ ⟨h,⟨w,rfl⟩⟩
    exact ⟨_,⟨⟨w,rfl⟩,lift w h⟩,rfl⟩
  have bound := (Submodule.finrank_mono common).trans (Submodule.finrank_map_le _ _)
  rw [distance_le_iff] at dist ⊢
  rw [← rank,dim]
  exact ⟨dist.2.trans (Nat.add_le_add_right bound _),dist.2.trans (Nat.add_le_add_right bound _)⟩

/-- Each nonempty fiber of the hidden word map fits in a single thin row,
since its common word is nonzero at some observation. -/
theorem fewMissing : FewMissing := by
  intro F V I _ _ _ U C S y n k rank thin cand hidden
  let W := U ⊓ LinearMap.ker (phys F I)
  let t : S → W := fun v ↦ ⟨Sum.elim (0 : Bits F) (y v),hidden v v.property,
    LinearMap.mem_ker.mpr rfl⟩
  have size : Fintype.card W ≤ 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    exact Nat.pow_le_pow_right (by decide) rank
  have fiber (w : W) : Fintype.card {v : S // t v = w} ≤ n := by
    cases isEmpty_or_nonempty {v : S // t v = w} with
    | inl => simp
    | inr h =>
      obtain ⟨v,rfl⟩ := h.some
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (cand v v.property).1
      have hit (u : {u : S // t u = t v}) : C i u.val ≠ 0 := by
        have eq : y u.val i = y v i := congrArg (fun x : W ↦ x.val (.inr i)) u.property
        exact fun hz ↦ hi (eq.symm.trans ((cand u.val u.val.property).2.1 i hz))
      let f : {u : S // t u = t v} → {u ∈ S | C i u ≠ 0} :=
        fun u ↦ ⟨u.val,u.val.property,hit u⟩
      have inj : Function.Injective f := fun _ _ eq ↦
        Subtype.ext (Subtype.ext (congrArg (fun x : {u ∈ S | C i u ≠ 0} ↦ x.val) eq))
      have bound := thin i
      rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at bound
      exact (Fintype.card_le_of_injective f inj).trans bound
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.sigmaFiberEquiv t).symm,Fintype.card_sigma]
  calc
    _ ≤ ∑ _w : W, n := sum_le_sum fun w _ ↦ fiber w
    _ = Fintype.card W * n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ size

end GroupOptimization.GeneralDeltaIP.Detour
