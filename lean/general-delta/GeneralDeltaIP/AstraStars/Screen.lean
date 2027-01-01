import GeneralDeltaIP.AstraStars.Rigid

/-! # A linear terminal bound independent of the field of input coefficients -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars

open Module ForestLift ForestCode Function
open scoped Classical

variable {V E : Type} {T : ForestLift.Tree V} {C : ForestLift.Charts T E}
    {S : Set V} {x y z u v t s : V} {d : ℕ}


def extreme (T : ForestLift.Tree V) (b : Bool) (Z : Set V) (x : V) :=
  ∀ y ∈ Z, if b then T.ht x ≤ T.ht y else T.ht y ≤ T.ht x

private theorem on_mark [Fintype V] (t : ↥(marks T C)) :
    ∃ e, slice T C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e) t.val :=
  (Finset.mem_filter.mp t.property).2

theorem marks_le [Fintype V] [Fintype E] (close : C.Close d) :
    (marks T C).card ≤ 576 * d := by
  obtain ⟨S,small,samples⟩ := choose_samples close
  let X := ↥(marks T C)
  have spec (t : X) :
      ∃ (Z : Set V) (x : V) (b : Bool), UnitOn T C.A S Z ∧ x ∈ Z ∧
        extreme T b Z x ∧ (if b then T.up x else x) = t.val := by
    obtain ⟨e,h⟩ := on_mark t
    obtain ⟨Z,unit,lim⟩ := slice_limits samples e _ h
    rcases lim with ⟨hx,max⟩|⟨x,hx,up,min⟩
    · exact ⟨Z,t,false,unit,hx,fun y hy ↦ max y hy,rfl⟩
    exact ⟨Z,x,true,unit,hx,fun y hy ↦ min y hy,up⟩
  choose Z x b unit mem ext val using spec
  let tag (t : X) : traces T S := ⟨traceAt T S (x t), (unit t _ (mem t)).1,x t,rfl⟩
  let code (t : X) := (tag t,b t,fun i ↦ decide (C.A i (x t) = 1))
  have inj : Injective code := by
    intro a c eq
    have tr : traceAt T S (x a) = traceAt T S (x c) :=
      congrArg Subtype.val (congrArg Prod.fst eq)
    have flag : b a = b c := congrArg Prod.fst (congrArg Prod.snd eq)
    have sign i : C.A i (x a) = C.A i (x c) := by
      have same : decide (C.A i (x a) = 1) = decide (C.A i (x c) = 1) :=
        congrFun (congrArg Prod.snd (congrArg Prod.snd eq)) i
      rcases C.signed i (x a) with h|h <;> rcases C.signed i (x c) with k|k <;>
        (first | exact h.trans k.symm | norm_num [h,k] at same)
    have ac := ext a _ ((unit a _ (mem a)).2 _ tr sign)
    have ca := ext c _ ((unit c _ (mem c)).2 _ tr.symm (fun i ↦ (sign i).symm))
    rw [flag] at ac
    have ht : T.ht (x a) = T.ht (x c) := by
      cases h : b c
      · rw [h] at ac ca
        exact le_antisymm ca ac
      rw [h] at ac ca
      exact le_antisymm ac ca
    obtain ⟨w,hw⟩ := (unit a _ (mem a)).1
    have same := chain_eq hw.2 (show x c ∈ T.P w from
      (show w ∈ traceAt T S (x c) from tr ▸ hw).2) ht
    apply Subtype.ext
    rw [← val a,← val c,same,flag]
  have bound := Nat.card_le_card_of_injective code inj
  unfold X at bound
  rw [Nat.card_eq_fintype_card (α := ↥(marks T C)),Fintype.card_coe,Nat.card_prod,
    Nat.card_coe_set_eq,Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool,Nat.card_fin] at bound
  have profile := traces_small T S
  omega

end GroupOptimization.GeneralDeltaIP.Astra.Stars
