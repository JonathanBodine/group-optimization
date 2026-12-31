import GeneralDeltaChallenges.BorderArcs
import GeneralDeltaIP.BorderCycle.Results
import GeneralDeltaIP.BorderTranspose.Results

/-! # Extracting a circuit of alternating arcs from a repeated band -/

namespace GroupOptimization.GeneralDeltaIP.Border

open Function
open scoped Classical

theorem narrowValid : NarrowValid := by
  intro R C S T I J B p q s t good ip iq le
  have inc : Injective (Fin.castLE le) := fun i j h ↦ Fin.ext (congrArg (@Fin.val t) h)
  have eq : tile (narrow B p q) s =
      pick (tile B t) (Prod.map (Fin.castLE le) p) (Prod.map (Fin.castLE le) q) := by
    simp [tile, narrow, pick, Function.comp_def]
  rw [eq]
  intro K L _ _ x y ix iy
  exact pickValid (tile B t) _ _ good (inc.prodMap ip) (inc.prodMap iq) x y ix iy

theorem findCircuit : FindCircuit := by
  intro R C S T _ _ B D live
  obtain ⟨A,_,base⟩ := short (step B) D live
  obtain ⟨f,next⟩ := uniqueNext (step B) A base
  obtain ⟨k,pos,bound,cycle⟩ := period (step B) A f base next
  have edge (i : A) : ∃ j, rise B i.val j = 1 ∧ fall B (f i).val j = 1 :=
    (next i (f i)).mpr rfl
  choose q up down using edge
  have onlyUp (i j : A) (hit : rise B i.val (q j) = 1) : i = j :=
    f.injective ((next i (f j)).mp ⟨q j,hit,down j⟩).symm
  have onlyDown (i j : A) (hit : fall B i.val (q j) = 1) : i = f j :=
    (next j i).mp ⟨q j,up j,hit⟩
  have inj : Injective q := fun i j eq ↦ onlyUp i j (by rw [← eq]; exact up i)
  have atMost : k ≤ Fintype.card A := by
    rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  refine ⟨A, inferInstance, base.1.1.to_subtype, Subtype.val, q, f, k,
    Subtype.val_injective, inj, ?_, pos, le_min
      (atMost.trans (Fintype.card_le_of_injective _ Subtype.val_injective))
      (atMost.trans (Fintype.card_le_of_injective _ inj)),cycle⟩
  have bit : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
  constructor
  · intro i j
    split
    · next eq => subst i; exact up j
    · next ne => exact bit _ (mt (onlyUp i j) ne)
  intro i j
  split
  · next eq => subst i; exact down j
  · next ne => exact bit _ (mt (onlyDown i j) ne)

end GroupOptimization.GeneralDeltaIP.Border
