import GeneralDeltaIP.Paper1.Translation

/-! # Corollary 1.4. Compute the specified radix from the clipped widths. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Paper.S1 Paper.S1.Normalize

variable {Ω : Type} {E : Env Ω} {I : Ω → Box} {D g : ℕ}

theorem boundedIndex {x : Ω → ℤ} {m : Ω → ℕ} (u : SP E (fun i ↦ .rat (x i)))
    (b : SP E (fun i ↦ .idx (m i))) (lo : ∀ i, 0 ≤ x i) (hi : ∀ i, x i ≤ (m i : ℤ)) :
    SP E fun i ↦ .idx (x i).toNat := by
  let R := fun i (j : Fin (m i + 1)) ↦ (j.val : ℚ) = (x i : ℚ)
  have ex (i) : ∃ j, R i j := by
    have l := lo i
    have h := hi i
    refine ⟨⟨(x i).toNat,by omega⟩,?_⟩
    unfold R
    change ((x i).toNat : ℚ) = _
    exact_mod_cast (Int.toNat_of_nonneg l)
  have key := (b.add (Run.one E)).selectIndex (R := R) ex
    (fun _ r j ↦ j.castQ.eqQ (u.pull r))
  refine key.congr fun i ↦ ?_
  have eq : ((Machine.pick (ex i)).val : ℚ) = (x i : ℚ) := Machine.pick_spec (ex i)
  have e : ((Machine.pick (ex i)).val : ℤ) = x i := by exact_mod_cast eq
  exact congrArg Value.idx (by omega)

theorem radixCode (a : ∀ i, Window (I i) D g)
    (u : SP E (fun i ↦ .integerVector (a i).u))
    (d : SP E (fun i ↦ .idx (delta D g (I i).N))) :
    SP E fun i ↦ .idx (a i).source.Q := by
  refine (Run.const E 2).add (u.len.sumIdx (x := fun i j ↦ ((a i).u j).toNat) ?_)
  intro F r j
  exact boundedIndex ((u.pull r).entry (j := fun i ↦ i.2) j)
    ((Run.const F 2).mul (d.pull r)) (fun i ↦ (a i.1).nonneg i.2)
    (fun i ↦ (a i.1).width i.2)

end GroupOptimization.GeneralDeltaIP.Astra
