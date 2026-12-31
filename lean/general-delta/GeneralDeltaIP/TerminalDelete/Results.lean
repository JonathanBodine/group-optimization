import GeneralDeltaIP.TerminalDelete.Basic

/-! # Restoring a deleted column to obtain an order-three split

Deletion preserves rank by the singleton test. If strong connectivity
fails after deletion, the sum of the two shore ranks exceeds total rank
by at most two. At total rank at least five one shore has room for an
additional column without spanning. Restore the column on that shore.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

theorem deleteRank : DeleteRank := by
  intro K _ _ _ S Q x strong hx
  by_contra gap
  have bound := strong {x} (Set.singleton_subset_iff.mpr hx) gap
  have one : rk (boundary {x} (S \ {x}) Q) ≤ 1 :=
    (Submodule.finrank_mono (show boundary {x} (S \ {x}) Q ≤ lin {x} from inf_le_left)).trans
      (Deletion.singleton x)
  exact (by decide : ¬ 3 ≤ (1 : ℕ)) (bound.trans one)

theorem deleteSplit : DeleteSplit := by
  intro K _ _ _ S Q x strong pub large hx fail
  have preserved := deleteRank S Q x strong hx
  unfold Strong at fail
  push Not at fail
  obtain ⟨X,sub,gap,low⟩ := fail
  let Y := (S \ {x}) \ X
  have xy := Deletion.cut Q sub (show Y = _ from rfl)
  change rk (boundary X Y Q) < 3 at low
  change whole Y Q ≠ whole (S \ {x}) Q at gap
  rw [preserved] at xy gap
  have xs : X ⊆ S := sub.trans Set.sdiff_subset
  have left : rk (lin X) < rk (whole S Q) := by
    have floor : rk Q ≤ rk (whole Y Q) :=
      Submodule.finrank_mono (show Q ≤ whole Y Q from le_sup_left)
    omega
  by_cases room : rk (lin X) + 1 < rk (whole S Q)
  · have rest : Y = S \ insert x X := by
      ext i
      simp only [Y,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    have inc := Deletion.left x X
    exact Deletion.restore strong (Set.insert_subset hx xs) rest (by omega) (by omega) gap
  have outside : x ∉ X := fun h ↦ (sub h).2 rfl
  have rest : insert x Y = S \ X := by
    ext i
    by_cases eq : i = x
    · simp [eq,hx,outside]
    simp [Y,eq]
  have inc := Deletion.right x Y Q
  have proper : rk (whole (insert x Y) Q) < rk (whole S Q) := by omega
  exact Deletion.restore strong xs rest (by omega) left (fun eq ↦ proper.ne (congrArg rk eq))

end GroupOptimization.GeneralDeltaIP.Terminal
