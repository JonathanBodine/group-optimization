import GeneralDeltaChallenges.TerminalInduction
import GeneralDeltaIP.TerminalBlock.Results
import GeneralDeltaIP.TerminalDelete.Results
import GeneralDeltaIP.TerminalNear.Results

/-! # Restoring public and individually removable columns -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

private theorem whole_outside {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    (S : Set K) (Q : Submodule (ZMod 2) K) : whole (outside S Q) Q = whole S Q := by
  refine le_antisymm (sup_le_sup le_rfl (Submodule.span_mono Set.sdiff_subset))
    (sup_le le_sup_left (Submodule.span_le.mpr ?_))
  intro x hx
  by_cases pub : x ∈ Q
  · exact Submodule.mem_sup_left pub
  exact Near.member (show x ∈ outside S Q from ⟨hx,pub⟩)

theorem strip : Strip := by
  intro K _ _ _ M _ S Q t strong
  have same := whole_outside S Q
  refine ⟨?_, same, ?_⟩
  · intro X sub gap
    have rest : whole (outside S Q \ X) Q = whole (S \ X) Q := by
      rw [← whole_outside (S \ X) Q]
      congr 1
      ext x
      simp only [outside, Set.mem_sdiff]
      tauto
    rw [rest, same] at gap
    rw [boundary, rest]
    exact strong X (sub.trans Set.sdiff_subset) gap
  rintro pub tr ⟨V, inst, h, inj, acts, edges⟩
  rw [same] at inj
  refine ⟨V, inst, h, inj, acts, ?_⟩
  intro x hx
  by_cases hit : x ∈ Q
  · rw [acts x hit]
    exact (tr.single pub hx hit).terminal_map V
  exact edges x ⟨hx, hit⟩

theorem oneLess : OneLess := by
  rintro K _ _ _ M _ S Q t x pub tr strong hx smaller ⟨V, inst, h, inj, acts, edges⟩
  have same := deleteRank S Q x strong hx
  have mem : x ∈ whole (S \ {x}) Q := by rw [same]; exact Near.member hx
  have simple := addColumn _ Q t h ⟨inj, acts, edges⟩ pub smaller x mem
    (tr.mono (Set.insert_subset hx Set.sdiff_subset))
  rw [same] at inj
  refine ⟨V, inst, h, inj, acts, ?_⟩
  intro y hy
  by_cases eq : y = x
  · rwa [eq]
  exact edges y ⟨hy,eq⟩

end GroupOptimization.GeneralDeltaIP.Terminal
