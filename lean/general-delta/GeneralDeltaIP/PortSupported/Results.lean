import GeneralDeltaChallenges.PortMarks
import GeneralDeltaIP.PortDescribe.Results

namespace GroupOptimization.GeneralDeltaIP.PortChart

theorem supportedOf (plug : Plug) : Supported := by
  rintro E _ r A U V spans ⟨W, marks⟩
  have ha : A.a ∈ V := spans.2 ▸ Submodule.subset_span ⟨(0 : Fin (r+2)), rfl⟩
  have hb : A.b ∈ V := spans.2 ▸ Submodule.subset_span ⟨Fin.succ (0 : Fin (r+1)), rfl⟩
  obtain ⟨a, wa⟩ := (marks.all _).mp ha
  obtain ⟨b, wb⟩ := (marks.all _).mp hb
  obtain ⟨Z, reg, law⟩ := plug W a b marks.reg marks.sum (marks.sum _ wa) (marks.sum _ wb)
  suffices eq : Submodule.span Bin (Set.range A.extended.row) = Z by
    rwa [supported,eq]
  ext z
  rw [describe, law, spans.1, marks.fiber]
  refine and_congr_right fun _ ↦ ?_
  let s := z (.inr 0)
  let t := z (.inr 1)
  let d := s • Sum.elim A.a a + t • Sum.elim A.b b
  have hd : d ∈ W := W.add_mem (W.smul_mem s wa) (W.smul_mem t wb)
  have diff : Sum.elim (z ∘ Sum.inl - (s • A.a + t • A.b)) (0 : Triple) =
      Sum.elim (z ∘ Sum.inl) (s • a + t • b) - d := by
    funext j
    cases j with
    | inl _ => rfl
    | inr _ => simp [d]
  rw [diff]
  constructor
  · intro h
    simpa using W.add_mem h hd
  exact fun h ↦ W.sub_mem h hd

end GroupOptimization.GeneralDeltaIP.PortChart
