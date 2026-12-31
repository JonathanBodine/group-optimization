import GeneralDeltaChallenges.PartnersBound
import GeneralDeltaIP.RolesSides.Results

/-! # Repetition of paired readings across samples -/

namespace GroupOptimization.GeneralDeltaIP.Partners

open Sample Roles

theorem repeats : Repeats := by
  intro h k M good reg X A i b c
  obtain ⟨P, obs⟩ := obtainModel A
  have loc := reg obs
  have dir : ∃ d : Bool, face P i (!d) = b := by
    by_cases e : first P i = b
    · exact ⟨true, e⟩
    · exact ⟨false, by cases f : first P i <;> cases b <;> simp_all [face]⟩
  obtain ⟨d, rfl⟩ := dir
  obtain ⟨j, adj, mate⟩ := good obs loc i d
  have eq := cancel obs loc d i j adj c
  unfold observes at obs
  filter_upwards [both A.G mate, both A.G (obs.diag i c (face P i (!d))),
    both A.G (obs.diag j c (face P j d)), obs.below i c (face P i (!d)),
    obs.below j c (face P j d)] with z matchings a b u v
  unfold diff
  unfold applyMate at matchings
  rw [matchings.1, matchings.2]
  exact ((congrArg₂ (· + ·) a.1 b.1).trans eq).trans (congrArg₂ (· + ·) u v).symm

end GroupOptimization.GeneralDeltaIP.Partners
