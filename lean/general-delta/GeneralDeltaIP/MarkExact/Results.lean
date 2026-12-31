import GeneralDeltaIP.MarkExact.Rank
import GeneralDeltaIP.MarkThin.Round

/-! # Exact majority rounding at a cut of minimum order -/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Finset Majorities
open scoped Classical

namespace Rounding

variable {ι C : Type} [Fintype C] {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {e : C → Fin 3 → ι} {X T : Set ι}

/-- Only a label of a triple voting for X may enter X. -/
theorem determined (h : Frame B e)
    (marks : ∀ c j, e c j ∈ T ↔ votes (e c) X)
    (rest : ∀ a, (¬ ∃ c, a ∈ Set.range (e c)) → (a ∈ T ↔ a ∈ X)) : Knows B X T := by
  intro x hx zero a ha
  by_cases mem : ∃ c, a ∈ Set.range (e c)
  · obtain ⟨c,j,rfl⟩ := mem
    have sum := h.sums c x hx
    have all : x (e c 0) = 0 ∧ x (e c 1) = 0 ∧ x (e c 2) = 0 := by
      rcases (marks c j).mp ha with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
      · exact ⟨zero _ p,zero _ q,by rw [sum,zero _ p,zero _ q,zero_add]⟩
      · rw [zero _ p,zero _ q,zero_add] at sum
        exact ⟨zero _ p,sum.symm,zero _ q⟩
      rw [zero _ p,zero _ q,add_zero] at sum
      exact ⟨sum.symm,zero _ p,zero _ q⟩
    fin_cases j
    · exact all.1
    · exact all.2.1
    · exact all.2.2
  exact zero a ((rest _ mem).mp ha)

theorem choose (h : Frame B e) (X : Set ι) :
    ∃ T, Clean e univ T ∧ Knows B X T ∧ Knows B Xᶜ Tᶜ := by
  let T := {a | if ha : ∃ c, a ∈ Set.range (e c) then votes (e ha.choose) X else a ∈ X}
  have marks (c j) : e c j ∈ T ↔ votes (e c) X := by
    have ha : ∃ d, e c j ∈ Set.range (e d) := ⟨c,j,rfl⟩
    obtain ⟨i,eq⟩ := ha.choose_spec
    have same : ha.choose = c := by
      by_contra ne
      exact h.separate _ (mem_univ _) _ (mem_univ _) ne i j eq
    simp only [T,Set.mem_ofPred_eq,dite_eq_left ha,same]
  have rest (a) (off : ¬ ∃ c, a ∈ Set.range (e c)) : a ∈ T ↔ a ∈ X := by
    simp only [T,Set.mem_ofPred_eq,dite_eq_right off]
  refine ⟨T,fun c _ j ↦ (marks c j).trans (Thinning.votes_iff (marks c)).symm,
    determined h marks rest,determined h ?_ ?_⟩
  · intro c j
    rw [Set.mem_compl_iff,marks,Thinning.votes_compl]
  exact fun a off ↦ not_congr (rest a off)

end Rounding

theorem exactRound : ExactRound := by
  intro ι C _ _ B e X k frame eq left right lower
  obtain ⟨T,clean,a,b⟩ := Rounding.choose frame X
  obtain ⟨r,h⟩ := Rounding.preserve eq left right lower a b
  obtain ⟨s,g⟩ := Rounding.preserve ((cutOrder_compl B X).trans eq) right
    (by simpa using left) lower b (by simpa using a : Knows B Xᶜᶜ Tᶜᶜ)
  refine ⟨T,clean,?_,r,s,h,g⟩
  unfold rk at r s
  rw [cutOrder,r,s]
  exact eq

end GroupOptimization.GeneralDeltaIP.Mark
