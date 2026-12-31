import GeneralDeltaIP.PathOptions.Basic

/-! # The chosen option satisfies the trial and the hidden marks -/

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset PathCube
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}
    {P : Plan n k p} {f : Fin r → Fin p} {A : Finset (Fin r)} {b : Bool}
    {j l : Fin n}

private theorem classify (D : Matrix (Fin r) (Fin n) (ZMod 2)) (P : Plan n k p)
    (A : Finset (Fin r)) (a c : Fin n → Bits r) (b : Bool) (i : Fin (1+(n+n))) :
    (groups P i = 0 ∧ hidden P a c i = 0 ∧ shifts D P A b i = 0) ∨
    (∃ j ∉ P.inner, groups P i = start (P.group j) ∧ hidden P a c i = a j ∧ i = start j) ∨
    (∃ j ∉ P.inner, groups P i = finish (P.group j) ∧ hidden P a c i = c j ∧ i = finish j) := by
  cases i using Fin.addCases with
  | left i => exact Or.inl (by simp [groups,hidden,shifts,marks])
  | right i =>
    cases i using Fin.addCases with
    | left j =>
      by_cases hj : j ∈ P.inner
      · exact Or.inl (by simp [groups,hidden,shifts,marks,sends,hj])
      exact Or.inr (Or.inl ⟨j,hj,by simp [groups,hidden,marks,hj,start]⟩)
    | right j =>
      by_cases hj : j ∈ P.inner
      · exact Or.inl (by
          simp only [groups,hidden,shifts,marks,Fin.append_right]
          simp [sends,hj])
      exact Or.inr (Or.inr ⟨j,hj,by
        simp only [groups,hidden,marks,Fin.append_right]
        simp [hj,finish]⟩)

private theorem agrees_of
    (diff : ∀ j l, P.same j l →
      keep A (a j) - keep A (a l) = shifts D P A b (start j) - shifts D P A b (start l) ∧
      keep A (c j) - keep A (c l) = shifts D P A b (finish j) - shifts D P A b (finish l)) :
    PathSlots.agrees (groups P) (shifts D P A b) (keep A ∘ hidden P a c) := by
  intro u v same
  simp only [Function.comp_apply]
  rcases classify D P A a c b u with ⟨gu,hu,su⟩|⟨j,hj,gu,hu,rfl⟩|⟨j,hj,gu,hu,rfl⟩ <;>
    rcases classify D P A a c b v with ⟨gv,hv,sv⟩|⟨l,hl,gv,hv,rfl⟩|⟨l,hl,gv,hv,rfl⟩ <;>
    rw [gu,gv] at same <;> rw [hu,hv] <;>
    simp only [start,finish,Fin.ext_iff,Fin.val_natAdd,Fin.val_castAdd,Fin.val_zero] at same
  · rw [su,sv,keep_zero]
  all_goals try omega
  · exact (diff j l ⟨hj,hl,Fin.ext (by omega)⟩).1
  exact (diff j l ⟨hj,hl,Fin.ext (by omega)⟩).2

theorem options : Options := by
  intro r n k p D P X a c f draw A hA
  obtain ⟨b,diff⟩ := optionDifferences draw hA
  refine ⟨b,?_,agrees_of diff⟩
  intro j l same
  obtain ⟨left,right⟩ := diff j l same
  rw [← (draw.crossing j l same).2.2,keep_sub,keep_sub,keep_sub]
  unfold segment
  calc
    _ = (shifts D P A b (finish j) - shifts D P A b (finish l)) -
        (shifts D P A b (start j) - shifts D P A b (start l)) := by abel
    _ = _ := by rw [← left,← right]; abel

end GroupOptimization.GeneralDeltaIP.PathPlacement
