import GeneralDeltaIP.FacesIndex.Basic
import GeneralDeltaIP.CliqueRepeated.Path

/-! # Telescoping the rim sum along a path -/

namespace GroupOptimization.GeneralDeltaIP.Faces

open Rural

theorem rimSum : RimSum := by
  intro E V m n p w e x z s
  obtain ⟨early,late⟩ := (positions m n).1 (fun i ↦ z (e i) + s 0) (Fin.tail s)
  obtain ⟨start,finish⟩ := ends p w
  let r := ring (p 0) (p (Fin.last (m+1))) w
  have head : x (r 0) + x (r (finRotate (n+2) 0)) =
      x (p 0) + x (p (Fin.last (m+1))) := by
    rw [show finRotate (n+2) 0 = (0 : Fin (n+1)).succ by simp]
    rfl
  have tel := Clique.Translates.telescope (fun i ↦ x (p i))
  unfold rim insertBits
  rw [(positions m n).2.2,Fin.sum_univ_succ (fun i : Fin (n+2) ↦
    (x (r i) + x (r (finRotate _ i))) * s i)]
  simp only [early,late,(start _).1,(start _).2,(finish _).1,(finish _).2,Fin.tail]
  rw [head]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,← tel]
  ac_rfl

end GroupOptimization.GeneralDeltaIP.Faces
