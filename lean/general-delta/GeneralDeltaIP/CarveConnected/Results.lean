import GeneralDeltaChallenges.CarvePage
import GeneralDeltaIP.CarveAttach.Results

/-! # A page is connected to its own rim -/

namespace GroupOptimization.GeneralDeltaIP.Carve

open Relations WallGraph
open scoped Classical

theorem connected : Connected := by
  intro E V F m n a b H p c d q y e t A Z page sub feeds w flat
  obtain ⟨atEdge,ends,_,rim⟩ := attach page.row page.col page.reg
  have onRim (x) (hx : x ∈ Set.range y) : w x = w (y 0) :=
    rim w (fun i hi j hj ↦ flat i (Or.inr hi) j (Or.inr hj)) _ hx _ (Set.mem_range_self _)
  let f : Bits V := fun x ↦ if x ∈ A then w x else w (y 0)
  have agrees (x) (hx : x ∈ closed y A) : f x = w x := by
    by_cases hi : x ∈ A
    · exact ite_eq_left hi
    exact (ite_eq_right hi).trans (onRim x (hx.resolve_left hi)).symm
  have edge (i : E) (hi : i ∈ H) : f (a i) = f (b i) := by
    by_cases touch : a i ∈ A ∨ b i ∈ A
    · have h := ends (atEdge (show i ∈ fringe a b H A from ⟨hi,touch⟩))
      rw [agrees _ h.2.1,agrees _ h.2.2]
      exact flat _ h.2.1 _ h.2.2 ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩
    rw [not_or] at touch
    exact (ite_eq_right touch.1).trans (ite_eq_right touch.2).symm
  have same (x) (hx : x ∈ closed y A) : w x = w (y 0) := by
    rw [← agrees _ hx]
    by_cases hi : x ∈ A
    · obtain ⟨S,_,tied,start,z,last,base⟩ := feeds x (sub hi)
      refine (tied f ?_ _ start _ last).trans (ite_eq_right (Set.disjoint_left.mp page.base base))
      rintro _ _ _ _ ⟨i,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact edge i he
      exact (edge i he).symm
    exact ite_eq_right hi
  exact fun x hx z hz ↦ (same x hx).trans (same z hz).symm

end GroupOptimization.GeneralDeltaIP.Carve
