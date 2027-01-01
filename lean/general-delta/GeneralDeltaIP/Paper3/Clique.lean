import GeneralDeltaIP.Paper3.CliqueRoot
import GeneralDeltaIP.Paper3.CliqueDistance

/-!
# The spanning-clique structure theorem (Lemma 3.8)
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Kp

variable {E : Type} {p : ℕ} {U : Space E} {q : Edge p → E} {A : Mat (Fin p) E}

theorem rooted_complete (o : Fin p) (h : IncidenceForm U q A) :
    Complete (colMap (forget o) A) := by
  have kg (i : Others o) : forget o (Pi.single i.val 1) = Pi.single i 1 :=
    restrict_single i
  have zero : forget o (Pi.single o 1) = 0 := by
    ext i
    have ne : i.val ≠ o := i.property
    simp [forget,ne]
  constructor
  · intro i
    obtain ⟨e,he⟩ := incidence_pair h (show i.val ≠ o from i.property)
    exact ⟨e,by rw [colMap_col,he,map_add,kg,zero,add_zero]⟩
  intro i j ij
  obtain ⟨e,he⟩ := incidence_pair h
    (show i.val ≠ j.val from fun h' ↦ ij (Subtype.ext h'))
  exact ⟨e,by rw [colMap_col,he,map_add,kg,kg]⟩

theorem corrected [Fintype E] (k : ℕ) (budget : nonregularity U ≤ k)
    (h : IncidenceForm U q A) :
    ∃ W : Space (Fin p), finrank (ZMod 2) W ≤ cliqueBound k ∧
      ∀ e, ∃ u ∈ W, ∃ x : Bits (Fin p), A.col e = u + x ∧ (wt x = 0 ∨ wt x = 2) := by
  cases p with
  | zero =>
    refine ⟨⊥,by simp,fun e ↦ ⟨0,Submodule.zero_mem _,0,Subsingleton.elim _ _,?_⟩⟩
    exact Or.inl (by simp [wt])
  | succ p =>
    let o : Fin (p+1) := 0
    obtain ⟨W,hr,hw⟩ := bounded k _ _ (omit_root o h.1 h.2.2)
      (rooted_complete o h) budget
    refine ⟨W.map (restore o),(Submodule.finrank_map_le _ _).trans hr,?_⟩
    intro e
    obtain ⟨w,mem,small⟩ := hw e trivial
    refine ⟨restore o w,⟨w,mem,rfl⟩,_,?_,light_restore o _ small⟩
    rw [colMap_col,map_add,recover o _ (h.2.2 e),add_left_comm,twice,add_zero]

end Kp

theorem spanningClique : SpanningClique := by
  intro E _ U k p q budget h
  obtain ⟨A,hA,unique⟩ := Kp.form h
  obtain ⟨W,hr,hw⟩ := Kp.corrected k budget hA
  refine ⟨⟨A,hA,unique,W,hr,hw⟩,Kp.regular_bound hA.1 ⟨W,hr,?_⟩⟩
  intro e _
  obtain ⟨w,mem,x,eq,small⟩ := hw e
  refine ⟨w,mem,?_⟩
  rw [eq,add_comm w,add_assoc,Kp.twice,add_zero]
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S3
