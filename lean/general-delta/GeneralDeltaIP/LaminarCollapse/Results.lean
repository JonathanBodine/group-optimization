import GeneralDeltaIP.LaminarCollapse.Basic
import GeneralDeltaIP.LaminarShrink.Results

/-! # A laminar approximation by exclusion at bounded edit ranks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem collapse : Collapse := collapse_of_shrink shrink_eq

theorem exclusion : Exclusion := by
  intro H pos
  obtain ⟨n,find⟩ := firstPartition (H 0) (pos 0)
  obtain ⟨k,_,reduce⟩ := collapse H pos n 0
  refine ⟨k+1,by omega,?_⟩
  intro I J _ _ _ f avoid
  have zero : edit f f Set.univ 0 := by
    rw [edit,sub_self,rows,Set.image_univ]
    have eq : Set.range (0 : J → Bits I) ⊆ (⊥ : Space I) := by
      rintro _ ⟨j,rfl⟩
      exact (⊥ : Space I).zero_mem
    exact (Submodule.finrank_mono (Submodule.span_le.mpr eq)).trans_eq (finrank_bot _ _)
  obtain ⟨P,spl,num,cover,ok⟩ := find f (avoid 0 (Nat.zero_le _) f zero)
  obtain ⟨g,lam,cost⟩ := reduce f f (fun a le ↦ avoid a (le.trans (by omega)))
    zero P spl num cover ok
  exact ⟨g,lam,cost.trans (by omega)⟩

theorem matrixExclusion : MatrixExclusion := by
  intro H pos
  obtain ⟨k,hk,test⟩ := exclusion H pos
  refine ⟨k,hk,?_⟩
  intro I J _ _ _ A avoid
  have bound : avoids A H k := by
    intro r le g cost
    apply avoid r le (Matrix.of g)
    rw [rank_eq_finrank_span_row]
    change finrank (ZMod 2) (rows ((fun i ↦ A i) - g) Set.univ) ≤ r at cost
    rw [rows,Set.image_univ] at cost
    exact cost
  obtain ⟨g,lam,cost⟩ := test A bound
  refine ⟨Matrix.of g,lam,?_⟩
  rw [rank_eq_finrank_span_row]
  rw [rows,Set.image_univ] at cost
  exact cost

end GroupOptimization.GeneralDeltaIP.Laminar
