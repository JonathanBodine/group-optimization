import GeneralDeltaIP.FlowEquality.Link
import GeneralDeltaIP.FlowEquality.Guard
import GeneralDeltaIP.FlowEquality.Plane

/-! # The cut lemma for projected transfer columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {V I K U : Type} [Field K] [Fintype U]

private theorem cover (W : Submodule K (U → K)) (f : I → Dart V)
    (P : Matrix U (State V) K) (A : Finset (I ⊕ V))
    (bad : ∀ e ∈ A, ¬Independent W (P.col (leftEnd f e)) (P.col (rightEnd f e))) :
    ∃ Q : Submodule K (U → K), W ≤ Q ∧ (∀ x ∈ ends f A, P.col x ∈ Q) ∧
      finrank K Q ≤ finrank K W + A.card := by
  induction A using Finset.induction_on with
  | empty => exact ⟨W,le_rfl,by simp [ends],by simp⟩
  | @insert e A fresh ih =>
    obtain ⟨Q,sub,incl,size⟩ := ih (fun i m ↦ bad i (mem_insert_of_mem m))
    have dep : ¬ Independent Q (P.col (leftEnd f e)) (P.col (rightEnd f e)) :=
      fun h ↦ bad _ (mem_insert_self ..) (h.mono sub)
    obtain ⟨R,le,left,right,u,eq⟩ := dependent dep
    refine ⟨R,sub.trans le,?_,?_⟩
    · rw [ends,image_insert,image_insert,insert_union,union_insert]
      intro x hx
      rcases mem_insert.mp hx with rfl|m
      · exact left
      rcases mem_insert.mp m with rfl|m
      · exact right
      exact le (incl _ m)
    rw [card_insert_of_notMem fresh,eq,← add_assoc]
    exact (dim_sum _ _).trans (Nat.add_le_add size (finrank_span_singleton_le _))

theorem planeCut : PlaneCut := by
  intro V I U _ _ _ f p d s W pack dim
  let P := (generic f (fun _ ↦ 1))⁻¹.submatrix (mate ∘ s) id
  let bad := fun e ↦ ¬Independent W (P.col (leftEnd f e)) (P.col (rightEnd f e))
  have small (A) (wrong : ∀ e ∈ A, bad e) (_ : (ends f A).card = 2*A.card)
      (joined : Joins (directed f) (univ.image s) (ends f A) (2*A.card)) :
      A.card ≤ d+p := by
    let T := ends f A
    let t : T → State V := Subtype.val
    have eq : univ.image t = ends f A := by
      ext x
      simp [t,T]
    rw [← eq] at joined
    have lower := linkRank f p _ (fun _ ↦ 1) s t pack (fun _ ↦ one_ne_zero) (fun _ ↦ rfl) joined
    obtain ⟨Q,_,inc,size⟩ := cover W f P A wrong
    have le : ((generic f (fun _ ↦ 1))⁻¹.submatrix (mate ∘ s) t).rank ≤ finrank _ Q :=
      Submodule.finrank_mono (space_le _ (fun i ↦ inc _ i.property))
    omega
  obtain ⟨X,lim,cut⟩ := guard f (univ.image s) bad p (d+p) pack small
  exact ⟨X,lim,fun e a b ↦ by_contra (fun h ↦ cut e h a b)⟩

end GroupOptimization.GeneralDeltaIP.Flow.Equality
