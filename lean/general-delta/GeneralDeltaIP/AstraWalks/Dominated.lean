import GeneralDeltaIP.FlowEquality.Guard

/-! # An accessible bad link has a common dominator after a small cut

Separate the blocking phase of Flow.Equality.guard so that the later
physical-vertex charging argument can be made in the walk graph.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Flow.Equality
open Finset DirectedPaths
open scoped Classical
open private forced from GeneralDeltaIP.FlowEquality.Guard

theorem dominated {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V)
    (S : Finset (State V)) (bad : I ⊕ V → Prop) (d : ℕ)
    (bound : ∀ A, (∀ e ∈ A, bad e) → (ends f A).card = 2*A.card →
      Joins (directed f) S (ends f A) (2*A.card) → A.card ≤ d) :
    ∃ X : Finset V, X.card ≤ 4*d^2+8*d+2 ∧
      ∀ e, bad e → Access (directed f) S (both X) (leftEnd f e) →
        Access (directed f) S (both X) (rightEnd f e) →
          ∃ w, Dom (directed f) S (both X) w (leftEnd f e) ∧
            Dom (directed f) S (both X) w (rightEnd f e) := by
  let F := univ.filter fun A ↦ (∀ e ∈ A, bad e) ∧ (ends f A).card = 2*A.card ∧
      Joins (directed f) S (ends f A) (2*A.card)
  have non : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp,by simp [ends],?_⟩⟩
    rw [accessMenger]
    simp
  obtain ⟨A,m,max⟩ := exists_max_image F card non
  obtain ⟨_,wrong,count,joins⟩ := mem_filter.mp m
  have small := bound _ wrong count joins
  have lower := accessMenger.mp joins
  obtain ⟨Z,size,cover⟩ := nearCuts _ _ _ _ lower
  let X := sites (ends f A ∪ Z)
  have yz : ends f A ∪ Z ⊆ both X := both_sites _
  refine ⟨X,?_,?_⟩
  · have sx : X.card ≤ (ends f A).card + Z.card := card_image_le.trans (card_union_le _ _)
    nlinarith [Nat.mul_le_mul small small]
  intro e badE a b
  let x := leftEnd f e
  let y := rightEnd f e
  have xout : x ∉ ends f A := fun hit ↦ a.out (yz (mem_union_left _ hit))
  have yout : y ∉ ends f A := fun hit ↦ b.out (yz (mem_union_left _ hit))
  have diff : x ≠ y := edge_distinct f (ends_edge f e)
  have fresh : e ∉ A := fun he ↦ xout (mem_union_left _ (mem_image_of_mem _ he))
  have eq : ends f (insert e A) = insert x (insert y (ends f A)) := by
    rw [ends,image_insert,image_insert,insert_union,union_insert]
    rfl
  have lim : ¬Joins (directed f) S (ends f (insert e A)) (2*(insert e A).card) := by
    intro j
    have c : (ends f (insert e A)).card = 2*(insert e A).card := by
      rw [eq,card_insert_of_notMem (by simp [xout,diff]),card_insert_of_notMem yout,
        count,card_insert_of_notMem fresh]
      omega
    have le := max _ (mem_filter.mpr ⟨mem_univ _,fun i hi ↦ (mem_insert.mp hi).elim (fun t ↦ t ▸ badE) (wrong i),c,j⟩)
    rw [card_insert_of_notMem fresh] at le
    omega
  rw [accessMenger,eq,card_insert_of_notMem fresh] at lim
  push Not at lim
  obtain ⟨C,cut,lt⟩ := lim
  exact forced lower cover (subset_union_right.trans yz) a b cut (by omega)

end GroupOptimization.GeneralDeltaIP.Flow.Equality
