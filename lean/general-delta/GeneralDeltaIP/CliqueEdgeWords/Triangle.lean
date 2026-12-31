import GeneralDeltaChallenges.CliquePinClasses
import GeneralDeltaIP.MarkDualPanel.Results
import GeneralDeltaIP.Replication.Read

/-! # A triangle dependency through each specified label

For either orientation of an edge the binary difference is the sum
of its endpoint values. Use a third vertex to express a given label
as a sum of two others, then lift the relation through the pins.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique.EdgeLift

open Matrix Binary Function Relations Block Replication
open scoped Classical

variable {E : Type} [Fintype E] {W : Space E} {P : Set E} {n : ℕ} {q : Edge n → E}

private theorem join (e : Edge n) {v : Fin n} (left : v ≠ e.val.1) (right : v ≠ e.val.2)
    (a : Fin n) (ne : v ≠ a) :
    ∃ d : Edge n, d ≠ e ∧ ∀ y : Bits (Fin n), difference n y d = y v + y a := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · refine ⟨⟨(v,a),lt⟩,fun eq ↦ left (congrArg (fun b : Edge n ↦ b.val.1) eq),?_⟩
    intro y
    simp [difference,sub_eq_add_neg,CharTwo.neg_eq]
  refine ⟨⟨(a,v),gt⟩,fun eq ↦ right (congrArg (fun b : Edge n ↦ b.val.2) eq),?_⟩
  intro y
  simp [difference,sub_eq_add_neg,CharTwo.neg_eq,add_comm]

omit [Fintype E] in
theorem triangle (spec : Specified W q P) (large : 3 ≤ n) (e : Edge n) :
    ∃ a b : Edge n, a ≠ e ∧ b ≠ e ∧
      ∀ x ∈ center W P, x (q e) + x (q a) + x (q b) = 0 := by
  have outside : ¬ (Set.univ : Set (Fin n)) ⊆ {e.val.1,e.val.2} := by
    intro sub
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_univ,Nat.card_fin,Set.ncard_pair e.property.ne] at this
    omega
  obtain ⟨v,_,out⟩ := Set.not_subset.mp outside
  have left : v ≠ e.val.1 := fun eq ↦ out (.inl eq)
  have right : v ≠ e.val.2 := fun eq ↦ out (.inr eq)
  obtain ⟨a,ne,ha⟩ := join e left right _ left
  obtain ⟨b,diff,hb⟩ := join e left right _ right
  refine ⟨a,b,ne,diff,?_⟩
  intro x hx
  have mem : x ∘ q ∈ gradient n := spec.2.2.le (mem_copies.mpr ⟨x,hx,rfl⟩)
  obtain ⟨y,eq⟩ := mem
  change (x ∘ q) e + (x ∘ q) a + (x ∘ q) b = 0
  rw [← eq,ha,hb]
  change y e.val.1 - y e.val.2 + _ + _ = 0
  exact (by decide : ∀ t u w : ZMod 2, t - u + (w+t) + (w+u) = 0) _ _ _

theorem lift (spec : Specified W q P) (large : 3 ≤ n) (e : Edge n) :
    ∃ x ∈ dual W, x (q e) = 1 ∧ support x ⊆ Set.range q ∪ P := by
  obtain ⟨a,b,ne,diff,sum⟩ := triangle spec large e
  let y : Bits E := Pi.single (q e) 1 + Pi.single (q a) 1 + Pi.single (q b) 1
  have dep : y ∈ dual (center W P) := by
    refine mem_dual.mpr fun x hx ↦ ?_
    simpa only [y,dotProduct_add,dotProduct_single,mul_one] using sum x hx
  obtain ⟨x,hx,same⟩ := Mark.PanelDuality.dual_center.mp dep
  refine ⟨x,hx,?_,?_⟩
  · rw [same _ (Set.disjoint_left.mp spec.2.1 (Set.mem_range_self e))]
    simp [y,spec.1.eq_iff,Ne.symm ne,Ne.symm diff]
  intro i hi
  by_contra miss
  have out (d : Edge n) : i ≠ q d := fun eq ↦ miss (.inl ⟨d,eq.symm⟩)
  apply hi
  rw [same _ (fun h ↦ miss (.inr h))]
  simp [y,out]

end GroupOptimization.GeneralDeltaIP.Clique.EdgeLift
