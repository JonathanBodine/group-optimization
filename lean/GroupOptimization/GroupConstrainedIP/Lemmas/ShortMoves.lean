import GroupOptimization.GroupConstrainedIP.Lemmas.SplittingAndOptimization

/-!
# A short application of paired moves

The same selection works for the potential and flow problems. Sum the labels
attached to each move, then keep a shortest subcollection with that total.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP
open Polyhedra Ports Finset IP
open scoped Classical

variable {n e k : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {x y : Vec ℤ n} {m : Problem n} {P : TableGraph G n e k} {X Y : TableAssignment G e k}

theorem Moves.shortApplication (M : Moves P m x y X Y) (hp : GraphProblem P m)
    (hx : Ordinary P m x X) (hy : Ordinary P m y Y)
    (hm : ∀ z Z, Ordinary P m z Z → P.cost X ≤ P.cost Z) (ht : totalLabel P Y = P.target) :
    ∃ (s : Finset (Fin M.count)) (U : TableAssignment G e k), s.card < Fintype.card G ∧ Applied M s U ∧
      totalLabel P U = P.target ∧ P.cost U ≤ P.cost Y := by
  let g : Vec ℤ e →+ G := {
    toFun := evaluate P.D.gain
    map_zero' := by simp [evaluate]
    map_add' := by intros; simp [evaluate,add_zsmul,sum_add_distrib] }
  let b (j) (i) := ∑ t with M.attach j t = i, (M.changes j).label t
  let a (i) := g (M.dx i) + ∑ j, b j i
  have net (s : Finset (Fin M.count)) :
      ∑ i ∈ s, a i = g (∑ i ∈ s, M.dx i) +
        ∑ j, ∑ t with M.attach j t ∈ s, (M.changes j).label t := by
    rw [map_sum]
    simp only [a,sum_add_distrib]
    rw [sum_comm (s := s)]
    congr 1
    exact sum_congr rfl fun j _ ↦ sum_fiberwise_eq_sum_filter ..
  obtain ⟨s,_,hs,hlen⟩ := Decomposition.short_subsum a univ
  obtain ⟨U,V,hu,_,_,cost⟩ := pairingTransfers P _ _ _ _ _ hp hx hy M s
  refine ⟨s,U,hlen,hu,?_,cost hm⟩
  · have total (j) : (∑ i, (M.changes j).label i) = Y.h j - X.h j :=
      (M.split j).2.2.2.1
    rw [net,net,M.arc.1] at hs
    simp only [mem_univ,filter_true,total,map_sub,sum_sub_distrib] at hs
    rw [← ht,totalLabel,totalLabel,hu.2.1]
    change g (_ + _) + _ = g _ + _
    simp only [map_add,hu.2.2.2,sum_add_distrib]
    linear_combination (norm := abel) hs

end GroupOptimization.GroupConstrainedIP
