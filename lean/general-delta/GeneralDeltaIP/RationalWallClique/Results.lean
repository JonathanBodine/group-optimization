import GeneralDeltaChallenges.RationalWallLift
import GeneralDeltaIP.GridGood.Results
import GeneralDeltaIP.GridTransfer.Basic

/-! # Repeated cliques and survival under a bounded change of space -/

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Clique Replication

variable {p r : ℕ}

private def block (x : Fin r × Edge p) : Edge (r*p) :=
  ⟨(finProdFinEquiv (x.1,x.2.val.1),finProdFinEquiv (x.1,x.2.val.2)),by
    exact Nat.add_lt_add_right (show x.2.val.1.val < x.2.val.2.val from x.2.property)
      (p*x.1.val)⟩

private theorem block_inj : Function.Injective (block (r := r) (p := p)) := by
  rintro ⟨i,e⟩ ⟨j,d⟩ eq
  have left : (i,e.val.1) = (j,d.val.1) :=
    finProdFinEquiv.injective (congrArg (fun x ↦ x.val.1) eq)
  have right : (i,e.val.2) = (j,d.val.2) :=
    finProdFinEquiv.injective (congrArg (fun x ↦ x.val.2) eq)
  exact Prod.ext (Prod.mk.inj left).1
    (Subtype.ext (Prod.ext (Prod.mk.inj left).2 (Prod.mk.inj right).2))

/-- The edges internal to the vertex blocks realize independent cliques. -/
theorem copiesOfClique : CopiesOfClique := by
  intro p r
  have eq : copies (gradient (r*p)) block = Grid.repeated (gradient p) r := by
    ext z
    rw [Grid.repeated,Submodule.mem_iInf]
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩ i
      exact ⟨fun v ↦ u (finProdFinEquiv (i,v)),rfl⟩
    intro hz
    have each (i : Fin r) : ∃ u, difference p u = fun e ↦ z (i,e) := hz i
    choose u hu using each
    let v (x : Fin (r*p)) := u (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
    refine ⟨_,⟨v,rfl⟩,?_⟩
    funext x
    obtain ⟨i,e⟩ := x
    change v (finProdFinEquiv (i,e.val.1)) - v (finProdFinEquiv (i,e.val.2)) = z (i,e)
    simp only [v,Equiv.symm_apply_apply]
    exact congrFun (hu i) e
  rw [← eq]
  exact Minor.refl.has.read_inj block_inj

theorem nearClique : NearClique := by
  intro E _ U X p b close large
  obtain ⟨Y,minor,dist⟩ := Grid.transferMinor U X _ (large.trans (copiesOfClique p (2*b+1)))
  exact minor.trans (Grid.goodBlock _ _ Y (by omega))

end GroupOptimization.GeneralDeltaIP.RationalWall
