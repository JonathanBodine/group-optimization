import GeneralDeltaIP.Paper3.SparseMinor

/-!
# A repeated clique survives a bounded perturbation over any field
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Clique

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
theorem copiesOfClique (K : Type) [Field K] (p r : ℕ) :
    HasMinor (full K (r*p)) (Grid.repeated (full K p) r) := by
  have eq : copies (full K (r*p)) block = Grid.repeated (full K p) r := by
    ext z
    rw [Grid.repeated,Submodule.mem_iInf]
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩ i
      exact ⟨fun v ↦ u (finProdFinEquiv (i,v)),rfl⟩
    intro hz
    have each (i : Fin r) : ∃ u, Subdivision.diff K (fun e : Edge p ↦ e.val.1) (fun e ↦ e.val.2) u = fun e ↦ z (i,e) := hz i
    choose u hu using each
    let v (x : Fin (r*p)) := u (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
    refine ⟨_,⟨v,rfl⟩,?_⟩
    funext x
    obtain ⟨i,e⟩ := x
    change v (finProdFinEquiv (i,e.val.2)) - v (finProdFinEquiv (i,e.val.1)) = z (i,e)
    simp only [v,Equiv.symm_apply_apply]
    exact congrFun (hu i) e
  rw [← eq]
  exact Minor.refl.has.read_inj block_inj


theorem near [Fintype E] {b : ℕ} (close : distance U X ≤ b)
    (large : sMinor U (full K ((2*b+1)*p))) : sMinor X (full K p) := by
  obtain ⟨s,h⟩ := large.trans (unsigned (copiesOfClique K p (2*b+1)))
  obtain ⟨Y,minor,d⟩ := Grid.transferMinor U X _ h
  have bound := (distance_map_le _ _ (orient K s)).trans (d.trans close)
  change distance (turn s (turn s _)) (turn s Y) ≤ b at bound
  rw [turn_turn] at bound
  have good := Grid.goodBlock (full K p) (2*b+1) (turn s Y) (by omega)
  exact ((unsigned minor).trans (.forward s Y)).trans (unsigned good)

/-- The geometric obstruction is inherited under signed minors. -/
structure Safe (U : Code K E) (C : Finset K) (p : ℕ) : Prop where
  palette : Palette U C
  no : ¬ sMinor U (full K p)

theorem Safe.below (h : Safe U C p) (m : sMinor U Y) : Safe Y C p :=
  ⟨Palette.below h.palette m,fun z ↦ h.no (m.trans z)⟩

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
