import Challenges.DeltaModularIP.Shared.Ports
import GroupOptimization.DeltaModularIP.Shared.Stable.LP

/-! # Reachability in the pivot chart of a block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Approx

open GroupSFM GroupSFM.Machine Shared
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
variable {X : Ω → Type} {B : ∀ i, Block (X i)} {e : ∀ i, Fin (n i) ≃ X i}
    {x y : ∀ i, X i}

/-- Only the ordered pivot labels and chart entries are needed to test reachability. -/
def chartData {X : Type} {n : ℕ} (B : Block X) (e : Fin n ≃ X) :=
  Value.pair (.vec B.b fun j ↦ .idx (e.symm (B.I j)).val)
    (.integerMatrix (B.T.submatrix id e))

private theorem chartArc
    (data : SP E (fun i ↦ chartData (B i) (e i)))
    (src : SP E (fun i ↦ .idx ((e i).symm (x i)).val))
    (dst : SP E (fun i ↦ .idx ((e i).symm (y i)).val)) :
    SP E (fun i ↦ .bit (decide (∃ a, x i = (B i).I a ∧
      y i ∉ Set.range (B i).I ∧ (B i).T a (y i) ≠ 0))) := by
  have outside : SP E (fun i ↦ .bit (decide (y i ∉ Set.range (B i).I))) := by
    refine (data.fst.len.any (R := fun i a ↦ (B i).I a = y i) fun F f j ↦ ?_).neg.iff
      fun _ ↦ Iff.rfl
    have key := (data.fst.pull f).get (i := fun i ↦ i.2) j
    exact (key.eqFin (dst.pull f)).iff fun i ↦ (e i.1).symm.injective.eq_iff
  refine data.fst.len.any fun F f j ↦ ?_
  have key := (data.fst.pull f).get (i := fun i ↦ i.2) j
  have row := (data.snd.pull f).get (i := fun i ↦ i.2) j
  have cell := row.entry (j := fun i : Steps (fun u ↦ (B u).b) ↦ (e i.1).symm (y i.1)) (dst.pull f)
  refine (((src.pull f).eqFin key).conj ((outside.pull f).conj
    (cell.eqQ (Run.zeroQ F)).neg)).iff fun i ↦ ?_
  change ((e i.1).symm (x i.1) = (e i.1).symm ((B i.1).I i.2) ∧
    y i.1 ∉ Set.range (B i.1).I ∧ ((B i.1).T i.2 (e i.1 ((e i.1).symm (y i.1))) : ℚ) ≠ 0) ↔ _
  simp

/-- The dense reachability program needs no data from the coupling matrix. -/
theorem chartReach [∀ i, Fintype (X i)]
    (cols : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ chartData (B i) (e i)))
    (src : SP E (fun i ↦ .idx ((e i).symm (x i)).val))
    (dst : SP E (fun i ↦ .idx ((e i).symm (y i)).val)) :
    SP E (fun i ↦ .bit (decide ((chartGraph (B i).T (B i).I).Reachable (x i) (y i)))) := by
  let G := fun i ↦ chartGraph (B i).T (B i).I
  let D := fun i ↦ Finset.univ.filter fun z : X i × X i ↦ (G i).Adj z.1 z.2
  let L := fun i ↦ (⟨n i,e i⟩ : Stable.Numbering (X i))
  have edges : SP E (fun i ↦ (L i).edges (D i)) := by
    refine cols.vec fun _ f a ↦ (cols.pull f).vec fun F g b ↦ ?_
    let U := Steps (fun i : Steps n ↦ n i.1)
    let u := fun i : U ↦ e i.1.1 i.1.2
    let v := fun i : U ↦ e i.1.1 i.2
    have s : SP F (fun i ↦ .idx ((e i.1.1).symm (u i)).val) :=
      (a.pull g).congr fun i ↦ by simp [u]
    have t : SP F (fun i ↦ .idx ((e i.1.1).symm (v i)).val) := b.congr fun i ↦ by simp [v]
    have ab := chartArc (B := fun i : U ↦ B i.1.1)
      (e := fun i ↦ e i.1.1) (x := u) (y := v) (data.pull (g.trans f)) s t
    have ba := chartArc (B := fun i : U ↦ B i.1.1)
      (e := fun i ↦ e i.1.1) (x := v) (y := u) (data.pull (g.trans f)) t s
    refine ((s.eqFin t).neg.conj (ab.disj ba)).iff fun i ↦ ?_
    change _ ↔ (u i,v i) ∈ D i.1.1
    simp only [D,Finset.mem_filter,Finset.mem_univ,true_and,G,chartGraph,
      SimpleGraph.fromRel_adj]
    rw [(e i.1.1).symm.injective.eq_iff]
  refine (Stable.Numbering.canReachCode (L := L) (D := D) (s := x) (t := y)
    edges src dst).iff fun i ↦ ?_
  have eq : (fun u v ↦ (u,v) ∈ D i) = (G i).Adj := by funext u v; simp [D]
  rw [Stable.CanReach,eq,SimpleGraph.reachable_iff_reflTransGen]

end GroupOptimization.DeltaModularIP.Approx
