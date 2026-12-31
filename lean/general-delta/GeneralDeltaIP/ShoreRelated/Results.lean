import GeneralDeltaChallenges.ShoreGroups
import GeneralDeltaIP.PortMake.Results
import GeneralDeltaIP.PortCharts.Results
import GeneralDeltaIP.ReachCode.VisitCode

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP OddPivot Stable
open scoped Classical

open private selectRows from GeneralDeltaIP.PortMake.Results
open private pivot chartSpan from GeneralDeltaIP.PortCharts.Results

variable {n r : ℕ} {M : Matrix (Fin r) (Fin n) ℚ} {I : Fin r → Fin n}

private def edges (M : Matrix (Fin r) (Fin n) ℚ) :=
  univ.filter fun e : Fin n × Fin n ↦ ∃ i, M i e.1 ≠ 0 ∧ M i e.2 ≠ 0

private theorem edge {a b : Fin n} :
    (a,b) ∈ edges M ↔ ∃ i, M i a ≠ 0 ∧ M i b ≠ 0 := by
  simp [edges]

private theorem read_pivots (eye : M.submatrix id I = 1) {x : Fin n → ℚ}
    (hx : x ∈ Submodule.span ℚ (Set.range M.row)) : (x ∘ I) ᵥ* M = x := by
  have mem : ∃ c, c ᵥ* M = x := by
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    simp only [vecMul_eq_sum]
    exact hx
  obtain ⟨c,rfl⟩ := mem
  change (c ᵥ* M.submatrix id I) ᵥ* M = _
  rw [eye,vecMul_one]

private theorem stable_edge (eye : M.submatrix id I = 1) {X : Set (Fin n)}
    (closed : stays (Submodule.span ℚ (Set.range M.row)) X)
    {a b : Fin n} (h : (a,b) ∈ edges M) : a ∈ X ↔ b ∈ X := by
  obtain ⟨i,ha,hb⟩ := edge.mp h
  have here : M.row i ∈ Submodule.span ℚ (Set.range M.row) :=
    Submodule.subset_span (Set.mem_range_self i)
  have eq (j) : M i (I j) = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun A ↦ A i j) eye
  have masked := read_pivots eye (closed _ here)
  by_cases hi : I i ∈ X
  · have keys : X.indicator (M.row i) ∘ I = M.row i ∘ I := by
      funext j
      by_cases ij : i = j
      · subst j
        simp [hi]
      by_cases hj : I j ∈ X <;> simp [hj,eq,ij]
    rw [keys,read_pivots eye here] at masked
    have inside (j) (nz : M i j ≠ 0) : j ∈ X := by
      by_contra off
      exact nz (by simpa [off] using congrFun masked j)
    exact iff_of_true (inside a ha) (inside b hb)
  have keys : X.indicator (M.row i) ∘ I = 0 := by
    funext j
    by_cases ij : i = j
    · subst j
      simp [hi]
    by_cases hj : I j ∈ X <;> simp [hj,eq,ij]
  rw [keys,zero_vecMul] at masked
  have outside (j) (nz : M i j ≠ 0) : j ∉ X := by
    intro onX
    exact nz (by simpa [onX] using congrFun masked.symm j)
  exact iff_of_false (outside a ha) (outside b hb)

private theorem reachable (eye : M.submatrix id I = 1) (a b : Fin n) :
    CanReach (edges M) a b ↔ same (Submodule.span ℚ (Set.range M.row)) a b := by
  constructor
  · intro h X closed
    induction h with
    | refl => rfl
    | tail _ step ih => exact ih.trans (stable_edge eye closed step)
  intro h
  let X := {j | CanReach (edges M) a j}
  suffices stays (Submodule.span ℚ (Set.range M.row)) X from (h X this).mp .refl
  have both (i j) (nz : M i j ≠ 0) : I i ∈ X ↔ j ∈ X := by
    have one : M i (I i) ≠ 0 := by
      change M.submatrix id I i i ≠ 0
      rw [eye,Matrix.one_apply_eq]
      exact one_ne_zero
    exact ⟨fun r ↦ Relation.ReflTransGen.tail r (edge.mpr ⟨i,one,nz⟩),
      fun r ↦ Relation.ReflTransGen.tail r (edge.mpr ⟨i,nz,one⟩)⟩
  intro x hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
  obtain ⟨c,rfl⟩ := hx
  refine ⟨fun i ↦ if I i ∈ X then c i else 0,?_⟩
  funext j
  by_cases hj : j ∈ X
  · rw [Set.indicator_of_mem hj,Finset.sum_apply,Finset.sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases z : M i j = 0
    · simp [z]
    simp [(both i j z).mpr hj]
  rw [Set.indicator_of_notMem hj,Finset.sum_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases z : M i j = 0
  · simp [z]
  simp [mt (both i j z).mp hj]

private theorem edgeCode {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ}
    (size : SP E (fun i ↦ .idx (n i))) (data : SP E (fun i ↦ matrix (A i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).edges (edges (A i))) := by
  unfold Numbering.edges Numbering.table Numbering.fin
  refine size.vec fun _ l a ↦ (size.pull l).vec fun _ m b ↦ ?_
  refine ((data.len.pull (m.trans l)).any
    (R := fun (i : Steps (fun j : Steps n ↦ n j.1)) k ↦
      A i.1.1 k i.1.2 ≠ 0 ∧ A i.1.1 k i.2 ≠ 0) ?_).congr fun _ ↦
        congrArg Value.bit (decide_eq_decide.mpr edge.symm)
  intro F t k
  have row := (data.pull (t.trans (m.trans l))).get (i := fun i ↦ i.2) k
  have x := row.entry (a.pull (t.trans m))
  have y := row.entry (b.pull t)
  exact (x.eqQ (Run.zeroQ F)).neg.conj (y.eqQ (Run.zeroQ F)).neg

theorem related : Related := by
  intro Ω E r n M a b data first last _
  obtain ⟨p,H,mat,h⟩ := selectRows (A := M) data.snd
  let I := fun i ↦ Normal.cols (h i).1
  have v (i) : valid (H i) (I i) := (Normal.unit (h i).1).ne_zero
  have rat : SP E (fun i ↦ .mat (overQ (H i))) := mat
  have tr := rat.transposed data.fst
  have order : SP E (fun i ↦ indices (I i)) :=
    tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (h i).1)
  let A := fun i ↦ chart (H i) (I i)
  have code := chartCode (H := H) order data.fst mat v
  have reach := Numbering.canReachCode (L := fun i ↦ Numbering.fin (n i))
    (D := fun i ↦ edges (A i)) (s := a) (t := b)
    (edgeCode (A := A) data.fst code) first last
  refine reach.iff fun i ↦ ?_
  rw [← (h i).2,← chartSpan (v i)]
  exact reachable (pivot (v i)) _ _

end GroupOptimization.GeneralDeltaIP.Shore
