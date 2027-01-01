import GeneralDeltaIP.Paper3.PhysicalJoin

/-! # Computing the merged branches and the fitted edge set -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open WallGraph Grid Interior Replication Relations Function Diamond
open scoped Classical

open OddPivot Bridge
variable {Ω : Type} {E : Env Ω} {v d n : Ω → ℕ}
    {a b : ∀ i, Fin (d i) → Fin (v i)}
    {R : ∀ i, Vertex (n i) → Set (Fin (v i))} {z : ∀ i, Bits (Fin (d i))}
    {p : ∀ i, Bits (Fin (v i))}
variable {u : ∀ i, Bits (Vertex (n i))} {m : Ω → ℕ}
    {P : ∀ i, Vertex (m i) → Set (Vertex (n i))}

theorem raiseCode (size : SP E fun i ↦ .idx (v i)) (r : SP E fun i ↦ bags (R i))
    (c : SP E fun i ↦ plane (u i)) :
    SP E fun i ↦ BinaryCode.vector (raiseBy (R i) (u i)) := by
  refine size.vec fun _ t x ↦ ?_
  have test := (r.len.pull t).any (R := fun i j ↦ ∃ h, i.2 ∈ R i.1 (j,h) ∧ u i.1 (j,h) ≠ 0)
    fun _ l j ↦ (r.len.pull (l.trans t)).any
      (R := fun i h ↦ i.1.2 ∈ R i.1.1 (i.2,h) ∧ u i.1.1 (i.2,h) ≠ 0) fun _ o h ↦
        (memberCode (r.pull (o.trans (l.trans t))) (x.pull (o.trans l)) (j.pull o) h).conj
          (((c.pull (l.trans t)).get (i := fun i ↦ i.2) j).pull o |>.get (i := fun i ↦ i.2) h)
  exact test.iff fun _ ↦ by simp [raiseBy]

theorem mergedCode (size : SP E fun i ↦ .idx (v i)) (r : SP E fun i ↦ bags (R i))
    (c : SP E fun i ↦ regions (P i)) :
    SP E fun i ↦ bags (merged (R i) ∘ P i) := by
  refine c.len.vec fun _ l j ↦ (c.len.pull l).vec fun _ t k ↦ ?_
  have region := (((c.pull l).get (i := fun i ↦ i.2) j).pull t).get (i := fun i ↦ i.2) k
  let Q (i : Steps (fun i : Steps (fun i ↦ m i+1) ↦ m i.1+1)) (x y : Fin (n i.1.1 + 1)) := (x,y) ∈ P i.1.1 (i.1.2,i.2)
  have data := r.pull (t.trans l)
  refine (size.pull (t.trans l)).mask fun _ g x ↦ ?_
  have test := (region.len.pull g).any
    (R := fun i s ↦ ∃ h, Q i.1 s h ∧ i.2 ∈ R i.1.1.1 (s,h))
    fun _ p s ↦ (region.len.pull (p.trans g)).any
      (R := fun i h ↦ Q i.1.1 i.2 h ∧ i.1.2 ∈ R i.1.1.1.1 (i.2,h)) fun _ o h ↦ by
        have row := (region.pull (p.trans g)).get (i := fun i ↦ i.2) s
        have u := (row.pull o).mem h
        have w := memberCode (data.pull (o.trans (p.trans g))) (x.pull (o.trans p)) (s.pull o) h
        exact (u.conj w).iff fun _ ↦ by simp [Q]
  exact test.iff fun _ ↦ by rw [Set.mem_toFinset]; simp [Q,merged]

theorem fittedCode (A : SP E fun i ↦ indices (a i)) (B : SP E fun i ↦ indices (b i))
    (W : SP E fun i ↦ BinaryCode.vector (z i)) (C : SP E fun i ↦ BinaryCode.vector (p i)) :
    SP E fun i ↦ .mask (fits (a i) (b i) (z i) (p i)).toFinset := by
  refine A.len.mask fun _ l j ↦ ?_
  have g := gainCode (A.pull l) (B.pull l) (W.pull l) (C.pull l) j
  refine g.neg.iff fun i ↦ ?_
  rw [Set.mem_toFinset]
  exact (by decide : ∀ x y : ZMod 2, ¬ x + y ≠ 0 ↔ y = x) _ _

theorem plusCode {q : ∀ i, Bits (Fin (v i))}
    (C : SP E fun i ↦ BinaryCode.vector (p i)) (U : SP E fun i ↦ BinaryCode.vector (q i)) :
    SP E fun i ↦ BinaryCode.vector (p i + q i) := by
  refine C.len.vec fun _ l j ↦ ?_
  exact sumCode ((C.pull l).get (i := fun i ↦ i.2) j) ((U.pull l).get (i := fun i ↦ i.2) j)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
