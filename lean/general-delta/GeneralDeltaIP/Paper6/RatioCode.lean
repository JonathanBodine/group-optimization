import GeneralDeltaIP.Paper6.Heights
import GeneralDeltaIP.Pivot.Program

/-! # Exact arithmetic programs for the minimum ratio and the homogeneous update -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Peel

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
    {A : ∀ i, Mat ℤ (m i) (n i)} {u v : ∀ i, Vec ℤ (n i)} {j : ∀ i, Fin (n i)}

theorem entryCode (x : SP E (fun i ↦ .integerVector (u i)))
    (k : SP E (fun i ↦ .idx (j i).val)) : SP E (fun i ↦ .rat (u i (j i))) :=
  x.entry k

theorem hitCode (x : SP E (fun i ↦ .integerVector (u i)))
    (y : SP E (fun i ↦ .integerVector (v i))) (k : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (Hits (u i) (v i) (j i)))) := by
  refine ((((entryCode x k).mulQ (entryCode y k)).leQ (Run.zeroQ E)).neg).iff fun _ ↦ ?_
  rw [not_le,Hits]
  norm_cast

theorem ratioCode (x : SP E (fun i ↦ .integerVector (u i)))
    (y : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .integerPair (ratio (u i) (v i)).1 (ratio (u i) (v i)).2) := by
  have ex : SP E (fun i ↦ .bit (decide (∃ j, Hits (u i) (v i) j))) :=
    x.len.any fun _ l k ↦ hitCode (x.pull l) (y.pull l) k
  refine ex.branchOn ?_ ?_
  · intro D l
    have first := Run.selectIndex (E := D) (x.len.pull l)
      (fun i ↦ firstExists i.property) ?_
    · refine (((entryCode (x.pull l) first).absQ).both
        ((entryCode (y.pull l) first).absQ)).congr fun i ↦ ?_
      simp [Value.integerPair,ratio,dite_eq_left i.property]
    intro F t k
    have a := x.pull (t.trans l)
    have b := y.pull (t.trans l)
    have h := hitCode a b k
    refine (h.conj (a.len.all (R := fun i j ↦ Hits (u i.1.val) (v i.1.val) j →
      |u i.1.val i.2| * |v i.1.val j| ≤ |u i.1.val j| * |v i.1.val i.2|) ?_)).iff
      (fun _ ↦ Iff.rfl)
    intro P r j
    have ok := hitCode (a.pull r) (b.pull r) j
    have left := ((entryCode a k).absQ.pull r).mulQ (entryCode (b.pull r) j).absQ
    have right := (entryCode (a.pull r) j).absQ.mulQ ((entryCode b k).absQ.pull r)
    exact (ok.imp (left.leQ right)).iff fun _ ↦ by norm_cast
  intro D l
  exact ((Run.zeroQ D).both (Run.oneQ D)).congr fun i ↦ by
    simp [Value.integerPair,ratio,dite_eq_right i.property]

theorem shiftCode (a : SP E (fun i ↦ .integerMatrix (A i)))
    (x : SP E (fun i ↦ .integerVector (u i))) (y : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .integerVector (shift (A i) (u i) (v i))) := by
  have q := ratioCode (a.matrixVecZ x) (a.matrixVecZ y)
  refine x.len.vector fun _ l k ↦ ?_
  have left := (q.snd.pull l).mulQ (entryCode (x.pull l) k)
  have right := (q.fst.pull l).mulQ (entryCode (y.pull l) k)
  exact (left.subQ right).congr fun _ ↦ by simp [shift]

theorem nonzeroCode (x : SP E (fun i ↦ .integerVector (u i))) :
    SP E (fun i ↦ .bit (decide (u i ≠ 0))) := by
  have a : SP E (fun i ↦ .bit (decide (∃ j, u i j ≠ 0))) := by
    refine x.len.any fun D l k ↦ ?_
    exact ((entryCode (x.pull l) k).eqQ (Run.zeroQ D)).neg.iff fun _ ↦ by simp
  exact a.iff fun _ ↦ Function.ne_iff.symm

end GroupOptimization.GeneralDeltaIP.Paper.S6.Peel
