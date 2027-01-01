import GeneralDeltaIP.Paper3.WallProgramViable

/-! # One deletion scan for the physical edge mask -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


namespace Wiring

open BinaryCode

variable {m v n : ℕ}


def without (Y : Set (Fin n)) (j : ℕ) := Y \ {e | e.val = j}

def reduce (P : Set (Fin n) → Prop) (Y : Set (Fin n)) (j : ℕ) :=
  if P (Y \ {e | e.val = j}) then Y \ {e | e.val = j} else Y

def prune (P : Set (Fin n) → Prop) (Y : Set (Fin n)) : ℕ → Set (Fin n)
  | 0 => Y
  | j+1 => reduce P (prune P Y j) j

theorem spec (P : Set (Fin n) → Prop) (mono : Monotone P)
    (Y : Set (Fin n)) (good : P Y) (j : ℕ) :
    let X := prune P Y j
    X ⊆ Y ∧ P X ∧ ∀ Z ⊆ X, P Z → ∀ e ∈ X, e.val < j → e ∈ Z := by
  induction j with
  | zero => exact ⟨Set.Subset.rfl,good,fun _ _ _ _ _ lt ↦ by omega⟩
  | succ j ih =>
    let X := prune P Y j
    have sub : reduce P X j ⊆ X := by
      unfold reduce
      split
      · exact Set.sdiff_subset
      exact Set.Subset.rfl
    refine ⟨sub.trans ih.1,?_,fun Z le hz e he lt ↦ ?_⟩
    · rw [prune]
      unfold reduce
      split
      · assumption
      exact ih.2.1
    by_cases h : e.val < j
    · exact ih.2.2 Z (le.trans sub) hz e (sub he) h
    by_contra miss
    have yes : P (X \ {e | e.val = j}) := by
      apply mono _ hz
      refine fun i hi ↦ ⟨sub (le hi),fun eq ↦ ?_⟩
      change i.val = j at eq
      have same : i = e := Fin.ext (by omega)
      exact miss (same ▸ hi)
    change e ∈ reduce P X j at he
    rw [reduce,ite_eq_left yes] at he
    exact he.2 (show e.val = j by omega)

def result (a b : Fin n → Fin v) (R : Grid.Vertex (2*m) → Set (Fin v)) :=
  let K := locks a b (lo m) (hi m) (onWall R)
  prune (viable a b (onWall R) K) (full a b (lo m) (hi m) (onWall R)) n

theorem result_eq (a b : Fin n → Fin v) (R : Grid.Vertex (2*m) → Set (Fin v))
    (g : Model a b Set.univ (lo m) (hi m) (onWall R)) :
    ∃ T : Mapping a b Set.univ (lo m) (hi m), Set.range T.steps = result a b R := by
  obtain ⟨p,q⟩ := simpleWall m
  obtain ⟨sub,h,small⟩ := spec _ (fun _ _ le old ↦ viable.more old le) _ (initial g) n
  exact minimal g p q sub h fun Z le hz e he ↦ small Z le hz e he e.isLt

section
variable {Ω : Type} {E : Env Ω} {m n v : Ω → ℕ}
    {a b : ∀ i, Fin (n i) → Fin (v i)}
    {X K : ∀ i, Set (Fin (n i))} {A B : ∀ i, Set (Fin (v i))}
    {x y : ∀ i, Fin (v i)} {e : ∀ i, Fin (n i)}

variable {R : ∀ i, Grid.Vertex (2*m i) → Set (Fin (v i))}

theorem reduceCode (d : SP E fun i ↦ .idx (m i))
    (g : SP E fun i ↦ indices (a i)) (h : SP E fun i ↦ indices (b i))
    (s : SP E fun i ↦ .mask (X i).toFinset) (k : SP E fun i ↦ .mask (K i).toFinset)
    (r : SP E fun i ↦ bags (R i)) (j : SP E fun i ↦ .idx (e i).val) :
    SP E fun i ↦ .mask (reduce (viable (a i) (b i) (onWall (R i)) (K i))
      (X i) (e i).val).toFinset := by
  let Z := fun i ↦ without (X i) (e i).val
  have cut : SP E (fun i ↦ .mask (Z i).toFinset) := by
    refine s.len.mask fun _ l x ↦ ?_
    exact (((s.pull l).mem x).conj (x.eq (j.pull l)).neg).iff fun _ ↦ by rw [Set.mem_toFinset,Set.mem_toFinset]; rfl
  have test := viableCode (X := Z) d g h cut k r
  exact (test.ite cut s).congr fun i ↦ by
    change _ = Value.mask (if viable (a i) (b i) (onWall (R i)) (K i) (Z i)
      then Z i else X i).toFinset
    split <;> rfl

theorem resultCode (d : SP E fun i ↦ .idx (m i))
    (g : SP E fun i ↦ indices (a i)) (h : SP E fun i ↦ indices (b i))
    (r : SP E fun i ↦ bags (R i)) :
    SP E fun i ↦ .mask (result (a i) (b i) (R i)).toFinset := by
  let P := fun i ↦ viable (a i) (b i) (onWall (R i))
    (locks (a i) (b i) (lo (m i)) (hi (m i)) (onWall (R i)))
  let run := fun i ↦ prune (P i) (full (a i) (b i) (lo (m i)) (hi (m i)) (onWall (R i)))
  have store : Storage E n (fun i t ↦ .mask (run i t).toFinset) (fun _ _ _ ↦ True) :=
    Storage.masks g.len.idx_time
  refine g.len.fold (fullCode d g h r) store fun _ l j current ↦ ?_
  exact reduceCode (X := fun i : Steps n ↦ run i.1 i.2.val) (e := fun i ↦ i.2)
    (d.pull l) (g.pull l) (h.pull l) current ((lockCode d g h r).pull l) (r.pull l) j

end

end Wiring

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
