import GeneralDeltaIP.AstraTree.Program
import GeneralDeltaIP.AstraTree.Progress
import GeneralDeltaIP.AstraBoxes.Theorem

/-! # Length of the tree input and the width index -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary GroupConstrainedIP.Certificates TrimodularIP.Program Finset Paper.S1.Local

variable {I : RawBox} {g W C D k : ℕ} {a : LinearReply I.n} {l u : Vec ℤ I.n}
  {Ω : Type*} {E : Env Ω} {U : Ω → RawBox} {F : ∀ i, Range (U i)}


structure Instance (D g k : ℕ) where
  I : RawBox
  T : Tree I.n
  F : Range I
  size : I.L.m ≤ g
  tree : T.promise I.space D k

namespace Instance

variable (x : Instance D g k)
def P := Tree.plan x.tree
def width := x.F.width g
def B := x.T.budget x.I.space x.I.a.val x.width
def N := x.I.n + x.I.m + x.T.m + x.width + x.B
def src := source x.I x.T x.F

theorem slotsBound : Time (N (D := D) (g := g) (k := k)) (fun i ↦ i.P.t) := by
  have a : Time (N (D := D) (g := g) (k := k)) (fun i ↦ i.T.m) :=
    Small.base.mono fun i ↦ by unfold N; omega
  have t := a.add (.const 1)
  refine (t.add (a.mul t)).mono fun i ↦ ?_
  change i.T.slots ≤ _
  simp only [Tree.slots,Tree.Task,Tree.Vertex,Tree.Edge,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_option,Fintype.card_fin]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right i.T.edges _)) _

theorem treeWords : Time (N (D := D) (g := g) (k := k)) (fun i ↦ i.T.code.words) := by
  have t := slotsBound (D := D) (g := g) (k := k)
  have n : Time (N (D := D) (g := g) (k := k)) (fun i ↦ i.I.n) :=
    Small.base.mono fun i ↦ by unfold N; omega
  have row := (((((n.add n).add t).add t).add t).add (.const 8))
  refine ((((t.add t).add t).add (t.mul row)).add (.const 3)).mono fun i ↦ ?_
  let Q := i.P
  have per (j : Q.Slot) (_ : j ∈ univ) :
      (Q.cell j).words ≤ i.I.n + i.I.n + Q.t + Q.t + Q.t + 8 := by
    simp only [Box.Plan.cell,Value.mask,Value.words,Finset.sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one]
    have := (Q.a j).isLt
    have := (Q.b j).isLt
    have := (Q.c j).isLt
    omega
  have e := Finset.sum_le_sum per
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
  change Q.code.words ≤ Q.t + Q.t + Q.t + Q.t * (i.I.n + i.I.n + Q.t + Q.t + Q.t + 8) + 3
  simp only [Box.Plan.code,Value.mask,Value.words,Finset.sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_right e _) _) _) _) ?_
  omega

theorem dataWords (pos : 1 ≤ g) : x.F.data.words ≤ x.width + 3 := by
  unfold width
  cases x.F with
  | finite _ _ _ _ => simp [Range.data,Value.words,Range.width]; omega
  | infinite C _ _ =>
    have e : C ≤ 2 * (x.I.n+g) * C := Nat.le_mul_of_pos_left _ (by omega)
    simp [Range.data,Value.words,Range.width]
    omega

theorem words (pos : 1 ≤ g) : Time (N (D := D) (g := g) (k := k)) (fun i ↦ i.src.words) := by
  have s : Time (N (D := D) (g := g) (k := k)) (fun i ↦ i.I.n + i.I.m) :=
    Small.base.mono fun i ↦ by unfold N; omega
  have b := RawBox.words (U := I) s (fun i ↦ i.size)
  refine ((((b.add treeWords).add Small.base).add (.const 5))).mono fun i ↦ ?_
  have := i.dataWords pos
  simp only [src,source,Value.words,N]
  omega

end Instance

end GroupOptimization.GeneralDeltaIP.Astra.Shore
