import GeneralDeltaIP.Paper3.PhysicalUnion

/-! # A uniform program for one gain-balanced crop -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open WallGraph Grid Interior Replication Relations Function Diamond
open scoped Classical

open OddPivot Bridge

theorem makeBalanced (phys : Physical)
    {Ω : Type} {E : Env Ω} {v d l m : Ω → ℕ}
    {a b : ∀ i, Fin (d i) → Fin (v i)}
    {R : ∀ i, Vertex (l i) → Set (Fin (v i))} {z : ∀ i, Bits (Fin (d i))}
    (width : ∀ i, l i = 2*(9*m i)) (pos : ∀ i, 0 < m i)
    (G : ∀ i, Model (a i) (b i) Set.univ left right (R i))
    (size : SP E fun i ↦ .idx (v i)) (order : SP E fun i ↦ .idx (m i))
    (A : SP E fun i ↦ indices (a i)) (B : SP E fun i ↦ indices (b i))
    (r : SP E fun i ↦ bags (R i)) (W : SP E fun i ↦ BinaryCode.vector (z i)) :
    ∃ (S : ∀ i, Set (Fin (d i))) (P : ∀ i, Vertex (m i) → Set (Fin (v i))),
      (SP E fun i ↦ .mask (S i).toFinset) ∧ (SP E fun i ↦ bags (P i)) ∧
      (∀ i, Model (a i) (b i) (S i) left right (P i)) ∧
      ∀ i, ∃ y ∈ graph (a i) (b i), Set.EqOn y (z i) (S i) := by
  have eq : l = fun i ↦ 2*(9*m i) := funext width
  subst l
  let p := fun i ↦ Internal.pin (a i) (b i) (R i) (z i)
  have h := pinCode size A B r W
  have tr := transferCode (n := fun i ↦ 9*m i) G ((Run.const E 9).mul order) A B r W h
  obtain ⟨u,P,c,f,ok⟩ := phys (n := fun i ↦ 9*m i)
    (z := fun i ↦ transfer (G i) (z i) (p i))
    (fun i ↦ by have := pos i; omega) order tr
  let q i := p i + raiseBy (R i) (u i)
  refine ⟨fun i ↦ fits (a i) (b i) (z i) (q i),fun i ↦ merged (R i) ∘ P i,
    fittedCode A B W (plusCode h (raiseCode size r c)),mergedCode size r f,
    fun i ↦ Bridge.model (G i) (z i) (u i) (ok i),fun i ↦ ?_⟩
  exact ⟨_,⟨q i,rfl⟩,fun _ h ↦ h⟩

theorem balanceCodeOf (phys : Physical) : BalanceCode := by
  intro k Ω E G u w U W
  have A := compose (a := fun i ↦ (G i).a) (f := fun i ↦ (u i).f) U.fst.snd.fst U.snd.fst
  have B := compose (a := fun i ↦ (G i).b) (f := fun i ↦ (u i).f) U.fst.snd.snd U.snd.fst
  have t : SP E (fun i ↦ .idx (G i).t) := U.fst.fst.snd
  have order : SP E (fun i ↦ .idx (Search.stage (G i).t k)) :=
    (Run.const E (18^k)).mul ((Run.const E 4).mul t)
  have step (i) : Search.stage (G i).t (k+1) = 2*(9*Search.stage (G i).t k) := by
    unfold Search.stage
    rw [pow_succ]
    ring
  have pos (i) : 0 < Search.stage (G i).t k := by
    have := (G i).ht
    unfold Search.stage
    positivity
  obtain ⟨S,P,mask,reg,ok,eq⟩ := makeBalanced phys (m := fun i ↦ Search.stage (G i).t k)
    (R := fun i ↦ (u i).grid.val) step pos (fun i ↦ (u i).grid.property)
    U.fst.fst.fst order A B U.snd.snd W
  refine ⟨fun i ↦ (u i).cut (S i) (P i) (ok i),
    (mask.orderedIndices (r := fun i ↦ (S i).toFinset.card) (fun _ ↦ rfl)).both reg,?_⟩
  intro i
  rw [Node.cut_range]
  exact eq i

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
