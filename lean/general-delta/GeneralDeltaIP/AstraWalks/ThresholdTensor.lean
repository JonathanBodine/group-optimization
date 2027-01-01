import GeneralDeltaIP.Paper5.TensorTwo
import GeneralDeltaChallenges.AstraWalksTensor

/-! # A first tensor slice with many nonzero diagonal entries -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit Paper.S5
open scoped Classical

open Module Matrix
variable {V J K : Type} [Fintype V] [DecidableEq V] [Field K] {d k t : ℕ}

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem highWeightSharp {g : Finset V → ZMod q} (ne : p ≠ q) (deg : Degree d g)
    (first : g ∅ ≠ 0) (A : Matrix V V (ZMod p)) (diag : ∀ i, A i i ≠ 0)
    (many : 1 + (d+2)*(3*t + 2*d) ≤ Fintype.card V) :
    ∃ X, g X ≠ 0 ∧ t ≤ (univ.filter fun i ↦ active (A i) X).card := by
  let B := univ.filter fun X ↦ g X ≠ 0
  let P := univ.filter fun i ↦ B.card < 2*(d+2)*(B.filter (active (A i))).card
  let E := (univ \ P).filter fun i ↦ ∃ X ∈ B, active (A i) X
  let Z := (univ \ P) \ E
  by_contra! bad
  have sparse (X) (hx : X ∈ B) : (univ.filter fun i ↦ active (A i) X).card ≤ t :=
    (bad X (mem_filter.mp hx).2).le
  have nz : 0 < B.card := card_pos.mpr ⟨∅,mem_filter.mpr ⟨mem_univ _,first⟩⟩
  have sizeP : P.card ≤ 2*(d+2)*t := popularRows A B nz sparse
  have dense : 2 ^ Fintype.card V ≤ 2 ^ d * B.card := by
    convert denseCube deg first using 1
    unfold B
    congr 3
  have sizeE : E.card ≤ (d+1)*t := by
    apply activeCover A B E dense _ (fun i hi ↦ (mem_filter.mp hi).2) sparse
    intro i hi
    exact le_of_not_gt fun h ↦ (mem_sdiff.mp (mem_filter.mp hi).1).2
      (mem_filter.mpr ⟨mem_univ _,h⟩)
  have zero (i) (hi : i ∈ Z) (X) (hx : X ∈ B) : ¬active (A i) X := by
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    exact fun a ↦ v (mem_filter.mpr ⟨u,X,hx,a⟩)
  have sizeZ : Z.card ≤ (d+1)*(2*d) := by
    apply inactiveCover A B Z dense diag zero
    intro i hi
    by_contra! large
    obtain ⟨X,hx,u⟩ := linearTest ne deg first (A i)
      (U := univ.filter fun v ↦ A i v ≠ 0) (fun v hv ↦ (mem_filter.mp hv).2)
      (by convert large using 1; congr 2)
    exact zero i hi X (mem_filter.mpr ⟨mem_univ _,hx⟩) u
  have a : Z.card = Fintype.card V - P.card - E.card := by
    rw [show Z = (univ \ P) \ E from rfl,card_sdiff_of_subset (filter_subset _ _),
        card_sdiff_of_subset (subset_univ _),card_univ]
  have lim : Fintype.card V ≤ P.card + E.card + Z.card := by omega
  nlinarith


variable {p q D : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem tensorSharp (ne : p ≠ q) (d : ℕ) (pos : 1 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (many : threshold D d ≤ Fintype.card V)
    (A : (Fin d → V) → ZMod p) (g : Finset (Fin d × V) → ZMod q)
    (diag : ∀ v, A (fun _ ↦ v) ≠ 0) (deg : Degree D g) (first : g ∅ ≠ 0) :
    ∃ z, tensor A z ≠ 0 ∧ g z ≠ 0 := by
  induction d generalizing V with
  | zero => omega
  | succ d ih =>
    have low := substitution deg (frontUnary (V := V) (d := d))
    have start : g (prepend (d := d) ∅ ∅) ≠ 0 := by rwa [emptyMask]
    let M : Matrix V V (ZMod p) :=
      Matrix.of fun i j ↦ A (Fin.cons j (fun _ ↦ i))
    have nz (i : V) : M i i ≠ 0 := by
      have e : Fin.cons i (fun _ : Fin d ↦ i) = (fun _ : Fin (d+1) ↦ i) := by
        funext j
        cases j using Fin.cases <;> simp
      exact (congrArg A e).trans_ne (diag _)
    by_cases h : d = 0
    · subst d
      obtain ⟨X,fx,ax⟩ := linearTest ne low start (fun i ↦ M i i) (U := univ)
        (fun i _ ↦ nz i) (by rw [card_univ]; rw [threshold] at many; omega)
      refine ⟨_,?_,fx⟩
      rw [tensorHead,tensor,Fintype.sum_unique]
      simp only [IsEmpty.forall_iff,↓reduceIte,headSum]
      convert ax using 1
      apply sum_congr rfl
      intro i _
      change A (Fin.cons i default) = A (Fin.cons i (fun _ ↦ i))
      rw [show (default : Fin 0 → V) = (fun _ ↦ i) from Subsingleton.elim _ _]
    have big : 1 + (D+2)*(3*threshold D d + 2*D) ≤ Fintype.card V := by
      cases d with
      | zero => contradiction
      | succ d => exact many
    obtain ⟨X,fx,weight⟩ := highWeightSharp ne low start M nz big
    let S := univ.filter fun i ↦ active (M i) X
    let a := Function.Embedding.subtype (fun i ↦ i ∈ S)
    let B (u : Fin d → S) := headSum A X (a ∘ u)
    let f (w : Finset (Fin d × S)) := g (prepend X (w.map (coordMap d a)))
    have nonzero (v : S) : B (fun _ ↦ v) ≠ 0 := (mem_filter.mp v.property).2
    have deg' : Degree D f :=
      substitution (u := fun w ↦ w.map (coordMap d a)) (f := fun z ↦ g (prepend X z))
        (substitution deg (firstUnary X)) (embedUnary (coordMap d a))
    obtain ⟨w,hw,ok⟩ := ih (by omega) (V := S)
      (by rw [Fintype.card_coe]; exact weight) B f nonzero deg' (by simpa [f] using fx)
    refine ⟨prepend X (w.map (coordMap d a)),?_,ok⟩
    rw [tensorHead,tensorEmbed]
    exact hw

theorem linearForms : LinearForms := by
  intro p q D _ _ V _ _ ne many a g diag low start
  exact linearTest ne low start a (U := univ) (fun i _ ↦ diag i) (by rw [card_univ]; omega)

theorem thresholdBound (D d : ℕ) (hd : 1 ≤ d) : threshold D d ≤ (16*(D+1))^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => rw [threshold,pow_one]; omega
    | succ d =>
      specialize ih (by omega)
      rw [threshold,pow_succ']
      have h : 16*(D+1) ≤ (16*(D+1))^(d+1) := Nat.le_self_pow (by omega) _
      nlinarith

theorem oneTest : OneTest := by
  intro d D hd
  refine ⟨thresholdBound D d hd,?_⟩
  intro p q _ _ V _ _ ne
  exact tensorSharp ne d hd

end GroupOptimization.GeneralDeltaIP.AstraWalks
