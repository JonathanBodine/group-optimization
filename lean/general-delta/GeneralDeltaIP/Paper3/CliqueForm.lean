import GeneralDeltaIP.Paper3.CliqueBound

/-!
# The unique incidence realization from the labelled spanning restriction
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Kp

variable {E : Type} {p : ℕ} {U : Space E} {q : Edge p → E}

theorem form (h : CompleteAt U q) : ∃ A, IncidenceForm U q A ∧
    ∀ B, IncidenceForm U q B → B = A := by
  obtain ⟨_,image,total⟩ := h
  have unique (x y : Bits E) (hx : x ∈ U) (hy : y ∈ U)
      (same : ∀ e, x (q e) = y (q e)) : x = y :=
    sub_eq_zero.mp (total _ (U.sub_mem hx hy) fun e ↦ sub_eq_zero.mpr (same e))
  have occurs (i : Fin p) : ∃ x ∈ U, ∀ e, x (q e) =
      difference p (Pi.single i 1) e := by
    have mem : difference p (Pi.single i 1) ∈ Replication.copies U q := by
      rw [image]
      exact ⟨_,rfl⟩
    obtain ⟨x,hx,eq⟩ := Replication.mem_copies.mp mem
    exact ⟨x,hx,fun e ↦ congrFun eq e⟩
  choose b hb edge using occurs
  let A : Mat (Fin p) E := Matrix.of b
  have edges (e : Edge p) : A.col (q e) = Pi.single e.val.1 1 + Pi.single e.val.2 1 := by
    ext i
    change b i (q e) = _
    rw [edge]
    simp [difference,Pi.single_apply,sub_eq_add_neg,CharTwo.neg_eq,eq_comm]
  let word (u : Bits (Fin p)) := fun e ↦ u ⬝ᵥ A.col e
  have onq (u : Bits (Fin p)) (e : Edge p) :
      word u (q e) = difference p u e := by
    unfold word
    rw [edges,dotProduct_add,dotProduct_single_one,dotProduct_single_one]
    simp [difference,sub_eq_add_neg,CharTwo.neg_eq]
  have inside (u : Bits (Fin p)) : word u ∈ U := by
    have eq : word u = ∑ i, u i • b i := by
      ext e
      simp [word,dotProduct,Finset.sum_apply,A]
    rw [eq]
    exact U.sum_mem fun i _ ↦ U.smul_mem (u i) (hb i)
  refine ⟨A,⟨?_,edges,?_⟩,?_⟩
  · intro x
    constructor
    · intro hx
      have mem : Replication.read (ZMod 2) q x ∈ gradient p :=
        image ▸ (show Replication.read (ZMod 2) q x ∈ Replication.copies U q from
          Replication.mem_copies.mpr ⟨x,hx,rfl⟩)
      obtain ⟨u,hu⟩ := mem
      refine ⟨u,?_⟩
      have eq := unique x (word u) hx (inside u)
        (fun e ↦ (congrFun hu e).symm.trans (onq u e).symm)
      exact fun e ↦ congrFun eq e
    rintro ⟨u,hu⟩
    rw [show x = word u from funext hu]
    exact inside u
  · intro e
    have eq := total _ (inside 1) (fun i ↦ by rw [onq]; simp [difference])
    simpa [word,dotProduct] using congrFun eq e
  intro B hB
  ext i e
  have y : (fun j ↦ B i j) ∈ U := by
    apply (hB.1 _).mpr
    exact ⟨Pi.single i 1,fun j ↦ by simp⟩
  have agree (j : Edge p) : B i (q j) = b i (q j) :=
    congrFun ((hB.2.1 j).trans (edges j).symm) i
  exact congrFun (unique _ _ y (hb i) agree) e

theorem incidence_pair {A : Mat (Fin p) E} (h : IncidenceForm U q A)
    {i j : Fin p} (ij : i ≠ j) :
    ∃ e, A.col e = Pi.single i 1 + Pi.single j 1 := by
  rcases lt_or_gt_of_ne ij with lt|gt
  · exact ⟨q ⟨(i,j),lt⟩,h.2.1 _⟩
  exact ⟨q ⟨(j,i),gt⟩,(h.2.1 _).trans (add_comm _ _)⟩

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
