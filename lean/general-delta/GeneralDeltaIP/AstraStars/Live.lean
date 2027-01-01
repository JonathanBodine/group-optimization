import GeneralDeltaIP.AstraStars.Count
import GeneralDeltaIP.AstraStars.Pieces
import GeneralDeltaIP.FabricLocal.Results

/-! # Nonloop markers survive the restoration of cographic nodes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify

open GroupConstrainedIP Polyhedra StarRefinement Assembly Signed Matrix Finset
open PortChart (Bin Triple)
open scoped Classical

variable {n b k p e : ℕ} {S : SignedTree n b k}

open Fabric

def singletonLive (S : SignedTree n b k) := ∀ u j i, S.slot u j = .single i →
  ¬ Kernel (S.display u) (Pi.single i (1 : Bin))

theorem placed (h : S.Placement) {u : Fin b} {a : Fin n} {i : Fin (S.cols u)}
    (named : S.pos u a = some i)
    (ker : Kernel (S.display u) (Pi.single i (1 : Bin))) :
    BinaryProjection S (Pi.single a 1) := by
  refine ⟨0,fun v ↦ ?_⟩
  have nam := (h.inverse ..).mpr named
  by_cases eq : v = u
  · subst v
    refine ⟨_,ker,?_,?_⟩
    · intro x y e
      have same : y = i ↔ x = a := by
        constructor
        · rintro rfl
          exact Option.some.inj (((h.inverse ..).mpr e).symm.trans nam)
        rintro rfl
        exact Option.some.inj (e.symm.trans named)
      simp [Pi.single_apply,same]
    intro j _
    have off := (h.partition u i).mp (by simp [nam]) j
    cases he : S.slot u j with
    | empty => rfl
    | single t =>
      rw [he] at off
      change i ≠ t at off
      simp [marker,Pi.single_eq_of_ne off.symm]
    | triple f =>
      rw [he] at off
      exact funext fun t ↦ Pi.single_eq_of_ne (fun e ↦ off ⟨t,e⟩) _
  refine ⟨0,(cycles_spec _ _).mp (Submodule.zero_mem _),?_,?_⟩
  · intro x y e
    have ne : x ≠ a := by
      rintro rfl
      exact eq ((h.owns x).unique (show (S.pos v x).isSome by simp [e])
        (show (S.pos u x).isSome by simp [named]))
    simp [ne]
  intro j _
  exact map_zero (raw (S.slot v j))

theorem fromOriginal (h : live S) (hs : S.Placement) {u : Fin b} {j : Fin k}
    {i : Fin (S.cols u)} (eq : S.slot u j = .single i) :
    ¬Kernel (S.display u) (Pi.single i (1 : Bin)) := by
  apply h
  rw [← Option.not_isSome_iff_eq_none,hs.partition]
  exact fun ok ↦ ok j (by rw [eq]; exact rfl)
open private
  signedDecomposition_aux_layout.node
  signedDecomposition_aux_piece.tree
  signedDecomposition_aux_piece.binary
  signedDecomposition_aux_layout.link
  signedDecomposition_aux_piece.project
  signedDecomposition_aux_piece
  signedDecomposition_aux_layout
  signedDecomposition_aux_joined
  signedDecomposition_aux_slot
  signedDecomposition_aux_relocate
  signedDecomposition_aux_internalSlot
  signedDecomposition_aux_order
  signedDecomposition_aux_kernel
  signedDecomposition_aux_flip
  from GroupOptimization.GroupConstrainedIP.SignedDecomposition



theorem live_joined {c l : ℕ} {P : ∀ u, signedDecomposition_aux_piece S u}
    {hs : S.Placement} (L : signedDecomposition_aux_layout (c := c) (l := l) P hs)
    (ok : ∀ u, precisePiece (P u)) (h : live S) :
    singletonLive (signedDecomposition_aux_joined L) := by
  intro a j
  let z := (signedDecomposition_aux_layout.node L).symm a
  let u := z.1
  let v := z.2
  let T := signedDecomposition_aux_piece.tree (P u)
  have valid := (signedDecomposition_aux_piece.binary (P u)).toPlacement
  change ∀ i, signedDecomposition_aux_slot P u v ((signedDecomposition_aux_layout.link L).symm j) =
    .single i → ¬Kernel (T.display v) (Pi.single i (1 : Bin))
  intro i eq loop
  cases hx : (signedDecomposition_aux_layout.link L).symm j <;> rw [hx] at eq
  case inl old =>
    rw [signedDecomposition_aux_slot] at eq
    cases e : S.slot u old with
    | empty => simp [e,signedDecomposition_aux_relocate] at eq
    | triple f =>
      simp only [e,signedDecomposition_aux_relocate] at eq
      split at eq <;> contradiction
    | single x =>
      have pos : T.pos v x = some i := by
        rw [e,signedDecomposition_aux_relocate] at eq
        change ((T.pos v x).map Slot.single).getD .empty = Slot.single i at eq
        cases p : T.pos v x <;> simp [p] at eq ⊢
        exact eq
      exact fromOriginal h hs e ((signedDecomposition_aux_piece.project (P u) _).mp
        (placed valid pos loop))
  case inr ij =>
    obtain ⟨w,t⟩ := ij
    by_cases hw : w = u
    · subst w
      simp only [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot,dite_true] at eq
      have inc : T.incident v t := by
        by_contra off
        have zero : T.slot v t = .empty := valid.off v t off
        have bad := eq.symm.trans zero
        contradiction
      have ar := full valid (ok u).2 v t inc
      rw [eq] at ar
      exact (by simp [arity] : arity (Slot.single i) ≠ 3) ar
    simp [signedDecomposition_aux_slot,signedDecomposition_aux_internalSlot,hw] at eq

theorem live_ordered (h : singletonLive S) : singletonLive (signedDecomposition_aux_order S) := by
  intro u j i e ker
  apply h u j i e
  have m := (signedDecomposition_aux_kernel _ _ _).mp ker
  have eq (a : Fin (S.cols u) → Bool) (x : Fin (S.cols u) → Bin) :
      signedDecomposition_aux_flip a x = x := by
    funext l
    simp [signedDecomposition_aux_flip,show ∀ z : ZMod 2, -z = z by decide]
  exact (congrArg (Kernel (R := Bin) (S.display u)) (eq _ _)).mp m

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Classify
