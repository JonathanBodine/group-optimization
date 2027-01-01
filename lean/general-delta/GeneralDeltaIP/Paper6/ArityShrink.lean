import GeneralDeltaIP.Paper6.ArityCollapse

/-! # The padded vertex can be removed without collapsing any one wing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

namespace Network.Valid

variable {v : ℕ} {R : Network (m+1) n (v+1)} (ok : R.Valid B.pad)

include ok in
theorem separated (i : Site m) : R.original i.succ ≠ R.original 0 :=
  fun h ↦ Fin.succ_ne_zero i (ok.injective h)

def fold := Drop.fold (ok.separated 0)

def shrink : Network m n v where
  original := ok.fold ∘ R.original ∘ Fin.succ
  size := R.size
  label := R.label
  piece i := (R.piece i).map ok.fold

theorem identified : ok.fold (R.original 0) = ok.fold (R.original (Fin.succ 0)) :=
  Drop.merge _

theorem real (x : Fin (v+1) → ℚ) (w : Fin n → ℚ) :
    ok.shrink.realizes x w ↔ R.realizes (x ∘ ok.fold) w := Iff.rfl

theorem shrunk : ok.shrink.Valid B := by
  refine ⟨?_,ok.partition,?_,?_,?_⟩
  · intro i j eq
    have hit := Drop.off (ok.separated 0) (ok.separated i) (ok.separated j) eq
    exact Fin.succ_injective _ (ok.injective hit)
  · let q : Site (m+1) → ℚ := Fin.cons 1 0
    have mem : B.pad.permits q 0 := by
      rw [Input.pad_permits]
      have zero : pin (q ∘ Fin.succ) = 0 := by ext j; simp [pin,q]
      rw [Input.permits,zero,zero_vecMul,sub_zero]
      exact Submodule.zero_mem _
    obtain ⟨x,eq,hx⟩ := (ok.exactRows _ _).mp mem
    have apart : x (R.original 0) ≠ x (R.original (Fin.succ 0)) := by
      have left : x (R.original 0) = 1 := congrFun eq 0
      have right : x (R.original (Fin.succ 0)) = 0 := congrFun eq (Fin.succ 0)
      exact left.symm ▸ right.symm ▸ one_ne_zero
    intro j
    obtain ⟨thin,inj,good⟩ := ok.charts j
    exact ⟨thin,Drop.inj (ok.separated 0) _ inj x apart (Wing.flat (ok.charts j) (hx j)),good⟩
  · intro q w
    constructor
    · intro mem
      let r : Site (m+1) → ℚ := Fin.cons (q 0) q
      have emb : r ∘ Fin.succ = q := by ext j; simp [r]
      obtain ⟨x,atX,hx⟩ := (ok.exactRows r w).mp
        (by rwa [Input.pad_permits,emb])
      let y := x ∘ (R.original 0).succAbove
      have same : x (R.original 0) = x (R.original (Fin.succ 0)) :=
        (congrFun atX 0).trans (congrFun atX (Fin.succ 0)).symm
      have push : y ∘ ok.fold = x := Drop.descend _ x same
      refine ⟨y,?_,(ok.real y w).mpr (by rwa [push])⟩
      change (y ∘ ok.fold) ∘ (R.original ∘ Fin.succ) = _
      rw [push,← Function.comp_assoc,atX,emb]
    rintro ⟨x,rfl,hx⟩
    exact (B.pad_permits _ w).mp
      ((ok.exactRows _ w).mpr ⟨_,rfl,(ok.real x w).mp hx⟩)
  intro x y w h hx hy
  have eq : x ∘ ok.fold = y ∘ ok.fold := by
    refine ok.unique _ _ w ?_ ((ok.real x w).mp hx) ((ok.real y w).mp hy)
    ext i
    cases i using Fin.cases with
    | zero =>
      simp only [Function.comp_apply,ok.identified]
      exact congrFun h 0
    | succ j => exact congrFun h j
  ext j
  obtain ⟨j,rfl⟩ := Drop.surj (ok.separated 0) j
  exact congrFun eq j

end Network.Valid

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
