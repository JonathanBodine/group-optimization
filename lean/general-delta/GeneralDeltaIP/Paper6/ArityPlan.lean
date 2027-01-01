import GeneralDeltaIP.Paper6.ArityPowers

/-! # Refinement preserves every anchor as a singleton -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open Replication Saturation PortMap DisplayTree Draw
open Input (physical anchor)

structure Plan (B : Input h m n) {k : ℕ} (e : Labels m n ≃ Fin k) (v : ℕ) where
  ready : B.Ready
  large : 3 ≤ m
  u : Labels m n → Labels m n
  S : Shore.Family k
  p : Fin k → ℕ
  D : Boards (Shore.Domain S) p
  a : End k v
  z : End k v
  result : Articulation (Cap.rowSpace (B.matrix e)) (B.cells e u) S D a z

namespace Plan

variable {k v : ℕ} {e : Labels m n ≃ Fin k} (R : Plan B e v)

theorem home {i j : Fin k} (hj : j ∈ R.S i) :
    B.key R.u (e.symm j) = B.key R.u (e.symm i) := by
  obtain ⟨g,hi,_⟩ := B.cells_partition e R.u i
  obtain ⟨b,rfl⟩ := Shore.label_surj (B.cells e R.u) g i hi
  have hj' : j ∈ B.cells e R.u g := by
    rw [R.result.refinement g b] at hj
    split at hj
    · obtain ⟨l,_,rfl⟩ := mem_image.mp hj
      exact Shore.label_mem _ _ _
    simp at hj
  exact e.injective ((mem_filter.mp hj').2.trans (mem_filter.mp hi).2.symm)

theorem isolated {i j : Fin k} {b : Link m} (hj : j ∈ R.S i) (atJ : j = e (anchor n b)) :
    i = e (anchor n b) := by
  have eq := R.home hj
  rw [atJ,e.symm_apply_apply] at eq
  cases hi : e.symm i with
  | inl r => simp [hi,Input.key,anchor,physical] at eq
  | inr r =>
    simp [hi,Input.key,anchor] at eq
    rw [← e.apply_symm_apply i,hi,eq]
    rfl

theorem singleton (b : Link m) :
    R.S (e (anchor n b)) = {e (anchor n b)} := by
  ext j
  constructor
  · intro hj
    have eq := R.home hj
    rw [e.symm_apply_apply] at eq
    cases hi : e.symm j with
    | inl r => simp [hi,Input.key,anchor,physical] at eq
    | inr r =>
      simp [hi,Input.key,anchor] at eq
      rw [← e.apply_symm_apply j,hi,eq,mem_singleton]
      rfl
  intro hj
  obtain ⟨i,hit,_⟩ := R.result.partition j
  rwa [R.isolated hit (mem_singleton.mp hj)] at hit

theorem inside (i : Fin n) (j : Shore.Domain R.S (e (physical m i))) :
    ∃ b : Fin n, Shore.label R.S (e (physical m i)) j = e (physical m b) := by
  have mem := Shore.label_mem R.S (e (physical m i)) j
  cases h : e.symm (Shore.label R.S (e (physical m i)) j) with
  | inl b => exact ⟨b,((e.symm_apply_eq).mp h)⟩
  | inr b =>
    have hit := R.isolated (b := b) mem ((e.symm_apply_eq).mp h)
    exact False.elim (Sum.inl_ne_inr (e.injective hit))

end Plan

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
