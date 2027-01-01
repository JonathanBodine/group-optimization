import GeneralDeltaIP.Paper6.ArityPhysical

/-! # The augmented row space is a graph of terminal readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open Replication Saturation PortMap DisplayTree Draw
open Input (physical anchor)
namespace Plan

variable {k v : ℕ} {e : Labels m n ≃ Fin k} (R : Plan B e v)

def whole (e : Labels m n ≃ Fin k) (w : Fin n → ℚ) (q : Site m → ℚ) :=
  Sum.elim w (voltage q) ∘ e.symm

@[simp] theorem whole_physical (e : Labels m n ≃ Fin k)
    (w : Fin n → ℚ) (q : Site m → ℚ) (i : Fin n) :
    whole e w q (e (physical m i)) = w i := by simp [whole,physical]

@[simp] theorem whole_anchor (e : Labels m n ≃ Fin k)
    (w : Fin n → ℚ) (q : Site m → ℚ) (b : Link m) :
    whole e w q (e (anchor n b)) = voltage q b := by simp [whole,anchor]

theorem joint (B : Input h m n) (e : Labels m n ≃ Fin k)
    (w : Fin n → ℚ) (q : Site m → ℚ) :
    whole e w q ∈ Cap.rowSpace (B.matrix e) ↔ B.permits q w := by
  rw [Input.matrix_rational,mem_copies]
  constructor
  · rintro ⟨z,hz,eq⟩
    obtain ⟨y,mem,read⟩ := (B.raw_rows z).mp hz
    have same : z = Sum.elim w (voltage q) := funext fun i ↦ by
      simpa [whole,Replication.read] using congrFun eq (e i)
    rw [same] at mem read
    have equal : pin y = pin q := pin_ext read
    unfold Input.permits at mem ⊢
    rw [← equal]
    exact mem
  intro hw
  exact ⟨Sum.elim w (voltage q),(B.raw_rows _).mpr ⟨q,hw,rfl⟩,rfl⟩

theorem range (q : Site m → ℚ) :
    ∃ (y : Fin k → ℚ) (x : Price v), (∀ i, FitsAt R.S R.D R.a R.z x y i) ∧
      ∀ b : Link m, y (e (anchor n b)) = voltage q b := by
  let w := pin q ᵥ* rat B.exportRows
  have mem := (joint B e w q).mpr
    (show B.permits q w by unfold Input.permits w; simp)
  obtain ⟨x,eq⟩ := Draw.forward R.result mem
  exact ⟨_,x,realized R.result mem eq,whole_anchor e w q⟩

theorem all (x : Price v) :
    ∃ (y : Fin k → ℚ) (q : Site m → ℚ), (∀ i, FitsAt R.S R.D R.a R.z x y i) ∧
      ∀ b : Link m, y (e (anchor n b)) = voltage q b := by
  obtain ⟨y,hy,eq⟩ := Draw.backward R.result x
  have actual := realized R.result hy eq
  rw [Input.matrix_rational,mem_copies] at hy
  obtain ⟨w,hw,rfl⟩ := hy
  obtain ⟨q,_,read⟩ := (B.raw_rows w).mp hw
  refine ⟨_,q,actual,fun b ↦ ?_⟩
  simpa [Replication.read,anchor] using congrFun read.symm b

end Plan

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
