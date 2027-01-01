import GeneralDeltaIP.Paper6.ArityOrient

/-! # Restoring the exact prices and uniqueness of all internal potentials -/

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

def shift (x : Price v) (q : Site m → ℚ) (f : Site m → Fin (v+1)) : Price v :=
  fun i ↦ x i + (q (Fin.last m) - x (f (Fin.last m)))

theorem pins {x : Price v} {q : Site m → ℚ} {f : Site m → Fin (v+1)}
    (h : voltage q = voltage (x ∘ f)) : shift x q f ∘ f = q := by
  ext i
  cases i using Fin.lastCases with
  | last => simp [shift]
  | cast i =>
    have eq := congrFun (pin_ext h) i
    simp only [Function.comp_apply,pin] at eq
    simp only [Function.comp_apply,shift]
    linarith

theorem same (a z : End k v) (x : Price v) (q : Site m → ℚ) (f : Site m → Fin (v+1)) :
    edge a z (shift x q f) = edge a z x := by
  ext i
  simp [edge,Subdivision.diff,shift]

def Realizes (x : Price v) (w : Fin n → ℚ) :=
  ∀ i : Fin n, w ∘ R.label i - field R.S R.D R.a R.z x (e (physical m i)) ∈
    Cap.rowSpace (R.D (e (physical m i))).T

theorem compatible (x : Price v) (w : Fin n → ℚ) (q : Site m → ℚ) :
    R.Realizes x w ↔ ∀ i : Fin n, FitsAt R.S R.D R.a R.z x (whole e w q)
      (e (physical m i)) := by
  apply forall_congr'
  intro i
  have loc : whole e w q ∘ Shore.label R.S (e (physical m i)) = w ∘ R.label i := by
    funext j
    rw [Function.comp_apply,R.location i j,whole_physical]
    rfl
  rw [FitsAt,loc]

theorem agreements {f : Site m → Fin (v+1)} (along : R.Oriented f)
    {x : Price v} {w : Fin n → ℚ} (works : R.Realizes x w) :
    B.permits (x ∘ f) w ∧ edge R.a R.z x = pay R.S R.D (whole e w (x ∘ f)) := by
  rw [← joint B e]
  apply determines R.result
  intro j
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j with
  | inl i => exact (R.compatible x w (x ∘ f)).mp works i
  | inr b => exact (along x _ b).mpr (whole_anchor ..)

theorem rows {f : Site m → Fin (v+1)} (along : R.Oriented f)
    (q : Site m → ℚ) (w : Fin n → ℚ) :
    B.permits q w ↔ ∃ x, x ∘ f = q ∧ R.Realizes x w := by
  constructor
  · intro good
    have mem := (joint B e w q).mpr good
    obtain ⟨x,eq⟩ := Draw.forward R.result mem
    have hit := realized R.result mem eq
    have pin : voltage q = voltage (x ∘ f) := funext fun b ↦
      (whole_anchor e w q b).symm.trans ((along x _ b).mp (hit _))
    have eq' := (same R.a R.z x q f).trans eq
    exact ⟨_,pins pin,(R.compatible _ w q).mpr fun i ↦ realized R.result mem eq' _⟩
  rintro ⟨x,rfl,hx⟩
  exact (R.agreements along hx).1

theorem unique {f : Site m → Fin (v+1)} (along : R.Oriented f)
    {x y : Price v} {w : Fin n → ℚ} (same : x ∘ f = y ∘ f)
    (left : R.Realizes x w) (right : R.Realizes y w) : x = y := by
  have equal : edge R.a R.z x = edge R.a R.z y := by
    rw [(R.agreements along left).2,(R.agreements along right).2,same]
  exact rigid R.result equal (congrFun same (Fin.last m))

end Plan

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
