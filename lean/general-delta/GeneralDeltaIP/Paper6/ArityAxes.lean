import GeneralDeltaIP.Paper6.ArityJoin

/-! # Reading each directed anchor from its single active unit -/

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

theorem axes {s t : ℕ} (W : Board (Fin s) t) (ok : W.Valid) (j : Fin s)
    (single : ∀ l, l = j) (nz : W.a j ≠ 0 ∨ W.b j ≠ 0) :
    ((W.a j = 1 ∨ W.a j = -1) ∧ W.b j = 0) ∨
      (W.a j = 0 ∧ (W.b j = 1 ∨ W.b j = -1)) := by
  have dot (a b : Fin s → ℤ) : a ⬝ᵥ b = a j * b j := by
    rw [dotProduct,sum_eq_single_of_mem j (mem_univ _)]
    exact fun i _ hi ↦ (hi (single i)).elim
  have unit (a b : ℤ) (eq : a * b = 1) : a = 1 ∨ a = -1 := by
    have h := Int.isUnit_iff_natAbs_eq.mp (IsUnit.of_mul_eq_one _ eq)
    omega
  rcases nz with left|right
  · have one := ok.left.resolve_left fun h ↦ left (congrFun h.1 j)
    have zero := ok.apart.1
    rw [dot] at one zero
    exact .inl ⟨unit _ _ one,(mul_eq_zero.mp zero).resolve_right
      (fun eq ↦ by simp [eq] at one)⟩
  have one := ok.right.resolve_left fun h ↦ right (congrFun h.1 j)
  have zero := ok.apart.2
  rw [dot] at one zero
  exact .inr ⟨(mul_eq_zero.mp zero).resolve_right (fun eq ↦ by simp [eq] at one),unit _ _ one⟩

def first (b : Link m) : Shore.Domain R.S (e (anchor n b)) :=
  ⟨0,by rw [R.singleton,Finset.card_singleton]; decide⟩

def mouth (s t : ℤ) (u w : Fin 3 → Fin (v+1)) :=
  if s = 1 then u 0 else if s = -1 then w 0 else if t = 1 then u 1 else w 1

def endpt (u w : End k v) (b : Link m) :=
  let i := e (anchor n b)
  mouth ((R.D i).a (R.first b)) ((R.D i).b (R.first b)) (port u i) (port w i)

theorem mouth_eq (s t : ℤ) (u w : Fin 3 → Fin (v+1)) (x : Price v)
    (cases' : ((s = 1 ∨ s = -1) ∧ t = 0) ∨ (s = 0 ∧ (t = 1 ∨ t = -1))) :
    Charts.diff u w x 0 * s + Charts.diff u w x 1 * t =
      x (mouth s t u w) - x (mouth s t w u) := by
  rcases cases' with ⟨rfl|rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;>
    norm_num [mouth,Charts.diff] <;> ring

theorem anchor_spec (b : Link m) :
    ∀ x y, FitsAt R.S R.D R.a R.z x y (e (anchor n b)) ↔
      y (e (anchor n b)) = x (R.endpt R.z R.a b) - x (R.endpt R.a R.z b) := by
  let i := e (anchor n b)
  have sing : R.S i = {i} := R.singleton b
  obtain ⟨j,eq⟩ := Shore.label_surj R.S i i (by simp [sing])
  have single (l : Shore.Domain R.S i) : l = j := by
    have mem := Shore.label_mem R.S i l
    rw [sing,mem_singleton] at mem
    exact ((R.S i).orderEmbOfFin rfl).injective (mem.trans eq.symm)
  have entry (x : Price v) (y : Fin k → ℚ) :
      FitsAt R.S R.D R.a R.z x y i ↔ y i = field R.S R.D R.a R.z x i j := by
    have zero : Cap.rowSpace (R.D i).T = ⊥ := R.anchor_off b
    rw [FitsAt,zero,Submodule.mem_bot,sub_eq_zero]
    constructor
    · intro h
      simpa [eq] using congrFun h j
    exact fun h ↦ funext fun l ↦ by rw [single l,Function.comp_apply,eq,h]
  have nz : (R.D i).a j ≠ 0 ∨ (R.D i).b j ≠ 0 := by
    let q : Site m → ℚ := Pi.single b.val.1 1
    obtain ⟨y,x,valid,h⟩ := R.range q
    have yes : y i = 1 := by
      rw [show y i = voltage q b from h b]
      simp [voltage,q,Pi.single_eq_of_ne (ne_of_lt b.property).symm]
    by_contra! no
    have bad := (entry x y).mp (valid i)
    simp [yes,field,Charts.rval,no.1,no.2] at bad
  have index : R.first b = j := single _
  intro x y
  unfold endpt
  dsimp only
  rw [index,entry]
  exact iff_of_eq (congrArg (fun a ↦ y i = a)
    (mouth_eq _ _ (port R.z i) (port R.a i) x (axes _ (R.result.valid i).1 j single nz)))

theorem one_anchor (b : Link m) :
    ∃ u w, ∀ x y, FitsAt R.S R.D R.a R.z x y (e (anchor n b)) ↔
      y (e (anchor n b)) = x u - x w := ⟨_,_,R.anchor_spec b⟩

end Plan

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
