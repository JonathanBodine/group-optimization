import TrimodularIP.RecoveryCode.Start

/-! # The case with no variables does not require a nonzero register -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {X Y : ∀ i, UnitBox (Fin (m i)) (n i)}
  {x y w c : ∀ i, Vec ℤ (n i)} {a b t : Ω → ℤ} {k T : Ω → ℕ} {src : Ω → Value}

def ZeroOK {m n : ℕ} (X : UnitBox (Fin m) n) :=
  ∀ j, X.a j * X.a j = X.a j ∧ (j ∈ X.fixed → X.a j = 0)

theorem zero_iff {m n : ℕ} (X : UnitBox (Fin m) n) :
    ZeroOK X ↔ X.Feasible (realVec 0) := by
  have e (i : Fin m) : X.slack (realVec 0) i = (X.a i : ℝ) := by simp [slack]
  constructor
  · intro h
    constructor
    · intro i
      have h' : X.a i * (X.a i - 1) = 0 := by rw [mul_sub,(h i).1,mul_one,sub_self]
      rw [e]
      rcases mul_eq_zero.mp h' with hx|hx
      · simp [hx]
      simp [sub_eq_zero.mp hx]
    intro i hi
    rw [e,(h i).2 hi,Int.cast_zero]
  intro h i
  have hc := h.1 i
  rw [e] at hc
  have hl : 0 ≤ X.a i ∧ X.a i ≤ 1 := by exact_mod_cast hc
  constructor
  · rcases (show X.a i = 0 ∨ X.a i = 1 by omega) with hz|hz <;> simp [hz]
  intro hi
  have hh := h.2 i hi
  rw [e] at hh
  exact Int.cast_eq_zero.mp hh

theorem testZero (arg : Seed.SP E (fun i ↦ (X i).encoded (w i))) :
    Seed.SP E (fun i ↦ .bit (decide (ZeroOK (X i)))) := by
  refine (arg.fst.len.all (R := fun i j ↦ (X i).a j * (X i).a j = (X i).a j ∧
    (j ∈ (X i).fixed → (X i).a j = 0)) ?_).iff fun _ ↦ Iff.rfl
  intro D t hj
  have z := (arg.snd.fst.pull t).get (i := fun i ↦ i.2) hj
  have hsq : Seed.SP D (fun i ↦ .rat (((X i.1).a i.2 : ℚ) * ((X i.1).a i.2 : ℚ))) :=
    (z.both z).inst .mulQ (by left; constructor <;> intro h <;> cases h) fun _ ↦ rfl
  have mem := (arg.snd.snd.fst.pull t).get (i := fun i ↦ i.2) hj
  refine ((hsq.eqQ z).conj (mem.imp (z.eqQ (z.subQ z)))).iff fun i ↦ ?_
  simp only [sub_self,← Int.cast_mul,Int.cast_inj,Int.cast_eq_zero]

theorem emptyCode (arg : Act E (fun i ↦ (X i).encoded (w i))) (hn : ∀ i, n i = 0) :
    Computes E (fun i ↦ (X i).reply (w i)) := by
  have hz (i) (x : Vec ℤ (n i)) : x = 0 := by
    ext j
    have := j.isLt; have := hn i; omega
  have hc : Act E (fun i ↦ .bit (decide (ZeroOK (X i)))) := by
    apply arg.fst.len.byZero
    · have g := (actOn arg.fst.len (fun i ↦ m i = 0)).bool true
      refine actCongr g fun i ↦ ?_
      have ht : ZeroOK (X i.val) := by
        intro j
        have := j.isLt; have := i.2; omega
      simp [ht]
    let C := fun i ↦ ¬ m i = 0
    exact discrete (actOn arg C) (actOn arg.fst C) (fun i ↦ Nat.pos_of_ne_zero i.property)
      fun _ a ↦ testZero (Ω := {i // C i}) (X := fun i ↦ X i.val) (w := fun i ↦ w i.val) a
  refine branchAct (C := fun i ↦ ZeroOK (X i)) hc ?_ ?_
  · have g := actOn arg.snd.snd.snd (fun i ↦ ZeroOK (X i))
    refine ⟨_,(g.len.bool true).pair g,fun i ↦ .inr ⟨_,rfl,?_,?_⟩⟩
    · rw [hz i.val (w i.val)]
      exact (zero_iff _).mp i.2
    intro y _
    rw [hz i.val y,hz i.val (w i.val)]
  have g := (actOn arg.fst.len (fun i ↦ ¬ ZeroOK (X i))).bool false
  refine ⟨_,g.pair g,fun i ↦ .inl ⟨rfl,fun y hy ↦ i.2 ((zero_iff _).mpr ?_)⟩⟩
  rwa [hz i.val y] at hy

end GroupOptimization.TrimodularIP.UnitBox.Recovery
