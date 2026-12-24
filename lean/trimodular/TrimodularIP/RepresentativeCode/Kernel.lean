import TrimodularIP.RepresentativeCode.Column
import TrimodularIP.Toolkit.SplitMatrix

/-! # TU-kernel inputs and the binary program wrapper -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open GroupConstrainedIP.Certificates Program Toolkit

structure Instance where
  m : ℕ
  n : ℕ
  T : Mat ℤ m n
  p : ℕ
  h : Vec ℤ n
  x : Fractions n
  tu : T.IsTotallyUnimodular
  modulus : p = 2 ∨ p = 3
  bound : ∀ q, Circuits.Circuit (null T) q → |h ⬝ᵥ q| ≤ 3
  member : LP.toReal x.val ∈ null T
  nn : 0 ≤ x.val

namespace Instance

variable (I : Instance)

def input (aux : Value) := Value.pair (.integerMatrix I.T)
  (.pair (.idx I.p) (.pair (.integerVector I.h) (.pair (.fractions I.x) aux)))

def Returns (W : ℝ) (out : Value) :=
  ∃ g : Vec ℤ I.n, out = .integerVector g ∧
    (∀ v, realVec v ∈ null I.T → g ⬝ᵥ v ≡ I.h ⬝ᵥ v [ZMOD I.p]) ∧
    cost (realVec g) (LP.toReal I.x.val) ≤ 1170 * W

def C := integralColumns (projected_unit I.tu)

theorem tuC : I.C.IsTotallyUnimodular := integralTU _

theorem space : columns I.C = null I.T :=
  (integralRange _).trans (image_null _)

theorem column_bound : ∀ q, Circuits.Circuit (columns I.C) q → |I.h ⬝ᵥ q| ≤ 3 :=
  I.space.symm ▸ I.bound

theorem in_space : LP.toReal I.x.val ∈ columns I.C := I.space.symm ▸ I.member

theorem empty {W : ℝ} (hw : 0 ≤ W) (hn : I.n = 0) : I.Returns W (.integerVector I.h) := by
  have : IsEmpty (Fin I.n) := hn.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
  exact ⟨I.h,rfl,fun _ _ ↦ Int.ModEq.refl _,by simp [cost,hw]⟩

variable {Ω : Type} {E : Env Ω} {R : Ω → Instance} {aux : Ω → Value} {W : Ω → ℝ}

theorem basisCode (h : SP E (fun i ↦ (R i).input (aux i))) :
    SP E (fun i ↦ .integerMatrix (R i).C) ∧
      SP E (fun i ↦ .idx (Resign.project (overQ (R i).T)).rank) := by
  have hn := h.snd.snd.fst.len
  have ha : SP E (fun i ↦ .mat (overQ (R i).T)) := h.fst
  have hp := Resign.projectProgram ha hn
  exact ⟨integralCode hp hn (fun i ↦ projected_unit (R i).tu),hp.matrixRank⟩

theorem binary (h : Act E (fun i ↦ (R i).input (aux i))) (hw : ∀ i, 0 ≤ W i)
    (body : ∀ {Ξ : Type} (π : Ξ → Ω) (D : Env Ξ),
      SP D (fun i ↦ (R (π i)).input (aux (π i))) →
      ∃ y, SP D y ∧ ∀ i, (R (π i)).Returns (W (π i)) (y i)) :
    Computes E (fun i ↦ (R i).Returns (W i)) := by
  let C := fun i ↦ (R i).n = 0
  refine branchAct (C := C) (Act.empty (Act.len h.snd.snd.fst)) ?_ ?_
  · exact ⟨_,(actOn h C).snd.snd.fst,fun i ↦ (R i.val).empty (hw _) i.property⟩
  let π := Subtype.val (p := fun i ↦ ¬ C i)
  have a := actOn h (fun i ↦ ¬C i)
  have hu := seedOfFractions (w := fun i ↦ (R (π i)).x) a.snd.snd.snd.fst
    (fun i ↦ Nat.pos_of_ne_zero i.property)
  obtain ⟨_,hx⟩ := a
  let D : Env {i // ¬C i} := ⟨fun _ ↦ silent, E.N ∘ π, fun i ↦ (R (π i)).input (aux (π i)),
    E.pre ∘ π,hx.out.1,hx.out.2⟩
  obtain ⟨y,hy,he⟩ := body π D (Run.arg _)
  obtain ⟨_,run⟩ := Seed.Integral.simulated (hy.integer fun _ ↦ rfl)
  obtain ⟨_,hu⟩ := hu
  exact ⟨y,⟨_,(hu.pair hx).comp run⟩,he⟩

def size (I : Instance) := I.m + I.n

theorem words (h : Time (size ∘ R) (fun i ↦ (aux i).words)) :
    Time (size ∘ R) (fun i ↦ ((R i).input (aux i)).words) := by
  have hm : Time (size ∘ R) (fun i ↦ (R i).m) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time (size ∘ R) (fun i ↦ (R i).n) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have hp : Time (size ∘ R) (fun i ↦ (R i).p) := (Small.const 3).mono fun i ↦ by
    have := (R i).modulus;omega
  have row := (hn.add hn).add (.const 1)
  have mat := ((hm.mul row).add hm).add (.const 1)
  have box := (row.add row).add (.const 1)
  have tail := (row.add ((box.add h).add (.const 1))).add (.const 1)
  simp only [input,Value.words,Value.integerMatrix,Value.integerVector,Value.rats_words,
    Value.fractions,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact (mat.add (((hp.add (.const 1)).add tail).add (.const 1))).add (.const 1)

theorem finish (h : Time (size ∘ R) (fun i ↦ (aux i).words)) (hw : ∀ i, 0 ≤ W i)
    (body : ∀ {Ξ : Type} (π : Ξ → Ω) (D : Env Ξ),
      SP D (fun i ↦ (R (π i)).input (aux (π i))) →
      ∃ y, SP D y ∧ ∀ i, (R (π i)).Returns (W (π i)) (y i)) :
    ∃ (q : ICode) (d e : ℕ), ∀ i, Runs q d e ((R i).m + (R i).n)
      ((R i).input (aux i)) ((R i).Returns (W i)) := by
  let src := fun i ↦ (R i).input (aux i)
  have h' := words (R := R) (aux := aux) h
  let D := make (size ∘ R) src h'
  have a : Act D src := Act.arg _ rfl
  obtain ⟨_,run,ok⟩ := binary (R := R) (aux := aux) a hw body
  exact Act.finish (N := size ∘ R) (src := src) (h := h')
    (accept := fun i ↦ (R i).Returns (W i)) run ok

theorem fractionWords (v : ∀ i, Fractions (R i).n) :
    Time (size ∘ R) (fun i ↦ (Value.fractions (v i)).words) := by
  have hn : Time (size ∘ R) (fun i ↦ (R i).n) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (hn.add hn).add (.const 1)
  simp only [Value.words,Value.integerVector,Value.rats_words,Value.fractions]
  exact (row.add row).add (.const 1)

end Instance
end GroupOptimization.TrimodularIP.RepresentativeCode
