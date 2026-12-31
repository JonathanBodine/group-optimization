import GeneralDeltaChallenges.KernelGuide
import GeneralDeltaIP.Program.Basic

/-! # Compile a solver on pairs of inequality instances and guides

An independent comparison on the original row labels has at most m
rows. Its encoding fits a word budget in the dimensions of the original
instance, without a separate parameter for its size.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.KernelGuide

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

variable {Δ k a : ℕ}

structure Input (Δ k a : ℕ) where
  I : Instance
  h : ℕ
  T : Matrix (Fin h) (Fin I.m) ℤ
  promised : I.Promised Δ
  guide : KernelGuide k a I T

def Input.src (R : Input Δ k a) : Value := .pair R.I.input (.integerMatrix R.T)

def Input.size (R : Input Δ k a) : ℕ := R.I.m + R.I.n

theorem Input.words :
    Time (@Input.size Δ k a) (fun R ↦ R.src.words) := by
  let N := @Input.size Δ k a
  have cols : Time N (fun R ↦ R.I.m) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have rows : Time N (fun R ↦ R.h) := cols.mono fun R ↦ by
    simpa using R.guide.basis.fintype_card_le_finrank
  have mat := ((rows.mul ((cols.add cols).add (.const 1))).add rows).add (.const 1)
  have orig : Time N (fun R ↦ R.I.input.words) := Program.inputWords.pull Input.I
  simp only [Input.src,Value.integerMatrix,Value.words,Value.integerVector,Value.rats_words,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact (orig.add mat).add (.const 1)

theorem finish
    (solve : ∀ {Ω : Type} {E : Env Ω} {I : Ω → Instance} {h : Ω → ℕ}
      {T : ∀ i, Matrix (Fin (h i)) (Fin (I i).m) ℤ},
      Act E (fun i ↦ (I i).input) → Act E (fun i ↦ .integerMatrix (T i)) →
      (∀ i, (I i).Promised Δ) → (∀ i, KernelGuide k a (I i) (T i)) →
      Computes E fun i out ↦ ∃ z, out = .ipAnswer z ∧ (I i).Correct z) :
    WithGuide Δ k a := by
  let N := @Input.size Δ k a
  let src := @Input.src Δ k a
  let E := make N src Input.words
  have pair : Act E src := Act.arg _ rfl
  obtain ⟨_,code,ok⟩ := solve (I := Input.I) (T := Input.T) pair.fst pair.snd
    Input.promised Input.guide
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := Input.words)
    (accept := fun R v ↦ ∃ z, v = .ipAnswer z ∧ R.I.Correct z) code ok
  exact ⟨q,d,e,fun I h T p g ↦ run ⟨I,h,T,p,g⟩⟩

end GroupOptimization.GeneralDeltaIP.KernelGuide
