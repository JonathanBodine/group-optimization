import TrimodularIP.Toolkit.Rational

/-! # Strongly polynomial conformal decomposition on rational inputs -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
  {A : ∀ i, Mat ℤ (m i) (n i)} {a b : ∀ i, Vec ℤ (m i)}
  {l u c z : ∀ i, Vec ℤ (n i)}

open Program
variable {v : ∀ i, Fractions (n i)}

theorem encodedProgram (hA : SP E (fun i ↦ .integerMatrix (A i)))
    (hv : SP E (fun i ↦ .fractions (v i)))
    (ht : ∀ i, (A i).IsTotallyUnimodular) (he : ∀ i, overQ (A i) *ᵥ (v i).val = 0) :
    SP E (fun i ↦ encoded (ht i) (he i)) := by
  have hz := clearProgram hv
  have hk := fun i ↦ cleared_null (he i)
  exact (directionsProgram hA hz ht hk).both ((coefficientsProgram hA hz ht hk).both
    (hv.fst.len.vector fun _ t _ ↦ (factors hv).pull t))

theorem emptyEncoded {m n : ℕ} {A : Mat ℤ m n} {v : Fractions n}
    (ht : A.IsTotallyUnimodular) (he : overQ A *ᵥ v.val = 0) (h : n = 0) :
    Value.pair (.integerVector v.num) (.fractions v) = encoded ht he := by
  subst n
  unfold encoded Value.fractions
  congr 1
  · unfold Value.integerVector Value.integerMatrix Value.rats
    exact congrArg _ (Subsingleton.elim _ _)
  congr 1
  · exact congrArg Value.integerVector (Subsingleton.elim _ _)
  exact congrArg Value.rats (Subsingleton.elim _ _)

theorem encodedAct (hA : Act E (fun i ↦ .integerMatrix (A i)))
    (hv : Act E (fun i ↦ .fractions (v i)))
    (ht : ∀ i, (A i).IsTotallyUnimodular) (he : ∀ i, overQ (A i) *ᵥ (v i).val = 0) :
    Act E (fun i ↦ encoded (ht i) (he i)) := by
  apply hv.fst.len.byZero
  · have h := actOn hv (fun i ↦ n i = 0)
    exact actCongr (h.fst.pair h) fun i ↦ emptyEncoded (ht i.val) (he i.val) i.property
  have h := actOn hv (fun i ↦ ¬n i = 0)
  have u := seedOfFractions h fun i ↦ Nat.pos_of_ne_zero i.property
  exact mapAct u ((actOn hA _).pair h) fun _ a ↦
    encodedProgram a.fst a.snd (fun i ↦ ht i.val) (fun i ↦ he i.val)

structure Request where
  m : ℕ
  n : ℕ
  A : Mat ℤ m n
  v : Fractions n
  tu : A.IsTotallyUnimodular
  ker : overQ A *ᵥ v.val = 0

theorem timedDecomposition :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n : ℕ} (A : Mat ℤ m n) (v : Fractions n),
      A.IsTotallyUnimodular → overQ A *ᵥ v.val = 0 →
      Runs q d e (m+n) (.pair (.integerMatrix A) (.fractions v)) (Decodes A v) := by
  let N := fun i : Request ↦ i.m + i.n
  let src := fun i : Request ↦ Value.pair (.integerMatrix i.A) (.fractions i.v)
  have h : Time N (fun i ↦ (src i).words) := by
    have hp : Time N Request.m := Small.base.mono fun _ ↦ Nat.le_add_right ..
    have hn : Time N Request.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
    have row := (hn.add hn).add (.const 1)
    have mat := ((hp.mul row).add hp).add (.const 1)
    have cost := (row.add row).add (.const 1)
    simp only [src,Value.integerMatrix,Value.words,Value.integerVector,Value.rats_words,
      Value.fractions,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact (mat.add cost).add (.const 1)
  let D := make N src h
  have a : Act D src := Act.arg _ rfl
  have run := encodedAct (A := Request.A) (v := Request.v) a.fst a.snd Request.tu Request.ker
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src) (h := h)
    (accept := fun i ↦ Decodes i.A i.v) run (fun i ↦ decodes i.tu i.ker)
  exact ⟨q,d,e,fun {m n} A v ht he ↦ r ⟨m,n,A,v,ht,he⟩⟩

end GroupOptimization.TrimodularIP.Toolkit
