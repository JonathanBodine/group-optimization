import TrimodularIP.RepresentativeCode.TimedSigns
import TrimodularIP.Toolkit.BoxCode

/-! # Solving any supplied list of the equations of Lemma 4.6 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites Program GroupConstrainedIP.Certificates Toolkit

namespace SignProgram

/-- The vector of ones carries the variable count even for an empty list. -/
def source (M : Mat ℤ m n) : Value :=
  .pair (.integerMatrix M) (.fractions (integralCost (1 : Vec ℤ n)))

def output (M : Mat ℤ m n) (v : Value) :=
  ∃ σ, v = .integerVector σ ∧ SignedSolution M σ

structure System where
  m : ℕ
  n : ℕ
  M : Mat ℤ m n
  solvable : ∃ σ, SignedSolution M σ
  norm : ∀ i, ∑ j, |M i j| ≤ 2

theorem act {Ω : Type} {E : Env Ω} {R : Ω → System}
    (h : Act E (fun i ↦ source (R i).M)) :
    Act E (fun i ↦ .integerVector (Propagation.solution (R i).M)) := by
  apply h.snd.fst.len.byZero
  · have z := actOn h (fun i ↦ (R i).n = 0)
    exact actCongr z.snd.fst fun i ↦ congrArg Value.integerVector (by
      ext j;exact (Nat.not_lt_zero j.val (j.isLt.trans_eq i.property)).elim)
  have a := actOn h (fun i ↦ ¬(R i).n = 0)
  have u := seedOfFractions a.snd (fun i ↦ Nat.pos_of_ne_zero i.property)
  exact mapAct u a fun D g ↦ Propagation.code g.fst g.snd.fst.len

theorem timed :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n : ℕ} (M : Mat ℤ m n),
      (∃ σ, SignedSolution M σ) → (∀ i, ∑ j, |M i j| ≤ 2) →
      Runs q d e (m+n) (source M) (output M) := by
  let N := fun i : System ↦ i.m + i.n
  let src := fun i : System ↦ source i.M
  have h : Time N (fun i ↦ (src i).words) := by
    have hm : Time N System.m := Small.base.mono fun _ ↦ Nat.le_add_right ..
    have hn : Time N System.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
    have row := (hn.add hn).add (.const 1)
    have mat := ((hm.mul row).add hm).add (.const 1)
    simp only [src,source,Value.words,Value.integerMatrix,Value.integerVector,Value.rats_words,
      Value.fractions,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact (mat.add ((row.add row).add (.const 1))).add (.const 1)
  let D := make N src h
  have a : Act D src := Act.arg _ rfl
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src) (h := h)
    (accept := fun i ↦ output i.M) (act (R := id) a)
    (fun i ↦ ⟨_,rfl,Propagation.solve i.solvable (twoTerms i.solvable i.norm)⟩)
  exact ⟨q,d,e,fun {m n} M he hn ↦ r ⟨m,n,M,he,hn⟩⟩

end SignProgram

theorem timedConsistentSigns :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n p : ℕ} {V : Submodule ℝ (Fin n → ℝ)}
      {I : Finset (Fin n)} {r h : Fin n → ℤ} {S : Set (Fin n)}
      {c : Fin n → Fin p} {a b : Fin p} {L : Fin n → Fin n} {F : Fin n → Fin n → ℤ}
      {b₀ : (Fin n → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ},
      ColoringProblem V I p r h S b₀ δ β → Valid V I c → a ≠ b →
      Labels V I c a b L → ExchangeForms V I c a b L F →
      ∀ Q : Fin m → Fin n → ℤ,
        (∀ i, Cheap (inside (project V I) S) b₀ δ (Q i)) →
        (∀ i, markCount F (Q i) = 2) →
        Runs q d e (m+n) (SignProgram.source (readings (of F) (of Q)))
          (fun out ↦ ∃ σ : Fin n → ℤ, out = .integerVector σ ∧
            (∀ j, IsSign (σ j)) ∧ ∀ i, ∑ j, σ j * (F j ⬝ᵥ Q i) = 0) := by
  obtain ⟨q,d,e,run⟩ := SignProgram.timed
  refine ⟨q,d,e,?_⟩
  intro m n p V I r h S c a b L F b₀ δ β P hc hab hl hf Q hq hm
  obtain ⟨G,hg,_⟩ := colorForms P.toColoringSetup hc
  have third : ∃ t : Fin p, p = 3 → t ≠ a ∧ t ≠ b := by
    by_cases hp : p = 3
    · subst p
      exact (by decide : ∀ a b : Fin 3, ∃ t : Fin 3, 3 = 3 → t ≠ a ∧ t ≠ b) a b
    exact ⟨a,fun e ↦ (hp e).elim⟩
  obtain ⟨t,ht⟩ := third
  have ctrl := hl.control P.toColoringSetup hc hab hf hg ht P.zero
  obtain ⟨σ,hs,he⟩ := consistentSigns (unit_inside (unit_project P.unit _) _)
    (P.working_color hg t) ctrl (P.color_prices hg t)
  let M := readings (of F) (of Q)
  have ev (s : Fin n → ℤ) (i : Fin m) : (M *ᵥ s) i = ∑ j, s j * (F j ⬝ᵥ Q i) := by
    change ∑ j, M i j * s j = _
    exact sum_congr rfl fun j _ ↦ by
      unfold M
      rw [mul_comm,readings_apply];rfl
  have ex : SignedSolution M σ := ⟨hs,funext fun i ↦ (ev σ i).trans (he _ (hq i) (hm i))⟩
  have hnorm (i : Fin m) : ∑ j, |M i j| ≤ 2 := by
    simp only [M,readings_apply]
    exact (hm i).le
  obtain ⟨t,y,h₁,h₂,h₃,h₄,s,rfl,h₅,h₆⟩ := run M ⟨_,ex⟩ hnorm
  exact ⟨t,_,h₁,h₂,h₃,h₄,s,rfl,h₅,fun i ↦ (ev s i).symm.trans (congrFun h₆ i)⟩

end GroupOptimization.TrimodularIP.RepresentativeCode
