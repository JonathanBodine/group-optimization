import TrimodularIP.RepresentativeCode.Loop
import TrimodularIP.Toolkit.Timed
import TrimodularIP.Toolkit.Initial

/-! # Proposition 4.7(b) on the arithmetic machine, including rational box input -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites Toolkit GroupConstrainedIP.Certificates

/-- Rational columns (stored as rows of fractions), prices, threshold
and box. The `Job` uses the box after positive denominator clearing. -/
structure SwitchInput extends Job where
  B : Fin n → Fractions m
  cost : Fractions n
  threshold : Fractions 1
  box : Fractions n
  columns_eq : A = Matrix.of fun i ↦ (B i).val
  cost_eq : b = cost.val
  delta_eq : δ = threshold.val 0
  box_eq : x = clearVec box

namespace SwitchInput

variable (R : SwitchInput)

def input : Value :=
  .pair (.fractions R.threshold) (.pair (.idx R.m) (.pair (.idx R.p) (.pair (.idx R.d.val)
    (.pair (.vec R.n (fun i ↦ .fractions (R.B i))) (.pair (.mask R.I) (.pair (.mask R.S)
      (.pair (.integerVector R.r) (.pair (.fractions R.cost) (.fractions R.box)))))))))

def point := fun j ↦ (R.box.val j : ℝ)

def omitted {k : ℕ} (S : Set (Fin k)) := (Sᶜ : Set (Fin k)).toFinset

/-- The deterministic initial split used before searching for an offending
circuit. Its computation does not depend on the final coloring. -/
def start : R.Color := Toolkit.initial R.P.toColoringSetup

def Returns (y : Value) : Prop :=
  ∃ c : R.Color,
    y = .pair (.indices fun i ↦ (c i).val) (.integerVector (R.G c R.d)) ∧
    Valid R.V R.I R.start ∧ Valid R.V R.I c ∧ ColorForms R.V R.I R.r c (R.G c) ∧
    (∃ k ≤ Module.finrank ℝ R.W, Recolors R.V R.I k R.start c) ∧
    ∀ z ∈ R.U, -R.point ≤ z → z ≤ R.point →
      realVec (R.G c R.d) ⬝ᵥ z ≤
        3 * (∑ i ∈ omitted R.S, R.point i) +
          3 / (R.δ : ℝ) * charge R.b R.point

theorem returns {c : R.Color}
    (hc : Valid R.V R.I c) (hd : R.Done c)
    (he : ∃ k ≤ Module.finrank ℝ R.W, Recolors R.V R.I k R.start c) :
    R.Returns (.pair (.indices fun i ↦ (c i).val) (.integerVector (R.G c R.d))) := by
  refine ⟨c,rfl,initialValid R.P.toColoringSetup,hc,R.forms hc,he,fun z hz hl hu ↦ ?_⟩
  have hp : 0 < (factor R.box : ℝ) := by exact_mod_cast positive R.box
  have hx : realVec R.x = (factor R.box : ℝ) • R.point := by rw [R.box_eq]; exact clear_real _
  have t := hd _ (R.U.smul_mem (factor R.box : ℝ) hz)
    (by rw [hx,← smul_neg]; exact smul_le_smul_of_nonneg_left hl hp.le)
    (by rw [hx]; exact smul_le_smul_of_nonneg_left hu hp.le)
  rw [hx,map_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,majorant_eval] at t
  exact le_of_mul_le_mul_left t hp

end SwitchInput

variable {Ω : Type} {E : Env Ω} {R : Ω → SwitchInput}

theorem availableInput (h : SP E (fun u ↦ (R u).input)) :
    Available E (fun u ↦ (R u).toJob) := by
  have h₁ := h.snd.snd.snd.snd
  have h₂ := h₁.snd.snd.snd.snd
  refine ⟨h.snd.fst,h.snd.snd.fst,h.snd.snd.snd.fst,?_,h₁.snd.fst,
    h₁.snd.snd.fst,h₁.snd.snd.snd.fst,?_,?_,?_⟩
  · have ha : SP E (fun u ↦ Value.mat (Matrix.of fun i ↦ ((R u).B i).val)) := by
      refine h₁.fst.len.vec fun D l hi ↦ ?_
      have a : SP D (fun u ↦ .fractions ((R u.1).B u.2)) :=
        (h₁.fst.pull l).get (i := fun u ↦ u.2) hi
      exact a.fractionValues
    exact ha.congr fun u ↦ congrArg Value.mat (R u).columns_eq.symm
  · exact h₂.fst.fractionValues.congr fun u ↦ congrArg Value.rats (R u).cost_eq.symm
  · have hx : SP E (fun u ↦ .fractions ((R u).threshold)) := h.fst
    exact (hx.fractionValues.entry (j := fun _ ↦ (0 : Fin 1)) (Run.const E 0)).congr
      fun u ↦ congrArg Value.rat (R u).delta_eq.symm
  exact (clearProgram h₂.snd).congr fun u ↦ congrArg Value.integerVector (R u).box_eq.symm

theorem switchSP (h : SP E (fun u ↦ (R u).input)) :
    ∃ y, SP E y ∧ ∀ u, (R u).Returns (y u) := by
  have H := availableInput h
  have hc := initialCodeFor (fun u ↦ (R u).P.toColoringSetup) H.A H.m H.I H.p
  obtain ⟨f,hf,hg,he⟩ := recolor (c := fun u ↦ (R u).start) H hc
    (fun u ↦ initialValid (R u).P.toColoringSetup)
  exact ⟨_,hf.both hg,fun u ↦ (R u).returns (he u).1 (he u).2.1 (he u).2.2⟩

theorem switchAct (h : Act E (fun u ↦ (R u).input)) :
    Program.Computes E (fun u ↦ (R u).Returns) := by
  have hu := Program.seedOfFractions (w := fun u ↦ (R u).threshold) h.fst (fun _ ↦ by decide)
  obtain ⟨_,hx⟩ := h
  let D : Env Ω := ⟨fun _ ↦ silent,E.N,fun u ↦ (R u).input,E.pre,hx.out.1,hx.out.2⟩
  obtain ⟨y,hy,he⟩ := switchSP (R := R) (E := D) (Run.arg _)
  obtain ⟨_,run⟩ := Seed.Integral.simulated (hy.integer fun _ ↦ rfl)
  obtain ⟨_,hu⟩ := hu
  exact ⟨y,⟨_,(hu.pair hx).comp run⟩,he⟩

/-- The returned coloring is reachable from the computed initial split
by at most the dimension of the working space many switches. -/
theorem timedSwitch :
    ∃ (q : ICode) (d e : ℕ), ∀ R : SwitchInput,
      Runs q d e (R.m + R.n) R.input R.Returns := by
  let N := fun R : SwitchInput ↦ R.m + R.n
  have h : Time N (fun R ↦ R.input.words) := by
    have hm : Time N (fun R ↦ R.m) := Small.base.mono fun _ ↦ Nat.le_add_right ..
    have hn : Time N (fun R ↦ R.n) := Small.base.mono fun _ ↦ Nat.le_add_left ..
    have hp : Time N (fun R ↦ R.p) := (Small.const 3).mono fun R ↦ by
      have := R.P.modulus; omega
    have hd : Time N (fun R ↦ R.d.val) := hp.mono fun R ↦ R.d.isLt.le
    have a := (hm.add hm).add (.const 1)
    have b := (hn.add hn).add (.const 1)
    have c := (b.add b).add (.const 1)
    have M := ((hn.mul ((a.add a).add (.const 1))).add hn).add (.const 1)
    have p := (b.add ((c.add c).add (.const 1))).add (.const 1)
    have s := (b.add ((b.add p).add (.const 1))).add (.const 1)
    have v := (M.add s).add (.const 1)
    have d := ((hd.add (.const 1)).add v).add (.const 1)
    have t := ((hp.add (.const 1)).add d).add (.const 1)
    have w := ((hm.add (.const 1)).add t).add (.const 1)
    simp only [SwitchInput.input,Value.words,Value.integerVector,Value.rats_words,
      Value.fractions,Value.mask_words,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact ((Small.const 7).add w).add (.const 1)
  let D := make N SwitchInput.input h
  have a : Act D SwitchInput.input := Act.arg _ rfl
  obtain ⟨_,run,ok⟩ := switchAct (R := id) a
  exact Act.finish (N := N) (src := SwitchInput.input) (h := h)
    (accept := fun R ↦ R.Returns) run ok

end GroupOptimization.TrimodularIP.RepresentativeCode
