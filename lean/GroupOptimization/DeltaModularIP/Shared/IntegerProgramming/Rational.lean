import GroupOptimization.DeltaModularIP.Shared.Pricing.Encoding
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Call
import GroupOptimization.GroupConstrainedIP.RegularRows
import TrimodularIP.Main
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Descent

/-! # A fixed-size infeasibility certificate with a bounded replay checker

The source uses a transcript of a deterministic algorithm. Since the whole
program is available to the checker, rerunning it on the original data also
suffices. The certificate here is exactly the infeasible output of Paper II.
-/

namespace GroupOptimization.DeltaModularIP.Shared

open IP Matrix Polyhedra GroupConstrainedIP GroupConstrainedIP.Certificates
open GroupSFM GroupSFM.Machine

namespace Replay

def tag {n : ℕ} : Answer n → Bool
  | .infeasible => false
  | _ => true

private def payload {n : ℕ} : Answer n → Value
  | .infeasible => .bit false
  | .optimal x => .pair (.bit false) (.integerVector x)
  | .unbounded x d => .pair (.bit true) (.pair (.integerVector x) (.integerVector d))

private theorem answer_eq {n : ℕ} (a : Answer n) :
    Value.ipAnswer a = .pair (.bit (tag a)) (payload a) := by
  cases a <;> rfl

theorem accepted_iff (b : Bool × Bool) {I : Instance} {a : Answer I.n} (h : I.Correct a) :
    (!(tag a || (b.1 || b.2))) = true ↔
      b = (false,false) ∧ ∀ x : Vec ℤ I.n, ¬ I.A *ᵥ x ≤ I.b := by
  have hf : tag a = false ↔ ∀ x : Vec ℤ I.n, ¬ I.A *ᵥ x ≤ I.b := by
    rw [show (tag a = false) ↔ a = .infeasible from by cases a <;> simp [tag],
      h.infeasible_iff,not_exists]
  rcases b with ⟨_|_,_|_⟩ <;> simp [hf]

variable {Ω : Type} {N : Ω → ℕ} {P : Ω → ℕ → Prop} {q : ICode} {I : Ω → Instance}
  {b : Ω → Bool × Bool} {a : ∀ i, Answer (I i).n}

private theorem run_or {p : ICode} {src : Ω → Value} {x y : Ω → Bool}
    (h : Seed.Integral.Runs N P src p (fun i ↦ .pair (.bit (x i)) (.bit (y i)))) :
    Seed.Integral.Runs N P src (p.comp (.rational (.prim .or))) (fun i ↦ .bit (x i || y i)) :=
  h.comp (h.out.prim .or .or (fun _ ↦ rfl) (fun _ ↦ rfl))

private theorem run_replay
    (fit : Seed.Integral.Fits N P (fun i ↦ .pair (I i).input (certificate (b i))))
    (run : Seed.Integral.Runs N P (fun i ↦ (I i).input) q (fun i ↦ .ipAnswer (a i))) :
    Seed.Integral.Runs N P (fun i ↦ .pair (I i).input (certificate (b i))) (replayCode q)
      (fun i ↦ .bit (!(tag (a i) || ((b i).1 || (b i).2)))) := by
  simp only [answer_eq] at run
  have r := fit.first.comp run
  have z := run_or ((r.comp r.out.first).pair (run_or fit.second))
  exact z.comp (z.out.prim .not .not (fun _ ↦ rfl) (fun _ ↦ rfl))

end Replay

/-- The checker runs the chosen program once. Its complexity includes all
operations on the original data and both certificate bits. -/
theorem SolvableAt.replayable {Δ : ℕ} (h : SolvableAt Δ) : ReplayableAt Δ := by
  obtain ⟨q,d,e,solve⟩ := h
  let Ω := {I : Instance // I.Promised Δ} × (Bool × Bool)
  let I := fun i : Ω ↦ i.1.val
  let N := fun i : Ω ↦ (I i).m + (I i).n
  let src := fun i : Ω ↦ Value.pair (I i).input (certificate i.2)
  let P := fun (i : Ω) (B : ℕ) ↦ (src i).width ≤ B
  have fit : Seed.Integral.Fits N P src :=
    ⟨((Program.inputWords.pull I).add (.const 3)).add (.const 1),
      Small.budget (fun _ _ h ↦ h)⟩
  choose t out exec _ ht hb a enc ok using fun i : Ω ↦ solve (I i) i.1.property
  have run : Seed.Integral.Runs N P (fun i ↦ (I i).input) q (fun i ↦ .ipAnswer (a i)) := by
    refine ⟨t,fun i ↦ Eq.mp (congrArg (IExec q (I i).input (t i)) (enc i)) (exec i),?_,?_⟩
    · exact ((Small.base.add (.const 2)).pow d).mono fun i ↦ by simpa using ht i
    exact (((Small.base.add fit.first.out.2).add (.const 2)).pow e).mono
      fun i ↦ by simpa using hb i
  obtain ⟨s,check,st,e',sb⟩ := Replay.run_replay (I := I) (b := Prod.snd) (a := a) fit run
  obtain ⟨d',sd⟩ := st.bound
  refine ⟨q,d,e,d',e',fun J hJ ↦ ⟨solve J hJ,fun b ↦ ?_⟩⟩
  let i : Ω := (⟨J,hJ⟩,b)
  refine ⟨s i,_,check i,(Seed.Integral.noCalls (check i)).1,?_,?_,
    _,rfl,Replay.accepted_iff b (ok i)⟩
  · rw [one_mul]
    exact sd i
  rw [one_mul]
  exact sb i _ le_rfl

/-- Adding the replay obligation does not change the solvability claim. -/
theorem replayableAt_iff {Δ : ℕ} : ReplayableAt Δ ↔ SolvableAt Δ := by
  refine ⟨?_,SolvableAt.replayable⟩
  rintro ⟨q,d,e,_,_,h⟩
  exact ⟨q,d,e,fun I hi ↦ (h I hi).1⟩

end GroupOptimization.DeltaModularIP.Shared

/-! # The bounded-rank deletion case for every fixed Δ

Paper II, Theorem 1.5, supplies the optimization program and the recognition
step. The integer input contains no group data, basis or deletion witness.
-/


/-! # Unconditional subclasses of fixed-Δ integer programming -/


/-! # The verified Δ ≤ 3 instances of the fixed-bound problem -/

namespace GroupOptimization.DeltaModularIP.Shared

open IP

/-- The previously verified algorithm meets the new contract after converting
the integer objective. Both polynomial bounds include this conversion. -/
theorem solvableAt_three : SolvableAt 3 :=
  Program.of_rational (P := fun I ↦ I.Promised 3)
    (Q := fun I ↦ RankMinors I.A 3) TrimodularIP.trimodular
    (fun _ h ↦ h.1) (fun _ h ↦ h.rankMinors)

/-- Includes the unimodular, bimodular and trimodular cases. -/
theorem solvableAt_of_le_three {Δ : ℕ} (hΔ : Δ ≤ 3) : SolvableAt Δ :=
  solvableAt_three.of_le hΔ

/-- It suffices to treat the bounds strictly larger than three. -/
theorem solvableForAllBounds_iff_from_four :
    SolvableForAllBounds ↔ ∀ Δ : ℕ, 4 ≤ Δ → SolvableAt Δ := by
  refine ⟨fun h Δ hΔ ↦ h Δ (by omega),fun h Δ _ ↦ ?_⟩
  rcases Nat.lt_or_ge Δ 4 with hlt|hge
  · exact solvableAt_of_le_three (by omega)
  exact h Δ hge

end GroupOptimization.DeltaModularIP.Shared

/-! # Assembly of the publicly stated reductions and special cases -/

namespace GroupOptimization.DeltaModularIP.Shared

theorem replayEquivalence :
    open IP GroupSFM.Machine in
    ∀ Δ, ReplayableAt Δ ↔ SolvableAt Δ := fun _ ↦ replayableAt_iff

/-- A weaker sufficient condition. For each remaining cap it suffices to
solve a single pricing promise that covers the kernels at that cap. -/
theorem restrictedRoute :
    open IP GroupSFM.Machine in
    (∀ D : ℕ, 4 ≤ D → ∃ a : ℕ, (∀ I : Instance, I.Promised D → d₂ I.kernel ≤ a) ∧
      Pricing.BinarySolverAt D D a) → SolvableForAllBounds := by
  intro h
  apply solvableForAllBounds_iff_from_four.mpr
  intro D hD
  obtain ⟨a, bound, solve⟩ := h D hD
  exact (Pricing.promised (by omega) solve).solve bound

end GroupOptimization.DeltaModularIP.Shared

/-! # Sufficient conditions for the original integer program

For each cap above three, the comparison finder and the splitting
bound need only refer to the same fixed distance and gain parameters.
The single-gain route uses the guided solver directly.
-/


/-! # Carrying a supplied comparison through a binary row window -/


/-! # From rational, arbitrary-rank instances to full-column integer instances

Adapt the program composition in `TrimodularIP.Reduction.Lineality` to Paper II,
Lemma H.1 at Δ. The reduced problem has independent columns and a rational
minimization objective. Negating its cleared cost lets us call the integral
maximizer. The recovery program still receives the original fractions, saved
memory and answer, including any improving direction.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared

open Matrix Polyhedra IP GroupConstrainedIP GroupConstrainedIP.Certificates
open GroupSFM GroupSFM.Machine TrimodularIP.Program TrimodularIP.Lineality
open scoped Classical

namespace Program

/-- Exact scaling for every integral vector, including a candidate ray. -/
theorem cleared_value {n : ℕ} (c : Fractions n) (x : Vec ℤ n) :
    ((clearVec c ⬝ᵥ x : ℤ) : ℚ) = (factor c : ℚ) * evaluate c.val x := by
  have h : evaluate c.val x = c.val ⬝ᵥ intVec ℚ x := by
    simp [evaluate,dotProduct,intVec,mul_comm]
  rw [h,← smul_eq_mul,← smul_dotProduct,← cleared]
  simp [dotProduct,intVec]

/-- Maximization of the negative cleared cost implements Paper II's
minimization convention, with the same answer in all three cases. -/
theorem cleared_min {m n : ℕ} (A : Mat ℤ m n) (b : Vec ℤ m) (c : Fractions n)
    (a : Answer n) :
    (Instance.mk m n A b (-clearVec c)).Correct a ↔
      Outcome (fun x ↦ A *ᵥ x ≤ b) (fun d ↦ A *ᵥ d ≤ 0) (evaluate c.val) a := by
  have le (x y : Vec ℤ n) :
      clearVec c ⬝ᵥ x ≤ clearVec c ⬝ᵥ y ↔ evaluate c.val x ≤ evaluate c.val y := by
    rw [← Int.cast_le (R := ℚ),cleared_value,cleared_value,mul_le_mul_iff_right₀ (posQ c)]
  have lt (d : Vec ℤ n) : clearVec c ⬝ᵥ d < 0 ↔ evaluate c.val d < 0 := by
    rw [← Int.cast_lt (R := ℚ),Int.cast_zero,cleared_value]
    simp only [← not_le,mul_nonneg_iff_of_pos_left (posQ c)]
  cases a <;> simp only [Instance.Correct,Outcome,neg_dotProduct,neg_le_neg_iff,neg_pos,le,lt]

variable {Δ : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → TrimodularIP.Instance}

/-- Build the upper-only intervals used by Lemma H.1. -/
private theorem upperIntervals {m : Ω → ℕ} {b : ∀ i, Vec ℤ (m i)}
    (u : Act E (fun _ ↦ Seed.seed true)) (hb : Act E (fun i ↦ .integerVector (b i))) :
    Act E (fun i ↦ .pair (.ends (fun _ : Fin (m i) ↦ none)) (.ends (some ∘ b i))) := by
  refine mapAct u hb fun _ h ↦ ?_
  refine Run.both (h.len.vec fun D _ _ ↦ ?_) (h.len.vec fun D l hj ↦ ?_)
  · exact ((Run.no D).both (Run.zeroQ D)).congr fun _ ↦ by simp [Value.endpoint]
  exact (Run.yes D).both ((h.pull l).entry hj)

/-- Use the unit from the original fractions throughout. The reduced rank
may be zero even when the original objective is nonempty. -/
private theorem rationalNonempty (hΔ : 1 ≤ Δ) (solve : SolvableAt Δ)
    (arg : Act E (fun i ↦ (I i).input)) (hn : ∀ i, 0 < (I i).n)
    (hm : ∀ i, RankMinors (I i).A Δ) :
    Computes E fun i out ↦ ∃ a, out = .ipAnswer a ∧ (I i).Correct a := by
  let A := fun i ↦ (I i).A
  let b := fun i ↦ (I i).b
  let s := fun i ↦ (overQ (A i)).rank
  let L := fun i ↦ unit (I i).n
  let c := fun i ↦ reverseCost (I i).c
  let l := fun i (_ : Fin (I i).m) ↦ (none : Option ℤ)
  let r := fun i ↦ some ∘ b i
  have u := seedOfFractions (w := fun i ↦ (I i).c) arg.snd.snd hn
  have n := arg.snd.snd.fst.len
  have m := indexBound arg.fst.len
  have dim := m.add (indexBound n)
  obtain ⟨q,d,e,run⟩ := removingLineality.1 Δ hΔ
  obtain ⟨out,hout,ok⟩ := subroutine (n.pair arg.fst) dim fun i ↦ run _ _ (A i) (hm i)
  choose P Q info using ok
  have hf := actCongr hout fun i ↦ (info i).1
  have data := labelled_input (I := I) arg hn
  have ends := upperIntervals (b := b) u arg.snd.fst
  have input : Act E (fun i ↦ factorInput (L i) (c i) (A i) (l i) (r i) (P i) (Q i)) :=
    (data.fst.pair (arg.fst.pair (ends.fst.pair (ends.snd.pair data.snd.snd.snd)))).pair hf.snd
  have size := (dim.add (indexBound hf.fst)).add (.const 1)
  obtain ⟨pre,post,program⟩ := removingLineality.2
  obtain ⟨d,e,run⟩ := program Unit
  obtain ⟨out,hout,ok⟩ := subroutine input size fun i ↦
    run _ _ _ (A i) (P i) (Q i) (L i) (c i) (l i) (r i) (.refl Unit) rfl
      (info i).2.1 (info i).2.2.1.symm
  unfold LinealityReduction at ok
  choose H w ray saved hq _ _ lift using ok
  have red := actCongr hout fun i ↦ (lift i).1
  have hw : Act E (fun i ↦ .integerVector (-clearVec (w i))) :=
    mapAct u red.snd.snd.snd.snd.snd fun _ h ↦ negProgram (clearProgram h)
  let J := fun i ↦ Instance.mk (I i).m (s i) (A i * P i) (b i) (-clearVec (w i))
  have prom (i) : (J i).Promised Δ :=
    Instance.promised_iff_rankMinors.mpr ⟨(info i).2.2.2.2.1,(info i).2.2.2.1⟩
  have req : Act E (fun i ↦ (J i).input) := red.snd.snd.fst.pair (arg.snd.fst.pair hw)
  obtain ⟨q,d,e,call⟩ := solve
  obtain ⟨reply,hreply,hvalid⟩ := subroutine req (m.add (indexBound hf.fst)) fun i ↦
    call (J i) (prom i)
  choose a heq valid using hvalid
  have ans (i) : RowAnswer (H i) (w i) (A i * P i) (l i) (r i) (a i) := by
    rw [row (H i) (quotient (hq i))]
    exact (cleared_min _ _ (w i) _).mp (valid i)
  have recovery := input.pair (red.fst.pair (actCongr hreply heq))
  obtain ⟨z,hz,ok⟩ := subroutine recovery (wordBound recovery) fun i ↦
    (lift i).2 (a i) (ans i)
  refine ⟨z,hz,fun i ↦ ?_⟩
  obtain ⟨result,eq,hres,_⟩ := ok i
  rw [row (L i) (inferInstanceAs (Subsingleton Unit))] at hres
  exact ⟨result,eq,(correct_reverse _ _).mp hres⟩

end Program

theorem SolvableAt.rational {Δ : ℕ} (solve : SolvableAt Δ) (hΔ : 1 ≤ Δ) :
    RationalAt Δ := by
  let Ω := {J : TrimodularIP.Instance // RankMinors J.A Δ}
  let I : Ω → TrimodularIP.Instance := Subtype.val
  let N := fun i ↦ (I i).m + (I i).n
  let src := fun i ↦ (I i).input
  have words : Time N (fun i ↦ (src i).words) := TrimodularIP.Program.inputWords.pull I
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  let valid := fun i out ↦ ∃ a, out = Value.ipAnswer a ∧ (I i).Correct a
  have code : Computes E valid := by
    refine branchAct arg.snd.snd.fst.len.empty ?_ ?_
    · exact Program.empty_max (I := fun i : {i // (I i).n = 0} ↦ I i.val)
        (actOn arg (fun i ↦ (I i).n = 0)) (fun i ↦ i.2)
    exact Program.rationalNonempty (I := fun i : {i // (I i).n ≠ 0} ↦ I i.val) hΔ solve
      (actOn arg (fun i ↦ (I i).n ≠ 0)) (fun i ↦ Nat.pos_of_ne_zero i.2) (fun i ↦ i.val.2)
  obtain ⟨out,hout,ok⟩ := code
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := words) (accept := valid) hout ok
  exact ⟨q,d,e,fun J h ↦ run ⟨J,h⟩⟩

end GroupOptimization.DeltaModularIP.Shared

end
