import GeneralDeltaChallenges.Rational
import GeneralDeltaIP.Contract.Promise
import GeneralDeltaIP.Reuse.RegularAdapter
import TrimodularIP.Reduction.Lineality
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Call

/-! # From rational, arbitrary-rank instances to full-column integer instances

Adapt the program composition in `TrimodularIP.Reduction.Lineality` to Paper II,
Lemma H.1 at Δ. The reduced problem has independent columns and a rational
minimization objective. Negating its cleared cost lets us call the integral
maximizer. The recovery program still receives the original fractions, saved
memory and answer, including any improving direction.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP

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

theorem rationalEquivalence : RationalEquivalence := by
  intro Δ hΔ
  exact ⟨fun h ↦ h.rational hΔ,fun h ↦
    Program.of_rational (P := fun I ↦ I.Promised Δ) (Q := fun I ↦ RankMinors I.A Δ)
      h (fun _ hp ↦ hp.1) (fun _ hp ↦ hp.rankMinors)⟩

end GroupOptimization.GeneralDeltaIP
