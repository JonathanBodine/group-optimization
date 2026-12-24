import TrimodularIP.Timing.Cost
import GroupOptimization.GroupConstrainedIP.Programs.EquationPrograms
import GroupOptimization.GroupConstrainedIP.Programs.SignedRows
import GroupOptimization.Affine.Fraction

/-!
A binary TU optimization with fixed entries as a trial for Paper II, Corollary 5.4.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Label

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} (P : Label (Fin m) n) (c : Fractions m)

open EquationProgram.labels

variable (K : ℕ) [NeZero K]

def tags : Labelling.{0} n :=
  ⟨K,ZMod K,inferInstance,cyclicOrder K,
    fun j ↦ (P.H j : ZMod K),(P.target : ZMod K)⟩

theorem tags_iff (hK : P.modulus = (K : ℤ)) (y : Vec ℤ n) :
    evaluate (P.tags K).γ y = (P.tags K).r ↔
      P.H ⬝ᵥ y ≡ P.target [ZMOD P.modulus] := by
  change (∑ j, y j • (P.H j : ZMod K)) = (P.target : ZMod K) ↔ _
  rw [hK,← ZMod.intCast_eq_intCast_iff]
  simp [dotProduct,zsmul_eq_mul,mul_comm]

def bottom (m : ℕ) : Vec (Option ℤ) m := fun _ ↦ some 0

def topRow : Vec (Option ℤ) m := fun i ↦ some (if i ∈ P.fixed then 0 else 1)

def doubled : Mat ℤ (m+m) n := Matrix.of
  (SignedRows.signed (bottom m) P.topRow (fun i ↦ P.D i))

def trial : InequalityIP.Trial :=
  ⟨⟨m+m,n,P.tags K,⟨P.doubled,SignedRows.rhs (bottom m) P.topRow,
    fun _ ↦ none,fun _ ↦ none⟩, Short.integers (P.objective c)⟩,fun _ ↦ false⟩

theorem trial_tu (ht : TotallyUnimodular P.D) :
    TotallyUnimodular (P.trial c K).problem.A := by
  have hb : AllMinors P.doubled 1 :=
    SignedRows.copy (Affine.tu_all ht) (SignedRows.copies (bottom m) P.topRow P.D)
  intro k f g _ _
  rw [sign_iff_abs_le,← Int.natCast_natAbs]
  exact_mod_cast hb k f g

theorem trial_feasible (hK : P.modulus = (K : ℤ)) (y : Vec ℤ n) :
    (P.trial c K).problem.Feasible y ↔ P.Feasible y := by
  have hs : P.doubled *ᵥ y ≤ SignedRows.rhs (bottom m) P.topRow ↔
      (∀ i, (P.D *ᵥ y) i ≤ if i ∈ P.fixed then 0 else 1) ∧ 0 ≤ P.D *ᵥ y := by
    simp only [Pi.le_def,Fin.forall_fin_add,mulVec,doubled,bottom,topRow,SignedRows.signed,
      SignedRows.rhs,of_apply,Fin.append_left,Fin.append_right,Option.isSome_some,
      Option.getD_some,ite_true,neg_dotProduct,neg_zero,neg_nonpos,Pi.zero_apply]
  constructor
  · intro h
    obtain ⟨hi,lo⟩ := hs.mp h.1
    refine ⟨lo,fun i ↦ (hi i).trans (by split <;> norm_num),?_,
      (P.tags_iff K hK y).mp h.2.2.2⟩
    intro i hi'
    exact le_antisymm (by simpa [hi'] using hi i) (lo i)
  · intro h
    refine ⟨hs.mpr ⟨?_,h.lower⟩,?_,?_,(P.tags_iff K hK y).mpr h.residue⟩
    · intro i
      split
      · exact (h.vanish i ‹_›).le
      exact h.upper i
    · exact fun _ hf ↦ False.elim (Bool.false_ne_true hf)
    · simp [trial,InequalityIP.Trial.problem,Within]

theorem trial_cost (x : Vec ℤ n) :
    evaluate (P.trial c K).problem.c x = (↑(P.objective c ⬝ᵥ x) : ℚ) := by
  change evaluate (Short.integers (P.objective c)).val x = _
  simp [evaluate,Short.integers,Fractions.val,dotProduct,zsmul_eq_mul,mul_comm]

theorem trial_no_descent (x : Vec ℤ n) (hd : (P.trial c K).problem.Direction x) :
    evaluate (P.trial c K).problem.c x = 0 := by
  have ha : P.doubled *ᵥ x ≤ 0 := hd.1
  simp only [Pi.le_def,Fin.forall_fin_add,mulVec,doubled,bottom,topRow,SignedRows.signed,
    of_apply,Fin.append_left,Fin.append_right,Option.isSome_some,ite_true,
    neg_dotProduct,neg_nonpos,Pi.zero_apply] at ha
  have hz : P.D *ᵥ x = 0 := funext fun i ↦ le_antisymm (ha.1 i) (ha.2 i)
  rw [trial_cost,objective,← dotProduct_mulVec,hz,dotProduct_zero,Int.cast_zero]

def asIP : Option (Vec ℤ n) → IP.Answer n
  | none => .infeasible
  | some y => .optimal y

theorem trial_correct (hK : P.modulus = (K : ℤ)) {a : IP.Answer n}
    (ha : (P.trial c K).problem.Correct a) :
    ∃ r, a = asIP r ∧ P.Answer (prices c) r := by
  cases a with
  | infeasible =>
    exact ⟨none,rfl,fun y hy ↦ ha y ((P.trial_feasible c K hK y).mpr hy)⟩
  | optimal y =>
    have hy := (P.trial_feasible c K hK y).mp ha.1
    refine ⟨some y,rfl,hy,fun z hz ↦ P.lex_real c hy hz ?_⟩
    have h := ha.2 z ((P.trial_feasible c K hK z).mpr hz)
    rw [trial_cost,trial_cost] at h
    exact_mod_cast h
  | unbounded y d =>
    exact absurd (P.trial_no_descent c K d ha.2.1) ha.2.2.ne

end GroupOptimization.TrimodularIP.Label
