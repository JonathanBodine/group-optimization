import TrimodularIP.Timing.Solve

/-!
The unrestricted variable objective of equation (tu-label).
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Label

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n K : ℕ} (P : Label (Fin m) n) (w : Fractions n)

/-- A cost on the original variables, as allowed in equation (tu-label). -/
def direct (K : ℕ) [NeZero K] : InequalityIP.Trial :=
  ⟨⟨m+m,n,P.tags K,⟨P.doubled,SignedRows.rhs (bottom m) P.topRow,
    fun _ ↦ none,fun _ ↦ none⟩,w⟩,fun _ ↦ false⟩

def directInput (K : ℕ) : Value :=
  .pair (.idx K) (.pair (.integerMatrix P.D) (.pair P.mask (.pair (.integerVector P.H)
    (.pair (.rat P.target) (.fractions w)))))

def recession (d : Vec ℤ n) : Prop :=
  P.D *ᵥ d = 0 ∧ P.H ⬝ᵥ d ≡ 0 [ZMOD P.modulus]

theorem direct_recession [NeZero K] (hm : P.modulus = (K : ℤ)) (d : Vec ℤ n) :
    (P.direct w K).problem.Direction d ↔ P.recession d := by
  have ht : evaluate (P.tags K).γ d = 0 ↔ P.H ⬝ᵥ d ≡ 0 [ZMOD P.modulus] := by
    change (∑ j, d j • (P.H j : ZMod K)) = 0 ↔ _
    rw [hm,← ZMod.intCast_eq_intCast_iff]
    simp [dotProduct,zsmul_eq_mul,mul_comm]
  have he : P.doubled *ᵥ d ≤ 0 ↔ P.D *ᵥ d = 0 := by
    simp only [Pi.le_def,Fin.forall_fin_add,mulVec,doubled,bottom,topRow,SignedRows.signed,
      of_apply,Fin.append_left,Fin.append_right,Option.isSome_some,ite_true,
      neg_dotProduct,neg_nonpos,Pi.zero_apply]
    change (P.D *ᵥ d ≤ 0 ∧ 0 ≤ P.D *ᵥ d) ↔ _
    exact le_antisymm_iff.symm
  constructor
  · intro h
    exact ⟨he.mp h.1,ht.mp h.2.2.2⟩
  rintro ⟨hd,hh⟩
  exact ⟨he.mpr hd,fun _ h ↦ False.elim (Bool.false_ne_true h),
    by simp [direct,InequalityIP.Trial.problem,Recedes],ht.mpr hh⟩

theorem direct_correct [NeZero K] (hm : P.modulus = (K : ℤ)) (a : IP.Answer n) :
    (P.direct w K).problem.Correct a ↔ Outcome P.Feasible P.recession (evaluate w.val) a := by
  have he : (P.direct w K).problem.Feasible = P.Feasible :=
    funext fun y ↦ propext (P.trial_feasible (Short.integers 0) K hm y)
  have hd : (P.direct w K).problem.Direction = P.recession :=
    funext fun y ↦ propext (P.direct_recession w hm y)
  unfold Inequalities.Correct
  rw [he,hd]
  rfl

end GroupOptimization.TrimodularIP.Label
