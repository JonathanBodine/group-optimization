import TrimodularIP.RecoveryCode.Prefix

/-! # A uniform storage bound during bit fixing -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {m n : ℕ} {X Y : UnitBox (Fin m) n} {x y w c : Vec ℤ n} {t : ℤ} {f : ℕ}

open RationalTape

theorem encoded_words (X : UnitBox (Fin m) n) (w : Vec ℤ n) :
    (X.encoded w).words = (m*(n+n+1)+m+1) + ((m+m+1) + ((m+m+1)+(n+n+1)+1)+1)+1 := by
  simp only [encoded,Value.integerMatrix,Value.words,Value.integerVector,Value.rats_words,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]

theorem signed_width (h : Signed X Y) (w : Vec ℤ n) :
    (Y.encoded w).width ≤ 2 * ((X.encoded w).width + 4) := by
  have hq : (Value.integerMatrix X.Q).width ≤ (X.encoded w).width := le_max_left ..
  have ha : (Value.integerVector X.a).width ≤ (X.encoded w).width :=
    (le_max_left ..).trans (le_max_right ..)
  have hw : (Value.integerVector w).width ≤ (X.encoded w).width :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine max_le (Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ ?_) (max_le (Finset.sup_le fun i _ ↦ ?_)
    (max_le (Finset.sup_le fun i _ ↦ Nat.zero_le _) (hw.trans (by omega))))
  · have hx : ratSize (X.Q i j : ℚ) ≤ (X.encoded w).width :=
      (Finset.le_sup (f := fun j ↦ ratSize (X.Q i j : ℚ)) (mem_univ j)).trans
        ((Finset.le_sup (f := fun i ↦ (Value.integerVector (X.Q i)).width) (mem_univ i)).trans hq)
    change ratSize (Y.Q i j : ℚ) ≤ _
    rcases h i with ⟨e,_⟩|⟨e,_⟩
    · rw [e]; omega
    rw [e,Pi.neg_apply,Int.cast_neg,ratSize_neg]; omega
  have hx := (Value.rats_entry (intVec ℚ X.a) i).trans ha
  change ratSize (X.a i : ℚ) ≤ _ at hx
  change ratSize (Y.a i : ℚ) ≤ _
  rcases h i with ⟨_,e⟩|⟨_,e⟩
  · rw [e]; omega
  rw [e,Int.cast_sub,Int.cast_one]
  refine (ratSize_sub _ _).trans ?_
  rw [ratSize_one]
  omega

theorem signed_size (h : Signed X Y) (w : Vec ℤ n) :
    size (Y.encoded w) ≤ size (X.encoded w) + 2 * (size (X.encoded w) + 4) := by
  have := signed_width h w
  unfold size
  rw [encoded_words,encoded_words]
  omega

end GroupOptimization.TrimodularIP.UnitBox.Recovery
