import GeneralDeltaChallenges.RegularPricing
import GeneralDeltaIP.FactorTable.Results
import GeneralDeltaIP.Threshold.Results

/-! # Generating the interpolation modulus

Only the bounded group order and the number of gains select the
index constant. No presentation of the group is hardwired.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM.Machine TrimodularIP.Margin

def Task.tune (J : Task) (B d : ℕ) : Task :=
  { J with S := modulus J.r J.L.m B d }

variable {R M g B d : ℕ} {J : Task}

theorem Task.order_eq (J : Task) : Fintype.card J.L.G = J.L.m :=
  (Fintype.card_congr J.L.e.symm).trans (Fintype.card_fin _)

theorem RegularData.tuned_pos (_h : RegularData R M g B d J) (hB : 0 < B) :
    0 < (J.tune B d).S := by
  have ha : 0 < J.L.m := (J.order_eq ▸ Fintype.card_pos (α := J.L.G))
  exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (period_pos ha hB d)

theorem RegularData.tuned_le (h : RegularData R M g B d J) :
    (J.tune B d).S ≤ modulus R g B d := by
  have hk := Nat.mul_le_mul_right B h.order
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.succ_le_succ h.rank))
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hk
      (Nat.factorial_le hk))) (Nat.factorial_le h.order))

theorem RegularData.tuned_good (h : RegularData R M g B d J) (hB : 0 < B) (hd : 0 < d) :
    (J.tune B d).Good R M := by
  refine ⟨h.rank,h.entry,h.target,?_⟩
  change J.fiber.ThresholdAt (modulus J.r J.L.m B d)
  rw [← J.order_eq]
  rcases Nat.eq_zero_or_pos J.r with hr|hr
  · have aux {n m r : ℕ} {G : Type} [AddCommGroup G] (P : Fiber n m r G) (S : ℕ)
        (hr : r = 0) : P.ThresholdAt S := by
      subst r
      exact P.no_gains S
    exact aux _ _ hr
  exact threshold J.fiber B d hB hd hr h.split h.lattice

variable {Ω : Type} {K : Ω → Task} {src : Ω → Value}

theorem Task.tuneCode (R g B d : ℕ) (hr : ∀ i, (K i).r ≤ R) (hg : ∀ i, (K i).L.m ≤ g)
    (arg : Binary src (fun i ↦ (K i).data)) :
    Binary src (fun i ↦ ((K i).tune B d).data) := by
  have mod : Binary src (fun i ↦ .idx (modulus (K i).r (K i).L.m B d)) := by
    refine Binary.map arg.fst arg fun E h ↦ ?_
    let key := fun i ↦ ((⟨_,Nat.lt_succ_of_le (hr i)⟩,⟨_,Nat.lt_succ_of_le (hg i)⟩) :
      Fin (R+1) × Fin (g+1))
    refine Run.finiteBranch (key := key)
      (body := fun a _ ↦ .idx (modulus a.1.val a.2.val B d)) ?_ (fun a ↦ Run.const E _)
    intro a
    refine ((h.snd.fst.snd.len.eq (Run.const E a.1.val)).conj
      (h.snd.snd.snd.fst.fst.len.eq (Run.const E a.2.val))).iff fun i ↦ ?_
    constructor
    · exact fun h ↦ Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    · rintro rfl
      exact ⟨rfl,rfl⟩
  exact arg.fst.pair (arg.snd.fst.pair (mod.pair arg.snd.snd.snd))

end GroupOptimization.GeneralDeltaIP.Gain
