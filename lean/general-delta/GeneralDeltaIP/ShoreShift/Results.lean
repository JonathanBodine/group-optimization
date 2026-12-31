import GeneralDeltaChallenges.ShoreShift
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Cost.Cut
import GeneralDeltaIP.TraceLocal.Relabel

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Binary DisplayTree GroupSFM.Machine
open scoped Classical

private theorem shiftLeaf (t h n : ℕ) (L : Rational n) (y : Value)
    (hL : leaf (nearby t (t+5)) n L y) :
    ∃ R, products (signed (qBound t)) h n R y ∧ codimSum L R ≤ shift t h := by
  have includeLeaf (R : Rational n) (a : leaf (signed (qBound t)) n R y) :
      products (signed (qBound t)) h n R y := by
    cases h
    · exact a
    exact .inl a
  rcases hL with empty | ⟨v,⟨p,X,z,dist,supply,eq⟩,hy⟩
  · exact ⟨L,includeLeaf L (.inl empty),by simp⟩
  have rev : polar p (polar p X) = X := by cases p <;> simp [polar]
  have bound : distance L (polar p X) ≤ radius t (t+5) := by
    cases p
    · exact dist
    simpa [polar] using (show distance (dual (dual L)) (dual X) ≤ radius t (t+5) by
      rw [distance_dual]; exact dist)
  refine ⟨polar p X,includeLeaf _ (.inr ⟨v,⟨p,z,?_,eq⟩,hy⟩),
    (codimSum_le_twice_distance _ _).trans ((Nat.mul_le_mul_left 2 bound).trans ?_)⟩
  · rw [rev]
    exact supply
  exact Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^h)

theorem shiftBound : Shift := by
  intro t h
  induction h with
  | zero => exact fun n L y ↦ shiftLeaf t 0 n L y
  | succ h ih =>
    intro n L y ok
    rcases ok with single | ⟨X,V,Y,l,r,rfl,hl,hr,rfl⟩
    · exact shiftLeaf t _ _ _ _ single
    obtain ⟨V',left,cl⟩ := ih _ V l hl
    obtain ⟨Y',right,cr⟩ := ih _ Y r hr
    refine ⟨assemble X V' Y',.inr ⟨X,V',Y',l,r,rfl,left,right,rfl⟩,?_⟩
    rw [assemble,assemble,codimSum_cutSum]
    refine (Nat.add_le_add
      ((codimSum_equiv (X.orderIsoOfFin rfl).toEquiv.symm V V').le.trans cl)
      ((codimSum_equiv (outside X).symm Y Y').le.trans cr)).trans ?_
    unfold shift
    rw [pow_succ,mul_two,add_mul]

end GroupOptimization.GeneralDeltaIP.Shore
