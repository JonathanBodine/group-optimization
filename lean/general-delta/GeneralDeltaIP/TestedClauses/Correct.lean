import GeneralDeltaChallenges.TestedClauses
import GeneralDeltaIP.ClausePricing.Correct
import GeneralDeltaIP.PolynomialStable.Results

/-! # Transporting a test through the stable set encoding -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause.Tested

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine
open private lift_set from GeneralDeltaIP.ClausePricing.Correct

variable {n : ℕ} (C : System (Fin n)) (L : Finset (Fin n) → Prop) (w : Fin n → ℤ)

def decode (S : Finset (Fin (points n).n)) : Finset (Fin n) :=
  bits (read (pushSet (points n) S))

theorem unary : PolyHit.UnaryMap (decode (n := n)) := by
  intro i
  obtain ⟨j,hj⟩ := (points n).e.surjective (Sum.inl i)
  refine ⟨{j}, by simp, fun X Y h => ?_⟩
  simp [decode, bits, read, ← hj, in_pushSet, h j (mem_singleton_self j)]

theorem degree {L : Finset (Fin n) → Prop} {g d : ℕ} (h : Polynomial.Checkable g d L) :
    Polynomial.Checkable g d (fun X => L (decode X)) := by
  obtain ⟨l,t,sz,deg,law⟩ := h
  exact .test _ t sz (PolyHit.substitution deg unary) fun _ => law _

theorem goodSet (S : Finset (Fin (points n).n)) :
    Polynomial.accepts (numbered C) (domain C) (fun X => L (decode X)) S ↔
      let Y := pushSet (points n) S
      Y ⊆ active C ∧ Independent (graph C) Y ∧ L (bits (read Y)) := by
  have sub : S ⊆ domain C ↔ pushSet (points n) S ⊆ active C := by
    constructor
    · intro inc x hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact mem_indexSet.mp (inc hj)
    exact fun h _ hi ↦ mem_indexSet.mpr (h (in_pushSet.mpr hi))
  simp only [Polynomial.accepts, sub, pushIndependent]
  rfl

theorem correct {a : Reply (Fin (points n).n)}
    (opt : Polynomial.optimal (numbered C) (domain C) (fun X => L (decode X)) (prices w) a) :
    answer C w L (recover a) := by
  let Y := pushSet (points n) a.chosen
  have eq : (fun i ↦ decide (i ∈ (recover a).chosen)) = read Y := by
    funext i
    simp [recover,Y]
  unfold answer
  rw [eq]
  constructor
  · rintro ⟨ok,full⟩
    obtain ⟨inc,ind,sum⟩ := (goodSet C L _).mp (opt.1 ok)
    obtain ⟨_,all,_⟩ := bonus C w w _ ind
    refine ⟨(equivalence C _).mpr ?_,sum⟩
    rw [← all full]
    exact ⟨inc,ind⟩
  intro b fit hb
  have slot := (equivalence C b).mp fit
  have test : Polynomial.accepts (numbered C) (domain C) (fun X => L (decode X)) (indexSet (points n) (select b)) := by
    rw [goodSet]
    simp only [lift_set]
    refine ⟨slot.1,slot.2,?_⟩
    simpa [decode, lift_set,read_select] using hb
  obtain ⟨ok,le⟩ := opt.2 _ test
  have ind := ((goodSet C L _).mp (opt.1 ok)).2.1
  have cost : ∑ x ∈ select b, reward w x ≤ ∑ x ∈ Y, reward w x := by
    have h := pushSum (L := points n) (reward w) (indexSet (points n) (select b))
    rw [lift_set] at h
    rw [h, show Y = pushSet (points n) a.chosen from rfl, pushSum]
    exact le
  obtain ⟨full,better⟩ := (bonus C w w _ ind).2.2 b cost
  exact ⟨⟨ok,full⟩,better⟩

end GroupOptimization.GeneralDeltaIP.Stable.Clause.Tested
