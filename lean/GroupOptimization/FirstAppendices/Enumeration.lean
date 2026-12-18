module

public import GroupOptimization.Minimization.Enumeration

/-!
# An obstruction to every branch of enumeration

A strictly better superset after any h exclusions prevents an
optimum S from being an ordinary minimizer on any relevant branch.
This concerns candidates, not discarded subroutine responses.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM

open GroupOptimization.Positive Finset

variable {V : Type*} [DecidableEq V] [Fintype V]
  {L : Finset (Finset V)} {f : Finset V → ℤ} {S : Finset V} {h : ℕ}

/-- A unique optimizer under the stated cardinality congruence. -/
def UniqueCongruent (L : Finset (Finset V)) (f : Finset V → ℤ)
    (S : Finset V) (r m : ℕ) : Prop :=
  S ∈ L ∧ S.card % m = r ∧
    ∀ X ∈ L, X.card % m = r → X ≠ S → f S < f X

def Misses (L : Finset (Finset V)) (f : Finset V → ℤ) (S : Finset V) (h : ℕ) : Prop :=
  (∀ P Q : Finset V, Q.card ≤ h → ¬ AttainsMinimum (pin L P Q) f S) ∧
  ∀ vs : List V, (∀ v, v ∈ vs) →
    (∃ call, CorrectCalls vs h L f call) ∧
    ∀ call, CorrectCalls vs h L f call → ∀ z, (S,z) ∉ candidates vs h call

theorem misses_of_better (hL : UnionInterClosed L) (hf : SubmodularOn L f)
    (better : ∀ Q : Finset V, Q.card ≤ h → Disjoint S Q →
      ∃ Y ∈ L, S ⊆ Y ∧ Disjoint Y Q ∧ f Y < f S) : Misses L f S h := by
  have no (P Q : Finset V) (hq : Q.card ≤ h) : ¬ AttainsMinimum (pin L P Q) f S := by
    rintro ⟨hs,hm⟩
    obtain ⟨_,hp,hd⟩ := mem_pin.mp hs
    obtain ⟨Y,hy,hs,hd,hl⟩ := better Q hq hd
    exact hl.not_ge (hm Y (mem_pin.mpr ⟨hy,hp.trans hs,hd⟩))
  refine ⟨no,fun vs all ↦ ⟨?_,?_⟩⟩
  · have reply (p : Pins V) : ∃ a, OptimalReply (pin L p.1 p.2) f a := by
      rcases (pin L p.1 p.2).eq_empty_or_nonempty with he|hn
      · exact ⟨none,he⟩
      obtain ⟨A,hA,hm⟩ := exists_min_image _ f hn
      exact ⟨some (A,f A),⟨hA,hm⟩,rfl⟩
    choose call hc using reply
    exact ⟨call,fun p _ ↦ hc p⟩
  · intro call hc z hz
    obtain ⟨p,hp,hs⟩ := List.mem_filterMap.mp hz
    have k := slot_correct all hL hf hc hp
    rw [hs,LeastAnswer] at k
    exact no p.1 p.2 (choices_card (List.mem_product.mp hp).2) k.1.1

end GroupOptimization.GroupSFM
