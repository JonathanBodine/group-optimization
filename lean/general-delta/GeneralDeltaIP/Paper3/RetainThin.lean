import GeneralDeltaIP.PruneGrid.Results
import GeneralDeltaIP.Paper3.CliqueCenter

/-!
# Iterating the thin-minor lemma for finitely many words
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Retain

open Binary Relations Block Function Replication GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E I J L M : Type} {W P S T : Set E} {U : Space E} {V : Space I}
    {g : L → E}

open Prune

variable {F : ℕ → Type} [∀ n, Fintype (F n)] {R : ∀ n, Space (F n)}

def ThinFamily (U : Space E) (V : Space I) (d : ℕ) :=
  ∀ {X : Type} [Fintype X] (Y : Space X) (A : Set X),
    HasMinor (project Y A) U → ∀ (z : Finset (Bits X)), z.card ≤ d →
      ∃ T ⊆ A, (∀ x ∈ z, ∃ y ∈ Y, Set.EqOn y x T) ∧ HasMinor (project Y T) V

theorem iterate (thin : ∀ m, ∃ n, Thin (R n) (R m)) (d m : ℕ) :
    ∃ n, ThinFamily (R n) (R m) d := by
  induction d with
  | zero =>
    refine ⟨m,?_⟩
    intro X _ Y A h z card
    have : z = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨A,Set.Subset.rfl,by simp [this],h⟩
  | succ d ih =>
    obtain ⟨k,prev⟩ := ih
    obtain ⟨n,one⟩ := thin k
    refine ⟨n,?_⟩
    intro X _ Y A h z card
    rcases z.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · exact prev Y A (h.trans one.minor) ∅ (by simp)
    obtain ⟨B,ba,⟨b,hb,matchb⟩,step⟩ := thinInside Y _ _ A h one a
    have bound : (z.erase a).card ≤ d := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨T,tb,correct,done⟩ := prev Y B step _ bound
    refine ⟨T,tb.trans ba,?_,done⟩
    intro x hx
    by_cases eq : x = a
    · exact ⟨b,hb,eq.symm ▸ matchb.mono tb⟩
    exact correct x (Finset.mem_erase.mpr ⟨eq,hx⟩)

end Retain

end GroupOptimization.GeneralDeltaIP.Paper.S3
