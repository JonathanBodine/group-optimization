import GeneralDeltaIP.Localization.Classes
import GeneralDeltaIP.Localization.Private

/-!
# Localization by the integral packing limit

When neither private side is quiet, each side has packing limit one
smaller. Pay for at most three new boundary coordinates in the induction.
Combine the two private estimates with the crossing estimate for each
possible nonzero trace.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Gain Localize

theorem localization_of_crossing (crossing : CrossingBound) : Localization := by
  intro d C k s b hd
  induction k generalizing s with
  | zero =>
    refine ⟨b, ?_⟩
    intro N n e D cuts _ single R B sealed size cap
    apply single R B sealed (by omega) cap
    exact fun _ _ ↦ Or.inl fun u work ↦
      quiet_of_zero cap u (extend_work inter_subset_left work)
  | succ k ih =>
    obtain ⟨a, bound⟩ := ih (s + 3)
    let c := d * ((s + 2) * (C + 1) + (k + 1) + 4 * a)
    refine ⟨max b (a + a + roots.card * c), ?_⟩
    intro N n e D cuts center single R B sealed size cap
    by_cases done : D.Single cuts R
    · exact weaken (P := D.Item R) (single R B sealed (by omega) cap done) (le_max_left _ _)
    unfold Arena.Single at done
    push Not at done
    obtain ⟨g, _, leftBusy, rightBusy⟩ := done
    have small : (boundary B g).card ≤ s + 3 :=
      (boundary_card B g).trans (Nat.add_le_add_right size 3)
    have descend (A : Finset (Fin n)) (side : A = g.L ∨ A = g.R)
        (lower : D.Cap (R ∩ A) k) : Packed (D.Item (R ∩ A)) a := by
      refine bound D cuts center ?_ _ _ (seal_side sealed g A side) small lower
      intro U Z sealU sizeU capU quiet
      refine single U Z sealU (by omega) ?_ quiet
      exact fun m f hf load ↦ (capU m f hf load).trans (Nat.le_succ _)
    have left : Packed (D.Item (R ∩ g.L)) a :=
      descend _ (Or.inl rfl) (private_capacity cap g.apart rightBusy)
    have right : Packed (D.Item (R ∩ g.R)) a :=
      descend _ (Or.inr rfl) (private_capacity cap g.apart.symm leftBusy)
    refine weaken (P := D.Item R) (packed_split (c := c) g left right ?_) (le_max_right _ _)
    intro t root
    apply weaken (P := D.Through R g.σ t)
      (crossing D R B hd center sealed cap g t root left right)
    unfold c
    gcongr

end GroupOptimization.GeneralDeltaIP.Packing
