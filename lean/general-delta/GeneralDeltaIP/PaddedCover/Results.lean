import GeneralDeltaIP.PaddedCover.Removal
import GeneralDeltaIP.BalancedSheets.Results

/-!
# A padded cover from the packing bound

Each stable bad deletion reduces the packing budget by one and
costs at most fourteen coherent sets. A balanced remainder uses
just two sets. The forbidden short length depends only on the
padding radius.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

namespace Mirror

variable {V : Type} {G : Mirror V} {S : Finset V} {q r : ℕ}

theorem padded_bound (hs : G.Stable S) (pack : G.Pack S q)
    (long : ¬ G.Short S (8*r+10)) : G.Padded S r (2+14*q) := by
  classical
  induction q generalizing S with
  | zero => simpa using padded_of_balanced hs (pack.zero hs) r
  | succ q ih =>
    by_cases bad : G.Bad S
    · obtain ⟨b, D, C, sub, stable, witness, size, cover, short⟩ := removal hs bad long
      have rest := ih (hs.sdiff stable) (pack.sdiff sub stable witness)
        (fun h ↦ long (h.mono Finset.sdiff_subset le_rfl))
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact rest.extend hs short size cover
    obtain ⟨A, size, good, cover⟩ := padded_of_balanced hs bad r
    exact ⟨A, size.trans (Nat.le_add_right _ _), good, cover⟩

end Mirror

theorem paddedCover : PaddedCover :=
  fun q ↦ ⟨2+14*q, fun r ↦ ⟨8*r+10, fun _ _ hs pack long ↦ Mirror.padded_bound hs pack long⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain
