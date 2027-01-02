-- Trimmed from upstream commit 6b9cb9dd for this release.
module

import Mathlib.Data.List.GetD
public import GraphMinor.Compute.Algorithm101Defs

/-!
# Shifted Menger Wrapper, Compass CSR Builder, and Clockwise Corner Test for Algorithm (10.1)

This file implements and verifies the shifted Menger wrapper (`runMengerPathSystemProg`),
the compass CSR builder (`buildCompassCSRProg`), the clockwise corner test
(`checkClockwiseCornersProg`), and array helper gadgets for **Graph Minors XIII, Algorithm (10.1)**.
-/

@[expose] public section

namespace GraphMinor.Compute

open Set Function Graph SimpleGraph Classical
open GraphMinor GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM13

/-! ### Section 1: Shifted Menger Wrapper and Compass CSR Builder -/

theorem IsListAt.of_arrs_eq_shift {a_start a_end a_entries a_start' a_end' a_entries' : Arr}
    {u st en : ℕ} {l : List ℕ} {s s' : State}
    (h : IsListAt a_start a_end a_entries u st en l s)
    (hs : s'.arrs a_start' = s.arrs a_start)
    (he : s'.arrs a_end' = s.arrs a_end)
    (hent : s'.arrs a_entries' = s.arrs a_entries) :
    IsListAt a_start' a_end' a_entries' u st en l s' := by
  rcases h with ⟨hu_st, hu_en, hen_ent, hdiff, hst, hen, hle, helem⟩
  exact ⟨by simpa [hs] using hu_st, by simpa [he] using hu_en,
    by simpa [hent] using hen_ent, hdiff,
    by simpa [hs] using hst, by simpa [he] using hen,
    hle, fun k hk => by simpa [hent] using helem k hk⟩

theorem IsAdjList.of_arrs_eq_shift {n : ℕ} {G : SimpleGraph (Fin n)}
    {a_start a_end a_entries a_start' a_end' a_entries' : Arr}
    {lists : Fin n → List ℕ} {s s' : State}
    (h : IsAdjList G a_start a_end a_entries lists s)
    (hs : s'.arrs a_start' = s.arrs a_start)
    (he : s'.arrs a_end' = s.arrs a_end)
    (hent : s'.arrs a_entries' = s.arrs a_entries) :
    IsAdjList G a_start' a_end' a_entries' lists s' := by
  rcases h with ⟨⟨ha_s, ha_e, hfam⟩, hlists⟩
  refine ⟨⟨by simpa [hs] using ha_s, by simpa [he] using ha_e, fun u => ?_⟩, hlists⟩
  rcases hfam u with ⟨st, en, hlist⟩
  exact ⟨st, en, hlist.of_arrs_eq_shift hs he hent⟩

/-! ### Section 2: Corner Index and Clockwise Order Test (`checkClockwiseCornersProg`) -/

/-! ### Section 3: Step 1 Attachment Paths and Cyclic Ordering (`buildStep1AttachmentProg`) -/


end GraphMinor.Compute
