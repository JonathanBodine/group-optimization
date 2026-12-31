import GeneralDeltaIP.TableTags.Results
import GeneralDeltaIP.TableAvailable.Results
import GeneralDeltaIP.TableDistance.Results
import GeneralDeltaIP.TableClosed.Results
import GeneralDeltaIP.TableBands.Results

/-! # Splitting all prescribed blocks at twice the order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark Block

variable {E I M J : Type} {U W : Space E} {P S T A B C D L R H Q : Set E} {k m n : ℕ}

theorem split : Split := by
  intro E I _ _ U P S T R m s h
  let W := keep U (pool P S T R s)
  obtain ⟨A,D,J,parts,_,dis⟩ := disjointBands W S (T ∪ R) m s
    (available _ _ _ _ _ _ _ h)
  have le := middleDistance W A D parts.base
  rw [parts.order,parts.top,← two_mul] at le
  refine ⟨_,le,groupTags _ _ s J parts.covers ?_ parts.apart (middleClosed W m s A D J parts)⟩
  intro i
  have sub : J i ⊆ D \ A := parts.all ▸ Set.subset_iUnion J i
  exact dis.mono (sub.trans Set.sdiff_subset) Set.subset_union_right

end GroupOptimization.GeneralDeltaIP.TableCut
