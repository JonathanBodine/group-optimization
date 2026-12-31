import GeneralDeltaChallenges.BalancedMatchings
import GeneralDeltaChallenges.TransferTables
import GeneralDeltaIP.GraphPorts.Incidence

/-!
# Split positions for the graphic table problem

The unnumbered lane is shared by all low transfers. Each high
transfer has a choice of numbered lanes. The endpoints of an arc lie in a
single slot and may coincide to encode the zero transfer.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Lanes

open Finset Assembly StarRefinement GraphPorts
open scoped Classical

abbrev Channel (I : Type) (k : ℕ) := I × Option (Fin (k+1)) × Fin 3

structure Network {I G : Type} [AddCommGroup G] {a : ℕ}
    (P : Tables I a G) (k : ℕ) (A : Type) where
  slot : A → I
  lane : A → Option (Fin (k+1))
  src : A → Fin 3
  dst : A → Fin 3
  tag : A → Tag G
  allow : ∀ e, (P.entry (slot e)).allow (root (src e) (dst e)) (tag e)
  low : ∀ e, lane e = none ↔ root (src e) (dst e) ∉ (P.entry (slot e)).high

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Tables I a G} (N : Network P k A)

def channels (D : Graph v a) : Channels (Channel I k) (Option (Fin v)) A where
  first e := (N.slot e, N.lane e, N.src e)
  last e := (N.slot e, N.lane e, N.dst e)
  vertex c := endpoint D (P.slot c.1) c.2.2

def transfers (S : Finset A) (i : I) : Transfer :=
  ∑ e ∈ S.filter (fun e ↦ N.slot e = i), root (N.src e) (N.dst e)

def totals (S : Finset A) (i : I) : Tag G :=
  ∑ e ∈ S.filter (fun e ↦ N.slot e = i), N.tag e

end GroupOptimization.GeneralDeltaIP.Packing.Lanes
