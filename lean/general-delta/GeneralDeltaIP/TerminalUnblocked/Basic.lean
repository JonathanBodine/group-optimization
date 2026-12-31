import GeneralDeltaChallenges.TerminalMatchings
import GeneralDeltaIP.TerminalBlock.Sketch

/-! # At least two used nonterminals on a side of rank at least five -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem count_roots (N W : Type) [Fintype N] [Fintype W] :
    (roots N W).ncard = Fintype.card N := by
  rw [roots,← Set.image_univ,Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_univ,Nat.card_eq_fintype_card]

theorem freeRank : FreeRank := by
  intro K _ _ _ N W _ _ X B v h int d lower
  have sub : lin X ≤ whole X B := le_sup_right
  have inj : Injective (h.domRestrict (lin X)) :=
    fun x y eq ↦ Subtype.ext (d.inj (sub x.property) (sub y.property) eq)
  have dim := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict] at dim
  have big : 5 ≤ finrank (ZMod 2) ((lin X).map h) := by rw [dim]; exact lower
  have incl : Pair.Supported ((lin X).map h) (free X h ∪ roots N W) := by
    rintro _ ⟨x,hx,rfl⟩ i hi
    by_cases mem : i ∈ roots N W
    · exact .inr mem
    exact .inl ⟨support_lin hx hi,mem⟩
  have upper := incl.finrank_even_le (by
    rintro _ ⟨x,hx,rfl⟩
    have hz : parity Set.univ (h x) = 0 := LinearMap.mem_ker.mp (d.parity int.pub (sub hx))
    simpa [parity] using hz)
  have bound := Set.ncard_union_le (free X h) (roots N W)
  rw [count_roots,int.card] at bound
  rw [Nat.card_coe_set_eq] at upper
  have := big.trans upper
  omega

end GroupOptimization.GeneralDeltaIP.Terminal
