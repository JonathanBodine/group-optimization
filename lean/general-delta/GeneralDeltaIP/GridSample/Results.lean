import GeneralDeltaIP.GridSample.Arena
import GeneralDeltaIP.GridLong.Results
import GeneralDeltaIP.GridCompress.Results

/-! # A bounded long circuit avoiding the used labels -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {C W D : Set E}

/-- A free label cannot occur in a circuit. The other labels retain their
ranks, so the same set is a circuit before deletion. -/
theorem Circuit.of_free (h : Circuit (free U D) C) : Circuit U C ∧ Disjoint D C := by
  have sub : C ⊆ Dᶜ := Compression.circuit_sub (U := U) (by rwa [compl_compl])
  have dis : Disjoint C D := Set.disjoint_left.mpr fun _ hc ↦ sub hc
  refine ⟨⟨?_,?_⟩,dis.symm⟩
  · exact (Sample.retained U dis).symm.trans_lt h.dep
  · intro S strict
    exact (Sample.retained U (dis.mono_left strict.1)).symm.trans (h.minimal S strict)

theorem Balanced.free_loss {p k : ℕ} (bal : Balanced U W p k) (H : Set E) :
    Balanced (free U H) W p (k - H.ncard) := by
  intro A l r
  have loss := Padded.loss (dual U) H A
  rw [cutOrder_dual] at loss
  rw [free,cutOrder_dual]
  exact Nat.sub_le_iff_le_add.mpr ((bal A l r).trans loss)

theorem freshCircuit : FreshCircuit := by
  intro d h a m
  let p := m^2 + a + d + 1
  let b := 3*p + 2^(6*p) * (h * 2^p)
  refine ⟨b,?_⟩
  intro E _ U T H trim linked many used
  have enough : 3*p ≤ T.ncard := (Nat.le_add_right _ _).trans many
  obtain ⟨W,sub,size⟩ := Set.exists_subset_card_eq enough
  obtain ⟨X,small,_,bal⟩ := smallSample U T W p d h trim linked sub size
  have strong : Balanced (free (free U Xᶜ) H) W p (m^2 + 1) := by
    intro A l r
    have bound := bal.free_loss H A l r
    unfold p at bound
    omega
  obtain ⟨C,c,long⟩ := longCircuit _ W p m (by unfold p; omega) size.ge strong
  obtain ⟨kept,off⟩ := c.of_free
  have inside := Compression.circuit_sub kept
  exact ⟨C,kept.of_free.1,off,long,(Set.ncard_le_ncard inside).trans small⟩

end GroupOptimization.GeneralDeltaIP.Grid
