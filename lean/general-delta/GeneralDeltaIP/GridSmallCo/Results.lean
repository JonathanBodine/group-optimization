import GeneralDeltaIP.GridCount.Results
import GeneralDeltaIP.GridPrune.Results
import GeneralDeltaIP.GridCo.Results
import GeneralDeltaIP.GridTall.Results

/-! # Heavy cocircuits would give an arbitrarily tall ladder -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem coLayer : CoLayer := by
  intro n a k _ hk E _ U F _ flat dens pos heavy
  obtain ⟨D,rep⟩ := representatives U
  obtain ⟨C,hC,minimal⟩ := Set.exists_min_image {C | Cocut U F C}
    (fun C ↦ (D ∩ C).ncard) (Set.toFinite _) ((coSupport U F flat).1 pos)
  have best : Lightest U F C D := ⟨hC,minimal⟩
  let H := F \ C
  obtain ⟨rank,J,sub,layer,base⟩ := coStart U F C D k flat rep best heavy
  have high := heavy C hC
  have large (B) (cut : Cocut U H B) : rk U F < 2 * k * (D ∩ B).ncard := by
    refine high.trans_le ?_
    rw [mul_comm 2 k,mul_assoc]
    exact Nat.mul_le_mul_left _ (rank.trans (coHalf U F C D flat best B cut))
  have budget : 2*k * (D ∩ (H \ J)).ncard ≤ 2*a*k * rk U F := by
    have count := Set.ncard_le_ncard (show D ∩ (H \ J) ⊆ D ∩ F from fun _ h ↦ ⟨h.1,h.2.1.1⟩)
    rw [reps_in_flat rep flat] at count
    refine (Nat.mul_le_mul_left _ (count.trans dens)).trans_eq ?_
    ring
  obtain ⟨A,hA,step,highA,bound⟩ := coPrune U F H J D k _ _ hk sub layer large budget
  refine ⟨A,H,hA,step,highA,high.le.trans (Nat.mul_le_mul_left k ?_)⟩
  rw [← base,layer.rise,add_comm]
  exact Nat.add_le_add le_rfl bound

theorem tall : Tall := tall_of_layer coLayer

theorem smallCocircuit : SmallCocircuit := by
  intro n k hn hk
  obtain ⟨a,_,bound⟩ := density n hn
  obtain ⟨r,step⟩ := tall n k a (2 ^ ((n+1)^2) + 1) hn hk bound
  refine ⟨r,?_⟩
  intro E _ U F excluded flat big
  by_contra! heavy
  obtain ⟨J,_,G,lad,h,_⟩ := step U F excluded flat heavy big
  exact (Nat.not_succ_le_self _) (layerBound n _ G _ (paddedExclusion n U J excluded).1 lad h)

end GroupOptimization.GeneralDeltaIP.Grid
