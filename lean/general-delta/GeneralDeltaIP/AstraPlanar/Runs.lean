import GeneralDeltaChallenges.AstraPlanarSlots
import GeneralDeltaIP.Paper6.PlanarRoots

/-! # Three runs give a tropical Plücker array (G.1) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar ResiduePatterns Paper.S6.Tables
open scoped Classical

variable {p m a b c d : ℕ} {X S T U : Finset ℕ}
open Ports

lemma RootsOn.full {l u : Triple} {f : Triple → ℤ} (r : RootsOn l u f) : RootInequalities l u f := by
  intro q a b ha hb hab x y
  have mid : Between q (q+a+b) (q+a) ∧ Between q (q+a+b) (q+b) := by
    constructor <;> intro i <;> simp only [Pi.add_apply] <;>
      have z := abs_le.mp (compatible ha hb hab i) <;> omega
  have left := box_mid x y (plane_add x.1 ha.2.1) mid.1
  have right := box_mid x y (plane_add x.1 hb.2.1) mid.2
  exact ⟨left,right,r q a b ha hb hab x left right y⟩

open FlowScalar.Layout

/- These two calculations specialize FlowScalar.Counts to arbitrary
slot counts without a menu or tightness assumption. -/
private theorem buckets (L : Layout) (size : L.p + L.m = L.d 0 + L.d 1 + L.d 2) (i) : (L.bucket (range (L.p+L.m)) i).card = L.d i := by
  rw [size]
  fin_cases i
  · have eq : L.bucket (range (L.d 0 + L.d 1 + L.d 2)) 0 = range (L.d 0) := by
      ext k
      simp [bucket,block]
      split_ifs <;> simp <;> omega
    simp [eq]
  · have eq : L.bucket (range (L.d 0 + L.d 1 + L.d 2)) 1 = Ico (L.d 0) (L.d 0 + L.d 1) := by
      ext k
      rw [bucket,mem_filter,mem_range,mem_Ico,block]
      split_ifs <;> simp <;> omega
    simp [eq]
  · have eq : L.bucket (range (L.d 0 + L.d 1 + L.d 2)) 2 = Ico (L.d 0 + L.d 1) (L.d 0 + L.d 1 + L.d 2) := by
      ext k
      rw [bucket,mem_filter,mem_range,mem_Ico,block]
      split_ifs <;> simp <;> omega
    simp [eq]

private theorem admits (L : Layout) (balanced : L.l 0 + L.l 1 + L.l 2 + L.p = 0) (size : L.p + L.m = L.d 0 + L.d 1 + L.d 2) {S : Finset ℕ} (h : Slots L.p L.m S) : L.inside (L.key S) := by
  constructor
  · have g := L.partition S
    have := balanced
    rw [h.2] at g
    simp only [W,Set.mem_ofPred_eq,key]
    omega
  intro i
  have bound : (L.bucket S i).card ≤ L.d i := by
    rw [← buckets L size]
    exact card_le_card (filter_subset_filter _ h.1)
  unfold key upper
  omega

open Paper.S6.Planar (swap symmetry pair_key)

private lemma raw (L : Layout) (balance : L.l 0 + L.l 1 + L.l 2 + L.p = 0)
    (size : L.p + L.m = L.d 0 + L.d 1 + L.d 2)
    (roots : RootInequalities L.l L.upper L.C) : Plucker L.p L.m L.val := by
  have allow {S} (s : Slots L.p L.m S) : Box L.l L.upper (L.key S) := by
    have a := admits L balance size s
    exact ⟨a.1,fun i ↦ (a.2 i).1,fun i ↦ (a.2 i).2⟩
  intro X a b c d q
  have ab := L.block_mono q.ab.le
  have bc := L.block_mono q.bc.le
  have cd := L.block_mono q.cd.le
  have keyAB := pair_key L q.ab q.na q.nb
  have keyCD := pair_key L q.cd q.nc q.nd
  have keyAC := pair_key L (q.ab.trans q.bc) q.na q.nc
  have keyBD := pair_key L (q.bc.trans q.cd) q.nb q.nd
  have keyBC := pair_key L q.bc q.nb q.nc
  have keyAD := pair_key L (q.ab.trans (q.bc.trans q.cd)) q.na q.nd
  have v := allow q.left
  have w := allow q.right
  have x := allow q.mid
  have y := allow q.ad
  rw [keyAB] at v
  rw [keyCD] at w
  rw [keyBC] at x
  rw [keyAD] at y
  have rep : L.block a = L.block b ∨ L.block b = L.block c ∨ L.block c = L.block d := by omega
  unfold Layout.val
  rw [keyAB,keyCD,keyAC,keyBD,keyBC,keyAD]
  refine le_antisymm (le_min ?_ ?_) ?_
  · exact swap roots _ _ _ _ _ (by tauto) v w
  · rw [symmetry _ (L.block b) (L.block d),symmetry _ (L.block b) (L.block c)]
    rw [symmetry _ (L.block b) (L.block c)] at x
    exact swap roots _ _ _ _ _ (by grind) y x
  rcases rep with eq | eq | eq
  · rw [eq,add_comm (L.C (Paper.S6.Planar.shift (L.key X) (L.block b) (L.block d)))]
    exact min_le_right _ _
  · rw [eq]
    exact min_le_left _ _
  rw [eq]
  exact min_le_right _ _

theorem fourPoint : FourPoint := by
  intro p m l n f balance size roots X a b c d q
  let L : Layout := ⟨l,n,p,m,f⟩
  have val := raw L balance size roots.full q
  change f (traceAt l n _) + f (traceAt l n _) =
    min (f (traceAt l n _) + f (traceAt l n _)) (f (traceAt l n _) + f (traceAt l n _)) at val
  unfold slotValue
  omega

end GroupOptimization.GeneralDeltaIP.Astra.Planar
