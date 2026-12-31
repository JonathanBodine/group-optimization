import GeneralDeltaChallenges.GridPaths
import GeneralDeltaIP.GridPass.Basic
import GeneralDeltaIP.GridPrepare.Results
import GeneralDeltaIP.GridDegree.Results
import GeneralDeltaIP.GridTableDensity.Results
import GeneralDeltaIP.GridPattern.Results
import GeneralDeltaIP.GridFewTypes.Results
import GeneralDeltaIP.GridLevels.Results
import GeneralDeltaIP.GridCount.Results

/-! # Contracting whole strands with a threshold independent of their number -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem edgeSize : EdgeSize := edgeSize_of_rows rowDensity

theorem degree : Degree := degree_of_size columnDensity edgeSize

theorem repeat_limit (long : LongPath) (grid : PathGrid) (n : ℕ) (hn : 4 ≤ n) :
    ∃ m : ℕ, ∀ t b d : ℕ, b + m ≤ t → ∃ k : ℕ,
      ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (f : E → ℕ),
        OmitBoth n U → BasisOrder U X Y P t f → k ≤ P.ncard → Collectible U X Y P b d := by
  obtain ⟨a,ha,sparse⟩ := density n hn
  obtain ⟨m,_,path⟩ := long n ((2*a)^2) (by omega)
  refine ⟨m+1,?_⟩
  intro t b d margin
  let l := max (max d t) (max (n+1) (2*a+1))
  obtain ⟨k,get⟩ := getRepeat t l (by unfold l; omega)
  refine ⟨k,?_⟩
  intro E _ U X Y P f exc order count
  obtain ⟨Q,w,z,H,W,Z,σ,F,size,h⟩ := get U X Y P f order count
  have enough : d ≤ l := by unfold l; omega
  by_cases small : (⋃₀ F).ncard < m
  · obtain ⟨L,sub,num⟩ := Set.exists_subset_card_eq (enough.trans_eq size.symm)
    have all := fewTypes U X Y P Q t f w z H W Z σ F h
    refine ⟨L,sub.trans h.win.sub,num,?_⟩
    exact fun S x y ↦ le_trans (by omega : b ≤ t - (⋃₀ F).ncard - 1)
      (all.fewer (Set.sUnion_mono sub) S x y)
  obtain ⟨J,r,c,levels⟩ :=
    makeLevels U X Y P Q t f w z H W Z σ F l h size (by unfold l; omega)
  have pin := (paddedExclusion n U J exc).1
  have bound := degree n a ha sparse _ _ _ _ _ _ pin levels
    (by rw [order.right]; unfold l; omega) (by unfold l; omega)
  obtain ⟨p,steps⟩ := path F h.connected bound (le_of_not_gt small)
  exact (grid _ _ _ _ _ _ p levels steps (by unfold l; omega) pin).elim

theorem wholeStrands_of_path (long : LongPath) (grid : PathGrid) : WholeStrands := by
  intro n b hn _
  obtain ⟨m,limit⟩ := repeat_limit long grid n hn
  let t := b + m
  have bt : b ≤ t := by unfold t; omega
  refine ⟨t,bt,?_⟩
  intro d _
  obtain ⟨k,collect⟩ := limit t b d le_rfl
  refine ⟨k + d,by omega,?_⟩
  intro E _ U X Y P exc dis link bundle off size
  obtain ⟨A,ax,left,l⟩ := shrink U X Y t dis link
  obtain ⟨B,by',right,both⟩ := shrink U Y A t (dis.symm.mono_right ax) l.symm
  have net : LinkedBundle U A B P t :=
    ⟨dis.mono ax by',left,right,both.symm,bundle,off.mono_left (Set.union_subset_union ax by')⟩
  suffices yes : Collectible U A B P b d by
    obtain ⟨Q,sub,num,ok⟩ := yes
    exact ⟨Q,sub,num,ok.mono ax by'⟩
  by_contra bad
  obtain ⟨V,Q,omits,prepared,large,fail⟩ := prepare n t b d U A B P bt exc net bad
  obtain ⟨f,order⟩ := prepareOrder _ _ _ _ _ prepared
  exact fail (collect V A B Q f omits order (by omega))

end GroupOptimization.GeneralDeltaIP.Grid
