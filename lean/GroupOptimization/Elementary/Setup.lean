module

public import GroupOptimization.Elementary.Fence
import all GroupOptimization.EP.WellLinkedFenceSetup

/-!
# A specified size for the linked fence

Keep the concrete witnesses of OrderedReturns. Only the choice of size for
the Ramsey list changes, with membership in the same RamseySize
predicate. The sampling and strict-gap proofs are unchanged.
-/

namespace GroupOptimization.Elementary

open GroupOptimization.OrderedReturns

@[expose] public section

def samples (u W s : ℕ) :=
  comparisons (denseDegree u W s) (homogeneousLength (returnCount u W s) u W s) (u+s)

def linked (u W s : ℕ) :=
  let N := middleCount u W s
  let g := keptCount u W s
  let r := returnCount u W s
  let h := samples u W s * 2^g
  let height := (s+1)*(2*s+8)
  let width := max (h+2) ((r+1)*s)
  let e := 2*(2*N+4)*r
  let gap := 2*(2*r+4) + 1 + (e+1)*(height+4)
  r+1 + (e+1)*width + (2*N+4)*gap

end
end GroupOptimization.Elementary

namespace GroupOptimization.OrderedReturns

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure GroupOptimization.Elementary
open scoped Classical

universe v

public theorem explicit :
  ∀ k : ℕ, 1 ≤ k → ∃ s : ℕ, s = fence k ∧ 2 ≤ s ∧ ExteriorClosure.{v} k s ∧
    ∀ u W : ℕ, 0 < u → 0 < W →
      let N := middleCount u W s
      let g := keptCount u W s
      let r := returnCount u W s
      ∃ size h n : ℕ, n = linked u W s ∧ u+s ≤ size ∧ RamseySize size (denseDegree u W s) (homogeneousLength r u W s) ∧
        size * 2^g ≤ h ∧ r ≤ n ∧
        let height := (s+1)*(2*s+8)
        let width := max (h+2) ((r+1)*s)
        ∀ (V : Type v) [Fintype V] [DecidableEq V] (D : Digraph V)
          (F : AlternatingFence D (6*n) (3*n)),
          (WellLinked D (F.cols.starts ∪ F.cols.ends) → ∃ R, FullReturn F R) ∧
          ∀ R, FullReturn F R →
            (∃ selected U : Linkage D r, Subfamily selected R ∧ LexMinimum F selected U) ∧
            ∀ selected U : Linkage D r, Subfamily selected R → LexMinimum F selected U →
            ∃ bF bJ : V ⊕ V → ℤ,
              IsOrdering U F.arcGraph bF ∧ IsOrdering U F.cols.arcGraph bJ ∧
              ∃ S : Samples F bF r N height width,
                (∀ i, S.median i.castSucc = S.median i.succ → EqualGap S R U k s i) ∧
                (StrictAnti S.median → StrictGaps S R U bJ k s h g u W size) := by
  classical
  intro k hk
  obtain ⟨s,eqs,hs,closure⟩ := FenceClosure.explicit.{v} k hk
  refine ⟨s,eqs,hs,(fun V _ _ D ↦ (closure V D).1),?_⟩
  intro u W hu hw
  let N := middleCount u W s
  let g := keptCount u W s
  let r := returnCount u W s
  let size := samples u W s
  obtain ⟨minimum,ram⟩ := comparison (denseDegree u W s) (homogeneousLength r u W s) (u+s)
  let h := size * 2^g
  let height := (s+1)*(2*s+8)
  let width := max (h+2) ((r+1)*s)
  let e := 2*(2*N+4)*r
  let n := r+1 + (e+1)*width + (2*N+4)*gapLength r e height
  have rn : r ≤ n := by dsimp [n]; omega
  have four : 4*s ≤ r := by
    have le := Nat.mul_le_mul_right s (show 4 ≤ 2*s+2 by omega)
    change _ ≤ keptCount u W s+(2*s+2)*s
    omega
  have lim : g+(2*s+1)*(s-1) ≤ r := Nat.add_le_add_left
    (Nat.mul_le_mul (by omega : 2*s+1 ≤ 2*s+2) (Nat.sub_le s 1)) _
  have wbox : s ≤ width := (show s ≤ (r+1)*s by rw [Nat.add_mul,Nat.one_mul]; omega).trans (le_max_right ..)
  have hbox : 2*s+1 ≤ height := by dsimp [height]; rw [Nat.add_mul,Nat.one_mul]; omega
  refine ⟨size,h,n,rfl,minimum,ram,le_rfl,rn,?_⟩
  dsimp only
  intro V _ _ D F
  refine ⟨fullReturn_exists F,?_⟩
  intro R hR
  constructor
  · obtain ⟨sel,sub⟩ := subfamily_exists R rn
    obtain ⟨U,hm⟩ := minimize F sel
    exact ⟨sel,U,sub,hm⟩
  · intro sel U selected hm
    obtain ⟨bF,bJ,ord,ordJ⟩ := bothOrderings hm
    have cfit : (e+1)*width ≤ 3*n := by dsimp [n]; omega
    have rfit : (2*N+4)*gapLength r e height ≤ 6*n := by dsimp [n]; omega
    obtain ⟨S⟩ := samples_exists ord N height width (by dsimp [n]; omega) cfit rfit
    have close : BoxClosure F k s := by
      intro box A hb start finish avoid
      exact (closure V D).2 _ _ F _ _ A hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 start finish avoid
    refine ⟨bF,bJ,ord,ordJ,S,equal_gap hR selected hm ord S close four hbox (le_max_right ..),?_⟩
    intro anti
    exact strict_gaps S anti hR selected hm ord ordJ close hu hw le_rfl (le_max_left ..)
      wbox (by omega) lim minimum ram le_rfl

end GroupOptimization.OrderedReturns
