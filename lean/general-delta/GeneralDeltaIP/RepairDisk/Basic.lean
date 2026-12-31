import GeneralDeltaChallenges.RepairDisk
import GeneralDeltaIP.RepairInterface.Results

/-! # The gap relation of a disk with no alternating connections -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

open WallGraph

theorem diskPairs_of_boundary (law : CycleLaws) (alt : Alternating)
    (component : BoundaryComponent) : DiskPairs := by
  intro E I _ _ a b S n p order
  constructor
  · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    exact (law n).2.1 (u ∘ p)
  apply (pairCriterion _).mpr
  intro x hx
  obtain ⟨_,⟨u,rfl⟩,rfl⟩ := hx.1
  change wt (cyclic n (u ∘ p)) ≤ 2
  by_contra! large
  obtain ⟨i,j,k,l,ij,jk,kl,ik,jl,ne⟩ := alt n (u ∘ p) large
  obtain ⟨A,left,conn,onA⟩ := component a b S n p order u hx i j ne
  obtain ⟨B,right,conn',onB⟩ := component a b S n p order u hx j i ne.symm
  have apart : Disjoint A B := Set.disjoint_left.mpr fun _ hi hj ↦
    ne ((show u _ = u (p i) from left hi).symm.trans (right hj))
  exact order.avoid A B conn conn' apart i j k l ij jk kl (onA i rfl) (onB j rfl)
    (onA k ik.symm) (onB l jl.symm)

theorem diskJoin_of_pairs (law : CycleLaws) (pairs : DiskPairs) : DiskJoin := by
  intro E I _ _ a b S n p R k order right near
  obtain ⟨left,translation,_⟩ := edgeSide_spec a b p S
  obtain ⟨even,gen⟩ := pairs a b S n p order
  exact gapJoin _ _ S (cyclic n) k left right translation (law n).1 even gen near

end GroupOptimization.GeneralDeltaIP.PairRepair
