import GeneralDeltaChallenges.ExteriorDisk
import GeneralDeltaIP.ExteriorInspect.Results
import GeneralDeltaIP.LaminarConverse.Basic
import GeneralDeltaIP.InterpolationCyclic.Basic
import GeneralDeltaIP.CyclicOrder.Results

/-! # From a bounded set of observations to tests on all bases -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

open CyclicTest

theorem diskBasis : DiskBasis := by
  intro E _ n W H D v k idn h
  have agree (z) (hz : IdentityRows W D z) (i : D) : z i.val = v i.val := by
    obtain ⟨mem,unit⟩ := hz.2 _ i.property
    obtain ⟨other,test⟩ := idn.2 _ i.property
    exact idn.1.1.agree mem other (fun j hj ↦ (unit j hj).trans (test j hj).symm)
  rcases h with ⟨A,rk,ed⟩ | lam
  · left
    intro z hz
    refine ⟨A,rk,?_⟩
    intro i hi
    change ∃ x ∈ A, wt (derivative n (H (z i)) - x) ≤ 2
    rw [agree z hz ⟨i,hi⟩]
    exact ed ⟨i,hi⟩ trivial
  right
  intro z hz
  apply (Laminar.onRows (H ∘ z) D k).mp
  have same : (fun i : D ↦ (H ∘ z) i.val) = (fun i : D ↦ H (v i.val)) :=
    funext fun i ↦ congrArg H (agree z hz i)
  rwa [same]

theorem diskTables_of_sample (test : DiskSample) : DiskTables := by
  intro e
  obtain ⟨b,w,reduce⟩ := test e
  refine ⟨b,w,?_⟩
  intro E _ n T inv free small
  let W := domain (dual T)
  obtain ⟨H,coord⟩ := putCoordinates T (cyclic n) (derivative n)
    (cyclicTranspose n).1 (cyclicReading n).2.1 (cycleLaws n).1 inv free
  refine ⟨W,H,_,coord,?_⟩
  intro D base
  choose! v mem unit using (onUnits W D).mp base.2
  have idn : IdentityRows W D v := ⟨base,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  apply diskBasis W H D v b idn
  apply reduce
  intro J _ q inj few m u size
  obtain ⟨p,spec⟩ := groupGaps u
  let l := (Subtype.val : D → E) ∘ q
  have sub : Set.range l ⊆ D := by
    rintro _ ⟨j,rfl⟩
    exact (q j).property
  have close := small D base l (Subtype.val_injective.comp inj) sub few u size p spec
  rw [inspectRim T W H D v l u p coord idn sub spec] at close
  exact close

end GroupOptimization.GeneralDeltaIP.Exterior
