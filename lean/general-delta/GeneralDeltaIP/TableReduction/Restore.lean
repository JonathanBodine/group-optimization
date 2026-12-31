import GeneralDeltaIP.TableReduction.Request
import GeneralDeltaIP.Reserve.Results

/-!
# Simultaneous restoration of labels after quotienting

Reserve the indices before seeing any requests. The correction
sets at a reserved index consist only of lifts at the requested
trace with the same value.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.QuotientTable

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I G : Type} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq I] {a m J : ℕ}

structure Reduction (P : Devices I a G) (m J : ℕ) where
  R : Finset I
  H : AddSubgroup G
  motion : ∀ i, Motion (P.arm i) m J
  size : R.card ≤ Fintype.card G * 2^Fintype.card G
  ordinary : ∀ i, i ∉ R → (P.arm i).privateGroup ≤ H
  adjust : ∀ (A : I → Set G) (a : I → G), (∀ i ∈ R, a i ∈ A i) →
    (∀ i ∈ R, (P.arm i).privateGroup ≤
      AddSubgroup.closure {x | ∃ u ∈ A i, ∃ v ∈ A i, x = u-v}) →
    ∀ d ∈ H, ∃ f : I → G, (∀ i ∈ R, f i ∈ A i) ∧ (∀ i, i ∉ R → f i = a i) ∧
      ∑ i, f i = ∑ i, a i + d

variable {P : Devices I a G} (F : Reduction P m J)

theorem build (M : ∀ i, Motion (P.arm i) m J) : Nonempty (Reduction P m J) := by
  obtain ⟨R,H,small,sub,restore⟩ := reserve (fun i ↦ (P.arm i).privateGroup)
  exact ⟨⟨R,H,M,small,sub,restore⟩⟩

def reduced : Tables I a (G ⧸ F.H) where
  toSlots := P.toSlots
  entry i := table (F.motion i) F.H (i ∈ F.R) (P.quiet i) (F.ordinary i)
  fits := by
    rintro i t b ⟨_, ⟨x, ⟨u, hu, tr, _⟩, _⟩, _⟩
    exact P.fits i t ⟨u,hu,tr⟩

theorem restore (z : Fin a → ℤ) (τ : I → Tag (G ⧸ F.H))
    (good : ∀ i, ((reduced F).entry i).Request J (P.read z i) (τ i))
    (zero : (∑ i, (τ i).1) = 0) :
    ∃ x : I → G, (∀ i, (P.arm i).Attains (P.read z i) (x i) (τ i).2) ∧ (∑ i, x i) = 0 := by
  choose a ha label onR using fun i ↦
    request (F.motion i) F.H (i ∈ F.R) (P.quiet i) (F.ordinary i) (good i)
  let X i := {g | (P.arm i).Attains (P.read z i) g (τ i).2}
  have gen (i) (hi : i ∈ F.R) : (P.arm i).privateGroup ≤
      AddSubgroup.closure {x | ∃ u ∈ X i, ∃ v ∈ X i, x = u-v} := by
    obtain ⟨mem,box,val⟩ := onR i hi
    have key := armCorrection (F.motion i) (P.quiet i) _ mem box
    dsimp only at key
    rw [← val] at key
    exact key
  have mem : ∑ i, a i ∈ F.H := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' F.H (∑ i, a i) = 0
    rw [map_sum]
    simpa only [label] using zero
  obtain ⟨f, hf, fixed, total⟩ := F.adjust X a (fun i _ ↦ ha i) gen _ (F.H.neg_mem mem)
  refine ⟨f,fun i ↦ ?_,total.trans (add_neg_cancel _)⟩
  by_cases hi : i ∈ F.R
  · exact hf i hi
  · rw [fixed i hi]
    exact ha i

theorem rule {d : StarRefinement.Display a} (hr : P.Rule d) : (reduced F).Rule d J := by
  intro z τ ker good zero
  obtain ⟨x, hx, total⟩ := restore F z τ good zero
  exact hr z (fun i ↦ (x i,(τ i).2)) ⟨ker,hx⟩ total

end GroupOptimization.GeneralDeltaIP.Packing.QuotientTable
