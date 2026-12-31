import GeneralDeltaChallenges.DisplayProduct
import GeneralDeltaIP.DisplayReport.Results
import GeneralDeltaIP.FiberCode.Branch

/-! # Bounded recursion without a wing deletion loop -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}
open TrimodularIP.Margin TrimodularIP.Program Certificates

private theorem fixBit {Ω : Type} {src : Ω → Value} {P : Ω → Value → Prop} {b : Ω → Bool}
    (test : Binary src (fun i ↦ .bit (b i)))
    (f : ∀ (c : Bool) {Ξ : Type} (π : Ξ → Ω), (∀ i, b (π i) = c) →
      Procedure (fun i ↦ src (π i)) (fun i ↦ P (π i))) :
    Procedure src P := by
  refine Procedure.branch (C := fun i ↦ b i = true) (test.congr fun _ ↦ by simp) ?_ ?_
  · exact f true Subtype.val (fun i ↦ i.property)
  exact f false Subtype.val (fun i ↦ Bool.eq_false_iff.mpr i.property)

private theorem step (sing : Single) (kids : Children) (t h : ℕ)
    (ht : h+1 ≤ t) (ih : Plan t h) : Plan t (h+1) := by
  intro Ω src n r a H A data cmp reg low
  have arg := bitData_iff.mp data
  have other := bitData_iff.mp cmp
  have test : Binary src (fun i ↦ .bit (decide (0 < n i))) :=
    Binary.map arg.fst arg.snd.fst fun E dim ↦ (Run.zero E).lt dim
  apply bitRun_iff.mpr
  refine Procedure.branch test ?_ ?_
  · let π := fun i : {i // 0 < n i} ↦ i.val
    have call := sing t (H := fun i ↦ H (π i)) (A := fun i ↦ A (π i))
      (bitData_iff.mpr (arg.pull π)) (bitData_iff.mpr (other.pull π))
      (fun i ↦ reg (π i)) (fun i ↦ i.property) (fun i ↦ (low (π i)).trans ht)
    obtain ⟨z,code,ok⟩ := Procedure.iff_binary.mp (bitRun_iff.mp call)
    let L := fun i ↦ Cap.rowSpace (H (π i))
    let W := fun i ↦ BinaryCode.space (A (π i))
    let left := fun i ↦ {v : Value // nucleus t _ (L i) v}
    let right := fun i ↦ {w : Finset (Fin (n (π i))) × Bool × Bool //
      split (L i) (W i) w.1 w.2.1 w.2.2}
    refine Gain.tagged (A := left) (B := right) (fun _ v ↦ v.val)
      (fun _ w ↦ .pair (.mask w.val.1) (.pair (.bit w.val.2.1) (.bit w.val.2.2)))
      code ?_ ?_ ?_
    · intro i
      rcases ok i with ⟨v,hv,e⟩|⟨X,p,q,hx,e⟩
      · exact .inl ⟨⟨v,hv⟩,e⟩
      exact .inr ⟨⟨(X,p,q),hx⟩,e⟩
    · intro Ξ σ v raw
      have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst false
      exact ((no.pull (π ∘ σ)).pair raw).result fun i ↦
        ⟨L (σ i),.inl (.inr ⟨_,(v i).property,rfl⟩),by simp [L,π]⟩
    · intro Ξ σ w raw
      refine fixBit raw.snd.fst ?_
      intro p Φ τ hp
      refine fixBit (raw.snd.snd.pull τ) ?_
      intro q Ψ υ hq
      let e := π ∘ σ ∘ τ ∘ υ
      exact kids t h ht ih p q (H := fun i ↦ H (e i)) (A := fun i ↦ A (e i))
        (X := fun i ↦ (w (τ (υ i))).val.1)
        (bitData_iff.mpr (arg.pull e)) (bitData_iff.mpr (other.pull e))
        (fun i ↦ reg (e i)) (bitData_iff.mpr (raw.fst.pull (τ ∘ υ)))
        (fun i ↦ low (e i)) (fun i ↦ by rw [← hp (υ i),← hq i]; exact (w (τ (υ i))).property)
  have miss : Binary src (fun _ ↦ noResult) :=
    Binary.map arg.fst arg fun E _ ↦ (Run.no E).both (Run.no E)
  exact (miss.pull Subtype.val).result fun i ↦
    ⟨Cap.rowSpace (H i.val),.inl (.inl ⟨Nat.eq_zero_of_not_pos i.property,rfl⟩),by simp⟩

theorem planOfSteps (sing : Single) (kids : Children) : PlanCode := by
  intro t h ht
  induction h with
  | zero =>
    intro Ω src n r a H A data _ _ low
    apply bitRun_iff.mpr
    exact (bitData_iff.mp data).result fun i ↦ by
      have h := low i
      have pos := rho_pos (Cap.rowSpace (H i))
      unfold score at h
      omega
  | succ h ih => exact step sing kids t h ht (ih (by omega))

end GroupOptimization.GeneralDeltaIP.DisplayTree
