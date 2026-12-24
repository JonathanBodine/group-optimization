import TrimodularIP.Obstruction.ContractRays
import TrimodularIP.Linkage.Match

/-! # Reduction of Claim 6.B to a free row

Contraction preserves the two forbidden ray sizes and the induced
hypergraph on the designated sites. No slab exclusion in the new chart
is required.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

def AvoidFive (D : Matrix ι (Fin n) ℤ) (I : Finset ι) :=
  ∀ r, PositionRay D r → (footprint D I r).card ≠ 5

theorem avoid_five (h : LocalData D F γ I) (hex : Excludes D F γ) : AvoidFive D I := by
  intro r hr he
  have hc := h.character r
  rw [Projection.height h hr,he] at hc
  have ht : TargetResidue γ r := by unfold TargetResidue;omega
  exact hex r (h.rows.target_in_box hr ht) ht

theorem free_system (h : LocalData D F γ I) (hn : NoTwo D I) (hv : AvoidFive D I)
    (hi : I.Nonempty) (hs : S ⊆ I) (hu : ∀ i ∈ S, Universal D I (centered F k) i) :
    ∃ (s : ℕ) (D' : Matrix ι (Fin s) ℤ) (F' : Matrix κ (Fin s) ℝ) (γ' : Fin s → ℤ),
      LocalData D' F' γ' I ∧ NoTwo D' I ∧ AvoidFive D' I ∧ Free D' I (centered F' k) ∧
      (∀ i ∈ S, Universal D' I (centered F' k) i) ∧
      ∀ T ⊆ S, (Marked D I T ↔ Marked D' I T) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hf : Free D I (centered F k)
    · exact ⟨n,D,F,γ,h,hn,hv,hf,hu,fun _ _ ↦ Iff.rfl⟩
    obtain ⟨e,hr,he,hh⟩ := negative_ray h hf
    obtain ⟨i,hi'⟩ := hi
    have hz : (D *ᵥ e) i = 0 := by
      simpa only [← realVec_mulVec,realVec_apply,Int.cast_eq_zero] using mem_kernel.mp he i hi'
    obtain ⟨s,B,A,σ,c⟩ := choose_contract h.rows hr hz
    let D' := D.submatrix σ id * B
    have hn' : NoTwo D' I := by
      intro t ht ht'
      obtain ⟨r,hp,heq⟩ := c.trace h hr he ht (card_pos.mp (by rw [ht'];decide))
      exact hn r hp ((congrArg Finset.card heq).trans ht')
    have hv' : AvoidFive D' I := by
      intro t ht ht'
      obtain ⟨r,hp,heq⟩ := c.trace h hr he ht (card_pos.mp (by rw [ht'];decide))
      exact hv r hp ((congrArg Finset.card heq).trans ht')
    have hu' := fun j hj ↦ c.universal h hr he hh (hs hj) (hu j hj)
    obtain ⟨s',D'',F'',γ'',h',hn'',hv'',hf',hu'',hm⟩ :=
      ih s c.rank (c.data h he ⟨i,hi'⟩) hn' hv' hu'
    refine ⟨_,_,_,_,h',hn'',hv'',hf',hu'',fun T ht ↦ Iff.trans ?_ (hm T ht)⟩
    refine ⟨c.marked h hr he hh hn (fun i hi ↦ hu i (ht hi)),?_⟩
    rintro ⟨hc,t,hp,rfl⟩
    exact ⟨hc,c.trace h hr he hp (card_pos.mp (by rw [hc];decide))⟩

end GroupOptimization.TrimodularIP.Obstruction
