import TrimodularIP.Negative.Select

/-!
# From position-space batches to multiset extraction in the chart
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}

open Batching

variable [Fintype ι] {S : Set ι} {L H : (Fin n → ℝ) →ₗ[ℝ] ℝ}

theorem face_circuit {r : Fin n → ℤ} (hr : PositionRay D r)
    (hf : Fixed D Sᶜ (realVec r)) : Circuit (inside (columns D) S) (D *ᵥ r) := by
  refine circuit_restrict hr.1 fun i hi ↦ ?_
  by_contra hn
  have he := hf i hn
  rw [← realVec_mulVec] at he
  exact hi (by simpa using he)

omit [Fintype ι] in
theorem sum_positions (D : Matrix ι (Fin n) ℤ) (r : τ → Fin n → ℤ) (B : Finset τ) :
    realMat D *ᵥ totalVec (B.val.map r) = ∑ i ∈ B, realVec (D *ᵥ r i) := by
  have he : totalVec (B.val.map r) = ∑ i ∈ B, realVec (r i) := by
    change realVec (∑ i ∈ B, r i) = _
    ext j
    simp
  rw [he,mulVec_sum]
  exact sum_congr rfl fun i _ ↦ (realVec_mulVec _ _).symm

theorem extracts (hcl : NoFourMarkClique) (hsw : ColoringSwitchMarks)
    (hM : MassRows D F γ) (hL : ConePrice D L)
    {a : ι → ℤ} (ha : 0 ≤ a)
    (he : ∀ x, Fixed D Sᶜ x → pay a (realMat D *ᵥ x) = H x)
    (hb : ∀ q, Circuit (inside (columns D) S) q → |a ⬝ᵥ q| ≤ 3)
    (h1 : ∀ r, PositionRay D r → Fixed D Sᶜ (realVec r) →
      H (realVec r) = 1 → 1 < L (realVec r)) :
    Extracts D Sᶜ L H 2 epsilon (1/120) := by
  let V := inside (columns D) S
  have hv : UnitSpace V := unit_inside (UnitSpace.of_columns hM.tu) S
  obtain ⟨c,hc⟩ := extend_loss hM L
  have hc' : Price V c := by
    intro y hy hn
    obtain ⟨x,rfl⟩ := (mem_inside.mp hy).1
    rw [show c ((realMat D).mulVecLin x) = L x from hc x]
    exact hL x hn
  have hprice (q) (hq : Circuit V q) (hn : 0 ≤ q) (h : a ⬝ᵥ q = 1) :
      1 < c (realVec q) := by
    obtain ⟨r,rfl⟩ := hM.rounding.lift (circuit_inside hq).elementary.mem
    have hf : Fixed D Sᶜ (realVec r) := by
      intro i hi
      rw [← realVec_mulVec]
      by_contra hh
      exact hi ((mem_inside.mp hq.elementary.mem).2 hh)
    rw [realVec_mulVec,hc]
    apply h1 r ⟨circuit_inside hq,hn⟩ hf
    rw [← he _ hf, ← realVec_mulVec, pay_cast,h,Int.cast_one]
  intro s hs hpos
  let r := s.toList.get
  let _ : Nonempty (Fin s.toList.length) :=
    ⟨⟨0,by simpa using hpos⟩⟩
  have hr (i) : Eligible D Sᶜ L H 2 epsilon (r i) :=
    hs (r i) (Multiset.mem_toList.mp (s.toList.get_mem i))
  have eq (i) : a ⬝ᵥ (D *ᵥ r i) = 2 := by
    have e := (he _ (hr i).2.1).trans (hr i).2.2.1
    rw [← realVec_mulVec,pay_cast] at e
    exact_mod_cast e
  obtain ⟨B,hp,hsz,hgood⟩ := batch hcl hsw hv hc' ha hb hprice
    (fun i ↦ D *ᵥ r i) (fun i ↦ face_circuit (hr i).1 (hr i).2.1)
    (fun i ↦ (hr i).1.2) eq (fun i ↦ by rw [realVec_mulVec,hc]; exact (hr i).2.2.2)
  let b := B.val.map r
  have hbsub : b ≤ s := by
    have h : b ≤ univ.val.map r := Multiset.map_le_map (val_le_iff.mpr (subset_univ _))
    rwa [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList] at h
  have hcard : b.card = B.card := Multiset.card_map _ _
  refine ⟨b,hbsub,hcard ▸ hp,?_,?_⟩
  · rw [hcard]; simpa using hsz
  intro q hq hf
  have hsum := sum_positions D r B
  have hfix : Fixed D Sᶜ (realVec q) := by
    intro i hi
    apply hf.2 i
    rw [hsum,Finset.sum_apply]
    exact sum_eq_zero fun k _ ↦ by rw [realVec_mulVec]; exact (hr k).2.1 i hi
  have hsub : support (realVec (D *ᵥ q)) ⊆ support (∑ i ∈ B, realVec (D *ᵥ r i)) := by
    rw [← hsum,realVec_mulVec]
    exact fun i hi he' ↦ hi (hf.2 i he')
  rw [← he _ hfix, ← realVec_mulVec, pay_cast]
  exact_mod_cast hgood _ (face_circuit hq hfix) hq.2 hsub

end GroupOptimization.TrimodularIP.Negative
