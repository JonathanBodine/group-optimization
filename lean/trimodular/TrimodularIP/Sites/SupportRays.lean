import TrimodularIP.Sites.SupportChart

/-! # Rays and arbitrary integral decompositions on a support face -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}



variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

namespace Face

variable {S : Set ι} {s : ℕ} {P : Matrix (Fin n) (Fin s) ℤ} {u : Fin s → S}

omit [Fintype ι] in
theorem gcd_image (P : Matrix (Fin n) (Fin s) ℤ) (r : Fin s → ℤ) :
    univ.gcd (fun j ↦ (r j).natAbs) ∣ univ.gcd (fun j ↦ ((P *ᵥ r) j).natAbs) := by
  let d := univ.gcd (fun j ↦ (r j).natAbs)
  refine Finset.dvd_gcd fun i _ ↦ ?_
  have hd (j : Fin s) : (d : ℤ) ∣ r j := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact Finset.gcd_dvd (mem_univ _)
  have h : (d : ℤ) ∣ (P *ᵥ r) i := by
    change (d : ℤ) ∣ ∑ j, P i j * r j
    exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hd j) (P i j)
  simpa using Int.natAbs_dvd_natAbs.mpr h

namespace Chart

variable (c : Chart D S P u)
include c

omit [Fintype ι] in
theorem extreme (r : Fin s → ℤ) :
    PrimitiveExtremeRay (tight D S P) r ↔ PrimitiveExtremeRay D (P *ᵥ r) := by
  have he : P *ᵥ r ≠ 0 ↔ r ≠ 0 := by
    constructor
    · rintro hn rfl; exact hn (mulVec_zero _)
    · intro hn hz
      exact hn (by rw [← c.recover r,hz,mulVec_zero])
  have hg : univ.gcd (fun j ↦ (r j).natAbs) =
      univ.gcd (fun i ↦ ((P *ᵥ r) i).natAbs) := by
    apply Nat.dvd_antisymm (gcd_image P r)
    simpa [c.recover] using gcd_image (read D u) (P *ᵥ r)
  unfold PrimitiveExtremeRay
  rw [he,realVec_mulVec,hg,c.cone]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h x y hx hy hxy
    have lift (z w : Fin n → ℝ) (hz : 0 ≤ realMat D *ᵥ z)
        (hw : 0 ≤ realMat D *ᵥ w) (hs : z + w = realMat P *ᵥ realVec r) :
        ∃ a, realMat P *ᵥ a = z ∧ 0 ≤ realMat (tight D S P) *ᵥ a := by
      have hs' : support (realMat D *ᵥ z) ⊆ S := by
        intro i hi
        apply c.supported (realVec r)
        rw [← hs,mulVec_add,mem_support,Pi.add_apply]
        exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hz i) (Ne.symm hi)) (hw i)).ne'
      refine ⟨_,c.inverse z hs',?_⟩
      rwa [c.cone,c.inverse z hs']
    obtain ⟨a,ha,hpa⟩ := lift x y hx hy hxy
    obtain ⟨b,hb,hpb⟩ := lift y x hy hx (by rw [add_comm,hxy])
    have hs : a + b = realVec r := c.injective (by rw [mulVec_add,ha,hb,hxy])
    obtain ⟨t,ht,he⟩ := h a b hpa hpb hs
    exact ⟨t,ht,by rw [← ha,he,mulVec_smul]⟩
  · intro h a b ha hb hs
    obtain ⟨t,ht,he⟩ := h _ _ ((c.cone a).mp ha) ((c.cone b).mp hb)
      (by rw [← mulVec_add,hs])
    exact ⟨t,ht,c.injective (by rw [mulVec_smul,he])⟩

theorem ray (h : MassRows D F γ) (hb : SquareMinorBound (stacked D F * realMat P) 1)
    (r : Fin s → ℤ) : PositionRay (tight D S P) r ↔ PositionRay D (P *ᵥ r) := by
  rw [positionRay_iff (rounding c h hb),positionRay_iff h.rounding,c.extreme]

omit [Fintype ι] in
theorem charge (γ : Fin n → ℤ) (r : Fin n → ℤ) (hs : support (D *ᵥ r) ⊆ S) :
    Charged (γ ᵥ* P) (read D u *ᵥ r) ↔ Charged γ r := by
  rw [Charged,Charged,← dotProduct_mulVec,c.lift r hs]

/-- Every integral decomposition restricts term by term, preserving
multiplicities and the number of charged summands. -/
theorem decomposition (h : MassRows D F γ) (hb : SquareMinorBound (stacked D F * realMat P) 1)
    (l : Multiset (Fin n → ℤ)) (hl : ∀ r ∈ l, PositionRay D r)
    (hs : support (D *ᵥ l.sum) ⊆ S) :
    let l' := l.map (fun r ↦ read D u *ᵥ r)
    (∀ r ∈ l', PositionRay (tight D S P) r) ∧ l'.sum = read D u *ᵥ l.sum ∧
      (l'.filter (Charged (γ ᵥ* P))).card = (l.filter (Charged γ)).card ∧
      l'.map (fun r ↦ P *ᵥ r) = l := by
  have supp (r) (hr : r ∈ l) : support (D *ᵥ r) ⊆ S := by
    intro i hi
    apply hs
    by_contra hn
    have hh := (positionRaySum_face hl hr).2 i
    rw [← realVec_mulVec,← realVec_mulVec] at hh
    exact hi (by simpa using hh (by simp [not_ne_iff.mp hn]))
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hr
    rw [c.ray h hb,c.lift q (supp q hq)]
    exact hl q hq
  · exact (map_multiset_sum (read D u).mulVecLin l).symm
  · rw [Multiset.filter_map,Multiset.card_map]
    congr 1
    exact Multiset.filter_congr fun r hr ↦ c.charge γ r (supp r hr)
  · rw [Multiset.map_map]
    exact (Multiset.map_congr rfl (fun r hr ↦ c.lift r (supp r hr))).trans (Multiset.map_id _)

end Chart
end Face
end GroupOptimization.TrimodularIP.Sites
