import GroupOptimization.DeltaModularIP.GraphicHostReduction.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

open Shared.Binary

variable {m v h d : ℕ}

theorem cographicRank_aux_nullity (H : Host m) (A : Finset (Fin H.h)) :
    rankOf (overQ H.C) A + finrank ℚ (supportedKernel H A) = A.card := by
  let S := (A : Set (Fin H.h))
  let T := (overQ H.C).submatrix id (Subtype.val : S → Fin H.h)
  have off (y : Fin H.h → ℚ) (hy : restrictCoords ℚ Sᶜ y = 0) :
      overQ H.C *ᵥ y = T *ᵥ restrictCoords ℚ S y :=
    funext fun i ↦ dotProduct_restrictCoords S ((overQ H.C) i) y hy
  have ker : LinearMap.ker T.mulVecLin = sectionSpace (kernel H.C) S := by
    ext x
    rw [mem_sectionSpace]
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := exists_zero_extension S x
      exact ⟨y,(off y hy).trans hx,hy,rfl⟩
    rintro ⟨y,hm,hy,rfl⟩
    exact (off y hy).symm.trans hm
  have sk : supportedKernel H A = kernel H.C ⊓ LinearMap.ker (restrictCoords ℚ Sᶜ) := by
    ext y
    simp only [supportedKernel,Submodule.mem_inf,LinearMap.mem_ker]
    constructor
    · exact fun h ↦ ⟨h.1,funext fun i ↦ congrFun h.2 ⟨i,Finset.mem_compl.mpr i.property⟩⟩
    · exact fun h ↦ ⟨h.1,funext fun i ↦ congrFun h.2 ⟨i,Finset.mem_compl.mp i.property⟩⟩
  have ran : LinearMap.range T.mulVecLin = spanOf (overQ H.C) A := by
    rw [range_mulVecLin,spanOf]
    change Submodule.span ℚ (Set.range ((overQ H.C).col ∘ (Subtype.val : S → Fin H.h))) = _
    rw [Set.range_comp,Subtype.range_val]
  have dim := T.mulVecLin.finrank_range_add_finrank_ker
  rw [ran,ker,finrank_sectionSpace_eq_finrank_inf_ker,← sk,finrank_pi] at dim
  simpa [S,rankOf] using dim

theorem cographicRank_aux_clear (x : Fin h → ℚ) :
    ∃ a : ℚ, a ≠ 0 ∧ ∃ z : Fin h → ℤ, (fun i ↦ (z i : ℚ)) = a • x := by
  let d := ∏ i, (x i).den
  have pos : 0 < d := Finset.prod_pos fun i _ ↦ (x i).den_pos
  have ent (i) : ∃ z : ℤ, (z : ℚ) = d * x i := by
    obtain ⟨k,hk⟩ := show (x i).den ∣ d from Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨(x i).num * k,?_⟩
    have eq := (div_eq_iff (by exact_mod_cast (x i).den_pos.ne' : ((x i).den : ℚ) ≠ 0)).mp
      (Rat.num_div_den (x i))
    rw [hk,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,eq]
    ring
  choose z hz using ent
  exact ⟨d,by exact_mod_cast pos.ne',z,funext hz⟩

theorem cographicRank_aux_tensions (C : Matrix (Fin d) (Fin h) ℤ)
    (Γ : ArcEndpoints (Fin v) (Fin h))
    (tensions : ∀ x, C *ᵥ x = 0 ↔
      ∃ φ : Fin v → ℤ, ∀ c, x c = φ (Γ.head c) - φ (Γ.tail c)) (x : Fin h → ℚ) :
    x ∈ kernel C ↔ ∃ φ : Fin v → ℚ, ∀ c, x c = φ (Γ.head c) - φ (Γ.tail c) := by
  have cast (z : Fin h → ℤ) : (fun i ↦ (z i : ℚ)) ∈ kernel C ↔ C *ᵥ z = 0 := by
    change overQ C *ᵥ _ = 0 ↔ _
    have eq : overQ C *ᵥ (fun i ↦ (z i : ℚ)) = fun i ↦ ((C *ᵥ z) i : ℚ) := by
      ext i
      simp [overQ,mulVec,dotProduct]
    rw [eq]
    simp [funext_iff]
  constructor
  · intro hx
    obtain ⟨a,ha,z,hz⟩ := cographicRank_aux_clear x
    obtain ⟨φ,hφ⟩ := (tensions z).mp ((cast z).mp (by rw [hz]; exact (kernel C).smul_mem a hx))
    refine ⟨fun i ↦ a⁻¹ * φ i,fun c ↦ ?_⟩
    rw [← mul_sub,← Int.cast_sub,← hφ]
    have e : (z c : ℚ) = a * x c := congrFun hz c
    rw [e,inv_mul_cancel_left₀ ha]
  rintro ⟨φ,hφ⟩
  obtain ⟨a,ha,ψ,hψ⟩ := cographicRank_aux_clear φ
  let z := fun c ↦ ψ (Γ.head c) - ψ (Γ.tail c)
  have hz := (cast z).mpr ((tensions z).mpr ⟨ψ,fun _ ↦ rfl⟩)
  have eq : (fun i ↦ (z i : ℚ)) = a • x := by
    funext i
    simp [z, hφ, show ∀ j, (ψ j : ℚ) = a * φ j from fun j ↦ congrFun hψ j, mul_sub]
  rw [eq] at hz
  simpa [ha] using (kernel C).smul_mem a⁻¹ hz

theorem cographicRank_aux_constant {G : SimpleGraph (Fin v)} (φ : Fin v → ℚ)
    (edge : ∀ u w, G.Adj u w → φ u = φ w) {u w} (p : G.Walk u w) : φ u = φ w := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (edge _ _ h).trans ih

end
end GroupOptimization.DeltaModularIP
end
