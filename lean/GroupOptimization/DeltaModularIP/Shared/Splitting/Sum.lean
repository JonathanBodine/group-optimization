import GroupOptimization.DeltaModularIP.Shared.Saturation.Regular

/-! # Internal direct sums by clearing disjoint coordinates

The clearing argument works over either coefficient ring. Only the
surviving section needs to contain every supported word of the ambient
space. A private summand can be smaller than the corresponding section.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Splitting

open Binary Saturation

variable {ι κ R : Type} {S : Set ι}

@[simp] theorem pad_val [Zero R] (x : S → R) (e : S) : pad S x e = x e :=
  dite_eq_left e.property

theorem pad_off [Zero R] (x : S → R) {e : ι} (h : e ∉ S) : pad S x e = 0 :=
  dite_eq_right h

theorem pad_restrict [Zero R] (x : ι → R) (h : ∀ e ∉ S, x e = 0) :
    pad S (fun e => x e) = x := by
  funext e
  by_cases he : e ∈ S
  · exact pad_val (fun e : S => x e) ⟨e, he⟩
  · exact (pad_off _ he).trans (h e he).symm

theorem pad_mem_iff {K : Type} [Field K] {U : Submodule K (ι → K)} (x : S → K) :
    pad S x ∈ U ↔ x ∈ sectionSpace U S := by
  rw [mem_sectionSpace]
  constructor
  · intro h
    exact ⟨_, h, funext fun i => pad_off x i.property, funext (pad_val x)⟩
  · rintro ⟨y, hy, hz, rfl⟩
    exact (pad_restrict y (S := S) (fun i hi => congrFun hz ⟨i, hi⟩)).symm ▸ hy

theorem pad_integral_iff {L : Submodule ℚ (ι → ℚ)} (x : S → ℤ) :
    pad S x ∈ integralPoints L ↔ x ∈ integralPoints (sectionSpace L S) := by
  have he : (fun e => ((pad S x e : ℤ) : ℚ)) = pad S (fun e => (x e : ℚ)) := by
    funext e
    by_cases h : e ∈ S
    · change ((pad S x (⟨e, h⟩ : S) : ℤ) : ℚ) = pad S (fun f => (x f : ℚ)) (⟨e, h⟩ : S)
      rw [pad_val, pad_val]
    · rw [pad_off _ h, pad_off _ h, Int.cast_zero]
  change (fun e => ((pad S x e : ℤ) : ℚ)) ∈ L ↔ _
  rw [he, pad_mem_iff]
  rfl


end GroupOptimization.DeltaModularIP.Shared.Splitting

/-! # Clearing arbitrary private coordinates in a cap-one space -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Splitting

open Module Matrix Saturation Cap

variable {ι : Type} [Fintype ι] {n : ℕ} {J : Fin n → ι}
  {L : Submodule ℚ (ι → ℚ)}

private theorem injective_of_onto {K : Type} [Field K] (U : Submodule K (ι → K))
    (hd : finrank K U = n)
    (hs : Function.Surjective (fun x : U => fun i => x.val (J i))) :
    Function.Injective (fun x : U => fun i => x.val (J i)) := by
  let f := (LinearMap.funLeft K K J).comp U.subtype
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f)
    (by rw [hd, finrank_pi, Fintype.card_fin])).mpr hs

/-- Every assignment on the chosen basis has one integral extension.
The same evaluation is bijective on the saturated binary space. -/
theorem CoordinateBasis.bijective (hJ : CoordinateBasis L J) (hc : AtMost L 1) :
    Function.Bijective (fun x : integralPoints L => fun i => x.val (J i)) ∧
    Function.Bijective (fun x : modTwo L => fun i => x.val (J i)) := by
  obtain ⟨A, hA, hm⟩ := hJ
  obtain ⟨T, ht, he, hr⟩ := exists_rational_tu_chart hA hc hm
  have heval (i j : Fin n) : T i (J j) = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M => M i j) he
  have hinj : Function.Injective (fun x : L => fun i => x.val (J i)) := by
    apply injective_of_onto L hA.dim
    intro v
    refine ⟨⟨∑ i, v i • T.row i, L.sum_mem fun i _ => L.smul_mem _ (hr i)⟩, ?_⟩
    funext j
    change (∑ i, v i • T.row i) (J j) = v j
    simp [Finset.sum_apply, heval]
  obtain ⟨B, _, hb⟩ := integral_of_rational_tu ht
  have heval' (i j : Fin n) : B i (J j) = if i = j then 1 else 0 := by
    apply Int.cast_injective (α := ℚ)
    simpa [← hb] using heval i j
  have hs : Function.Surjective (fun x : integralPoints L => fun i => x.val (J i)) := by
    have hB (i : Fin n) : B.row i ∈ integralPoints L := by
      rw [← hb] at hr
      exact hr i
    intro v
    refine ⟨⟨∑ i, v i • B.row i,
      (integralPoints L).sum_mem fun i _ => (integralPoints L).smul_mem _ (hB i)⟩, ?_⟩
    funext j
    change (∑ i, v i • B.row i) (J j) = v j
    simp [Finset.sum_apply, heval']
  have hs₂ : Function.Surjective (fun x : modTwo L => fun i => x.val (J i)) := by
    intro v
    choose z hz using fun i => ZMod.intCast_surjective (v i)
    obtain ⟨x, hx⟩ := hs z
    exact ⟨reduce L x, funext fun i => (congrArg (Int.cast : ℤ → ZMod 2)
      (congrFun hx i)).trans (hz i)⟩
  refine ⟨⟨?_, hs⟩, injective_of_onto _ ((finrank_modTwo L).trans hA.dim) hs₂, hs₂⟩
  intro x y h
  apply toRational_injective L
  apply hinj
  funext i
  exact congrArg (Int.cast : ℤ → ℚ) (congrFun h i)

end GroupOptimization.DeltaModularIP.Shared.Splitting
