import GroupOptimization.Statements.GraphicMatroids
import GroupOptimization.Matroid.SplitterTheorem
import Mathlib.LinearAlgebra.Matrix.Dual

/-! # Cycle matroids, plane rotations and excluded minors -/

namespace GroupOptimization.GraphicMatroids

open Set GroupOptimization.BinaryMatroids
open GroupOptimization.Polyhedra (Digraph)
open scoped Classical

variable {α β : Type} {v e : ℕ}

theorem existsUnique_cycleMatroid (G : Digraph v e) : ∃! N, IsCycleMatroid G N :=
  exists_column_matroid _ univ

private theorem incidenceTU (G : Digraph v e) : Polyhedra.TotallyUnimodular G.incidence := by
  apply (Polyhedra.ghouilaHouri v e G.incidence).2.mpr
  intro s
  refine ⟨s, Finset.Subset.rfl, fun j ↦ ?_⟩
  simp [Matrix.transpose_apply, Polyhedra.Digraph.incidence, Finset.sum_sub_distrib,
    Polyhedra.Ternary, Finset.sum_ite_eq]
  split_ifs <;> decide

private theorem mapEmbedding_comp (M : Matroid α) (f : α ↪ β) {γ : Type} (g : β ↪ γ) :
    (M.mapEmbedding f).mapEmbedding g = M.mapEmbedding (f.trans g) := by
  apply Matroid.ext_indep
  · simp [image_image, Function.Embedding.trans]
  intro X hX
  have hsub : X ⊆ range (f.trans g) := by
    rw [Matroid.mapEmbedding_ground_eq, Matroid.mapEmbedding_ground_eq, image_image] at hX
    exact hX.trans (image_subset_range _ _)
  have hg : X ⊆ range g := fun x hx ↦ by
    obtain ⟨a, rfl⟩ := hsub hx
    exact ⟨f a, rfl⟩
  have hf : g ⁻¹' X ⊆ range f := fun b hb ↦ by
    obtain ⟨a, ha⟩ := hsub hb
    exact ⟨a, g.injective ha⟩
  simp only [Matroid.mapEmbedding_indep_iff, and_iff_left hf, and_iff_left hg,
    and_iff_left hsub]
  rfl

theorem graphic_mapEmbedding_iff (M : Matroid α) (f : α ↪ β) :
    Graphic (M.mapEmbedding f) ↔ Graphic M := by
  constructor
  · rintro ⟨v, e, G, N, label, hN, heq⟩
    have hr : range label = f '' M.E := by
      simpa only [Matroid.mapEmbedding_ground_eq, hN.1, image_univ] using congrArg Matroid.E heq
    have hs (i : Fin e) : ∃ x, f x = label i := by
      have hi : label i ∈ f '' M.E := hr ▸ mem_range_self i
      obtain ⟨x, _, hx⟩ := hi
      exact ⟨x, hx⟩
    choose g hg using hs
    let g' : Fin e ↪ α := ⟨g, fun i j hij ↦ label.injective <| (hg i).symm.trans ((congrArg f hij).trans (hg j))⟩
    refine ⟨v, e, G, N, g', hN, ?_⟩
    have he : g'.trans f = label := Function.Embedding.ext hg
    have hm : (N.mapEmbedding g').mapEmbedding f = M.mapEmbedding f := by
      rwa [mapEmbedding_comp, he]
    simpa only [Matroid.mapEmbedding, Matroid.comap_map f.injective] using
      congrArg (fun P : Matroid β ↦ P.comap f) hm
  · rintro ⟨v, e, G, N, label, hN, rfl⟩
    exact ⟨v, e, G, N, label.trans f, hN, (mapEmbedding_comp N label f).symm⟩

theorem cographic_mapEmbedding_iff (M : Matroid α) (f : α ↪ β) :
    Cographic (M.mapEmbedding f) ↔ Cographic M := by
  unfold Cographic
  simpa only [Matroid.mapEmbedding, Matroid.map_dual] using graphic_mapEmbedding_iff M.dual f

theorem planar_iff_of_graph_duality
    (h : ∀ (v e : ℕ) (G : Digraph v e) (N : Matroid (Fin e)), IsCycleMatroid G N →
      (PlanarGraph G ↔ Cographic N)) (M : Matroid α) :
    Planar M ↔ Graphic M ∧ Cographic M := by
  constructor
  · rintro ⟨v, e, G, hG, N, label, hN, rfl⟩
    exact ⟨⟨v, e, G, N, label, hN, rfl⟩,
      (cographic_mapEmbedding_iff N label).mpr ((h v e G N hN).mp hG)⟩
  · rintro ⟨⟨v, e, G, N, label, hN, rfl⟩, hM⟩
    exact ⟨v, e, G, (h v e G N hN).mpr ((cographic_mapEmbedding_iff N label).mp hM),
      N, label, hN, rfl⟩

private theorem mapSetEmbedding_eq (M : Matroid α) (f : M.E ↪ β) :
    M.mapSetEmbedding f = (M.restrictSubtype M.E).mapEmbedding f := by
  apply Matroid.ext_indep
  · simp
  intro X _
  simp only [Matroid.mapSetEmbedding_indep_iff, Matroid.mapEmbedding_indep_iff,
    Matroid.restrictSubtype_indep_iff]

theorem HasMinorCopy.dual {M : Matroid α} {N : Matroid β} :
    HasMinorCopy M N → HasMinorCopy M.dual N.dual := by
  rintro ⟨f, h⟩
  refine ⟨f, ?_⟩
  have hmap : (N.mapSetEmbedding f).dual = N.dual.mapSetEmbedding f := by
    rw [mapSetEmbedding_eq N f, mapSetEmbedding_eq N.dual f]
    simp only [Matroid.mapEmbedding, Matroid.map_dual, Matroid.restrictSubtype_dual]
    rfl
  obtain ⟨C, D, _, _, hd, he⟩ := h.exists_eq_contract_delete_disjoint
  exact ⟨D, C, by rw [← hmap, he, Matroid.dual_contract_delete, Matroid.contract_delete_comm _ hd.symm]⟩

theorem hasMinorCopy_dual_iff (M : Matroid α) (N : Matroid β) :
    HasMinorCopy M.dual N.dual ↔ HasMinorCopy M N :=
  ⟨fun h ↦ by simpa using h.dual, HasMinorCopy.dual⟩

/-- The cographic and planar obstruction lists follow by dualizing the graphic list. -/
theorem criteria_of_graphic_test {K₅ : Matroid (Fin 10)} {K₃₃ : Matroid (Fin 9)}
    (hG : ∀ (α : Type) [Fintype α] (M : Matroid α), Regular M →
      (Graphic M ↔ ¬ HasMinorCopy M K₅.dual ∧ ¬ HasMinorCopy M K₃₃.dual))
    [Fintype α] (M : Matroid α) (hr : Regular M) (hp : Planar M ↔ Graphic M ∧ Cographic M) :
    ExcludedMinorCriteria M K₅ K₃₃ := by
  have h := hG α M hr
  have h' := hG α M.dual (regular_dual hr)
  simp only [hasMinorCopy_dual_iff] at h'
  exact ⟨h, h', hp.trans <| (and_congr h h').trans and_comm⟩

section Incidence

open Matrix Submodule Module

private abbrev F := ZMod 2

/-- Incidence over the field, with the two contributions of a loop cancelling. -/
private abbrev inc (G : Digraph v e) : Matrix (Fin v) (Fin e) F :=
  G.incidence.map (fun z ↦ (z : F))

private theorem inc_apply (G : Digraph v e) (i : Fin v) (j : Fin e) :
    inc G i j = (if G.head j = i then 1 else 0) - (if G.tail j = i then 1 else 0) := by
  change ((G.incidence i j : ℤ) : F) = _
  unfold Polyhedra.Digraph.incidence
  split_ifs <;> decide

private theorem gradient (G : Digraph v e) (w : Fin v → F) (j : Fin e) :
    (inc G).vecMulLinear w j = w (G.head j) - w (G.tail j) := by
  simp only [vecMulLinear_apply, vecMul, dotProduct, inc_apply, mul_sub, Finset.sum_sub_distrib, mul_ite]
  simp

private abbrev Comp (G : Digraph v e) := Quot (G.joined univ)

private def compOf (G : Digraph v e) (x : Fin v) : Comp G := Quot.mk _ x

private theorem comp_edge (G : Digraph v e) (j : Fin e) :
    compOf G (G.tail j) = compOf G (G.head j) :=
  Quot.sound (.rel _ _ ⟨j, mem_univ _, rfl, rfl⟩)

private def compLift (G : Digraph v e) {T : Type} (f : Fin v → T)
    (h : ∀ j, f (G.tail j) = f (G.head j)) : Comp G → T :=
  Quot.lift f (by
    intro a b hab
    induction hab with
    | rel _ _ he => obtain ⟨j, _, rfl, rfl⟩ := he; exact h j
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij)

private def potentials (G : Digraph v e) :
    (Comp G → F) ≃ₗ[F] LinearMap.ker (inc G).vecMulLinear where
  toFun w := ⟨w ∘ compOf G, funext fun j ↦ by rw [gradient]; simp [comp_edge]⟩
  invFun w := compLift G w.val fun j ↦ by
    have h := congrFun w.property j
    rw [gradient, Pi.zero_apply, sub_eq_zero] at h
    exact h.symm
  left_inv w := funext fun x ↦ Quot.inductionOn x (fun _ ↦ rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem incidence_rank_add_components (G : Digraph v e) :
    (inc G).rank + Nat.card (Comp G) = v := by
  let := Fintype.ofFinite (Comp G)
  have h := (inc G).vecMulLinear.finrank_range_add_finrank_ker
  rw [← (potentials G).finrank_eq, ← Matrix.mulVecLin_transpose, ← Matrix.rank,
    Matrix.rank_transpose] at h
  simpa [Nat.card_eq_fintype_card] using h

theorem cycleMatroid_rank_add_components {G : Digraph v e} {N : Matroid (Fin e)}
    (h : IsCycleMatroid G N) : BinaryMatroids.rank N N.E + Nat.card (Comp G) = v := by
  rw [rank_columns h.2 Subset.rfl, h.1, image_univ, ← Matrix.rank_eq_finrank_span_cols]
  exact incidence_rank_add_components G

end Incidence

section Rotation

variable {G : Digraph v e} {ρ : Equiv.Perm (Dart e)}

private abbrev rev (d : Dart e) : Dart e := (d.1, !d.2)

private theorem rev_rev (d : Dart e) : rev (rev d) = d := by simp [rev]

private abbrev faceOf (G : Digraph v e) (ρ : Equiv.Perm (Dart e)) (d : Dart e) : Faces G ρ :=
  Sum.inl (Quotient.mk _ d)

private noncomputable abbrev faceId (G : Digraph v e) (ρ : Equiv.Perm (Dart e))
    (d : Dart e) := Finite.equivFin _ (faceOf G ρ d)

private theorem faceId_step (d : Dart e) :
    faceId G ρ ((faceStep ρ) d) = faceId G ρ d := by
  apply congrArg (Finite.equivFin _)
  apply congrArg Sum.inl
  exact Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left)

private theorem faceStep_apply (d : Dart e) : (faceStep ρ) d = ρ (rev d) := rfl

private theorem const_sameCycle {D T : Type} [Finite D] (σ : Equiv.Perm D) (f : D → T)
    (hf : ∀ d, f (σ d) = f d) {a b : D} (h : σ.SameCycle a b) : f a = f b := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => simpa only [pow_succ', Equiv.Perm.mul_apply, hf] using ih

private theorem primalComp_rev (G : Digraph v e) (d : Dart e) :
    compOf G (baseVertex G (rev d)) = compOf G (baseVertex G d) := by
  obtain ⟨j, _ | _⟩ := d
  · exact (comp_edge G j).symm
  · exact comp_edge G j

private theorem dualComp_rev (d : Dart e) :
    compOf (dualGraph G ρ) (faceId G ρ (rev d)) = compOf (dualGraph G ρ) (faceId G ρ d) := by
  obtain ⟨j, _ | _⟩ := d
  · exact (comp_edge (dualGraph G ρ) j).symm
  · exact comp_edge (dualGraph G ρ) j

private abbrev VertexStars (G : Digraph v e) (ρ : Equiv.Perm (Dart e)) :=
  ∀ d d', ρ.SameCycle d d' ↔ baseVertex G d = baseVertex G d'

private theorem vertex_rotate (h : VertexStars G ρ) (d : Dart e) :
    baseVertex G (ρ d) = baseVertex G d := (h _ _).mp Equiv.Perm.SameCycle.rfl.apply_left

private def faceComponent (h : VertexStars G ρ) : Faces G ρ → Comp G :=
  Sum.elim (Quotient.lift (fun d ↦ compOf G (baseVertex G d))
    (fun _ _ hab ↦ const_sameCycle (faceStep ρ) (fun d ↦ compOf G (baseVertex G d))
      (fun d ↦ by rw [faceStep_apply, vertex_rotate h, primalComp_rev]) hab))
    (fun x ↦ compOf G x.1)

private theorem dualComp_sameVertex (h : VertexStars G ρ) {a b : Dart e}
    (hab : baseVertex G a = baseVertex G b) :
    compOf (dualGraph G ρ) (faceId G ρ a) = compOf (dualGraph G ρ) (faceId G ρ b) := by
  apply const_sameCycle ρ (fun d ↦ compOf (dualGraph G ρ) (faceId G ρ d)) _ ((h a b).mpr hab)
  intro d
  have hd := faceId_step (G := G) (ρ := ρ) (rev d)
  rw [faceStep_apply, rev_rev] at hd
  exact (congrArg (compOf _) hd).trans (dualComp_rev d)

private noncomputable def vertexFace (G : Digraph v e) (ρ : Equiv.Perm (Dart e))
    (x : Fin v) : Faces G ρ :=
  if hx : ∃ d, baseVertex G d = x then faceOf G ρ hx.choose
  else Sum.inr ⟨x, fun d hd ↦ hx ⟨d, hd⟩⟩

private theorem vertexFace_dart (h : VertexStars G ρ) (d : Dart e) :
    compOf (dualGraph G ρ) (Finite.equivFin _ (vertexFace G ρ (baseVertex G d))) =
      compOf (dualGraph G ρ) (faceId G ρ d) := by
  have hd : ∃ d', baseVertex G d' = baseVertex G d := ⟨d, rfl⟩
  rw [vertexFace, dite_eq_left hd]
  exact dualComp_sameVertex h hd.choose_spec

private noncomputable def compToDual (h : VertexStars G ρ) : Comp G → Comp (dualGraph G ρ) :=
  compLift G (fun x ↦ compOf _ (Finite.equivFin _ (vertexFace G ρ x))) (fun j ↦
    (vertexFace_dart h (j, false)).trans <| (comp_edge _ j).trans (vertexFace_dart h (j, true)).symm)

private noncomputable def compFromDual (h : VertexStars G ρ) : Comp (dualGraph G ρ) → Comp G :=
  compLift _ (fun x ↦ faceComponent h ((Finite.equivFin _).symm x)) (fun j ↦ by
    change faceComponent h ((Finite.equivFin _).symm (faceId G ρ (j, false))) =
      faceComponent h ((Finite.equivFin _).symm (faceId G ρ (j, true)))
    simp only [faceId, Equiv.symm_apply_apply]
    exact comp_edge G j)

/-- Faces and vertices in one component of the rotation belong to one component
on both sides of the duality. Isolates correspond to the extra isolated faces. -/
private noncomputable def componentEquiv (h : VertexStars G ρ) :
    Comp G ≃ Comp (dualGraph G ρ) where
  toFun := compToDual h
  invFun := compFromDual h
  left_inv q := by
    induction q using Quot.inductionOn with
    | _ x =>
      change faceComponent h ((Finite.equivFin _).symm (Finite.equivFin _ (vertexFace G ρ x))) = _
      rw [Equiv.symm_apply_apply, vertexFace]
      split_ifs with hx
      · exact congrArg (compOf G) hx.choose_spec
      · rfl
  right_inv q := by
    induction q using Quot.inductionOn with
    | _ x =>
      obtain ⟨s, rfl⟩ := (Finite.equivFin (Faces G ρ)).surjective x
      change compToDual h (faceComponent h ((Finite.equivFin _).symm (Finite.equivFin _ s))) = _
      rw [Equiv.symm_apply_apply]
      rcases s with t | ⟨i, hi⟩
      · induction t using Quotient.inductionOn with
        | _ d => exact vertexFace_dart h d
      · change compOf _ (Finite.equivFin _ (vertexFace G ρ i)) = _
        rw [vertexFace, dite_eq_right (by rintro ⟨d, hd⟩; exact hi d hd)]
        rfl

theorem dualGraph_components_eq (h : VertexStars G ρ) :
    Nat.card (Quot ((dualGraph G ρ).joined univ)) = Nat.card (Quot (G.joined univ)) :=
  Nat.card_congr (componentEquiv h).symm

theorem planeRotation_rank_sum (h : IsPlaneRotation G ρ) :
    (inc G).rank + (inc (dualGraph G ρ)).rank = e := by
  have hp := incidence_rank_add_components G
  have hd := incidence_rank_add_components (dualGraph G ρ)
  have hc := dualGraph_components_eq h.1
  change Nat.card (Comp (dualGraph G ρ)) = Nat.card (Comp G) at hc
  have he := h.2
  change v + Nat.card (Faces G ρ) = e + 2 * Nat.card (Comp G) at he
  omega

open Matrix Submodule Module

/-- A primal potential sums to zero around every directed facial walk. -/
private theorem face_boundary (h : VertexStars G ρ) (p : Fin v → F) :
    (inc (dualGraph G ρ)).mulVecLin ((inc G).vecMulLinear p) = 0 := by
  ext i
  let q (d : Dart e) : F := if faceId G ρ d = i then 1 else 0
  let w (d : Dart e) : F := p (baseVertex G d)
  have heq (d : Dart e) : q ((faceStep ρ) d) * w ((faceStep ρ) d) = q d * w (rev d) := by
    have hq : q ((faceStep ρ) d) = q d := by unfold q; rw [faceId_step]
    rw [hq]
    simp only [w, faceStep_apply, vertex_rotate h]
  have hz : ∑ d : Dart e, q d * (w d - w (rev d)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    simpa only [heq] using (Equiv.sum_comp (faceStep ρ) (fun d ↦ q d * w d)).symm
  rw [Fintype.sum_prod_type] at hz
  simp only [Fintype.sum_bool] at hz
  change ∑ j, inc (dualGraph G ρ) i j * (inc G).vecMulLinear p j = 0
  rw [← hz]
  apply Finset.sum_congr rfl
  intro j _
  rw [inc_apply, gradient]
  change (q (j, true) - q (j, false)) * (p (G.head j) - p (G.tail j)) =
    q (j, _) * _ + q (j, _) * _
  simp [w, rev, baseVertex]
  ring

theorem planeRotation_cut_eq_dual_kernel (h : IsPlaneRotation G ρ) :
    LinearMap.range (inc G).vecMulLinear = LinearMap.ker (inc (dualGraph G ρ)).mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨p, rfl⟩
    exact face_boundary h.1 p
  have hd := (inc (dualGraph G ρ)).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_pi, Fintype.card_fin] at hd
  rw [← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose]
  have := planeRotation_rank_sum h
  omega

end Rotation

section DualRepresentation

open Matrix Module Submodule

variable {r s : ℕ} {M : Matroid (Fin e)}

private theorem indep_iff_supported_kernel (B : Matrix (Fin s) (Fin e) F) (X : Set (Fin e)) :
    LinearIndepOn F B.col X ↔ ∀ z ∈ LinearMap.ker B.mulVecLin,
      (∀ j ∉ X, z j = 0) → z = 0 := by
  classical
  have hsum (t : Finset (Fin e)) (z : Fin e → F) (hz : ∀ j ∉ t, z j = 0) :
      ∑ j ∈ t, z j • B.col j = B.mulVecLin z := by
    change _ = B *ᵥ z
    rw [← B.vecMul_transpose, vecMul_eq_sum]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hz j hj]
  constructor
  · intro hi z hz hs
    have hs' : ∀ j ∉ X.toFinset, z j = 0 := by simpa using hs
    have ht : (X.toFinset : Set _) ⊆ X := by simp
    have hzero := linearIndepOn_iff'.mp hi X.toFinset z ht ((hsum _ _ hs').trans hz)
    exact funext fun j ↦ if hj : j ∈ X.toFinset then hzero j hj else hs' j hj
  · intro hn
    apply linearIndepOn_iff''.mpr
    intro t z ht hs hz j hj
    have hker : z ∈ LinearMap.ker B.mulVecLin := (hsum t z hs).symm.trans hz
    exact congrFun (hn z hker (fun k hk ↦ hs _ fun hkt ↦ hk (ht hkt))) j

/-- For a full-ground representation, a set spans precisely when vanishing
on its columns forces a row-space vector to vanish everywhere. -/
private theorem spanning_iff_rows {A : Matrix (Fin r) (Fin e) F} (hE : M.E = univ)
    (hA : Represents A M) (Y : Set (Fin e)) : M.Spanning Y ↔
      ∀ z ∈ LinearMap.range A.vecMulLinear, (∀ j ∈ Y, z j = 0) → z = 0 := by
  have hY : Y ⊆ M.E := hE.symm ▸ subset_univ _
  have hin := Submodule.span_mono (R := F) (image_mono (f := A.col) hY)
  rw [Matroid.spanning_iff_eRk_le hY, ← Matroid.eRk_ground, ← cast_rank, ← cast_rank,
    Nat.cast_le, rank_columns hA Subset.rfl, rank_columns hA hY]
  constructor
  · rintro hd _ ⟨p, rfl⟩ hp
    have hk : span F (A.col '' Y) ≤ LinearMap.ker (dotProductEquiv F _ p) :=
      span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact hp j hj)
    rw [Submodule.eq_of_le_of_finrank_le hin hd] at hk
    exact funext fun j ↦ hk (subset_span ⟨j, hE.symm ▸ mem_univ _, rfl⟩)
  · intro hs
    apply Submodule.finrank_mono (span_le.mpr ?_)
    rintro _ ⟨j, _, rfl⟩
    by_contra hn
    obtain ⟨l, hlj, hl⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨p, rfl⟩ := (dotProductEquiv F _).surjective l
    exact hlj (congrFun (hs _ ⟨p, rfl⟩ (fun k hk ↦ hl (subset_span ⟨k, hk, rfl⟩))) j)

theorem represents_dual_of_range_eq_ker {A : Matrix (Fin r) (Fin e) F}
    {B : Matrix (Fin s) (Fin e) F} (hE : M.E = univ) (hA : Represents A M)
    (hAB : LinearMap.range A.vecMulLinear = LinearMap.ker B.mulVecLin) : Represents B M.dual := by
  intro X hX
  change X ⊆ M.E at hX
  rw [← Matroid.coindep_def, Matroid.coindep_iff_compl_spanning hX,
    spanning_iff_rows hE hA, indep_iff_supported_kernel, hAB, hE]
  simp

theorem IsCycleMatroid.plane_dual {G : Digraph v e} {ρ : Equiv.Perm (Dart e)}
    (hG : IsCycleMatroid G M) (hρ : IsPlaneRotation G ρ) :
    IsCycleMatroid (dualGraph G ρ) M.dual :=
  ⟨hG.1, represents_dual_of_range_eq_ker hG.1 hG.2 (planeRotation_cut_eq_dual_kernel hρ)⟩

theorem cographic_of_planarGraph {G : Digraph v e} (hG : IsCycleMatroid G M)
    (hp : PlanarGraph G) : Cographic M := by
  obtain ⟨ρ, hρ⟩ := hp
  exact ⟨_, _, dualGraph G ρ, M.dual, Function.Embedding.refl _, hG.plane_dual hρ,
    Matroid.map_id⟩

end DualRepresentation

section Signing

open Matrix Module Submodule

variable {r s w : ℕ} {N : Matroid (Fin e)} {G : Digraph v e} {H : Digraph w e}

private theorem binary_kernel_support (A : Matrix (Fin r) (Fin e) F) (z : Fin e → F) :
    A.mulVecLin z = colSum A.col {j | z j ≠ 0} := by
  classical
  change A *ᵥ z = _
  rw [← A.vecMul_transpose, vecMul_eq_sum]
  let S := ({j | z j ≠ 0} : Set _).toFinset
  have hs : colSum A.col {j | z j ≠ 0} = ∑ j ∈ S, A.col j := by
    unfold colSum
    apply Finset.sum_congr _ fun _ _ ↦ rfl
    ext; simp [S]
  rw [hs]
  calc
    ∑ j, z j • A.col j = ∑ j ∈ S, z j • A.col j := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro j _ hj
      have hz : z j = 0 := by simpa [S] using hj
      rw [hz, zero_smul]
    _ = _ := Finset.sum_congr rfl fun j hj ↦ by
      have h : z j ≠ 0 := by simpa [S] using hj
      rw [(by decide : ∀ a : F, a ≠ 0 → a = 1) _ h, one_smul]

private theorem kernel_unique {A : Matrix (Fin r) (Fin e) F} {B : Matrix (Fin s) (Fin e) F}
    (hE : N.E = univ) (hA : Represents A N) (hB : Represents B N) :
    LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin := by
  ext z
  change A.mulVecLin z = 0 ↔ B.mulVecLin z = 0
  rw [binary_kernel_support, binary_kernel_support]
  let S := {j | z j ≠ 0}
  have hS : S ⊆ N.E := hE.symm ▸ subset_univ _
  exact ((binaryCycles _ _ _ hA S).trans (and_iff_right hS)).symm.trans
    ((binaryCycles _ _ _ hB S).trans (and_iff_right hS))

theorem binary_cut_eq_dual_kernel {A : Matrix (Fin r) (Fin e) F} {B : Matrix (Fin s) (Fin e) F}
    (hE : N.E = univ) (hA : Represents A N) (hB : Represents B N.dual) :
    LinearMap.range A.vecMulLinear = LinearMap.ker B.mulVecLin := by
  let U := LinearMap.range A.vecMulLinear
  let Q := (Fin e → F) ⧸ U
  let b := (Module.finBasis F Q).equivFun
  let D := (b.toLinearMap.comp U.mkQ).toMatrix'
  have hD : U = LinearMap.ker D.mulVecLin := by
    ext z
    change z ∈ U ↔ D *ᵥ z = 0
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff _ b.injective]
    exact Submodule.Quotient.mk_eq_zero U |>.symm
  exact hD.trans (kernel_unique (N := N.dual) hE (represents_dual_of_range_eq_ker hE hA hD) hB)

private theorem both_ranks (hG : IsCycleMatroid G N) (hH : IsCycleMatroid H N.dual) :
    (G.incidence.map (Int.castRingHom ℚ)).rank + (inc H).rank = e := by
  have hq := (tuReduction _ _ (incidenceTU G) N).mpr hG.2
  have h₁ := rank_columns hq Subset.rfl
  have h₂ := rank_columns hH.2 Subset.rfl
  rw [hG.1, image_univ, ← rank_eq_finrank_span_cols] at h₁
  rw [hH.1, image_univ, ← rank_eq_finrank_span_cols] at h₂
  have hd := rank_dual N (X := N.E) Subset.rfl
  have hzero : BinaryMatroids.rank N ∅ = 0 := by simp [BinaryMatroids.rank]
  rw [sdiff_self, hzero, add_zero] at hd
  change BinaryMatroids.rank N.dual univ = (inc H).rank at h₂
  rw [hG.1, ncard_univ, Nat.card_fin] at hd
  change BinaryMatroids.rank N univ = (G.incidence.map (Int.castRingHom ℚ)).rank at h₁
  omega

private def signOn (S P : Finset (Fin e)) (j : Fin e) : ℤ :=
  if j ∈ P then 1 else if j ∈ S then -1 else 0

private theorem lift_binary_flow (G : Digraph v e) (z : Fin e → F)
    (hz : z ∈ LinearMap.ker (inc G).mulVecLin) :
    ∃ u : Fin e → ℤ, G.incidence *ᵥ u = 0 ∧
      ∀ j, (z j = 0 → u j = 0) ∧ (z j ≠ 0 → u j = 1 ∨ u j = -1) := by
  classical
  let S := ({j | z j ≠ 0} : Set _).toFinset
  obtain ⟨P, hP, hbal⟩ := (Polyhedra.ghouilaHouri _ _ _).1.mp (incidenceTU G) S
  refine ⟨signOn S P, ?_, fun j ↦ ?_⟩
  · funext i
    have hb := hbal i
    let a := ∑ j ∈ P, G.incidence i j
    let b := ∑ j ∈ S \ P, G.incidence i j
    have hab : ((a + b : ℤ) : F) = 0 := by
      have hs : a + b = ∑ j ∈ S, G.incidence i j := by
        dsimp only [a, b]
        rw [add_comm, Finset.sum_sdiff hP]
      rw [hs, Int.cast_sum]
      have hk := (binary_kernel_support (inc G) z).symm.trans hz
      have hki := congrFun hk i
      unfold colSum at hki
      rw [Finset.sum_apply] at hki
      exact (Finset.sum_congr (by ext j; simp [S]) (fun _ _ ↦ rfl)).trans hki
    change Polyhedra.Ternary (a - b) at hb
    have hcast : ((a - b : ℤ) : F) = 0 := by
      rw [Int.cast_sub]
      simpa only [Int.cast_add, sub_eq_add_neg, ZMod.neg_eq_self_mod_two] using hab
    have hzero : a - b = 0 := by
      rcases hb with hh | hh | hh
      · exact hh
      · rw [hh] at hcast; norm_num at hcast
      · rw [hh] at hcast; norm_num at hcast
    change ∑ j, G.incidence i j * signOn S P j = 0
    rw [← hzero]
    change _ = (∑ j ∈ P, G.incidence i j) - ∑ j ∈ S \ P, G.incidence i j
    have he (j : Fin e) : G.incidence i j * signOn S P j =
        (if j ∈ P then G.incidence i j else 0) -
        (if j ∈ S \ P then G.incidence i j else 0) := by
      by_cases hp : j ∈ P <;> by_cases hs : j ∈ S <;> simp [signOn, hp, hs]
    have hfilter (T : Finset (Fin e)) : Finset.univ.filter (· ∈ T) = T := by ext; simp
    simp only [he, Finset.sum_sub_distrib, ← Finset.sum_filter, hfilter]
  · constructor
    · intro hx
      have hS : j ∉ S := by simp [S,hx]
      have hp : j ∉ P := fun hj ↦ hS (hP hj)
      simp [signOn, hS, hp]
    · intro hx
      have hS : j ∈ S := by simpa [S]
      by_cases hj : j ∈ P <;> simp [signOn, hS, hj]

private abbrev qinc (G : Digraph v e) := G.incidence.map (Int.castRingHom ℚ)

private theorem qinc_apply (G : Digraph v e) (i : Fin v) (j : Fin e) :
    qinc G i j = (if G.head j = i then 1 else 0) - (if G.tail j = i then 1 else 0) := by
  change ((G.incidence i j : ℤ) : ℚ) = _
  unfold Polyhedra.Digraph.incidence
  split_ifs <;> norm_num

private structure CirculationRows (G : Digraph v e) (H : Digraph w e) where
  rows : Matrix (Fin w) (Fin e) ℚ
  cycle (i) : (qinc G).mulVecLin (rows.row i) = 0
  mag (i j) : |rows i j| = |qinc H i j|

private theorem exists_circulationRows (hG : IsCycleMatroid G N) (hH : IsCycleMatroid H N.dual) :
    Nonempty (CirculationRows G H) := by
  have hker := binary_cut_eq_dual_kernel (N := N.dual) hH.1 hH.2
    (show Represents (inc G) N.dual.dual by simpa using hG.2)
  have hrow (x : Fin w) : (inc H).row x ∈ LinearMap.ker (inc G).mulVecLin := by
    rw [← hker]
    exact ⟨Pi.single x 1, by ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.row]⟩
  choose C hC hs using fun x ↦ lift_binary_flow G ((inc H).row x) (hrow x)
  refine ⟨⟨(fun x j ↦ (C x j : ℚ)), fun x ↦ ?_, fun x j ↦ ?_⟩⟩
  · funext i
    have he := (Int.castRingHom ℚ).map_mulVec G.incidence (C x) i
    rw [hC x] at he
    exact he.symm.trans (by simp)
  · have ht := hs x j
    change |((C x j : ℤ) : ℚ)| = _
    change ((inc H x j = 0 → _) ∧ (inc H x j ≠ 0 → _)) at ht
    rw [inc_apply] at ht
    rw [qinc_apply]
    split_ifs at * <;> norm_num at * <;>
      first | simp [ht] | rcases ht with ht | ht <;> simp [ht]

namespace CirculationRows

variable (B : CirculationRows G H)

private theorem off_entry {i j} (ht : H.tail j ≠ i) (hh : H.head j ≠ i) : B.rows i j = 0 :=
  abs_eq_zero.mp (by rw [B.mag, qinc_apply]; simp [ht, hh])

private theorem loop_entry {i j} (h : H.tail j = H.head j) : B.rows i j = 0 :=
  abs_eq_zero.mp (by rw [B.mag, qinc_apply, h]; simp)

private theorem endpoints_sum (p : Fin w → ℚ) {j : Fin e} (hj : H.tail j ≠ H.head j) :
    B.rows.vecMulLinear p j = p (H.tail j) * B.rows (H.tail j) j +
      p (H.head j) * B.rows (H.head j) j := by
  change (∑ i, p i * B.rows i j) = _
  rw [← Finset.sum_pair (f := fun i ↦ p i * B.rows i j) hj]
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro i _ hi
  have h : i ≠ H.tail j ∧ i ≠ H.head j := by simpa using hi
  rw [B.off_entry h.1.symm h.2.symm, mul_zero]

private theorem abs_on_edge (p : Fin w → ℚ) (hp : p ∈ LinearMap.ker B.rows.vecMulLinear)
    (j : Fin e) : |p (H.tail j)| = |p (H.head j)| := by
  by_cases hj : H.tail j = H.head j
  · rw [hj]
  have he := congrFun hp j
  rw [B.endpoints_sum p hj, Pi.zero_apply, add_eq_zero_iff_eq_neg] at he
  have ht : |B.rows (H.tail j) j| = 1 := by rw [B.mag, qinc_apply]; simp [Ne.symm hj]
  have hh : |B.rows (H.head j) j| = 1 := by rw [B.mag, qinc_apply]; simp [hj]
  simpa only [abs_mul, abs_neg, ht, hh, mul_one] using congrArg abs he

private theorem dependency (hG : IsCycleMatroid G N) (hH : IsCycleMatroid H N.dual) :
    ∃ p ∈ LinearMap.ker B.rows.vecMulLinear, ∀ i, |p i| = 1 := by
  classical
  let := Fintype.ofFinite (Comp H)
  let K := LinearMap.ker B.rows.vecMulLinear
  let eval : K →ₗ[ℚ] (Comp H → ℚ) := (LinearMap.funLeft ℚ ℚ Quot.out).comp K.subtype
  have habs (p : K) (i : Fin w) : |p.val (compOf H i).out| = |p.val i| := by
    let a := compLift H (fun j ↦ |p.val j|) (B.abs_on_edge _ p.property)
    exact congrArg a (Quot.out_eq (compOf H i))
  have hinj : Function.Injective eval := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro p hp
    apply Subtype.ext
    funext i
    have hpi := congrFun hp (compOf H i)
    have ha := habs p i
    change p.val (compOf H i).out = 0 at hpi
    exact abs_eq_zero.mp (ha.symm.trans (by rw [hpi, abs_zero]))
  have hle : span ℚ (range B.rows.row) ≤ LinearMap.ker (qinc G).mulVecLin :=
    span_le.mpr (by rintro _ ⟨i, rfl⟩; exact B.cycle i)
  have hdim := Submodule.finrank_mono hle
  rw [← Matrix.rank_eq_finrank_span_row] at hdim
  have hg := (qinc G).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_pi, Fintype.card_fin] at hg
  have hb := B.rows.vecMulLinear.finrank_range_add_finrank_ker
  have hrB : finrank ℚ (LinearMap.range B.rows.vecMulLinear) = B.rows.rank := by
    rw [← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose]
  rw [hrB, Module.finrank_pi, Fintype.card_fin] at hb
  have hdimK : finrank ℚ K = Fintype.card (Comp H) := by
    have hlow := incidence_rank_add_components H
    rw [Nat.card_eq_fintype_card] at hlow
    have hsum := both_ranks hG hH
    change (qinc G).rank + _ = _ at hsum
    have hu := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi] at hu
    change B.rows.rank + finrank ℚ K = w at hb
    omega
  obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := eval) (by simpa only [Module.finrank_pi] using hdimK)).mp hinj (fun _ ↦ 1)
  refine ⟨p.val, p.property, fun i ↦ ?_⟩
  have hpi : p.val (compOf H i).out = 1 := congrFun hp _
  rw [← habs p i, hpi, abs_one]

end CirculationRows

/-- Simultaneously orient the two graphs so that every signed star of the dual
is an integral circulation in the primal. Reversing an edge preserves its ID. -/
private theorem oriented_dual (hG : IsCycleMatroid G N) (hH : IsCycleMatroid H N.dual) :
    ∃ H' : Digraph w e, IsCycleMatroid H' N.dual ∧ ∀ i, (qinc G).mulVecLin ((qinc H').row i) = 0 := by
  classical
  obtain ⟨B⟩ := exists_circulationRows hG hH
  obtain ⟨p, hp, hpabs⟩ := B.dependency hG hH
  let keep (j : Fin e) := p (H.head j) * B.rows (H.head j) j = 1
  let H' : Digraph w e := ⟨fun j ↦ if keep j then H.tail j else H.head j,
    fun j ↦ if keep j then H.head j else H.tail j⟩
  have he : inc H' = inc H := by
    ext i j
    simp only [inc_apply, H']
    by_cases hd : keep j <;> simp [hd, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]
  refine ⟨H', ⟨hH.1, ?_⟩, fun i ↦ ?_⟩
  · change Represents (inc H') N.dual
    rw [he]; exact hH.2
  case refine_2 =>
   have hc (i : Fin w) (j : Fin e) : qinc H' i j = p i * B.rows i j := by
    by_cases ht : H.tail j = H.head j
    · rw [B.loop_entry ht, mul_zero, qinc_apply]
      simp [H', ht]
    have hs : p (H.tail j) * B.rows (H.tail j) j + p (H.head j) * B.rows (H.head j) j = 0 := by
      simpa only [B.endpoints_sum p ht, Pi.zero_apply] using congrFun hp j
    have hh : |p (H.head j) * B.rows (H.head j) j| = |(1 : ℚ)| := by
      rw [abs_mul, hpabs, B.mag, qinc_apply]; simp [ht]
    rcases abs_eq_abs.mp hh with hh | hh
    · have hk : keep j := hh
      rw [qinc_apply]
      by_cases h₁ : H.head j = i
      · subst i; simp [H', hk, ht, hh]
      by_cases h₂ : H.tail j = i
      · subst i; simp [H', hk, h₁]; linarith
      simp [H', hk, h₁, h₂, B.off_entry h₂ h₁]
    · have hk : ¬ keep j := by unfold keep; linarith
      rw [qinc_apply]
      by_cases h₁ : H.head j = i
      · subst i; simp [H', hk, ht, hh]
      by_cases h₂ : H.tail j = i
      · subst i; simp [H', hk, h₁]; linarith
      simp [H', hk, h₁, h₂, B.off_entry h₂ h₁]
   have hi : (qinc H').row i = p i • B.rows.row i := funext (hc i)
   rw [hi, map_smul, B.cycle, smul_zero]

private abbrev corner (G : Digraph v e) (H : Digraph w e) (d : Dart e) :=
  (baseVertex G d, baseVertex H d)

private abbrev oppositeCorner (G : Digraph v e) (H : Digraph w e) (d : Dart e) :=
  (baseVertex G d, baseVertex H (rev d))

private theorem corner_count (h : ∀ i, (qinc G).mulVecLin ((qinc H).row i) = 0)
    (p : Fin v × Fin w) : Fintype.card {d // corner G H d = p} =
      Fintype.card {d // oppositeCorner G H d = p} := by
  classical
  rcases p with ⟨x, y⟩
  let b (i j : Fin v) : ℚ := if i = j then 1 else 0
  let c (i j : Fin w) : ℚ := if i = j then 1 else 0
  have count (f : Dart e → Fin v × Fin w) :
      (Fintype.card {d // f d = (x,y)} : ℚ) = ∑ d, b (f d).1 x * c (f d).2 y := by
    rw [Fintype.card_subtype]
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Prod.ext_iff, b, c]
    split_ifs <;> simp_all
  apply Nat.cast_injective (R := ℚ)
  rw [count, count, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hz := congrFun (h y) x
  change ∑ j, qinc G x j * qinc H y j = 0 at hz
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib, ← hz]
  apply Finset.sum_congr rfl
  intro j _
  simp only [qinc_apply]
  change (b (G.head j) x * c (H.head j) y + b (G.tail j) x * c (H.tail j) y) -
      (b (G.head j) x * c (H.tail j) y + b (G.tail j) x * c (H.head j) y) =
    (b (G.head j) x - b (G.tail j) x) * (c (H.head j) y - c (H.tail j) y)
  ring

private theorem preRotation (hG : IsCycleMatroid G N) (hH : IsCycleMatroid H N.dual) :
    ∃ (H' : Digraph w e) (ρ : Equiv.Perm (Dart e)), IsCycleMatroid H' N.dual ∧
      (∀ d, baseVertex G (ρ d) = baseVertex G d) ∧
      (∀ d, baseVertex H' ((faceStep ρ) d) = baseVertex H' d) := by
  classical
  obtain ⟨H', hH', h⟩ := oriented_dual hG hH
  let l (p : Fin v × Fin w) : {d // oppositeCorner G H' d = p} ≃ {d // corner G H' d = p} :=
    Fintype.equivOfCardEq (corner_count h p).symm
  let ρ := Equiv.ofFiberEquiv l
  have hd (d : Dart e) : corner G H' (ρ d) = oppositeCorner G H' d :=
    Equiv.ofFiberEquiv_map l d
  refine ⟨H', ρ, hH', fun d ↦ congrArg Prod.fst (hd d), fun d ↦ ?_⟩
  rw [faceStep_apply]
  simpa only [oppositeCorner, rev_rev] using congrArg Prod.snd (hd (rev d))

end Signing

section OrbitSurgery

open Matrix Module Submodule

variable {D : Type} [Finite D]

private abbrev Orbit (σ : Equiv.Perm D) := Quotient (Equiv.Perm.SameCycle.setoid σ)
private noncomputable abbrev nOrb (σ : Equiv.Perm D) := Nat.card (Orbit σ)
private abbrev IsoVertex (G : Digraph v e) := {x : Fin v // ∀ d : Dart e, baseVertex G d ≠ x}

private def invSpace (σ : Equiv.Perm D) : Submodule F (D → F) where
  carrier := {p | ∀ d, p (σ d) = p d}
  zero_mem' _ := rfl
  add_mem' := fun hp hq d ↦ congrArg₂ (· + ·) (hp d) (hq d)
  smul_mem' := fun c _ hp d ↦ congrArg (c • ·) (hp d)

private theorem dim_inv (σ : Equiv.Perm D) : finrank F (invSpace σ) = nOrb σ := by
  let b : (Orbit σ → F) ≃ₗ[F] invSpace σ :=
    { toFun := fun p ↦ ⟨fun d ↦ p ⟦d⟧, fun _ ↦ congrArg p (Quotient.sound Equiv.Perm.SameCycle.rfl.apply_left)⟩
      invFun := fun p ↦ Quotient.lift p.val (fun _ _ ↦ const_sameCycle σ p.val p.property)
      left_inv := fun _ ↦ funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let := Fintype.ofFinite (Orbit σ)
  rw [← b.finrank_eq, Module.finrank_pi, nOrb, Nat.card_eq_fintype_card]

private theorem dim_map_inf {A B : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup B] [Module F B] (U : Submodule F A) (f : A →ₗ[F] B) :
    finrank F (U.map f) + finrank F (U ⊓ LinearMap.ker f : Submodule F A) = finrank F U := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker f)
  rw [dim_sup_ker] at h
  omega

private theorem inv_swap {a b : D} [DecidableEq D] {T : Type} (p : D → T)
    (h : p a = p b) (x : D) : p (Equiv.swap a b x) = p x := by
  by_cases ha : x = a
  · simpa [ha] using h.symm
  by_cases hb : x = b
  · simpa [hb] using h
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- A transposition loses at most one orbit, since the old invariant functions
which agree on its two arguments remain invariant. -/
private theorem orbit_swap_bound (σ : Equiv.Perm D) (a b : D) [DecidableEq D] :
    nOrb σ ≤ nOrb (Equiv.swap a b * σ) + 1 := by
  let ev := LinearMap.proj (R := F) (φ := fun _ : D ↦ F)
  let L : (D → F) →ₗ[F] F := ev a - ev b
  have hle : invSpace σ ⊓ LinearMap.ker L ≤ invSpace (Equiv.swap a b * σ) := by
    intro p hp d
    have h : p a - p b = 0 := hp.2
    exact (inv_swap p (sub_eq_zero.mp h) (σ d)).trans (hp.1 d)
  have h := dim_map_inf (invSpace σ) L
  have h₁ := Submodule.finrank_mono hle
  have h₂ := Submodule.finrank_le ((invSpace σ).map L)
  rw [Module.finrank_self] at h₂
  rw [dim_inv] at h h₁
  omega

private theorem swap_joins [DecidableEq D] {σ : Equiv.Perm D} {a b : D} (hab : ¬ σ.SameCycle a b)
    {p : D → F} (hp : p ∈ invSpace (Equiv.swap a b * σ)) : p a = p b := by
  classical
  let := Fintype.ofFinite D
  let t (d : D) := if σ.SameCycle a d then p (Equiv.swap a b d) else 0
  let z (d : D) := if σ.SameCycle a d then p d else 0
  have heq (d : D) : t (σ d) = z d := by
    have h : p (Equiv.swap a b (σ d)) = p d := hp d
    simp only [t, z, Equiv.Perm.sameCycle_apply_right, h]
  have hsum : ∑ d, t d = ∑ d, z d := by
    simpa only [heq] using (Equiv.sum_comp σ t).symm
  have he (d : D) : t d - z d = if d = a then p b - p a else 0 := by
    by_cases ha : d = a
    · simp [ha, t, z, Equiv.Perm.SameCycle.refl]
    by_cases hb : d = b
    · simp [hb, t, z, hab, show b ≠ a by simpa [hb] using ha]
    simp [t, z, ha, Equiv.swap_apply_of_ne_of_ne ha hb]
  have hz := sub_eq_zero.mpr hsum
  rw [← Finset.sum_sub_distrib] at hz
  have hb : p b - p a = 0 := by simpa [he] using hz
  exact (sub_eq_zero.mp hb).symm

private theorem orbit_swap_lt [DecidableEq D] {σ : Equiv.Perm D} {a b : D} (h : ¬ σ.SameCycle a b) :
    nOrb (Equiv.swap a b * σ) < nOrb σ := by
  classical
  rw [← dim_inv, ← dim_inv]
  apply Submodule.finrank_strictMono
  apply lt_of_le_of_ne
  · intro p hp d
    exact (inv_swap p (swap_joins h hp) (σ d)).symm.trans (hp d)
  · intro heq
    let p (d : D) : F := if σ.SameCycle a d then 1 else 0
    have hp : p ∈ invSpace σ := fun d ↦ by simp [p, Equiv.Perm.sameCycle_apply_right]
    have he := swap_joins h (heq.symm ▸ hp)
    simpa [p, h, Equiv.Perm.SameCycle.refl] using he

private theorem complete_stars (G : Digraph v e) (ρ : Equiv.Perm (Dart e))
    (hρ : ∀ d, baseVertex G (ρ d) = baseVertex G d) :
    ∃ τ : Equiv.Perm (Dart e), VertexStars G τ ∧
      nOrb (faceStep ρ) + nOrb τ ≤ nOrb (faceStep τ) + nOrb ρ := by
  classical
  by_cases h : ∀ a b, baseVertex G a = baseVertex G b → ρ.SameCycle a b
  · exact ⟨ρ, fun a b ↦ ⟨const_sameCycle _ _ hρ, h a b⟩, le_rfl⟩
  push Not at h
  obtain ⟨a, b, hab, hc⟩ := h
  let σ := Equiv.swap a b * ρ
  have hσ (d : Dart e) : baseVertex G (σ d) = baseVertex G d :=
    (inv_swap (baseVertex G) hab (ρ d)).trans (hρ d)
  have hlt : nOrb σ < nOrb ρ := orbit_swap_lt hc
  obtain ⟨τ, hτ, hle⟩ := complete_stars G σ hσ
  have hf := orbit_swap_bound (faceStep ρ) a b
  change nOrb (faceStep ρ) ≤ nOrb (faceStep σ) + 1 at hf
  exact ⟨τ, hτ, by omega⟩
termination_by nOrb ρ
decreasing_by exact hlt

private theorem orbit_add_isolates {G : Digraph v e} {ρ : Equiv.Perm (Dart e)} (h : VertexStars G ρ) :
    nOrb ρ + Nat.card (IsoVertex G) = v := by
  let f : Orbit ρ → Fin v := Quotient.lift (baseVertex G) fun a b hab ↦ (h a b).mp hab
  have hf : Function.Injective f := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ a => induction b using Quotient.inductionOn with
             | _ b => exact fun he ↦ Quotient.sound ((h a b).mpr he)
  let g : Orbit ρ ⊕ IsoVertex G → Fin v := Sum.elim f Subtype.val
  have hne (q : Orbit ρ) (x : IsoVertex G) : f q ≠ x.val :=
    Quotient.inductionOn q fun d ↦ x.property d
  have hg : Function.Bijective g := by
    constructor
    · rintro (a|a) (b|b) he
      · exact congrArg Sum.inl (hf he)
      · exact (hne a b he).elim
      · exact (hne b a he.symm).elim
      · exact congrArg Sum.inr (Subtype.ext he)
    · intro x
      by_cases hx : ∃ d, baseVertex G d = x
      · obtain ⟨d, rfl⟩ := hx
        exact ⟨Sum.inl ⟦d⟧, rfl⟩
      · exact ⟨Sum.inr ⟨x, fun d hd ↦ hx ⟨d, hd⟩⟩, rfl⟩
  simpa [nOrb, Nat.card_sum] using Nat.card_congr (Equiv.ofBijective g hg)

end OrbitSurgery

section Whitney

open Matrix Module Submodule

variable {w : ℕ}

private def edgeDiff (e : ℕ) : (Dart e → F) →ₗ[F] (Fin e → F) where
  toFun p j := p (j, true) - p (j, false)
  map_add' p q := funext fun j ↦ by dsimp; abel
  map_smul' c p := funext fun j ↦ by simp [mul_sub]

private theorem diff_ker (p : Dart e → F) :
    p ∈ LinearMap.ker (edgeDiff e) ↔ ∀ d, p (rev d) = p d := by
  constructor
  · intro hp d
    obtain ⟨j, _ | _⟩ := d
    · exact sub_eq_zero.mp (congrFun hp j)
    · exact (sub_eq_zero.mp (congrFun hp j)).symm
  · intro hp
    exact funext (fun j ↦ sub_eq_zero.mpr (hp (j, false)))

private abbrev cuts (ρ : Equiv.Perm (Dart e)) := (invSpace ρ).map (edgeDiff e)

private theorem diff_balance (ρ : Equiv.Perm (Dart e)) :
    finrank F (cuts ρ) + nOrb (faceStep ρ) = finrank F (cuts (faceStep ρ)) + nOrb ρ := by
  have hk : invSpace ρ ⊓ LinearMap.ker (edgeDiff e) = invSpace (faceStep ρ) ⊓ LinearMap.ker (edgeDiff e) := by
    ext p
    constructor
    · rintro ⟨hρ, h⟩
      exact ⟨fun d ↦ (hρ (rev d)).trans ((diff_ker p).mp h d), h⟩
    · rintro ⟨hρ, h⟩
      refine ⟨fun d ↦ ?_, h⟩
      have hd := hρ (rev d)
      change p (ρ (rev (rev d))) = p (rev d) at hd
      rw [rev_rev] at hd
      exact hd.trans ((diff_ker p).mp h d)
  have h₁ := dim_map_inf (invSpace ρ) (edgeDiff e)
  have h₂ := dim_map_inf (invSpace (faceStep ρ)) (edgeDiff e)
  rw [hk, dim_inv] at h₁
  rw [dim_inv] at h₂
  change finrank F ((invSpace ρ).map _) + _ = finrank F ((invSpace (faceStep ρ)).map _) + _
  omega

private theorem cuts_orthogonal (ρ : Equiv.Perm (Dart e)) :
    finrank F (cuts ρ) + finrank F (cuts (faceStep ρ)) ≤ e := by
  let E := dotProductEquiv F (Fin e)
  have hle : (cuts (faceStep ρ)).map E.toLinearMap ≤ (cuts ρ).dualAnnihilator := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨p, hp, rfl⟩
    have h (d : Dart e) : q ((faceStep ρ) d) * p ((faceStep ρ) d) = q d * p (rev d) :=
      congrArg₂ (· * ·) (hq d) (hp (rev d))
    have hz : ∑ d : Dart e, q d * (p d - p (rev d)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      simpa only [h] using (Equiv.sum_comp (faceStep ρ) (fun d ↦ q d * p d)).symm
    rw [Fintype.sum_prod_type] at hz
    simp only [Fintype.sum_bool] at hz
    change ∑ j, (q (j, true) - q (j, false)) * (p (j, true) - p (j, false)) = 0
    rw [← hz]
    apply Finset.sum_congr rfl
    intro j _
    change _ = q (j, true) * (p (j, true) - p (j, false)) + q (j, false) * (p (j, false) - p (j, true))
    ring
  have h := Submodule.finrank_mono hle
  rw [LinearEquiv.finrank_map_eq] at h
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (cuts ρ)
  rw [Module.finrank_pi, Fintype.card_fin] at hd
  omega

private theorem incidence_le_cuts {G : Digraph v e} {ρ : Equiv.Perm (Dart e)}
    (h : ∀ d, baseVertex G (ρ d) = baseVertex G d) : (inc G).rank ≤ finrank F (cuts ρ) := by
  have hle : LinearMap.range (inc G).vecMulLinear ≤ cuts ρ := by
    rintro _ ⟨p, rfl⟩
    exact ⟨p ∘ baseVertex G, fun d ↦ congrArg p (h d), funext fun j ↦ (gradient G p j).symm⟩
  have hh := Submodule.finrank_mono hle
  rwa [← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose] at hh

private theorem fullRank {G : Digraph v e} {N : Matroid (Fin e)} (hG : IsCycleMatroid G N) :
    BinaryMatroids.rank N N.E = (inc G).rank := by
  rw [rank_columns hG.2 Subset.rfl, hG.1, image_univ, ← Matrix.rank_eq_finrank_span_cols]

private theorem binary_ranks {G : Digraph v e} {H : Digraph w e} {N : Matroid (Fin e)}
    (hG : IsCycleMatroid G N) (hH : IsCycleMatroid H N.dual) : (inc G).rank + (inc H).rank = e := by
  have hd := rank_dual N (X := N.E) Subset.rfl
  have he : BinaryMatroids.rank N ∅ = 0 := by simp [BinaryMatroids.rank]
  rw [Set.sdiff_self, he, add_zero] at hd
  have hs : N.E.ncard = e := by simp [hG.1]
  rw [← fullRank hG, ← fullRank hH]
  change BinaryMatroids.rank N N.E + BinaryMatroids.rank N.dual N.E = e
  omega

private theorem euler_upper {G : Digraph v e} {ρ : Equiv.Perm (Dart e)} (h : VertexStars G ρ) :
    v + Nat.card (Faces G ρ) ≤ e + 2 * Nat.card (Comp G) := by
  have hle : LinearMap.range (inc G).vecMulLinear ≤ LinearMap.ker (inc (dualGraph G ρ)).mulVecLin := by
    rintro _ ⟨p,rfl⟩
    exact face_boundary h p
  have hd := Submodule.finrank_mono hle
  rw [← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose] at hd
  have hsum := (inc (dualGraph G ρ)).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_pi, Fintype.card_fin] at hsum
  have h₁ := incidence_rank_add_components G
  have h₂ := incidence_rank_add_components (dualGraph G ρ)
  have hc := dualGraph_components_eq h
  change Nat.card (Comp (dualGraph G ρ)) = Nat.card (Comp G) at hc
  omega

/-- An abstract dual supplies a permutation with prescribed vertex and face
labels. Completing the vertex stars attains the spherical Euler equality. -/
private theorem planar_of_labelled_dual {G : Digraph v e} {H : Digraph w e} {N : Matroid (Fin e)}
    (hG : IsCycleMatroid G N) (hH : IsCycleMatroid H N.dual) : PlanarGraph G := by
  obtain ⟨H', ρ, hH', hp, hq⟩ := preRotation hG hH
  have h₁ := incidence_le_cuts hp
  have h₂ := incidence_le_cuts hq
  have h₃ := cuts_orthogonal ρ
  have h₄ := binary_ranks hG hH'
  have hd := diff_balance ρ
  obtain ⟨τ, hτ, hle⟩ := complete_stars G ρ hp
  refine ⟨τ, hτ, le_antisymm (euler_upper hτ) ?_⟩
  have hstars := orbit_add_isolates hτ
  have hr := incidence_rank_add_components G
  change e + 2 * Nat.card (Comp G) ≤ v + Nat.card (Faces G τ)
  have hf : Nat.card (Faces G τ) = nOrb (faceStep τ) + Nat.card (IsoVertex G) :=
    Nat.card_sum ..
  omega

theorem planarGraph_of_cographic {G : Digraph v e} {N : Matroid (Fin e)}
    (hG : IsCycleMatroid G N) (hc : Cographic N) : PlanarGraph G := by
  obtain ⟨w, n, H, L, l, hL, hmap⟩ := hc
  have hl : range l = (univ : Set (Fin e)) := by
    simpa only [Matroid.mapEmbedding_ground_eq, hL.1, image_univ, Matroid.dual_ground, hG.1]
      using congrArg Matroid.E hmap
  let f := Equiv.ofBijective l ⟨l.injective, range_eq_univ.mp hl⟩
  apply planar_of_labelled_dual hG (H := H.select f.symm)
  refine ⟨hG.1, fun X _ ↦ ?_⟩
  rw [← hmap, Matroid.mapEmbedding_indep_iff, and_iff_left (hl.symm ▸ subset_univ _),
    hL.2 _ (hL.1.symm ▸ subset_univ _)]
  change LinearIndepOn F (inc H).col (l ⁻¹' X) ↔ LinearIndepOn F ((inc H).col ∘ f.symm) X
  have he : f.symm '' X = l ⁻¹' X := f.image_symm_eq_preimage X
  rw [← he]
  exact ⟨fun h ↦ h.comp_of_image f.symm.injective.injOn, fun h ↦ h.image_of_comp _ _⟩

theorem planarDuality : PlanarDuality := fun _ _ _ _ hG ↦
  ⟨⟨cographic_of_planarGraph hG, planarGraph_of_cographic hG⟩, fun _ ↦ hG.plane_dual⟩

theorem planar_iff_graphic_cographic (M : Matroid α) : Planar M ↔ Graphic M ∧ Cographic M :=
  planar_iff_of_graph_duality (fun v e G N h ↦ (planarDuality v e G N h).1) M

end Whitney

section GraphicMinors

open Matrix Module Submodule

variable {I J V W : Type}

/-- Components formed by an arbitrary subset of the labelled edges. -/
private abbrev Blocks (t h : I → V) (S : Set I) :=
  Quot (fun a b : V ↦ ∃ j ∈ S, t j = a ∧ h j = b)

private abbrev block {t h : I → V} (S : Set I) (a : V) : Blocks t h S := Quot.mk _ a

private theorem block_edge {t h : I → V} {S : Set I} {j : I} (hj : j ∈ S) :
    block (t := t) (h := h) S (t j) = block S (h j) :=
  Quot.sound ⟨j, hj, rfl, rfl⟩

private def blockLift {T : Type} {t h : I → V} {S : Set I} (p : V → T)
    (hp : ∀ j ∈ S, p (t j) = p (h j)) : Blocks t h S → T :=
  Quot.lift p (by rintro _ _ ⟨j, hj, rfl, rfl⟩; exact hp j hj)

private def blocks_reindex (t h : I → V) (f : J → I) (g : V ≃ W) (S : Set J) :
    Blocks (g ∘ t ∘ f) (g ∘ h ∘ f) S ≃ Blocks t h (f '' S) where
  toFun := blockLift (fun w ↦ block _ (g.symm w)) (fun j hj ↦ by
    simpa only [Function.comp_apply, g.symm_apply_apply] using
      (block_edge (t := t) (h := h) (mem_image_of_mem f hj)))
  invFun := blockLift (fun v ↦ block _ (g v)) (by
    rintro _ ⟨j, hj, rfl⟩
    exact block_edge (t := g ∘ t ∘ f) (h := g ∘ h ∘ f) hj)
  left_inv q := Quot.inductionOn q fun w ↦ congrArg (block S) (g.apply_symm_apply w)
  right_inv q := Quot.inductionOn q fun a ↦ congrArg (block (f '' S)) (g.symm_apply_apply a)

private def compBlocks (G : Digraph v e) : Comp G ≃ Blocks G.tail G.head univ where
  toFun := compLift G (block _) fun j ↦ block_edge (mem_univ j)
  invFun := blockLift (compOf G) fun j _ ↦ comp_edge G j
  left_inv q := Quot.inductionOn q fun _ ↦ rfl
  right_inv q := Quot.inductionOn q fun _ ↦ rfl

theorem cycleMatroid_rank_set {G : Digraph v e} {N : Matroid (Fin e)}
    (hN : IsCycleMatroid G N) (S : Set (Fin e)) :
    BinaryMatroids.rank N S + Nat.card (Blocks G.tail G.head S) = v := by
  let f : Fin (Nat.card S) → Fin e := fun i ↦ ((Finite.equivFin S).symm i).val
  have hf : range f = S := by
    ext j
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Finite.equivFin S).symm i).property
    · intro hj
      exact ⟨(Finite.equivFin S) ⟨j,hj⟩,
        congrArg Subtype.val ((Finite.equivFin S).symm_apply_apply ⟨j, hj⟩)⟩
  let H := G.select f
  have hinc : (inc H).col = (inc G).col ∘ f := rfl
  have hr : (inc H).rank = BinaryMatroids.rank N S := by
    rw [rank_eq_finrank_span_cols, hinc, Set.range_comp, hf, rank_columns hN.2 (hN.1.symm ▸ subset_univ _)]
  have hb := Nat.card_congr ((compBlocks H).trans (blocks_reindex G.tail G.head f (Equiv.refl _) univ))
  rw [image_univ, hf] at hb
  rw [← hr, ← hb]
  exact incidence_rank_add_components H

/-- Contracting edges identifies their endpoints. Connectivity of a further edge
set in the quotient agrees with connectivity after adjoining the contracted edges. -/
private def blocks_contract (t h : I → V) (C : Set I) (f : J → I) (S : Set J) :
    Blocks ((block (t := t) (h := h) C) ∘ t ∘ f) ((block C) ∘ h ∘ f) S ≃
      Blocks t h (f '' S ∪ C) := by
  let toBig : Blocks t h C → Blocks t h (f '' S ∪ C) :=
    blockLift (block _) fun _ hj ↦ block_edge (Or.inr hj)
  let toSmall (v : V) : Blocks ((block (t := t) (h := h) C) ∘ t ∘ f) ((block C) ∘ h ∘ f) S :=
    block S (block C v)
  refine ⟨blockLift toBig (fun j hj ↦ block_edge (Or.inl (mem_image_of_mem f hj))),
    blockLift toSmall ?_, ?_, ?_⟩
  · rintro j (⟨k, hk, rfl⟩ | hj)
    · exact block_edge (t := (block (t := t) (h := h) C) ∘ t ∘ f) (h := (block C) ∘ h ∘ f) hk
    · exact congrArg (block S) (block_edge hj)
  · intro q
    exact Quot.inductionOn q fun a ↦ Quot.inductionOn a fun _ ↦ rfl
  · intro q
    exact Quot.inductionOn q fun _ ↦ rfl

/-- A finite graph presentation by the ranks of labelled subsets. -/
private structure RankGraph [Fintype α] (M : Matroid α) (I V : Type) [Finite I] [Finite V] where
  label : I ↪ α
  tail : I → V
  head : I → V
  ground : M.E = range label
  ranks (X : Set I) : BinaryMatroids.rank M (label '' X) + Nat.card (Blocks tail head X) = Nat.card V

variable [Fintype α] {M N : Matroid α}

private theorem RankGraph.graphic [Finite I] [Finite V] (P : RankGraph M I V) : Graphic M := by
  let f := (Finite.equivFin I).symm
  let g := Finite.equivFin V
  let G : Digraph (Nat.card V) (Nat.card I) := ⟨g ∘ P.tail ∘ f, g ∘ P.head ∘ f⟩
  let l := f.toEmbedding.trans P.label
  obtain ⟨L, hL, _⟩ := existsUnique_cycleMatroid G
  refine ⟨_, _, G, L, l, hL, ?_⟩
  have hg : (L.mapEmbedding l).E = M.E := by
    rw [Matroid.mapEmbedding_ground_eq, hL.1, image_univ, P.ground]
    change range (P.label ∘ f) = range P.label
    rw [Set.range_comp, f.surjective.range_eq, image_univ]
  apply Matroid.ext_indep hg
  intro Y hY
  have hlY : Y ⊆ range l := by simpa only [Matroid.mapEmbedding_ground_eq, hL.1, image_univ] using hY
  obtain ⟨X, rfl⟩ := subset_range_iff_exists_image_eq.mp hlY
  have h₁ := cycleMatroid_rank_set hL X
  have h₂ := P.ranks (f '' X)
  have hc := Nat.card_congr (blocks_reindex P.tail P.head f g X)
  change Nat.card (Blocks G.tail G.head X) = _ at hc
  rw [image_image] at h₂
  have hy : BinaryMatroids.rank (L.mapEmbedding l) (l '' X) = BinaryMatroids.rank L X :=
    congrArg ENat.toNat (L.eRk_map l.injective.injOn (hL.1.symm ▸ subset_univ _))
  change BinaryMatroids.rank M (l '' X) + _ = _ at h₂
  have hr : BinaryMatroids.rank (L.mapEmbedding l) (l '' X) = BinaryMatroids.rank M (l '' X) := by omega
  have hh := congrArg (fun a : ℕ ↦ (a : ℕ∞)) hr
  simp only [cast_rank] at hh
  simp only [Matroid.indep_iff_eRk_eq_encard_of_finite (l '' X).toFinite, hh]

private theorem exists_rankGraph (hM : Graphic M) :
    ∃ (i v : ℕ), Nonempty (RankGraph M (Fin i) (Fin v)) := by
  obtain ⟨v, i, G, L, f, hL, rfl⟩ := hM
  refine ⟨i, v, ⟨⟨f, G.tail, G.head, by simp [hL.1], fun X ↦ ?_⟩⟩⟩
  have hr : BinaryMatroids.rank (L.mapEmbedding f) (f '' X) = BinaryMatroids.rank L X :=
    congrArg ENat.toNat (L.eRk_map f.injective.injOn (hL.1.symm ▸ subset_univ _))
  rw [hr, Nat.card_fin]
  exact cycleMatroid_rank_set hL X

theorem Graphic.minor (hM : Graphic M) (hN : N.IsMinor M) : Graphic N := by
  classical
  obtain ⟨i, v, ⟨P⟩⟩ := exists_rankGraph hM
  obtain ⟨C, D, hC, _, _, rfl⟩ := hN.exists_eq_contract_delete_disjoint
  let K := (M.contract C).delete D
  let J := {j : Fin i // P.label j ∈ K.E}
  let f : J ↪ Fin i := Function.Embedding.subtype _
  let l := f.trans P.label
  let C' := P.label ⁻¹' C
  let V := Blocks P.tail P.head C'
  have hCE : P.label '' C' = C := image_preimage_eq_of_subset (P.ground ▸ hC)
  have hKE : K.E ⊆ M.E := by
    exact (sdiff_subset.trans sdiff_subset : ((M.E \ C) \ D) ⊆ M.E)
  apply RankGraph.graphic (I := J) (V := V)
  refine ⟨l, block C' ∘ P.tail ∘ f, block C' ∘ P.head ∘ f, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨j, rfl⟩ := P.ground ▸ hKE hx
      exact ⟨⟨j, hx⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.property
  · intro S
    have hS : l '' S ⊆ K.E := by rintro _ ⟨j, _, rfl⟩; exact j.property
    have hd := rank_delete (M.contract C) hS
    have hc := rank_contract M hC (hS.trans sdiff_subset)
    have hr := P.ranks (f '' S ∪ C')
    have hC' := P.ranks C'
    rw [image_union, image_image, hCE] at hr
    rw [hCE] at hC'
    have hb := Nat.card_congr (blocks_contract P.tail P.head C' f S)
    change BinaryMatroids.rank M (l '' S ∪ C) + _ = _ at hr
    change BinaryMatroids.rank K (l '' S) = _ at hd
    change BinaryMatroids.rank K (l '' S) + _ = Nat.card (Blocks P.tail P.head C')
    omega

end GraphicMinors

theorem Graphic.of_minorCopy [Fintype α] {M : Matroid α} {N : Matroid β} (hm : Graphic M)
    (h : HasMinorCopy M N) : Graphic N := by
  obtain ⟨l, hl⟩ := h
  have hG := hm.minor hl
  rw [mapSetEmbedding_eq, graphic_mapEmbedding_iff] at hG
  have hi := (graphic_mapEmbedding_iff _ (Function.Embedding.subtype (· ∈ N.E))).mpr hG
  exact N.map_val_restrictSubtype_ground_eq ▸ hi

section Obstructions

open Matrix Module Submodule

private def star (G : Digraph v e) (i : Fin v) : Finset (Fin e) :=
  Finset.univ.filter (fun j ↦ inc G i j ≠ 0)

private noncomputable def active (G : Digraph v e) : Finset (Fin v) :=
  Finset.univ.filter (fun i ↦ (inc G).row i ≠ 0)

private theorem star_handshake (G : Digraph v e) : ∑ i, (star G i).card ≤ 2 * e := by
  have h (i : Fin v) (j : Fin e) : (if inc G i j ≠ 0 then 1 else 0 : ℕ) ≤
      (if G.tail j = i then 1 else 0) + (if G.head j = i then 1 else 0) := by
    rw [inc_apply]
    split_ifs <;> simp_all
  calc
    ∑ i, (star G i).card = ∑ i, ∑ j, (if inc G i j ≠ 0 then 1 else 0 : ℕ) := by
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_boole (R := ℕ) (fun j ↦ inc G i j ≠ 0) _).symm
    _ ≤ ∑ i, ∑ j, ((if G.tail j = i then 1 else 0) + (if G.head j = i then 1 else 0)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j
    _ = 2 * e := by rw [Finset.sum_comm]; simp [Finset.sum_add_distrib, mul_comm]

private theorem incidence_rank_lt_active (G : Digraph v e) (hr : 0 < (inc G).rank) :
    (inc G).rank < (active G).card := by
  classical
  let R := (inc G).row
  have hn (i) : i ∉ active G → R i = 0 := by simp [active, R]
  have hne : (active G).Nonempty := by
    by_contra! h
    have hzero : inc G = 0 := funext fun i ↦ hn i (by simp [h])
    simp [hzero] at hr
  obtain ⟨a, ha⟩ := hne
  let T := (active G).erase a
  let U := span F (R '' (T : Set _))
  have hmem {x} (hx : x ∈ T) : R x ∈ U := subset_span ⟨x, hx, rfl⟩
  have hsum : ∑ i ∈ active G, R i = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ hn j hj)]
    funext j
    rw [Finset.sum_apply]
    change ∑ i, inc G i j = 0
    simp only [inc_apply, Finset.sum_sub_distrib]
    simp
  have haU : R a ∈ U := by
    have hz := Finset.sum_erase_add (s := active G) (f := R) ha
    rw [hsum, add_eq_zero_iff_eq_neg] at hz
    exact U.neg_mem_iff.mp (hz ▸ U.sum_mem (fun j hj ↦ hmem (x := j) hj))
  have hle : span F (range R) ≤ U := by
    apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ active G
    · by_cases hja : j = a
      · simpa [hja] using haU
      · exact hmem (Finset.mem_erase.mpr ⟨hja, hj⟩)
    · rw [hn _ hj]; exact U.zero_mem
  have hdim : finrank F U ≤ T.card :=
    (finrank_span_le_ncard _ (Set.toFinite _)).trans <| (ncard_image_le ..).trans_eq (by simp)
  rw [Matrix.rank_eq_finrank_span_row]
  have := (Submodule.finrank_mono hle).trans hdim
  change finrank F (span F (range R)) < _
  dsimp only [T] at this
  rw [Finset.card_erase_of_mem ha] at this
  have := Finset.card_pos.mpr ⟨a, ha⟩
  omega

private theorem cycleMatroid_cogirth_bound {G : Digraph v e} {L : Matroid (Fin e)}
    (hL : IsCycleMatroid G L) (k : ℕ) (hr : 0 < (inc G).rank)
    (hk : ∀ X : Set (Fin e), X.ncard < k → L.dual.Indep X) :
    ((inc G).rank + 1) * k ≤ 2 * e := by
  have hstar (i) (hi : i ∈ active G) : k ≤ (star G i).card := by
    by_contra! h
    let S : Set (Fin e) := ↑(star G i)
    have hs : L.dual.Indep S := hk _ (by simpa [S] using h)
    have hsub : S ⊆ L.E := hL.1.symm ▸ subset_univ _
    have hsp := (Matroid.coindep_iff_compl_spanning hsub).mp hs
    obtain hsp := (spanning_iff_rows hL.1 hL.2 _).mp hsp
    have hrow : (inc G).row i ∈ LinearMap.range (inc G).vecMulLinear :=
      ⟨Pi.single i 1, by ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.row]⟩
    have hz := hsp _ hrow (fun j hj ↦ by
      by_contra hn
      exact hj.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
    exact (show (inc G).row i ≠ 0 by simpa [active] using hi) hz
  calc
    ((inc G).rank + 1) * k ≤ (active G).card * k :=
      Nat.mul_le_mul_right _ (incidence_rank_lt_active G hr)
    _ = ∑ _i ∈ active G, k := by simp
    _ ≤ ∑ i ∈ active G, (star G i).card := Finset.sum_le_sum hstar
    _ ≤ ∑ i, (star G i).card := Finset.sum_le_univ_sum_of_nonneg (by simp)
    _ ≤ 2 * e := star_handshake G

/-- The nonzero vertex stars are dependent in the dual. Counting their edge
ends gives a bound in terms of rank and the minimum size of a cocircuit. -/
theorem Graphic.cogirth_bound [Fintype α] {M : Matroid α} (hM : Graphic M)
    {k : ℕ} (hr : 0 < BinaryMatroids.rank M M.E)
    (hk : ∀ X ⊆ M.E, X.ncard < k → M.dual.Indep X) :
    (BinaryMatroids.rank M M.E + 1) * k ≤ 2 * M.E.ncard := by
  obtain ⟨v, e, G, L, f, hL, rfl⟩ := hM
  have hrank : BinaryMatroids.rank (L.mapEmbedding f) (L.mapEmbedding f).E = (inc G).rank := by
    rw [Matroid.mapEmbedding_ground_eq]
    change ((L.map f _).eRk (f '' L.E)).toNat = _
    rw [Matroid.eRk_map _ _ Subset.rfl]
    change BinaryMatroids.rank L L.E = _
    rw [rank_columns hL.2 Subset.rfl, hL.1, image_univ, ← Matrix.rank_eq_finrank_span_cols]
  rw [hrank] at hr ⊢
  rw [Matroid.mapEmbedding_ground_eq, f.injective.injOn.ncard_image, hL.1, ncard_univ, Nat.card_fin]
  apply cycleMatroid_cogirth_bound hL _ hr
  intro X hX
  have hx := hk (f '' X) (image_mono (f := f) (hL.1.symm ▸ subset_univ _))
    (f.injective.injOn.ncard_image ▸ hX)
  change (L.map f _).dual.Indep _ at hx
  rw [Matroid.map_dual] at hx
  change (L.dual.mapEmbedding f).Indep _ at hx
  simpa [Matroid.mapEmbedding_indep_iff, preimage_image_eq _ f.injective] using hx

private def smallIndependent (G : Digraph v e) (k : ℕ) : Bool :=
  decide (∀ m ∈ Finset.range (k - 1), ∀ S ∈ (Finset.univ : Finset (Fin e)).powersetCard (m + 1),
    ∃ i : Fin v, (∑ j ∈ S, inc G i j) ≠ 0)

private theorem smallIndependent_sound {G : Digraph v e} {L : Matroid (Fin e)}
    (hL : IsCycleMatroid G L) {k : ℕ} (h : smallIndependent G k = true)
    (X : Set (Fin e)) (hX : X.ncard < k) : L.Indep X := by
  classical
  apply (hL.2 X (hL.1.symm ▸ subset_univ _)).mpr
  apply indep_iff_no_zero_sum.mpr
  intro Y hY hne hz
  have hpos := hne.ncard_pos
  have hlt := (ncard_le_ncard hY).trans_lt hX
  have hh := of_decide_eq_true h
  obtain ⟨i, hi⟩ := hh (Y.ncard - 1) (Finset.mem_range.mpr (by omega)) Y.toFinset
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [← ncard_eq_toFinset_card']; omega⟩)
  apply hi
  have hsum := congrFun hz i
  unfold colSum at hsum
  rw [Finset.sum_apply] at hsum
  exact hsum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem k5_smallIndependent : smallIndependent k5 3 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem k33_smallIndependent : smallIndependent k33 4 = true := by decide

private theorem dualRank_lower {G : Digraph v e} {L : Matroid (Fin e)}
    (hL : IsCycleMatroid G L) (hv : 0 < v) : e + 1 ≤ BinaryMatroids.rank L.dual L.dual.E + v := by
  have h := rank_dual L (X := L.E) Subset.rfl
  have he : BinaryMatroids.rank L ∅ = 0 := by simp [BinaryMatroids.rank]
  rw [sdiff_self, he, add_zero] at h
  have hc := cycleMatroid_rank_add_components hL
  let : Nonempty (Comp G) := ⟨compOf G ⟨0, hv⟩⟩
  have hpos : 0 < Nat.card (Comp G) := Nat.card_pos
  have hsize : L.E.ncard = e := by simp [hL.1]
  change e + 1 ≤ BinaryMatroids.rank L.dual L.E + v
  omega

private theorem bond_nongraphic {G : Digraph v e} {L : Matroid (Fin e)} {k : ℕ}
    (hL : IsCycleMatroid G L) (hv : 0 < v) (he : v ≤ e)
    (hb : 2 * e < (e + 2 - v) * k) (hk : smallIndependent G k = true) :
    ¬ Graphic L.dual := by
  intro hG
  have hr := dualRank_lower hL hv
  have hd := hG.cogirth_bound (k := k) (by omega) (fun X _ hX ↦ by
    simpa using smallIndependent_sound hL hk X hX)
  have hsize : L.dual.E.ncard = e := by simp [hL.1]
  rw [hsize] at hd
  exact hb.not_ge ((Nat.mul_le_mul_right k (show e + 2 - v ≤ BinaryMatroids.rank L.dual L.dual.E + 1 by
    omega)).trans hd)

theorem k5_bond_nongraphic {K : Matroid (Fin 10)} (hK : IsCycleMatroid k5 K) :
    ¬ Graphic K.dual := bond_nongraphic hK (by decide) (by decide) (by decide) k5_smallIndependent

theorem k33_bond_nongraphic {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K) :
    ¬ Graphic K.dual := bond_nongraphic hK (by decide) (by decide) (by decide) k33_smallIndependent

theorem Graphic.excludes_bonds [Fintype α] {M : Matroid α} (hM : Graphic M)
    {K₅ : Matroid (Fin 10)} {K₃₃ : Matroid (Fin 9)}
    (h₅ : IsCycleMatroid k5 K₅) (h₃₃ : IsCycleMatroid k33 K₃₃) :
    ¬ HasMinorCopy M K₅.dual ∧ ¬ HasMinorCopy M K₃₃.dual :=
  ⟨fun h ↦ k5_bond_nongraphic h₅ (hM.of_minorCopy h),
    fun h ↦ k33_bond_nongraphic h₃₃ (hM.of_minorCopy h)⟩

end Obstructions

section BondDisplays

open Matrix

/-- A cut can be recovered by integrating along a spanning tree.  `P` is
the path-integration matrix and `L` inserts the fundamental-cycle residuals. -/
private theorem represents_bond_of_certificate {G : Digraph v e} {N : Matroid (Fin e)}
    (hN : IsCycleMatroid G N) {s : ℕ} (D : Matrix (Fin s) (Fin e) F)
    (P : Matrix (Fin v) (Fin e) F) (L : Matrix (Fin e) (Fin s) F)
    (hann : D * (inc G).transpose = 0) (hrec : (inc G).transpose * P + L * D = 1) :
    Represents D N.dual := by
  apply represents_dual_of_range_eq_ker hN.1 hN.2
  rw [← Matrix.mulVecLin_transpose]
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    change D *ᵥ ((inc G).transpose *ᵥ p) = 0
    rw [mulVec_mulVec, hann, zero_mulVec]
  · intro z hz
    refine ⟨P *ᵥ z, ?_⟩
    change D *ᵥ z = 0 at hz
    have h := congrArg (fun A : Matrix (Fin e) (Fin e) F ↦ A *ᵥ z) hrec
    change (inc G).transpose *ᵥ (P *ᵥ z) = z
    simpa only [add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, add_zero, one_mulVec] using h

/-- Fundamental cycles of `k5`, using the star at 0 as spanning tree. -/
def k5BondRows : Matrix (Fin 6) (Fin 10) (ZMod 2) :=
  !![1,1,0,0,1,0,0,0,0,0; 1,0,1,0,0,1,0,0,0,0; 1,0,0,1,0,0,1,0,0,0;
     0,1,1,0,0,0,0,1,0,0; 0,1,0,1,0,0,0,0,1,0; 0,0,1,1,0,0,0,0,0,1]

/-- Fundamental four-cycles of `k33`, in the original bipartite edge order.
Dropping its first column leaves a reduced wheel incidence matrix. -/
def k33BondRows : Matrix (Fin 4) (Fin 9) (ZMod 2) :=
  !![1,1,0,1,1,0,0,0,0; 1,0,1,1,0,1,0,0,0; 1,1,0,0,0,0,1,1,0; 1,0,1,0,0,0,1,0,1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem k5BondRows_represents {K : Matroid (Fin 10)} (hK : IsCycleMatroid k5 K) :
    Represents k5BondRows K.dual := by
  let P : Matrix (Fin 5) (Fin 10) F := fun i j ↦ if i.val = j.val + 1 then 1 else 0
  let L : Matrix (Fin 10) (Fin 6) F := fun i j ↦ if i.val = j.val + 4 then 1 else 0
  exact represents_bond_of_certificate hK _ P L (by decide) (by dsimp only [P, L]; decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem k33BondRows_represents {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K) :
    Represents k33BondRows K.dual := by
  let P : Matrix (Fin 6) (Fin 9) F :=
    !![0,0,0,0,0,0,0,0,0; 1,0,0,1,0,0,0,0,0; 1,0,0,0,0,0,1,0,0;
       1,0,0,0,0,0,0,0,0; 0,1,0,0,0,0,0,0,0; 0,0,1,0,0,0,0,0,0]
  let L : Matrix (Fin 9) (Fin 4) F := fun i j ↦ if i = (![4,5,7,8] : Fin 4 → Fin 9) j then 1 else 0
  exact represents_bond_of_certificate hK _ P L (by decide) (by dsimp only [P, L]; decide)

end BondDisplays

section Grafts

open Matrix

/-- Binary incidence column of an edge. Equal endpoints represent a loop. -/
def endCol (a b : Fin v) (i : Fin v) : ZMod 2 :=
  (if b = i then 1 else 0) - (if a = i then 1 else 0)

/-- A ground-labelled version of graphicness: no renumbering of the columns
is required, and columns at unused labels impose no conditions. -/
theorem graphic_iff_endpoint_rep (M : Matroid α) [Fintype α] : Graphic M ↔
    ∃ (v : ℕ) (A : Matrix (Fin v) α F), Represents A M ∧
      ∀ j ∈ M.E, ∃ a b, A.col j = endCol a b := by
  classical
  constructor
  · rintro ⟨v, e, G, N, f, hN, rfl⟩
    let u := Function.extend f (inc G).col (fun _ ↦ 0)
    let A : Matrix (Fin v) α F := fun i j ↦ u j i
    have he : A.col ∘ f = (inc G).col := funext fun k ↦ f.injective.extend_apply (inc G).col (fun _ ↦ 0) k
    refine ⟨v, A, fun X hX ↦ ?_, fun j hj ↦ ?_⟩
    · have hR : X ⊆ range f := by simpa only [Matroid.mapEmbedding_ground_eq, hN.1, image_univ] using hX
      rw [Matroid.mapEmbedding_indep_iff, and_iff_left hR,
        hN.2 _ (hN.1.symm ▸ subset_univ _), ← he]
      have hi : f '' (f ⁻¹' X) = X := image_preimage_eq_of_subset hR
      exact ⟨fun h ↦ hi ▸ h.image_of_comp f A.col,
        fun h ↦ (hi.symm ▸ h).comp_of_image f.injective.injOn⟩
    · obtain ⟨k, _, rfl⟩ := hj
      exact ⟨G.tail k, G.head k, (congrFun he k).trans (funext (fun i ↦ inc_apply G i k))⟩
  · rintro ⟨v, A, hA, hends⟩
    let g := (Finite.equivFin M.E).symm
    let f := g.toEmbedding.trans (Function.Embedding.subtype (· ∈ M.E))
    have hf (k) : f k ∈ M.E := (g k).property
    have hr : range f = M.E := by
      ext x
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ hf k, fun hx ↦ ⟨g.symm ⟨x, hx⟩,
        congrArg Subtype.val (g.apply_symm_apply ⟨x, hx⟩)⟩⟩
    choose a b hab using fun k ↦ hends (f k) (hf k)
    let G : Digraph v (Nat.card M.E) := ⟨a, b⟩
    have he : (inc G).col = A.col ∘ f := by
      funext k i
      exact (inc_apply G i k).trans (congrFun (hab k) i).symm
    obtain ⟨N, hN, _⟩ := existsUnique_cycleMatroid G
    refine ⟨_, _, G, N, f, hN, Matroid.ext_indep (by rw [Matroid.mapEmbedding_ground_eq, hN.1, image_univ, hr]) ?_⟩
    intro X hX
    have hR : X ⊆ range f := by simpa only [Matroid.mapEmbedding_ground_eq, hN.1, image_univ] using hX
    rw [Matroid.mapEmbedding_indep_iff, and_iff_left hR,
      hN.2 _ (hN.1.symm ▸ subset_univ _), he, hA _ (hr ▸ hR)]
    have hi : f '' (f ⁻¹' X) = X := image_preimage_eq_of_subset hR
    exact ⟨fun h ↦ hi ▸ h.image_of_comp f A.col,
      fun h ↦ (hi.symm ▸ h).comp_of_image f.injective.injOn⟩

open scoped symmDiff

variable [Fintype α] {r s : ℕ} {M : Matroid α} {x : α}

private theorem colSum_congr_on {u w : α → Fin r → F} {X : Set α} (h : EqOn u w X) :
    colSum u X = colSum w X := by
  exact Finset.sum_congr rfl fun i hi ↦ h (by simpa using hi)

private theorem vector_double (z : Fin r → F) : z + z = 0 :=
  funext fun i ↦ (by decide : ∀ t : F, t + t = 0) (z i)

private theorem colSum_symmDiff (u : α → Fin r → F) (X Y : Set α) :
    colSum u (X ∆ Y) = colSum u X + colSum u Y := by
  classical
  have h (S : Set α) : colSum u S = ∑ j, if j ∈ S then u j else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ fun _ _ ↦ rfl
    ext; simp
  rw [h, h, h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ X <;> by_cases hj' : j ∈ Y <;> simp [Set.symmDiff_def, hj, hj', vector_double]

/-- A representation of a binary deletion extends over a non-coloop on the
same rows. A circuit through the element prescribes the new column. -/
theorem graft_rep_of_circuit {A : Matrix (Fin r) α F} {B : Matrix (Fin s) α F}
    (hA : Represents A M) (hB : Represents B (M.delete {x}))
    {C : Set α} (hc : M.IsCircuit C) (hx : x ∈ C) :
    ∃ B' : Matrix (Fin s) α F, Represents B' M ∧ B'.col x = colSum B.col (C \ {x}) ∧
      ∀ j ≠ x, B'.col j = B.col j := by
  classical
  let u := Function.update B.col x (colSum B.col (C \ {x}))
  let B' : Matrix (Fin s) α F := fun i j ↦ u j i
  have he : B'.col x = colSum B.col (C \ {x}) := by change u x = _; simp [u]
  have hne (j) (hj : j ≠ x) : B'.col j = B.col j := by change u j = _; simp [u, hj]
  have hC : colSum B'.col C = 0 := by
    have hsplit : colSum B'.col C = B'.col x + colSum B'.col (C \ {x}) := by
      unfold colSum
      rw [show C.toFinset = insert x (C \ {x}).toFinset by ext; simp; grind,
        Finset.sum_insert (by simp)]
      congr 1
      apply Finset.sum_congr _ fun _ _ ↦ rfl
      ext; simp
    rw [hsplit, he, colSum_congr_on (X := C \ {x}) (w := B.col) (fun j hj ↦ hne j hj.2)]
    exact vector_double _
  have hdA : Represents A (M.delete {x}) := by
    intro S hS
    rw [Matroid.deleteElem_indep_iff, and_iff_left (show x ∉ S from fun hx ↦ (hS hx).2 rfl)]
    exact hA _ (hS.trans sdiff_subset)
  have hold (S : Set α) (hS : S ⊆ M.E) (hs : x ∉ S) :
      colSum A.col S = 0 ↔ colSum B'.col S = 0 := by
    have hsub : S ⊆ (M.delete {x}).E := fun j hj ↦ ⟨hS hj, fun heq ↦ hs ((show j = x from heq) ▸ hj)⟩
    rw [colSum_congr_on (w := B.col) (u := B'.col) (fun j hj ↦ hne j (fun heq ↦ hs (heq ▸ hj)))]
    exact ((binaryCycles _ _ _ hdA S).trans (and_iff_right hsub)).symm.trans
      ((binaryCycles _ _ _ hB S).trans (and_iff_right hsub))
  have hall (S : Set α) (hS : S ⊆ M.E) : colSum A.col S = 0 ↔ colSum B'.col S = 0 := by
    by_cases hs : x ∈ S
    · have hsub : S ∆ C ⊆ M.E := union_subset (sdiff_subset.trans hS) (sdiff_subset.trans hc.subset_ground)
      have hh := hold (S ∆ C) hsub (by simp [Set.symmDiff_def, hs, hx])
      simpa only [colSum_symmDiff, circuit_sum hA hc, hC, add_zero] using hh
    exact hold S hS hs
  refine ⟨B', fun X hX ↦ ?_, he, hne⟩
  rw [hA X hX, indep_iff_no_zero_sum, indep_iff_no_zero_sum]
  exact forall_congr' fun Y ↦ forall_congr' fun hY ↦ imp_congr_right fun _ ↦ (hall Y (hY.trans hX)).not

private theorem card_support_cast (z : Fin r → F) :
    (({i | z i ≠ 0} : Set _).ncard : F) = ∑ i, z i := by
  classical
  let S := ({i | z i ≠ 0} : Set _).toFinset
  change (({i | z i ≠ 0} : Set _).ncard : F) = _
  rw [ncard_eq_toFinset_card']
  calc
    (S.card : F) = ∑ i ∈ S, (1 : F) := by simp
    _ = ∑ i ∈ S, z i := Finset.sum_congr rfl (fun i hi ↦
      ((by decide : ∀ u : F, u ≠ 0 → u = 1) _ (by simpa [S] using hi)).symm)
    _ = ∑ i, z i := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by simpa [S] using hi)

private theorem endCol_of_card_two {z : Fin r → F} (hc : ({i | z i ≠ 0} : Set _).ncard = 2) :
    ∃ a b, z = endCol a b := by
  obtain ⟨a, b, hab, hS⟩ := ncard_eq_two.mp hc
  refine ⟨a, b, funext fun i ↦ ?_⟩
  have hi : z i ≠ 0 ↔ i = a ∨ i = b := Set.ext_iff.mp hS i
  by_cases ha : i = a <;> by_cases hb : i = b
  · exact (hab (ha.symm.trans hb)).elim
  · have hz := (by decide : ∀ u : F, u ≠ 0 → u = 1) _ (hi.mpr (Or.inl ha))
    simp [endCol, hz, ha.symm, Ne.symm hb, ZMod.neg_eq_self_mod_two]
  · have hz := (by decide : ∀ u : F, u ≠ 0 → u = 1) _ (hi.mpr (Or.inr hb))
    simp [endCol, hz, hb.symm, Ne.symm ha]
  · have hz : z i = 0 := not_not.mp (fun hn ↦ (hi.mp hn).elim ha hb)
    simp [endCol, hz, Ne.symm ha, Ne.symm hb]

/-- In a nongraphic binary single-element extension of a graphic matroid,
each nonloop, non-coloop extending element is represented by a graft with
at least four coloured vertices, and an even number of them. -/
theorem exists_graft_of_graphic_delete (hM : Binary M) (hn : ¬ Graphic M)
    (hx : M.IsNonloop x) (hc : ¬ M.IsColoop x) (hg : Graphic (M.delete {x})) :
    ∃ (v : ℕ) (B : Matrix (Fin v) α F), Represents B M ∧
      (∀ j ∈ M.E \ {x}, ∃ a b, B.col j = endCol a b) ∧
      Even ({i | B i x ≠ 0} : Set _).ncard ∧ 4 ≤ ({i | B i x ≠ 0} : Set _).ncard := by
  classical
  obtain ⟨r, A, hA⟩ := hM
  obtain ⟨v, D, hD, hd⟩ := (graphic_iff_endpoint_rep _).mp hg
  rw [Matroid.isColoop_iff_forall_notMem_isCircuit hx.mem_ground] at hc
  push Not at hc
  obtain ⟨C, hC, hxC⟩ := hc
  obtain ⟨B, hB, he, hne⟩ := graft_rep_of_circuit hA hD hC hxC
  have hrest (j) (hj : j ∈ M.E \ {x}) : ∃ a b, B.col j = endCol a b :=
    hne j hj.2 ▸ hd j hj
  let S := {i | B i x ≠ 0}
  have hsum : ∑ i, B.col x i = 0 := by
    rw [he]
    simp only [colSum, Finset.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j ∈ C \ {x} := by simpa using hj
    obtain ⟨a, b, h⟩ := hd j ⟨hC.subset_ground hj'.1, hj'.2⟩
    change ∑ i, D.col j i = 0
    rw [h]
    simp [endCol, Finset.sum_sub_distrib]
  have hev : Even S.ncard := ZMod.natCast_eq_zero_iff_even.mp ((card_support_cast (B.col x)).trans hsum)
  refine ⟨v, B, hB, hrest, hev, ?_⟩
  have hnz : B.col x ≠ 0 := ((hB _ hx.indep.subset_ground).mp hx.indep).ne_zero (mem_singleton x)
  have hpos : 0 < S.ncard := by
    apply (Set.ncard_pos S.toFinite).mpr
    exact Set.nonempty_iff_ne_empty.mpr (fun hh ↦ hnz (funext (fun i ↦ by simpa [S] using Set.ext_iff.mp hh i)))
  change 4 ≤ S.ncard
  by_contra! h
  obtain ⟨d, hd'⟩ := hev
  have htwo : S.ncard = 2 := by omega
  apply hn ((graphic_iff_endpoint_rep _).mpr ⟨v, B, hB, fun j hj ↦ ?_⟩)
  by_cases heq : j = x
  · subst j; exact endCol_of_card_two htwo
  · exact hrest j ⟨hj, heq⟩

end Grafts

section GraftMinors

open Matrix Submodule

/-- Merge `a` into `b` on vertex subsets over GF(2), leaving an unused zero
coordinate at `a`. No edge labels or other vertex coordinates are renumbered. -/
def mergeVertices (a b : Fin v) : (Fin v → F) →ₗ[F] (Fin v → F) :=
  LinearMap.id - (LinearMap.proj (R := F) (φ := fun _ : Fin v ↦ F) a).smulRight (endCol a b)

theorem mergeVertices_apply (a b : Fin v) (z : Fin v → F) (i : Fin v) :
    mergeVertices a b z i = z i - z a * endCol a b i := rfl

private theorem endCol_left {a b : Fin v} (hab : a ≠ b) : endCol a b a = 1 := by
  simp [endCol, Ne.symm hab, ZMod.neg_eq_self_mod_two]

theorem mergeVertices_endCol {a b : Fin v} (hab : a ≠ b) (p q : Fin v) :
    mergeVertices a b (endCol p q) = endCol (if p = a then b else p) (if q = a then b else q) := by
  funext i
  simp only [mergeVertices_apply, endCol]
  split_ifs <;> first | solve | contradiction | grind | decide

private theorem mergeVertices_ker {a b : Fin v} (hab : a ≠ b) :
    LinearMap.ker (mergeVertices a b) = span F {endCol a b} := by
  ext z
  constructor
  · intro hz
    change z - z a • endCol a b = 0 at hz
    exact mem_span_singleton.mpr ⟨z a, (sub_eq_zero.mp hz).symm⟩
  · rintro hz
    obtain ⟨s, rfl⟩ := mem_span_singleton.mp hz
    change mergeVertices a b (s • endCol a b) = 0
    rw [map_smul]
    have hzero : mergeVertices a b (endCol a b) = 0 := by
      change endCol a b - endCol a b a • endCol a b = 0
      rw [endCol_left hab, one_smul, sub_self]
    rw [hzero, smul_zero]

/-- Contracting an ordinary graft edge identifies its endpoints, acting by
the same linear map on the exceptional column and on every ordinary column. -/
theorem graft_contract_rep [Fintype α] {M : Matroid α} {A : Matrix (Fin v) α F}
    (hA : Represents A M) {j : α} (hj : j ∈ M.E) {a b : Fin v} (hab : a ≠ b)
    (hcol : A.col j = endCol a b) :
    Represents (fun i l ↦ mergeVertices a b (A.col l) i) (M.contract {j}) := by
  let T := mergeVertices a b
  let K := span F (A.col '' ({j} : Set α))
  have hk : LinearMap.ker T = K := by simpa [T, K, hcol] using mergeVertices_ker hab
  have hnz : A.col j ≠ 0 := fun hz ↦ one_ne_zero ((endCol_left hab).symm.trans (congrFun (hcol.symm.trans hz) a))
  have hi := (hA _ (singleton_subset_iff.mpr hj)).mpr ((linearIndepOn_singleton_iff F).mpr hnz)
  let U := K.liftQ T hk.ge
  have hinj : Function.Injective U := LinearMap.ker_eq_bot.mp (K.ker_liftQ_eq_bot T hk.ge hk.le)
  intro X hX
  rw [contract_quotient hA hi.isBasis_self hX]
  exact (U.linearIndepOn_iff_of_injOn hinj.injOn).symm

end GraftMinors

/-- Minor-minimality here uses the labelled minor order; it does not require
an injection on the ambient type when constructing a forbidden minor. -/
def MinimalNongraphic (M : Matroid α) : Prop :=
  ¬ Graphic M ∧ ∀ N : Matroid α, N.IsStrictMinor M → Graphic N

theorem exists_minimalNongraphic_minor [Fintype α] (M : Matroid α) (hn : ¬ Graphic M) :
    ∃ N : Matroid α, N.IsMinor M ∧ MinimalNongraphic N := by
  classical
  by_cases h : ∀ L : Matroid α, L.IsStrictMinor M → Graphic L
  · exact ⟨M, Matroid.IsMinor.refl, hn, h⟩
  push Not at h
  obtain ⟨L, hL, hnL⟩ := h
  have hlt : L.E.ncard < M.E.ncard := Set.ncard_lt_ncard hL.ssubset
  obtain ⟨N, hN, hm⟩ := exists_minimalNongraphic_minor L hnL
  exact ⟨N, hN.trans hL.isMinor, hm⟩
termination_by M.E.ncard
decreasing_by exact hlt

section DirectSums

open Submodule Module

private def pad {m n : ℕ} : ((Fin m → F) × (Fin n → F)) ≃ₗ[F] (Fin (m+n) → F) where
  toFun z := Fin.addCases (motive := fun _ ↦ F) z.1 z.2
  invFun z := (z ∘ Fin.castAdd n, z ∘ Fin.natAdd m)
  left_inv z := by apply Prod.ext <;> funext i <;> simp [Function.comp_def]
  right_inv z := by funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_add' z w := by funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_smul' c z := by funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

private theorem apart {m n : ℕ} (a : Fin m) (b : Fin n) : a.castAdd n ≠ b.natAdd m := by
  intro h
  have hh := congrArg Fin.val h
  change a.val = m + b.val at hh
  omega

private theorem apart' {m n : ℕ} (b : Fin n) (a : Fin m) : b.natAdd m ≠ a.castAdd n := (apart a b).symm

private theorem pad_left {m n : ℕ} (a b : Fin m) :
    pad (endCol a b, (0 : Fin n → F)) = endCol (a.castAdd n) (b.castAdd n) := by
  apply funext; apply Fin.addCases <;> intro i <;> simp [pad, endCol, apart]

private theorem pad_right {m n : ℕ} (a b : Fin n) :
    pad ((0 : Fin m → F), endCol a b) = endCol (a.natAdd m) (b.natAdd m) := by
  apply funext; apply Fin.addCases <;> intro i <;> simp [pad, endCol, apart']

variable [Fintype α] {M : Matroid α} {X Y : Set α}

private theorem split_indep {V : Type} [AddCommGroup V] [Module F V] {u : α → V}
    (h : Disjoint (span F (u '' X)) (span F (u '' Y))) {T : Set α} (ht : T ⊆ X ∪ Y) :
    LinearIndepOn F u T ↔ LinearIndepOn F u (T ∩ X) ∧ LinearIndepOn F u (T ∩ Y) := by
  refine ⟨fun hi ↦ ⟨hi.mono inter_subset_left, hi.mono inter_subset_left⟩, fun ⟨hl, hr⟩ ↦ ?_⟩
  have he : T ∩ X ∪ T ∩ Y = T := by tauto_set
  exact he ▸ hl.union hr (h.mono (span_mono (image_mono inter_subset_right)) (span_mono (image_mono inter_subset_right)))

/-- Graphic restrictions to the two pieces of an order-one separation glue
by taking the disjoint union of the realizing vertex sets. -/
private theorem shore_dimension {r : ℕ} {A : Matrix (Fin r) α F}
    (hA : Represents A M) (hX : X ⊆ M.E) :
    finrank F (span F (A.col '' X) ⊓ span F (A.col '' (M.E \ X)) : Submodule F _) = connectivity M X := by
  have he : span F (A.col '' X) ⊔ span F (A.col '' (M.E \ X)) = span F (A.col '' M.E) := by
    rw [← span_union, ← image_union, union_sdiff_cancel hX]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (span F (A.col '' X)) (span F (A.col '' (M.E \ X)))
  rw [he] at h
  rw [connectivity,rank_columns hA hX,rank_columns hA sdiff_subset,rank_columns hA Subset.rfl]
  omega

theorem graphic_of_zero_separation (hb : Binary M) (hX : X ⊆ M.E)
    (hconn : connectivity M X = 0) (hg : Graphic (M.delete (M.E \ X)))
    (hh : Graphic (M.delete X)) : Graphic M := by
  classical
  obtain ⟨r, A, hA⟩ := hb
  let Y := M.E \ X
  have hY : Y ⊆ M.E := sdiff_subset
  have hE : X ∪ Y = M.E := union_sdiff_cancel hX
  have hDis : Disjoint X Y := disjoint_sdiff_right
  have hGX : (M.delete Y).E = X := sdiff_sdiff_cancel_left hX
  obtain ⟨v, B, hB, hleft⟩ := (graphic_iff_endpoint_rep _).mp hg
  obtain ⟨w, C, hC, hright⟩ := (graphic_iff_endpoint_rep _).mp hh
  have hU : Disjoint (span F (A.col '' X)) (span F (A.col '' Y)) := by
    apply disjoint_iff.mpr
    apply Submodule.finrank_eq_zero.mp
    exact (shore_dimension hA hX).trans hconn
  let L := LinearMap.inl F (Fin v → F) (Fin w → F)
  let R := LinearMap.inr F (Fin v → F) (Fin w → F)
  let u (j : α) := if j ∈ X then L (B.col j) else R (C.col j)
  have hx : EqOn u (L ∘ B.col) X := fun j hj ↦ if_pos hj
  have hy : EqOn u (R ∘ C.col) Y := fun j hj ↦ if_neg hj.2
  have hu : Disjoint (span F (u '' X)) (span F (u '' Y)) := by
    exact LinearMap.disjoint_inl_inr.mono
      (span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact ⟨_, (hx hj).symm⟩))
      (span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact ⟨_, (hy hj).symm⟩))
  let D : Matrix (Fin (v+w)) α F := fun i j ↦ pad (u j) i
  apply (graphic_iff_endpoint_rep _).mpr
  refine ⟨_, D, fun T hT ↦ ?_, fun j hj ↦ ?_⟩
  · have ht : T ⊆ X ∪ Y := hE.symm ▸ hT
    have h₁ : T ∩ X ⊆ (M.delete Y).E := hGX.symm ▸ inter_subset_right
    have h₂ : T ∩ Y ⊆ (M.delete X).E := inter_subset_right
    change M.Indep T ↔ LinearIndepOn F (pad.toLinearMap ∘ u) T
    rw [pad.toLinearMap.linearIndepOn_iff_of_injOn pad.injective.injOn, hA T hT,
      split_indep hU ht, split_indep hu ht, linearIndepOn_congr (hx.mono inter_subset_right),
      linearIndepOn_congr (hy.mono inter_subset_right),
      L.linearIndepOn_iff_of_injOn LinearMap.inl_injective.injOn,
      R.linearIndepOn_iff_of_injOn LinearMap.inr_injective.injOn,
      ← hB _ h₁, ← hC _ h₂, represents_delete hA Y _ h₁, represents_delete hA X _ h₂]
  · by_cases hjx : j ∈ X
    · obtain ⟨a,b,he⟩ := hleft j (hGX.symm ▸ hjx)
      exact ⟨_, _, congrArg pad ((hx hjx).trans (congrArg L he)) |>.trans (pad_left a b)⟩
    · have hjy : j ∈ Y := ⟨hj, hjx⟩
      obtain ⟨a,b,he⟩ := hright j hjy
      exact ⟨_, _, congrArg pad ((hy hjy).trans (congrArg R he)) |>.trans (pad_right a b)⟩

end DirectSums

section Separations

open Submodule Module

variable [Fintype α] {M : Matroid α} {r : ℕ} {A : Matrix (Fin r) α F} {X Y : Set α}

private theorem strict_delete_nonempty {D : Set α} (h : (M.E ∩ D).Nonempty) :
    (M.delete D).IsStrictMinor M := by
  refine Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨?_, ?_⟩
  · simpa using M.contract_delete_isMinor ∅ D
  obtain ⟨p,hp,hpD⟩ := h
  intro he
  exact (show p ∈ (M.delete D).E from he.symm ▸ hp).2 hpD

theorem MinimalNongraphic.twoConnected (h : MinimalNongraphic M) (hb : Binary M) :
    KConnected 2 M := by
  intro k hk X ⟨hX,h₁,h₂,hc⟩
  have hk' : k = 1 := by omega
  have h0 : connectivity M X = 0 := by omega
  have hn₁ : X.Nonempty := (Set.ncard_pos X.toFinite).mp (by omega)
  have hn₂ : (M.E \ X).Nonempty := (Set.ncard_pos (M.E \ X).toFinite).mp (by omega)
  exact h.1 (graphic_of_zero_separation hb hX h0
    (h.2 _ (strict_delete_nonempty (by rwa [inter_eq_right.mpr sdiff_subset])))
    (h.2 _ (strict_delete_nonempty (by rwa [inter_eq_right.mpr hX]))))

private abbrev shore (A : Matrix (Fin r) α F) (S : Set α) := span F (A.col '' S)

private theorem sum_in_shore {T S : Set α} (h : T ⊆ S) : colSum A.col T ∈ shore A S :=
  Submodule.sum_mem _ fun i hi ↦ subset_span ⟨i,h (by simpa using hi),rfl⟩

private theorem shore_sum_exists {S : Set α} {z : Fin r → F} (hz : z ∈ shore A S) :
    ∃ T ⊆ S, colSum A.col T = z := by
  classical
  change z ∈ span F (A.col '' S) at hz
  rw [← S.coe_toFinset, Submodule.mem_span_image_finset_iff_exists_fun'] at hz
  obtain ⟨c,rfl⟩ := hz
  refine ⟨{i ∈ S | c i ≠ 0},sep_subset _ _,?_⟩
  calc _ = ∑ j ∈ S.toFinset.filter (fun j ↦ c j ≠ 0), A.col j := by
              apply Finset.sum_congr _ fun _ _ ↦ rfl
              ext; simp
       _ = _ := ?_
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases (by decide : ∀ x : F, x = 0 ∨ x = 1) (c i) with h | h <;> simp [h]

private theorem sum_insert {p : α} {T : Set α} (u : α → Fin r → F) (hp : p ∉ T) :
    colSum u (insert p T) = u p + colSum u T := by simp [colSum,hp]

private theorem shore_basis (hA : Represents A M) {S I : Set α} (hI : M.IsBasis I S) :
    shore A I = shore A S := by
  have hi := (hA _ hI.left_subset_ground).mp hI.indep
  apply le_antisymm (span_mono (image_mono hI.subset)) (span_le.mpr ?_)
  rintro _ ⟨e,he,rfl⟩
  refine hi.mem_span_iff.mpr fun hin ↦ ?_
  have hs := insert_subset he hI.subset
  have eq := hI.eq_of_subset_indep ((hA _ (hs.trans hI.subset_ground)).mpr hin) (subset_insert ..) hs
  exact eq ▸ mem_insert e I

/-- The common column space across an exact binary 2-separation has exactly one
nonzero vector. The same vector is used on both sides of the interface. -/
theorem exists_separator_vector (hA : Represents A M) (hX : X ⊆ M.E)
    (hc : connectivity M X = 1) : ∃ t : Fin r → F, t ≠ 0 ∧
      ∀ z, z ∈ shore A X ⊓ shore A (M.E \ X) ↔ z = 0 ∨ z = t := by
  let U := shore A X ⊓ shore A (M.E \ X)
  have hdim : finrank F U = 1 := (shore_dimension hA hX).trans hc
  have hn : Nontrivial U := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank F U)
  obtain ⟨t,ht⟩ := exists_ne (0 : U)
  refine ⟨t,fun he ↦ ht (Subtype.ext he),fun z ↦ ⟨fun hz ↦ ?_, ?_⟩⟩
  · obtain ⟨c,he⟩ := (finrank_eq_one_iff_of_ne_zero' t ht).mp hdim (⟨z,hz⟩ : U)
    rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) c with rfl | rfl
    · left; simpa using (congrArg Subtype.val he).symm
    · right; simpa using (congrArg Subtype.val he).symm
  · rintro (rfl | rfl); exact U.zero_mem; exact t.property

/-- A labelled proper minor on one shore and one opposite label represents the shore
with the nonzero separator vector adjoined. No new ambient label is needed. -/
theorem separator_shore_minor (hA : Represents A M) (hXY : X ∪ Y = M.E) (hd : Disjoint X Y)
    (hsize : 2 ≤ Y.ncard) {t : Fin r → F} (ht : t ≠ 0)
    (hline : ∀ z, z ∈ shore A X ⊓ shore A Y ↔ z = 0 ∨ z = t) :
    ∃ p ∈ Y, ∃ N : Matroid α, N.IsStrictMinor M ∧ N.E = insert p X ∧
      Represents (fun i j ↦ Function.update A.col p t j i) N := by
  classical
  have hY : Y ⊆ M.E := hXY ▸ subset_union_right
  have htU := (hline t).mpr (Or.inr rfl)
  obtain ⟨I,hI⟩ := M.exists_isBasis Y hY
  obtain ⟨T,hTI,hs⟩ := shore_sum_exists (A := A) (S := I) ((shore_basis hA hI).symm ▸ htU.2)
  have hne : T.Nonempty := nonempty_iff_ne_empty.mpr fun he ↦ ht (by simpa [he,colSum] using hs.symm)
  obtain ⟨p,hp⟩ := hne
  let C := T \ {p}
  let K := shore A C
  have hCI : C ⊆ I := sdiff_subset.trans hTI
  have hCY := hCI.trans hI.subset
  have hpY := hI.subset (hTI hp)
  have hpC : p ∉ C := fun hh ↦ hh.2 rfl
  have hC : M.Indep C := hI.indep.subset hCI
  have heT : insert p C = T := by ext j; simp [C]; grind
  have he : A.col p + colSum A.col C = t := by rw [← sum_insert _ hpC, heT, hs]
  have htK : t ∉ K := by
    intro hh
    have hh' : A.col p ∈ K := by simpa [← he] using K.sub_mem hh (sum_in_shore Subset.rfl)
    have hin := (hA _ hC.subset_ground).mp hC
    exact hpC (hin.mem_span_iff.mp hh' ((hA _ (heT ▸ hTI.trans hI.left_subset_ground)).mp
      (heT ▸ hI.indep.subset hTI)))
  have hinj : InjOn K.mkQ (shore A X) := by
    intro a ha b hb eq
    have hh : a - b ∈ K := (Submodule.Quotient.eq K).mp eq
    have hxy : a - b ∈ shore A X ⊓ shore A Y :=
      ⟨(shore A X).sub_mem ha hb, span_mono (image_mono hCY) hh⟩
    rcases (hline _).mp hxy with h | h
    · exact sub_eq_zero.mp h
    · exact (htK (h ▸ hh)).elim
  let D := Y \ {p}
  let N := (M.contract C).delete D
  have hE : N.E = insert p X := by
    change (M.E \ C) \ D = _; rw [← hXY]; ext j
    have hno : j ∈ X → j ∉ Y := fun hx ↦ Set.disjoint_left.mp hd hx
    have hTY : j ∈ T → j ∈ Y := fun hj ↦ hI.subset (hTI hj)
    simp only [D,C,mem_sdiff,mem_union,mem_singleton_iff,mem_insert_iff]
    grind only
  have hstrict : N.IsStrictMinor M := by
    refine Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨M.contract_delete_isMinor C D,fun heq ↦ ?_⟩
    have hsub : Y ⊆ {p} := by
      have heq' : insert p X = M.E := hE.symm.trans (congrArg Matroid.E heq)
      intro y hy
      rcases heq'.symm ▸ hY hy with hp' | hx
      · exact hp'
      · exact (Set.disjoint_left.mp hd hx hy).elim
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_singleton] at hle; omega
  refine ⟨p,hpY,N,hstrict,hE,?_⟩
  let u := Function.update A.col p t
  have huv {j} (hj : j ∈ N.E) : u j ∈ shore A X := by
    rw [hE] at hj
    rcases hj with rfl | hj
    · simpa [u] using htU.1
    · have hno := Set.disjoint_left.mp hd hj
      have hne : j ≠ p := fun h ↦ hno (h.symm ▸ hpY)
      simp only [u,Function.update_of_ne hne]
      exact subset_span ⟨j,hj,rfl⟩
  have hm : K.mkQ (A.col p) = K.mkQ t := by
    rw [← he,map_add,show K.mkQ (colSum A.col C) = 0 from (Submodule.Quotient.mk_eq_zero K).mpr
      (sum_in_shore Subset.rfl),add_zero]
  intro S hS
  have hSD : Disjoint S D := (subset_sdiff.mp hS).2
  rw [Matroid.delete_indep_iff,and_iff_left hSD,contract_quotient hA hC.isBasis_self (hS.trans sdiff_subset)]
  change LinearIndepOn F (K.mkQ ∘ A.col) S ↔ LinearIndepOn F u S
  have heq : EqOn (K.mkQ ∘ A.col) (K.mkQ ∘ u) S := by
    intro j _; by_cases h : j = p <;> simp [u,h,hm]
  exact (linearIndepOn_congr heq).trans (K.mkQ.linearIndepOn_iff_of_injOn
    (hinj.mono (span_le.mpr (by rintro _ ⟨j,hj,rfl⟩; exact huv (hS hj)))))

end Separations

section GraphGluing

variable {v w n r : ℕ}

/-- Sum coordinates along the fibres of a vertex map. This sends an incidence
column to the incidence column of the two image vertices, even if they coincide. -/
private def pushV (f : Fin v → Fin n) : (Fin v → F) →ₗ[F] (Fin n → F) where
  toFun z i := ∑ j, if f j = i then z j else 0
  map_add' z u := by funext i; simp [ite_add_zero, ← Finset.sum_add_distrib]
  map_smul' c z := by funext i; simp [Finset.mul_sum, mul_ite]

private theorem pushV_at (f : Fin v ↪ Fin n) (z : Fin v → F) (i : Fin v) :
    pushV f z (f i) = z i := by simp [pushV]

private theorem pushV_away {f : Fin v → Fin n} {i : Fin n} (hi : i ∉ range f) (z : Fin v → F) :
    pushV f z i = 0 := by
  change (∑ j, if f j = i then z j else 0) = 0
  exact Finset.sum_eq_zero fun j _ ↦ if_neg (fun h ↦ hi ⟨j,h⟩)

private theorem pushV_endCol (f : Fin v → Fin n) (a b : Fin v) :
    pushV f (endCol a b) = endCol (f a) (f b) := by
  funext i
  change (∑ j, if f j = i then endCol a b j else 0) = _
  have single (x : Fin v) : (∑ j, if f j = i then (if x = j then (1:F) else 0) else 0) =
      if f x = i then 1 else 0 := by
    calc _ = ∑ j, if x = j then (if f j = i then (1:F) else 0) else 0 := by
                  apply Finset.sum_congr rfl; intro j _; split_ifs <;> rfl
         _ = _ := by simp
  have sub (P : Prop) [Decidable P] (x y : F) : (if P then x-y else 0) =
      (if P then x else 0) - (if P then y else 0) := by split <;> simp_all
  simp only [endCol,sub,Finset.sum_sub_distrib,single]

private theorem plus_zero_iff (z u : Fin n → F) : z + u = 0 ↔ z = u := by
  rw [← vector_double u,add_left_inj]

/-- Two injective vertex maps which identify just two pairs of vertices.
The intersection of the two even-vector spaces is the shared edge line. -/
private theorem edge_seam {a b : Fin v} {c d : Fin w} (hab : a ≠ b) (hcd : c ≠ d)
    (f : Fin v ↪ Fin n) (g : Fin w ↪ Fin n) (ha : f a = g c) (hb : f b = g d)
    (hcap : ∀ i, f i ∈ range g → i = a ∨ i = b)
    (z : Fin v → F) (u : Fin w → F) (hz : ∑ i, z i = 0) :
    pushV f z + pushV g u = 0 ↔
      (z = 0 ∧ u = 0) ∨ (z = endCol a b ∧ u = endCol c d) := by
  rw [plus_zero_iff]
  have hi : Function.Injective (pushV g) := fun x y eq ↦ funext fun i ↦
    (pushV_at g x i).symm.trans ((congrFun eq (g i)).trans (pushV_at g y i))
  have hedge : pushV f (endCol a b) = pushV g (endCol c d) := by rw [pushV_endCol,pushV_endCol,ha,hb]
  constructor
  · intro he
    have outside (i) (h₁ : i ≠ a) (h₂ : i ≠ b) : z i = 0 := by
      rw [← pushV_at f z i,he,pushV_away (fun h ↦ (hcap _ h).elim h₁ h₂)]
    have form : ∀ i, z i = (if a = i then z a else 0) + (if b = i then z b else 0) := by
      intro i; by_cases h₁ : i = a <;> by_cases h₂ : i = b <;> simp_all [Ne.symm hab,eq_comm]
    have heq : z a = z b := by
      have hs := (Finset.sum_congr (rfl : (Finset.univ : Finset (Fin v)) = _) (fun i _ ↦ form i)).symm.trans hz
      simpa [Finset.sum_add_distrib, add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two] using hs
    rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) (z b) with h | h
    · have h0 : z = 0 := funext fun i ↦ by simpa [heq,h] using form i
      exact Or.inl ⟨h0,hi (by simpa [h0] using he.symm)⟩
    · have h1 : z = endCol a b := funext fun i ↦ by
        rw [form i]; simp only [heq,h,endCol]; split_ifs <;> decide
      exact Or.inr ⟨h1,hi (he.symm.trans (h1 ▸ hedge))⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩); simp; exact hedge

private def rightVertex (a b : Fin v) (c d : Fin w) (i : Fin w) : Fin (v+w) :=
  if i = c then a.castAdd w else if i = d then b.castAdd w else i.natAdd v

private theorem rightVertex_inj {a b : Fin v} (hab : a ≠ b) (c d : Fin w) :
    Function.Injective (rightVertex a b c d) := by
  intro i j h
  simp only [rightVertex] at h
  split_ifs at h <;> simp_all [apart,apart']

variable [Fintype α] {M : Matroid α} {A : Matrix (Fin r) α F} {X Y : Set α}

private theorem equal_zero_tests {N : Matroid α} {B : Matrix (Fin v) α F}
    (hA : Represents A N) (hB : Represents B N) {S : Set α} (hS : S ⊆ N.E) :
    colSum A.col S = 0 ↔ colSum B.col S = 0 :=
  ((binaryCycles _ A N hA S).trans (and_iff_right hS)).symm.trans
    ((binaryCycles _ B N hB S).trans (and_iff_right hS))

/-- The graphic realization of a marked shore distinguishes the two possible
boundary values by the actual endpoints of its marker edge. -/
private theorem marked_shore (hm : MinimalNongraphic M) (hA : Represents A M)
    (hXY : X ∪ Y = M.E) (hd : Disjoint X Y) (hsize : 2 ≤ Y.ncard) {t : Fin r → F} (ht : t ≠ 0)
    (hline : ∀ z, z ∈ shore A X ⊓ shore A Y ↔ z = 0 ∨ z = t) :
    ∃ (v : ℕ) (B : Matrix (Fin v) α F) (a b : Fin v), a ≠ b ∧
      (∀ j ∈ X, ∃ i k, B.col j = endCol i k) ∧
      ∀ S ⊆ X, (colSum A.col S = 0 ↔ colSum B.col S = 0) ∧
        (colSum A.col S = t ↔ colSum B.col S = endCol a b) := by
  classical
  obtain ⟨p,hp,N,hN,hE,hU⟩ := separator_shore_minor hA hXY hd hsize ht hline
  obtain ⟨v,B,hB,ends⟩ := (graphic_iff_endpoint_rep _).mp (hm.2 _ hN)
  have hpN : p ∈ N.E := hE.symm ▸ mem_insert ..
  obtain ⟨a,b,he⟩ := ends p hpN
  let U : Matrix (Fin r) α F := fun i j ↦ Function.update A.col p t j i
  have hup : U.col p = t := by change Function.update A.col p t p = t; simp
  have hn : B.col p ≠ 0 := by
    have h := equal_zero_tests (A := U) hU hB (singleton_subset_iff.mpr hpN)
    simpa [colSum,hup,ht] using h.symm
  refine ⟨v,B,a,b,fun h ↦ hn (by rw [he,h]; funext i; simp [endCol]), fun j hj ↦ ends j
    (hE.symm ▸ mem_insert_of_mem _ hj),fun S hS ↦ ?_⟩
  have hsN : S ⊆ N.E := hE.symm ▸ hS.trans (subset_insert ..)
  have hpX : p ∉ X := fun hx ↦ Set.disjoint_left.mp hd hx hp
  have hpS : p ∉ S := fun hs ↦ hpX (hS hs)
  have hcon : colSum U.col S = colSum A.col S := colSum_congr_on fun j hj ↦ by
    change Function.update A.col p t j = _
    exact Function.update_of_ne (show j ≠ p from fun heq ↦ hpS (heq ▸ hj)) ..
  refine ⟨hcon ▸ equal_zero_tests hU hB hsN,?_⟩
  have h := equal_zero_tests (A := U) hU hB (insert_subset hpN hsN)
  rw [sum_insert _ hpS,sum_insert _ hpS,hup,hcon,he,plus_zero_iff,plus_zero_iff] at h
  exact (eq_comm.trans h).trans eq_comm

private theorem sum_disjoint {V : Type} [AddCommMonoid V] (u : α → V) (hd : Disjoint X Y) :
    colSum u (X ∪ Y) = colSum u X + colSum u Y := by
  unfold colSum
  rw [toFinset_union, Finset.sum_union]
  simpa using hd

private theorem sum_partition {V : Type} [AddCommMonoid V] {S : Set α} (u : α → V)
    (hS : S ⊆ X ∪ Y) (hd : Disjoint X Y) :
    colSum u S = colSum u (S ∩ X) + colSum u (S ∩ Y) := by
  have heq : (S ∩ X) ∪ (S ∩ Y) = S := by tauto_set
  exact (congrArg (colSum u) heq.symm).trans (sum_disjoint u (hd.mono inter_subset_right inter_subset_right))

/-- A minor-minimal nongraphic binary matroid has no exact 2-separation:
glue the two graph minors along their designated edges and omit both marker labels
as markers (each retains its original role on the other shore). -/
theorem MinimalNongraphic.threeConnected (hm : MinimalNongraphic M) (hb : Binary M) :
    KConnected 3 M := by
  classical
  intro k hk X sep
  by_cases hk' : k < 2
  · exact hm.twoConnected hb k hk' X sep
  have hk2 : k = 2 := by omega
  subst k
  obtain ⟨hX,hx,hy,hconn⟩ := sep
  have hc : connectivity M X = 1 := by
    by_contra hn
    exact hm.twoConnected hb 1 (by decide) X ⟨hX,by omega,by omega,by omega⟩
  obtain ⟨r,A,hA⟩ := hb
  let Y := M.E \ X
  obtain ⟨t,ht,hline⟩ := exists_separator_vector hA hX hc
  have heq : X ∪ Y = M.E := union_sdiff_cancel hX
  have hd : Disjoint X Y := disjoint_sdiff_right
  obtain ⟨v,B,a,b,hab,hB,hL⟩ := marked_shore hm hA heq hd hy ht hline
  obtain ⟨w,C,c,d,hcd,hC,hR⟩ := marked_shore hm hA ((union_comm Y X).trans heq) hd.symm hx ht
    (fun z ↦ by rw [inf_comm]; exact hline z)
  let f : Fin v ↪ Fin (v+w) := ⟨Fin.castAdd w,fun _ _ h ↦ Fin.castAdd_inj.mp h⟩
  let g : Fin w ↪ Fin (v+w) := ⟨rightVertex a b c d,rightVertex_inj hab c d⟩
  have hcap (i) (hi : f i ∈ range g) : i = a ∨ i = b := by
    obtain ⟨j,h⟩ := hi
    change rightVertex a b c d j = Fin.castAdd w i at h
    unfold rightVertex at h
    split_ifs at h
    · exact Or.inl (Fin.castAdd_inj.mp h).symm
    · exact Or.inr (Fin.castAdd_inj.mp h).symm
    · exact (apart' j i h).elim
  let u (j : α) := if j ∈ X then pushV f (B.col j) else pushV g (C.col j)
  let D : Matrix (Fin (v+w)) α F := fun i j ↦ u j i
  apply hm.1 ((graphic_iff_endpoint_rep _).mpr ⟨_,D,?_,?_⟩)
  · intro T hT
    rw [hA T hT,indep_iff_no_zero_sum,indep_iff_no_zero_sum]
    refine forall_congr' fun S ↦ forall_congr' fun hST ↦ imp_congr_right fun _ ↦ Iff.not ?_
    have hs : S ⊆ X ∪ Y := heq.symm ▸ hST.trans hT
    rw [sum_partition A.col hs hd,sum_partition D.col hs hd]
    have hL' : EqOn D.col (pushV f ∘ B.col) (S ∩ X) := fun j hj ↦ if_pos hj.2
    have hR' : EqOn D.col (pushV g ∘ C.col) (S ∩ Y) := fun j hj ↦ if_neg hj.2.2
    rw [colSum_congr_on hL',colSum_congr_on hR']
    simp only [colSum,Function.comp_apply,← map_sum]
    change colSum A.col (S ∩ X) + colSum A.col (S ∩ Y) = 0 ↔
      pushV f (colSum B.col (S ∩ X)) + pushV g (colSum C.col (S ∩ Y)) = 0
    have hz : ∑ i, colSum B.col (S ∩ X) i = 0 := by
      simp only [colSum,Finset.sum_apply]; rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j hj
      have hmem : j ∈ S ∩ X := by simpa using hj
      obtain ⟨p,q,h⟩ := hB j hmem.2
      change ∑ i, B.col j i = 0
      rw [h]; simp [endCol,Finset.sum_sub_distrib]
    rw [edge_seam hab hcd f g (by change _ = rightVertex a b c d c; simp [rightVertex]; rfl)
      (by change _ = rightVertex a b c d d; simp [rightVertex,hcd.symm]; rfl) hcap _ _ hz,
      ← (hL _ inter_subset_right).1, ← (hL _ inter_subset_right).2,
      ← (hR _ inter_subset_right).1, ← (hR _ inter_subset_right).2, plus_zero_iff]
    constructor
    · intro h
      have h₁ := sum_in_shore (A := A) (inter_subset_right (s := S) (t := X))
      have h₂ := sum_in_shore (A := A) (inter_subset_right (s := S) (t := Y))
      rcases (hline _).mp ⟨h₁,h.symm ▸ h₂⟩ with h' | h'
      · exact Or.inl ⟨h',h.symm.trans h'⟩
      · exact Or.inr ⟨h',h.symm.trans h'⟩
    · rintro (⟨h,h'⟩ | ⟨h,h'⟩) <;> exact h.trans h'.symm
  · intro j hj
    by_cases h : j ∈ X
    · obtain ⟨p,q,hpq⟩ := hB j h
      exact ⟨f p,f q,by change u j = _; simp only [u,if_pos h,hpq,pushV_endCol]⟩
    · obtain ⟨p,q,hpq⟩ := hC j ⟨hj,h⟩
      exact ⟨g p,g q,by change u j = _; simp only [u,if_neg h,hpq,pushV_endCol]⟩

end GraphGluing

section IntrinsicStars

open Submodule Module

variable [Fintype α] {M : Matroid α} {r : ℕ} {A : Matrix (Fin r) α F} {Q : Set α}

private theorem spanning_columns (hA : Represents A M) {S : Set α} (hS : S ⊆ M.E) :
    M.Spanning S ↔ ∀ j ∈ M.E, A.col j ∈ shore A S := by
  have hle := span_mono (R := F) (image_mono (f := A.col) hS)
  rw [Matroid.spanning_iff_eRk_le hS,← Matroid.eRk_ground,← cast_rank,← cast_rank,Nat.cast_le,
    rank_columns hA Subset.rfl,rank_columns hA hS]
  constructor
  · intro h j hj
    change A.col j ∈ span F (A.col '' S)
    rw [Submodule.eq_of_le_of_finrank_le hle h]
    exact subset_span (mem_image_of_mem _ hj)
  · intro h; apply Submodule.finrank_mono (span_le.mpr ?_); rintro _ ⟨j,hj,rfl⟩; exact h j hj

private def rowSet (M : Matroid α) (A : Matrix (Fin r) α F) (f : (Fin r → F) →ₗ[F] F) :=
  {j ∈ M.E | f (A.col j) ≠ 0}

private theorem nonspanning_row (hA : Represents A M) (f : (Fin r → F) →ₗ[F] F)
    (hn : (rowSet M A f).Nonempty) : ¬ M.Spanning (M.E \ rowSet M A f) := by
  intro hs
  obtain ⟨j,hj,hne⟩ := hn
  have hker : shore A (M.E \ rowSet M A f) ≤ LinearMap.ker f := by
    apply span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    exact not_not.mp (fun h ↦ hk.2 ⟨hk.1,h⟩)
  exact hne (hker ((spanning_columns hA sdiff_subset).mp hs j hj))

private theorem cocircuit_row (hA : Represents A M) (hq : M.IsCocircuit Q) :
    ∃ f : (Fin r → F) →ₗ[F] F, rowSet M A f = Q := by
  classical
  have hmin := Matroid.isCocircuit_iff_minimal_compl_nonspanning.mp hq
  have hn := hmin.1
  change ¬ M.Spanning (M.E \ Q) at hn
  rw [spanning_columns hA sdiff_subset] at hn
  push Not at hn
  obtain ⟨j,hj,hv⟩ := hn
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hv
  have hsub : rowSet M A f ⊆ Q := by
    intro k hk
    by_contra h
    exact hk.2 (hker (subset_span (mem_image_of_mem _ (show k ∈ M.E \ Q from ⟨hk.1,h⟩))))
  exact ⟨f,hsub.antisymm (hmin.2 (nonspanning_row hA f ⟨j,hj,hf⟩) hsub)⟩

private theorem shore_zero_at {S : Set α} {i : Fin r} (h : ∀ j ∈ S, A i j = 0)
    {z} (hz : z ∈ shore A S) : z i = 0 := by
  let P := LinearMap.proj (R := F) (φ := fun _ : Fin r ↦ F) i
  have hh : shore A S ≤ LinearMap.ker P := span_le.mpr (by rintro _ ⟨j,hj,rfl⟩; exact h j hj)
  exact hh hz

private theorem empty_of_separated (hc : KConnected 2 M) (hA : Represents A M) {X : Set α}
    (hX : X ⊆ M.E) (hd : Disjoint (shore A X) (shore A (M.E \ X))) :
    X = ∅ ∨ M.E \ X = ∅ := by
  by_contra! h
  have h0 : connectivity M X = 0 := (shore_dimension hA hX).symm.trans
    (Submodule.finrank_eq_zero.mpr (disjoint_iff.mp hd))
  exact hc 1 (by decide) X ⟨hX,(Set.ncard_pos X.toFinite).mpr h.1,
    (Set.ncard_pos (M.E \ X).toFinite).mpr h.2,by omega⟩

private def atomV (i : Fin r) (j : Fin r) : F := if i = j then 1 else 0

/-- Every nonseparating cocircuit of a graph is a vertex star, with the same labels.
Loops have zero incidence and cannot enter the cocircuit. -/
theorem nonseparating_cocircuit_is_star (hA : Represents A M) (t h : α → Fin r)
    (he : ∀ j ∈ M.E, A.col j = endCol (t j) (h j)) (hq : M.IsCocircuit Q)
    (hc : KConnected 2 (M.delete Q)) : ∃ i, Q = {j ∈ M.E | A i j ≠ 0} := by
  classical
  obtain ⟨l,hl⟩ := cocircuit_row hA hq
  let p (i : Fin r) := l (atomV i)
  have grad (j) (hj : j ∈ M.E) : l (A.col j) = p (h j) - p (t j) := by
    rw [he j hj,show endCol (t j) (h j) = atomV (h j) - atomV (t j) from rfl,map_sub]
  let N := M.delete Q
  have eqend (j) (hj : j ∈ N.E) : p (h j) = p (t j) := sub_eq_zero.mp (by
    rw [← grad j hj.1]; exact not_not.mp fun hn ↦ hj.2 (hl ▸ (show j ∈ rowSet M A l from ⟨hj.1,hn⟩)))
  let X := {j ∈ N.E | p (t j) = 0}
  let Y := N.E \ X
  have hX : X ⊆ N.E := sep_subset _ _
  have away (j i) (hj : j ∈ M.E) (hi : p i ≠ p (t j)) (hh : p (h j) = p (t j)) : A i j = 0 := by
    have ht : t j ≠ i := fun heq ↦ hi (congrArg p heq.symm)
    have hh' : h j ≠ i := fun heq ↦ hi ((congrArg p heq).symm.trans hh)
    simpa [endCol,ht,hh'] using congrFun (he j hj) i
  have hd : Disjoint (shore A X) (shore A Y) := by
    apply Submodule.disjoint_def.mpr
    intro z hzX hzY; funext i
    by_cases hi : p i = 0
    · exact shore_zero_at (S := Y) (fun j hj ↦ away j i hj.1.1
        (fun eq ↦ hj.2 ⟨hj.1,eq.symm.trans hi⟩) (eqend j hj.1)) hzY
    · exact shore_zero_at (S := X) (fun j hj ↦ away j i hj.1.1
        (fun eq ↦ hi (eq.trans hj.2)) (eqend j hj.1)) hzX
  have sides := empty_of_separated hc (represents_delete hA Q) hX hd
  obtain ⟨q,hqQ⟩ := hq.nonempty
  have hqE := hq.subset_ground hqQ
  have hdiff : p (h q) ≠ p (t q) := by
    intro hh; have hn := (show q ∈ rowSet M A l from hl.symm ▸ hqQ).2
    exact hn (by rw [grad q hqE,hh,sub_self])
  have hpair : t q ≠ h q := fun hh ↦ hdiff (congrArg p hh.symm)
  have pick : ∃ i, (i = t q ∨ i = h q) ∧ ∀ j ∈ N.E, p i ≠ p (t j) := by
    have casesF := (by decide : ∀ x y : F, x ≠ y → (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) _ _ hdiff
    rcases sides with hs | hs
    · have nz (j) (hj : j ∈ N.E) : p (t j) ≠ 0 := fun hz ↦ (hs ▸ (show j ∈ X from ⟨hj,hz⟩) : j ∈ (∅ : Set α)).elim
      obtain ⟨i,hi,hp⟩ : ∃ i, (i = t q ∨ i = h q) ∧ p i = 0 :=
        casesF.elim (fun hh ↦ ⟨_,Or.inr rfl,hh.1⟩) (fun hh ↦ ⟨_,Or.inl rfl,hh.2⟩)
      exact ⟨i,hi,fun j hj eq ↦ nz j hj (eq.symm.trans hp)⟩
    · have is0 (j) (hj : j ∈ N.E) : p (t j) = 0 := by
        by_contra hh
        exact (hs ▸ (show j ∈ N.E \ X from ⟨hj,fun hx ↦ hh hx.2⟩) : j ∈ (∅ : Set α)).elim
      obtain ⟨i,hi,hp⟩ : ∃ i, (i = t q ∨ i = h q) ∧ p i = 1 :=
        casesF.elim (fun hh ↦ ⟨_,Or.inl rfl,hh.2⟩) (fun hh ↦ ⟨_,Or.inr rfl,hh.1⟩)
      exact ⟨i,hi,fun j hj eq ↦ one_ne_zero (hp.symm.trans (eq.trans (is0 j hj)))⟩
  obtain ⟨i,hi,hn⟩ := pick
  let P := LinearMap.proj (R := F) (φ := fun _ : Fin r ↦ F) i
  have hsub : rowSet M A P ⊆ Q := by
    intro j hj; by_contra hh
    exact hj.2 (away j i hj.1 (hn j ⟨hj.1,hh⟩) (eqend j ⟨hj.1,hh⟩))
  have hnq : q ∈ rowSet M A P := by
    refine ⟨hqE,?_⟩; change A.col q i ≠ 0; rw [he q hqE]
    rcases hi with hi | hi <;> rw [hi] <;> simp [endCol,hpair,hpair.symm]
  exact ⟨i,((Matroid.isCocircuit_iff_minimal_compl_nonspanning.mp hq).2
    (nonspanning_row hA P ⟨q,hnq⟩) hsub).antisymm hsub⟩

private theorem circuit_row_trace {x : α} {C : Set α} (hA : Represents A M)
    (hC : M.IsCircuit C) (hx : x ∈ C) (i : Fin r) :
    A i x = ((C ∩ {j ∈ (M.delete {x}).E | A i j ≠ 0}).ncard : F) := by
  classical
  let U := C \ {x}
  let T := C ∩ {j ∈ (M.delete {x}).E | A i j ≠ 0}
  have hc : insert x U = C := by ext; simp [U]; grind
  have hz := congrFun (circuit_sum hA hC) i
  rw [← hc,sum_insert _ (show x ∉ U from fun h ↦ h.2 rfl)] at hz
  change A i x + (colSum A.col U) i = 0 at hz
  have he : A i x = (colSum A.col U) i := by
    simpa only [ZMod.neg_eq_self_mod_two] using eq_neg_of_add_eq_zero_left hz
  rw [he,colSum,Finset.sum_apply,ncard_eq_toFinset_card']
  have hT : T.toFinset = U.toFinset.filter (fun j ↦ A i j ≠ 0) := by
    ext j; simp only [mem_toFinset,Finset.mem_filter]; change
      (j ∈ C ∧ (j ∈ M.E ∧ j ∉ ({x} : Set α)) ∧ A i j ≠ 0) ↔
      (j ∈ C ∧ j ∉ ({x} : Set α)) ∧ A i j ≠ 0
    exact ⟨fun h ↦ ⟨⟨h.1,h.2.1.2⟩,h.2.2⟩,fun h ↦ ⟨h.1.1,⟨hC.subset_ground h.1.1,h.1.2⟩,h.2⟩⟩
  rw [hT,show ((U.toFinset.filter (fun j ↦ A i j ≠ 0)).card : F) =
    ∑ _j ∈ U.toFinset.filter (fun j ↦ A i j ≠ 0), (1 : F) by simp]
  rw [Finset.sum_filter]; apply Finset.sum_congr
  · ext j; simp
  · intro j _; exact (by decide : ∀ z : F, z = if z ≠ 0 then 1 else 0) _

/-- For a graphic single-element extension and a circuit through its new edge, at most two
distinct nonseparating cocircuits of the deletion meet the circuit oddly. The two possible
sets are the stars of the new edge's endpoints restricted to the old ground. -/
theorem graphic_extension_two_stars {x : α} {C : Set α} (hg : Graphic M)
    (hC : M.IsCircuit C) (hx : x ∈ C) : ∃ Q₁ Q₂ : Set α,
    ∀ Q, (M.delete {x}).IsCocircuit Q → KConnected 2 ((M.delete {x}).delete Q) →
      Odd (C ∩ Q).ncard → Q = Q₁ ∨ Q = Q₂ := by
  classical
  obtain ⟨n,B,hB,he⟩ := (graphic_iff_endpoint_rep _).mp hg
  obtain ⟨a,b,hab⟩ := he x (hC.subset_ground hx)
  have all (j : α) : ∃ c d : Fin n, j ∈ M.E → B.col j = endCol c d := by
    by_cases hj : j ∈ M.E
    · obtain ⟨c,d,h⟩ := he j hj; exact ⟨c,d,fun _ ↦ h⟩
    · exact ⟨a,a,fun h ↦ (hj h).elim⟩
  choose t h ends using all
  let N := M.delete {x}; let S (i : Fin n) := {j ∈ N.E | B i j ≠ 0}
  refine ⟨S a,S b,fun Q hq hc ho ↦ ?_⟩
  obtain ⟨i,hi⟩ := nonseparating_cocircuit_is_star (represents_delete hB {x}) t h
    (fun j hj ↦ ends j hj.1) hq hc
  have htrace := circuit_row_trace hB hC hx i
  rw [← hi] at htrace
  have hne : B.col x i ≠ 0 := fun hz ↦ Nat.not_even_iff_odd.mpr ho <|
    ZMod.natCast_eq_zero_iff_even.mp (htrace.symm.trans hz)
  rw [hab] at hne
  have hiab : i = a ∨ i = b := by by_contra! hn; exact hne (by simp [endCol,hn.1.symm,hn.2.symm])
  exact hiab.elim (fun hh ↦ Or.inl ((show Q = S i from hi).trans (congrArg S hh)))
    (fun hh ↦ Or.inr ((show Q = S i from hi).trans (congrArg S hh)))

end IntrinsicStars

section VertexCuts

open Module Submodule

variable [Fintype α] {M : Matroid α} {r : ℕ} {A : Matrix (Fin r) α F}

private abbrev Ends (M : Matroid α) (A : Matrix (Fin r) α F) :=
  ∀ j ∈ M.E, ∃ a b, A.col j = endCol a b

private def atVertex (M : Matroid α) (A : Matrix (Fin r) α F) (i : Fin r) :=
  {j ∈ M.E | A i j ≠ 0}

private def avoiding (M : Matroid α) (A : Matrix (Fin r) α F) (i k : Fin r) :=
  {j ∈ M.E | A i j = 0 ∧ A k j = 0}

private theorem ends_symm (a b : Fin r) : endCol a b = endCol b a := by
  funext j; simp only [endCol,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm]

private theorem other_end (he : Ends M A) {j u} (hj : j ∈ M.E) (hu : A u j ≠ 0) :
    ∃ v, u ≠ v ∧ A.col j = endCol u v := by
  obtain ⟨a,b,hab⟩ := he j hj
  change A.col j u ≠ 0 at hu; rw [hab] at hu
  by_cases h : a = u
  · subst a; exact ⟨b,fun eq ↦ hu (by simp [endCol,eq]),hab⟩
  · have hb : b = u := by by_contra hh; exact hu (by simp [endCol,h,hh])
    subst b; exact ⟨a,Ne.symm h,hab.trans (ends_symm _ _)⟩

private theorem even_space (he : Ends M A) {S : Set α} (hS : S ⊆ M.E) {z} (hz : z ∈ shore A S) :
    ∑ i, z i = 0 := by
  let l : (Fin r → F) →ₗ[F] F := ∑ i, LinearMap.proj i
  have hl (w : Fin r → F) : l w = ∑ i, w i := by simp [l]
  have hker : shore A S ≤ LinearMap.ker l := by
    apply span_le.mpr; rintro _ ⟨j,hj,rfl⟩; change l (A.col j) = 0
    obtain ⟨a,b,h⟩ := he j (hS hj); rw [hl,h]; simp [endCol,Finset.sum_sub_distrib]
  simpa only [← hl] using (show l z = 0 from hker hz)

private theorem connectivity_le_one_of_boundary (hA : Represents A M) (he : Ends M A)
    {X : Set α} (hX : X ⊆ M.E) (i k : Fin r)
    (hs : ∀ u, u ≠ i → u ≠ k → (∀ j ∈ X, A u j = 0) ∨ (∀ j ∈ M.E \ X, A u j = 0)) :
    connectivity M X ≤ 1 := by
  let U := shore A X ⊓ shore A (M.E \ X)
  let l : U →ₗ[F] F := (LinearMap.proj i).comp U.subtype
  have hinj : Function.Injective l := by
    apply (LinearMap.ker_eq_bot).mp; apply eq_bot_iff.mpr
    intro z hz; change z = 0; apply Subtype.ext; funext u
    have h0 : (z : Fin r → F) i = 0 := hz
    have hn (w) (hw : w ≠ k) : (z : Fin r → F) w = 0 := by
      by_cases h : w = i
      · simpa [h] using h0
      · exact (hs w h hw).elim (fun hh ↦ shore_zero_at hh z.2.1) (fun hh ↦ shore_zero_at hh z.2.2)
    by_cases hui : u = k
    · subst u; have hsum := even_space he hX z.2.1
      rw [Finset.sum_eq_single k (fun b _ hb ↦ hn b hb) (by simp)] at hsum; exact hsum
    · exact hn u hui
  rw [← shore_dimension hA hX]; simpa [U] using LinearMap.finrank_le_finrank_of_injective hinj

/-- Deleting two vertex rows' incident edges still connects any two surviving vertices of
degree at least two in a 3-connected graphic representation. Here connection is expressed
without paths: the binary incidence of the desired pair belongs to the surviving span. -/
theorem span_avoiding_two_vertices (hA : Represents A M) (he : Ends M A) (hc : KConnected 3 M)
    {i k a b : Fin r} (hai : a ≠ i) (hak : a ≠ k) (hbi : b ≠ i) (hbk : b ≠ k)
    (ha : 2 ≤ (atVertex M A a).ncard) (hb : 2 ≤ (atVertex M A b).ncard) :
    endCol a b ∈ shore A (avoiding M A i k) := by
  classical
  by_contra hn
  obtain ⟨l,hl,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  let p (u : Fin r) := l (atomV u)
  have grad (u w : Fin r) : l (endCol u w) = p w - p u := map_sub l (atomV w) (atomV u)
  have hab : p b ≠ p a := fun h ↦ hl (by rw [grad,h,sub_self])
  let X := {j ∈ M.E | ∃ u, u ≠ i ∧ u ≠ k ∧ p u = p a ∧ A u j ≠ 0}
  have hX : X ⊆ M.E := sep_subset ..
  have same (j) (hj : j ∈ X) (w : Fin r) (hwi : w ≠ i) (hwk : w ≠ k) (hw : A w j ≠ 0) :
      p w = p a := by
    obtain ⟨hjE,u,hui,huk,hu,huj⟩ := hj
    obtain ⟨v,huv,heq⟩ := other_end he hjE huj
    by_cases huw : u = w
    · simpa [← huw] using hu
    have hvw : v = w := by
      by_contra hh
      exact hw (by change A.col j w = 0; rw [heq]; simp [endCol,huw,hh])
    subst v
    have hz : j ∈ avoiding M A i k := ⟨hjE,by change A.col j i = 0; rw [heq]; simp [endCol,hui,hwi],
      by change A.col j k = 0; rw [heq]; simp [endCol,huk,hwk]⟩
    have h := hker (subset_span (mem_image_of_mem A.col hz)); change l (A.col j) = 0 at h
    rw [heq,grad,sub_eq_zero] at h; exact h.trans hu
  have haX : atVertex M A a ⊆ X := fun j hj ↦ ⟨hj.1,a,hai,hak,rfl,hj.2⟩
  have hbY : atVertex M A b ⊆ M.E \ X := fun j hj ↦ ⟨hj.1,fun h ↦ hab (same j h b hbi hbk hj.2)⟩
  have h1 := connectivity_le_one_of_boundary hA he hX i k (fun u hui huk ↦ by
    by_cases h : p u = p a
    · exact Or.inr fun j hj ↦ not_not.mp (fun hn ↦ hj.2 ⟨hj.1,u,hui,huk,h,hn⟩)
    · exact Or.inl fun j hj ↦ not_not.mp (fun hn ↦ h (same j hj u hui huk hn)))
  exact hc 2 (by decide) X ⟨hX,ha.trans (ncard_le_ncard haX),hb.trans (ncard_le_ncard hbY),by omega⟩

private theorem vertex_small_indep (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard)
    {S : Set α} (hS : S ⊆ M.E) (hcard : S.ncard ≤ 2) : M.Indep S := by
  have hsize := ncard_sdiff_add_ncard_of_subset hS
  have hlo : S.ncard ≤ connectivity M S := le_of_not_gt
    (fun h ↦ hc S.ncard (by omega) S ⟨hS,le_rfl,by omega,h⟩)
  have hr : rank M S ≤ S.ncard := by
    rw [← Nat.cast_le (α := ℕ∞),cast_rank,S.toFinite.cast_ncard_eq]; exact M.eRk_le_encard S
  have := rank_mono M (sdiff_subset (s := M.E) (t := S)); have := rank_ground_le M hS
  unfold connectivity at hlo; exact indep_iff_rank.mpr (by omega)

private theorem active_degree (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard) (hA : Represents A M)
    {u} (hu : (atVertex M A u).Nonempty) : 3 ≤ (atVertex M A u).ncard := by
  have hc' : KConnected 3 M.dual := by
    rintro j hj S ⟨hS,hsize,hsize',hh⟩
    exact hc j hj S ⟨hS,hsize,hsize',(connectivity_dual M hS) ▸ hh⟩
  by_contra! h
  have hsub : atVertex M A u ⊆ M.E := sep_subset ..
  have hdual := vertex_small_indep hc' hn (S := atVertex M A u) hsub (by omega)
  exact nonspanning_row hA (LinearMap.proj u) hu ((Matroid.coindep_iff_compl_spanning hsub).mp hdual)

private theorem col_active (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard) (hA : Represents A M)
    {j} (hj : j ∈ M.E) : ∃ u, A u j ≠ 0 := by
  have hj' := vertex_small_indep hc hn (singleton_subset_iff.mpr hj) (by simp)
  by_contra! h; exact ((hA _ hj'.subset_ground).mp hj').ne_zero (mem_singleton j) (funext h)

private theorem end_chain (i a b : Fin r) : endCol i a + endCol a b = endCol i b := by
  funext j; simp only [Pi.add_apply,endCol]; abel

private theorem end_right {i a : Fin r} (hia : i ≠ a) : endCol i a a ≠ 0 := by simp [endCol,hia]

/-- An active star in a 3-connected labelled graph is a cocircuit. The proof spans between
the other ends of all its edges with columns that do not meet the star. -/
theorem active_star_cocircuit (hA : Represents A M) (he : Ends M A) (hc : KConnected 3 M)
    (hn : 4 ≤ M.E.ncard) {i} (hi : (atVertex M A i).Nonempty) :
    M.IsCocircuit (atVertex M A i) := by
  apply Matroid.isCocircuit_iff_minimal_compl_nonspanning.mpr
  refine ⟨nonspanning_row hA (LinearMap.proj i) hi,?_⟩
  intro T hT hsub j hj
  by_contra hjT
  apply hT
  apply (spanning_columns hA sdiff_subset).mpr
  intro e hE
  by_cases het : e ∈ T
  · obtain ⟨a,hia,hjcol⟩ := other_end he hj.1 hj.2
    obtain ⟨b,hib,hecol⟩ := other_end he hE (hsub het).2
    have ha : (atVertex M A a).Nonempty := ⟨j,hj.1,by change A.col j a ≠ 0; rw [hjcol]; exact end_right hia⟩
    have hb : (atVertex M A b).Nonempty := ⟨e,hE,by change A.col e b ≠ 0; rw [hecol]; exact end_right hib⟩
    have hp := span_avoiding_two_vertices hA he hc hia.symm hia.symm hib.symm hib.symm
      (le_trans (by decide : 2 ≤ 3) (active_degree hc hn hA ha))
      (le_trans (by decide : 2 ≤ 3) (active_degree hc hn hA hb))
    have hs : avoiding M A i i ⊆ M.E \ T := fun k hk ↦ ⟨hk.1,fun h ↦ (hsub h).2 hk.2.1⟩
    rw [hecol,← end_chain i a b,← hjcol]
    exact add_mem (subset_span (mem_image_of_mem A.col (show j ∈ M.E \ T from ⟨hj.1,hjT⟩)))
      (span_mono (image_mono hs) hp)
  · exact subset_span (mem_image_of_mem A.col (show e ∈ M.E \ T from ⟨hE,het⟩))

private theorem contact_of_spanning {S X : Set α} (he : Ends M A) (hS : S ⊆ M.E)
    (hX : X ⊆ S) {a b : Fin r} (hAX : ∃ j ∈ X, A a j ≠ 0) (hBY : ∃ k ∈ S \ X, A b k ≠ 0)
    (hp : endCol a b ∈ shore A S) :
    ∃ q, (∃ j ∈ X, A q j ≠ 0) ∧ ∃ k ∈ S \ X, A q k ≠ 0 := by
  classical
  by_contra hn
  let activeX := {q | ∃ j ∈ X, A q j ≠ 0}
  let p (u : Fin r) : F := if u ∈ activeX then 1 else 0
  let l := dotProductEquiv F (Fin r) p
  have grad (u v : Fin r) : l (endCol u v) = p v - p u := by
    change p ⬝ᵥ endCol u v = _
    simp only [dotProduct,endCol,mul_sub,Finset.sum_sub_distrib,mul_ite]; simp
  have hk : shore A S ≤ LinearMap.ker l := by
    apply span_le.mpr; rintro _ ⟨j,hj,rfl⟩
    obtain ⟨u,v,heq⟩ := he j (hS hj); change l (A.col j) = 0; rw [heq,grad,sub_eq_zero]
    by_cases huv : u = v
    · rw [huv]
    have hu : A u j ≠ 0 := by change A.col j u ≠ 0; rw [heq,endCol_left huv]; exact one_ne_zero
    have hv : A v j ≠ 0 := by change A.col j v ≠ 0; rw [heq]; exact end_right huv
    by_cases hx : j ∈ X
    · simp [p,show u ∈ activeX from ⟨j,hx,hu⟩,show v ∈ activeX from ⟨j,hx,hv⟩]
    · have hw (w) (hw : A w j ≠ 0) : w ∉ activeX := fun ha ↦ hn ⟨w,ha,j,⟨hj,hx⟩,hw⟩
      simp [p,hw u hu,hw v hv]
  have hz := hk hp; change l (endCol a b) = 0 at hz
  rw [grad] at hz
  have hb : b ∉ activeX := fun h ↦ hn ⟨b,h,hBY⟩
  simpa [p,hb,show a ∈ activeX from hAX] using hz

/-- The graph left by deleting a vertex star has a connected cycle matroid. A putative
1-separation has two incident edges on opposite shores. Joining their other endpoints away
from both the star and the incidence vertex forces a nonzero vector on the interface. -/
theorem delete_vertex_star_connected (hA : Represents A M) (he : Ends M A) (hc : KConnected 3 M)
    (hn : 4 ≤ M.E.ncard) (i : Fin r) : KConnected 2 (M.delete (atVertex M A i)) := by
  classical
  let N := M.delete (atVertex M A i)
  have nh (j) (hj : j ∈ N.E) : A i j = 0 := not_not.mp (fun h ↦ hj.2 ⟨hj.1,h⟩)
  have hdeg (j u) (hj : j ∈ M.E) (hu : A u j ≠ 0) : 2 ≤ (atVertex M A u).ncard :=
    le_trans (by decide : 2 ≤ 3) (active_degree hc hn hA ⟨j,hj,hu⟩)
  intro n hlt X hsep
  obtain ⟨hX,hx,hy,hconn⟩ := hsep
  change X ⊆ N.E at hX; change n ≤ (N.E \ X).ncard at hy
  change connectivity N X < n at hconn
  have hn1 : n = 1 := by omega
  subst n
  obtain ⟨j,hj⟩ := (Set.ncard_pos X.toFinite).mp hx
  obtain ⟨k,hk⟩ := (Set.ncard_pos (N.E \ X).toFinite).mp hy
  obtain ⟨a,ha⟩ := col_active hc hn hA (hX hj).1
  obtain ⟨b,hb⟩ := col_active hc hn hA hk.1.1
  have hai : a ≠ i := fun h ↦ ha (h ▸ nh j (hX hj))
  have hbi : b ≠ i := fun h ↦ hb (h ▸ nh k hk.1)
  have hp := span_avoiding_two_vertices hA he hc hai hai hbi hbi
    (hdeg j a (hX hj).1 ha) (hdeg k b hk.1.1 hb)
  have hs : avoiding M A i i ⊆ N.E := fun _ h ↦ ⟨h.1,fun h' ↦ h'.2 h.2.1⟩
  obtain ⟨q,⟨u,hu,hqu⟩,w,hw,hqw⟩ := contact_of_spanning he (M := M) (S := N.E) sdiff_subset hX
    ⟨j,hj,ha⟩ ⟨k,hk,hb⟩ (span_mono (image_mono hs) hp)
  obtain ⟨c,hqc,huc⟩ := other_end he (hX hu).1 hqu
  obtain ⟨d,hqd,hwd⟩ := other_end he hw.1.1 hqw
  have hcu : A c u ≠ 0 := by change A.col u c ≠ 0; rw [huc]; exact end_right hqc
  have hdw : A d w ≠ 0 := by change A.col w d ≠ 0; rw [hwd]; exact end_right hqd
  have hci : c ≠ i := fun h ↦ hcu (h ▸ nh u (hX hu))
  have hdi : d ≠ i := fun h ↦ hdw (h ▸ nh w hw.1)
  have path := span_avoiding_two_vertices hA he hc hci hqc.symm hdi hqd.symm
    (hdeg u c (hX hu).1 hcu) (hdeg w d hw.1.1 hdw)
  obtain ⟨T,hT,hpath⟩ := shore_sum_exists path
  have hTN : T ⊆ N.E := fun j hj ↦ ⟨(hT hj).1,fun h' ↦ h'.2 (hT hj).2.1⟩
  let L := colSum A.col (T ∩ X); let R := colSum A.col (T ∩ (N.E \ X))
  have hLR : L + R = endCol c d := (sum_partition A.col (hTN.trans (by rw [union_sdiff_cancel hX]))
    disjoint_sdiff_right).symm.trans hpath
  have hcross : A.col u + L = A.col w - R := by
    rw [eq_sub_iff_add_eq,add_assoc,hLR,huc,hwd,end_chain]
  have hL : L ∈ shore A X := sum_in_shore inter_subset_right
  have hR : R ∈ shore A (N.E \ X) := sum_in_shore inter_subset_right
  have hmem : A.col u + L ∈ shore A X ⊓ shore A (N.E \ X) :=
    ⟨add_mem (subset_span (mem_image_of_mem _ hu)) hL,
      hcross ▸ sub_mem (subset_span (mem_image_of_mem _ hw)) hR⟩
  have hbot := Submodule.finrank_eq_zero.mp ((shore_dimension (represents_delete hA _) hX).trans
    (show connectivity N X = 0 by omega))
  rw [hbot] at hmem
  have hh := congrFun (show A.col u + L = 0 from hmem) q
  have hL0 : L q = 0 := shore_zero_at (S := T) (fun _ ht ↦ (hT ht).2.2)
    (sum_in_shore (A := A) (T := T ∩ X) inter_subset_left)
  exact hqu (by simpa [hL0] using hh)

private theorem active_stars_inj (hA : Represents A M) (he : Ends M A) (hc : KConnected 3 M)
    (hn : 4 ≤ M.E.ncard) {i k} (hi : (atVertex M A i).Nonempty)
    (hik : atVertex M A i = atVertex M A k) : i = k := by
  by_contra hne
  have hcard := active_degree hc hn hA hi
  obtain ⟨u,w,hu,hw,huw⟩ := (one_lt_ncard_iff (atVertex M A i).toFinite).mp (by omega)
  have hcol (j) (hj : j ∈ atVertex M A i) : A.col j = endCol i k := by
    obtain ⟨v,hiv,hc⟩ := other_end he hj.1 hj.2
    have hnz := (show j ∈ atVertex M A k from hik ▸ hj).2
    have hvk : v = k := by by_contra h; exact hnz (by change A.col j k = 0; rw [hc]; simp [endCol,hne,h])
    simpa [hvk] using hc
  have hsub := insert_subset hu.1 (singleton_subset_iff.mpr hw.1)
  have hind := (hA _ hsub).mp (vertex_small_indep hc hn hsub (by simp [ncard_insert_of_notMem,huw]))
  exact huw (hind.injOn (mem_insert ..) (by simp) ((hcol _ hu).trans (hcol _ hw).symm))

/-- The exceptional column of a graphic graft on a 3-connected graphic deletion has
weight at most two in the *given* graph, not merely in some realization. The circuit
hypothesis excludes a new coloop and allows an exceptional loop. -/
theorem graphic_graft_weight_le_two {x : α} {C : Set α} (hA : Represents A M)
    (he : Ends (M.delete {x}) A) (hc : KConnected 3 (M.delete {x}))
    (hn : 4 ≤ (M.delete {x}).E.ncard) (hg : Graphic M) (hC : M.IsCircuit C) (hx : x ∈ C) :
    ({i | A i x ≠ 0} : Set _).ncard ≤ 2 := by
  classical
  let N := M.delete {x}; let S := {i | A i x ≠ 0}; let Q := atVertex N A
  have hd := represents_delete hA {x}
  obtain ⟨Q₁,Q₂,H⟩ := graphic_extension_two_stars hg hC hx
  have odd {i} (hi : i ∈ S) : Odd (C ∩ Q i).ncard := by
    apply Nat.not_even_iff_odd.mp; intro hev
    exact hi ((circuit_row_trace hA hC hx i).trans (ZMod.natCast_eq_zero_iff_even.mpr hev))
  have act {i} (hi : i ∈ S) : (Q i).Nonempty := by
    by_contra! h; have h' := odd hi; simp [h] at h'
  have sub : Q '' S ⊆ {Q₁,Q₂} := by
    rintro _ ⟨i,hi,rfl⟩
    exact H _ (active_star_cocircuit hd he hc hn (act hi))
      (delete_vertex_star_connected hd he hc hn i) (odd hi)
  have inj : InjOn Q S := fun i hi _ _ hik ↦ active_stars_inj hd he hc hn (act hi) hik
  change S.ncard ≤ 2
  rw [← inj.ncard_image]; exact (ncard_le_ncard sub).trans (by
    by_cases h : Q₁ = Q₂ <;> simp [h,ncard_insert_of_notMem])

end VertexCuts

section GraftTests

open Module Submodule

private abbrev supportV {r : ℕ} (z : Fin r → F) := {i | z i ≠ 0}

private theorem merge_weight {r : ℕ} {a b : Fin r} (hab : a ≠ b) (z : Fin r → F) :
    (supportV (mergeVertices a b z)).ncard + (if z a ≠ 0 ∧ z b ≠ 0 then 2 else 0) =
      (supportV z).ncard := by
  classical
  let S := supportV z \ {a,b}
  have hna : a ∉ S := fun h ↦ h.2 (mem_insert ..)
  have hnb : b ∉ S := fun h ↦ h.2 (by simp)
  have split (v : Fin r → F) (hv : supportV v \ {a,b} = S) :
      (supportV v).ncard = S.ncard + (if v a = 0 then 0 else 1) + (if v b = 0 then 0 else 1) := by
    have hs : supportV v = (if v b = 0 then id else insert b)
        ((if v a = 0 then id else insert a) S) := by
      rw [← hv]; ext k; by_cases ha : v a = 0 <;> by_cases hb : v b = 0 <;>
        simp [supportV,ha,hb] <;> grind
    have hb' : b ∉ insert a S := by simp [Ne.symm hab,hnb]
    rw [hs]; split_ifs <;> simp [ncard_insert_of_notMem hna,ncard_insert_of_notMem hnb,
      ncard_insert_of_notMem hb']
  have hout {u} (hua : u ≠ a) (hub : u ≠ b) : mergeVertices a b z u = z u := by
    simp [mergeVertices_apply,endCol,hua.symm,hub.symm]
  have hS : supportV (mergeVertices a b z) \ {a,b} = S := by
    ext u; by_cases ha : u = a <;> by_cases hb : u = b <;> simp [S,supportV,ha,hb,hout]
  have va : mergeVertices a b z a = 0 := by simp [mergeVertices_apply,endCol_left hab]
  have vb : mergeVertices a b z b = z b - z a := by simp [mergeVertices_apply,endCol,hab]
  rw [split _ hS,split z rfl,va,vb]
  rcases (by decide : ∀ k : F, k = 0 ∨ k = 1) (z a) with ha | ha <;>
    rcases (by decide : ∀ k : F, k = 0 ∨ k = 1) (z b) with hb | hb <;> simp [ha,hb] <;> omega

variable [Fintype α] {M : Matroid α} {r : ℕ} {A : Matrix (Fin r) α F}

/-- If a contraction of an ordinary edge gives a 3-connected graphic deletion after
discarding redundant edges, both contracted vertices are coloured and there were exactly
four colours. The retained edges must still span the ordinary contracted graph. -/
theorem MinimalNongraphic.colours_of_contraction (hm : MinimalNongraphic M) (hA : Represents A M)
    {x j : α} (hx : x ∈ M.E) (hxc : ¬ M.IsColoop x) (hj : j ∈ M.E) (hxj : x ≠ j)
    (he : Ends (M.delete {x}) A) (hbig : 4 ≤ (supportV (A.col x)).ncard)
    {a b : Fin r} (hab : a ≠ b) (heq : A.col j = endCol a b)
    (D : Set α) (hxD : x ∉ D)
    (hsp : ((M.contract {j}).delete {x}).Spanning (((M.contract {j}).delete D).delete {x}).E)
    (hc : KConnected 3 (((M.contract {j}).delete D).delete {x}))
    (hsize : 4 ≤ (((M.contract {j}).delete D).delete {x}).E.ncard) :
    (supportV (A.col x)).ncard = 4 ∧ A a x ≠ 0 ∧ A b x ≠ 0 := by
  classical
  let N := M.contract {j}; let H := N.delete D; let T := mergeVertices a b
  let B : Matrix (Fin r) α F := fun i k ↦ T (A.col k) i
  have hB : Represents B N := graft_contract_rep hA hj hab heq
  have hBH := represents_delete hB D
  have hxe : x ∈ H.E := ⟨⟨hx,hxj⟩,hxD⟩
  have hng : ¬ N.IsColoop x := fun h ↦ hxc (Matroid.contract_isColoop_iff.mp h).1
  have hNsp : N.Spanning (N.E \ {x}) := not_not.mp (mt Matroid.isColoop_iff_sdiff_not_spanning.mpr hng)
  have hs : (H.delete {x}).E ⊆ (N.delete {x}).E := fun k hk ↦ ⟨hk.1.1,hk.2⟩
  have hle : shore B (N.E \ {x}) ≤ shore B ((H.delete {x}).E) := by
    apply span_le.mpr; rintro _ ⟨k,hk,rfl⟩
    exact (spanning_columns (represents_delete hB {x}) hs).mp hsp k hk
  have hcirc : ¬ H.IsColoop x := by
    rw [Matroid.isColoop_iff_sdiff_not_spanning,not_not]
    apply (spanning_columns hBH sdiff_subset).mpr
    intro k hk; exact hle ((spanning_columns hB sdiff_subset).mp hNsp k hk.1)
  rw [Matroid.isColoop_iff_forall_notMem_isCircuit hxe] at hcirc; push Not at hcirc
  obtain ⟨C,hC,hxC⟩ := hcirc
  have ends : Ends (H.delete {x}) B := by
    intro k hk; obtain ⟨u,v,hh⟩ := he k ⟨hk.1.1.1,hk.2⟩
    exact ⟨_,_,(congrArg T hh).trans (mergeVertices_endCol hab u v)⟩
  have hm' : H.IsStrictMinor M := Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨M.contract_delete_isMinor _ _,
    fun eq ↦ (show j ∉ H.E from fun h ↦ h.1.2 rfl) (eq.symm ▸ hj)⟩
  have hbound := graphic_graft_weight_le_two hBH ends hc hsize (hm.2 _ hm') hC hxC
  have hcount := merge_weight hab (A.col x)
  change (supportV (mergeVertices a b (A.col x))).ncard ≤ 2 at hbound
  split_ifs at hcount with h
  · exact ⟨by omega,h⟩
  · omega

end GraftTests

section LargeCuts

variable [Fintype α] {M : Matroid α} {x : α}

/-- No 2-separation with at least three elements on each shore. Small shores and
1-separations are not included in this predicate. -/
def NoLargeTwoCut (N : Matroid α) := ∀ S ⊆ N.E, 3 ≤ S.ncard → 3 ≤ (N.E \ S).ncard →
  2 ≤ connectivity N S

private theorem intersection_rank_lower (hc : KConnected 3 M) {S T U V : Set α}
    (hS : S ⊆ M.E \ {x}) (hT : M.E \ S = insert x T)
    (hU : U ⊆ M.E \ {x}) (hV : M.E \ U = insert x V)
    (ha : 2 ≤ (S ∩ U).ncard) (hb : 2 ≤ (T ∩ V).ncard) :
    rank M M.E + 2 ≤ rank M (S ∩ U) + rank M (insert x (T ∪ V)) := by
  have hcomp : M.E \ (S ∩ U) = insert x (T ∪ V) := by
    rw [sdiff_inter,hT,hV]; ext k; simp only [mem_union,mem_insert_iff]; tauto
  have hb' : 2 ≤ (M.E \ (S ∩ U)).ncard := by
    rw [hcomp]; exact hb.trans (ncard_le_ncard (inter_subset_left.trans (subset_union_left.trans (subset_insert ..))))
  have hsub := (inter_subset_left (t := U)).trans (hS.trans sdiff_subset)
  have hconn : 2 ≤ connectivity M (S ∩ U) := le_of_not_gt (fun h ↦ hc 2 (by decide) _ ⟨hsub,ha,hb',h⟩)
  unfold connectivity at hconn; rw [hcomp] at hconn; omega

private theorem complement_parts {S T : Set α} (hx : x ∈ M.E) (hS : S ⊆ M.E \ {x})
    (hT : (M.E \ {x}) \ S = T) : M.E \ S = insert x T ∧ M.E \ T = insert x S := by
  subst T; constructor <;> ext k <;> specialize @hS k <;>
    simp only [mem_sdiff,mem_singleton_iff,mem_insert_iff] at * <;> grind

private theorem opposite_small (hc : KConnected 3 M) (hx : x ∈ M.E) {A B C D : Set α}
    (hA : A ⊆ M.E \ {x}) (hB : (M.E \ {x}) \ A = B)
    (hC : C ⊆ M.E \ {x}) (hD : (M.E \ {x}) \ C = D)
    (hdel : rank M A + rank M B ≤ rank M M.E + 1)
    (hcon : rank M (insert x C) + rank M (insert x D) ≤ rank M M.E + 2) :
    (A ∩ C).ncard < 2 ∨ (B ∩ D).ncard < 2 := by
  by_contra! hh
  have cp := complement_parts hx hA hB; have cq := complement_parts hx hC hD
  have hB' : B ⊆ M.E \ {x} := hB ▸ sdiff_subset
  have hD' : D ⊆ M.E \ {x} := hD ▸ sdiff_subset
  have ha := intersection_rank_lower hc hA cp.1 hC cq.1 hh.1 hh.2
  have hb := intersection_rank_lower hc hB' cp.2 hD' cq.2 hh.2 hh.1
  have subm {P Q : Set α} (hP : P ⊆ M.E \ {x}) :
      rank M (insert x (P ∪ Q)) + rank M (P ∩ Q) ≤ rank M P + rank M (insert x Q) := by
    have hu : P ∪ insert x Q = insert x (P ∪ Q) := by ext; simp
    have hi : P ∩ insert x Q = P ∩ Q := by
      ext k; specialize @hP k; simp only [mem_sdiff,mem_singleton_iff,mem_inter_iff,mem_insert_iff] at *; tauto
    simpa only [hu,hi] using rank_submod M P (insert x Q)
  have h1 := subm (Q := C) hA; have h2 := subm (Q := D) hB'; omega

/-- The large-shore alternative of Bixby's lemma, stated for the original labels. -/
theorem noLargeTwoCut_delete_or_contract (hc : KConnected 3 M) (hx : x ∈ M.E) :
    NoLargeTwoCut (M.delete {x}) ∨ NoLargeTwoCut (M.contract {x}) := by
  by_contra hn
  obtain ⟨hd,hc'⟩ := not_or.mp hn
  unfold NoLargeTwoCut at hd hc'; push Not at hd hc'
  obtain ⟨A,hA,hA3,hB3,hdel⟩ := hd; obtain ⟨C,hC,hC3,hD3,hcon⟩ := hc'
  let E := M.E \ {x}; let B := E \ A; let D := E \ C
  change 3 ≤ B.ncard at hB3; change 3 ≤ D.ncard at hD3
  change rank (M.delete {x}) A + rank (M.delete {x}) B - rank (M.delete {x}) E < 2 at hdel
  change rank (M.contract {x}) C + rank (M.contract {x}) D - rank (M.contract {x}) E < 2 at hcon
  have hB : B ⊆ E := sdiff_subset; have hD : D ⊆ E := sdiff_subset
  rw [rank_delete M hA,rank_delete M hB,rank_delete M (show E ⊆ M.E \ {x} from Subset.rfl)] at hdel
  have hsub : {x} ⊆ M.E := singleton_subset_iff.mpr hx
  have r1 := rank_contract M hsub hC; have r2 := rank_contract M hsub hD
  have r3 := rank_contract M hsub (show E ⊆ M.E \ {x} from Subset.rfl)
  have hfull : E ∪ {x} = M.E := sdiff_union_of_subset hsub
  rw [hfull] at r3; rw [union_singleton] at r1 r2
  have hrx : rank M {x} ≤ 1 := by
    rw [← Nat.cast_le (α := ℕ∞),cast_rank,Nat.cast_one]; simpa using M.eRk_le_encard {x}
  have := rank_mono M (show E ⊆ M.E from sdiff_subset)
  have h1 : rank M A + rank M B ≤ rank M M.E + 1 := by omega
  have h2 : rank M (insert x C) + rank M (insert x D) ≤ rank M M.E + 2 := by omega
  have hab := opposite_small hc hx hA (rfl : E \ A = B) hC (rfl : E \ C = D) h1 h2
  have hcd := opposite_small hc hx hA (rfl : E \ A = B) hD (sdiff_sdiff_cancel_left hC)
    h1 (by rwa [add_comm])
  have split {S P : Set α} (hs : S ⊆ E) : (S ∩ P).ncard + (S ∩ (E \ P)).ncard = S.ncard := by
    have heq : S ∩ (E \ P) = S \ P := by ext k; specialize @hs k; simp_all only [mem_inter_iff,mem_sdiff]; tauto
    rw [heq,ncard_inter_add_ncard_sdiff_eq_ncard]
  have hA' := split (P := C) hA; have hB' := split (P := C) hB
  have hC' := split (P := A) hC; have hD' := split (P := A) hD
  change _ + (A ∩ D).ncard = _ at hA'; change _ + (B ∩ D).ncard = _ at hB'
  change _ + (C ∩ B).ncard = _ at hC'; change _ + (D ∩ B).ncard = _ at hD'
  rw [inter_comm C A,inter_comm C B] at hC'; rw [inter_comm D A,inter_comm D B] at hD'
  change (A ∩ C).ncard < 2 ∨ (B ∩ D).ncard < 2 at hab
  change (A ∩ D).ncard < 2 ∨ (B ∩ C).ncard < 2 at hcd
  omega

end LargeCuts

section SimpleCore

variable [Fintype α] {M : Matroid α} {r : ℕ} {A : Matrix (Fin r) α F}

private theorem indep_two_columns (hA : Represents A M) {S : Set α} (hS : S ⊆ M.E)
    (hn : ∀ j ∈ S, A.col j ≠ 0) (hi : InjOn A.col S) (hsize : S.ncard ≤ 2) : M.Indep S := by
  rw [hA S hS]; rcases Nat.lt_or_eq_of_le hsize with hlt | heq
  · rcases (ncard_le_one_iff_eq S.toFinite).mp (show S.ncard ≤ 1 by omega) with rfl | ⟨j,rfl⟩
    · exact linearIndepOn_empty ..
    · exact LinearIndepOn.singleton (hn j rfl)
  obtain ⟨a,b,hab,rfl⟩ := ncard_eq_two.mp heq
  have ha := mem_insert a ({b} : Set α); have hb : b ∈ ({a,b} : Set α) := by simp
  rw [linearIndepOn_pair_iff A.col hab (hn a ha)]
  intro c; rcases (by decide : ∀ k : F, k = 0 ∨ k = 1) c with rfl | rfl
  · simpa using (hn b hb).symm
  · simpa using fun eq ↦ hab (hi ha hb eq)

private theorem cut_rank_dual (M : Matroid α) {S : Set α} (hs : S ⊆ M.E) :
    connectivity M S + S.ncard = rank M S + rank M.dual S := by
  have := rank_ground_le M hs; have := rank_dual M hs; unfold connectivity; omega

private theorem simple_core_of_reps (hA : Represents A M) (hnz : ∀ k ∈ M.E, A.col k ≠ 0)
    (hco : ∀ X ⊆ M.E, X.ncard ≤ 2 → M.Coindep X) (hc : NoLargeTwoCut M)
    {S : Set α} (hS : S ⊆ M.E) (hs : BijOn A.col S (A.col '' M.E)) :
    KConnected 3 (M.delete (M.E \ S)) := by
  classical
  have hcols : A.col '' S = A.col '' M.E := hs.image_eq
  let N := M.delete (M.E \ S)
  have hE : N.E = S := sdiff_sdiff_cancel_left hS
  have hN : Represents A N := represents_delete hA _

  intro n hlt X hsep
  obtain ⟨hX,hx,hy,hbad⟩ := hsep
  change X ⊆ N.E at hX; change n ≤ (N.E \ X).ncard at hy; change connectivity N X < n at hbad
  let Y := N.E \ X; let U := {j ∈ M.E | A.col j ∈ A.col '' X}; let V := M.E \ U
  have xu : X ⊆ U := fun j hj ↦ ⟨hS (hE ▸ hX hj),mem_image_of_mem _ hj⟩
  have yv : Y ⊆ V := by
    rintro j ⟨hj,hjX⟩; refine ⟨hS (hE ▸ hj),?_⟩
    rintro ⟨_,k,hk,hkj⟩; exact hjX (hs.injOn (hE ▸ hX hk) (hE ▸ hj) hkj ▸ hk)
  have hU : U ⊆ M.E := sep_subset ..; have hV : V ⊆ M.E := sdiff_subset
  have hu : A.col '' U = A.col '' X := (by rintro _ ⟨j,hj,rfl⟩; exact hj.2 : A.col '' U ⊆ A.col '' X).antisymm (image_mono xu)
  have hv : A.col '' V = A.col '' Y := by
    apply le_antisymm _ (image_mono yv); rintro _ ⟨j,hj,rfl⟩
    obtain ⟨k,hk,hkj⟩ := hs.surjOn (mem_image_of_mem A.col hj.1)
    exact ⟨k,⟨hE.symm ▸ hk,fun h ↦ hj.2 ⟨hj.1,k,h,hkj⟩⟩,hkj⟩
  have rX : rank M U = rank N X := by rw [rank_columns hA hU,rank_columns hN hX,hu]
  have rY : rank M V = rank N Y := by rw [rank_columns hA hV,rank_columns hN sdiff_subset,hv]
  have rE : rank M M.E = rank N N.E := by rw [rank_columns hA Subset.rfl,rank_columns hN Subset.rfl,hE,hcols]
  have con : connectivity M U = connectivity N X := by
    change rank M U + rank M V - _ = rank N X + rank N Y - _; rw [rX,rY,rE]
  have small {P Z : Set α} (hP : P ⊆ M.E) (hZ : Z ⊆ N.E) (hzp : Z ⊆ P)
      (h1 : P.ncard ≤ 2) (h2 : rank M P = rank N Z) : connectivity M P = Z.ncard := by
    have h := cut_rank_dual M hP
    rw [indep_iff_rank.mp (hco P hP h1),h2] at h
    have hzs : Z ⊆ S := hE ▸ hZ
    rw [indep_iff_rank.mp (indep_two_columns hN hZ (fun k hk ↦ hnz k (hS (hzs hk)))
      (hs.injOn.mono hzs) ((ncard_le_ncard hzp).trans h1))] at h; omega
  by_cases su : U.ncard ≤ 2
  · have h := small hU hX xu su rX; omega
  by_cases sv : V.ncard ≤ 2
  · have h := small hV (show Y ⊆ N.E from sdiff_subset) yv sv rY
    have h' : connectivity M V = connectivity M U := (connectivityLaws M U hU).1
    change n ≤ Y.ncard at hy; omega
  have h := hc U hU (by omega) (show 3 ≤ V.ncard by omega); omega

/-- Keep one representative of every parallel class. If the binary input is loopless and
cosimple and all its 2-separations have a small shore, the resulting labelled minor is
3-connected. The retained labels span the original ground. -/
theorem threeConnected_simple_core (hA : Represents A M) (hnz : ∀ k ∈ M.E, A.col k ≠ 0)
    (hco : ∀ X ⊆ M.E, X.ncard ≤ 2 → M.Coindep X) (hc : NoLargeTwoCut M) :
    ∃ S ⊆ M.E, M.Spanning S ∧ InjOn A.col S ∧ A.col '' S = A.col '' M.E ∧
      KConnected 3 (M.delete (M.E \ S)) := by
  obtain ⟨S,hS,hs⟩ := exists_subset_bijOn M.E A.col
  exact ⟨S,hS,(spanning_columns hA hS).mpr (fun j hj ↦ Submodule.subset_span (hs.image_eq.symm ▸ mem_image_of_mem A.col hj)),
    hs.injOn,hs.image_eq,simple_core_of_reps hA hnz hco hc hS hs⟩

private theorem three_dual_conn (hc : KConnected 3 M) : KConnected 3 M.dual := by
  rintro j hj X ⟨hX,h₁,h₂,h⟩; exact hc j hj X ⟨hX,h₁,h₂,(connectivity_dual M hX) ▸ h⟩

private theorem rank_bound_size (M : Matroid α) (S : Set α) : rank M S ≤ S.ncard := by
  rw [← Nat.cast_le (α := ℕ∞),cast_rank,S.toFinite.cast_ncard_eq]; exact M.eRk_le_encard S

/-- Counting distinct nonzero points, with redundant coordinates removed by restricting
to the column span. -/
private theorem binary_size_lt_pow (hA : Represents A M) (hc : KConnected 3 M)
    (hn : 4 ≤ M.E.ncard) : M.E.ncard < 2 ^ rank M M.E := by
  classical
  let V := shore A M.E
  let g : M.E → V := fun j ↦ ⟨A.col j,Submodule.subset_span (mem_image_of_mem _ j.2)⟩
  have hi : Function.Injective g := by
    intro j k heq; apply Subtype.ext; by_contra hne
    have hjk := vertex_small_indep hc hn (pair_subset j.2 k.2) (ncard_pair hne).le
    exact hne (((hA _ hjk.subset_ground).mp hjk).injOn (mem_insert ..) (by simp) (congrArg Subtype.val heq))
  have hmiss : ¬ Function.Surjective g := by
    intro h; obtain ⟨j,hj⟩ := h 0
    obtain ⟨u,hu⟩ := col_active hc hn hA j.2
    exact hu (congrFun (congrArg Subtype.val hj) u)
  have hlt := Fintype.card_lt_of_injective_of_notMem (f := g) hi (b := 0) (by
    rintro ⟨j,hj⟩; obtain ⟨u,hu⟩ := col_active hc hn hA j.2; exact hu (congrFun (congrArg Subtype.val hj) u))
  have equiv := (Module.finBasis F V).equivFun.toEquiv
  rw [Fintype.card_congr equiv,Fintype.card_fun,Fintype.card_fin,ZMod.card] at hlt
  simpa only [rank_columns hA Subset.rfl,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,V] using hlt

private theorem contract_has_core (hb : Binary M) (hc : KConnected 3 M) (hr4 : 4 ≤ rank M M.E)
    {j : α} (hj : j ∈ M.E) (hcut : NoLargeTwoCut (M.contract {j})) :
    ∃ S ⊆ (M.contract {j}).E, (M.contract {j}).Spanning S ∧ 4 ≤ S.ncard ∧
      KConnected 3 ((M.contract {j}).delete ((M.contract {j}).E \ S)) := by
  classical
  let N := M.contract {j}; have hjsub := singleton_subset_iff.mpr hj
  have hn := hr4.trans (rank_bound_size M M.E)
  obtain ⟨_,B,hB⟩ := binary_contract hb hjsub
  have hjin := vertex_small_indep hc (by omega) hjsub (by simp)
  have hco (X : Set α) (hX : X ⊆ N.E) (hs : X.ncard ≤ 2) : N.Coindep X := by
    change (M.contract {j}).dual.Indep X; rw [Matroid.dual_contract,Matroid.delete_indep_iff]
    exact ⟨vertex_small_indep (three_dual_conn hc) (by change 4 ≤ M.E.ncard; omega) (hX.trans sdiff_subset) hs,
      (subset_sdiff.mp hX).2⟩
  have hnz (k : α) (hk : k ∈ N.E) : B.col k ≠ 0 := by
    have hkj : k ≠ j := hk.2
    have hind : N.Indep {k} := hjin.isNonloop.contractElem_indep_iff.mpr ⟨Ne.symm hkj,
      vertex_small_indep hc (by omega) (pair_subset hj hk.1) (ncard_pair hkj.symm).le⟩
    exact ((hB _ hind.subset_ground).mp hind).ne_zero rfl
  obtain ⟨S,hS,hsp,_,_,hconn⟩ := threeConnected_simple_core hB hnz hco hcut
  refine ⟨S,hS,hsp,?_,hconn⟩
  let L := N.delete (N.E \ S); have hE : L.E = S := sdiff_sdiff_cancel_left hS
  have hrn := rank_contract M hjsub (show N.E ⊆ M.E \ {j} from Subset.rfl)
  rw [show N.E ∪ {j} = M.E from sdiff_union_of_subset hjsub,indep_iff_rank.mp hjin,ncard_singleton] at hrn
  have heq : rank N S = rank N N.E := congrArg ENat.toNat (hsp.eRk_eq.trans (Matroid.eRk_ground ..).symm)
  have hrl : rank L L.E = rank N S := (rank_delete N (D := N.E \ S) Subset.rfl).trans (congrArg (rank N) hE)
  change rank N N.E + 1 = rank M M.E at hrn
  have hrL : 3 ≤ rank L L.E := by omega
  by_contra! hsmall
  have hsz := rank_bound_size N S
  have h3 : L.E.ncard = 3 := by rw [hE]; omega
  have hg := (ncard_pos L.E.toFinite).mp (by omega : 0 < L.E.ncard)
  obtain ⟨k,hk⟩ := hg
  have hcard := ncard_sdiff_singleton_add_one hk
  have hsep := hconn 1 (by decide) {k}
  apply hsep ⟨singleton_subset_iff.mpr hk,by simp,by change 1 ≤ (L.E \ {k}).ncard; omega,?_⟩
  have ha := rank_bound_size L {k}; rw [ncard_singleton] at ha
  have hd := rank_bound_size L (L.E \ {k}); change rank L {k} + rank L (L.E \ {k}) - rank L L.E < 1; omega

end SimpleCore

section SmallRank

open Matrix Module Submodule

/-- On three rows the three two-point supports and the full support cannot all occur
in a TU matrix. The two-by-two minors force compatible signs; the three-by-three
minor of the pair columns then has even, nonzero determinant. -/
private theorem tu_omits_point (A : Matrix (Fin 3) α ℤ) (hA : Polyhedra.TotallyUnimodular A) :
    ∃ z : Fin 3 → F, z ≠ 0 ∧ z ∉ range (A.map (fun a ↦ (a : F))).col := by
  by_contra! h
  obtain ⟨p,hp⟩ := h ![1,1,0] (by decide)
  obtain ⟨q,hq⟩ := h ![0,1,1] (by decide)
  obtain ⟨s,hs⟩ := h ![1,0,1] (by decide)
  obtain ⟨t,ht⟩ := h ![1,1,1] (by decide)
  have bit (i j) : ((A i j : ℤ) : F) = 0 ↔ A i j = 0 := by
    obtain ⟨k,hk⟩ := hA.apply i j; rw [← hk]; cases k <;> decide
  have sign (i j) (hh : ((A i j : ℤ) : F) = 1) : A i j = 1 ∨ A i j = -1 := by
    obtain ⟨k,hk⟩ := hA.apply i j; rw [← hk] at hh ⊢; cases k <;> first | decide | exact (zero_ne_one hh).elim
  have zeroP : A 2 p = 0 := (bit ..).mp (congrFun hp 2)
  have zeroQ : A 0 q = 0 := (bit ..).mp (congrFun hq 0)
  have zeroS : A 1 s = 0 := (bit ..).mp (congrFun hs 1)
  have minor2 (i k : Fin 3) (j l : α) : Polyhedra.Ternary (A i j * A k l - A i l * A k j) := by
    obtain ⟨d,hd⟩ := (isTotallyUnimodular_iff A).mp hA 2 ![i,k] ![j,l]
    rw [det_fin_two] at hd; change (d : ℤ) = A i j * A k l - A i l * A k j at hd
    rw [← hd]; unfold Polyhedra.Ternary; cases d <;> decide
  have compat (a b c d : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
      (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) (hm : Polyhedra.Ternary (a*d-c*b)) : a*d = c*b := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
      rcases hd with rfl|rfl <;> norm_num [Polyhedra.Ternary] at *
  have st (i : Fin 3) : A i t = 1 ∨ A i t = -1 := sign i t (by fin_cases i <;> exact congrFun ht _)
  have sp := sign 0 p (congrFun hp 0); have sq := sign 1 q (congrFun hq 1); have ss := sign 2 s (congrFun hs 2)
  have h1 := compat _ _ _ _ sp (sign 1 p (congrFun hp 1)) (st 0) (st 1) (minor2 0 1 p t)
  have h2 := compat _ _ _ _ sq (sign 2 q (congrFun hq 2)) (st 1) (st 2) (minor2 1 2 q t)
  have h3 := compat _ _ _ _ ss (sign 0 s (congrFun hs 0)) (st 2) (st 0) (minor2 2 0 s t)
  have nz (a : ℤ) (ha : a = 1 ∨ a = -1) : a ≠ 0 := by omega
  have heq : A 0 p * A 1 q * A 2 s = A 0 s * A 1 p * A 2 q := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (nz _ (st 1)) (nz _ (st 2))) (nz _ (st 0)))
    calc _ = (A 0 p * A 1 t) * (A 1 q * A 2 t) * (A 2 s * A 0 t) := by ring
         _ = _ := by rw [h1,h2,h3]; ring
  obtain ⟨d,hd⟩ := (isTotallyUnimodular_iff A).mp hA 3 id ![p,q,s]
  rw [det_fin_three] at hd
  simp only [submatrix_apply,id_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    zeroP,zeroQ,zeroS,mul_zero,zero_mul,add_zero,zero_add,sub_zero] at hd
  change (d : ℤ) = A 0 p * A 1 q * A 2 s - A 0 p * A 1 s * A 2 q + A 0 s * A 1 p * A 2 q at hd
  rw [zeroS,mul_zero,zero_mul,sub_zero,← heq] at hd
  have := mul_ne_zero (mul_ne_zero (nz _ sp) (nz _ sq)) (nz _ ss)
  cases d <;> simp at hd <;> omega

variable [Fintype α] {M : Matroid α}

/-- Retaining coordinates need not retain the original row set. On the span of the
ground columns there is a faithful projection onto as many rows as the rank. -/
private theorem rank_coordinate_projection {r : ℕ} (B : Matrix (Fin r) α F) (hB : Represents B M) :
    ∃ f : Fin (rank M M.E) → Fin r, InjOn (fun (z : Fin r → F) ↦ z ∘ f) (shore B M.E) := by
  classical
  let V := shore B M.E
  let d := finrank F V
  let b := Module.finBasis F V
  let P : Matrix (Fin r) (Fin d) F := fun i j ↦ (b j : Fin r → F) i
  have hind : LinearIndependent F P.col := b.linearIndependent.map_injOn V.subtype V.injective_subtype.injOn
  obtain ⟨g,hg⟩ := (independent_iff_square P).mp hind
  let L := (LinearMap.funLeft F F g).comp V.subtype
  have hlin : LinearIndependent F (L ∘ b) := linearIndependent_col_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det (P.submatrix g id)).mpr (isUnit_iff_ne_zero.mpr hg))
  have htop := hlin.span_eq_top_of_card_eq_finrank' (by simp [d])
  have hsur : Function.Surjective L := by
    apply LinearMap.range_eq_top.mp; apply top_unique; rw [← htop]; exact span_le.mpr (range_comp_subset_range ..)
  have hi : Function.Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank F V = finrank F (Fin d → F) by simp [d])).mpr hsur
  rw [rank_columns hB Subset.rfl]; refine ⟨g,fun x hx y hy h ↦ ?_⟩
  exact congrArg Subtype.val (@hi ⟨x,hx⟩ ⟨y,hy⟩ h)

private theorem regular_three_coordinates (hr : Regular M) (hsize : rank M M.E ≤ 3) :
    ∃ (B : Matrix (Fin 3) α F) (z : Fin 3 → F), Represents B M ∧ z ≠ 0 ∧ z ∉ range B.col := by
  classical
  obtain ⟨r,A,htu,hr⟩ := hr
  let B := A.map fun a ↦ (a : F); have hB : Represents B M := (tuReduction _ _ htu M).mp hr
  cases r with
  | zero =>
    let T : (Fin 0 → F) →ₗ[F] (Fin 3 → F) := 0
    refine ⟨0,![1,1,1],fun X hX ↦ (hB X hX).trans ?_,by decide,?_⟩
    · exact (T.linearIndepOn_iff_of_injOn (v := B.col) (s := X)
        (fun _ _ _ _ _ ↦ Subsingleton.elim ..)).symm
    · rintro ⟨j,hj⟩; exact zero_ne_one (congrFun hj 0)
  | succ n =>
    obtain ⟨g,hg⟩ := rank_coordinate_projection B hB
    let f (i : Fin 3) : Fin (n+1) := if h : i.val < rank M M.E then g ⟨i,h⟩ else 0
    let T := LinearMap.funLeft F F f
    let Q := A.submatrix f id
    obtain ⟨z,hz,havoid⟩ := tu_omits_point Q (htu.submatrix f id)
    refine ⟨Q.map (fun a ↦ (a : F)),z,fun X hX ↦ (hB X hX).trans ?_,hz,havoid⟩
    apply Iff.symm; apply T.linearIndepOn_iff_of_injOn (v := B.col)
    have hle := span_mono (R := F) (image_mono (f := B.col) hX)
    intro u hu v hv huv; apply hg (hle hu) (hle hv); funext i
    have hi := congrFun huv (⟨i.val,by omega⟩ : Fin 3)
    simpa [T,LinearMap.funLeft,f,Function.comp_def,i.isLt] using hi

private abbrev ones3 : Fin 3 → F := ![1,1,1]

private def shear3 (p : Fin 3 → F) (i : Fin 3) :=
  (LinearMap.id : (Fin 3 → F) →ₗ[F] _) + (LinearMap.proj i).smulRight (p + ones3)

private theorem regular_three_rows (hr : Regular M) (hsize : rank M M.E ≤ 3) :
    ∃ B : Matrix (Fin 3) α F, Represents B M ∧ ∀ j, B.col j ≠ ones3 := by
  obtain ⟨A,p,hA,hp,havoid⟩ := regular_three_coordinates hr hsize
  have hf : ∀ u : Fin 3 → F, u ≠ 0 → ∃ i, u i = 1 := by decide
  obtain ⟨i,hi⟩ := hf p hp
  let T := shear3 p i
  have hfix (y : Fin 3 → F) : T (T y) = y := by
    have := (by decide : ∀ (p y : Fin 3 → F) (i : Fin 3), p i = 1 →
      (fun w : Fin 3 → F ↦ w + w i • (p + ones3)) (y + y i • (p + ones3)) = y)
    exact this _ _ _ hi
  have hTp : T p = ones3 := (by decide : ∀ (p : Fin 3 → F) (i : Fin 3), p i = 1 →
    p + p i • (p + ones3) = ones3) p i hi
  have hinj : Function.Injective T := Function.LeftInverse.injective hfix
  refine ⟨fun k j ↦ T (A.col j) k,fun X hX ↦ (hA X hX).trans
    (T.linearIndepOn_iff_of_injOn hinj.injOn).symm,?_⟩
  exact fun j hj ↦ havoid ⟨j,hinj (hj.trans hTp.symm)⟩

private def parity3 : Matrix (Fin 4) (Fin 3) F := !![1,0,0;0,1,0;0,0,1;1,1,1]
private theorem parity_inj : Function.Injective parity3.mulVecLin := by
  change ∀ ⦃u v : Fin 3 → F⦄, parity3 *ᵥ u = parity3 *ᵥ v → u = v; decide

theorem graphic_of_regular_rank_le_three (hr : Regular M) (hn : rank M M.E ≤ 3) : Graphic M := by
  obtain ⟨B,hB,h⟩ := regular_three_rows hr hn
  apply (graphic_iff_endpoint_rep M).mpr
  refine ⟨4,fun k j ↦ (parity3 *ᵥ B.col j) k,fun X hX ↦ (hB X hX).trans
    (parity3.mulVecLin.linearIndepOn_iff_of_injOn parity_inj.injOn).symm,fun j _ ↦ ?_⟩
  exact (by decide : ∀ u : Fin 3 → F, u ≠ ones3 → ∃ a b : Fin 4, parity3 *ᵥ u = endCol a b) _ (h j)

private def tetra : Digraph 4 6 := ⟨![3,3,3,0,0,1],![0,1,2,1,2,2]⟩
private def tetraRows : Matrix (Fin 3) (Fin 6) F := !![1,0,0,1,1,0;0,1,0,1,0,1;0,0,1,0,1,1]
private theorem tetra_rep {L : Matroid (Fin 6)} (hL : IsCycleMatroid tetra L) : Represents tetraRows L := by
  have heq : (inc tetra).col = parity3.mulVecLin ∘ tetraRows.col := by decide
  intro X hX; rw [hL.2 _ hX,heq,parity3.mulVecLin.linearIndepOn_iff_of_injOn parity_inj.injOn]

private theorem tetra_cographic {L : Matroid (Fin 6)} (hL : IsCycleMatroid tetra L) : Cographic L := by
  let D : Matrix (Fin 3) (Fin 6) F := !![1,1,0,1,0,0;1,0,1,0,1,0;0,1,1,0,0,1]
  let P : Matrix (Fin 4) (Fin 6) F := !![1,0,0,0,0,0;0,1,0,0,0,0;0,0,1,0,0,0;0,0,0,0,0,0]
  let H : Matrix (Fin 6) (Fin 3) F := !![0,0,0;0,0,0;0,0,0;1,0,0;0,1,0;0,0,1]
  have hd := represents_bond_of_certificate hL D P H (by dsimp only [D]; decide) (by dsimp only [D,P,H]; decide)
  apply (graphic_iff_endpoint_rep L.dual).mpr
  refine ⟨4,fun k j ↦ (parity3 *ᵥ D.col j) k,fun X hX ↦ (hd X hX).trans
    (parity3.mulVecLin.linearIndepOn_iff_of_injOn parity_inj.injOn).symm,fun j _ ↦ ?_⟩
  exact (by dsimp only [D]; decide : ∀ j : Fin 6, ∃ a b : Fin 4, parity3 *ᵥ D.col j = endCol a b) j

private theorem copy_of_columns {n m : ℕ} {N : Matroid (Fin n)} (hE : N.E = univ)
    {A : Matrix (Fin m) (Fin n) F} (hA : Represents A N)
    {B : Matrix (Fin m) α F} (hB : Represents B M) (l : M.E ↪ Fin n)
    (hl : ∀ j : M.E, A.col (l j) = B.col j.val) : HasMinorCopy N M := by
  refine ⟨l,?_⟩
  have heq : M.mapSetEmbedding l = N.delete (range l)ᶜ := by
    apply Matroid.ext_indep
    · simp [hE]
    intro X hX; change X ⊆ range l at hX
    rw [Matroid.mapSetEmbedding_indep_iff,and_iff_left hX,Matroid.delete_indep_iff,
      and_iff_left (disjoint_compl_right.mono_left hX),hA _ (hE.symm ▸ subset_univ _)]
    let S := l ⁻¹' X
    change M.Indep (Subtype.val '' S) ↔ _
    have hsub : Subtype.val '' S ⊆ M.E := by rintro _ ⟨j,_,rfl⟩; exact j.2
    rw [hB _ hsub]
    have hc : A.col ∘ l = B.col ∘ (Subtype.val : M.E → α) := funext hl
    have hs : l '' S = X := image_preimage_eq_of_subset hX
    rw [← hs]; exact ⟨fun hi ↦ (hc.symm ▸ hi.comp_of_image Subtype.val_injective.injOn).image_of_comp _ _,
      fun hi ↦ (hc ▸ hi.comp_of_image l.injective.injOn).image_of_comp _ _⟩
  rw [heq]; simpa using N.contract_delete_isMinor ∅ (range l)ᶜ

theorem planar_of_threeConnected_regular_rank_le_three (hr : Regular M) (hc : KConnected 3 M)
    (hfour : 4 ≤ M.E.ncard) (hn : rank M M.E ≤ 3) : Planar M := by
  obtain ⟨B,hB,h⟩ := regular_three_rows hr hn
  have nonzero (j : M.E) : B.col j ≠ 0 := by
    have hi := vertex_small_indep hc hfour (singleton_subset_iff.mpr j.2) (by simp)
    exact ((hB _ hi.subset_ground).mp hi).ne_zero rfl
  have pts : ∀ x : Fin 3 → F, x ≠ 0 → x ≠ ones3 → ∃ j, tetraRows.col j = x := by decide
  choose l hl using fun j : M.E ↦ pts _ (nonzero j) (h j)
  have hinj : Function.Injective l := by
    intro a b hab; apply Subtype.ext; by_contra hh
    have hi := vertex_small_indep hc hfour (pair_subset a.2 b.2) (ncard_pair hh).le
    exact hh (((hB _ hi.subset_ground).mp hi).injOn (mem_insert ..) (by simp)
      ((hl a).symm.trans ((congrArg tetraRows.col hab).trans (hl b))))
  obtain ⟨N,hN,_⟩ := existsUnique_cycleMatroid tetra
  have hcopy := copy_of_columns hN.1 (tetra_rep hN) hB ⟨l,hinj⟩ hl
  exact (planar_iff_graphic_cographic M).mpr ⟨graphic_of_regular_rank_le_three hr hn,
    Graphic.of_minorCopy (tetra_cographic hN) hcopy.dual⟩

/-- Small regular matroids cannot be excluded minors for graphicness. In sizes four
and higher 3-connectivity eliminates parallel pairs on both sides, so a rank-three
dual is a restriction of the self-dual planar tetrahedron. -/
theorem MinimalNongraphic.rank_corank (hm : MinimalNongraphic M) (hr : Regular M) :
    4 ≤ rank M M.E ∧ 4 ≤ rank M.dual M.E ∧ 8 ≤ M.E.ncard := by
  have h₁ : 4 ≤ rank M M.E := by by_contra! h; exact hm.1 (graphic_of_regular_rank_le_three hr (by omega))
  have hfour := h₁.trans (rank_bound_size M M.E)
  have h₂ : 4 ≤ rank M.dual M.E := by
    by_contra! h
    have hp := planar_of_threeConnected_regular_rank_le_three (regular_dual hr)
      (three_dual_conn (hm.threeConnected (regular_binary hr))) hfour (by change rank M.dual M.E ≤ 3; omega)
    exact hm.1 (by simpa [Cographic] using ((planar_iff_graphic_cographic _).mp hp).2)
  have hsum := rank_dual M (X := M.E) Subset.rfl
  rw [sdiff_self,show rank M ∅ = 0 by simp [BinaryMatroids.rank],add_zero] at hsum
  exact ⟨h₁,h₂,by omega⟩

end SmallRank

section Contractible

open GroupOptimization.MatroidMinors
variable [Fintype α] {M : Matroid α}

private def HasCoreAt (M : Matroid α) (j : α) := ∃ D : Set α,
  let N := M.contract {j}; let L := N.delete D
  N.Spanning L.E ∧ KConnected 3 L ∧ 4 ≤ L.E.ncard

private theorem del_full {D : Set α} (hD : M.Coindep D) :
    rank (M.delete D) (M.delete D).E = rank M M.E :=
  (rank_delete M Subset.rfl).trans (congrArg ENat.toNat (hD.compl_spanning.eRk_eq.trans (Matroid.eRk_ground ..).symm))

private theorem contract_coindep {C D : Set α} (hD : M.Coindep D) (hCD : Disjoint C D) :
    (M.contract C).Coindep D := by
  change (M.contract C).dual.Indep D; rw [Matroid.dual_contract,Matroid.delete_indep_iff]; exact ⟨hD,hCD.symm⟩

private theorem spanning_of_del_rank (N : Matroid α) (D : Set α)
    (h : rank (N.delete D) (N.delete D).E = rank N N.E) : N.Spanning (N.delete D).E := by
  have he := (rank_delete N (D := D) Subset.rfl).symm.trans h
  change N.Spanning (N.E \ D)
  rw [Matroid.spanning_iff_eRk_le sdiff_subset,← Matroid.eRk_ground,← cast_rank,← cast_rank,Nat.cast_le,he]

private theorem wheel_size {k : ℕ} (hw : IsWheelOfOrder k M) : M.E.ncard = k+k := by
  obtain ⟨W,f,hW,rfl⟩ := hw
  simp only [Matroid.mapEmbedding_ground_eq,f.injective.injOn.ncard_image,hW.1,ncard_univ,Nat.card_fin]

private theorem core_in_wheel {k : ℕ} (hk : 3 ≤ k) (hw : IsWheelOfOrder (k+1) M) :
    ∃ j ∈ M.E, HasCoreAt M j := by
  classical
  obtain ⟨W,f,hW,he⟩ := hw
  have hw : IsWheelOfOrder (k+1) M := ⟨W,f,hW,he⟩
  obtain ⟨L,hL,_⟩ := existsUnique_standardWheel k
  let g := (Fin.castLEEmb (show k+k ≤ (k+1)+(k+1) by omega)).trans f
  have hsmall : IsWheelOfOrder k (L.mapEmbedding g) := ⟨L,g,hL,rfl⟩
  obtain ⟨σ,hstrict⟩ := Splitter.properCopy_consecutive_wheels hk hsmall hw
  let H := (L.mapEmbedding g).mapEquiv σ
  have hwH : IsWheelOfOrder k H := ⟨L,g.trans σ.toEmbedding,hL,(mapEmbedding_comp L g σ.toEmbedding).symm⟩
  have hlaw := wheelLaws H k hk hwH; have mlaw := wheelLaws M _ (by omega) hw
  have hsize := wheel_size hw; have hsizeH := wheel_size hwH
  obtain ⟨C,D,hC,hD,hd,hH⟩ := hstrict.1.exists_eq_contract_delete_disjoint
  change H = _ at hH
  have hDN : D ⊆ (M.contract C).E := subset_sdiff.mpr ⟨hD,hd.symm⟩
  have sz₁ := ncard_sdiff_add_ncard_of_subset hC; have sz₂ := ncard_sdiff_add_ncard_of_subset hDN
  change (M.E \ C).ncard + _ = _ at sz₁
  change ((M.E \ C) \ D).ncard + D.ncard = (M.E \ C).ncard at sz₂
  rw [hH] at hsizeH; change ((M.E \ C) \ D).ncard = k+k at hsizeH
  have hi := vertex_small_indep mlaw.2.2.1 (by omega) hC (by omega)
  have hco := contract_coindep (M := M) (vertex_small_indep (three_dual_conn mlaw.2.2.1)
    (by change 4 ≤ M.E.ncard; omega) hD (by omega)) hd
  have hr := del_full hco
  have hrc := rank_contract M hC (show (M.contract C).E ⊆ M.E \ C from Subset.rfl)
  rw [show (M.contract C).E ∪ C = M.E from sdiff_union_of_subset hC,indep_iff_rank.mp hi,mlaw.2.1] at hrc
  rw [← hH,hlaw.2.1] at hr
  obtain ⟨j,rfl⟩ := ncard_eq_one.mp (show C.ncard = 1 by omega)
  refine ⟨j,hC rfl,D,hco.compl_spanning,?_,?_⟩
  · exact hH ▸ hlaw.2.2.1
  · change 4 ≤ ((M.E \ {j}) \ D).ncard; omega

/-- A rank-at-least-four binary 3-connected matroid has an element whose contraction
contains a spanning 3-connected restriction. Delete nonessential elements until a
contraction works or a wheel is reached. Each preceding deletion preserves the span. -/
private theorem exists_core_contraction (hb : Binary M) (hc : KConnected 3 M)
    (hr : 4 ≤ rank M M.E) : ∃ j ∈ M.E, HasCoreAt M j := by
  classical
  induction hn : M.E.ncard using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    have hfour := hr.trans (rank_bound_size M M.E)
    by_cases hw : IsWheel M
    · obtain ⟨k,hk,hw⟩ := hw; have hrk := (wheelLaws M k hk hw).2.1
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      exact core_in_wheel (by omega) hw
    have hcr := rank_dual M (X := M.E) Subset.rfl
    rw [sdiff_self,show rank M ∅ = 0 by simp [BinaryMatroids.rank],add_zero] at hcr
    obtain ⟨_,B,hB⟩ := binary_dual hb
    have hpow := binary_size_lt_pow hB (three_dual_conn hc) hfour
    change M.E.ncard < 2 ^ rank M.dual M.E at hpow
    have h6 : 6 ≤ M.E.ncard := by
      by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) (show rank M.dual M.E ≤ 1 by omega); omega
    obtain ⟨e,he,hd|hd⟩ := wheelTheorem M hb hc h6 hw
    · have hco := vertex_small_indep (three_dual_conn hc) hfour (singleton_subset_iff.mpr he) (by simp)
      have hfull := del_full (M := M) hco
      have hcard := ncard_sdiff_singleton_add_one he
      obtain ⟨j,hj,D,hsp,hconn,hsz⟩ := ih (M.delete {e}).E.ncard (by change (M.E \ {e}).ncard < n; omega)
        (binary_minor hb (show (M.delete {e}).IsMinor M from ⟨∅,{e},by simp⟩)) hd (hfull.symm ▸ hr) rfl
      have hdis : Disjoint ({j} : Set α) {e} := disjoint_singleton_left.mpr hj.2
      have heq : ((M.delete {e}).contract {j}).delete D = (M.contract {j}).delete ({e} ∪ D) := by
        rw [← Matroid.contract_delete_comm _ hdis,Matroid.delete_delete]
      refine ⟨j,hj.1,{e} ∪ D,?_,heq ▸ hconn,heq ▸ hsz⟩
      apply spanning_of_del_rank
      rw [← heq]
      have h := congrArg ENat.toNat (hsp.eRk_eq.trans (Matroid.eRk_ground ..).symm)
      refine (rank_delete ((M.delete {e}).contract {j}) (D := D) Subset.rfl).trans (h.trans ?_)
      rw [← Matroid.contract_delete_comm M hdis]; exact del_full (contract_coindep hco hdis)
    · refine ⟨e,he,∅,?_⟩; simp only [Matroid.delete_empty]; refine ⟨(M.contract {e}).ground_spanning,hd,?_⟩
      have hcard := ncard_sdiff_singleton_add_one he; change 4 ≤ (M.E \ {e}).ncard; omega

private theorem point_count {r : ℕ} {A : Matrix (Fin r) α F} (hA : Represents A M)
    (hc : KConnected 3 M) (hsize : 4 ≤ M.E.ncard) {S : Set α} (hS : S ⊆ M.E) :
    S.ncard < 2 ^ rank M S := by
  classical
  let V := shore A S; let g : S → V := fun j ↦ ⟨A.col j,Submodule.subset_span (mem_image_of_mem _ j.2)⟩
  have hi : Function.Injective g := by
    intro j k h; apply Subtype.ext; by_contra hne
    have hind := vertex_small_indep hc hsize (pair_subset (hS j.2) (hS k.2)) (ncard_pair hne).le
    exact hne (((hA _ hind.subset_ground).mp hind).injOn (mem_insert ..) (by simp) (congrArg Subtype.val h))
  have hlt := Fintype.card_lt_of_injective_of_notMem (f := g) hi (b := 0) (by
    rintro ⟨j,hj⟩; obtain ⟨u,hu⟩ := col_active hc hsize hA (hS j.2); exact hu (congrFun (congrArg Subtype.val hj) u))
  rw [Fintype.card_congr (Module.finBasis F V).equivFun.toEquiv,Fintype.card_fun,Fintype.card_fin,ZMod.card] at hlt
  simpa only [rank_columns hA hS,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,V] using hlt

private theorem large_side_rank {j : α} (hj : j ∈ M.E) (hc : KConnected 3 M) (hb : Binary M)
    (hn : 4 ≤ M.E.ncard) {S : Set α} (hS : S ⊆ (M.contract {j}).E) (hs : 3 ≤ S.ncard) :
    2 ≤ rank (M.contract {j}) S := by
  obtain ⟨_,A,hA⟩ := hb; have hjsub := singleton_subset_iff.mpr hj
  have hI := vertex_small_indep hc hn hjsub (by simp)
  have h := rank_contract M hjsub hS; rw [indep_iff_rank.mp hI,ncard_singleton,union_singleton] at h
  have hcnt := point_count hA hc hn (insert_subset hj (hS.trans sdiff_subset))
  rw [ncard_insert_of_notMem (fun hin ↦ (hS hin).2 rfl)] at hcnt
  by_contra! hh; have := Nat.pow_le_pow_right (by decide : 0 < 2) (show rank M (insert j S) ≤ 2 by omega); omega

private theorem noLarge_of_core {j : α} (hj : j ∈ M.E) (hc : KConnected 3 M) (hb : Binary M)
    (hn : 4 ≤ M.E.ncard) (hcore : HasCoreAt M j) : NoLargeTwoCut (M.contract {j}) := by
  obtain ⟨D,hsp,hcon,hsz⟩ := hcore
  let N := M.contract {j}; let H := N.delete D
  have hs : rank N H.E = rank N N.E := congrArg ENat.toNat (hsp.eRk_eq.trans (Matroid.eRk_ground ..).symm)
  have full {S : Set α} (hS : S ⊆ N.E) (hsmall : (S ∩ H.E).ncard < 2) : rank N (N.E \ S) = rank N N.E := by
    let X := S ∩ H.E
    have hx : X ⊆ H.E := inter_subset_right
    have hco : H.Coindep X := vertex_small_indep (three_dual_conn hcon) hsz hx (by dsimp [X]; omega)
    have hfull : rank H (H.E \ X) = rank H H.E := congrArg ENat.toNat (hco.compl_spanning.eRk_eq.trans (Matroid.eRk_ground ..).symm)
    rw [rank_delete N (D := D) (show H.E \ X ⊆ H.E from sdiff_subset),rank_delete N (D := D) (show H.E ⊆ H.E from Subset.rfl)] at hfull
    have hsub : H.E \ X ⊆ N.E \ S := fun k hk ↦ ⟨hk.1.1,fun hh ↦ hk.2 ⟨hh,hk.1⟩⟩
    have hmono := rank_mono N hsub
    exact (rank_mono N sdiff_subset).antisymm (hs.symm ▸ hfull ▸ hmono)
  intro S hS h1 h2
  have hR := large_side_rank hj hc hb hn hS h1
  have hR' := large_side_rank hj hc hb hn (S := N.E \ S) sdiff_subset h2
  by_cases small : (S ∩ H.E).ncard < 2
  · change 2 ≤ rank N S + rank N (N.E \ S) - rank N N.E; rw [full hS small,Nat.add_sub_cancel]; exact hR
  have hcpl : H.E \ (S ∩ H.E) = (N.E \ S) ∩ H.E := by
    ext k; constructor <;> intro hh
    · exact ⟨⟨hh.1.1,fun h ↦ hh.2 ⟨h,hh.1⟩⟩,hh.1⟩
    · exact ⟨hh.2,fun h ↦ hh.1.2 h.1⟩
  by_cases sm : ((N.E \ S) ∩ H.E).ncard < 2
  · have hf := full (S := N.E \ S) sdiff_subset sm; rw [sdiff_sdiff_cancel_left hS] at hf
    change 2 ≤ rank N S + rank N (N.E \ S) - rank N N.E; rw [hf,Nat.add_sub_cancel_left]; exact hR'
  have hlow : 2 ≤ connectivity H (S ∩ H.E) := by
    by_contra! hh; exact hcon 2 (by decide) _ ⟨inter_subset_right,not_lt.mp small,by change 2 ≤ (H.E \ (S ∩ H.E)).ncard; rw [hcpl]; omega,hh⟩
  exact hlow.trans (connectivity_delete_le N D hS)

theorem exists_noLargeTwoCut_delete (hb : Binary M) (hc : KConnected 3 M) (hr : 4 ≤ rank M.dual M.E) :
    ∃ j ∈ M.E, NoLargeTwoCut (M.delete {j}) := by
  have hd := binary_dual hb; have hcd := three_dual_conn hc
  obtain ⟨j,hj,hh⟩ := exists_core_contraction hd hcd hr
  have h := noLarge_of_core hj hcd hd (hr.trans (rank_bound_size M.dual M.E)) hh
  rw [← Matroid.dual_delete] at h
  refine ⟨j,hj,fun S hS h1 h2 ↦ ?_⟩; exact connectivity_dual _ hS ▸ h S hS h1 h2

private theorem MinimalNongraphic.colours_of_core (hm : MinimalNongraphic M) {x j : α}
    (hx : x ∈ M.E) (hxc : ¬ M.IsColoop x) (hj : j ∈ (M.delete {x}).E)
    {r : ℕ} {A : Matrix (Fin r) α F} (hA : Represents A M) (he : Ends (M.delete {x}) A)
    (hbig : 4 ≤ (supportV (A.col x)).ncard) (hcore : HasCoreAt (M.delete {x}) j)
    {a b : Fin r} (hab : a ≠ b) (heq : A.col j = endCol a b) :
    (supportV (A.col x)).ncard = 4 ∧ A a x ≠ 0 ∧ A b x ≠ 0 := by
  obtain ⟨D,hsp,hc,hs⟩ := hcore
  have hdis : Disjoint ({j} : Set α) {x} := disjoint_singleton_left.mpr hj.2
  rw [← Matroid.contract_delete_comm M hdis] at hsp hc hs
  have hEq : (((M.contract {j}).delete {x}).delete D) = (((M.contract {j}).delete (D \ {x})).delete {x}) := by
    rw [Matroid.delete_delete,Matroid.delete_delete,sdiff_union_self,union_comm]
  rw [hEq] at hsp hc hs
  exact hm.colours_of_contraction hA hx hxc hj.1 (Ne.symm hj.2) he hbig hab heq (D \ {x})
    (fun h ↦ h.2 rfl) hsp hc hs

theorem MinimalNongraphic.four_colours (hm : MinimalNongraphic M) (hr : Regular M) {x : α}
    (hx : x ∈ M.E) (hc : KConnected 3 (M.delete {x})) {r : ℕ} {A : Matrix (Fin r) α F}
    (hA : Represents A M) (he : Ends (M.delete {x}) A) (hbig : 4 ≤ (supportV (A.col x)).ncard) :
    (supportV (A.col x)).ncard = 4 := by
  have hb := regular_binary hr; have hconn := hm.threeConnected hb; have hrank := hm.rank_corank hr
  have hn : 4 ≤ M.E.ncard := by omega
  have hxco : M.Coindep {x} := vertex_small_indep (three_dual_conn hconn) hn (singleton_subset_iff.mpr hx) (by simp)
  obtain ⟨j,hj,hcore⟩ := exists_core_contraction (binary_minor hb (show (M.delete {x}).IsMinor M from ⟨∅,{x},by simp⟩)) hc ((del_full hxco).symm ▸ hrank.1)
  have hsize := ncard_sdiff_singleton_add_one hx
  obtain ⟨u,hu⟩ := col_active hc (by change 4 ≤ (M.E \ {x}).ncard; omega) (represents_delete hA {x}) hj
  obtain ⟨v,huv,heq⟩ := other_end he hj hu
  exact (hm.colours_of_core hx hxco.isNonloop.not_isLoop hj hA he hbig hcore huv heq).1

/-- The initial deletion may be chosen with no two large shores in a 2-separation. If
it is already 3-connected, the same choice has exactly four coloured vertices. -/
theorem MinimalNongraphic.exists_reduced_graft (hm : MinimalNongraphic M) (hr : Regular M) :
    ∃ (x : α) (r : ℕ) (A : Matrix (Fin r) α F), M.IsNonloop x ∧ ¬ M.IsColoop x ∧
      Represents A M ∧ Ends (M.delete {x}) A ∧ NoLargeTwoCut (M.delete {x}) ∧
      Even (supportV (A.col x)).ncard ∧ 4 ≤ (supportV (A.col x)).ncard ∧
      (KConnected 3 (M.delete {x}) → (supportV (A.col x)).ncard = 4) := by
  have hb := regular_binary hr; have hc := hm.threeConnected hb; have hn := hm.rank_corank hr
  obtain ⟨x,hx,hcut⟩ := exists_noLargeTwoCut_delete hb hc hn.2.1
  have hs : 4 ≤ M.E.ncard := by omega
  have hx1 := vertex_small_indep hc hs (singleton_subset_iff.mpr hx) (by simp)
  have hx2 := vertex_small_indep (three_dual_conn hc) hs (singleton_subset_iff.mpr hx) (by simp)
  have hg := hm.2 _ (Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨show (M.delete {x}).IsMinor M from ⟨∅,{x},by simp⟩,
    fun eq ↦ (show x ∉ (M.delete {x}).E from fun h ↦ h.2 rfl) (eq.symm ▸ hx)⟩)
  obtain ⟨r,A,hA,he,hev,hbig⟩ := exists_graft_of_graphic_delete hb hm.1 hx1.isNonloop hx2.isNonloop.not_isLoop hg
  exact ⟨x,r,A,hx1.isNonloop,hx2.isNonloop.not_isLoop,hA,he,hcut,hev,hbig,fun h ↦ hm.four_colours hr hx h hA he hbig⟩

end Contractible

section SeriesTips

variable [Fintype α] {M : Matroid α} {x : α} {Q : Set α}

private theorem insert_rank_bound (N : Matroid α) (i : α) (U : Set α) :
    rank N (insert i U) ≤ rank N U + 1 := by
  rw [← Nat.cast_le (α := ℕ∞),Nat.cast_add,Nat.cast_one,cast_rank,cast_rank]; exact N.eRk_insert_le_add_one i U

/-- Every two-point cocircuit in the chosen deletion is nonseparating. A separation
remaining after deleting the pair would lift, by assigning one element of the pair
to each shore, to a large 2-separation. The singleton exception is excluded by
binary simplicity before contraction in the dual. -/
theorem series_pair_nonseparating (hb : Binary M) (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard)
    (hx : x ∈ M.E) (hcut : NoLargeTwoCut (M.delete {x})) (hq : (M.delete {x}).IsCocircuit Q)
    (hsize : Q.ncard = 2) : KConnected 2 ((M.delete {x}).delete Q) := by
  classical
  let N := M.delete {x}; let P := N.delete Q
  have hQE : Q ⊆ N.E := hq.subset_ground
  have hline : rank N.dual Q = 1 := by
    have h : rank N.dual Q + 1 = Q.ncard := by
      rw [← Nat.cast_inj (R := ℕ∞),Nat.cast_add,Nat.cast_one,cast_rank,Q.toFinite.cast_ncard_eq]; exact hq.eRk_add_one_eq
    omega
  have hgr := rank_dual N hQE; rw [hline,hsize] at hgr
  have one {d : α} (hd : d ∈ P.E) : connectivity P {d} = 1 := by
    have htri : 2 ≤ rank N.dual (insert d Q) := by
      rw [show N.dual = M.dual.contract {x} from Matroid.dual_delete ..]
      exact large_side_rank (M := M.dual) hx (three_dual_conn hc) (binary_dual hb) hn
        (insert_subset hd.1 hQE) (by rw [ncard_insert_of_notMem hd.2,hsize])
    have hrc := rank_contract N.dual (show Q ⊆ N.dual.E from hQE) (singleton_subset_iff.mpr hd)
    rw [hline,singleton_union] at hrc
    have hown : P.Indep {d} := by
      rw [Matroid.delete_indep_iff,Matroid.delete_indep_iff]
      exact ⟨⟨vertex_small_indep hc hn (singleton_subset_iff.mpr hd.1.1) (by simp),disjoint_singleton_left.mpr hd.1.2⟩,
        disjoint_singleton_left.mpr hd.2⟩
    have h := cut_rank_dual P (singleton_subset_iff.mpr hd); rw [indep_iff_rank.mp hown,ncard_singleton] at h
    change connectivity P {d} + 1 = 1 + rank (N.delete Q).dual {d} at h
    rw [Matroid.dual_delete] at h; have hle := rank_bound_size (N.dual.contract Q) {d}; rw [ncard_singleton] at hle; omega
  intro k hk U hsep; obtain ⟨hU,hu,hv,hbad⟩ := hsep
  let V := P.E \ U; change U ⊆ P.E at hU; change k ≤ V.ncard at hv; change connectivity P U < k at hbad
  have hk1 : k = 1 := by omega
  have h2 {S : Set α} (hpos : k ≤ S.ncard) (hS : S ⊆ P.E) (hh : connectivity P S < k) : 2 ≤ S.ncard := by
    by_contra! h; obtain ⟨d,rfl⟩ := ncard_eq_one.mp (show S.ncard = 1 by omega); have := one (hS rfl); omega
  have hU2 := h2 hu hU hbad
  have hV2 := h2 hv (show V ⊆ P.E from sdiff_subset) (by change connectivity P (P.E \ U) < k; rwa [(connectivityLaws P U hU).1])
  obtain ⟨a,b,hab,hQ⟩ := ncard_eq_two.mp hsize
  have ha : a ∈ Q := hQ.symm ▸ mem_insert ..; have hbq : b ∈ Q := hQ.symm ▸ (by simp : b ∈ ({a,b} : Set α))
  have hau : a ∉ U := fun h ↦ (hU h).2 ha; have hbv : b ∉ V := fun h ↦ h.1.2 hbq
  have hpart : N.E \ insert a U = insert b V := by
    ext d; change (d ∈ N.E ∧ ¬ d ∈ insert a U) ↔ _
    have hbE := hQE hbq
    have hsub (h : d ∈ U) : d ∈ N.E ∧ d ∉ Q := hU h
    change _ ↔ d = b ∨ (d ∈ N.E ∧ d ∉ Q) ∧ d ∉ U
    rw [hQ] at *; simp only [mem_insert_iff,mem_singleton_iff] at *; grind
  have h := hcut (insert a U) (insert_subset (hQE ha) (hU.trans sdiff_subset))
    (by rw [ncard_insert_of_notMem hau]; omega) (by rw [hpart,ncard_insert_of_notMem hbv]; omega)
  change 2 ≤ rank N (insert a U) + rank N (N.E \ insert a U) - rank N N.E at h; rw [hpart] at h
  change rank P U + rank P V - rank P P.E < k at hbad
  rw [rank_delete N hU,rank_delete N (show V ⊆ P.E from sdiff_subset),rank_delete N (show P.E ⊆ P.E from Subset.rfl)] at hbad
  change 1 + rank N N.E = 2 + rank N P.E at hgr
  have := insert_rank_bound N a U; have := insert_rank_bound N b V; omega

/-- A series pair is the entire star of a coloured degree-two vertex, in the
given graft representation. -/
theorem series_pair_coloured_tip {r : ℕ} {A : Matrix (Fin r) α F} (hA : Represents A M)
    (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard) (hx : x ∈ M.E) (he : Ends (M.delete {x}) A)
    (hcut : NoLargeTwoCut (M.delete {x})) (hq : (M.delete {x}).IsCocircuit Q) (hs : Q.ncard = 2) :
    ∃ i, Q = atVertex (M.delete {x}) A i ∧ A i x ≠ 0 := by
  classical
  have hconn := series_pair_nonseparating ⟨_,A,hA⟩ hc hn hx hcut hq hs
  obtain ⟨q,hqQ⟩ := hq.nonempty
  obtain ⟨p,v,hh⟩ := he q (hq.subset_ground hqQ)
  have all (j : α) : ∃ a b : Fin r, j ∈ (M.delete {x}).E → A.col j = endCol a b := by
    by_cases hj : j ∈ (M.delete {x}).E
    · obtain ⟨a,b,h⟩ := he j hj; exact ⟨a,b,fun _ ↦ h⟩
    · exact ⟨p,p,fun h ↦ (hj h).elim⟩
  choose a b hh using all
  obtain ⟨i,hi⟩ := nonseparating_cocircuit_is_star (represents_delete hA {x}) a b hh hq hconn
  refine ⟨i,hi,fun hzero ↦ ?_⟩
  have eq : atVertex M A i = Q := by
    rw [hi]; ext k; change (k ∈ M.E ∧ A i k ≠ 0) ↔ (k ∈ M.E ∧ k ≠ x) ∧ A i k ≠ 0
    grind
  have hlarge := active_degree hc hn hA (eq.symm ▸ hq.nonempty)
  rw [eq,hs] at hlarge; omega

end SeriesTips

section Cosimplify

open Submodule

variable [Fintype α] {M : Matroid α} {x : α} {s : ℕ} {B : Matrix (Fin s) α F}

private theorem series_nz (hB : Represents B (M.delete {x}).dual) (hc : KConnected 3 M)
    (hn : 4 ≤ M.E.ncard) (hx : x ∈ M.E) {k : α} (hk : k ∈ (M.delete {x}).E) : B.col k ≠ 0 := by
  have hd := three_dual_conn hc
  have hI := vertex_small_indep hd hn (singleton_subset_iff.mpr hx) (by simp)
  have hne : x ≠ k := Ne.symm hk.2
  have hi : (M.delete {x}).dual.Indep {k} := by
    rw [Matroid.dual_delete]; exact hI.isNonloop.contractElem_indep_iff.mpr ⟨hne,
      vertex_small_indep hd hn (pair_subset hx hk.1) (ncard_pair hne).le⟩
  exact ((hB _ hi.subset_ground).mp hi).ne_zero rfl

/-- Each series class in a single-element deletion of a simple 3-connected
binary matroid has at most two labels. The class is the fibre of a column in
any binary representation of the dual deletion. -/
theorem series_fibre_size (hB : Represents B (M.delete {x}).dual) (hb : Binary M)
    (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard) (hx : x ∈ M.E) (b : Fin s → F) :
    {j ∈ (M.delete {x}).E | B.col j = b}.ncard ≤ 2 := by
  classical
  let U := {j ∈ (M.delete {x}).E | B.col j = b}
  have hu : U ⊆ (M.delete {x}).E := sep_subset ..
  by_contra! hh
  have hc' := large_side_rank (M := M.dual) hx (three_dual_conn hc) (binary_dual hb) hn hu (by change 3 ≤ U.ncard; exact hh)
  rw [← Matroid.dual_delete,rank_columns hB hu] at hc'
  have hsub : B.col '' U ⊆ {b} := by rintro _ ⟨k,hk,rfl⟩; exact hk.2
  have h := Submodule.finrank_mono (Submodule.span_mono (R := F) hsub)
  have h1 : Module.finrank F (span F ({b} : Set (Fin s → F))) ≤ 1 := by
    have := finrank_span_le_card (R := F) ({b} : Set (Fin s → F)); simpa using this
  omega

private theorem same_col_series (hB : Represents B (M.delete {x}).dual) (hc : KConnected 3 M)
    (hn : 4 ≤ M.E.ncard) (hx : x ∈ M.E) {i j : α} (hi : i ∈ (M.delete {x}).E)
    (hj : j ∈ (M.delete {x}).E) (hne : i ≠ j) (heq : B.col i = B.col j) :
    (M.delete {x}).IsCocircuit {i,j} := by
  let N := (M.delete {x}).dual
  change N.IsCircuit {i,j}
  have hs : ({i,j} : Set α) ⊆ N.E := pair_subset hi hj
  refine Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr ⟨⟨fun h ↦ hne (((hB _ hs).mp h).injOn (mem_insert ..) (by simp) heq),hs⟩,?_⟩
  intro k hk
  have hI (d : α) (hd : d ∈ (M.delete {x}).E) : N.Indep {d} := (hB _ (singleton_subset_iff.mpr hd)).mpr
    (LinearIndepOn.singleton (series_nz hB hc hn hx hd))
  rcases hk with (rfl | hk)
  · simpa [hne,Ne.symm hne] using hI j hj
  · obtain rfl : k = j := hk; simpa [hne,Ne.symm hne] using hI i hi

/-- Any transversal of the series classes gives a 3-connected cosimplification
by contracting its complement. Thus the choice of the surviving edge in each
series pair is independent of the choices in all the other pairs. -/
theorem cosimple_core_of_reps (hB : Represents B (M.delete {x}).dual) (hc : KConnected 3 M)
    (hn : 4 ≤ M.E.ncard) (hx : x ∈ M.E) (hcut : NoLargeTwoCut (M.delete {x}))
    {S : Set α} (hs : S ⊆ (M.delete {x}).E) (hrep : BijOn B.col S (B.col '' (M.delete {x}).E)) :
    KConnected 3 ((M.delete {x}).contract ((M.delete {x}).E \ S)) := by
  let N := M.delete {x}
  have hco (X : Set α) (hX : X ⊆ N.E) (hsz : X.ncard ≤ 2) : N.dual.Coindep X := by
    change N.dual.dual.Indep X; rw [Matroid.dual_dual,Matroid.delete_indep_iff]
    exact ⟨vertex_small_indep hc hn (hX.trans sdiff_subset) hsz,(subset_sdiff.mp hX).2⟩
  have hcut' : NoLargeTwoCut N.dual := fun T hT h1 h2 ↦ (connectivity_dual N hT) ▸ hcut T hT h1 h2
  have h := three_dual_conn (simple_core_of_reps hB (fun _ hk ↦ series_nz hB hc hn hx hk) hco hcut' hs hrep)
  rwa [Matroid.dual_delete_dual] at h

end Cosimplify

section TipMaps

open Module Submodule Matrix

variable {r : ℕ}

/-- Simultaneously merge each vertex of `U` onto its chosen foot. -/
def foldTips (U : Finset (Fin r)) (f : Fin r → Fin r) : (Fin r → F) →ₗ[F] (Fin r → F) :=
  LinearMap.id - ∑ u ∈ U, (LinearMap.proj u).smulRight (endCol u (f u))

private theorem foldTips_apply (U : Finset (Fin r)) (f : Fin r → Fin r) (z : Fin r → F) :
    foldTips U f z = z - ∑ u ∈ U, z u • endCol u (f u) := by simp [foldTips]

private theorem foldTips_atom (U : Finset (Fin r)) (f : Fin r → Fin r) (p : Fin r) :
    foldTips U f (atomV p) = atomV (if p ∈ U then f p else p) := by
  rw [foldTips_apply]
  by_cases hp : p ∈ U
  · have h : ∑ u ∈ U, atomV p u • endCol u (f u) = endCol p (f p) := by
      rw [Finset.sum_eq_single p] <;> simp_all [atomV,eq_comm]
    rw [h,if_pos hp]; change atomV p - (atomV (f p) - atomV p) = atomV (f p); ext i
    exact (by decide : ∀ a b : F, a - (b - a) = b) _ _
  · have h : ∑ u ∈ U, atomV p u • endCol u (f u) = 0 := Finset.sum_eq_zero fun u hu ↦ by
      simp [atomV,show p ≠ u from fun h ↦ hp (h.symm ▸ hu)]
    rw [h,sub_zero,if_neg hp]

theorem foldTips_endCol (U : Finset (Fin r)) (f : Fin r → Fin r) (a b : Fin r) :
    foldTips U f (endCol a b) = endCol (if a ∈ U then f a else a) (if b ∈ U then f b else b) := by
  change foldTips U f (atomV b - atomV a) = _; rw [map_sub,foldTips_atom,foldTips_atom]; rfl

theorem foldTips_ker (U : Finset (Fin r)) (f : Fin r → Fin r) (hf : ∀ u ∈ U, f u ∉ U) :
    LinearMap.ker (foldTips U f) = span F ((fun u ↦ endCol u (f u)) '' (U : Set (Fin r))) := by
  apply le_antisymm
  · intro z hz; change foldTips U f z = 0 at hz; rw [foldTips_apply,sub_eq_zero] at hz
    rw [hz]; exact Submodule.sum_mem _ (fun u hu ↦ Submodule.smul_mem _ _ (subset_span ⟨u,hu,rfl⟩))
  · apply span_le.mpr; rintro _ ⟨u,hu,rfl⟩; change foldTips U f (endCol u (f u)) = 0
    change u ∈ U at hu; rw [foldTips_endCol,if_pos hu,if_neg (hf u hu)]; ext i; simp [endCol]

theorem foldTips_rep [Fintype α] {M : Matroid α} {A : Matrix (Fin r) α F} (hA : Represents A M)
    {C : Set α} (hI : M.Indep C) (U : Finset (Fin r)) (f : Fin r → Fin r) (hf : ∀ u ∈ U, f u ∉ U)
    (hcols : A.col '' C = (fun u ↦ endCol u (f u)) '' (U : Set (Fin r))) :
    Represents (fun i j ↦ foldTips U f (A.col j) i) (M.contract C) := by
  let K := span F (A.col '' C)
  have hk : LinearMap.ker (foldTips U f) = K := (foldTips_ker U f hf).trans (congrArg (span F) hcols.symm)
  let L := K.liftQ (foldTips U f) hk.ge
  have hi : Function.Injective L := LinearMap.ker_eq_bot.mp (K.ker_liftQ_eq_bot _ hk.ge hk.le)
  intro X hX; rw [contract_quotient hA hI.isBasis_self hX]; exact (L.linearIndepOn_iff_of_injOn hi.injOn).symm

/-- An affine binary space of words of weight at most two has dimension at
most two: project faithfully to pivot coordinates and prescribe ones there. -/
theorem coset_rank_le_weight (V : Submodule F (Fin r → F)) (z : Fin r → F) (k : ℕ)
    (hw : ∀ w ∈ V, (supportV (z + w)).ncard ≤ k) : finrank F V ≤ k := by
  classical
  let d := finrank F V; let b := Module.finBasis F V
  let P : Matrix (Fin r) (Fin d) F := fun i j ↦ (b j : Fin r → F) i
  have hind : LinearIndependent F P.col := b.linearIndependent.map_injOn V.subtype V.injective_subtype.injOn
  obtain ⟨g,hg⟩ := (independent_iff_square P).mp hind
  let L := (LinearMap.funLeft F F g).comp V.subtype
  have hlin : LinearIndependent F (L ∘ b) := linearIndependent_col_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det (P.submatrix g id)).mpr (isUnit_iff_ne_zero.mpr hg))
  have htop := hlin.span_eq_top_of_card_eq_finrank' (by simp [d])
  have hsur : Function.Surjective L := by
    apply LinearMap.range_eq_top.mp; apply top_unique; rw [← htop]; exact span_le.mpr (range_comp_subset_range ..)
  have hgi : Function.Injective g := by
    intro i j hij; obtain ⟨w,hh⟩ := hsur (atomV i)
    have h := congrFun hh j; have h' := congrFun hh i
    change (w : Fin r → F) (g j) = _ at h; change (w : Fin r → F) (g i) = _ at h'
    by_contra hn; rw [hij,h] at h'; simp [atomV,hn] at h'
  obtain ⟨w,hh⟩ := hsur (fun j ↦ 1 - z (g j))
  have hsub : range g ⊆ supportV (z + (w : Fin r → F)) := by
    rintro _ ⟨i,rfl⟩; have h : (w : Fin r → F) (g i) = 1 - z (g i) := congrFun hh i
    change z (g i) + (w : Fin r → F) (g i) ≠ 0; rw [h,add_sub_cancel]; exact one_ne_zero
  have := (ncard_le_ncard hsub).trans (hw _ w.2); simpa [ncard_range_of_injective hgi,d] using this

end TipMaps

section Families

variable {r s : ℕ} {M : Matroid α} {x : α} {A : Matrix (Fin r) α F}

/-- Data of the subdivided edges, with independent choices of which label
to contract. `N` is the graphic part (the exceptional label is not in it). -/
structure SeriesFamily (ι : Type) (N : Matroid α) (A : Matrix (Fin r) α F) where
  tip : ι ↪ Fin r
  foot : ι → Bool → Fin r
  edge : ι → Bool → α
  foot_off : ∀ i b, foot i b ∉ range tip
  distinct : ∀ i, foot i false ≠ foot i true
  edge_mem : ∀ i b, edge i b ∈ N.E
  col : ∀ i b, A.col (edge i b) = endCol (tip i) (foot i b)
  star : ∀ i, atVertex N A (tip i) = range (edge i)
  core : ∀ c : ι → Bool, let C := range (fun i ↦ edge i (c i)); N.Indep C ∧ KConnected 3 (N.contract C)

theorem seriesFamily_exists [Fintype α] {B : Matrix (Fin s) α F}
    (hA : Represents A M) (hB : Represents B (M.delete {x}).dual) (hc : KConnected 3 M)
    (hn : 4 ≤ M.E.ncard) (hx : x ∈ M.E) (he : Ends (M.delete {x}) A) (hcut : NoLargeTwoCut (M.delete {x})) :
    ∃ (J : Set (Fin s → F)) (G : SeriesFamily J (M.delete {x}) A), ∀ i, A (G.tip i) x ≠ 0 := by
  classical
  let N := M.delete {x}; let U (b : Fin s → F) := {j ∈ N.E | B.col j = b}
  let J := {b | (U b).ncard = 2}
  choose a b hab hpair using fun i : J ↦ ncard_eq_two.mp i.2
  let e (i : J) (t : Bool) := if t then b i else a i
  have erange (i : J) : range (e i) = U i := by
    rw [hpair i]; ext j; constructor
    · rintro ⟨t,rfl⟩; cases t <;> simp [e]
    · rintro (h|h)
      · exact ⟨false,h.symm⟩
      · exact ⟨true,h.symm⟩
  have mem (i : J) (t : Bool) : e i t ∈ U i := erange i ▸ mem_range_self t
  have hcir (i : J) : N.IsCocircuit (U i) := by
    rw [hpair i]; exact same_col_series hB hc hn hx (mem i false).1 (mem i true).1 (hab i) ((mem i false).2.trans (mem i true).2.symm)
  choose tip htip hcolor using fun i : J ↦ series_pair_coloured_tip hA hc hn hx he hcut (hcir i) i.2
  have tinc (i : J) (t : Bool) : e i t ∈ atVertex N A (tip i) := htip i ▸ mem i t
  choose f hneq hcol using fun (i : J) (t : Bool) ↦ other_end he (mem i t).1 (tinc i t).2
  have foff (i : J) (t : Bool) {j : J} : f i t ≠ tip j := by
    intro hf
    have hnz : A.col (e i t) (f i t) ≠ 0 := by rw [hcol i t]; simp [endCol,hneq i t]
    have hin : e i t ∈ U j := (htip j).symm ▸ (show e i t ∈ atVertex N A (tip j) from ⟨(mem i t).1,hf ▸ hnz⟩)
    have hij : i = j := Subtype.ext ((mem i t).2.symm.trans hin.2); exact hneq i t (hij ▸ hf.symm)
  have hinj : Function.Injective tip := by
    intro i j hij
    have hU : U i = U j := (htip i).trans ((congrArg (atVertex N A) hij).trans (htip j).symm)
    have hin : e i false ∈ U j := hU ▸ mem i false
    exact Subtype.ext ((mem i false).2.symm.trans hin.2)
  have distinct (i : J) : f i false ≠ f i true := by
    intro h; have hi := vertex_small_indep hc hn (pair_subset (mem i false).1.1 (mem i true).1.1) (ncard_pair (hab i)).le
    exact hab i (((hA _ hi.subset_ground).mp hi).injOn (mem_insert ..) (by simp [e])
      ((hcol i false).trans ((congrArg (endCol (tip i)) h).trans (hcol i true).symm)))
  refine ⟨J,⟨⟨tip,hinj⟩,f,e,fun i t ⟨j,h⟩ ↦ foff i t h.symm,distinct,fun i t ↦ (mem i t).1,hcol,
    fun i ↦ (htip i).symm.trans (erange i).symm,?_⟩,hcolor⟩
  intro c C
  let S := N.E \ C
  have hC : C ⊆ N.E := by rintro _ ⟨i,rfl⟩; exact (mem i _).1
  have hS : S ⊆ N.E := sdiff_subset
  have keep (i : J) : e i (!(c i)) ∈ S := by
    refine ⟨(mem i _).1,?_⟩; rintro ⟨j,hj⟩
    have heqi : j = i := Subtype.ext ((mem j _).2.symm.trans ((congrArg B.col hj).trans (mem i _).2))
    subst j; cases hh : c i <;> simp [hh,e,hab i,(hab i).symm] at hj
  have hrep : BijOn B.col S (B.col '' N.E) := by
    refine ⟨fun k hk ↦ mem_image_of_mem _ hk.1,?_,?_⟩
    · intro j hj k hk heq; by_contra hne
      have hp : ({j,k} : Set α) ⊆ U (B.col j) := pair_subset ⟨hj.1,rfl⟩ ⟨hk.1,heq.symm⟩
      have hh := ncard_le_ncard hp; rw [ncard_pair hne] at hh
      have hh' := series_fibre_size hB ⟨_,A,hA⟩ hc hn hx (B.col j)
      let i : J := ⟨B.col j,le_antisymm hh' hh⟩
      have hU : ({j,k} : Set α) = U i := eq_of_subset_of_ncard_le hp (by rw [ncard_pair hne]; exact hh')
      have hmem : e i (c i) ∈ ({j,k} : Set α) := hU.symm ▸ mem i _
      rcases hmem with h|h
      · exact hj.2 ⟨i,h⟩
      · exact hk.2 ⟨i,h⟩
    · rintro _ ⟨j,hj,rfl⟩; by_cases hrem : j ∈ C
      · obtain ⟨i,rfl⟩ := hrem; exact ⟨_,keep i,(mem i _).2.trans (mem i _).2.symm⟩
      · exact ⟨j,⟨hj,hrem⟩,rfl⟩
  have hsp : N.dual.Spanning S := (spanning_columns hB hS).mpr (fun j hj ↦ Submodule.subset_span (hrep.image_eq.symm ▸ mem_image_of_mem _ hj))
  have hsC : N.E \ S = C := sdiff_sdiff_cancel_left hC
  have hI := hsp.compl_coindep; change N.dual.dual.Indep (N.E \ S) at hI; rw [Matroid.dual_dual,hsC] at hI
  exact ⟨hI,hsC ▸ cosimple_core_of_reps hB hc hn hx hcut hS hrep⟩

end Families

namespace SeriesFamily

variable {ι : Type} [Fintype ι] [Fintype α] {r : ℕ} {N M : Matroid α} {A : Matrix (Fin r) α F}

private theorem off (G : SeriesFamily ι N A) (i j : ι) (b : Bool) : G.foot i b ≠ G.tip j :=
  fun h ↦ G.foot_off i b ⟨j,h.symm⟩

private theorem edge_eq (G : SeriesFamily ι N A) {i j : ι} {a b : Bool} (h : G.edge i a = G.edge j b) : i = j ∧ a = b := by
  have he := (G.col i a).symm.trans ((congrArg A.col h).trans (G.col j b))
  have hij : i = j := by
    by_contra hn; have wi := congrFun he (G.tip i)
    simp [endCol,G.off i i a,G.off j i b,Ne.symm hn] at wi
  subst j; refine ⟨rfl,?_⟩
  by_contra hn; have hneq : G.foot i a ≠ G.foot i b := by cases a <;> cases b <;> simp_all [G.distinct i,(G.distinct i).symm]
  have wi := congrFun he (G.foot i a); simp [endCol,(G.off i i a).symm,hneq.symm] at wi

def removed (G : SeriesFamily ι N A) (c : ι → Bool) : Set α := range fun i ↦ G.edge i (c i)
private theorem removed_sub (G : SeriesFamily ι N A) (c : ι → Bool) : G.removed c ⊆ N.E := by
  rintro _ ⟨i,rfl⟩; exact G.edge_mem ..

theorem core_size (G : SeriesFamily ι N A) (c : ι → Bool) :
    (N.contract (G.removed c)).E.ncard + Fintype.card ι = N.E.ncard ∧
    Fintype.card ι ≤ (N.contract (G.removed c)).E.ncard := by
  have size (d : ι → Bool) : (G.removed d).ncard = Fintype.card ι := by
    rw [removed,ncard_range_of_injective (fun _ _ h ↦ (G.edge_eq h).1),Nat.card_eq_fintype_card]
  refine ⟨(size c) ▸ ncard_sdiff_add_ncard_of_subset (G.removed_sub c),?_⟩
  rw [← size (fun i ↦ !(c i))]; refine ncard_le_ncard ?_; rintro _ ⟨i,rfl⟩
  refine ⟨G.edge_mem ..,?_⟩; rintro ⟨j,hj⟩; obtain ⟨rfl,h⟩ := G.edge_eq hj; simp at h

private noncomputable def destinations (G : SeriesFamily ι N A) (c : ι → Bool) : Fin r → Fin r :=
  Function.extend G.tip (fun i ↦ G.foot i (c i)) id

noncomputable def projection (G : SeriesFamily ι N A) (c : ι → Bool) : (Fin r → F) →ₗ[F] (Fin r → F) :=
  foldTips (Finset.univ.map G.tip) (G.destinations c)

theorem projection_apply (G : SeriesFamily ι N A) (c : ι → Bool) (z : Fin r → F) :
    G.projection c z = z - ∑ i, z (G.tip i) • endCol (G.tip i) (G.foot i (c i)) := by
  simp [projection,foldTips_apply,Finset.sum_map,destinations,G.tip.injective.extend_apply]

private theorem project_rep_of_indep (G : SeriesFamily ι N A) (c : ι → Bool) (hA : Represents A M)
    (hI : M.Indep (G.removed c)) :
    Represents (fun i j ↦ G.projection c (A.col j) i) (M.contract (G.removed c)) := by
  classical

  apply foldTips_rep hA hI
  · intro u hu; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
    simp [destinations,G.tip.injective.extend_apply,Finset.mem_map,fun j ↦ (G.off i j (c i)).symm]
  · ext z; constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨G.tip i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,by simp [destinations,G.tip.injective.extend_apply,G.col]⟩
    · rintro ⟨u,hu,rfl⟩; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
      exact ⟨_,mem_range_self i,by simp [destinations,G.tip.injective.extend_apply,G.col]⟩

theorem project_rep {x : α} (G : SeriesFamily ι (M.delete {x}) A) (c : ι → Bool) (hA : Represents A M) :
    Represents (fun i j ↦ G.projection c (A.col j) i) (M.contract (G.removed c)) :=
  G.project_rep_of_indep c hA (Matroid.delete_indep_iff.mp (G.core c).1).1

theorem projected_weight {x : α} (G : SeriesFamily ι (M.delete {x}) A) (c : ι → Bool) (hA : Represents A M)
    (he : Ends (M.delete {x}) A) (hx : x ∈ M.E) (hxc : ¬ M.IsColoop x)
    (hs : 4 ≤ ((M.delete {x}).contract (G.removed c)).E.ncard) (hg : Graphic (M.contract (G.removed c))) :
    (supportV (G.projection c (A.col x))).ncard ≤ 2 := by
  classical
  let C := G.removed c; let H := M.contract C
  have hnot : x ∉ C := fun h ↦ (G.removed_sub c h).2 rfl
  have hxe : x ∈ H.E := ⟨hx,hnot⟩
  have hcomm : H.delete {x} = (M.delete {x}).contract C := Matroid.contract_delete_comm _ (disjoint_singleton_right.mpr hnot)
  have hn : ¬ H.IsColoop x := fun h ↦ hxc (Matroid.contract_isColoop_iff.mp h).1
  rw [Matroid.isColoop_iff_forall_notMem_isCircuit hxe] at hn; push Not at hn
  obtain ⟨D,hD,hxD⟩ := hn
  apply graphic_graft_weight_le_two (G.project_rep c hA) _ (hcomm.symm ▸ (G.core c).2) (hcomm.symm ▸ hs) hg hD hxD
  intro j hj; obtain ⟨a,b,hab⟩ := he j ⟨hj.1.1,hj.2⟩
  exact ⟨_,_,(congrArg (G.projection c) hab).trans (foldTips_endCol ..)⟩

private def direction (G : SeriesFamily ι N A) (i : ι) := endCol (G.foot i false) (G.foot i true)

theorem projection_flip (G : SeriesFamily ι N A) (c : ι → Bool) (z : Fin r → F) :
    G.projection c z = G.projection (fun _ ↦ false) z + ∑ i, if c i then z (G.tip i) • G.direction i else 0 := by
  rw [projection_apply,projection_apply,sub_add,sub_right_inj,← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
  cases hc : c i
  · simp
  · simp only [Bool.true_eq,if_true,← smul_sub]; congr 1; ext j
    exact (by decide : ∀ a b t : F, b - t = (a - t) - (b - a)) _ _ _

private theorem projection_coset (G : SeriesFamily ι N A) {z : Fin r → F} (hz : ∀ i, z (G.tip i) ≠ 0)
    {w : Fin r → F} (hw : w ∈ Submodule.span F (range G.direction)) :
    ∃ c, G.projection c z = G.projection (fun _ ↦ false) z + w := by
  classical
  rw [Submodule.mem_span_range_iff_exists_fun] at hw; obtain ⟨d,rfl⟩ := hw
  refine ⟨fun i ↦ decide (d i ≠ 0),?_⟩; rw [G.projection_flip]; congr 1; apply Finset.sum_congr rfl; intro i _
  have h1 : z (G.tip i) = 1 := (by decide : ∀ a : F, a ≠ 0 → a = 1) _ (hz i)
  rcases (by decide : ∀ a : F, a = 0 ∨ a = 1) (d i) with h|h <;> simp [h,h1]

private theorem direction_inj (G : SeriesFamily ι N A) (hA : Represents A N)
    (hs : 4 ≤ (N.contract (G.removed (fun _ ↦ false))).E.ncard) : Function.Injective G.direction := by
  classical
  let c : ι → Bool := fun _ ↦ false; let K := N.contract (G.removed c)
  have hm (i : ι) : G.edge i true ∈ K.E := by
    refine ⟨G.edge_mem ..,?_⟩; rintro ⟨j,h⟩; exact Bool.false_ne_true (G.edge_eq h).2
  have heq (i : ι) : G.projection c (A.col (G.edge i true)) = G.direction i := by
    rw [G.col,projection,foldTips_endCol]; simp [Finset.mem_map,destinations,G.tip.injective.extend_apply,G.off,
      fun j ↦ (G.off i j true).symm,c,direction]
  intro i j he; by_contra hn
  have hne : G.edge i true ≠ G.edge j true := fun h ↦ hn (G.edge_eq h).1
  have hI := vertex_small_indep (G.core c).2 hs (pair_subset (hm i) (hm j)) (ncard_pair hne).le
  have hB := G.project_rep_of_indep c hA (G.core c).1
  exact hne (((hB _ hI.subset_ground).mp hI).injOn (mem_insert ..) (by simp) ((heq i).trans (he.trans (heq j).symm)))

/-- No more than three edges of a 3-connected core are subdivided in the
reduced graft of a minimal obstruction. Distinct subdivision directions are
distinct nonzero points in a binary space of dimension at most two. -/
theorem card_le_three {x : α} (G : SeriesFamily ι (M.delete {x}) A) (hA : Represents A M)
    (he : Ends (M.delete {x}) A) (hx : x ∈ M.E) (hxc : ¬ M.IsColoop x) (hcol : ∀ i, A (G.tip i) x ≠ 0)
    (hn : 7 ≤ (M.delete {x}).E.ncard) (hmin : MinimalNongraphic M) : Fintype.card ι ≤ 3 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    let V := Submodule.span F (range G.direction)
    have hsz (c : ι → Bool) : 4 ≤ ((M.delete {x}).contract (G.removed c)).E.ncard := by have := G.core_size c; omega
    have hw (c : ι → Bool) : (supportV (G.projection c (A.col x))).ncard ≤ 2 := by
      apply G.projected_weight c hA he hx hxc (hsz c) (hmin.2 _ ?_)
      refine Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨⟨G.removed c,∅,by simp⟩,?_⟩
      intro eq; obtain ⟨i⟩ := h; have hmem := (G.edge_mem i (c i)).1
      exact (show G.edge i (c i) ∉ (M.contract (G.removed c)).E from fun h' ↦ h'.2 ⟨i,rfl⟩) (eq.symm ▸ hmem)
    have hdim := coset_rank_le_weight V (G.projection (fun _ ↦ false) (A.col x)) 2 (fun w hw' ↦ by
      obtain ⟨c,hc⟩ := G.projection_coset (z := A.col x) hcol hw'; rw [← hc]; exact hw c)
    let g (i : ι) : V := ⟨G.direction i,Submodule.subset_span (mem_range_self _)⟩
    have hi : Function.Injective g := fun _ _ h ↦ G.direction_inj (represents_delete hA {x}) (hsz _) (congrArg Subtype.val h)
    have hlt := Fintype.card_lt_of_injective_of_notMem (f := g) hi (b := 0) (by
      rintro ⟨i,hi⟩; have eq := congrFun (congrArg Subtype.val hi) (G.foot i false)
      change endCol _ _ _ = 0 at eq; rw [endCol_left (G.distinct i)] at eq; exact one_ne_zero eq)
    rw [Fintype.card_congr (Module.finBasis F V).equivFun.toEquiv,Fintype.card_fun,Fintype.card_fin,ZMod.card] at hlt
    have hpow : (2 : ℕ) ^ Module.finrank F V ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hdim
    exact Nat.le_of_lt_succ (hlt.trans_le hpow)

end SeriesFamily

namespace SeriesFamily

open Submodule Module Matrix

variable {ι : Type} [Fintype ι] [Fintype α] {r : ℕ} {N M : Matroid α} {A : Matrix (Fin r) α F}

private def shear (G : SeriesFamily ι N A) (d : ι → F) : (Fin r → F) →ₗ[F] (Fin r → F) :=
  LinearMap.id + ∑ i, (LinearMap.proj (G.tip i)).smulRight (d i • G.direction i)

private theorem shear_apply (G : SeriesFamily ι N A) (d : ι → F) (z : Fin r → F) :
    G.shear d z = z + ∑ i, z (G.tip i) • (d i • G.direction i) := by simp [shear]

private theorem shear_tip (G : SeriesFamily ι N A) (d : ι → F) (z : Fin r → F) (j : ι) :
    G.shear d z (G.tip j) = z (G.tip j) := by
  rw [shear_apply]; simp [Finset.sum_apply,direction,endCol,G.off]

private theorem shear_inj (G : SeriesFamily ι N A) (d : ι → F) : Function.Injective (G.shear d) := by
  intro y z h; have hh (i : ι) : y (G.tip i) = z (G.tip i) := by simpa only [shear_tip] using congrFun h (G.tip i)
  simpa only [shear_apply,hh,add_left_inj] using h

private theorem shear_ends (G : SeriesFamily ι N A) (d : ι → F) (he : Ends N A) :
    Ends N (fun k j ↦ G.shear d (A.col j) k) := by
  classical
  intro j hj; change ∃ a b, G.shear d (A.col j) = endCol a b; rw [shear_apply]
  by_cases h : ∃ i, A (G.tip i) j ≠ 0
  · obtain ⟨i,hi⟩ := h; obtain ⟨v,rfl⟩ := (G.star i) ▸ (show j ∈ atVertex N A (G.tip i) from ⟨hj,hi⟩)
    rw [G.col,Finset.sum_eq_single i]
    · rw [endCol_left (G.off i i v).symm,one_smul]; rcases (by decide : ∀ a : F, a = 0 ∨ a = 1) (d i) with h|h
      · rw [h,zero_smul,add_zero]; exact ⟨_,_,rfl⟩
      rw [h,one_smul]; refine ⟨G.tip i,G.foot i (!v),?_⟩
      ext k; cases v <;> first | exact (by decide : ∀ a b t : F, (a - t) + (b - a) = b - t) _ _ _ | exact (by decide : ∀ a b t : F, (b - t) + (b - a) = a - t) _ _ _
    · intro k _ hk; simp [endCol,G.off i k v,G.tip.injective.ne (Ne.symm hk)]
    · simp
  · push Not at h; simpa [Matrix.col,h] using he j hj

private theorem nongraphic_weight {x : α} (hn : ¬ Graphic M) (hx : M.IsNonloop x) (hc : ¬ M.IsColoop x)
    (hA : Represents A M) (he : Ends (M.delete {x}) A) : 4 ≤ (supportV (A.col x)).ncard := by
  classical
  have hs : M.Spanning (M.E \ {x}) := not_not.mp (mt Matroid.isColoop_iff_sdiff_not_spanning.mpr hc)
  have hmem := (spanning_columns hA sdiff_subset).mp hs x hx.mem_ground
  have hv := even_space he (show M.E \ {x} ⊆ (M.delete {x}).E from Subset.rfl) hmem
  have hev := ZMod.natCast_eq_zero_iff_even.mp ((card_support_cast (A.col x)).trans hv)
  have hne := ((hA _ hx.indep.subset_ground).mp hx.indep).ne_zero (mem_singleton x)
  have hpos : 0 < (supportV (A.col x)).ncard := (ncard_pos (toFinite _)).mpr (by
    by_contra! h; exact hne (funext fun i ↦ by simpa [supportV] using Set.ext_iff.mp h i))
  by_contra! hh; obtain ⟨n,hn'⟩ := hev
  change (supportV (A.col x)).ncard = n + n at hn'
  have h2 : (supportV (A.col x)).ncard = 2 := by omega
  apply hn ((graphic_iff_endpoint_rep _).mpr ⟨_,A,hA,fun j hj ↦ ?_⟩)
  by_cases eq : j = x
  · subst j; exact endCol_of_card_two h2
  · exact he j ⟨hj,eq⟩

theorem switched_lower {x : α} (G : SeriesFamily ι (M.delete {x}) A) (hA : Represents A M)
    (he : Ends (M.delete {x}) A) (hn : ¬ Graphic M) (hx : M.IsNonloop x) (hc : ¬ M.IsColoop x)
    (hz : ∀ i, A (G.tip i) x ≠ 0) {w} (hw : w ∈ span F (range G.direction)) :
    4 ≤ (supportV (A.col x + w)).ncard := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hw; obtain ⟨d,rfl⟩ := hw
  let S := G.shear d; let B : Matrix (Fin r) α F := fun i j ↦ S (A.col j) i
  have hB : Represents B M := fun X hX ↦ (hA _ hX).trans (S.linearIndepOn_iff_of_injOn (G.shear_inj d).injOn).symm
  have heq : B.col x = A.col x + ∑ i, d i • G.direction i := by
    change G.shear d (A.col x) = _; rw [shear_apply]; congr 1; apply Finset.sum_congr rfl; intro i _
    rw [show A.col x (G.tip i) = 1 from (by decide : ∀ a : F, a ≠ 0 → a = 1) _ (hz i),one_smul]
  exact heq ▸ nongraphic_weight hn hx hc hB (G.shear_ends d he)

private theorem matching_of_independent (G : SeriesFamily ι N A) (hi : LinearIndependent F G.direction)
    (z : Fin r → F) : ∃ (c : ι → Bool) (w : Fin r → F), w ∈ span F (range G.direction) ∧
    Function.Injective (fun i ↦ G.foot i (c i)) ∧ ∀ i, (z + w) (G.foot i (c i)) = 0 := by
  classical
  let P : Matrix (Fin r) ι F := fun j i ↦ G.direction i j
  obtain ⟨p,hp⟩ := (independent_iff_square P).mp hi
  let D := P.submatrix p id
  have hunit := (isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hp)
  have hsur := Matrix.mulVec_surjective_iff_isUnit.mpr hunit
  have hinj : Function.Injective p := by
    intro i j hij; obtain ⟨w,hw⟩ := hsur (Pi.single i 1)
    have h1 := congrFun hw i; have h2 := congrFun hw j
    change (P.mulVec w) (p i) = _ at h1; change (P.mulVec w) (p j) = _ at h2
    by_contra hh; rw [hij,h2] at h1; simp [Pi.single_apply,hh,Ne.symm hh] at h1
  have hex : ∃ σ : Equiv.Perm ι, ∀ i, D (σ i) i ≠ 0 := by
    by_contra! hn; apply hp; rw [Matrix.det_apply']; apply Finset.sum_eq_zero; intro σ _; obtain ⟨i,hi⟩ := hn σ
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (f := fun k ↦ D (σ k) k) (Finset.mem_univ i) hi)
  obtain ⟨σ,hσ⟩ := hex
  have feet (i : ι) : ∃ b, G.foot i b = p (σ i) := by
    by_contra! hh; exact hσ i (by change endCol _ _ _ = 0; simp [endCol,hh])
  choose c hc using feet
  obtain ⟨d,hd⟩ := hsur (fun i ↦ -z (p i))
  let w : Fin r → F := ∑ i, d i • G.direction i
  refine ⟨c,w,Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _ (subset_span (mem_range_self _))),?_,?_⟩
  · intro i j h; exact σ.injective (hinj ((hc i).symm.trans (h.trans (hc j))))
  · intro i; rw [hc]; have h := congrFun hd (σ i); change z _ + w _ = 0
    change (∑ j, G.direction j (p (σ i)) * d j) = -z (p (σ i)) at h
    have hh : w (p (σ i)) = -z (p (σ i)) := by simpa [w,Finset.sum_apply,mul_comm] using h
    rw [hh,add_neg_cancel]

private theorem span_off (G : SeriesFamily ι N A) {w : Fin r → F} (hw : w ∈ span F (range G.direction))
    (i : ι) : w (G.tip i) = 0 := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hw; obtain ⟨d,rfl⟩ := hw; simp [Finset.sum_apply,direction,endCol,G.off]

private theorem proj_outside (G : SeriesFamily ι N A) (c : ι → Bool) (z : Fin r → F) (u : Fin r)
    (hu : u ∉ range G.tip) (hv : u ∉ range (fun i ↦ G.foot i (c i))) : G.projection c z u = z u := by
  have nt (i : ι) : G.tip i ≠ u := fun h ↦ hu ⟨i,h⟩
  have nf (i : ι) : G.foot i (c i) ≠ u := fun h ↦ hv ⟨i,h⟩
  rw [projection_apply]; simp [Finset.sum_apply,endCol,nt,nf]

private theorem proj_tip (G : SeriesFamily ι N A) (c : ι → Bool) (z : Fin r → F) (i : ι) :
    G.projection c z (G.tip i) = 0 := by
  rw [projection_apply,Pi.sub_apply,Finset.sum_apply,Finset.sum_eq_single i]
  · simp [endCol_left (G.off i i (c i)).symm]
  · intro j _ hji; simp [endCol,G.off,hji]
  · simp

private theorem proj_matched (G : SeriesFamily ι N A) (c : ι → Bool) (z : Fin r → F)
    (hi : Function.Injective (fun i ↦ G.foot i (c i))) (i : ι) :
    G.projection c z (G.foot i (c i)) = z (G.foot i (c i)) - z (G.tip i) := by
  rw [projection_apply,Pi.sub_apply,Finset.sum_apply,Finset.sum_eq_single i]
  · simp [endCol,(G.off i i (c i)).symm]
  · intro j _ hji; simp [endCol,hi.ne hji,(G.off i j (c i)).symm]
  · simp

private theorem matched_weight (G : SeriesFamily ι N A) (c : ι → Bool) (z : Fin r → F)
    (hi : Function.Injective (fun i ↦ G.foot i (c i))) (hz : ∀ i, z (G.foot i (c i)) = 0)
    (ht : ∀ i, z (G.tip i) ≠ 0) : (supportV (G.projection c z)).ncard = (supportV z).ncard := by
  let T := range G.tip; let P := range (fun i ↦ G.foot i (c i)); let S := supportV z \ T
  have htS : T ⊆ supportV z := by rintro _ ⟨i,rfl⟩; exact ht i
  have hd : Disjoint S P := Set.disjoint_left.mpr (by rintro _ h ⟨i,rfl⟩; exact h.1 (hz i))
  have hp : supportV (G.projection c z) = S ∪ P := by
    ext u; by_cases hut : u ∈ T
    · obtain ⟨i,rfl⟩ := hut; have hv : G.tip i ∉ P := by rintro ⟨j,hj⟩; exact G.off j i _ hj
      simp [supportV,S,G.proj_tip, hv,T]
    by_cases hup : u ∈ P
    · obtain ⟨i,rfl⟩ := hup; simp [supportV,G.proj_matched c z hi,hz,ht, show G.foot i (c i) ∈ P from mem_range_self i]
    simp [supportV,S,hut,hup,G.proj_outside c z u hut hup]
  rw [hp,ncard_union_eq hd]; have hcard : P.ncard = T.ncard := (ncard_range_of_injective hi).trans (ncard_range_of_injective G.tip.injective).symm
  rw [hcard]; exact ncard_sdiff_add_ncard_of_subset htS

/-- The subdivided core edges, when present, cannot form a forest. Choose
distinct matched pivot feet for an independent family, and a series switch
that clears all those feet. Projecting the switched colours onto these feet
then preserves the weight, contradicting the upper and lower weight tests. -/
theorem directions_dependent {x : α} [Nonempty ι] (G : SeriesFamily ι (M.delete {x}) A)
    (hA : Represents A M) (he : Ends (M.delete {x}) A) (hx : M.IsNonloop x) (hxc : ¬ M.IsColoop x)
    (hz : ∀ i, A (G.tip i) x ≠ 0) (hn : 7 ≤ (M.delete {x}).E.ncard) (hm : MinimalNongraphic M) :
    ¬ LinearIndependent F G.direction := by
  classical
  intro hind; let z := A.col x
  obtain ⟨c,w,hw,hi,hzero⟩ := G.matching_of_independent hind z
  have hbig := G.switched_lower hA he hm.1 hx hxc hz hw
  have heq := G.matched_weight c (z + w) hi hzero (fun i ↦ by change z _ + w _ ≠ 0; rw [G.span_off hw,add_zero]; exact hz i)
  have hwfix : G.projection c w = w := by simp [G.projection_apply,G.span_off hw]
  let d (i : ι) := if c i then z (G.tip i) else 0
  let w' := ∑ i, d i • G.direction i
  have hw' : w' ∈ span F (range G.direction) := Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _ (subset_span (mem_range_self _)))
  obtain ⟨b,hb⟩ := G.projection_coset (z := z) hz (Submodule.add_mem _ hw' hw)
  have hp : G.projection c (z+w) = G.projection b z := by
    rw [map_add,hwfix,G.projection_flip,hb,← add_assoc]; congr 2; dsimp only [w',d]; apply Finset.sum_congr rfl; intro i _; cases c i <;> simp
  have hsz := G.core_size b
  have hstrict : (M.contract (G.removed b)).IsStrictMinor M := by
    refine Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨⟨G.removed b,∅,by simp⟩,?_⟩
    intro eq; let i := Classical.arbitrary ι; have hmem := (G.edge_mem i (b i)).1
    exact (show G.edge i (b i) ∉ (M.contract (G.removed b)).E from fun h ↦ h.2 ⟨i,rfl⟩) (eq.symm ▸ hmem)
  have hlow := G.projected_weight b hA he hx.mem_ground hxc (by omega) (hm.2 _ hstrict)
  change 4 ≤ (supportV (z+w)).ncard at hbig; change (supportV (G.projection b z)).ncard ≤ 2 at hlow
  rw [hp] at heq; omega

/-- If there is any subdivision, its three distinct directions sum to zero;
there are no other tips. -/
theorem three_tips {x : α} [Nonempty ι] (G : SeriesFamily ι (M.delete {x}) A)
    (hA : Represents A M) (he : Ends (M.delete {x}) A) (hx : M.IsNonloop x) (hxc : ¬ M.IsColoop x)
    (hz : ∀ i, A (G.tip i) x ≠ 0) (hn : 7 ≤ (M.delete {x}).E.ncard) (hm : MinimalNongraphic M) :
    ∃ i j k : ι, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ({i,j,k} : Set ι) = univ ∧
      G.direction i + G.direction j + G.direction k = 0 := by
  classical
  have hc := G.card_le_three hA he hx.mem_ground hxc hz hn hm
  have hd := G.directions_dependent hA he hx hxc hz hn hm
  rw [← linearIndepOn_univ_iff,indep_iff_no_zero_sum] at hd; push Not at hd
  obtain ⟨S,_,hne,hS⟩ := hd
  have hsz := G.core_size (fun _ ↦ false)
  have hinj := G.direction_inj (represents_delete hA {x}) (by omega)
  have h3 : 3 ≤ S.ncard := by
    by_contra! hl; rcases Nat.lt_or_eq_of_le (show S.ncard ≤ 2 by omega) with h|h
    · obtain ⟨i,rfl⟩ := ncard_eq_one.mp (show S.ncard = 1 by have := (ncard_pos S.toFinite).mpr hne; omega)
      have eq := congrFun (show G.direction i = 0 by simpa [colSum] using hS) (G.foot i false)
      change endCol _ _ _ = 0 at eq; rw [endCol_left (G.distinct i)] at eq; exact one_ne_zero eq
    obtain ⟨i,j,hij,rfl⟩ := ncard_eq_two.mp h
    have heq : G.direction i + G.direction j = 0 := by simpa [colSum,hij] using hS
    exact hij (hinj (funext fun k ↦ (by decide : ∀ a b : F, a + b = 0 → a = b) _ _ (congrFun heq k)))
  have hle := ncard_le_ncard (subset_univ S); rw [ncard_univ,Nat.card_eq_fintype_card] at hle
  have hS' : S = univ := eq_of_subset_of_ncard_le (subset_univ S) (by rw [ncard_univ,Nat.card_eq_fintype_card]; omega)
  obtain ⟨i,j,k,hij,hik,hjk,hs⟩ := ncard_eq_three.mp (show S.ncard = 3 by omega)
  refine ⟨i,j,k,hij,hik,hjk,hs.symm.trans hS',?_⟩; simpa [hs,colSum,hij,hik,hjk,add_assoc] using hS

private theorem belongs_ends {a b p : Fin r} (hab : a ≠ b) : endCol a b p ≠ 0 ↔ p = a ∨ p = b := by
  by_cases ha : a = p <;> by_cases hb : b = p <;> simp_all [endCol,eq_comm]

private theorem supp_ends {a b : Fin r} (hab : a ≠ b) : supportV (endCol a b) = {a,b} := by
  ext p; exact belongs_ends hab

/-- Three distinct non-loop endpoint vectors sum to zero only on a triangle.
The first edge can be oriented either way. -/
private theorem triangle_ends {a b c d e f : Fin r} (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (hz : endCol a b + endCol c d + endCol e f = 0) : ∃ p, p ≠ a ∧ p ≠ b ∧
      (({c,d} : Set _) = {a,p} ∧ ({e,f} : Set _) = {b,p} ∨
       ({c,d} : Set _) = {b,p} ∧ ({e,f} : Set _) = {a,p}) := by
  classical
  have heq : endCol a b + endCol c d = endCol e f := funext fun i ↦
    (by decide : ∀ x y z : F, x+y+z=0 → x+y=z) _ _ _ (congrFun hz i)
  have share : c = a ∨ c = b ∨ d = a ∨ d = b := by
    by_contra! h; obtain ⟨hca,hcb,hda,hdb⟩ := h
    have s : ({a,b,c} : Set _) ⊆ ({e,f} : Set _) := by
      intro i hi; apply (belongs_ends hef).mp; rw [← heq]; rcases hi with rfl | rfl | hi
      · simp [endCol,hab.symm,hca,hda]
      · simp [endCol,hab,hcb,hdb]
      · obtain rfl : i = c := hi; simp [endCol,hca.symm,hcb.symm,hcd.symm]
    have hle := ncard_le_ncard s; simp [ncard_insert_of_notMem,hab,hca.symm,hcb.symm,hef] at hle
  have noeq : ¬ endCol a b = endCol c d := by
    intro h; have eq := congrFun heq e; rw [h,endCol_left hef] at eq
    exact (by decide : ∀ t : F, t+t ≠ 1) _ eq
  have cancel (i j k : Fin r) : endCol i j + endCol i k = endCol j k := by
    ext p; exact (by decide : ∀ i j k : F, (j-i)+(k-i)=k-j) _ _ _
  have sets {u v : Fin r} (huv : u ≠ v) (h : endCol u v = endCol e f) : ({e,f} : Set _) = {u,v} :=
    (supp_ends hef).symm.trans ((congrArg supportV h.symm).trans (supp_ends huv))
  rcases share with rfl | rfl | rfl | rfl
  · have hn : d ≠ b := fun h ↦ noeq (h ▸ rfl); exact ⟨d,hcd.symm,hn,Or.inl ⟨rfl,sets hn.symm ((cancel c b d).symm.trans heq)⟩⟩
  · have hn : d ≠ a := fun h ↦ noeq (h ▸ ends_symm ..); rw [ends_symm a c] at heq
    exact ⟨d,hn,hcd.symm,Or.inr ⟨rfl,sets hn.symm ((cancel c a d).symm.trans heq)⟩⟩
  · have hn : c ≠ b := fun h ↦ noeq (h ▸ ends_symm ..); rw [ends_symm c d] at heq
    exact ⟨c,hcd,hn,Or.inl ⟨pair_comm ..,sets hn.symm ((cancel d b c).symm.trans heq)⟩⟩
  · have hn : c ≠ a := fun h ↦ noeq (h ▸ rfl); rw [ends_symm a d,ends_symm c d] at heq
    exact ⟨c,hn,hcd,Or.inr ⟨pair_comm ..,sets hn.symm ((cancel d a c).symm.trans heq)⟩⟩

end SeriesFamily

section TerminalDisplays

variable [Fintype α] {r : ℕ} {M : Matroid α} {A : Matrix (Fin r) α F}

/-- In the branch with 3-connected deletion, an edge at an uncoloured
vertex leads to a cubic coloured vertex. Its remaining two neighbours are
distinct and coloured. The star equality keeps track of the actual labels. -/
theorem MinimalNongraphic.uncoloured_neighbour (hm : MinimalNongraphic M) (hr : Regular M) {x j : α}
    (hx : x ∈ M.E) (hc : KConnected 3 (M.delete {x})) (hA : Represents A M) (he : Ends (M.delete {x}) A)
    (hbig : 4 ≤ (supportV (A.col x)).ncard) (hj : j ∈ (M.delete {x}).E) {u v : Fin r}
    (huv : u ≠ v) (hjcol : A.col j = endCol u v) (hu : A u x = 0) :
    A v x ≠ 0 ∧ ∃ (p q : α) (a b : Fin r), p ≠ q ∧ p ≠ j ∧ q ≠ j ∧ a ≠ b ∧
      A a x ≠ 0 ∧ A b x ≠ 0 ∧ A.col p = endCol v a ∧ A.col q = endCol v b ∧
      atVertex (M.delete {x}) A v = {j,p,q} := by
  classical
  let N := M.delete {x}; let H := M.delete {j}; let R := H.delete {x}
  have hcomm : N.delete {j} = R := Matroid.delete_comm ..
  have hbin := regular_binary hr; have hconn := hm.threeConnected hbin; have hsize := hm.rank_corank hr
  have hn : 4 ≤ M.E.ncard := by omega
  have hxco : M.Coindep {x} := vertex_small_indep (three_dual_conn hconn) hn (singleton_subset_iff.mpr hx) (by simp)
  have hNsz := ncard_sdiff_singleton_add_one hx; change N.E.ncard + 1 = M.E.ncard at hNsz
  have hRsz := ncard_sdiff_singleton_add_one hj; change (N.delete {j}).E.ncard + 1 = N.E.ncard at hRsz; rw [hcomm] at hRsz
  have hN := represents_delete hA {x}; have hbN : Binary N := ⟨_,A,hN⟩
  have hcut : NoLargeTwoCut (N.delete {j}) := by
    rcases noLargeTwoCut_delete_or_contract hc hj with h|h; · exact h
    obtain ⟨S,hS,hsp,hs,h3⟩ := contract_has_core hbN hc ((del_full hxco).symm ▸ hsize.1) hj h
    have hcore : HasCoreAt N j := ⟨(N.contract {j}).E \ S,by change (N.contract {j}).Spanning ((N.contract {j}).E \ ((N.contract {j}).E \ S)); rwa [sdiff_sdiff_cancel_left hS],h3,by change 4 ≤ ((N.contract {j}).E \ ((N.contract {j}).E \ S)).ncard; rwa [sdiff_sdiff_cancel_left hS]⟩
    exact (hm.colours_of_core hx hxco.isNonloop.not_isLoop hj hA he hbig hcore huv hjcol).2.1 hu |>.elim
  obtain ⟨s,B,hB⟩ := binary_dual (show Binary (N.delete {j}) from ⟨_,A,represents_delete hN {j}⟩)
  have hfamily := seriesFamily_exists (M := N) hN hB hc (by omega) hj (fun k hk ↦ he k hk.1) hcut
  rw [hcomm] at hfamily; obtain ⟨J,G,hmark⟩ := hfamily; letI := Fintype.ofFinite J
  have hends : ∀ i, G.tip i = u ∨ G.tip i = v := by
    intro i; apply (SeriesFamily.belongs_ends huv).mp; rw [← hjcol]; exact hmark i
  have htipcard : Fintype.card J ≤ 2 := by
    have sub : range G.tip ⊆ ({u,v} : Set _) := by rintro _ ⟨i,rfl⟩; exact hends i
    have h := ncard_le_ncard sub; rwa [ncard_range_of_injective G.tip.injective,Nat.card_eq_fintype_card,ncard_pair huv] at h
  have hxe : x ∈ H.E := ⟨hx,Ne.symm hj.2⟩
  have hxc : ¬ H.IsColoop x := by
    have hI : H.dual.Indep {x} := by
      change (M.delete {j}).dual.Indep _; rw [Matroid.dual_delete]
      have hi := vertex_small_indep (three_dual_conn hconn) hn (singleton_subset_iff.mpr hj.1) (by simp)
      exact hi.isNonloop.contractElem_indep_iff.mpr ⟨hj.2,vertex_small_indep (three_dual_conn hconn) hn (pair_subset hj.1 hx) (ncard_pair hj.2).le⟩
    exact hI.isNonloop.not_isLoop
  have low (c : J → Bool) : (supportV (G.projection c (A.col x))).ncard ≤ 2 := by
    have hs := G.core_size c
    apply G.projected_weight c (represents_delete hA {j}) (fun k hk ↦ he k ⟨hk.1.1,hk.2⟩) hxe hxc (by change 4 ≤ (R.contract _).E.ncard; omega) (hm.2 _ ?_)
    refine Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨(show (H.contract (G.removed c)).IsMinor H from ⟨G.removed c,∅,by simp⟩).trans (show H.IsMinor M from ⟨∅,{j},by simp [H]⟩),?_⟩
    intro eq; exact (show j ∉ (H.contract (G.removed c)).E from fun h ↦ h.1.2 rfl) (eq.symm ▸ hj.1)
  obtain ⟨i,hi⟩ : ∃ i, A (G.tip i) x ≠ 0 := by
    by_contra! h
    have hlow := low (fun _ ↦ false); simp [G.projection_apply,h] at hlow; omega
  have hiv : G.tip i = v := (hends i).resolve_left (fun eq ↦ hi (eq ▸ hu))
  have alone (k : J) (hk : k ≠ i) : A (G.tip k) x = 0 := by
    have hku := (hends k).resolve_right fun hv ↦ hk (G.tip.injective (hv.trans hiv.symm)); exact hku ▸ hu
  have foot (b : Bool) : A (G.foot i b) x ≠ 0 := by
    have hlow := low (fun _ ↦ b)
    have eq : G.projection (fun _ ↦ b) (A.col x) = mergeVertices (G.tip i) (G.foot i b) (A.col x) := by
      rw [G.projection_apply,Finset.sum_eq_single i]; · rfl
      · intro k _ hk; simp [alone k hk]
      · simp
    rw [eq] at hlow; have count := merge_weight (G.off i i b).symm (A.col x)
    split_ifs at count with h; · exact h.2
    omega
  let p := G.edge i false; let q := G.edge i true
  have hstar : atVertex N A v = insert j (atVertex R A v) := by
    rw [← hcomm]; ext k; by_cases hk : k = j
    · subst k; have hv : A v j ≠ 0 := (hjcol ▸ (SeriesFamily.belongs_ends huv).mpr (Or.inr rfl) : A.col j v ≠ 0); simp [atVertex,show j ∈ N.E from hj,hv]
    · simp [atVertex,hk]
  refine ⟨hiv ▸ hi,p,q,_,_,fun eq ↦ Bool.false_ne_true (G.edge_eq eq).2,(G.edge_mem i false).1.2,(G.edge_mem i true).1.2,G.distinct i,foot false,foot true,
    hiv ▸ G.col i false,hiv ▸ G.col i true,?_⟩
  rw [hstar,← hiv,G.star]; congr 1; ext k; constructor
  · rintro ⟨b,rfl⟩; cases b <;> simp [p,q]
  · rintro (h|h); · exact ⟨false,h.symm⟩
    exact ⟨true,h.symm⟩

private def neighbours (M : Matroid α) (A : Matrix (Fin r) α F) (u : Fin r) :=
  {v | u ≠ v ∧ endCol u v ∈ A.col '' M.E}

private def activeV (M : Matroid α) (A : Matrix (Fin r) α F) :=
  {u | (atVertex M A u).Nonempty}

private theorem neighbour_symm {a b : Fin r} : a ∈ neighbours M A b ↔ b ∈ neighbours M A a := by
  change (_ ∧ _) ↔ (_ ∧ _); rw [ends_symm b a,ne_comm]

private theorem neighbour_star {a b : Fin r} (hb : b ∈ neighbours M A a) :
    ∃ e ∈ atVertex M A a, A.col e = endCol a b := by
  obtain ⟨hne,j,hj,hcol⟩ := hb
  exact ⟨j,⟨hj,by change A.col j a ≠ 0; rw [hcol,endCol_left hne]; exact one_ne_zero⟩,hcol⟩

private theorem neighbour_active {a : Fin r} : neighbours M A a ⊆ activeV M A := by
  intro b hb; obtain ⟨e,he,_⟩ := neighbour_star (neighbour_symm.mp hb); exact ⟨e,he⟩

private theorem endCol_inj_left (a : Fin r) : Function.Injective (endCol a) := by
  intro b c heq; change atomV b - atomV a = atomV c - atomV a at heq
  have eq := congrFun (sub_left_inj.mp heq) b; by_contra hn; simp [atomV,Ne.symm hn] at eq

private theorem card_neighbours (hA : Represents A M) (he : Ends M A) (hc : KConnected 3 M)
    (hn : 4 ≤ M.E.ncard) (u : Fin r) : (neighbours M A u).ncard = (atVertex M A u).ncard := by
  have inj : InjOn A.col (atVertex M A u) := by
    intro j hj k hk heq; by_contra h
    have hi := vertex_small_indep hc hn (pair_subset hj.1 hk.1) (ncard_pair h).le
    exact h (((hA _ hi.subset_ground).mp hi).injOn (mem_insert ..) (by simp) heq)
  have eq : endCol u '' neighbours M A u = A.col '' atVertex M A u := by
    ext z; constructor
    · rintro ⟨b,hb,rfl⟩; exact neighbour_star hb
    · rintro ⟨j,hj,rfl⟩; obtain ⟨v,hv,heq⟩ := other_end he hj.1 hj.2
      exact ⟨v,⟨hv,j,hj.1,heq⟩,heq.symm⟩
  rw [← (endCol_inj_left u).injOn.ncard_image,eq,inj.ncard_image]

private theorem rank_lt_active (hA : Represents A M) (he : Ends M A) {u : Fin r} (hu : u ∈ activeV M A) :
    rank M M.E < (activeV M A).ncard := by
  let D := activeV M A; let W := Submodule.span F (endCol u '' (D \ {u}))
  have gen (a : Fin r) (ha : a ∈ D) : endCol u a ∈ W := by
    by_cases h : a = u
    · subst a; change atomV u - atomV u ∈ W; simp
    exact Submodule.subset_span ⟨a,⟨ha,h⟩,rfl⟩
  have hs : shore A M.E ≤ W := by
    apply Submodule.span_le.mpr; rintro _ ⟨e,heE,rfl⟩; obtain ⟨a,b,h⟩ := he e heE
    by_cases hab : a = b
    · subst b; rw [h]; change atomV a - atomV a ∈ W; simp
    have ha : a ∈ D := ⟨e,heE,by change A.col e a ≠ 0; rw [h,endCol_left hab]; exact one_ne_zero⟩
    have hb : b ∈ D := ⟨e,heE,by change A.col e b ≠ 0; rw [h]; exact end_right hab⟩
    rw [h,← end_chain a u b,ends_symm a u]; exact W.add_mem (gen a ha) (gen b hb)
  have hcard := ncard_sdiff_singleton_add_one (show u ∈ D from hu)
  have hle := (Submodule.finrank_mono hs).trans ((finrank_span_le_ncard _ (toFinite _)).trans (ncard_image_le ..))
  rw [rank_columns hA Subset.rfl]; exact Nat.lt_of_le_of_lt hle (by change (D \ {u}).ncard < D.ncard; omega)

private theorem MinimalNongraphic.neighbour_triple (hm : MinimalNongraphic M) (hr : Regular M) {x : α}
    (hx : x ∈ M.E) (hc : KConnected 3 (M.delete {x})) (hA : Represents A M) (he : Ends (M.delete {x}) A)
    (hbig : 4 ≤ (supportV (A.col x)).ncard) {u v : Fin r} (hv : v ∈ neighbours (M.delete {x}) A u)
    (hu : A u x = 0) : A v x ≠ 0 ∧ ∃ a b, a ≠ b ∧ A a x ≠ 0 ∧ A b x ≠ 0 ∧
      neighbours (M.delete {x}) A v = {u,a,b} := by
  obtain ⟨hne,j,hj,hjcol⟩ := hv
  obtain ⟨hvc,p,q,a,b,_,_,_,hab,ha,hb,hp,hq,hstar⟩ := hm.uncoloured_neighbour hr hx hc hA he hbig hj hne hjcol hu
  refine ⟨hvc,a,b,hab,ha,hb,?_⟩
  have hp' : p ∈ atVertex (M.delete {x}) A v := hstar ▸ (by simp : p ∈ ({j,p,q} : Set _))
  have hq' : q ∈ atVertex (M.delete {x}) A v := hstar ▸ (by simp : q ∈ ({j,p,q} : Set _))
  have hne' {e t} (h : e ∈ atVertex (M.delete {x}) A v) (hh : A.col e = endCol v t) : v ≠ t := by
    rintro rfl; exact h.2 (by change A.col e v = 0; rw [hh]; simp [endCol])
  ext w; constructor
  · intro hw; obtain ⟨e,he',eq⟩ := neighbour_star hw; rw [hstar] at he'
    rcases he' with h|h|h
    · obtain rfl : e = j := h; exact Or.inl (endCol_inj_left v (eq.symm.trans (hjcol.trans (ends_symm ..))))
    · obtain rfl : e = p := h; exact Or.inr (Or.inl (endCol_inj_left v (eq.symm.trans hp)))
    obtain rfl : e = q := h; exact Or.inr (Or.inr (endCol_inj_left v (eq.symm.trans hq)))
  rintro (h|h|h)
  · obtain rfl : w = u := h; exact ⟨hne.symm,j,hj,hjcol.trans (ends_symm ..)⟩
  · obtain rfl : w = a := h; exact ⟨hne' hp' hp,p,hp'.1,hp⟩
  obtain rfl : w = b := h; exact ⟨hne' hq' hq,q,hq'.1,hq⟩

/-- In the unsubdivided branch the only active row outside the four colours is a hub. -/
theorem MinimalNongraphic.unique_hub (hm : MinimalNongraphic M) (hr : Regular M) {x : α}
    (hx : x ∈ M.E) (hc : KConnected 3 (M.delete {x})) (hA : Represents A M) (he : Ends (M.delete {x}) A)
    (hbig : 4 ≤ (supportV (A.col x)).ncard) : ∃ h, A h x = 0 ∧ activeV (M.delete {x}) A = insert h (supportV (A.col x)) := by
  classical
  let N := M.delete {x}; let C := supportV (A.col x); let D := activeV N A
  have hfour : C.ncard = 4 := hm.four_colours hr hx hc hA he hbig
  have hsize := hm.rank_corank hr; have hsz := ncard_sdiff_singleton_add_one hx
  have hn : 4 ≤ N.E.ncard := by change N.E.ncard + 1 = M.E.ncard at hsz; omega
  have hd := represents_delete hA {x}; have hcon := hm.threeConnected (regular_binary hr)
  have hco : M.Coindep {x} := vertex_small_indep (three_dual_conn hcon) (by change 4 ≤ M.E.ncard; omega) (singleton_subset_iff.mpr hx) (by simp)
  obtain ⟨e,heE⟩ := (ncard_pos (toFinite N.E)).mp (show 0 < N.E.ncard by omega)
  obtain ⟨v,hv⟩ := col_active hc hn hd heE
  have hrk := rank_lt_active hd he (u := v) ⟨e,heE,hv⟩
  rw [del_full hco] at hrk; have hD : 5 ≤ D.ncard := by change rank M M.E < D.ncard at hrk; omega
  obtain ⟨h,hh,hnC⟩ := not_subset.mp (show ¬ D ⊆ C from fun h ↦ by have := ncard_le_ncard h; omega)
  have hz : A h x = 0 := not_not.mp hnC
  have bound {u} (hu : u ∈ D) : 3 ≤ (neighbours N A u).ncard := by rw [card_neighbours hd he hc hn]; exact active_degree hc hn hd hu
  have sub {u} (hu : A u x = 0) : neighbours N A u ⊆ C := fun v hv ↦ (hm.neighbour_triple hr hx hc hA he hbig hv hu).1
  have all : D ⊆ insert h C := by
    intro u hu; by_contra! bad; have hne : u ≠ h := fun eq ↦ bad (Or.inl eq)
    have hzero : A u x = 0 := not_not.mp (fun huv ↦ bad (Or.inr huv))
    have dis : Disjoint (neighbours N A h) (neighbours N A u) := by
      apply Set.disjoint_left.mpr; intro w hw hw'
      obtain ⟨_,a,b,_,ha,hb,eq⟩ := hm.neighbour_triple hr hx hc hA he hbig hw hz
      have hm' := neighbour_symm.mp hw'; rw [eq] at hm'
      rcases hm' with h|h|h; · exact hne h
      · exact ha (h ▸ hzero)
      exact hb (h ▸ hzero)
    have hle := ncard_le_ncard (union_subset (sub hz) (sub hzero)); rw [ncard_union_eq dis] at hle
    have := bound hh; have := bound hu; omega
  refine ⟨h,hz,eq_of_subset_of_ncard_le all ?_⟩; rw [ncard_insert_of_notMem hnC,hfour]; exact hD

end TerminalDisplays

section TerminalDisplays

open Matrix

def rimGraft : Matrix (Fin 5) (Fin 9) F := fun i j ↦
  if j = 0 then (if i = 4 then 0 else 1) else
    endCol (![0,0,1,0,0,1,2,2,3] j) (![0,2,3,1,4,4,3,4,4] j) i

/-- A three-spoked wheel with each rim edge subdivided. All six vertices
on the resulting rim are coloured. Rows 0--2 are tips, rows 3--5 are feet,
and row 6 is the hub. -/
def subdivGraft : Matrix (Fin 7) (Fin 10) F := fun i j ↦
  if j = 0 then (if i = 6 then 0 else 1) else
    endCol (![0,0,1,2,0,1,2,3,4,5] j) (![0,4,3,5,3,5,4,6,6,6] j) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem rimGraft_rep {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K) : Represents rimGraft K.dual := by
  let D : Matrix (Fin 5) (Fin 4) F := !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1;1,1,1,1]
  have hi : Function.Injective D.mulVecLin := by
    change ∀ ⦃u v : Fin 4 → F⦄, D *ᵥ u = D *ᵥ v → u = v; dsimp only [D]; decide
  have he : rimGraft.col = D.mulVecLin ∘ k33BondRows.col := by dsimp only [D]; decide
  intro X hX; rw [he,D.mulVecLin.linearIndepOn_iff_of_injOn hi.injOn]; exact k33BondRows_represents hK X hX

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem subdivGraft_rep {K : Matroid (Fin 10)} (hK : IsCycleMatroid k5 K) : Represents subdivGraft K.dual := by
  let D : Matrix (Fin 7) (Fin 6) F := !![1,0,0,0,0,0;0,1,0,0,0,0;0,0,1,0,0,0;
    1,0,0,1,0,0;0,0,1,0,1,0;0,1,0,0,0,1;0,0,0,1,1,1]
  let P : Matrix (Fin 6) (Fin 7) F := !![1,0,0,0,0,0,0;0,1,0,0,0,0,0;0,0,1,0,0,0,0;
    1,0,0,1,0,0,0;0,0,1,0,1,0,0;0,1,0,0,0,1,0]
  have hPD : P * D = 1 := by dsimp only [P,D]; decide
  have hi : Function.Injective D.mulVecLin := by
    suffices Function.LeftInverse P.mulVecLin D.mulVecLin from this.injective
    intro z; change P *ᵥ (D *ᵥ z) = z; rw [mulVec_mulVec,hPD,one_mulVec]
  have he : subdivGraft.col = D.mulVecLin ∘ k5BondRows.col := by dsimp only [D]; decide
  intro X hX; rw [he,D.mulVecLin.linearIndepOn_iff_of_injOn hi.injOn]; exact k5BondRows_represents hK X hX

/-- Recognize a labelled restriction by its column vectors. There may be
unrelated columns or unused rows in the host. -/
private theorem restriction_of_display [Fintype α] {n r s : ℕ} {M : Matroid α}
    {K : Matroid (Fin n)} {D : Matrix (Fin s) (Fin n) F} {A : Matrix (Fin r) α F}
    (hD : Represents D K) (hA : Represents A M) (T : (Fin s → F) →ₗ[F] (Fin r → F))
    (hi : Function.Injective T) (hd : Function.Injective D.col)
    (hcols : ∀ j ∈ K.E, T (D.col j) ∈ A.col '' M.E) : HasMinorCopy M K := by
  classical
  choose f hf hcol using fun j : K.E ↦ hcols j j.2
  let l : K.E ↪ α := ⟨f,fun a b hab ↦ Subtype.ext (hd (hi ((hcol a).symm.trans ((congrArg A.col hab).trans (hcol b)))))⟩
  have hsub : range l ⊆ M.E := by rintro _ ⟨j,rfl⟩; exact hf j
  refine ⟨l,?_⟩
  have eq : K.mapSetEmbedding l = M.delete (M.E \ range l) := by
    apply Matroid.ext_indep
    · change range l = M.E \ (M.E \ range l); exact (sdiff_sdiff_cancel_left hsub).symm
    intro X hX; change X ⊆ range l at hX
    rw [Matroid.mapSetEmbedding_indep_iff,and_iff_left hX,Matroid.delete_indep_iff,
      and_iff_left (disjoint_sdiff_right.mono_left hX),hA _ (hX.trans hsub)]
    let S := l ⁻¹' X
    change K.Indep (Subtype.val '' S) ↔ _
    rw [hD _ (by rintro _ ⟨j,_,rfl⟩; exact j.2)]
    have hcomp : A.col ∘ l = T ∘ (D.col ∘ (Subtype.val : K.E → Fin n)) := funext hcol
    have hs : l '' S = X := image_preimage_eq_of_subset hX
    rw [← hs]; constructor
    · intro h; apply LinearIndepOn.image_of_comp (f := l)
      rw [hcomp,T.linearIndepOn_iff_of_injOn hi.injOn]; exact h.comp_of_image Subtype.val_injective.injOn
    · intro h; have h' := h.comp_of_image l.injective.injOn
      rw [hcomp,T.linearIndepOn_iff_of_injOn hi.injOn] at h'; exact h'.image_of_comp _ _
  rw [eq]; exact ⟨∅,M.E \ range l,by simp⟩

theorem rimGraft_minor [Fintype α] {r : ℕ} {M : Matroid α} {K : Matroid (Fin 9)}
    (hK : IsCycleMatroid k33 K) {A : Matrix (Fin r) α F} (hA : Represents A M)
    (T : (Fin 5 → F) →ₗ[F] (Fin r → F)) (hi : Function.Injective T)
    (hcols : ∀ j, T (rimGraft.col j) ∈ A.col '' M.E) : HasMinorCopy M K.dual :=
  restriction_of_display (rimGraft_rep hK) hA T hi (by decide) (fun j _ ↦ hcols j)

theorem subdivGraft_minor [Fintype α] {r : ℕ} {M : Matroid α} {K : Matroid (Fin 10)}
    (hK : IsCycleMatroid k5 K) {A : Matrix (Fin r) α F} (hA : Represents A M)
    (T : (Fin 7 → F) →ₗ[F] (Fin r → F)) (hi : Function.Injective T)
    (hcols : ∀ j, T (subdivGraft.col j) ∈ A.col '' M.E) : HasMinorCopy M K.dual :=
  restriction_of_display (subdivGraft_rep hK) hA T hi (by decide) (fun j _ ↦ hcols j)

private def adjTable (a b c d e f p q r s : Bool) : Matrix (Fin 5) (Fin 5) Bool :=
  !![false,a,b,c,p;a,false,d,e,q;b,d,false,f,r;c,e,f,false,s;p,q,r,s,false]

private def rimOrder (t : Fin 3) : Equiv.Perm (Fin 5) :=
  ![Equiv.refl _, Equiv.swap 2 3, Equiv.swap 1 3] t

private def rimTail : Fin 8 → Fin 5 := ![0,1,0,0,1,2,2,3]
private def rimHead : Fin 8 → Fin 5 := ![2,3,1,4,4,3,4,4]

private def degree5 (B : Matrix (Fin 5) (Fin 5) Bool) (i : Fin 5) :=
  (Finset.univ.filter fun j ↦ B i j = true).card

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem four_rim_count : ∀ a b c d e f p q r s : Bool,
    let B := adjTable a b c d e f p q r s
    (∀ i, 3 ≤ degree5 B i) → (∀ i, B 4 i = true → degree5 B i = 3) →
      ∃ t, rimOrder t 4 = 4 ∧ ∀ j, B (rimOrder t (rimTail j)) (rimOrder t (rimHead j)) = true := by
  decide

private theorem four_rim_of_degrees (B : Matrix (Fin 5) (Fin 5) Bool) (hs : ∀ i j, B i j = B j i)
    (hi : ∀ i, B i i = false) (hd : ∀ i, 3 ≤ degree5 B i) (h3 : ∀ i, B 4 i = true → degree5 B i = 3) :
    ∃ t, rimOrder t 4 = 4 ∧ ∀ j, B (rimOrder t (rimTail j)) (rimOrder t (rimHead j)) = true := by
  have eq : B = adjTable (B 0 1) (B 0 2) (B 0 3) (B 1 2) (B 1 3) (B 2 3) (B 0 4) (B 1 4) (B 2 4) (B 3 4) := by
    ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact hi _ | exact hs _ _
  obtain ⟨t,h,hm⟩ := four_rim_count _ _ _ _ _ _ _ _ _ _ (eq ▸ hd) (eq ▸ h3)
  exact ⟨t,h,fun j ↦ (congrFun (congrFun eq _) _).trans (hm j)⟩

theorem MinimalNongraphic.rim_minor [Fintype α] {r : ℕ} {M : Matroid α} {A : Matrix (Fin r) α F}
    (hm : MinimalNongraphic M) (hr : Regular M) {x : α} (hx : x ∈ M.E) (hc : KConnected 3 (M.delete {x}))
    (hA : Represents A M) (he : Ends (M.delete {x}) A) (hbig : 4 ≤ (supportV (A.col x)).ncard)
    {K : Matroid (Fin 9)} (hK : IsCycleMatroid k33 K) : HasMinorCopy M K.dual := by
  classical
  let N := M.delete {x}; let C := supportV (A.col x)
  have hfour : C.ncard = 4 := hm.four_colours hr hx hc hA he hbig
  obtain ⟨h,hz,hact⟩ := hm.unique_hub hr hx hc hA he hbig
  have hnc : h ∉ C := fun h' ↦ h' hz
  let e := (Fintype.equivFinOfCardEq (show Fintype.card C = 4 by rwa [← Nat.card_eq_fintype_card])).symm
  let g' : Fin 4 ↪ Fin r := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hg' : range g' = C := by
    ext u; constructor
    · rintro ⟨i,rfl⟩; exact (e i).2
    · intro hu; exact ⟨e.symm ⟨u,hu⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  let g : Fin 5 ↪ Fin r := ⟨Fin.snoc g' h,Fin.snoc_injective_iff.mpr ⟨g'.injective,hg'.symm ▸ hnc⟩⟩
  have gh : g 4 = h := by change Fin.snoc (α := fun _ ↦ Fin r) g' h (Fin.last 4) = h; rw [Fin.snoc_last]
  have gr : range g = activeV N A := by change range (Fin.snoc _ _) = _; rw [Fin.range_snoc,hg',hact]
  let B : Matrix (Fin 5) (Fin 5) Bool := fun i j ↦ decide (g j ∈ neighbours N A (g i))
  have hB (i j) : B i j = true ↔ g j ∈ neighbours N A (g i) := decide_eq_true_iff
  have card (i) : degree5 B i = (neighbours N A (g i)).ncard := by
    let S := g ⁻¹' neighbours N A (g i)
    have hrange : neighbours N A (g i) ⊆ range g := gr.symm ▸ neighbour_active
    have himage : g '' S = neighbours N A (g i) := image_preimage_eq_of_subset hrange
    have hf : Finset.univ.filter (fun j ↦ B i j = true) = S.toFinite.toFinset := by ext j; simp [S,B]
    rw [degree5,hf,← ncard_eq_toFinset_card,← himage,g.injective.injOn.ncard_image]
  have hsize := hm.rank_corank hr; have hs := ncard_sdiff_singleton_add_one hx
  have hn : 4 ≤ N.E.ncard := by change N.E.ncard + 1 = M.E.ncard at hs; omega
  have hd (i) : 3 ≤ degree5 B i := by rw [card,card_neighbours (represents_delete hA {x}) he hc hn]; exact active_degree hc hn (represents_delete hA {x}) (show g i ∈ activeV N A from gr ▸ mem_range_self i)
  have h3 (i) (hi : B 4 i = true) : degree5 B i = 3 := by
    have hh := (hB 4 i).mp hi; rw [gh] at hh
    obtain ⟨_,a,b,hab,ha,hb,eq⟩ := hm.neighbour_triple hr hx hc hA he hbig hh hz
    have hna : h ≠ a := fun e ↦ ha (e ▸ hz); have hnb : h ≠ b := fun e ↦ hb (e ▸ hz)
    rw [card,eq,ncard_insert_of_notMem (by simp [hna,hnb]),ncard_pair hab]
  obtain ⟨t,ht,hedges⟩ := four_rim_of_degrees B (fun i j ↦ by simp [B,neighbour_symm (a := g j) (b := g i)])
    (fun i ↦ by simp [B,neighbours]) hd h3
  let f := (rimOrder t).toEmbedding.trans g
  have fh : f 4 = h := by change g (rimOrder t 4) = h; rw [ht,gh]
  have fr : range f = activeV N A := by rw [← gr]; exact (rimOrder t).surjective.range_comp g
  have fx : pushV f (rimGraft.col 0) = A.col x := by
    funext u; by_cases hm' : u ∈ range f
    · obtain ⟨i,rfl⟩ := hm'; rw [pushV_at]; by_cases eq : i = 4
      · subst i; rw [fh]; exact hz.symm
      have hi : f i ≠ h := fh ▸ f.injective.ne eq
      have hmem : f i ∈ insert h C := hact ▸ fr ▸ mem_range_self i
      have hnz : A (f i) x ≠ 0 := hmem.resolve_left hi
      simpa [rimGraft,Matrix.col,eq] using ((by decide : ∀ a : F, a ≠ 0 → 1 = a) _ hnz)
    rw [pushV_away hm']; symm; apply not_not.mp; intro hc'; exact hm' (fr.symm ▸ hact.symm ▸ Or.inr hc')
  have hi : Function.Injective (pushV f) := fun a b eq ↦ funext fun i ↦ (pushV_at f a i).symm.trans ((congrFun eq (f i)).trans (pushV_at f b i))
  apply rimGraft_minor hK hA (pushV f) hi
  intro j; refine Fin.cases ⟨x,hx,fx.symm⟩ (fun k ↦ ?_) j
  have edge := ((hB _ _).mp (hedges k)).2
  have hcol : rimGraft.col k.succ = endCol (rimTail k) (rimHead k) := by fin_cases k <;> rfl
  rw [hcol,pushV_endCol]; exact image_mono (show N.E ⊆ M.E from sdiff_subset) edge

end TerminalDisplays

section RootedMinor

open Submodule

variable [Fintype α] {r : ℕ} {M : Matroid α} {A : Matrix (Fin r) α F}

private theorem ker_contract_rep (hA : Represents A M) (S : Set α) (hS : S ⊆ M.E)
    (L : (Fin r → F) →ₗ[F] (Fin r → F)) (hker : LinearMap.ker L = shore A S) :
    Represents (fun i j ↦ L (A.col j) i) (M.contract S) := by
  obtain ⟨I,hI⟩ := M.exists_isBasis S hS
  let W := shore A I
  have hk : LinearMap.ker L = W := hker.trans (shore_basis hA hI).symm
  let T := W.liftQ L hk.ge
  have hi : Function.Injective T := LinearMap.ker_eq_bot.mp (W.ker_liftQ_eq_bot _ hk.ge hk.le)
  intro X hX; rw [contract_quotient hA hI hX]; exact (T.linearIndepOn_iff_of_injOn hi.injOn).symm

private theorem endpoint_quotient {S : Set α} (he : ∀ j ∈ S, ∃ a b, A.col j = endCol a b) :
    ∃ (π : Fin r → Fin r) (L : (Fin r → F) →ₗ[F] (Fin r → F)), LinearMap.ker L = shore A S ∧
      (∀ u, L (atomV u) = atomV (π u)) ∧ (∀ u, endCol u (π u) ∈ shore A S) := by
  classical
  let W := shore A S; let k (a : Fin r) := W.mkQ (atomV a)
  let π (a : Fin r) := Classical.choose (show ∃ v, k v = k a from ⟨a,rfl⟩)
  have hk (a : Fin r) : k (π a) = k a := Classical.choose_spec (show ∃ v, k v = k a from ⟨a,rfl⟩)
  have hk' {u v} (h : k u = k v) : π u = π v := by unfold π; simp only [h]
  have mem (u) : endCol u (π u) ∈ W := (Submodule.Quotient.eq W).mp (hk u)
  let U := Finset.univ.filter fun i ↦ π i ≠ i
  have hout (u) : π u ∉ U := by simp [U,hk' (hk u)]
  let L := foldTips U π
  have atom (u) : L (atomV u) = atomV (π u) := by
    rw [show L = foldTips U π from rfl,foldTips_atom]; by_cases h : π u = u <;> simp [U,h]
  refine ⟨π,L,le_antisymm ?_ ?_,atom,mem⟩
  · rw [show L = foldTips U π from rfl,foldTips_ker _ _ (fun u _ ↦ hout u)]; exact span_le.mpr (by rintro _ ⟨u,_,rfl⟩; exact mem u)
  apply span_le.mpr; rintro _ ⟨j,hj,rfl⟩; obtain ⟨a,b,hab⟩ := he j hj
  have hm : endCol a b ∈ W := hab ▸ subset_span (mem_image_of_mem A.col hj)
  have hπ := hk' ((Submodule.Quotient.eq W).mpr hm : k b = k a)
  change L (A.col j) = 0; rw [hab]; change L (atomV b - atomV a) = 0; rw [map_sub,atom,atom,hπ,sub_self]

private def internalEdges (M : Matroid α) (A : Matrix (Fin r) α F) (p : Fin 3 ↪ Fin r) :=
  {j ∈ M.E | ∀ i, A (p i) j = 0}

/-- Contracting the edges that avoid three active roots gives three actual
spokes to the same hub. Rows identically zero on these edges are protected. -/
theorem rooted_spokes (hA : Represents A M) (he : Ends M A) (hc : KConnected 3 M) (hs : 4 ≤ M.E.ncard)
    (p : Fin 3 ↪ Fin r) (hp : ∀ i, p i ∈ activeV M A) :
    let S := internalEdges M A p
    ∃ (π : Fin r → Fin r) (L : (Fin r → F) →ₗ[F] (Fin r → F)) (h : Fin r), LinearMap.ker L = shore A S ∧
      (∀ u, L (atomV u) = atomV (π u)) ∧ (∀ u, (∀ j ∈ S, A u j = 0) → π u = u) ∧
      (∀ i, p i ≠ h) ∧ (∀ u, (∀ j ∈ M.E, A u j = 0) → u ≠ h) ∧
      ∀ i, ∃ e ∈ M.E \ S, L (A.col e) = endCol (p i) h := by
  classical
  intro S
  obtain ⟨π,L,hker,hatom,hmem⟩ := endpoint_quotient (S := S) (fun j hj ↦ he j hj.1)
  have fixed {u v} (hz : ∀ j ∈ S, A u j = 0) (hv : π v = u) : v = u := by
    by_contra hn; have eq := shore_zero_at hz (hmem v); rw [hv] at eq; exact end_right hn eq
  have fix {u} (hz : ∀ j ∈ S, A u j = 0) : π u = u := by
    by_contra hn; have eq := shore_zero_at hz (hmem u); rw [endCol_left (Ne.symm hn)] at eq; exact one_ne_zero eq
  have hzp (i) (j) (hj : j ∈ S) : A (p i) j = 0 := hj.2 i
  have hn := active_degree hc hs hA (hp 0); rw [← card_neighbours hA he hc hs] at hn
  have hex : ¬ neighbours M A (p 0) ⊆ range p := by
    intro h; have hne : p 0 ∉ neighbours M A (p 0) := fun hh ↦ hh.1 rfl
    have hh : neighbours M A (p 0) ⊆ range p \ {p 0} := fun a ha ↦ ⟨h ha,fun eq ↦ hne (eq ▸ ha)⟩
    have hcard := ncard_sdiff_singleton_add_one (mem_range_self (f := p) 0); rw [ncard_range_of_injective p.injective] at hcard
    have := ncard_le_ncard hh; rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hcard; omega
  obtain ⟨w,hw,hwp⟩ := not_subset.mp hex
  have hwact := neighbour_active hw
  have hne (i) : p i ≠ π w := fun eq ↦ hwp ⟨i,(fixed (hzp i) eq.symm).symm⟩
  have maps (a b) : L (endCol a b) = endCol (π a) (π b) := by change L (atomV b - atomV a) = _; rw [map_sub,hatom,hatom]; rfl
  refine ⟨π,L,π w,hker,hatom,fun _ h ↦ fix h,hne,?_,?_⟩
  · intro u hz eq; have hwu := fixed (fun j hj ↦ hz j hj.1) eq.symm
    obtain ⟨j,hj,hj'⟩ := hwact; exact hj' (hwu ▸ hz j hj)
  intro i
  let b := i+1; let d := i+2
  have hib : i ≠ b := (by decide : ∀ i : Fin 3, i ≠ i+1) i
  have hid : i ≠ d := (by decide : ∀ i : Fin 3, i ≠ i+2) i
  have hwa (j) : w ≠ p j := fun eq ↦ hwp ⟨j,eq.symm⟩
  have hpw := span_avoiding_two_vertices hA he hc (p.injective.ne hib) (p.injective.ne hid) (hwa b) (hwa d)
    (le_trans (by decide : 2 ≤ 3) (active_degree hc hs hA (hp i))) (le_trans (by decide : 2 ≤ 3) (active_degree hc hs hA hwact))
  let ℓ := (LinearMap.proj (π w)).comp L
  have hnon : ℓ (endCol (p i) w) ≠ 0 := by change L _ (π w) ≠ 0; rw [maps,fix (hzp i)]; exact end_right (hne i)
  obtain ⟨e,heE,hval⟩ : ∃ e ∈ avoiding M A (p b) (p d), ℓ (A.col e) ≠ 0 := by
    by_contra! hh; have hle : shore A (avoiding M A (p b) (p d)) ≤ LinearMap.ker ℓ := span_le.mpr (by rintro _ ⟨j,hj,rfl⟩; exact hh j hj)
    exact hnon (hle hpw)
  have heS : e ∉ S := fun hh ↦ hval (congrFun (show A.col e ∈ LinearMap.ker L from hker.symm ▸ subset_span (mem_image_of_mem A.col hh)) _)
  have hpi : A (p i) e ≠ 0 := by
    intro h; apply heS; refine ⟨heE.1,fun j ↦ ?_⟩
    rcases (by decide : ∀ i j : Fin 3, j=i ∨ j=i+1 ∨ j=i+2) i j with h'|h'|h'
    · exact h' ▸ h
    · exact h' ▸ heE.2.1
    · exact h' ▸ heE.2.2
  obtain ⟨v,hv,heq⟩ := other_end he heE.1 hpi
  have hsame : π v = π w := by by_contra hh; apply hval; change L _ (π w) = 0; rw [heq,maps,fix (hzp i)]; simp [endCol,hne i,hh]
  exact ⟨e,⟨heE.1,heS⟩,by rw [heq,maps,fix (hzp i),hsame]⟩

end RootedMinor

namespace SeriesFamily

open Submodule Matrix

variable {ι : Type} [Fintype ι] [Fintype α] {r : ℕ} {M N : Matroid α} {A : Matrix (Fin r) α F}

private def rename (G : SeriesFamily ι N A) (q : Fin 3 ≃ ι) (s : Fin 3 → Equiv.Perm Bool) : SeriesFamily (Fin 3) N A where
  tip := q.toEmbedding.trans G.tip
  foot i b := G.foot (q i) (s i b)
  edge i b := G.edge (q i) (s i b)
  foot_off i b := by rintro ⟨j,hj⟩; exact G.foot_off (q i) _ ⟨q j,hj⟩
  distinct i := by
    intro eq; have hh := (s i).injective.ne Bool.false_ne_true
    rcases h : s i false <;> rcases h' : s i true <;> simp_all [G.distinct (q i),(G.distinct (q i)).symm]
  edge_mem _ _ := G.edge_mem ..
  col _ _ := G.col ..
  star i := by change atVertex N A (G.tip (q i)) = _; rw [G.star]; exact ((s i).surjective.range_comp (G.edge (q i))).symm
  core c := by
    let d (j : ι) := s (q.symm j) (c (q.symm j)); have eq : range (fun i ↦ G.edge (q i) (s i (c i))) = range (fun j ↦ G.edge j (d j)) := by
      ext e; constructor
      · rintro ⟨i,rfl⟩; exact ⟨q i,by simp [d]⟩
      · rintro ⟨j,rfl⟩; exact ⟨q.symm j,by simp [d]⟩
    simpa only [eq] using G.core d

private theorem orient_pair {a b c d : Fin r} (h : ({a,b} : Set _) = {c,d}) :
    ∃ s : Equiv.Perm Bool, (if s false then b else a) = c ∧ (if s true then b else a) = d := by
  rcases pair_eq_pair_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨Equiv.refl _,rfl,rfl⟩
  exact ⟨Equiv.swap false true,by simp⟩

private theorem numbered_triangle {x : α} [Nonempty ι] (G : SeriesFamily ι (M.delete {x}) A)
    (hA : Represents A M) (he : Ends (M.delete {x}) A) (hx : M.IsNonloop x) (hxc : ¬ M.IsColoop x)
    (hz : ∀ i, A (G.tip i) x ≠ 0) (hn : 7 ≤ (M.delete {x}).E.ncard) (hm : MinimalNongraphic M) :
    ∃ (H : SeriesFamily (Fin 3) (M.delete {x}) A) (p : Fin 3 ↪ Fin r), (∀ t, A (H.tip t) x ≠ 0) ∧
      ∀ t, H.foot t false = p t ∧ H.foot t true = p (t+1) := by
  classical
  obtain ⟨i,j,k,hij,hik,hjk,hs,hzero⟩ := G.three_tips hA he hx hxc hz hn hm
  let a := G.foot i false; let b := G.foot i true
  obtain ⟨v,hva,hvb,hpairs⟩ := triangle_ends (G.distinct i) (G.distinct j) (G.distinct k) hzero
  let p' : Fin 3 → Fin r := ![a,b,v]; have hab : a ≠ b := G.distinct i
  change v ≠ a at hva; change v ≠ b at hvb
  let p : Fin 3 ↪ Fin r := ⟨p',by intro u w; fin_cases u <;> fin_cases w <;> simp [p',hab,hva,hvb,hab.symm,Ne.symm hva,Ne.symm hvb]⟩
  have mk (j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hs : ({i,j,k} : Set _) = univ)
      (hj : ({G.foot j false,G.foot j true} : Set _) = {b,v}) (hk : ({G.foot k false,G.foot k true} : Set _) = {a,v}) :
      ∃ (H : SeriesFamily (Fin 3) (M.delete {x}) A), (∀ t, A (H.tip t) x ≠ 0) ∧ ∀ t, H.foot t false = p t ∧ H.foot t true = p (t+1) := by
    let q' : Fin 3 → ι := ![i,j,k]; let q : Fin 3 ≃ ι := Equiv.ofBijective q' ⟨by
      intro u w; fin_cases u <;> fin_cases w <;> simp [q',hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk],by
      intro u; have hu : u ∈ ({i,j,k} : Set _) := hs.symm ▸ mem_univ u
      rcases hu with eq|eq|eq; · exact ⟨0,eq.symm⟩
      · exact ⟨1,eq.symm⟩
      exact ⟨2,eq.symm⟩⟩
    have eq (t : Fin 3) : ({G.foot (q t) false,G.foot (q t) true} : Set _) = {p t,p (t+1)} := by
      fin_cases t; · rfl
      · exact hj
      exact hk.trans (pair_comm ..)
    choose s hl hr using fun t ↦ orient_pair (eq t)
    let H := G.rename q s
    have eb (t : Fin 3) (b : Bool) : H.foot t b = if s t b then G.foot (q t) true else G.foot (q t) false := by
      change G.foot (q t) (s t b) = _; cases s t b <;> rfl
    exact ⟨H,fun t ↦ hz (q t),fun t ↦ ⟨(eb t false).trans (hl t),(eb t true).trans (hr t)⟩⟩
  obtain ⟨H,hz',hf⟩ := hpairs.elim (fun h ↦ mk k j hik hij hjk.symm (by rw [pair_comm k j]; exact hs) h.2 h.1)
    (fun h ↦ mk j k hij hik hjk hs h.1 h.2)
  exact ⟨H,p,hz',hf⟩

private theorem triangle_coset (W : Submodule F (Fin r → F)) (p : Fin 3 ↪ Fin r) (z : Fin r → F)
    (hp : ∀ i, endCol (p i) (p (i+1)) ∈ W) (hw : ∀ w ∈ W, (supportV (z+w)).ncard ≤ 2) : z ∈ W := by
  let a := p 0; let b := p 1; let c := p 2
  have hab : a ≠ b := p.injective.ne (by decide : (0:Fin 3) ≠ 1)
  have hac : a ≠ c := p.injective.ne (by decide : (0:Fin 3) ≠ 2)
  have hbc : b ≠ c := p.injective.ne (by decide : (1:Fin 3) ≠ 2)
  have h0 : endCol a b ∈ W := hp 0; have h1 : endCol b c ∈ W := hp 1
  have h2 : endCol a c ∈ W := ends_symm c a ▸ (hp 2 : endCol c a ∈ W)
  let w := (1-z a) • endCol a c + (1-z b) • endCol b c
  have hm : w ∈ W := W.add_mem (W.smul_mem _ h2) (W.smul_mem _ h1)
  have evalA : (z+w) a = 1 := by simp [w,endCol,hac.symm,hab.symm]
  have evalB : (z+w) b = 1 := by simp [w,endCol,hbc.symm,hab]
  have sub : ({a,b} : Set _) ⊆ supportV (z+w) := pair_subset (show (z+w) a ≠ 0 by rw [evalA]; exact one_ne_zero) (show (z+w) b ≠ 0 by rw [evalB]; exact one_ne_zero)
  have eq := eq_of_subset_of_ncard_le sub ((ncard_pair hab).symm ▸ hw w hm)
  have heq : z+w = endCol a b := by
    funext u; by_cases ha : u = a
    · subst u; rw [evalA,endCol_left hab]
    by_cases hb : u = b
    · subst u; rw [evalB,ends_symm a b,endCol_left hab.symm]
    have hz : (z+w) u = 0 := not_not.mp (fun hn ↦ (show u ∉ ({a,b} : Set _) by simp [ha,hb]) (eq.symm ▸ (hn : u ∈ supportV (z+w))))
    rw [hz]; simp [endCol,Ne.symm ha,Ne.symm hb]
  simpa only [add_sub_cancel_right] using W.sub_mem (heq.symm ▸ h0 : z+w ∈ W) hm

private theorem normal_shear {x : α} (G : SeriesFamily (Fin 3) (M.delete {x}) A) (p : Fin 3 ↪ Fin r)
    (hf : ∀ i, G.foot i false = p i ∧ G.foot i true = p (i+1)) (hA : Represents A M) (he : Ends (M.delete {x}) A)
    (hx : x ∈ M.E) (hxc : ¬ M.IsColoop x) (hz : ∀ i, A (G.tip i) x ≠ 0) (hn : 7 ≤ (M.delete {x}).E.ncard)
    (hm : MinimalNongraphic M) : ∃ d : Fin 3 → F, G.shear d (A.col x) = ∑ i, endCol (G.tip i) (p i) := by
  classical
  let W := span F (range G.direction); let z := A.col x; let y := G.projection (fun _ ↦ false) z
  have hW : y ∈ W := triangle_coset W p y (fun i ↦ by
    rw [← (hf i).1,← (hf i).2]; exact subset_span (mem_range_self (f := G.direction) i)) (fun w hw ↦ by
      obtain ⟨c,hc⟩ := G.projection_coset (z := z) hz hw; change G.projection c z = y + w at hc; rw [← hc]
      apply G.projected_weight c hA he hx hxc (by have hs := G.core_size c; simp only [Fintype.card_fin] at hs; omega) (hm.2 _ ?_)
      refine Matroid.isStrictMinor_iff_isMinor_ne.mpr ⟨⟨G.removed c,∅,by simp⟩,fun eq ↦ ?_⟩
      exact (show G.edge 0 (c 0) ∉ (M.contract (G.removed c)).E from fun h ↦ h.2 ⟨0,rfl⟩) (eq.symm ▸ (G.edge_mem 0 (c 0)).1))
  have hneg := W.neg_mem hW; change -y ∈ span F (range G.direction) at hneg
  rw [Submodule.mem_span_range_iff_exists_fun] at hneg; obtain ⟨d,hd⟩ := hneg
  have one (i) : A (G.tip i) x = 1 := (by decide : ∀ a : F, a ≠ 0 → a = 1) _ (hz i)
  refine ⟨d,?_⟩; rw [shear_apply]; simp only [col_apply,one,one_smul,hd]; change z + -G.projection (fun _ ↦ false) z = _
  rw [projection_apply,neg_sub,add_sub_cancel]; simp only [z,col_apply,one,one_smul,fun i ↦ (hf i).1]

private theorem shear_edge (G : SeriesFamily (Fin 3) N A) (d : Fin 3 → F) (i : Fin 3) (b : Bool) :
    G.shear d (A.col (G.edge i b)) = endCol (G.tip i) (G.foot i (if d i = 0 then b else !b)) := by
  classical
  rw [G.col,shear_apply,Finset.sum_eq_single i]
  · rw [endCol_left (G.off i i b).symm,one_smul]; by_cases h : d i = 0
    · simp [h]
    rw [if_neg h,show d i = 1 from (by decide : ∀ a : F, a ≠ 0 → a = 1) _ h,one_smul]; ext j
    cases b <;> first | exact (by decide : ∀ a b c : F, (b-a)+(c-b)=c-a) _ _ _ | exact (by decide : ∀ a b c : F, (c-a)+(c-b)=b-a) _ _ _
  · intro j _ hj; simp [endCol,G.off i j b,G.tip.injective.ne (Ne.symm hj)]
  · simp

private theorem project_edge (G : SeriesFamily (Fin 3) N A) (i : Fin 3) (b : Bool) :
    G.projection (fun _ ↦ false) (A.col (G.edge i b)) = endCol (G.foot i false) (G.foot i b) := by
  rw [G.col,projection,foldTips_endCol]; simp [Finset.mem_map,destinations,G.tip.injective.extend_apply,fun j ↦ (G.off i j b).symm]

private theorem subdiv_display (hA : Represents A M) {K : Matroid (Fin 10)} (hK : IsCycleMatroid k5 K)
    (t p : Fin 3 ↪ Fin r) (h : Fin r) (htp : ∀ i j, t i ≠ p j) (hth : ∀ i, t i ≠ h) (hph : ∀ i, p i ≠ h)
    (h0 : (∑ i, endCol (t i) (p i)) ∈ A.col '' M.E) (hs : ∀ i, endCol (p i) h ∈ A.col '' M.E)
    (hr : ∀ i, endCol (t i) (p i) ∈ A.col '' M.E ∧ endCol (t i) (p (i+1)) ∈ A.col '' M.E) : HasMinorCopy M K.dual := by
  classical
  let f' : Fin 7 → Fin r := ![t 0,t 2,t 1,p 0,p 1,p 2,h]
  let f : Fin 7 ↪ Fin r := ⟨f',by intro i j; fin_cases i <;> fin_cases j <;> simp [f',htp,hth,hph,fun i j ↦ (htp i j).symm,fun i ↦ (hth i).symm,fun i ↦ (hph i).symm]⟩
  have hi : Function.Injective (pushV f) := fun a b eq ↦ funext fun i ↦ (pushV_at f a i).symm.trans ((congrFun eq (f i)).trans (pushV_at f b i))
  apply subdivGraft_minor hK hA (pushV f) hi
  have z : subdivGraft.col 0 = ∑ i : Fin 3, endCol (![0,2,1] i) (![3,4,5] i) := by decide
  have hz : pushV f (subdivGraft.col 0) = ∑ i, endCol (t i) (p i) := by rw [z,map_sum]; apply Finset.sum_congr rfl; intro i _; rw [pushV_endCol]; fin_cases i <;> rfl
  intro j; refine Fin.cases (hz.symm ▸ h0) (fun k ↦ ?_) j
  let a : Fin 9 → Fin 7 := ![0,1,2,0,1,2,3,4,5]; let b : Fin 9 → Fin 7 := ![4,3,5,3,5,4,6,6,6]
  have col : subdivGraft.col k.succ = endCol (a k) (b k) := by fin_cases k <;> rfl
  rw [col,pushV_endCol]; fin_cases k
  · exact (hr 0).2
  · exact (hr 2).2
  · exact (hr 1).2
  · exact (hr 0).1
  · exact (hr 2).1
  · exact (hr 1).1
  · exact hs 0
  · exact hs 1
  · exact hs 2

private theorem numbered_minor {x : α} (G : SeriesFamily (Fin 3) (M.delete {x}) A) (p : Fin 3 ↪ Fin r)
    (hf : ∀ i, G.foot i false = p i ∧ G.foot i true = p (i+1)) (hA : Represents A M) (he : Ends (M.delete {x}) A)
    (hx : x ∈ M.E) (hxc : ¬ M.IsColoop x) (hz : ∀ i, A (G.tip i) x ≠ 0) (hn : 7 ≤ (M.delete {x}).E.ncard)
    (hm : MinimalNongraphic M) {K : Matroid (Fin 10)} (hK : IsCycleMatroid k5 K) : HasMinorCopy M K.dual := by
  classical
  let N := M.delete {x}; let c : Fin 3 → Bool := fun _ ↦ false
  let H := N.contract (G.removed c); let B : Matrix (Fin r) α F := fun i j ↦ G.projection c (A.col j) i
  have hc : KConnected 3 H := (G.core c).2
  have hs : 4 ≤ H.E.ncard := by have h := G.core_size c; change H.E.ncard + Fintype.card (Fin 3) = N.E.ncard ∧ _ at h; simp only [Fintype.card_fin] at h; change 7 ≤ N.E.ncard at hn; omega
  have hB : Represents B H := G.project_rep_of_indep c (represents_delete hA {x}) (G.core c).1
  have heB : Ends H B := by
    intro j hj; obtain ⟨a,b,eq⟩ := he j hj.1
    exact ⟨_,_,(congrArg (G.projection c) eq).trans (foldTips_endCol ..)⟩
  have edgeH (i : Fin 3) : G.edge i true ∈ H.E := by refine ⟨G.edge_mem ..,?_⟩; rintro ⟨j,hh⟩; exact Bool.false_ne_true (G.edge_eq hh).2
  have edgeB (i : Fin 3) (b) : B.col (G.edge i b) = endCol (p i) (G.foot i b) := (G.project_edge i b).trans (by rw [(hf i).1])
  have hstep (i : Fin 3) : p i ≠ p (i+1) := p.injective.ne ((by decide : ∀ k : Fin 3, k ≠ k+1) i)
  have hp (i : Fin 3) : p i ∈ activeV H B := ⟨G.edge i true,edgeH i,by change B.col (G.edge i true) (p i) ≠ 0; rw [edgeB,(hf i).2,endCol_left (hstep i)]; exact one_ne_zero⟩
  let S := internalEdges H B p
  obtain ⟨π,L,h,hker,hat,fix,hph,haway,spoke⟩ := rooted_spokes hB heB hc hs p hp
  have fp (i) : π (p i) = p i := fix _ (fun j hj ↦ hj.2 i)
  have ft (i) : π (G.tip i) = G.tip i := fix _ (fun j _ ↦ G.proj_tip c _ i)
  have lt (a b) : L (endCol a b) = endCol (π a) (π b) := by change L (atomV b - atomV a) = _; rw [map_sub,hat,hat]; rfl
  have nth (i) : G.tip i ≠ h := haway _ (fun j _ ↦ G.proj_tip c _ i)
  have ntp (i j) : G.tip i ≠ p j := (hf j).1 ▸ (G.off j i false).symm
  have ffoot (i b) : π (G.foot i b) = G.foot i b := by cases b <;> simp only [(hf i).1,(hf i).2,fp]
  have footAway (i b) : G.foot i b ≠ h := by
    cases b
    · exact (hf i).1.symm ▸ hph i
    · exact (hf i).2.symm ▸ hph (i+1)
  have notS (i b) : G.edge i b ∉ S := by
    intro hh; cases b
    · exact hh.1.2 ⟨i,rfl⟩
    have eq := hh.2 i; change B.col (G.edge i true) (p i) = 0 at eq; rw [edgeB,(hf i).2,endCol_left (hstep i)] at eq; exact one_ne_zero eq
  obtain ⟨d,hnorm⟩ := G.normal_shear p hf hA he hx hxc hz hn hm
  let D : Matrix (Fin r) α F := fun i j ↦ G.shear d (A.col j) i
  have hD : Represents D M := fun X hX ↦ (hA X hX).trans ((G.shear d).linearIndepOn_iff_of_injOn (G.shear_inj d).injOn).symm
  have ordinary (j) (hj : j ∈ H.E) (hj' : ∀ i b, j ≠ G.edge i b) : D.col j = B.col j := by
    have zero (i) : A (G.tip i) j = 0 := by
      by_contra h; obtain ⟨b,hb⟩ := (G.star i) ▸ (show j ∈ atVertex N A (G.tip i) from ⟨hj.1,h⟩); exact hj' i b hb.symm
    change G.shear d (A.col j) = G.projection c (A.col j); simp [shear_apply,projection_apply,col_apply,zero]
  have heq : D.col '' S = B.col '' S := image_congr (fun j hj ↦ ordinary j hj.1 (fun i b eq ↦ notS i b (eq ▸ hj)))
  let Q := M.contract S; let E : Matrix (Fin r) α F := fun i j ↦ L (D.col j) i
  have hE : Represents E Q := ker_contract_rep hD S (fun j hj ↦ hj.1.1.1) L (by change L.ker = span F (D.col '' S); rw [heq]; exact hker)
  have h0 : (∑ i, endCol (G.tip i) (p i)) ∈ E.col '' Q.E := by
    refine ⟨x,⟨hx,fun hh ↦ hh.1.1.2 rfl⟩,?_⟩; change L (G.shear d (A.col x)) = _; rw [hnorm,map_sum]; simp only [lt,ft,fp]
  have hsp (i) : endCol (p i) h ∈ E.col '' Q.E := by
    obtain ⟨j,hj,eq⟩ := spoke i
    have ho (k b) : j ≠ G.edge k b := by
      rintro rfl; rw [edgeB,lt,fp,ffoot] at eq; have v := congrFun eq h; simp [endCol,hph,footAway] at v
    refine ⟨j,⟨hj.1.1.1,hj.2⟩,?_⟩; change L (D.col j) = _; rw [ordinary j hj.1 ho]; exact eq
  have hrim (i b) : endCol (G.tip i) (G.foot i b) ∈ E.col '' Q.E := by
    let b' := if d i = 0 then b else !b
    refine ⟨G.edge i b',⟨(G.edge_mem i b').1,notS i b'⟩,?_⟩
    change L (G.shear d (A.col _)) = _; rw [G.shear_edge,lt,ft,ffoot]; by_cases h : d i = 0 <;> simp [b',h]
  obtain ⟨l,hl⟩ := subdiv_display hE hK G.tip p h ntp nth hph h0 hsp (fun i ↦ ⟨(hf i).1 ▸ hrim i false,(hf i).2 ▸ hrim i true⟩)
  exact ⟨l,hl.trans (show Q.IsMinor M from ⟨S,∅,by simp [Q]⟩)⟩

end SeriesFamily

theorem statement_of_minimal_obstructions
    (classify : ∀ (K₅ : Matroid (Fin 10)) (K₃₃ : Matroid (Fin 9)),
      IsCycleMatroid k5 K₅ → IsCycleMatroid k33 K₃₃ →
      ∀ (α : Type) [Fintype α] (N : Matroid α), Regular N → MinimalNongraphic N →
        HasMinorCopy N K₅.dual ∨ HasMinorCopy N K₃₃.dual) : Statement := by
  refine ⟨fun _ _ ↦ existsUnique_cycleMatroid, planarDuality,
    fun _ _ ↦ planar_iff_graphic_cographic, ?_⟩
  intro K₅ K₃₃ h₅ h₃₃ α _ M hr
  refine criteria_of_graphic_test (fun β _ L hreg ↦ ⟨fun h ↦ h.excludes_bonds h₅ h₃₃, ?_⟩)
    M hr (planar_iff_graphic_cographic M)
  rintro ⟨hK, hB⟩
  by_contra hn
  obtain ⟨N, hN, hmin⟩ := exists_minimalNongraphic_minor L hn
  rcases classify K₅ K₃₃ h₅ h₃₃ β N (regular_minor hreg hN) hmin with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact hK ⟨f, hf.trans hN⟩
  · exact hB ⟨f, hf.trans hN⟩

theorem main : Statement := by
  apply statement_of_minimal_obstructions
  intro K₅ K₃₃ h₅ h₃₃ α _ M hr hm
  obtain ⟨x,r,A,hx,hxc,hA,he,hcut,_,hbig,_⟩ := hm.exists_reduced_graft hr
  have hmin := hm.rank_corank hr; have hn : 4 ≤ M.E.ncard := by omega
  have hsz := ncard_sdiff_singleton_add_one hx.mem_ground
  obtain ⟨s,B,hB⟩ := binary_dual (show Binary (M.delete {x}) from ⟨r,A,represents_delete hA {x}⟩)
  obtain ⟨J,G,hz⟩ := seriesFamily_exists hA hB (hm.threeConnected (regular_binary hr)) hn hx.mem_ground he hcut
  letI := Fintype.ofFinite J
  cases isEmpty_or_nonempty J with
  | inl hi =>
    have hc := (G.core (fun _ ↦ false)).2; rw [Set.range_eq_empty,Matroid.contract_empty] at hc
    exact Or.inr (hm.rim_minor hr hx.mem_ground hc hA he hbig h₃₃)
  | inr hi =>
    have h7 : 7 ≤ (M.delete {x}).E.ncard := by change 7 ≤ (M.E \ {x}).ncard; omega
    obtain ⟨H,p,hz',hf⟩ := G.numbered_triangle hA he hx hxc hz h7 hm
    exact Or.inl (H.numbered_minor p hf hA he hx.mem_ground hxc hz' h7 hm h₅)

end GroupOptimization.GraphicMatroids
