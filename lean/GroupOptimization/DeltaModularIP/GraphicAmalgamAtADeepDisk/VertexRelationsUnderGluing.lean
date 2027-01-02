import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.Definitions
import GroupOptimization.DeltaModularIP.GraphicReadouts
import GroupOptimization.DeltaModularIP.Shared.Exterior.Observe

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

variable {Γ : Multigraph V E}

variable {k : ℕ}

open UniqueMinor renaming pathWidth → pw

/-! ## Statements in Appendix D.24 -/

open Shared

private theorem vertexRelationsUnderGluing_aux_edges (Γ : Multigraph V F)
    (p : Θ → V) (a : Bits V) :
    PairRepair.edgeRead Γ.left Γ.right p Set.univ a =
      Sum.elim (Γ.gradient a) (a ∘ p) := by
  funext i
  cases i with
  | inl e =>
    simp [PairRepair.edgeRead]
    rfl
  | inr i => rfl

private theorem vertexRelationsUnderGluing_aux_series (S : System E Θ)
    (Γ : Multigraph V F) (θ : Θ ↪ V) (θ₁ : Θ₁ ↪ V) :
    adjoin S Γ θ θ₁ = Transport.series S
      (PairRepair.edgeSide Γ.left Γ.right (Sum.elim θ θ₁) Set.univ) := by
  apply le_antisymm
  · rintro _ ⟨⟨w, a⟩, hw, rfl⟩
    apply (Transport.seriesSpec _ _ w (Γ.gradient a) (a ∘ θ₁)).mpr
    refine ⟨a ∘ θ, hw, a, ?_⟩
    rw [vertexRelationsUnderGluing_aux_edges]
    funext i
    rcases i with e | i | i <;> rfl
  intro z hz
  obtain ⟨w, x, u, rfl⟩ : ∃ (w : Bits E) (x : Bits F) (u : Bits Θ₁),
      z = Sum.elim (Sum.elim w x) u := by
    refine ⟨fun i ↦ z (.inl (.inl i)), fun i ↦ z (.inl (.inr i)), fun i ↦ z (.inr i), ?_⟩
    funext i
    rcases i with (i | i) | i <;> rfl
  obtain ⟨y, hy, a, ha⟩ := (Transport.seriesSpec ..).mp hz
  rw [vertexRelationsUnderGluing_aux_edges] at ha
  have he : a ∘ θ = y := funext fun i ↦ congrFun ha (.inr (.inl i))
  rw [← he] at hy
  refine ⟨(w, a), hy, ?_⟩
  funext i
  rcases i with (i | i) | i
  · rfl
  · exact congrFun ha (.inl i)
  exact congrFun ha (.inr (.inr i))

private theorem vertexRelationsUnderGluing_aux_inc [Fintype V] [Fintype F]
    [Fintype Θ] [Fintype Θ₁] (Γ : Multigraph V F) (θ : Θ ↪ V) (θ₁ : Θ₁ ↪ V)
    (x : Bits F) (v : Bits Θ) (u : Bits Θ₁) :
    Sum.elim x (Sum.elim v u) ∈
        Binary.dual (PairRepair.edgeSide Γ.left Γ.right (Sum.elim θ θ₁) Set.univ) ↔
      inc Γ x + push θ v + push θ₁ u = 0 := by
  have calcDot (a : Bits V) :
      PairRepair.edgeRead Γ.left Γ.right (Sum.elim θ θ₁) Set.univ a ⬝ᵥ
        Sum.elim x (Sum.elim v u) = (inc Γ x + push θ v + push θ₁ u) ⬝ᵥ a := by
    rw [vertexRelationsUnderGluing_aux_edges, dotProduct_comm, add_dotProduct, add_dotProduct,
      show push θ v ⬝ᵥ a = v ⬝ᵥ (a ∘ θ) from Exterior.pushDot θ v a,
      show push θ₁ u ⬝ᵥ a = u ⬝ᵥ (a ∘ θ₁) from Exterior.pushDot θ₁ u a,
      inc, ← dotProduct_mulVec, LinearMap.toMatrix'_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]
    rfl
  rw [Binary.mem_dual, ← dotProduct_eq_zero_iff]
  constructor
  · exact fun h a ↦ (calcDot a).symm.trans (h _ ⟨a, rfl⟩)
  rintro h _ ⟨a, rfl⟩
  exact (calcDot a).trans (h a)

private theorem vertexRelationsUnderGluing_aux_identify [Fintype E] [Fintype Θ]
    [Fintype Θ₁] (S : System E Θ) (p : Θ → Θ₁) (b : ℕ) :
    (∀ y u, Sum.elim y u ∈ Sᵥ (identify S p) ↔
      ∃ v, Sum.elim y v ∈ Sᵥ S ∧ u = push p v) ∧
    (AdmitsError (Sᵥ S) b → AdmitsError (Sᵥ (identify S p)) b) := by
  have eq : identify S p = Exterior.restrictTo p S := by
    unfold identify Exterior.restrictTo
    congr 1
    ext x i
    cases i <;> rfl
  rw [eq]
  constructor
  · intro y u
    rw [Sᵥ, dual_eq, Exterior.pushDual]
    constructor
    · rintro ⟨z, hz, he⟩
      have hy : y = Relations.phys E Θ z := funext fun i ↦ (congrFun he (.inl i)).symm
      refine ⟨Relations.marks E Θ z, ?_, funext fun i ↦ (congrFun he (.inr i)).symm⟩
      rw [hy, exteriorSystems_aux_split]
      exact hz
    rintro ⟨v, hv, rfl⟩
    refine ⟨_, hv, ?_⟩
    funext i
    cases i <;> rfl
  rw [exteriorSystems_aux_error, exteriorSystems_aux_error]
  exact Exterior.restrictVertex p S b

private theorem vertexRelationsUnderGluing_aux_pin [Fintype E] [Fintype Θ]
    (S : System E Θ) (I : Set E) [Fintype I] (b : ℕ) :
    Sᵥ (pinTo S I) = projectTo (Sᵥ S) I ∧ Sᵥ (projectTo S I) = pinTo (Sᵥ S) I ∧
      (AdmitsError (Sᵥ S) b →
        AdmitsError (Sᵥ (pinTo S I)) b ∧ AdmitsError (Sᵥ (projectTo S I)) b) := by
  let p := Subtype.val (p := fun i ↦ i ∈ I)
  have he (T : System E Θ) : pinTo T I = Transport.contract p T := by
    rw [pinTo, exteriorSystems_aux_pins, Transport.contract, show range p = I from
      Subtype.range_coe]
    rfl
  have hd := Transport.minorDual p S Subtype.val_injective
  rw [he, he]
  refine ⟨hd.2, hd.1, ?_⟩
  rw [exteriorSystems_aux_error, exteriorSystems_aux_error, exteriorSystems_aux_error]
  intro h
  exact ((Transport.minorBounds p S (LinearMap.id : Bits Θ →ₗ[ZMod 2] Bits Θ) b
    Subtype.val_injective).1 h).symm

private theorem vertexRelationsUnderGluing_aux_join [Fintype E] [Fintype Θ] [Fintype F]
    [Fintype V] (S : System E Θ) (Γ : Multigraph V F) (θ : Θ ↪ V) (b : ℕ)
    (err : AdmitsError (Sᵥ S) b) :
    ∃ W, GraphicAmalgam W (range (Sum.inl : E → E ⊕ F)) ∧
      dist (dual (glued S Γ θ)) W ≤ b := by
  let X := range (Sum.inr : F → E ⊕ F)
  let L := range (Sum.inl : E → E ⊕ F)
  have parts : Xᶜ = L := by
    ext i
    cases i <;> simp [X, L]
  let pad : Bits (E ⊕ Θ) →ₗ[ZMod 2] Bits ((E ⊕ F) ⊕ Θ) :=
    together (together (Relations.phys E Θ) 0) (Relations.marks E Θ)
  let R := S.map pad
  have supportR : Pair.Supported (PairRepair.domain R) Xᶜ := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i hi ⟨j, rfl⟩
    exact hi rfl
  have adj (u z : Bits (E ⊕ Θ)) : pad u ⬝ᵥ pad z = u ⬝ᵥ z := by
    simp [dotProduct, Fintype.sum_sum_type, pad, together]
    rfl
  have coeff : PairRepair.coeff R Xᶜ = (Binary.dual S).map pad := by
    ext z
    rw [PairRepair.coeff, compl_compl, PairRepair.mem_cut, Binary.mem_dual]
    constructor
    · rintro ⟨hz, off⟩
      let y : Bits (E ⊕ Θ) := Sum.elim (fun i ↦ z (.inl (.inl i))) (fun i ↦ z (.inr i))
      have eq : pad y = z := by
        funext i
        rcases i with (i | j) | i
        · rfl
        · exact (off _ ⟨_, ⟨j, rfl⟩, rfl⟩).symm
        rfl
      refine ⟨y, Binary.mem_dual.mpr fun x hx ↦ ?_, eq⟩
      rw [← adj, eq]
      exact hz _ ⟨x, hx, rfl⟩
    rintro ⟨y, hy, rfl⟩
    constructor
    · rintro _ ⟨x, hx, rfl⟩
      exact (adj x y).trans (Binary.mem_dual.mp hy x hx)
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rfl
  have near : PairRepair.repair (PairRepair.coeff R Xᶜ) b := by
    rw [coeff]
    obtain ⟨T, he, hg, hd⟩ := (exteriorSystems_aux_error _ _).mp err
    refine ⟨T.map pad, ?_, ?_, (Binary.distance_map_le _ _ pad).trans hd⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact he z hz
    intro D
    have eq : Relations.attainable (T.map pad) D = Relations.attainable T (Sum.inl ⁻¹' D) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨⟨x, hx, rfl⟩, off⟩ := PairRepair.mem_cut.mp hz
        refine ⟨x, PairRepair.mem_cut.mpr ⟨hx, ?_⟩, rfl⟩
        rintro _ ⟨i, hi, rfl⟩
        exact off _ ⟨.inl i, hi, rfl⟩
      rintro ⟨x, hx, rfl⟩
      obtain ⟨ht, off⟩ := PairRepair.mem_cut.mp hx
      refine ⟨_, PairRepair.mem_cut.mpr ⟨⟨x, ht, rfl⟩, ?_⟩, rfl⟩
      rintro _ ⟨i | i, hi, rfl⟩
      · exact off _ ⟨i, hi, rfl⟩
      rfl
    rw [eq]
    exact hg _
  let l := Sum.elim (fun _ : E ↦ (none : Option V)) (some ∘ Γ.left)
  let r := Sum.elim (fun _ : E ↦ (none : Option V)) (some ∘ Γ.right)
  let p := some ∘ θ
  have eg (a : Bits (Option V)) : PairRepair.edgeRead l r p X a =
      Sum.elim (Sum.elim (0 : Bits E) (Γ.gradient (a ∘ some))) (a ∘ p) := by
    funext i
    rcases i with (i | i) | i
    · simp [PairRepair.edgeRead, X]
    · simp [PairRepair.edgeRead, X]
      rfl
    rfl
  have eq : PairRepair.matching (PairRepair.edgeSide l r p X) R = glued S Γ θ := by
    ext z
    rw [PairRepair.matchSpec]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨x, hx, rfl⟩, ha, rfl⟩
      rw [eg] at ha ⊢
      refine ⟨(Relations.phys E Θ x, a ∘ some), ?_, ?_⟩
      · change Sum.elim (Relations.phys E Θ x) (a ∘ p) ∈ S
        change a ∘ p = Relations.marks E Θ x at ha
        rwa [ha, exteriorSystems_aux_split]
      funext i
      cases i with
      | inl i => exact (zero_add _).symm
      | inr i => exact (add_zero _).symm
    rintro ⟨⟨w, a⟩, hw, rfl⟩
    let a' : Bits (Option V) := fun v ↦ v.elim 0 a
    refine ⟨_, ⟨a', rfl⟩, _, ⟨Sum.elim w (a ∘ θ), hw, rfl⟩, ?_, ?_⟩
    · rw [eg]
      rfl
    rw [eg]
    funext i
    cases i with
    | inl i => exact (zero_add _).symm
    | inr i => exact (add_zero _).symm
  obtain ⟨W, ⟨J, fj, A, B, f, g, ha, hb, hf, hg, glue⟩, cost⟩ :=
    PairRepair.vertexJoin l r p X R b supportR near
  rw [eq] at cost
  refine ⟨W, (graphicAmalgam_iff _ _).mpr ?_, cost⟩
  rw [show range (Sum.inl : E → E ⊕ F) = Xᶜ from parts.symm]
  unfold Pair.Join
  rw [compl_compl]
  refine ⟨J, fj, B, A, g, f, hb, ha, hg, hf, fun z ↦ ?_⟩
  rw [glue]
  constructor <;> rintro ⟨x, hx, y, hy, rfl, h⟩ <;>
    exact ⟨y, hy, x, hx, add_comm _ _, h.symm⟩

/-- Lemma D.52 (Vertex relations under gluing). Adjoining a graph imposes the
vertex parity equations. Identification sums outputs, and pins and projections
are interchanged. Each operation preserves the error bound, which also bounds
the distance of the dual glued space to a graphic amalgam. -/
theorem vertexRelationsUnderGluing [Fintype E] [Fintype Θ] (S : System E Θ) (b : ℕ) :
    (∀ {V F Θ₁ : Type} [Fintype V] [Fintype F] [Fintype Θ₁]
        (Γ : Multigraph V F) (θ : Θ ↪ V) (θ₁ : Θ₁ ↪ V),
      let S' := adjoin S Γ θ θ₁
      (∀ y x v', Sum.elim (Sum.elim y x) v' ∈ Sᵥ S' ↔
        ∃ v, Sum.elim y v ∈ Sᵥ S ∧ inc Γ x + push θ v + push θ₁ v' = 0) ∧
      (AdmitsError (Sᵥ S) b → AdmitsError (Sᵥ S') b)) ∧
    (∀ (u₁ u₂ : Θ), u₁ ≠ u₂ → ∀ {Θ₁ : Type} [Fintype Θ₁] (p : Θ → Θ₁),
      Identifies p u₁ u₂ →
      let S'' := identify S p
      (∀ y v'', Sum.elim y v'' ∈ Sᵥ S'' ↔ ∃ v, Sum.elim y v ∈ Sᵥ S ∧ v'' = push p v) ∧
      (AdmitsError (Sᵥ S) b → AdmitsError (Sᵥ S'') b)) ∧
    (∀ q : E,
      let I := ({q} : Set E)ᶜ
      Sᵥ (pinTo S I) = projectTo (Sᵥ S) I ∧ Sᵥ (projectTo S I) = pinTo (Sᵥ S) I ∧
      (AdmitsError (Sᵥ S) b →
        AdmitsError (Sᵥ (pinTo S I)) b ∧ AdmitsError (Sᵥ (projectTo S I)) b)) ∧
    (∀ {V F : Type} [Fintype V] [Fintype F] (Γin : Multigraph V F) (θ : Θ ↪ V),
      AdmitsError (Sᵥ S) b → ∃ W, GraphicAmalgam W (range (Sum.inl : E → E ⊕ F)) ∧
        dist (dual (glued S Γin θ)) W ≤ b) := by
  refine ⟨?_, ?_, fun q ↦ vertexRelationsUnderGluing_aux_pin S ({q} : Set E)ᶜ b, ?_⟩
  · intro V F Θ₁ _ _ _ Γ θ θ₁
    dsimp only
    rw [vertexRelationsUnderGluing_aux_series]
    constructor
    · intro y x u
      rw [Sᵥ, dual_eq, Transport.dualSeries, Transport.seriesSpec]
      simp_rw [vertexRelationsUnderGluing_aux_inc]
      rfl
    rw [exteriorSystems_aux_error, exteriorSystems_aux_error]
    exact Transport.edgeTransfer S Γ.left Γ.right (Sum.elim θ θ₁) b
  · intro _ _ _ Θ₁ _ p _
    exact vertexRelationsUnderGluing_aux_identify S p b
  intro V F _ _ Γ θ
  exact vertexRelationsUnderGluing_aux_join S Γ θ b

end GroupOptimization.DeltaModularIP.DiskAmalgam
end
