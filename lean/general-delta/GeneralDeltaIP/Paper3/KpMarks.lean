import GeneralDeltaIP.Paper3.KpArrange
import GeneralDeltaIP.CellGraph.Results

/-! # Ordinary marks of quotient words and localization at an enclosure -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

variable {m n b d s : ℕ} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I₀ P : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {j₀ : F → E} {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}

/-- A quotient word is active in a cell if the private equations there do
not vanish on its restriction. -/
def busy (X : Space E) (t : E → E) (w : Bits E) : Set E :=
  {i | (t ⁻¹' {i}).indicator w ∉ X}

def quiet (X : Space E) (t : E → E) (w : Bits E) :=
  (t ⁻¹' busy X t w)ᶜ.indicator w

def locations (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (R : Set M) (w : Bits E) :=
  (support (f (quiet X t w)) ∩ R) ∪ ⋃ i ∈ busy X t w, sees X t f R i

theorem quiet_mem (w : Bits E) : quiet X t w ∈ X := by
  rw [← Pair.CellGraph.splitCells t (quiet X t w)]
  apply X.sum_mem
  intro i _
  by_cases hi : i ∈ busy X t w
  · have eq : (t ⁻¹' {i}).indicator (quiet X t w) = 0 := by
      funext e
      by_cases h : t e = i <;> simp [h,quiet,hi]
    rw [eq]
    exact X.zero_mem
  have eq : (t ⁻¹' {i}).indicator (quiet X t w) = (t ⁻¹' {i}).indicator w := by
    funext e
    by_cases h : t e = i <;> simp [h,quiet,hi]
  rw [eq]
  exact not_not.mp hi

omit [Fintype E] [Fintype M] in
theorem loc_support (w : Bits E) : locations X t f R w ⊆ R := by
  rintro v (h|h)
  · exact h.2
  obtain ⟨_,_,h⟩ := Set.mem_iUnion₂.mp h
  exact h.2

theorem loc_single (vis : Visible X t f g R Y)
    (inside : ∀ i ∈ I, sees X t f R i ⊆ D)
    (closed : ∀ i, sees X t f R i ⊆ D → i ∈ I)
    (w : Bits E) (sub : locations X t f R w ⊆ D) :
    (t ⁻¹' I)ᶜ.indicator w ∈ X ∧ support (f ((t ⁻¹' I)ᶜ.indicator w)) ⊆ Y ∪ D := by
  have all : busy X t w ⊆ I := by
    intro i hi
    exact closed i (fun _ h ↦ sub (.inr (Set.mem_iUnion₂.mpr ⟨i,hi,h⟩)))
  let z := quiet X t w
  have mem : z ∈ X := quiet_mem _
  have val : (t ⁻¹' I)ᶜ.indicator w = z - (t ⁻¹' I).indicator z := by
    ext e
    by_cases hi : t e ∈ I
    · simp [hi]
    have off := mt (@all (t e)) hi
    simp [hi,off,z,quiet]
  rw [val]
  have insideMem := vis.pieces.1 I _ mem
  refine ⟨X.sub_mem mem insideMem,?_⟩
  rw [map_sub]
  intro v hv
  by_cases hit : f z v ≠ 0
  · exact (vis.live _ mem hit).elim (fun h ↦ .inr (sub (.inl ⟨hit,h⟩))) Or.inl
  have nz : f ((t ⁻¹' I).indicator z) v ≠ 0 :=
    fun h ↦ hv (sub_eq_zero.mpr ((not_ne_iff.mp hit).trans h.symm))
  rcases vis.live _ insideMem nz with h|h
  · obtain ⟨e,he,b⟩ := vis.pieces.1.boundary_witness insideMem nz
    exact .inr (inside _ (show e ∈ t ⁻¹' I from Set.support_indicator_subset he) ⟨b,h⟩)
  exact .inl h

theorem loc_span (vis : Visible X t f g R Y)
    (inside : ∀ i ∈ I, sees X t f R i ⊆ D)
    (closed : ∀ i, sees X t f R i ⊆ D → i ∈ I)
    (A : Set (Bits E)) (sub : ∀ w ∈ A, locations X t f R w ⊆ D) :
    Localized (Submodule.span (ZMod 2) A) X f (t ⁻¹' I) (Y ∪ D) := by
  let m := Pair.Presentation.mask (t ⁻¹' I)ᶜ
  have le : Submodule.span (ZMod 2) A ≤
      X.comap m ⊓ (center (⊤ : Space M) (Y ∪ D)ᶜ).comap (f.comp m) := by
    apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨mem,small⟩ := loc_single vis inside closed w (sub w hw)
    exact ⟨mem,Pair.mem_onSet.mpr ⟨Submodule.mem_top,small⟩⟩
  intro w hw
  exact ⟨(le hw).1,(Pair.mem_onSet.mp (show f (m w) ∈ center (⊤ : Space M) (Y ∪ D)ᶜ
    from (le hw).2)).2⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
