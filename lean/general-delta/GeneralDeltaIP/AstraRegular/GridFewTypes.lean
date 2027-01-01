import GeneralDeltaIP.AstraRegular.GridPattern

/-! # Retaining connectivity when the palette uses few types -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜] [Fintype 𝕜]

section

namespace Few


variable {E : Type} [Fintype E] {V U : Space 𝕜 E} {K X Y D : Set E}
    {w : E → Bits 𝕜 E} {t : ℕ} {z : E → RowType 𝕜 t}

/-- Only one projected basis word is needed per row type. -/
theorem rank_types (basis : IsBasis V K) (axes : Axes V K w)
    (same : ∀ r ∈ K, ∀ s ∈ K, z r = z s → ∀ i ∈ Y, w r i = w s i) :
    rk V Y ≤ (z '' K).ncard := by
  let row (r : E) := restrictCoords 𝕜 Y (w r)
  have span : project V Y ≤ Submodule.span 𝕜 (row '' K) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
    rw [basis.expand axes hx,map_sum]
    apply Submodule.sum_mem
    intro r hr
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r,Set.mem_toFinset.mp hr,rfl⟩)
  refine (Submodule.finrank_mono span).trans ((finrank_span_le_ncard _ (Set.toFinite _)).trans ?_)
  choose rep inside eq using fun a : ↥(z '' K) ↦
    (show ∃ i ∈ K, z i = a.val from a.property)
  have onto : row '' K ⊆ Set.range (fun a ↦ row (rep a)) := by
    rintro _ ⟨r,hr,rfl⟩
    let a : ↥(z '' K) := ⟨z r,⟨r,hr,rfl⟩⟩
    exact ⟨a,funext fun i ↦ same _ (inside a) r hr (eq a) i i.property⟩
  apply (Set.ncard_le_ncard onto).trans
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization _) Set.rangeFactorization_surjective

omit [Fintype 𝕜] in
theorem retained_rank (ind : rk U (Y ∪ D) = (Y ∪ D).ncard) (off : Disjoint Y D) :
    rk (center U D) Y = Y.ncard := by
  have pin := Outside.pin_rank U D Y
  rw [ind,Set.ncard_union_eq off,Capacity.sub_ind ind Set.subset_union_right] at pin
  omega

omit [Fintype 𝕜] in
theorem remaining (R : Set E) (sub : K ⊆ R) (off : Disjoint X R)
    (basis : IsBasis U (X ∪ R)) (axes : Axes U (X ∪ R) w) :
    IsBasis (center (center U (R \ K)) X) K ∧ Axes (center (center U (R \ K)) X) K w := by
  have inc : (R \ K) ∪ X ⊆ X ∪ R := Set.union_subset
    (Set.sdiff_subset.trans Set.subset_union_right) Set.subset_union_left
  have eq : (X ∪ R) \ ((R \ K) ∪ X) = K := by
    ext i
    have : i ∈ K → i ∈ R := fun hi ↦ sub hi
    have : i ∈ X → i ∉ R := fun hi ↦ Set.disjoint_left.mp off hi
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  have result := axes.retained basis inc
  rwa [eq,center_union] at result

end Few

end

section

namespace Few


variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q : Set (Set E)}
    {X Y W A K : Set E} {t : ℕ} {f : E → ℕ} {w : E → Bits 𝕜 E}
    {z : E → RowType 𝕜 t} {H : E → RowType 𝕜 t → 𝕜} {Z : Set (RowType 𝕜 t)}
    {σ : Set E → ℕ} {F : Set (Set (RowType 𝕜 t))}

omit [Fintype 𝕜] in
/-- Deleting one label per strand leaves an independent set. -/
theorem whole_bound (parts : Pieces Q)
    (whole : ∀ A ⊆ ⋃₀ Q, Dep U A → ∀ C ∈ Q, A ∩ C = ∅ ∨ C ⊆ A) :
    nullity U (⋃₀ Q) ≤ Q.ncard := by
  choose rep hit using fun C : Q ↦ parts.nonempty C.val C.property
  let L := Set.range rep
  have size : L.ncard ≤ Q.ncard := by
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization rep) Set.rangeFactorization_surjective
  have ind : (⋃₀ Q \ L).ncard ≤ rk U (⋃₀ Q \ L) := by
    by_contra! dep
    obtain ⟨B,sub,circ⟩ := find_circuit dep
    obtain ⟨i,hi⟩ := circ.nonempty
    obtain ⟨C,c,ic⟩ := (sub hi).1
    rcases whole B (sub.trans Set.sdiff_subset) circ.dependency C c with empty | full
    · exact empty.subset ⟨hi,ic⟩
    exact (sub (full (hit ⟨C,c⟩))).2 (Set.mem_range_self _)
  have le := ind.trans (Linking.mono U Set.sdiff_subset)
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard (⋃₀ Q) L
  have bound := Set.ncard_le_ncard (show (⋃₀ Q) ∩ L ⊆ L from Set.inter_subset_right)
  unfold nullity
  omega

/-- A row whose type is absent from the pattern has no response anywhere
on the selected strands. -/
theorem silence (h : Repeated U X Y P Q t f w z H W Z σ F)
    (sub : A ⊆ ⋃₀ Q) (quiet : silent w (W ∩ z ⁻¹' (⋃₀ F)) A) :
    silent w W A := by
  obtain ⟨v,nz,q⟩ := quiet
  refine ⟨v,nz,?_⟩
  intro r hr
  by_cases hit : z r ∈ ⋃₀ F
  · exact q r ⟨hr,hit⟩
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨C,c,ec⟩ := sub (Set.mem_toFinset.mp he)
  rw [Pi.mul_apply,h.table.bit r (h.win.rows hr) e ⟨C,h.win.sub c,ec⟩]
  suffices z0 : H e (z r) = 0 by simp [z0]
  by_contra pair
  have mem : nonzero H e ∩ Z ∈ F := by
    rw [← h.same C c]
    exact ⟨e,ec,rfl⟩
  exact hit ⟨_,mem,pair,h.win.types.subset ⟨r,hr,rfl⟩⟩

theorem nullity_bound (h : Repeated U X Y P Q t f w z H W Z σ F) (V : Space 𝕜 E)
    (axes : Axes V (W ∩ z ⁻¹' (⋃₀ F)) w) :
    nullity V (⋃₀ Q) ≤ Q.ncard := by
  apply whole_bound (h.table.bundle.toPieces.subset h.win.sub)
  intro A sub dep
  obtain ⟨v,nz,q⟩ := (dep_iff_response _ _).mp dep
  exact h.sums A sub (silence h sub ⟨v,nz,fun r hr ↦ q _ (axes r hr).1⟩)

end Few

end

section

namespace Few

variable {E : Type} [Fintype E] {U V : Space 𝕜 E} {X Y S : Set E} {Q : Set (Set E)}

omit [Fintype 𝕜] in
/-- The bundle already supplies all but at most one of the dependencies
seen after pinning the first terminal. -/
theorem overlap_bound (bundle : Bundle U Q) (sub : V ≤ U)
    (low : nullity (center V X) (⋃₀ Q) ≤ Q.ncard) : overlap V (⋃₀ Q) X ≤ 1 := by
  have up : rk V (⋃₀ Q) ≤ rk U (⋃₀ Q) :=
    Submodule.finrank_mono (project_mono sub _)
  have lower := bundle.size
  have pin := Outside.pin_rank V X (⋃₀ Q)
  have := Capacity.card U (⋃₀ Q)
  unfold nullity at low lower
  unfold overlap
  omega

omit [Fintype 𝕜] in
theorem connects {t m : ℕ} (full : rk V Y = t)
    (small : rk (center V X) Y ≤ m) (loss : overlap V S X ≤ 1) :
    Connects (center V S) X Y (t - m - 1) := by
  have left : t - m ≤ overlap V Y X := by
    have pin := Outside.pin_rank V X Y
    unfold overlap
    omega
  have lower := left.trans (Capacity.mono_left V X (show Y ⊆ S ∪ Y from Set.subset_union_right))
  rw [← overlap_pin,overlap_comm (center V S)] at lower
  have bound : t - m - 1 ≤ overlap (center V S) X Y := by omega
  exact fun A sub dis ↦ bound.trans (Capacity.connects_overlap _ _ _ A sub dis)

end Few

theorem fewTypes : FewTypes 𝕜 := by
  intro E _ U X Y P Q t f w z H W Z σ F h
  let R := ordinary X Y P
  let K := W ∩ z ⁻¹' (⋃₀ F)
  let D := R \ K
  let V := center U D
  have sub : K ⊆ R := Set.inter_subset_left.trans h.win.rows
  have xr : Disjoint X R := Set.disjoint_left.mpr fun _ x r ↦ r (.inl (.inl x))
  have yr : Disjoint Y R := Set.disjoint_left.mpr fun _ y r ↦ r (.inl (.inr y))
  obtain ⟨basis,axes⟩ := Few.remaining R sub xr h.table.first h.table.axes
  have full : rk V Y = t := by
    have ind := Capacity.sub_ind h.table.last.1
      (show Y ∪ D ⊆ Y ∪ R from Set.union_subset_union_right _ Set.sdiff_subset)
    have off := yr.mono_right (show D ⊆ R from Set.sdiff_subset)
    exact (Few.retained_rank ind off).trans h.table.right
  have small : rk (center V X) Y ≤ (⋃₀ F).ncard := by
    have cost : rk (center V X) Y ≤ (z '' K).ncard :=
      Few.rank_types basis axes fun r hr s hs ↦ (h.table.tag r (sub hr) s (sub hs)).mp
    apply cost.trans
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨r,hr,rfl⟩
    exact hr.2
  have loss : overlap V (⋃₀ Q) X ≤ 1 :=
    Few.overlap_bound (h.table.bundle.subset h.win.sub) (show V ≤ U from inf_le_left)
      (Few.nullity_bound h (center V X) axes)
  have link := Few.connects full small loss
  unfold V at link
  rw [← center_union,Set.union_comm,center_union] at link
  exact link.unpin

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
