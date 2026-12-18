import GroupOptimization.GroupConstrainedIP.Lemmas.CircuitProximity

/-!
# Changes induced by a realization

Each feasible lift bounds the price at its projected trace and label. Partitioning
the conformal unit steps between two optimal lifts therefore gives all the price
inequalities for the same list of changes.
-/

noncomputable section
namespace GroupOptimization.Ports
open Polyhedra Matrix Finset ResiduePatterns GroupConstrainedIP IP
open scoped Classical

variable {G : Type} [AddCommGroup G] {T : Table G} {n : ℕ}

private def project (s : ℕ) : ((Fin s ⊕ Fin 3) → ℤ) →+ Triple where
  toFun x i := x (.inr i)
  map_add' _ _ := rfl
  map_zero' := rfl

private def value (γ : Fin n → G) : ((Fin n ⊕ Fin 3) → ℤ) →+ G where
  toFun x := evaluate γ (x ∘ Sum.inl)
  map_zero' := by simp [evaluate]
  map_add' x y := by simp [evaluate, add_smul, sum_add_distrib]

private theorem unpair (x : Fin n ⊕ Fin 3 → ℤ) :
    Sum.elim (x ∘ Sum.inl) (project n x) = x := by
  ext (i | j) <;> rfl

/-- Apply Lemma 2.2 to the kernel on the ordinary and three terminal coordinates.
The two parts are indexed together for the expansion, then unflattened. -/
theorem liftSteps {p : ℕ} {J : Type} [Fintype J] {A : Matrix (Fin p) J ℤ}
    (hA : TotallyUnimodular A) (z : J → ℤ) (hz : A *ᵥ z = 0) :
    ∃ cs : List (J → ℤ), cs.sum = z ∧
      ∀ c ∈ cs, A *ᵥ c = 0 ∧ (∀ j, |c j| ≤ 1) ∧ Within c z := by
  let e := Fintype.equivFin J
  let B := A.submatrix id e.symm
  have ht : TotallyUnimodular B := hA.submatrix _ _
  have hk : B *ᵥ (z ∘ e.symm) = 0 := by
    unfold B
    rw [submatrix_mulVec_equiv]
    simpa [Function.comp_assoc] using hz
  obtain ⟨cs,he,hf⟩ := Decomposition.steps ht _ hk
  let back : (Fin (Fintype.card J) → ℤ) →+ (J → ℤ) :=
    ⟨⟨fun x ↦ x ∘ e,rfl⟩,fun _ _ ↦ rfl⟩
  have bound := ((conformalDecomposition _ _ (Decomposition.of_kernel B).rational).2
    _ _ ht rfl).1
  refine ⟨cs.map back,?_,?_⟩
  · rw [← map_list_sum,he]
    change z ∘ e.symm ∘ e = z
    simp
  intro c hc
  obtain ⟨f,hmem,rfl⟩ := List.mem_map.mp hc
  obtain ⟨circ,sign⟩ := hf f hmem
  have zero := Decomposition.step_kernel circ
  unfold B at zero
  rw [submatrix_mulVec_equiv] at zero
  exact ⟨zero,fun j ↦ bound f circ (e j),fun j ↦ by simpa [back] using sign (e j)⟩

theorem realized_splitting (ht : TURealizable T) : T.Splitting := by
  obtain ⟨s,p,A,l,u,c,γ,hA,hW,hT⟩ := ht
  let K := fun x ↦ A *ᵥ x = 0 ∧ l ≤ x ∧ x ≤ u
  have lattice (x) (h : A *ᵥ x = 0) : project s x ∈ W :=
    hW (x ∘ Sum.inl) (project s x) (by rwa [unpair])
  have attain : ∀ ⦃q h a⦄, T.offers q h a →
      ∃ x, K x ∧ project s x = q ∧ value γ x = h ∧ value c x = a := by
    intro q h a ha
    obtain ⟨z,⟨hz,hl,hu,he⟩,hc⟩ := ((hT q (T.lattice ha.mem) h a).mp ha).1
    exact ⟨Sum.elim z q, ⟨hz,hl,hu⟩, rfl, he, hc⟩
  have bound (x) (hx : K x) : ∃ a, T.offers (project s x) (value γ x) a ∧ a ≤ value c x := by
    let q := project s x
    let F : Set (Fin s → ℤ) := {z | K (Sum.elim z q) ∧ evaluate γ z = value γ x}
    have hn : x ∘ Sum.inl ∈ F :=
      ⟨by rw [show q = project s x from rfl,unpair]; exact hx, rfl⟩
    have hf : F.Finite :=
      (Set.finite_Icc (l ∘ Sum.inl) (u ∘ Sum.inl)).subset fun z hz ↦
        ⟨fun i ↦ hz.1.2.1 (.inl i), fun i ↦ hz.1.2.2 (.inl i)⟩
    obtain ⟨z,hz,hm⟩ := hf.toFinset.exists_min_image (evaluate c) ⟨_,hf.mem_toFinset.mpr hn⟩
    obtain ⟨⟨ha,hl,hu⟩,he⟩ := hf.mem_toFinset.mp hz
    refine ⟨evaluate c z, (hT _ (lattice _ hx.1) _ _).mpr ?_, hm _ (hf.mem_toFinset.mpr hn)⟩
    exact ⟨⟨z,⟨ha,hl,hu,he⟩,rfl⟩,fun w hw ↦ hm w
      (hf.mem_toFinset.mpr ⟨⟨hw.1,hw.2.1,hw.2.2.1⟩,hw.2.2.2⟩)⟩
  intro q h a r k b hq hr
  obtain ⟨x,hx,rfl,rfl,rfl⟩ := attain hq
  obtain ⟨y,hy,rfl,rfl,rfl⟩ := attain hr
  obtain ⟨cs,hs,hcs⟩ := liftSteps hA (y-x) (by rw [mulVec_sub,hy.1,hx.1,sub_zero])
  let f := cs.get
  have he : ∑ i, f i = y - x := by rw [← Fin.sum_ofFn, List.ofFn_get,hs]
  have hc (i) := hcs _ (cs.get_mem i)
  let D : Changes G := ⟨cs.length, project s ∘ f, value γ ∘ f⟩
  refine ⟨D, ?_, ?_, fun i ↦ ?_, ?_⟩
  · simp only [D, Function.comp_apply, ← map_sum, he, map_sub]
  · simp only [D, Function.comp_apply, ← map_sum, he, map_sub]
  · refine ⟨⟨lattice _ (hc i).1, fun j ↦ (hc i).2.1 (.inr j)⟩, fun j ↦ ?_⟩
    have hi := (hc i).2.2 (.inr j)
    change min 0 (y (.inr j) - x (.inr j)) ≤ f i (.inr j) ∧
      f i (.inr j) ≤ max 0 (y (.inr j) - x (.inr j)) at hi
    change (_ → f i (.inr j) = 0) ∧ 0 ≤ f i (.inr j) * (y (.inr j) - x (.inr j))
    change (y (.inr j) - x (.inr j) = 0 → _) ∧ _
    refine ⟨by omega, mul_nonneg_iff.mpr ?_⟩
    omega
  · intro m _ block
    let g (j : Fin m) := ∑ i with block i = j, f i
    have hg : ∑ j, g j = y-x := (sum_fiberwise univ block f).trans he
    have hz (j) : K (x + g j) := by
      have h := conformal_subsum (c := f) (fun i _ ↦ (hc i).2.2)
          (filter_subset (fun i ↦ block i = j) univ)
      rw [he] at h
      refine ⟨?_, ?_, ?_⟩
      · unfold g
        rw [mulVec_add, hx.1, zero_add, mulVec_sum]
        exact sum_eq_zero fun i _ ↦ (hc i).1
      all_goals
        intro i
        have hi : min 0 ((y-x) i) ≤ g j i ∧ g j i ≤ max 0 ((y-x) i) := h i
        simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
        have hxl : l i ≤ x i := hx.2.1 i
        have hxu : x i ≤ u i := hx.2.2 i
        have hyl : l i ≤ y i := hy.2.1 i
        have hyu : y i ≤ u i := hy.2.2 i
        omega
    choose v hp hle using fun j ↦ bound (x + g j) (hz j)
    refine ⟨v, fun j ↦ ?_, ?_⟩
    · simpa only [D, g, Function.comp_apply, map_add, map_sum] using hp j
    · have h (j) : v j - value c x ≤ value c (g j) := by
        have hj := hle j
        rw [map_add] at hj
        linarith
      exact (sum_le_sum (fun j _ ↦ h j)).trans (by rw [← map_sum, hg, map_sub])

end GroupOptimization.Ports
