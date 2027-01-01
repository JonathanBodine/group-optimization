import GeneralDeltaChallenges.AstraPlanarTables
import GroupOptimization.GroupConstrainedIP.Lemmas.RealizedTransfers

/-! # TU-realizability gives rational charges (12.2.i) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Matrix Polyhedra Finset ResiduePatterns GroupConstrainedIP Ports
open Paper.S6.Tables
open scoped Classical

variable {G : Type} [AddCommGroup G] {C : Set (Entry G)}

open IP
variable {T : Table G} {n : ℕ}

/- The private projection and minimum calculations here adapt Paper II,
GroupOptimization/GroupConstrainedIP/Lemmas/RealizedTransfers.lean.
We reuse liftSteps directly, remembering the individual circuit costs. -/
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

theorem realizedExchange (ht : TURealizable T) : Exchange (rows T) := by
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
  rintro ⟨q,h,a⟩ hq ⟨r,k,b⟩ hr
  dsimp only
  change T.offers q h a at hq
  change T.offers r k b at hr
  obtain ⟨x,hx,rfl,rfl,rfl⟩ := attain hq
  obtain ⟨y,hy,rfl,rfl,rfl⟩ := attain hr
  obtain ⟨cs,hs,hcs⟩ := liftSteps hA (y-x) (by rw [mulVec_sub,hy.1,hx.1,sub_zero])
  let f := cs.get
  have he : ∑ i, f i = y - x := by rw [← Fin.sum_ofFn, List.ofFn_get,hs]
  have hc (i) := hcs _ (cs.get_mem i)
  let D : Changes G := ⟨cs.length, project s ∘ f, value γ ∘ f⟩
  refine ⟨D,value c ∘ f, ?_, ?_, ?_, fun i ↦ ?_, ?_⟩
  · simp only [D, Function.comp_apply, ← map_sum, he, map_sub]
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
  · intro S
    let g := ∑ i ∈ S, f i
    have hg : K (x + g) := by
      have h := conformal_subsum (c := f) (fun i _ ↦ (hc i).2.2) (subset_univ S)
      rw [he] at h
      refine ⟨?_, ?_, ?_⟩
      · unfold g
        rw [mulVec_add, hx.1, zero_add, mulVec_sum]
        exact sum_eq_zero fun i _ ↦ (hc i).1
      all_goals
        intro i
        have hi : min 0 ((y-x) i) ≤ g i ∧ g i ≤ max 0 ((y-x) i) := h i
        simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
        have hxl : l i ≤ x i := hx.2.1 i
        have hxu : x i ≤ u i := hx.2.2 i
        have hyl : l i ≤ y i := hy.2.1 i
        have hyu : y i ≤ u i := hy.2.2 i
        omega
    obtain ⟨v,hv,le⟩ := bound (x + g) hg
    refine ⟨v,?_,?_⟩
    · simp only [D,Function.comp_apply,← map_sum,← map_add]
      exact hv
    simpa only [g,map_add,map_sum,Function.comp_apply] using le

end GroupOptimization.GeneralDeltaIP.Astra.Planar
