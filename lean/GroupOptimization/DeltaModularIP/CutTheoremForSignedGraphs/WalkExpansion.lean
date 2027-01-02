import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.CharacterSumsOfPfaffiansHelpers
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.DeletingObjects
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.RationalFunctions
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.WalkDigraph

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut

section

variable [AddCommGroup G] (H : PortGraph V E R G) (χ : AddChar G ℂ)

private theorem walkExpansion_aux_link {x y : Node E R} (h : H.T χ x y ≠ 0) :
    ∃ (a : H.Link) (c : ℂ), (a.val = (x,y) ∨ a.val = (y,x)) ∧
      H.T χ x y = algebraMap ℂ H.𝔽 c * z ℂ a := by
  unfold T at h ⊢
  simp only [Matrix.of_apply] at h ⊢
  split
  · rename_i l
    exact ⟨⟨(x,y),l⟩,_,Or.inl rfl,rfl⟩
  · rename_i nx
    split
    · rename_i l
      let a : H.Link := ⟨(y,x),l⟩
      exact ⟨a,-χ (H.linkLabel a),Or.inr rfl,by rw [map_neg,neg_mul]⟩
    · rename_i ny
      simp [nx,ny] at h

omit [AddCommGroup G] in
private theorem walkExpansion_aux_weight (a : H.Link) (c : ℂ) :
    expansion H.transitions (algebraMap ℂ H.𝔽 c * z ℂ a) =
      MvPowerSeries.C (algebraMap ℂ (Functions ↥(H.transitionsᶜ) ℂ) c) *
        (if h : a ∈ H.transitions then MvPowerSeries.X ⟨a,h⟩ else
          MvPowerSeries.C (z ℂ (⟨a,h⟩ : ↥(H.transitionsᶜ)))) := by
  have eq := rationalFunctions_aux_polynomial H.transitions
    (MvPolynomial.C c * MvPolynomial.X a)
  rw [map_mul,show algebraMap (MvPolynomial H.Link ℂ) H.𝔽 (MvPolynomial.C c) =
      algebraMap ℂ H.𝔽 c from (IsScalarTower.algebraMap_apply ℂ (MvPolynomial H.Link ℂ) _ c).symm,
    asSeries,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X'] at eq
  exact eq

variable [Fintype V] [Fintype E] [Fintype R] [Fintype G]

private theorem walkExpansion_aux_regular (x y : Node E R) :
    RegularAt H.transitions ((H.T χ)⁻¹ x y) := by
  have e : H.transitions = H.incidentTransitions Set.univ := by
    ext a
    simp [transitions,incidentTransitions]
  rw [e]
  exact (deletingObjects H Set.univ χ).1 x y

private theorem walkExpansion_aux_product (f : R) (y : Node E R) :
    ∑ x, expansion H.transitions ((H.T χ)⁻¹ (leaf f) x) *
      expansion H.transitions (H.T χ x y) = if leaf f = y then 1 else 0 := by
  obtain ⟨A,hA,L,_,e,_⟩ := (rationalFunctions (K := ℂ) H.transitions).2.2.2
  let a := fun x ↦ (⟨(H.T χ)⁻¹ (leaf f) x,(hA _).mpr
    (walkExpansion_aux_regular H χ _ _)⟩ : A)
  have eq : H.transitions = H.incidentTransitions Set.univ := by
    ext t
    simp [transitions,incidentTransitions]
  let b := fun x ↦ (⟨H.T χ x y,(hA _).mpr (by
    rw [eq]
    exact (rationalFunctions_aux_rel_spec (deletingObjects_aux_entries H χ Set.univ x y)).1)⟩ : A)
  have h : ∑ x, a x * b x = if leaf f = y then 1 else 0 := by
    apply Subtype.ext
    have he := congrArg (fun C ↦ C (leaf f) y)
      (Matrix.nonsing_inv_mul (H.T χ) (characterSumsOfPfaffians_aux_inverse H χ).1)
    simpa [a,b,Matrix.mul_apply,Matrix.one_apply,apply_ite] using he
  split at h
  · rename_i he
    rw [ite_eq_left he]
    have g := congrArg L h
    rw [map_sum,map_one] at g
    simp only [map_mul] at g
    simp only [e] at g
    exact g
  · rename_i he
    rw [ite_eq_right he]
    have g := congrArg L h
    rw [map_sum,map_zero] at g
    simp only [map_mul] at g
    simp only [e] at g
    exact g

private theorem walkExpansion_aux_step (f : R) (y : Node E R) (n : H.transitions →₀ ℕ)
    (hn : MvPowerSeries.coeff n (expansion H.transitions ((H.T χ)⁻¹ (leaf f) y)) ≠ 0) :
    (y = mate (leaf f) ∧ n = 0) ∨
    ∃ (x : Node E R) (a : H.transitions) (m : H.transitions →₀ ℕ),
      (a.val.val = (x,mate y) ∨ a.val.val = (mate y,x)) ∧
      n = m + Finsupp.single a 1 ∧
      MvPowerSeries.coeff m (expansion H.transitions ((H.T χ)⁻¹ (leaf f) x)) ≠ 0 := by
  let W := fun x ↦ expansion H.transitions ((H.T χ)⁻¹ (leaf f) x)
  let D := fun x ↦ expansion H.transitions (H.T χ x (mate y))
  have zero : expansion H.transitions (0 : H.𝔽) = 0 := by
    simpa using rationalFunctions_aux_polynomial H.transitions (0 : MvPolynomial H.Link ℂ)
  have base : MvPowerSeries.coeff n (W y * D y) ≠ 0 := by
    have h : H.T χ y (mate y) ≠ 0 := by
      simpa [deletingObjects_aux_B] using deletingObjects_aux_base H χ Set.univ y
    obtain ⟨a,c,ha,he⟩ := walkExpansion_aux_link H χ h
    have na : a ∉ H.transitions := by
      intro t
      change H.Transition a.val.1 a.val.2 at t
      rcases ha with ha|ha <;> rw [ha] at t
      · exact (characterSumsOfPfaffians_aux_end H y).1 t.1
      · exact (characterSumsOfPfaffians_aux_end H y).2 t.1
    have nc : c ≠ 0 := fun e ↦ h (by rw [he,e,map_zero,zero_mul])
    unfold D
    rw [he,walkExpansion_aux_weight,dite_eq_right na,← mul_assoc,
      MvPowerSeries.coeff_mul_C,MvPowerSeries.coeff_mul_C]
    refine mul_ne_zero (mul_ne_zero hn ((map_ne_zero _).mpr nc)) ?_
    exact IsFractionRing.to_map_eq_zero_iff.not.mpr (MvPolynomial.X_ne_zero _)
  refine or_iff_not_imp_left.mpr fun h ↦ ?_
  have z : ∑ x, MvPowerSeries.coeff n (W x * D x) = 0 := by
    rw [← map_sum,show ∑ x, W x * D x = _ from walkExpansion_aux_product H χ f (mate y)]
    split
    · rename_i e
      rw [MvPowerSeries.coeff_one,ite_eq_right]
      exact fun hz ↦ h ⟨by rw [e,walkDigraph_aux_mate],hz⟩
    rw [map_zero]
  obtain ⟨x,ne,hx⟩ : ∃ x, x ≠ y ∧ MvPowerSeries.coeff n (W x * D x) ≠ 0 := by
    by_contra! h'
    rw [Finset.sum_eq_single y (fun x _ ne ↦ h' x ne) (by simp)] at z
    exact base z
  have link : H.T χ x (mate y) ≠ 0 := by
    intro g
    apply hx
    simp [D,g,zero]
  obtain ⟨a,c,ha,he⟩ := walkExpansion_aux_link H χ link
  have tr : a ∈ H.transitions := by
    apply a.property.resolve_left
    rintro ⟨_,e⟩
    rcases ha with ha|ha <;> rw [ha] at e
    · exact ne (by simpa only [walkDigraph_aux_mate] using congrArg mate e.symm)
    exact ne (by simpa only [walkDigraph_aux_mate] using e)
  let t : H.transitions := ⟨a,tr⟩
  unfold D at hx
  rw [he,walkExpansion_aux_weight,dite_eq_left tr,← mul_assoc,MvPowerSeries.X_def,
    MvPowerSeries.coeff_mul_monomial] at hx
  split at hx
  · rename_i le
    rw [MvPowerSeries.coeff_mul_C,mul_one] at hx
    exact ⟨x,t,n - Finsupp.single t 1,ha,(tsub_add_cancel_of_le le).symm,left_ne_zero_of_mul hx⟩
  exact False.elim (hx rfl)

private theorem walkExpansion_aux_runs (f : R) (y : Node E R) (n : H.transitions →₀ ℕ)
    (hn : MvPowerSeries.coeff n (expansion H.transitions ((H.T χ)⁻¹ (leaf f) y)) ≠ 0) :
    ∃ π, H.Walk π ∧ π.head? = some (.inl (mate (leaf f))) ∧ π.getLast? = some (.inl y) ∧
      ∀ a : H.transitions, 0 < n a → H.TurnsAt π a.val.val.1 a.val.val.2 := by
  rcases walkExpansion_aux_step H χ f y n hn with ⟨rfl,rfl⟩|⟨x,a,m,ha,rfl,hm⟩
  · exact ⟨[.inl (mate (leaf f))],⟨by simp,by simp⟩,rfl,rfl,by simp⟩
  obtain ⟨π,w,hf,hl,turn⟩ := walkExpansion_aux_runs f x m hm
  have t : H.Turn x (mate y) := by
    have ht : H.Turn a.val.val.1 a.val.val.2 := a.property.1
    rcases ha with h|h <;> rw [h] at ht
    · exact ht
    exact ⟨ht.2.1,ht.1,ht.2.2.1.symm,by rw [ht.2.2.2,neg_neg]⟩
  let s : WalkVertex V E R := .inr (H.vertex x,-H.sign x)
  have ch : [Sum.inl x,s,Sum.inl y].IsChain H.Arc := by
    have out := (walkDigraph H).1 x t.1 s
    have inc := (walkDigraph H).2.1 y s
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨out.mpr rfl,inc.mpr ⟨t.2.1,by simp [s,t.2.2.1,t.2.2.2]⟩⟩
  obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp hl
  refine ⟨(u ++ [.inl x]) ++ [s,.inl y],⟨by simp,w.2.append_overlap (l₁ := u)
    (l₂ := [.inl x]) (l₃ := [s,.inl y]) ch (by simp)⟩,
    by rw [List.head?_append_of_ne_nil _ w.1,hf],by simp,?_⟩
  intro b hb
  by_cases e : a = b
  · subst b
    have mem : [.inl x,s,.inl y] <:+: (u ++ [.inl x]) ++ [s,.inl y] :=
      ⟨u,[],by simp⟩
    rcases ha with h|h <;> rw [h]
    · exact Or.inl (by simpa only [walkDigraph_aux_mate] using mem)
    · exact Or.inr (by simpa only [walkDigraph_aux_mate] using mem)
  have pos : 0 < m b := by simpa [Finsupp.single_apply,e,Ne.symm e] using hb
  have incl : u ++ [Sum.inl x] <:+: (u ++ [.inl x]) ++ [s,.inl y] := ⟨[],[s,.inl y],by simp⟩
  exact (turn b pos).imp (fun h ↦ h.trans incl) (fun h ↦ h.trans incl)
termination_by n.sum fun _ e ↦ e
decreasing_by
  subst n
  rw [Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)]
  exact Nat.lt_succ_self _

end

/-- Lemma I.10 (Walk expansion). The inverse is regular at zero transitions.
Only turns on walks from f* to y occur in the expansion of entry (f,y),
which vanishes if no such walk exists. -/
theorem walkExpansion [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (χ : AddChar G ℂ) :
    let U := (H.T χ)⁻¹
    (∀ x y, RegularAt H.transitions (U x y)) ∧
    ∀ (f : R) (y : Node E R),
      let runs := fun π ↦ H.Walk π ∧ π.head? = some (.inl (mate (leaf f))) ∧
        π.getLast? = some (.inl y)
      (∀ a : H.transitions, Occurs (expansion H.transitions (U (leaf f) y)) a →
        ∃ π, runs π ∧ H.TurnsAt π a.val.val.1 a.val.val.2) ∧
      ((¬ ∃ π, runs π) → U (leaf f) y = 0) := by
  refine ⟨walkExpansion_aux_regular H χ,fun f y ↦ ⟨?_,?_⟩⟩
  · rintro a ⟨n,h,hpos⟩
    obtain ⟨π,hw,hf,hy,ht⟩ := walkExpansion_aux_runs H χ f y n h
    exact ⟨π,⟨hw,hf,hy⟩,ht a hpos⟩
  · intro no
    obtain ⟨A,reg,L,inj,e,_⟩ := (rationalFunctions (K := ℂ) H.transitions).2.2.2
    let a : A := ⟨(H.T χ)⁻¹ (leaf f) y,(reg _).mpr (walkExpansion_aux_regular H χ _ _)⟩
    have h : L a = L 0 := by
      rw [e,map_zero]
      ext n
      rw [map_zero]
      by_contra hn
      obtain ⟨π,hw,hf,hy,_⟩ := walkExpansion_aux_runs H χ f y n hn
      exact no ⟨π,hw,hf,hy⟩
    exact congrArg Subtype.val (inj h)

end GroupOptimization.DeltaModularIP.Cut
end
