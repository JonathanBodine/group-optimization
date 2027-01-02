import Challenges.DeltaModularIP.Shared.Tensors
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CommonValuesOnTheCube
import GroupOptimization.DeltaModularIP.Shared.PolyHit.ProtectValue
import GroupOptimization.DeltaModularIP.TransversalTheorem.Definitions

/-!
# Appendix P. Proof of the transversal theorem

As in Section 14, rewards and costs are written on all finite sets. Only their values
on the indicated ring family matter. The indices of the secondary tests run over
`Fin n`, with n = r − 1. Thus n = 0 allows a primary test alone.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open GroupOptimization.Positive Finset
open scoped Classical

open Transversal
open GroupOptimization.Positive.Local

/-- For the deletion inequality only the sign matters. The rational indicator
of positivity gives the same lower bounds on the transversal number. -/
private theorem le_tau_iff_large {E : Type} [Fintype E] [DecidableEq E]
    {L : Finset (Finset E)} {𝔉 : Finset E → ℝ} {k : ℕ} (hz : 𝔉 ∅ = 0) :
    k ≤ τ L 𝔉 ↔ Shared.PolyHit.Large L (fun S ↦ if 0 < 𝔉 S then 1 else 0) k := by
  have hn : {n | ∃ H : Finset E, H.card = n ∧ Meets L 𝔉 H}.Nonempty := by
    refine ⟨_, univ, rfl, fun S _ hp ↦ ?_⟩
    rw [inter_univ]
    exact nonempty_iff_ne_empty.mpr fun he ↦ hp.ne (he ▸ hz.symm)
  rw [τ, le_csInf_iff_of_wellFoundedLT hn]
  constructor
  · intro lower H hH
    by_contra no
    apply hH.not_ge (lower ⟨H, rfl, ?_⟩)
    intro S hS hp
    exact not_disjoint_iff_nonempty_inter.mp fun hd ↦ no ⟨S, hS, hd, by simp [hp]⟩
  · rintro many _ ⟨H, rfl, hit⟩
    by_contra! hH
    obtain ⟨S, hS, hd, hp⟩ := many H hH
    exact (hit S hS (by by_contra hn; simp [hn] at hp)).not_disjoint hd

/-- Equation (P.1) (Deletion). Under the standing assumptions of Section P.1,
deleting X lowers the transversal number by at most the size of X. -/
theorem transversalAfterDeletion (E : Type) [Fintype E] [DecidableEq E]
    (L : Finset (Finset E)) (𝔉 : Finset E → ℝ) (hL : Reward L 𝔉) (X : Finset E) :
    τ (deletion L X) 𝔉 ≥ τ L 𝔉 - X.card := by
  by_cases hx : X.card ≤ τ L 𝔉
  · apply (le_tau_iff_large hL.zero).mpr
    exact Shared.PolyHit.Large.restrict
      ((le_tau_iff_large hL.zero).mp (le_refl (τ L 𝔉))) (Nat.sub_add_cancel hx).le
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hx)]
    exact Nat.zero_le _

private theorem intersectionAndUnionRewards_aux_cap {E : Type} {L : Finset (Finset E)}
    {F : Finset E → ℝ} {X : Finset E} (hx : X ∈ L) : F X ≤ M L F :=
  le_csSup (L.finite_toSet.image F).bddAbove ⟨X, hx, rfl⟩

/-- Equation (P.2) (Two inequalities). Under the standing assumptions of Section P.1,
bound the reward of the intersection using M, and of the union using the intersection. -/
theorem intersectionAndUnionRewards (E : Type) [Fintype E] [DecidableEq E]
    (L : Finset (Finset E)) (𝔉 : Finset E → ℝ) (hL : Reward L 𝔉)
    (X Y : Finset E) (hX : X ∈ L) (hY : Y ∈ L) :
    𝔉 (X ∩ Y) ≥ 𝔉 X + 𝔉 Y - M L 𝔉 ∧
    𝔉 (X ∪ Y) ≥ 𝔉 X + 𝔉 Y - 𝔉 (X ∩ Y) := by
  have h := hL.supermodular.reward hX hY
  have hu : 𝔉 (X ∪ Y) ≤ M L 𝔉 := intersectionAndUnionRewards_aux_cap (hL.ring.closed.union hX hY)
  constructor <;> linarith only [h, hu]

open Topology
open Filter hiding mem_sdiff
open Shared

/-- Rational specialization of the values on a basis preserves any finite
collection of strict comparisons once the approximations are close enough.
Weak equalities are preserved at every step by linearity. -/
private theorem classesOfCheapSets_aux_specialize :
    ∃ f : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x y : ℝ, ∀ᶠ n in atTop, f n x ≤ f n y ↔ x ≤ y := by
  let b := Module.Free.chooseBasis ℚ ℝ
  choose q _ _ h using fun i ↦ Real.exists_seq_rat_strictMono_tendsto (b i)
  let f (n : ℕ) := b.constr ℚ (fun i ↦ q i n)
  have lim (x : ℝ) : Tendsto (fun n ↦ (f n x : ℝ)) atTop (𝓝 x) := by
    have e : (b.repr x).sum (fun i a ↦ (a : ℝ) * b i) = x := by
      simpa only [Finsupp.linearCombination_apply, Rat.smul_def] using b.linearCombination_repr x
    conv_rhs => rw [← e]
    simp only [f, Module.Basis.constr_apply, Finsupp.sum, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    exact tendsto_finsetSum _ (fun i _ ↦ tendsto_const_nhds.mul (h i))
  refine ⟨f, fun x y ↦ ?_⟩
  rcases lt_trichotomy x y with lt | rfl | gt
  · filter_upwards [Tendsto.eventually_lt (lim x) (lim y) lt] with n hn
    exact iff_of_true (by exact_mod_cast hn.le) lt.le
  · simp
  · filter_upwards [Tendsto.eventually_lt (lim y) (lim x) gt] with n hn
    exact iff_of_false (by exact_mod_cast hn.not_ge) gt.not_ge

/-- Lemma P.1 (Classes of cheap sets). Over any field, the indicator of
each class at threshold t lies in the span of indicators at threshold 2t. -/
theorem classesOfCheapSets (𝒮 : Type) [Fintype 𝒮] [DecidableEq 𝒮]
    (𝒵 : Finset (Finset 𝒮)) (c : Finset 𝒮 → ℝ) (hc : Cost 𝒵 c)
    (t : ℝ) (ht : max (c ∅) (c univ) ≤ t) (𝕂 : Type*) [Field 𝕂] (x : 𝒮) :
    bits 𝕂 (cheapClass 𝒵 c t x) ∈
      Submodule.span 𝕂 (bits 𝕂 '' (↑(cheap 𝒵 c (2 * t)) : Set (Finset 𝒮))) := by
  obtain ⟨f, cmp⟩ := classesOfCheapSets_aux_specialize
  have cost : ∀ᶠ n in atTop, ∀ A B, f n (c (A ∩ B) + c (A ∪ B)) ≤ f n (c A + c B) ↔
      c (A ∩ B) + c (A ∪ B) ≤ c A + c B :=
    eventually_all.mpr fun _ ↦ eventually_all.mpr fun _ ↦ cmp _ _
  obtain ⟨n, sub, nn, low, high⟩ := (cost.and ((eventually_all.mpr fun A ↦ cmp 0 (c A)).and
    ((eventually_all.mpr fun A ↦ cmp (c A) t).and
    (eventually_all.mpr fun A ↦ cmp (c A) (2*t))))).exists
  simp only [map_zero, map_add, two_mul] at nn sub low high
  let W := Submodule.span 𝕂 (bits 𝕂 '' (↑(cheap 𝒵 c (2 * t)) : Set (Finset 𝒮)))
  -- Work in the quotient on integer indicators so the coefficient field may
  -- belong to any universe.
  let cast : (𝒮 → ℤ) →+ (𝒮 → 𝕂) :=
    ⟨⟨fun v i ↦ v i, by ext; simp⟩, by intros; ext; simp⟩
  let Q := (W.mkQ.toAddMonoidHom.comp cast).toIntLinearMap.ker
  let g (v : 𝒮) := Q.mkQ (Pi.single v 1)
  have test (A : Finset 𝒮) : (∑ v ∈ A, g v) = 0 ↔ bits 𝕂 A ∈ W := by
    have eq : cast (∑ v ∈ A, Pi.single v 1) = bits 𝕂 A := by
      ext i
      change (((∑ v ∈ A, Pi.single v (1 : ℤ)) i : ℤ) : 𝕂) = bits 𝕂 A i
      simp [Pi.single_apply, bits]
    unfold g
    rw [← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    change W.mkQ (cast _) = 0 ↔ _
    rw [eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  apply (test _).mp
  have eq : cheapClass 𝒵 c t x = univ.filter
      (fun y ↦ ∀ S ∈ 𝒵, f n (c S) ≤ f n t → (y ∈ S ↔ x ∈ S)) := by
    ext y
    simp [cheapClass, cheap, low]
  rw [eq]
  have sm : ∀ A ∈ 𝒵, ∀ B ∈ 𝒵, f n (c (A ∪ B)) + f n (c (A ∩ B)) ≤ f n (c A) + f n (c B) := by
    intro A a B b
    rw [add_comm]
    exact (sub A B).mpr (hc.submodular a b)
  have zero : ∀ S ∈ 𝒵, f n (c S) ≤ 2 * f n t → ∑ v ∈ S, g v = 0 := by
    intro S hS hb
    rw [two_mul] at hb
    apply (test S).mpr
    exact Submodule.subset_span ⟨S, mem_filter.mpr ⟨hS, by
      rw [two_mul]; exact (high S).mp hb⟩, rfl⟩
  convert PolyHit.classSpan univ 𝒵 (fun A ↦ f n (c A)) (f n t) hc.empty hc.full
    (fun _ _ ↦ subset_univ _) (fun _ a _ b ↦ hc.ring.closed.union a b)
    (fun _ a _ b ↦ hc.ring.closed.inter a b) (fun A a ↦ (nn A).mpr (hc.nonneg A a))
    sm ((low _).mpr (le_max_left _ _ |>.trans ht))
    ((low _).mpr (le_max_right _ _ |>.trans ht)) g zero x (mem_univ _) using 2
  ext
  simp

section
variable {𝕂 : Type*} [Field 𝕂] {d : ℕ} {𝒮 : Fin d → Type}
  [∀ j, Fintype (𝒮 j)] [∀ j, DecidableEq (𝒮 j)]

/-- Replace the coordinates one at a time. A linear functional nonzero
on the current vector cannot vanish on all its proposed replacements. -/
private theorem protectingAMultilinearValue_aux_select
    (T : (Π j, 𝒮 j → 𝕂) →ₘₗ[𝕂] 𝕂) (A : ∀ j, Finset (𝒮 j))
    (nz : T (fun j ↦ bits 𝕂 (A j)) ≠ 0) (P : ∀ j, Finset (𝒮 j) → Prop)
    (cover : ∀ j, ∀ l : (𝒮 j → 𝕂) →ₗ[𝕂] 𝕂,
      (∀ Z, P j Z → l (bits 𝕂 Z) = 0) → l (bits 𝕂 (A j)) = 0) :
    ∃ Z : ∀ j, Finset (𝒮 j), (∀ j, P j (Z j)) ∧ T (fun j ↦ bits 𝕂 (Z j)) ≠ 0 := by
  suffices aux : ∀ I : Finset (Fin d), ∃ Z : ∀ j, Finset (𝒮 j),
      (∀ j ∈ I, P j (Z j)) ∧ (∀ j ∉ I, Z j = A j) ∧ T (fun j ↦ bits 𝕂 (Z j)) ≠ 0 by
    obtain ⟨Z, h, _, n⟩ := aux univ
    exact ⟨Z, fun j ↦ h j (mem_univ _), n⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨A, by simp, by simp, nz⟩
  | @insert i I hi ih =>
    obtain ⟨X, hX, old, live⟩ := ih
    let v := fun j ↦ bits 𝕂 (X j)
    let l := T.toLinearMap v i
    have someZ : ∃ Z, P i Z ∧ l (bits 𝕂 Z) ≠ 0 := by
      by_contra! bad
      have e := cover i l bad
      rw [← old i hi] at e
      change T (Function.update v i (v i)) = 0 at e
      rw [Function.update_eq_self] at e
      exact live e
    obtain ⟨Z, hp, hn⟩ := someZ
    refine ⟨Function.update X i Z, ?_, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · rwa [Function.update_self]
      rw [Function.update_of_ne (ne_of_mem_of_not_mem h hi)]
      exact hX j h
    · intro j hj
      simp only [mem_insert, not_or] at hj
      rw [Function.update_of_ne hj.1, old j hj.2]
    · have eq : (fun j ↦ bits 𝕂 (Function.update X i Z j)) =
          Function.update v i (bits 𝕂 Z) := by
        funext j
        by_cases h : j = i
        · subst j; simp
        simp [Function.update_of_ne h, v]
      rw [eq]
      exact hn

private theorem protectingAMultilinearValue_aux_agree {V : Type} [DecidableEq V] [Fintype V]
    {L : Finset (Finset V)} {c : Finset V → ℝ} {s t : ℝ} {x y : V}
    (h : s ≤ t) (hy : y ∈ cheapClass L c t x) :
    cheapClass L c s y = cheapClass L c s x := by
  ext z
  simp only [cheapClass, mem_filter, mem_univ, true_and]
  apply forall_congr'
  intro U
  apply forall_congr'
  intro hu
  obtain ⟨m, l⟩ := mem_filter.mp hu
  rw [(mem_filter.mp hy).2 U (mem_filter.mpr ⟨m, l.trans h⟩)]

/-- Decompose a union of classes into the distinct classes it contains. -/
private theorem protectingAMultilinearValue_aux_partition
    {V : Type} [DecidableEq V] [Fintype V] (L : Finset (Finset V))
    (c : Finset V → ℝ) (t : ℝ) (A : Finset V)
    (sat : ∀ x ∈ A, cheapClass L c t x ⊆ A)
    (l : (V → 𝕂) →ₗ[𝕂] 𝕂) (hz : ∀ x ∈ A, l (bits 𝕂 (cheapClass L c t x)) = 0) :
    l (bits 𝕂 A) = 0 := by
  let C := cheapClass L c t
  have self (x) : x ∈ C x := by simp [C, cheapClass]
  have eq : bits 𝕂 A = ∑ U ∈ A.image C, bits 𝕂 U := by
    ext x
    simp only [Finset.sum_apply]
    by_cases hx : x ∈ A
    · rw [sum_eq_single_of_mem (C x) (mem_image_of_mem _ hx)]
      · simp [bits, self, hx]
      intro U hu ne
      obtain ⟨y, _, rfl⟩ := mem_image.mp hu
      exact ite_eq_right (fun h ↦ ne (protectingAMultilinearValue_aux_agree le_rfl h).symm)
    · rw [sum_eq_zero, show bits 𝕂 A x = 0 from ite_eq_right hx]
      intro U hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
      exact ite_eq_right (fun h ↦ hx (sat y hy h))
  rw [eq, map_sum]
  exact sum_eq_zero fun _ h ↦ by obtain ⟨x, hx, rfl⟩ := mem_image.mp h; exact hz x hx

private theorem protectingAMultilinearValue_aux_levels
    (T : (Π j, 𝒮 j → 𝕂) →ₘₗ[𝕂] 𝕂)
    (L : (j : Fin d) → Finset (Finset (𝒮 j))) (c : (j : Fin d) → Finset (𝒮 j) → ℝ)
    (hne : T (fun j ↦ bits 𝕂 (univ : Finset (𝒮 j))) ≠ 0) (R : Finset ℝ) :
    ∃ x : ∀ j, 𝒮 j, ∀ t ∈ R, T (fun j ↦ bits 𝕂 (cheapClass (L j) (c j) t (x j))) ≠ 0 := by
  let C := fun j t ↦ cheapClass (L j) (c j) t
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | ne
    · have ex (j : Fin d) : Nonempty (𝒮 j) := by
        by_contra! he
        exact hne (T.map_coord_zero j (by ext x; exact isEmptyElim x))
      exact ⟨fun j ↦ Classical.choice (ex j), by simp⟩
    let t := R.max' ne
    have ht : t ∈ R := max'_mem _ _
    obtain ⟨x, hx⟩ := ih _ (erase_ssubset ht)
    let A := fun j ↦ (univ : Finset (𝒮 j)).filter fun y ↦
      ∀ s ∈ R.erase t, y ∈ C j s (x j)
    have live : T (fun j ↦ bits 𝕂 (A j)) ≠ 0 := by
      rcases (R.erase t).eq_empty_or_nonempty with e | en
      · simpa [A, e] using hne
      let r := (R.erase t).max' en
      have hr : r ∈ R.erase t := max'_mem _ _
      have eq (j) : A j = C j r (x j) := by
        ext y
        refine ⟨fun h ↦ (mem_filter.mp h).2 r hr, fun h ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        intro s hs
        unfold C
        rw [← protectingAMultilinearValue_aux_agree (le_max' _ _ hs) h]
        simp [cheapClass]
      simp_rw [eq]
      exact hx r hr
    have sat (j) (y) (hy : y ∈ A j) : C j t y ⊆ A j := by
      intro z hz
      refine mem_filter.mpr ⟨mem_univ _, fun s hs ↦ ?_⟩
      unfold C
      rw [← protectingAMultilinearValue_aux_agree (le_refl s) ((mem_filter.mp hy).2 s hs),
        ← protectingAMultilinearValue_aux_agree (le_max' R s (mem_of_mem_erase hs)) hz]
      simp [cheapClass]
    obtain ⟨Z, hz, nz⟩ := protectingAMultilinearValue_aux_select T A live
      (fun j U ↦ ∃ y ∈ A j, U = C j t y)
      (fun j l h ↦ protectingAMultilinearValue_aux_partition _ _ _ _ (sat j) l
        (fun y hy ↦ h _ ⟨y, hy, rfl⟩))
    choose y hy eq using hz
    refine ⟨y, fun s hs ↦ ?_⟩
    by_cases e : s = t
    · subst s
      simpa only [eq, C] using nz
    have hr := mem_erase.mpr ⟨e, hs⟩
    have same (j) := protectingAMultilinearValue_aux_agree (le_refl s) ((mem_filter.mp (hy j)).2 s hr)
    simp_rw [same]
    exact hx s hr

end

/-- Lemma P.2 (Protecting a multilinear value). If T is nonzero on the full sets,
one point per coordinate suffices. For any tuple H with Hⱼ ∈ 𝒵ⱼ containing the
selected point in slot j, we can find submembers on which T is nonzero. Their
costs are at most three times the largest cost among the endpoints and the Hⱼ.
For d > 0 the finite suprema are maxima.
For d = 0 the unique empty tuple satisfies all coordinate conditions and retains
the given nonzero value of T. -/
theorem protectingAMultilinearValue (𝕂 : Type*) [Field 𝕂] (d : ℕ)
    (𝒮 : Fin d → Type) [∀ j, Fintype (𝒮 j)] [∀ j, DecidableEq (𝒮 j)]
    (T : (Π j, 𝒮 j → 𝕂) →ₘₗ[𝕂] 𝕂)
    (𝒵 : (j : Fin d) → Finset (Finset (𝒮 j))) (c : (j : Fin d) → Finset (𝒮 j) → ℝ)
    (hc : ∀ j, Cost (𝒵 j) (c j)) (hne : T (fun j ↦ bits 𝕂 (univ : Finset (𝒮 j))) ≠ 0) :
    let t₀ := ⨆ j, max (c j ∅) (c j univ)
    ∃ x : (j : Fin d) → 𝒮 j, ∀ H : (j : Fin d) → Finset (𝒮 j),
      (∀ j, H j ∈ 𝒵 j ∧ x j ∈ H j) →
      ∃ Z : (j : Fin d) → Finset (𝒮 j),
        (∀ j, Z j ∈ 𝒵 j ∧ Z j ⊆ H j ∧ c j (Z j) ≤ 3 * max t₀ (⨆ k, c k (H k))) ∧
        T (fun j ↦ bits 𝕂 (Z j)) ≠ 0 := by
  intro t₀
  let level (H : ∀ j, Finset (𝒮 j)) := max t₀ (⨆ j, c j (H j))
  obtain ⟨x, hx⟩ := protectingAMultilinearValue_aux_levels T 𝒵 c hne (univ.image level)
  refine ⟨x, fun H hH ↦ ?_⟩
  let t := level H
  refine protectingAMultilinearValue_aux_select T _ (hx t (mem_image_of_mem _ (mem_univ H)))
    (fun j Z ↦ Z ∈ 𝒵 j ∧ Z ⊆ H j ∧ c j Z ≤ 3*t) ?_
  intro j l hz
  have ht : max (c j ∅) (c j univ) ≤ t :=
    (le_ciSup (Set.finite_range (fun i ↦ max (c i ∅) (c i univ))).bddAbove j).trans (le_max_left _ _)
  have hh : c j (H j) ≤ t :=
    (le_ciSup (Set.finite_range (fun i ↦ c i (H i))).bddAbove j).trans (le_max_right _ _)
  let mask : (𝒮 j → 𝕂) →ₗ[𝕂] (𝒮 j → 𝕂) :=
    { toFun := fun v i ↦ if i ∈ H j then v i else 0
      map_add' := by intros; ext i; by_cases h : i ∈ H j <;> simp [h]
      map_smul' := by intros; ext i; by_cases h : i ∈ H j <;> simp [h] }
  have eq (Z) : mask (bits 𝕂 Z) = bits 𝕂 (Z ∩ H j) := by
    ext i; by_cases h : i ∈ H j <;> simp [mask, bits, h]
  have kill : Submodule.span 𝕂 (bits 𝕂 '' (↑(cheap (𝒵 j) (c j) (2*t)) : Set _)) ≤
      LinearMap.ker (l.comp mask) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Z, hZ, rfl⟩
    obtain ⟨m, bound⟩ := mem_filter.mp hZ
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, eq]
    refine hz _ ⟨(hc j).ring.closed.inter m (hH j).1, inter_subset_right, ?_⟩
    linarith only [hh, bound, (hc j).submodular m (hH j).1,
      (hc j).nonneg _ ((hc j).ring.closed.union m (hH j).1)]
  have sub : cheapClass (𝒵 j) (c j) t (x j) ⊆ H j :=
    fun _ hy ↦ ((mem_filter.mp hy).2 _ (mem_filter.mpr ⟨(hH j).1, hh⟩)).mpr (hH j).2
  have van := LinearMap.mem_ker.mp (kill (classesOfCheapSets _ _ _ (hc j) _ ht 𝕂 (x j)))
  rwa [LinearMap.comp_apply, eq, inter_eq_left.mpr sub] at van

/-- Transfer the reward, its signs, its upper bound, and one specified
lower bound to the rational formulation of the block lemmas. -/
private theorem primaryTest_aux_reward {E : Type} [Fintype E] [DecidableEq E]
    {L : Finset (Finset E)} {F : Finset E → ℝ} (r : Reward L F) (q : ℕ) :
    ∃ (G : Finset E → ℚ) (R : ℚ), PolyHit.Reward L G ∧ (∀ X, 0 < G X ↔ 0 < F X) ∧
      0 ≤ R ∧ (∀ X ∈ L, G X ≤ R) ∧
      (∀ B X, G B - (q:ℚ) * R ≤ G X → F B - (q:ℝ) * M L F ≤ F X) := by
  obtain ⟨f, cmp⟩ := classesOfCheapSets_aux_specialize
  let U := M L F
  have sup : ∀ᶠ n in atTop, ∀ X Y, f n (F X + F Y) ≤ f n (F (X ∩ Y) + F (X ∪ Y)) ↔
      F X + F Y ≤ F (X ∩ Y) + F (X ∪ Y) :=
    eventually_all.mpr fun _ ↦ eventually_all.mpr fun _ ↦ cmp _ _
  obtain ⟨n, sm, sign, cap, low⟩ := (sup.and ((eventually_all.mpr fun X ↦ cmp (F X) 0).and
    ((eventually_all.mpr fun X ↦ cmp (F X) U).and
    (eventually_all.mpr fun B ↦ eventually_all.mpr fun X ↦ cmp (F B - (q:ℝ)*U) (F X))))).exists
  simp only [map_add] at sm
  simp only [map_zero] at sign
  have bound (X) (h : X ∈ L) := (cap X).mpr (intersectionAndUnionRewards_aux_cap h)
  refine ⟨fun X ↦ f n (F X), f n U,
    ⟨r.empty, r.ring.closed.union, r.ring.closed.inter, by rw [r.zero, map_zero],
      fun _ _ x y ↦ (sm _ _).mpr (r.supermodular.reward x y)⟩, ?_,
    by simpa [r.zero] using bound _ r.empty, bound, ?_⟩
  · exact fun X ↦ by simpa only [not_le] using not_congr (sign X)
  intro B X hx
  apply (low B X).mp
  rwa [map_sub, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

private theorem primaryTest_aux_large {E : Type} [Fintype E] [DecidableEq E]
    {L : Finset (Finset E)} {F : Finset E → ℝ} {G : Finset E → ℚ}
    (hz : F ∅ = 0) (sign : ∀ X, 0 < G X ↔ 0 < F X) (n : ℕ) :
    n ≤ τ L F ↔ PolyHit.Large L G n := by
  rw [le_tau_iff_large hz]
  have eq (S) : (0 : ℚ) < (if 0 < F S then 1 else 0) ↔ 0 < F S := by
    by_cases h : 0 < F S <;> simp [h]
  simp only [PolyHit.Large, sign, eq]

/-- The product of the secondary primes annihilates the vector of
secondary values and is coprime to the primary prime. The additive
escape bound therefore applies, including for the empty product. -/
private theorem primaryTest_aux_escape (p : Parameters) (d : ℕ) :
    PolyHit.Escape (ZMod p.p) (∀ i, ZMod (p.primes i)) d (univ.sup p.degrees) := by
  let _ : Fact p.p.Prime := ⟨p.prime⟩
  let _ : ∀ i, NeZero (p.primes i) := fun i ↦ ⟨(p.secondaryPrime i).ne_zero⟩
  refine PolyHit.coprimeEscape (p := p.p) (q := ∏ i, p.primes i)
    (Nat.coprime_prod_right_iff.mpr fun i _ ↦
      (Nat.coprime_primes p.prime (p.secondaryPrime i)).mpr (p.other i).symm)
    (fun x ↦ by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]) ?_ (PolyHit.returnAll _ _)
  intro x
  funext i
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_prod_of_mem _ (mem_univ i)), zero_mul]

/-- Equation (P.3) (Primary test condition). This is the hypothesis of
Proposition P.3 included in admissibility. The primary value vanishes at ∅ and
is one at every positive member passing all the secondary tests. -/
theorem primaryTestCondition (params : Parameters) (d : ℕ) (E : Type) [Fintype E]
    [DecidableEq E] (D : TestData E params) (hD : Admissible D d) :
    value D.a ∅ = 0 ∧ ∀ S ∈ D.L, 0 < D.𝔉 S → D.Passes S → value D.a S = 1 := by
  exact ⟨hD.vanishes, hD.detects⟩

private theorem primaryTest_aux_tests {p : Parameters} {E : Type} [Fintype E] [DecidableEq E]
    {D : TestData E p} {d : ℕ} (h : Admissible D d)
    {G : Finset E → ℚ} (sign : ∀ X, 0 < G X ↔ 0 < D.𝔉 X) :
    let g := fun X i ↦ value (D.P i) X
    PolyHit.Degree d (value D.a) ∧ PolyHit.Degree (univ.sup p.degrees) g ∧
      PolyHit.FixedOn D.L G (value D.a) g 1 := by
  let _ : Fact p.p.Prime := ⟨p.prime⟩
  obtain ⟨zero, detects⟩ := primaryTestCondition p d E D h
  refine ⟨⟨D.a, h.primaryDegree, fun _ ↦ rfl⟩, ?_, ⟨by rw [zero]; exact zero_ne_one, ?_⟩⟩
  · refine ⟨fun X i ↦ D.P i X, fun X hX ↦ funext fun i ↦
      h.secondaryDegree i X ((Finset.le_sup (f := p.degrees) (mem_univ i)).trans_lt hX), ?_⟩
    intro S
    funext i
    simp [value, PolyHit.evaluate]
  intro X hX pos same
  apply detects X hX ((sign X).mp pos)
  exact fun i e ↦ h.passesEmpty i ((congrFun same i).symm.trans e)

/-- Proposition P.3 (Primary test). For each primary degree d the transversal
number of admissible data is bounded in terms of d, the primes and the secondary
degrees alone. The condition on positive sets is (P.3). -/
theorem primaryTest (params : Parameters) (d : ℕ) :
    ∃ ϱ : ℕ, PrimaryBound params d ϱ := by
  obtain ⟨n, escape⟩ := primaryTest_aux_escape params d
  refine ⟨n, fun E _ _ D h ↦ ?_⟩
  obtain ⟨G, _, r, sign, _⟩ := primaryTest_aux_reward h.reward 0
  obtain ⟨df, dg, fixed⟩ := primaryTest_aux_tests h sign
  exact le_of_not_ge fun big ↦ escape r df dg fixed
    ((primaryTest_aux_large h.reward.zero sign n).mp big)

/-- A surviving top difference meets each slot exactly once. Index the
survivors by the ordered tuples used in the definition of the form. -/
private theorem oneBlock_aux_top {E : Type} [DecidableEq E] [Fintype E] {p d : ℕ}
    {a : Finset E → ZMod p} (ha : DegreeAtMost d a) {D : Fin d → Finset E}
    (apart : PolyHit.Apart univ D) :
    T a D = PolyHit.top (value a) D := by
  let U := univ.biUnion D
  let valid := fun v : Fin d → E ↦ Function.Injective v ∧ ∀ i, v i ∈ D i
  have inj {v : Fin d → E} (h : ∀ i, v i ∈ D i) : Function.Injective v := by
    intro i j e
    by_contra ne
    exact disjoint_left.mp (apart _ (mem_univ i) _ (mem_univ j) ne) (h i) (e.symm ▸ h j)
  have key {v w : Fin d → E} (hv : valid v) (hw : valid w) (eq : univ.image v = univ.image w) :
      v = w := by
    funext i
    obtain ⟨j, _, h⟩ := mem_image.mp (eq ▸ mem_image_of_mem v (mem_univ i) : v i ∈ univ.image w)
    have e : j = i := by
      by_contra ne
      exact disjoint_left.mp (apart _ (mem_univ j) _ (mem_univ i) ne) (hw.2 j) (h.symm ▸ hv.2 i)
    exact h.symm.trans (congrArg w e)
  change _ = PolyHit.sieve (PolyHit.evaluate a) univ U D
  rw [PolyHit.sift, ← sum_filter]
  let R := U.powerset.filter (PolyHit.Hits univ D)
  have cut : ∑ S ∈ R.filter (fun S ↦ S.card ≤ d), a S = ∑ S ∈ R, a S :=
    sum_subset (filter_subset _ _) fun S h hn ↦ ha S
      (lt_of_not_ge fun le ↦ hn (mem_filter.mpr ⟨h, le⟩))
  refine Eq.trans ?_ cut
  apply sum_bij (fun v _ ↦ univ.image v)
  · intro v hv
    obtain ⟨_, h, mem⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, ?_⟩
    · exact image_subset_iff.mpr fun i hi ↦ mem_biUnion.mpr ⟨i, hi, mem i⟩
    · exact fun i hi ↦ ⟨v i, mem_image_of_mem v hi, mem i⟩
    simp [card_image_of_injective _ h]
  · exact fun _ hv _ hw ↦ key (mem_filter.mp hv).2 (mem_filter.mp hw).2
  · intro S hS
    obtain ⟨mem, bd⟩ := mem_filter.mp hS
    have hit : PolyHit.Hits univ D S := (mem_filter.mp mem).2
    choose v h using fun i ↦ hit i (mem_univ i)
    have ok := inj (fun i ↦ (h i).2)
    refine ⟨v, mem_filter.mpr ⟨mem_univ _, ok, fun i ↦ (h i).2⟩,
      eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ ↦ (h i).1) ?_⟩
    simpa [card_image_of_injective _ ok] using bd
  · exact fun _ _ ↦ rfl

section
open Shared.PolyHit
open MvPolynomial in
private theorem oneBlock_aux_polynomial {n p d : ℕ} [Fact p.Prime] {f : Finset (Fin n) → ZMod p}
    (hd : Degree d f) :
    ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ d ∧ ∀ S, SignedCycles.test P S = f S := by
  obtain ⟨w, hw, he⟩ := hd
  let A := (univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card ≤ d)
  refine ⟨∑ I ∈ A, C (w I) * ∏ i ∈ I, X i, totalDegree_finsetSum_le ?_, ?_⟩
  · intro I hI
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa only [totalDegree_X, sum_const, smul_eq_mul, mul_one] using (mem_filter.mp hI).2
  intro S
  rw [he, evaluate_short hw]
  simp only [SignedCycles.test, map_sum, map_mul, eval_C, map_prod, eval_X]
  apply sum_congr rfl
  intro I _
  by_cases h : I ⊆ S
  · rw [ite_eq_left h, prod_eq_one (fun i hi ↦ ite_eq_left (h hi)), mul_one]
  obtain ⟨i, hi, miss⟩ := not_subset.mp h
  rw [ite_eq_right h, prod_eq_zero hi (ite_eq_right miss), mul_zero]

private theorem oneBlock_aux_common {p : Parameters} {d n : ℕ} (big : n₀ p d ≤ n)
    {f : Finset (Fin n) → ZMod p.p} (df : Degree d f)
    {g : ∀ i, Finset (Fin n) → ZMod (p.primes i)} (dg : ∀ i, Degree (p.degrees i) (g i)) :
    ∃ X, X.Nonempty ∧ f X = f ∅ ∧ ∀ i, g i X = g i ∅ := by
  let r : Fin (p.n+1) → ℕ := Fin.cons p.p p.primes
  let b := max d (univ.sup p.degrees)
  have hp : ∀ i, (r i).Prime := by
    intro i; cases i using Fin.cases with
    | zero => exact p.prime
    | succ j => exact p.secondaryPrime j
  have hn : SignedCycles.cubeBound r b 1 ≤ n := by
    simpa only [SignedCycles.cubeBound, r, List.ofFn_cons, n₀, b] using big
  let h : ∀ i, Finset (Fin n) → ZMod (r i) :=
    Fin.cases (motive := fun i ↦ Finset (Fin n) → ZMod (r i)) f g
  have dh (i) : Degree b (h i) := by
    cases i using Fin.cases with
    | zero => exact df.weaken (le_max_left _ _)
    | succ j => exact (dg j).weaken ((Finset.le_sup (f := p.degrees) (mem_univ j)).trans
        (le_max_right _ _))
  let _ : ∀ i, Fact (r i).Prime := fun i ↦ ⟨hp i⟩
  choose P deg ev using fun i ↦ oneBlock_aux_polynomial (dh i)
  obtain ⟨X, ne, eq⟩ := commonValuesOnTheCube r hp b 1 n hn (fun _ ↦ 1) (fun _ ↦ le_rfl)
    (fun i _ ↦ P i) (fun i _ ↦ deg i)
  have same i : h i X = h i ∅ := (ev i X).symm.trans ((eq i 0).trans (ev i ∅))
  exact ⟨X, ne, same 0, fun i ↦ same i.succ⟩

private theorem oneBlock_aux_switch {p : Parameters} {d : ℕ} {V : Type} [DecidableEq V]
    [Fintype V] (P : Finset V) (big : n₀ p d ≤ P.card)
    {f : Finset V → ZMod p.p} (df : Degree d f)
    {g : ∀ i, Finset V → ZMod (p.primes i)} (dg : ∀ i, Degree (p.degrees i) (g i)) :
    ∃ X ⊆ P, X.Nonempty ∧ f X = f ∅ ∧ ∀ i, g i X = g i ∅ := by
  let e : Fin P.card ≃ ↥P := (Fintype.equivFinOfCardEq (by simp)).symm
  let a := fun i ↦ (e i).val
  let u := fun X : Finset (Fin P.card) ↦ X.image a
  have unary : UnaryMap u := by
    intro v
    by_cases hv : v ∈ P
    · obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
      have ev : v = a i := (congrArg Subtype.val hi).symm
      have ai : Function.Injective a := fun _ _ he ↦ e.injective (Subtype.ext he)
      exact ⟨{i}, by simp, fun X Y same ↦ by
        rw [ev]; simpa only [u, mem_image, ai.eq_iff, exists_eq_right] using
          same i (mem_singleton_self i)⟩
    have out (X) : v ∉ u X := by
      intro h
      obtain ⟨j, _, rfl⟩ := mem_image.mp h
      exact hv (e j).property
    exact ⟨∅, by simp, fun X Y _ ↦ iff_of_false (out X) (out Y)⟩
  obtain ⟨X, ne, eq, same⟩ := oneBlock_aux_common big (substitution df unary)
    (g := fun i X ↦ g i (u X)) (fun i ↦ substitution (dg i) unary)
  exact ⟨u X, image_subset_iff.mpr (fun i _ ↦ (e i).property), ne.image a,
    by simpa [u] using eq, fun i ↦ by simpa [u] using same i⟩

variable {V : Type} [DecidableEq V] {L R : Finset (Finset V)} {B P : Finset V}
  {F : Finset V → ℚ} {M : ℚ}

/-- A minimal cover of the omitted vertices chooses one representative
of each maximal omitted profile. -/
private structure oneBlock_aux_Frontier (R : Finset (Finset V)) (B P : Finset V) : Prop where
  omitted : P ⊆ sky R \ B
  cover : ∀ x ∈ sky R \ B, ∃ p ∈ P, higher R x p
  unique : ∀ p ∈ P, ∀ q ∈ P, higher R p q → p = q

private theorem oneBlock_aux_frontier (R : Finset (Finset V)) (B : Finset V) :
    ∃ P, oneBlock_aux_Frontier R B P := by
  let T := sky R \ B
  let covers (P : Finset V) := ∀ x ∈ T, ∃ p ∈ P, higher R x p
  let C := T.powerset.filter covers
  have self : T ∈ C := mem_filter.mpr
    ⟨mem_powerset_self _, fun x hx ↦ ⟨x, hx, higher.refl R x⟩⟩
  obtain ⟨P, hp, least⟩ := C.exists_min_image card ⟨T, self⟩
  obtain ⟨sub, cover⟩ := mem_filter.mp hp
  refine ⟨P, mem_powerset.mp sub, cover, ?_⟩
  intro p hp q hq le
  by_contra ne
  apply (card_erase_lt_of_mem hp).not_ge (least (P.erase p) ?_)
  refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)), ?_⟩
  intro x hx
  obtain ⟨y, hy, xy⟩ := cover x hx
  by_cases eq : y = p
  · subst y
    exact ⟨q, mem_erase.mpr ⟨Ne.symm ne, hq⟩, xy.trans le⟩
  exact ⟨y, mem_erase.mpr ⟨eq, hy⟩, xy⟩

private def oneBlock_aux_enlarge (R : Finset (Finset V)) (B P S : Finset V) :=
  B ∪ (sky R).filter fun x ↦ ∃ p ∈ P, p ∈ S ∧ higher R p x

private theorem oneBlock_aux_enlarged_up (up : Up R B) (P S : Finset V) :
    Up R (oneBlock_aux_enlarge R B P S) := by
  apply up.union
  refine ⟨filter_subset _ _, ?_⟩
  intro x hx y xy
  obtain ⟨mem, p, hp, ps, px⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(up_sky R).2 x mem y xy, p, hp, ps, px.trans xy⟩

/-- Each vertex outside the upset can be added by at most one switch. -/
private theorem oneBlock_aux_unary (h : oneBlock_aux_Frontier R B P) :
    UnaryMap (oneBlock_aux_enlarge R B P) := by
  intro x
  by_cases hx : x ∈ B
  · exact ⟨∅, by simp, fun X Y _ ↦ by simp [oneBlock_aux_enlarge, hx]⟩
  by_cases mem : x ∈ sky R
  · obtain ⟨q, hq, xq⟩ := h.cover x (mem_sdiff.mpr ⟨mem, hx⟩)
    have test (S : Finset V) :
        x ∈ oneBlock_aux_enlarge R B P S ↔ q ∈ S ∧ higher R q x := by
      constructor
      · intro xs
        obtain ⟨_, p, hp, ps, px⟩ := mem_filter.mp ((mem_union.mp xs).resolve_left hx)
        have eq := h.unique p hp q hq (px.trans xq)
        exact eq ▸ (show p ∈ S ∧ higher R p x from ⟨ps, px⟩)
      exact fun H ↦ mem_union.mpr (.inr (mem_filter.mpr ⟨mem, q, hq, H⟩))
    refine ⟨{q}, by simp, fun X Y agree ↦ ?_⟩
    rw [test, test, agree q (mem_singleton_self _)]
  exact ⟨∅, by simp, fun X Y _ ↦ by simp [oneBlock_aux_enlarge, mem]⟩

private def oneBlock_aux_retained (R : Finset (Finset V)) (P : Finset V) :=
  (sky R).filter fun x ↦ ∀ p ∈ P, ¬ higher R x p

private theorem oneBlock_aux_retained_eq (up : Up R B) (h : oneBlock_aux_Frontier R B P) :
    oneBlock_aux_retained R P = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨mem, avoid⟩ := mem_filter.mp hx
    by_contra miss
    obtain ⟨p, hp, xp⟩ := h.cover x (mem_sdiff.mpr ⟨mem, miss⟩)
    exact avoid p hp xp
  intro hx
  exact mem_filter.mpr ⟨up.1 hx, fun p hp xp ↦
    (mem_sdiff.mp (h.omitted hp)).2 (up.2 x hx p xp)⟩

private theorem oneBlock_aux_real (h : PolyHit.Reward L F) :
    Transversal.Reward L (fun X ↦ (F X : ℝ)) := by
  refine ⟨⟨fun _ x _ y ↦ h.union x y, fun _ x _ y ↦ h.inter x y⟩, h.empty, ?_, by simp [h.zero]⟩
  intro X Y hx hy
  simp only [Pi.neg_apply, ← neg_add, neg_le_neg_iff]
  exact_mod_cast h.sup hx hy

/-- Apply the union lemma to the minimal positive sets of the specialized
reward. The empty set is a competitor contained in every union. -/
private theorem oneBlock_aux_union [Fintype V] (h : PolyHit.Reward L F)
    {T : Finset (Finset V)} (ht : T ⊆ rows L F) :
    sky T ∈ L ∧ 0 ≤ F (sky T) := by
  have r := oneBlock_aux_real h
  have minimal : ∀ X ∈ T, CongruencySubmodular.Transversals.MinimalPositive L
      (fun Z ↦ (F Z : ℝ)) X := by
    intro X hx
    obtain ⟨m, pos, least⟩ := mem_rows.mp (ht hx)
    refine ⟨⟨m, by change (0 : ℝ) < (F X : ℝ); exact_mod_cast pos⟩, fun Y hy sub ↦ ?_⟩
    by_contra miss
    exact hy.2.not_ge (by change (F Y : ℝ) ≤ 0; exact_mod_cast least Y hy.1 ⟨sub, miss⟩)
  obtain ⟨mem, top, _⟩ := CongruencySubmodular.unionsOfMinimalPositiveSets V L
    r.ring r.empty _ r.supermodular r.zero T minimal
  have score : (F ∅ : ℝ) ≤ (F (sky T) : ℝ) := top _ r.empty (empty_subset _)
  rw [h.zero] at score
  exact ⟨mem, by exact_mod_cast score⟩

private theorem oneBlock_aux_meet [Fintype V] (h : PolyHit.Reward L F) (cap : ∀ X ∈ L, F X ≤ M)
    {X Y : Finset V} (hx : X ∈ L) (hy : Y ∈ L) :
    F X + F Y - M ≤ F (X ∩ Y) := by
  have hu : Transversal.M L (fun S ↦ (F S : ℝ)) ≤ (M : ℝ) := by
    refine csSup_le ⟨_, X, hx, rfl⟩ ?_
    rintro _ ⟨S, hs, rfl⟩
    change (F S : ℝ) ≤ M
    exact_mod_cast cap S hs
  have meet := (intersectionAndUnionRewards V L _ (oneBlock_aux_real h) X Y hx hy).1
  exact_mod_cast (sub_le_sub_left hu _).trans meet

private theorem oneBlock_aux_price [Fintype V] (h : PolyHit.Reward L F)
    (cap : ∀ X ∈ L, F X ≤ M) (P : Finset V) :
    oneBlock_aux_retained (rows L F) P ∈ L ∧
      -(P.card : ℚ) * M ≤ F (oneBlock_aux_retained (rows L F) P) := by
  induction P using Finset.induction_on with
  | empty => simpa [oneBlock_aux_retained] using oneBlock_aux_union h (Subset.refl (rows L F))
  | @insert p P fresh ih =>
    have eq : oneBlock_aux_retained (rows L F) (insert p P) =
        oneBlock_aux_retained (rows L F) P ∩ outside (rows L F) p := by
      ext x
      simp [oneBlock_aux_retained, and_left_comm, and_comm]
    rw [eq, card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one]
    obtain ⟨mem, nonneg⟩ := oneBlock_aux_union h (T := (rows L F).filter (p ∉ ·)) (filter_subset _ _)
    refine ⟨h.inter ih.1 mem, ?_⟩
    unfold outside
    linarith only [oneBlock_aux_meet h cap ih.1 mem, ih.2, nonneg]

private theorem oneBlock_aux_maximal {p : Parameters} {d : ℕ} [Fintype V]
    {D : TestData V p} (hD : Admissible D d)
    (h : PolyHit.Reward D.L F) (cap : ∀ X ∈ D.L, F X ≤ M) :
    ∃ B P : Finset V,
      Maximal (fun S ↦ Up (rows D.L F) S ∧ value D.a S = 0 ∧ D.Passes S) B ∧
      oneBlock_aux_Frontier (rows D.L F) B P ∧
      -(P.card : ℚ) * M ≤ F B ∧ P.card < n₀ p d ∧
      ∀ X ∈ rows D.L F, Disjoint X P → X ⊆ B := by
  let R := rows D.L F
  let C := D.L.filter fun B ↦ Up R B ∧ value D.a B = 0 ∧ D.Passes B
  have zero := (primaryTestCondition p d V D hD).1
  have empty : ∅ ∈ C := mem_filter.mpr ⟨h.empty, by simp [Up], zero, hD.passesEmpty⟩
  obtain ⟨B, hb, largest⟩ := C.exists_max_image card ⟨∅, empty⟩
  obtain ⟨_, up, val, sec⟩ := mem_filter.mp hb
  obtain ⟨P, hp⟩ := oneBlock_aux_frontier R B
  have small : P.card < n₀ p d := by
    by_contra! big
    have df : Degree d (value D.a) := ⟨D.a, hD.primaryDegree, fun _ ↦ rfl⟩
    have dg i : Degree (p.degrees i) (value (D.P i)) :=
      ⟨D.P i, hD.secondaryDegree i, fun _ ↦ rfl⟩
    obtain ⟨S, sub, ne, same, other⟩ := oneBlock_aux_switch P big
      (substitution df (oneBlock_aux_unary hp))
      (g := fun i X ↦ value (D.P i) (oneBlock_aux_enlarge R B P X))
      (fun i ↦ substitution (dg i) (oneBlock_aux_unary hp))
    have eq : oneBlock_aux_enlarge R B P ∅ = B := by simp [oneBlock_aux_enlarge]
    have raised := oneBlock_aux_enlarged_up up P S
    have good : oneBlock_aux_enlarge R B P S ∈ C :=
      mem_filter.mpr ⟨h.up_mem raised, raised, same.trans ((congrArg (value D.a) eq).trans val),
        fun i hz ↦ sec i (((other i).trans (congrArg (value (D.P i)) eq)).symm.trans hz)⟩
    have back : B = oneBlock_aux_enlarge R B P S :=
      eq_of_subset_of_card_le subset_union_left (largest _ good)
    obtain ⟨x, hx⟩ := ne
    obtain ⟨mem, miss⟩ := mem_sdiff.mp (hp.omitted (sub hx))
    apply miss
    rw [back]
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem, x, sub hx, hx, higher.refl _ _⟩))
  refine ⟨B, P, ⟨⟨up, val, sec⟩, ?_⟩, hp, ?_, small, ?_⟩
  · intro S hs sub
    have good : S ∈ C := mem_filter.mpr ⟨h.up_mem hs.1, hs⟩
    exact (eq_of_subset_of_card_le sub (largest S good)).ge
  · have bd := (oneBlock_aux_price h cap P).2
    rwa [oneBlock_aux_retained_eq up hp] at bd
  intro X hx dis x mem
  by_contra miss
  obtain ⟨p, hP, xp⟩ := hp.cover x (mem_sdiff.mpr ⟨mem_sky.mpr ⟨X, hx, mem⟩, miss⟩)
  exact disjoint_left.mp dis (xp X hx mem) hP

end

section
open Shared.PolyHit

variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {L R : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
  {B : Finset V} {u : I → V}

private def oneBlock_aux_cut (B : Finset V) (g : I → Finset V) (A : Finset I) :=
  B.filter fun x ↦ ∀ i ∈ A, x ∈ g i

omit [DecidableEq I] in
private theorem oneBlock_aux_cut_mem {x : V} {g : I → Finset V} {A : Finset I} :
    x ∈ oneBlock_aux_cut B g A ↔ x ∈ B ∧ ∀ i ∈ A, x ∈ g i := mem_filter

omit [DecidableEq V] in
private theorem oneBlock_aux_cone_mem {r : V → V → Prop} {x y : V} :
    x ∈ cone r B y ↔ x ∈ B ∧ r x y := by simp only [cone, mem_filter]

omit [DecidableEq V] in
private theorem oneBlock_aux_cell_mem {r : V → V → Prop} {x y : V} :
    x ∈ cell r B y ↔ x ∈ B ∧ r x y ∧ r y x := by simp only [cell, mem_filter]

private theorem oneBlock_aux_cut_price [Fintype V] (h : PolyHit.Reward L F) (cap : ∀ X ∈ L, F X ≤ M)
    (base : B ∈ L) (g : I → Finset V) (ok : ∀ i, g i ∈ L ∧ 0 ≤ F (g i))
    (A : Finset I) :
    oneBlock_aux_cut B g A ∈ L ∧ F B - A.card * M ≤ F (oneBlock_aux_cut B g A) := by
  induction A using Finset.induction_on with
  | empty => simp [oneBlock_aux_cut, base]
  | @insert i A hi ih =>
    have eq : oneBlock_aux_cut B g (insert i A) = oneBlock_aux_cut B g A ∩ g i := by
      ext x
      simp [oneBlock_aux_cut, and_left_comm, and_comm]
    rw [eq, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    obtain ⟨mem, nonneg⟩ := ok i
    refine ⟨h.inter ih.1 mem, ?_⟩
    linarith only [ih.2, oneBlock_aux_meet h cap ih.1 mem, nonneg]

variable [Fintype I]

/-- Index the exclusions by unordered pairs. This charges each pair once. -/
private def oneBlock_aux_outsideAny (R : Finset (Finset V)) (u : I → V) (J : Finset I) :=
  sky (R.filter fun Q ↦ ∃ j ∈ J, u j ∉ Q)

omit [Fintype I] [DecidableEq I] in
private theorem oneBlock_aux_outsideAny_mem {J : Finset I} {x : V} :
    x ∈ oneBlock_aux_outsideAny R u J ↔ ∃ j ∈ J, ¬ higher R x (u j) := by
  constructor
  · intro h
    obtain ⟨Q, hQ, hx⟩ := mem_sky.mp h
    obtain ⟨hr, j, hj, miss⟩ := mem_filter.mp hQ
    exact ⟨j, hj, fun h ↦ miss (h Q hr hx)⟩
  rintro ⟨j, hj, h⟩
  obtain ⟨Q, hQ, hx⟩ := mem_sky.mp (mem_outside.mpr h)
  obtain ⟨hr, miss⟩ := mem_filter.mp hQ
  exact mem_sky.mpr ⟨Q, mem_filter.mpr ⟨hr, j, hj, miss⟩, hx⟩

private def oneBlock_aux_core (R : Finset (Finset V)) (B : Finset V) (u : I → V) :=
  oneBlock_aux_cut B (oneBlock_aux_outsideAny R u) (univ.powersetCard 2)

private theorem oneBlock_aux_core_mem {x : V} :
    x ∈ oneBlock_aux_core R B u ↔ x ∈ B ∧ ∀ i j, higher R x (u i) → higher R x (u j) → i = j := by
  constructor
  · intro hx
    obtain ⟨xb, ok⟩ := oneBlock_aux_cut_mem.mp hx
    refine ⟨xb, fun i j hi hj ↦ ?_⟩
    by_contra ne
    obtain ⟨k, hk, hn⟩ := oneBlock_aux_outsideAny_mem.mp
      (ok {i,j} (mem_powersetCard.mpr ⟨subset_univ _, by simp [ne]⟩))
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hn hi
    · exact hn hj
  rintro ⟨xb, ok⟩
  refine oneBlock_aux_cut_mem.mpr ⟨xb, ?_⟩
  intro J hJ
  obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hJ).2
  apply oneBlock_aux_outsideAny_mem.mpr
  by_cases hi : higher R x (u i)
  · exact ⟨j, by simp, fun hj ↦ ne (ok i j hi hj)⟩
  exact ⟨i, by simp, hi⟩

private theorem oneBlock_aux_core_price [Fintype V] (h : PolyHit.Reward L F) (cap : ∀ X ∈ L, F X ≤ M)
    (base : B ∈ L) (u : I → V) :
    let T := oneBlock_aux_core (rows L F) B u
    T ∈ L ∧ F B - ((Fintype.card I).choose 2 : ℚ) * M ≤ F T := by
  have ok (J : Finset I) : oneBlock_aux_outsideAny (rows L F) u J ∈ L ∧
      0 ≤ F (oneBlock_aux_outsideAny (rows L F) u J) :=
    oneBlock_aux_union h (T := (rows L F).filter (fun Q ↦ ∃ j ∈ J, u j ∉ Q)) (filter_subset _ _)
  simpa only [oneBlock_aux_core, card_powersetCard, card_univ] using
    oneBlock_aux_cut_price h cap base (oneBlock_aux_outsideAny (rows L F) u) ok (univ.powersetCard 2)

private def oneBlock_aux_slots (R : Finset (Finset V)) (B : Finset V) (u : I → V) (i : I) :=
  cone (higher R) (oneBlock_aux_core R B u) (u i)

omit [DecidableEq I] in
private theorem oneBlock_aux_slot_mem {x : V} {i : I} :
    x ∈ oneBlock_aux_slots R B u i ↔ x ∈ oneBlock_aux_core R B u ∧ higher R x (u i) := by
  exact oneBlock_aux_cone_mem

private theorem oneBlock_aux_cut_eq (v : I → V) (below : ∀ i, higher R (v i) (u i)) (A : Finset I) :
    B \ ((B \ oneBlock_aux_core R B u) ∪
        A.biUnion (fun i ↦ cone (higher R) (oneBlock_aux_slots R B u i) (v i))) =
      oneBlock_aux_cut (oneBlock_aux_core R B u) (fun i ↦ outside R (v i)) A := by
  ext x
  constructor
  · intro hx
    obtain ⟨xb, avoid⟩ := mem_sdiff.mp hx
    have xc : x ∈ oneBlock_aux_core R B u := by
      by_contra hn
      exact avoid (mem_union_left _ (mem_sdiff.mpr ⟨xb, hn⟩))
    refine oneBlock_aux_cut_mem.mpr ⟨xc, fun i hi ↦ mem_outside.mpr fun step ↦ ?_⟩
    exact avoid (mem_union_right _ (mem_biUnion.mpr ⟨i, hi,
      oneBlock_aux_cone_mem.mpr ⟨oneBlock_aux_slot_mem.mpr ⟨xc, step.trans (below i)⟩, step⟩⟩))
  intro hx
  obtain ⟨xc, avoid⟩ := oneBlock_aux_cut_mem.mp hx
  refine mem_sdiff.mpr ⟨(oneBlock_aux_core_mem.mp xc).1, ?_⟩
  intro removed
  rcases mem_union.mp removed with bad | bad
  · exact (mem_sdiff.mp bad).2 xc
  obtain ⟨i, hi, down⟩ := mem_biUnion.mp bad
  exact mem_outside.mp (avoid i hi) (oneBlock_aux_cone_mem.mp down).2

private theorem oneBlock_aux_profileCones :
  ∀ {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
    {B : Finset V} {u : I → V},
    PolyHit.Reward L F → 0 ≤ M → (∀ X ∈ L, F X ≤ M) →
    Up (rows L F) B → (∀ i, u i ∈ B) →
    (∀ i j, higher (rows L F) (u i) (u j) → i = j) →
    ∃ (O : Finset V) (D : I → Finset V),
      O ⊆ B ∧ Apart univ D ∧
      (∀ i, u i ∈ D i ∧ D i ⊆ B ∧ Disjoint O (D i) ∧
        cell (higher (rows L F)) (D i) (u i) = PolyHit.profile (rows L F) (u i)) ∧
      ∀ v : I → V, (∀ i, v i ∈ D i ∧ higher (rows L F) (v i) (u i)) →
      ∀ A : Finset I,
        let S := B \ (O ∪ A.biUnion fun i ↦ cone (higher (rows L F)) (D i) (v i))
        S ∈ L ∧ F B - (((Fintype.card I).choose 2 : ℚ) + Fintype.card I)*M ≤ F S := by
  intro V I _ _ _ _ L F M B u h pos cap up mem inc
  let R := rows L F
  refine ⟨B \ oneBlock_aux_core R B u, oneBlock_aux_slots R B u, sdiff_subset, ?_, ?_, ?_⟩
  · intro i _ j _ ne
    refine disjoint_left.mpr fun x xi xj ↦ ?_
    obtain ⟨xc, hi⟩ := oneBlock_aux_slot_mem.mp xi
    exact ne ((oneBlock_aux_core_mem.mp xc).2 i j hi (oneBlock_aux_slot_mem.mp xj).2)
  · intro i
    have contained : PolyHit.profile R (u i) ⊆ oneBlock_aux_slots R B u i := by
      intro x hx
      obtain ⟨_, ix, xi⟩ := mem_profile.mp hx
      exact oneBlock_aux_slot_mem.mpr ⟨oneBlock_aux_core_mem.mpr ⟨up.2 _ (mem i) _ ix,
        fun j k xj xk ↦ (inc i j (ix.trans xj)).symm.trans (inc i k (ix.trans xk))⟩, xi⟩
    refine ⟨contained (self_mem_profile (up.1 (mem i))),
      fun x hx ↦ (oneBlock_aux_core_mem.mp (oneBlock_aux_slot_mem.mp hx).1).1,
      disjoint_left.mpr (fun _ ho hd ↦ (mem_sdiff.mp ho).2 (oneBlock_aux_slot_mem.mp hd).1), ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨xd, xi, ix⟩ := oneBlock_aux_cell_mem.mp hx
      exact mem_profile.mpr ⟨up.1 (oneBlock_aux_core_mem.mp (oneBlock_aux_slot_mem.mp xd).1).1, ix, xi⟩
    intro hx
    exact oneBlock_aux_cell_mem.mpr ⟨contained hx, (mem_profile.mp hx).2.2, (mem_profile.mp hx).2.1⟩
  intro v hv A
  dsimp only
  rw [oneBlock_aux_cut_eq v (fun i ↦ (hv i).2) A]
  obtain ⟨base, first⟩ := oneBlock_aux_core_price h cap (h.up_mem up) u
  obtain ⟨ok, second⟩ := oneBlock_aux_cut_price h cap base (fun i ↦ outside R (v i))
    (fun i ↦ oneBlock_aux_union h (T := R.filter (v i ∉ ·)) (filter_subset _ _)) A
  have bd : (A.card : ℚ) ≤ (Fintype.card I : ℚ) := Nat.cast_le.mpr (card_le_univ A)
  refine ⟨ok, ?_⟩
  unfold R at second
  linarith only [first, second, mul_le_mul_of_nonneg_right bd pos]

end

private theorem reducedCoeffEqTheta_aux_minimal {p : Parameters} {E : Type} [DecidableEq E]
    {D : TestData E p} {I : Finset E} {d : ℕ} {w : Fin d → Finset (Finset E)}
    (anti : Pairwise fun i j ↦ ¬ w i ⊂ w j) (eq : I.image D.profile = univ.image w) :
    D.minimalProfiles I = univ.image w := by
  simp only [TestData.minimalProfiles, eq, filter_eq_self]
  intro a ha b hb
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  by_cases h : j = i
  · simp [h]
  exact anti h

/-- Equation (P.4). For an antichain of d profiles in the passing up-set 𝒰,
the reduced coefficient equals the sum over one vertex of each profile. -/
theorem reducedCoeffEqTheta (params : Parameters) (d : ℕ) (hd : 1 ≤ d) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (hD : Admissible D d)
    (𝒰 : Finset (Finset (Finset E))) (h𝒰 : D.PassingUpSet 𝒰)
    (w : Fin d → Finset (Finset E)) (hw : ∀ j, w j ∈ 𝒰) (hinj : Function.Injective w)
    (hanti : Pairwise fun i j ↦ ¬ w i ⊂ w j) :
    D.reducedCoeff (D.classes 𝒰) (univ.image w) = D.θ w := by
  let B := D.classes 𝒰
  let R := B.powerset.filter (fun I ↦ D.minimalProfiles I = univ.image w)
  let valid := fun v : Fin d → E ↦ ∀ j, v j ∈ D.classes {w j}
  have profile (v : Fin d → E) (hv : valid v) (j) : D.profile (v j) = w j :=
    mem_singleton.mp (mem_filter.mp (hv j)).2
  have inj (v : Fin d → E) (hv : valid v) : Function.Injective v := by
    intro i j e
    apply hinj
    rw [← profile v hv i, ← profile v hv j, e]
  have cut : (∑ I ∈ R.filter (fun I ↦ I.card ≤ d), D.a I) = D.reducedCoeff B (univ.image w) :=
    sum_subset (filter_subset _ _) fun I h hn ↦ hD.primaryDegree I
      (lt_of_not_ge fun le ↦ hn (mem_filter.mpr ⟨h, le⟩))
  refine cut.symm.trans (Eq.symm ?_)
  apply sum_bij (fun v _ ↦ univ.image v)
  · intro v hv
    have ok : valid v := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, ?_⟩
    · apply image_subset_iff.mpr
      intro j _
      exact mem_filter.mpr ⟨(mem_filter.mp (ok j)).1, (profile v ok j).symm ▸ hw j⟩
    · have eq : (univ.image v).image D.profile = univ.image w := by
        rw [image_image, show D.profile ∘ v = w from funext (profile v ok)]
      exact reducedCoeffEqTheta_aux_minimal hanti eq
    simp [card_image_of_injective _ (inj v ok)]
  · intro v hv u hu eq
    have av : valid v := (mem_filter.mp hv).2
    have au : valid u := (mem_filter.mp hu).2
    funext j
    obtain ⟨i, _, e⟩ := mem_image.mp (eq ▸ mem_image_of_mem v (mem_univ j) : v j ∈ univ.image u)
    have same : i = j := hinj (by rw [← profile u au i, ← profile v av j, e])
    exact e.symm.trans (congrArg u same)
  · intro I hI
    obtain ⟨m, bd⟩ := mem_filter.mp hI
    obtain ⟨inside, eq⟩ := mem_filter.mp m
    have ex (j) : ∃ x ∈ I, D.profile x = w j := by
      have h : w j ∈ D.minimalProfiles I := eq.symm ▸ mem_image_of_mem w (mem_univ j)
      simp only [TestData.minimalProfiles, mem_filter] at h
      exact mem_image.mp h.1
    choose v mem hv using ex
    have ok : valid v := fun j ↦ mem_filter.mpr
      ⟨(mem_filter.mp (mem_powerset.mp inside (mem j))).1, mem_singleton.mpr (hv j)⟩
    refine ⟨v, mem_filter.mpr ⟨mem_univ _, ok⟩,
      eq_of_subset_of_card_le (image_subset_iff.mpr fun j _ ↦ mem j) ?_⟩
    simpa [card_image_of_injective _ (inj v ok)] using bd
  · exact fun _ _ ↦ rfl

section
open Shared.PolyHit

variable {V K : Type} [DecidableEq V] [AddCommGroup K] {J S : Finset V}
  {f : Finset V → K} {d : ℕ}

private theorem oneBlock_aux_reindex (deg : Degree d f) (e : Fin d ≃ ↥J) (D : V → Finset V) :
    sieve f univ S (fun i ↦ D (e i)) = sieve f J S D := by
  obtain ⟨w, _, law⟩ := deg
  rw [funext law, sift, sift]
  apply sum_congr rfl
  intro X _
  have eq : Hits univ (fun i ↦ D (e i)) X ↔ Hits J D X := by
    constructor
    · intro h j hj
      obtain ⟨i, hi⟩ := e.surjective ⟨j,hj⟩
      simpa [hi] using h i (mem_univ i)
    exact fun h i _ ↦ h _ (e i).property
  simp only [eq]

/-- Specializing the reward preserves membership profiles, since they depend
only on the signs of the rewards. -/
private theorem oneBlock_aux_rows {p : Parameters} {D : TestData V p} {G : Finset V → ℚ}
    (sign : ∀ X, 0 < G X ↔ 0 < D.𝔉 X) : rows D.L G = D.minimalPositive := by
  ext X
  rw [mem_rows, TestData.minimalPositive, mem_filter]
  constructor
  · rintro ⟨hx, pos, least⟩
    refine ⟨hx, ⟨hx, (sign X).mp pos⟩, fun Y hy sub ↦ ?_⟩
    by_contra miss
    exact ((sign Y).mpr hy.2).not_ge (least Y hy.1 ⟨sub, miss⟩)
  rintro ⟨hx, ⟨_, pos⟩, least⟩
  refine ⟨hx, (sign X).mpr pos, fun Y hy sub ↦ le_of_not_gt fun positive ↦ ?_⟩
  exact sub.2 (least ⟨hy, (sign Y).mp positive⟩ sub.1)

private theorem oneBlock_aux_higher {p : Parameters} (D : TestData V p) (x y : V) :
    higher D.minimalPositive x y ↔ D.profile x ⊆ D.profile y := by
  constructor
  · intro h Q hQ
    obtain ⟨hq, hx⟩ := mem_filter.mp hQ
    exact mem_filter.mpr ⟨hq, h Q hq hx⟩
  exact fun h Q hQ hx ↦ (mem_filter.mp (h (mem_filter.mpr ⟨hQ, hx⟩))).2

private theorem maximalPassingUpSet_aux_up {p : Parameters} {D : TestData V p}
    {𝒰 : Finset (Finset (Finset V))} (pass : D.PassingUpSet 𝒰) :
    Up D.minimalPositive (D.classes 𝒰) := by
  refine ⟨filter_subset _ _, fun x hx y xy ↦ ?_⟩
  obtain ⟨mem, inU⟩ := mem_filter.mp hx
  have hy := (up_sky D.minimalPositive).2 x mem y xy
  exact mem_filter.mpr ⟨hy, pass.2.1 _ inU _ (mem_image_of_mem _ hy)
    ((oneBlock_aux_higher D x y).mp xy)⟩

/-- The representative count and reward estimate use only upward closure.
In particular they apply to the specific up-set used for degree reduction. -/
private theorem oneBlockFromProfileCount_aux_reps [Fintype V] {p : Parameters}
    {D : TestData V p} (reward : Transversal.Reward D.L D.𝔉)
    {𝒰 : Finset (Finset (Finset V))} {B X : Finset V}
    (eq : D.classes 𝒰 = B) (up : Up D.minimalPositive B)
    (hx : oneBlock_aux_Frontier D.minimalPositive B X) :
    let U := D.minimalPositive.biUnion id
    let omitted := U.image D.profile \ 𝒰
    let tops := omitted.filter fun u ↦ ∀ w ∈ omitted, ¬ u ⊂ w
    X.image D.profile = tops ∧ tops.card = X.card ∧
      D.𝔉 B ≥ -(tops.card : ℝ) * M D.L D.𝔉 ∧
      ∀ v ∈ U, v ∉ B ↔ ∃ x ∈ X, D.profile v ⊆ D.profile x := by
  intro U omitted tops
  have out (x) (h : x ∈ X) : D.profile x ∈ omitted := by
    obtain ⟨present, miss⟩ := mem_sdiff.mp (hx.omitted h)
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ present, fun h' ↦ miss ?_⟩
    exact eq ▸ (show x ∈ D.classes 𝒰 from mem_filter.mpr ⟨present, h'⟩)
  have cover (u) (h : u ∈ omitted) : ∃ x ∈ X, u ⊆ D.profile x := by
    obtain ⟨present, miss⟩ := mem_sdiff.mp h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp present
    have outside : v ∉ B := by
      rw [← eq]
      exact fun hv' ↦ miss (mem_filter.mp hv').2
    obtain ⟨x, h, vx⟩ := hx.cover v (mem_sdiff.mpr ⟨hv, outside⟩)
    exact ⟨x, h, (oneBlock_aux_higher D v x).mp vx⟩
  have unique (x) (h : x ∈ X) (y) (k : y ∈ X) (sub : D.profile x ⊆ D.profile y) :=
    hx.unique x h y k ((oneBlock_aux_higher D x y).mpr sub)
  have reps : X.image D.profile = tops := by
    ext u
    constructor
    · intro hu
      obtain ⟨x, h, rfl⟩ := mem_image.mp hu
      refine mem_filter.mpr ⟨out x h, fun w hw lt ↦ ?_⟩
      obtain ⟨y, k, sub⟩ := cover w hw
      exact lt.2 ((unique x h y k (lt.1.trans sub)).symm ▸ sub)
    intro h
    obtain ⟨hu, top⟩ := mem_filter.mp h
    obtain ⟨x, k, sub⟩ := cover u hu
    have back : D.profile x ⊆ u := by_contra fun hn ↦ top _ (out x k) ⟨sub, hn⟩
    exact mem_image.mpr ⟨x, k, Subset.antisymm back sub⟩
  have size : tops.card = X.card := by
    rw [← reps]
    exact card_image_of_injOn fun x h y k e ↦ unique x h y k e.le
  refine ⟨reps, size, ?_, ?_⟩
  · -- Transfer the bound at the actual number of maximal omitted profiles.
    rw [size]
    obtain ⟨F, C, good, same, _, bound, transfer⟩ := primaryTest_aux_reward reward X.card
    have score := (oneBlock_aux_price good bound X).2
    rw [oneBlock_aux_rows (D := D) same, oneBlock_aux_retained_eq up hx] at score
    have low := transfer ∅ B
    rw [good.zero, reward.zero, zero_sub, zero_sub, ← neg_mul, ← neg_mul] at low
    exact low score
  intro v hv
  constructor
  · intro miss
    obtain ⟨x, h, vx⟩ := hx.cover v (mem_sdiff.mpr ⟨hv, miss⟩)
    exact ⟨x, h, (oneBlock_aux_higher D v x).mp vx⟩
  rintro ⟨x, h, sub⟩ hv'
  exact (mem_sdiff.mp (hx.omitted h)).2 (up.2 v hv' x ((oneBlock_aux_higher D v x).mpr sub))

/-- Proof of Lemma P.6 (A maximal passing up-set). There are n < n₀ maximal omitted
profiles and 𝔉(B) ≥ −nM. Choosing one vertex of each such profile gives a set
that meets every minimal positive set not contained in B. -/
theorem maximalPassingUpSet (params : Parameters) (d : ℕ) (_hd : 1 ≤ d) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (hD : Admissible D d) :
    ∃ 𝒰, Maximal D.PassingUpSet 𝒰 ∧
      let B := D.classes 𝒰
      let U := D.minimalPositive.biUnion id
      let omitted := U.image D.profile \ 𝒰
      let tops := omitted.filter fun u ↦ ∀ w ∈ omitted, ¬ u ⊂ w
      B ∈ D.L ∧ tops.card < n₀ params d ∧ D.𝔉 B ≥ -(tops.card : ℝ) * M D.L D.𝔉 ∧
        ∃ X ⊆ U \ B, X.image D.profile = tops ∧ X.card = tops.card ∧
          (∀ v ∈ U, v ∉ B ↔ ∃ x ∈ X, D.profile v ⊆ D.profile x) ∧
          ∀ Q ∈ D.minimalPositive, ¬ Q ⊆ B → ¬ Disjoint Q X := by
  obtain ⟨G, R, r, sign, _, cap, _⟩ := primaryTest_aux_reward hD.reward 0
  obtain ⟨B, X, hmax, hx, _, small, hit⟩ := oneBlock_aux_maximal hD r cap
  have mem := r.up_mem hmax.1.1
  rw [oneBlock_aux_rows (D := D) sign] at hmax hx hit
  obtain ⟨⟨up, val, passes⟩, largest⟩ := hmax
  let 𝒰 := B.image D.profile
  have eq : D.classes 𝒰 = B := by
    ext x
    constructor
    · intro h
      obtain ⟨y, hy, e⟩ := mem_image.mp (mem_filter.mp h).2
      exact up.2 y hy x ((oneBlock_aux_higher D y x).mpr e.le)
    exact fun h ↦ mem_filter.mpr ⟨up.1 h, mem_image_of_mem _ h⟩
  refine ⟨𝒰, ⟨⟨image_mono D.profile up.1, ?_, eq.symm ▸ val, eq.symm ▸ passes⟩, ?_⟩, ?_⟩
  · intro a ha b hb sub
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    exact mem_image_of_mem _ (up.2 x hx y ((oneBlock_aux_higher D x y).mpr sub))
  · intro 𝒲 hw sub
    have uw := maximalPassingUpSet_aux_up hw
    have incl : B ⊆ D.classes 𝒲 :=
      fun _ h ↦ mem_filter.mpr ⟨up.1 h, sub (mem_image_of_mem _ h)⟩
    have back := largest (y := D.classes 𝒲) ⟨uw, hw.2.2⟩ incl
    intro a ha
    obtain ⟨x, h, rfl⟩ := mem_image.mp (hw.1 ha)
    exact mem_image_of_mem _ (back (mem_filter.mpr ⟨h, ha⟩))
  rw [eq]
  dsimp only
  obtain ⟨reps, size, price, cover⟩ := oneBlockFromProfileCount_aux_reps hD.reward eq up hx
  exact ⟨mem, size.trans_lt small, price, X, hx.omitted, reps, size.symm, cover,
    fun Q h miss dis ↦ miss (hit Q h dis)⟩

/-- In degree at most d, hitting the d specified classes is equivalent to
having exactly those d minimal profiles. This identifies the coefficient
read by the mixed difference with the coefficient in (P.4). -/
private theorem oneBlock_aux_sieveCoeff {p : Parameters} {D : TestData V p}
    {B : Finset V} (deg : DegreeAtMost d D.a) (up : Up D.minimalPositive B)
    {w : Fin d → Finset (Finset V)} (inj : Function.Injective w)
    (anti : Pairwise fun i j ↦ ¬ w i ⊂ w j) :
    sieve (value D.a) univ B (fun i ↦ D.classes {w i}) =
      D.reducedCoeff B (univ.image w) := by
  change sieve (PolyHit.evaluate D.a) _ _ _ = _
  rw [sift, TestData.reducedCoeff, sum_filter]
  apply sum_congr rfl
  intro I hI
  by_cases big : d < I.card
  · simp [deg I big]
  have equiv : Hits univ (fun i ↦ D.classes {w i}) I ↔ D.minimalProfiles I = univ.image w := by
    constructor
    · intro hit
      have sub : univ.image w ⊆ I.image D.profile := by
        apply image_subset_iff.mpr
        intro i hi
        obtain ⟨x, hx, h⟩ := hit i hi
        exact mem_image.mpr ⟨x, hx, mem_singleton.mp (mem_filter.mp h).2⟩
      have eq : I.image D.profile = univ.image w := by
        symm
        apply eq_of_subset_of_card_le sub
        simpa [card_image_of_injective _ inj] using
          (card_image_le (s := I) (f := D.profile)).trans (le_of_not_gt big)
      exact reducedCoeffEqTheta_aux_minimal anti eq
    intro eq i hi
    have h : w i ∈ D.minimalProfiles I := eq.symm ▸ mem_image_of_mem w hi
    obtain ⟨x, hx, e⟩ := mem_image.mp (mem_filter.mp h).1
    exact ⟨x, hx, mem_filter.mpr ⟨up.1 (mem_powerset.mp hI hx), mem_singleton.mpr e⟩⟩
  simp only [equiv]

private theorem oneBlockFromAntichain_aux_class {p : Parameters} (D : TestData V p) (x : V) :
    PolyHit.profile D.minimalPositive x = D.classes {D.profile x} := by
  ext y
  simp only [PolyHit.mem_profile, TestData.classes, mem_filter, mem_singleton, sky,
    oneBlock_aux_higher]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ Subset.antisymm h.2 h.1,
    fun e ↦ ⟨le_of_eq e.symm, le_of_eq e⟩⟩

private theorem oneBlockFromAntichain_aux_form [Fintype V] {p : Parameters} (D : TestData V p)
    {w : Fin d → Finset (Finset V)} (inj : Function.Injective w) :
    T D.a (fun i ↦ D.classes {w i}) = D.θ w := by
  unfold T TestData.θ
  apply sum_congr _ fun _ _ ↦ rfl
  apply filter_congr
  intro v _
  refine ⟨And.right, fun hv ↦ ⟨?_, hv⟩⟩
  intro i j e
  have ok (k) : D.profile (v k) = w k := mem_singleton.mp (mem_filter.mp (hv k)).2
  exact inj (by rw [← ok i, ← ok j, e])

private theorem oneBlock_aux_activeCones [Fintype V] {p : ℕ} {a : Finset V → ZMod p}
    {u : Fin d → V} {D : Fin d → Finset V} {r : V → V → Prop}
    (deg : DegreeAtMost d a) (ap : Apart univ D)
    (refl : ∀ x, r x x) (trans : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (mem : ∀ i, u i ∈ D i) (active : T a (fun i ↦ cell r (D i) (u i)) ≠ 0) :
    ∃ v : Fin d → V, (∀ i, v i ∈ D i ∧ r (v i) (u i)) ∧
      T a (fun i ↦ cone r (D i) (v i)) ≠ 0 := by
  let form := fun X : Fin d → Finset V ↦ T a (fun i ↦ D i ∩ X i)
  have add : SeparateSum form := by
    have eq : form = fun X ↦ top (value a) (fun i ↦ D i ∩ X i) :=
      funext fun _ ↦ oneBlock_aux_top deg (ap.mono fun _ ↦ inter_subset_left)
    rw [eq]
    apply topAdditive _ ap
    rw [Fintype.card_fin]
    exact ⟨a, deg, fun _ ↦ rfl⟩
  have cells (i) : D i ∩ cell r (D i) (u i) = cell r (D i) (u i) :=
    inter_eq_right.mpr (fun _ h ↦ (mem_cell.mp h).1)
  have nz : form (fun i ↦ cell r (D i) (u i)) ≠ 0 := by
    simpa only [form, cells] using active
  obtain ⟨v, hv, live⟩ := cumulative form add D r refl trans u mem nz
  have cones (i) : D i ∩ cone r (D i) (v i) = cone r (D i) (v i) :=
    inter_eq_right.mpr (fun _ h ↦ (mem_cone.mp h).1)
  exact ⟨v, hv, by simpa only [form, cones] using live⟩

/-- Proof of Lemma P.6 (The block). In a passing up-set 𝒰, an antichain of d profiles
with θ ≠ 0 gives a block in B = X(𝒰) without any lower bound on τ. Each prescribed
removal leaves a member of L and lowers the reward by at most (binom(d, 2) + d) M. -/
theorem oneBlockFromAntichain (params : Parameters) (d : ℕ) (hd : 1 ≤ d) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (hD : Admissible D d)
    (𝒰 : Finset (Finset (Finset E))) (h𝒰 : D.PassingUpSet 𝒰)
    (w : Fin d → Finset (Finset E)) (hw : ∀ j, w j ∈ 𝒰) (hinj : Function.Injective w)
    (hanti : Pairwise fun i j ↦ ¬ w i ⊂ w j) (hθ : D.θ w ≠ 0) :
    let B := D.classes 𝒰
    ∃ A : Block E d, A.In B D.a ∧ ∀ Y, A.Prescribed Y →
      B \ Y ∈ D.L ∧ D.𝔉 (B \ Y) ≥ D.𝔉 B - ((d.choose 2 : ℝ) + d) * M D.L D.𝔉 := by
  intro B
  obtain ⟨G, R, r, sign, nonneg, bound, transfer⟩ :=
    primaryTest_aux_reward hD.reward (d.choose 2 + d)
  have rowsEq := oneBlock_aux_rows (D := D) sign
  have up : Up (rows D.L G) B := by
    rw [rowsEq]
    exact maximalPassingUpSet_aux_up h𝒰
  choose u hu prof using fun i ↦ mem_image.mp (h𝒰.1 (hw i))
  have present (i) : u i ∈ B := mem_filter.mpr ⟨hu i, (prof i).symm ▸ hw i⟩
  have inc (i j) (h : higher (rows D.L G) (u i) (u j)) : i = j := by
    rw [rowsEq, oneBlock_aux_higher, prof i, prof j] at h
    by_contra ne
    exact hanti ne (Finset.ssubset_iff_subset_ne.mpr ⟨h, hinj.ne ne⟩)
  obtain ⟨O, P, ob, ap, slots, offers⟩ :=
    oneBlock_aux_profileCones r nonneg bound up present inc
  let R₀ := rows D.L G
  have live : T D.a (fun i ↦ cell (higher R₀) (P i) (u i)) ≠ 0 := by
    have eq : (fun i ↦ cell (higher R₀) (P i) (u i)) = (fun i ↦ D.classes {w i}) := by
      funext i
      rw [(slots i).2.2.2, rowsEq, ← prof i]
      exact oneBlockFromAntichain_aux_class D (u i)
    rw [eq, oneBlockFromAntichain_aux_form D hinj]
    exact hθ
  obtain ⟨v, hv, active⟩ := oneBlock_aux_activeCones hD.primaryDegree ap (higher.refl R₀)
    (fun _ _ _ a b ↦ a.trans b) (fun i ↦ (slots i).1) live
  let W i := cone (higher R₀) (P i) (v i)
  have wd (i) : W i ⊆ P i := fun _ hw ↦ (mem_cone.mp hw).1
  refine ⟨⟨O, W⟩, ⟨union_subset ob ?_, fun i ↦ (slots i).2.2.1.mono_right (wd i),
    fun i j ↦ (ap.mono wd) i (mem_univ _) j (mem_univ _), active⟩, ?_⟩
  · intro x hx
    obtain ⟨i, _, xi⟩ := mem_biUnion.mp hx
    exact (slots i).2.1 (wd i xi)
  intro Y hY
  refine ⟨?_, ?_⟩
  · rcases hY with rfl | ⟨J, rfl⟩
    · simpa using r.up_mem up
    exact (offers v hv J).1
  rw [← Nat.cast_add]
  apply transfer B
  rcases hY with rfl | ⟨J, rfl⟩
  · rw [sdiff_empty]
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) nonneg)
  simpa only [Fintype.card_fin, Nat.cast_add, W, R₀] using (offers v hv J).2

/-- Read the nonzero coefficient supplied by degree reduction, then use
(P.4) to turn it into the value of T on the profile classes. -/
private theorem oneBlockFromProfileCount_aux_value [Fintype V] {p : Parameters} {D : TestData V p}
    {𝒰 : Finset (Finset (Finset V))} {G : Finset V → ℚ} {u : Fin d → V}
    (hd : 1 ≤ d) (h : Admissible D d) (sign : ∀ X, 0 < G X ↔ 0 < D.𝔉 X)
    (pass : D.PassingUpSet 𝒰)
    (present : ∀ i, u i ∈ D.classes 𝒰)
    (inc : ∀ i j, higher (rows D.L G) (u i) (u j) → i = j)
    (nz : sieve (value D.a) univ (D.classes 𝒰) (fun i ↦ PolyHit.profile (rows D.L G) (u i)) ≠ 0) :
    ∃ w : Fin d → Finset (Finset V), (∀ j, w j ∈ 𝒰) ∧ Function.Injective w ∧
      (Pairwise fun i j ↦ ¬ w i ⊂ w j) ∧
      D.reducedCoeff (D.classes 𝒰) (univ.image w) = D.θ w ∧ D.θ w ≠ 0 := by
  rw [oneBlock_aux_rows (D := D) sign] at inc nz
  have up := maximalPassingUpSet_aux_up pass
  let w := fun i ↦ D.profile (u i)
  have hw (i) : w i ∈ 𝒰 := (mem_filter.mp (present i)).2
  have unique (i j) (sub : w i ⊆ w j) := inc i j ((oneBlock_aux_higher D _ _).mpr sub)
  have inj : Function.Injective w := fun i j eq ↦ unique i j (le_of_eq eq)
  have anti : Pairwise fun i j ↦ ¬ w i ⊂ w j := fun i j ne sub ↦ ne (unique i j sub.1)
  have slots : (fun i ↦ PolyHit.profile D.minimalPositive (u i)) =
      (fun i ↦ D.classes {w i}) := by
    funext i
    exact oneBlockFromAntichain_aux_class D (u i)
  have coeff := reducedCoeffEqTheta p d hd V D h 𝒰 pass w hw inj anti
  rw [slots, oneBlock_aux_sieveCoeff h.primaryDegree up inj anti, coeff] at nz
  exact ⟨w, hw, inj, anti, coeff, nz⟩

private theorem oneBlockFromProfileCount_aux_antichain [Fintype V] {p : Parameters} {data : TestData V p}
    {F : Finset V → ℚ} {𝒰 : Finset (Finset (Finset V))}
    (hd : 1 ≤ d) (adm : Admissible data d) (sign : ∀ X, 0 < F X ↔ 0 < data.𝔉 X)
    (pass : data.PassingUpSet 𝒰) (up : Up (rows data.L F) (data.classes 𝒰))
    (us : Up (rows data.L F) S) (sub : S ⊆ data.classes 𝒰) (js : J ⊆ S) (size : J.card = d)
    (inc : ∀ i ∈ J, ∀ j ∈ J, higher (rows data.L F) i j → i = j)
    (nz : sieve (value data.a) J S (PolyHit.profile (rows data.L F)) ≠ 0) :
    ∃ w : Fin d → Finset (Finset V), (∀ j, w j ∈ 𝒰) ∧ Function.Injective w ∧
      (Pairwise fun i j ↦ ¬ w i ⊂ w j) ∧
      data.reducedCoeff (data.classes 𝒰) (univ.image w) = data.θ w ∧ data.θ w ≠ 0 := by
  let e : Fin d ≃ ↥J := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let u (i : Fin d) := (e i).val
  let R := rows data.L F
  have present (i) : u i ∈ S := js (e i).property
  have incomparable (i j) (p : higher R (u i) (u j)) : i = j :=
    e.injective (Subtype.ext (inc _ (e i).property _ (e j).property p))
  have deg : Degree d (value data.a) := ⟨data.a, adm.primaryDegree, fun _ ↦ rfl⟩
  have sep : Apart univ (fun i ↦ PolyHit.profile R (u i)) :=
    fun i _ j _ ne ↦ profile_disjoint (fun p ↦ ne (incomparable i j p))
  have deg' : Degree (Fintype.card (Fin d)) (value data.a) := by simpa using deg
  apply oneBlockFromProfileCount_aux_value hd adm sign pass (fun i ↦ sub (present i)) incomparable
  rw [anchorFree deg' sep (fun i ↦ up.profile_subset (sub (present i))),
    ← anchorFree deg' sep (fun i ↦ us.profile_subset (present i)),
    oneBlock_aux_reindex deg e (PolyHit.profile R)]
  exact nz

end

/-- Proof of Lemma P.6 (Degree reduction). Let n count the maximal omitted profiles
of the maximal passing up-set 𝒰. If τ > n + ϱ, some d-element antichain in 𝒰 has
nonzero top coefficient, and B = X(𝒰) admits a block with constant n + binom(d, 2) + d. -/
theorem oneBlockFromProfileCount (params : Parameters) (d : ℕ) (hd : 1 ≤ d)
    (ϱ : ℕ) (ih : PrimaryBound params (d - 1) ϱ) (E : Type) [Fintype E] [DecidableEq E]
    (D : TestData E params) (hD : Admissible D d)
    (𝒰 : Finset (Finset (Finset E))) (h𝒰 : Maximal D.PassingUpSet 𝒰) :
    let B := D.classes 𝒰
    let U := D.minimalPositive.biUnion id
    let omitted := U.image D.profile \ 𝒰
    let tops := omitted.filter fun u ↦ ∀ w ∈ omitted, ¬ u ⊂ w
    let n := tops.card
    n + ϱ < τ D.L D.𝔉 →
      (∃ w : Fin d → Finset (Finset E), (∀ j, w j ∈ 𝒰) ∧ Function.Injective w ∧
        (Pairwise fun i j ↦ ¬ w i ⊂ w j) ∧
        D.reducedCoeff B (univ.image w) = D.θ w ∧ D.θ w ≠ 0) ∧
      ∃ A : Fin 1 → Block E d, AdmissibleBlocks D B A (n + d.choose 2 + d) := by
  obtain _ | d := d
  · omega
  intro B U omitted tops n big
  have upD := maximalPassingUpSet_aux_up h𝒰.1
  obtain ⟨P, frontier⟩ := oneBlock_aux_frontier D.minimalPositive B
  obtain ⟨_, size, priceB, outside⟩ :=
    oneBlockFromProfileCount_aux_reps hD.reward (𝒰 := 𝒰) rfl upD frontier
  have count : n = P.card := size
  have low : -(n : ℝ) * M D.L D.𝔉 ≤ D.𝔉 B := priceB
  obtain ⟨G, _, r, sign, _⟩ := primaryTest_aux_reward hD.reward 0
  have rowsEq := oneBlock_aux_rows (D := D) sign
  have up : PolyHit.Up (PolyHit.rows D.L G) B := by
    rw [rowsEq]
    exact upD
  have df : PolyHit.Degree (d+1) (value D.a) := ⟨D.a, hD.primaryDegree, fun _ ↦ rfl⟩
  rcases PolyHit.profileDegree up df with ⟨f, deg, law⟩ | ⟨S, J, us, sub, js, card, inc, nz⟩
  · obtain ⟨w, dw, ev⟩ := deg
    let L := B.powerset.filter (PolyHit.Up (PolyHit.rows D.L G))
    have mem (X : Finset E) : X ∈ L ↔ X ⊆ B ∧ PolyHit.Up (PolyHit.rows D.L G) X := by
      simp only [L, mem_filter, mem_powerset]
    have incl {X} (hx : X ∈ L) := r.up_mem ((mem X).mp hx).2
    have he : ∅ ∈ L := (mem _).mpr ⟨empty_subset _, by simp [PolyHit.Up]⟩
    have same (X) (hx : X ∈ L) : value w X = value D.a X :=
      (ev X).symm.trans (law X ((mem X).mp hx).2 ((mem X).mp hx).1)
    let D' : TestData E params := ⟨L, D.𝔉, w, D.P⟩
    have good : Admissible D' d := by
      refine ⟨⟨⟨?_, ?_⟩, he, fun _ _ hx hy ↦ hD.reward.supermodular (incl hx) (incl hy), hD.reward.zero⟩,
        dw, hD.secondaryDegree, hD.passesEmpty, (same _ he).trans hD.vanishes,
        fun X hx pos pass ↦ (same X hx).trans (hD.detects _ (incl hx) pos pass)⟩
      · intro X hx Y hy
        obtain ⟨xb, ux⟩ := (mem X).mp hx
        obtain ⟨yb, uy⟩ := (mem Y).mp hy
        exact (mem _).mpr ⟨union_subset xb yb, ux.union uy⟩
      · intro X hx Y hy
        obtain ⟨xb, ux⟩ := (mem X).mp hx
        exact (mem _).mpr ⟨inter_subset_left.trans xb, ux.inter ((mem Y).mp hy).2⟩
    have bound : τ L D.𝔉 ≤ ϱ := ih E D' good
    have large := (primaryTest_aux_large hD.reward.zero sign (n + ϱ + 1)).mp big
    exfalso
    apply (Nat.not_succ_le_self ϱ)
    apply le_trans _ bound
    apply (primaryTest_aux_large hD.reward.zero sign _).mpr
    intro Z hz
    have few : (Z ∪ P).card < n + ϱ + 1 := by
      apply (card_union_le Z P).trans_lt
      rw [count, Nat.add_comm P.card ϱ]
      exact Nat.lt_succ_of_le (Nat.add_le_add (Nat.le_of_lt_succ hz) le_rfl)
    obtain ⟨S, hs, free, pos⟩ := large (Z ∪ P) few
    obtain ⟨X, hx, sub⟩ := PolyHit.exists_row hs pos
    have xp := free.mono sub (subset_union_right : P ⊆ Z ∪ P)
    have inside : X ⊆ B := by
      have row : X ∈ D.minimalPositive := rowsEq ▸ hx
      intro x hX
      by_contra miss
      have sky : x ∈ U := PolyHit.mem_sky.mpr ⟨X, row, hX⟩
      obtain ⟨y, hy, le⟩ := (outside x sky).mp miss
      exact disjoint_left.mp xp ((oneBlock_aux_higher D x y).mpr le X row hX) hy
    exact ⟨X, (mem _).mpr ⟨inside, PolyHit.up_of_mem hx⟩, free.mono sub subset_union_left,
      (PolyHit.mem_rows.mp hx).2.1⟩
  obtain ⟨w, hw, inj, anti, eq, nz⟩ :=
    oneBlockFromProfileCount_aux_antichain hd hD sign h𝒰.1 up us sub js card inc nz
  obtain ⟨A, good, offers⟩ :=
    oneBlockFromAntichain params (d+1) hd E D hD 𝒰 h𝒰.1 w hw inj anti nz
  refine ⟨⟨w, hw, inj, anti, eq, nz⟩, fun _ ↦ A, r.up_mem up,
    h𝒰.1.2.2.1, h𝒰.1.2.2.2, fun _ ↦ good,
    fun i j ne ↦ (ne (Subsingleton.elim i j)).elim, ?_⟩
  intro Y hy
  have single : univ.biUnion Y = Y 0 := by
    rw [show (univ : Finset (Fin 1)) = {0} by ext i; simp [Subsingleton.elim i (0 : Fin 1)]]
    simp
  dsimp only
  rw [single]
  obtain ⟨mem, price⟩ := offers _ (hy 0)
  refine ⟨mem, ?_⟩
  push_cast at price ⊢
  linarith only [low, price]

/-- Lemma P.6 (One block). With ϱ any bound in Proposition P.3 at degree d − 1
and n₀ from Lemma 14.4, there is one block at threshold n₀ + ϱ with admissibility
constant n₀ + binom(d, 2) + d. -/
theorem oneBlock (params : Parameters) (d : ℕ) (hd : 1 ≤ d)
    (ϱ : ℕ) (ih : PrimaryBound params (d - 1) ϱ) :
    let n := n₀ params d
    BlockBound params d 1 (n + ϱ) (n + d.choose 2 + d) := by
  intro n E _ _ D h big
  obtain ⟨𝒰, maximal, _, few, _⟩ := maximalPassingUpSet params d hd E D h
  have strict := (Nat.add_lt_add_right few ϱ).trans_le big
  obtain ⟨_, A, stock⟩ := oneBlockFromProfileCount params d hd ϱ ih E D h 𝒰 maximal strict
  refine ⟨D.classes 𝒰, A, stock.member, stock.primary, stock.secondary,
    stock.blocks, stock.disjoint, ?_⟩
  intro Y hy
  obtain ⟨mem, price⟩ := stock.removals Y hy
  refine ⟨mem, le_trans ?_ price⟩
  have nn : 0 ≤ M D.L D.𝔉 := by
    rw [← h.reward.zero]
    exact intersectionAndUnionRewards_aux_cap h.reward.empty
  apply mul_le_mul_of_nonneg_right _ nn
  apply neg_le_neg
  push_cast
  exact add_le_add_left (add_le_add_left (Nat.cast_le.mpr few.le) _) _

/-- Lemma P.7 (Large rewards after deletion). In the setting of Section P.5,
let X attain the least maximum M among deletions with transversal number at
least e. If τ ≥ te + |X′|, some member avoiding X′ earns at least tM. -/
theorem largeRewardsAfterDeletion (params : Parameters) (d e : ℕ) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (X : Finset E)
    (setup : DeletionSetting D d e X) (t : ℕ) (ht : 1 ≤ t) (X' : Finset E)
    (hτ : t * e + X'.card ≤ τ D.L D.𝔉) :
    ∃ S ∈ deletion D.L X', D.𝔉 S ≥ t * M (deletion D.L X) D.𝔉 := by
  have r := setup.admissible.reward
  have hard {Y : Finset E} {k : ℕ} (hk : 1 ≤ k) :
      Hard (avoid (minima D.L D.𝔉) Y) (k - 1) ↔ k ≤ τ (deletion D.L Y) D.𝔉 := by
    rw [hard_iff_positive, le_tau_iff_large r.zero]
    constructor
    · intro many H hH
      obtain ⟨S, hS, hp, hd⟩ := many H (by omega)
      exact ⟨S, hS, hd, by simp [hp]⟩
    · intro many H hH
      obtain ⟨S, hS, hd, hp⟩ := many H (by omega)
      exact ⟨S, hS, by by_contra hn; simp [hn] at hp, hd⟩
  have h0 : Hard (minima D.L D.𝔉) (e - 1) := by
    simpa [avoid] using (hard (Y := ∅) setup.threshold).mpr (by
      simpa [deletion] using setup.large)
  obtain ⟨R, hR⟩ := exists_scale r.empty h0
  obtain ⟨Y, hy, cap⟩ := hR.attained
  have hM : M (deletion D.L X) D.𝔉 ≤ R := by
    refine (setup.least.2 Y ((hard setup.threshold).mp hy)).trans (csSup_le ?_ ?_)
    · exact ⟨_, ∅, mem_filter.mpr ⟨r.empty, by simp⟩, rfl⟩
    · rintro _ ⟨S, hS, rfl⟩
      exact cap S hS
  have hdel := transversalAfterDeletion E D.L D.𝔉 r X'
  have big : t * e ≤ τ (deletion D.L X') D.𝔉 := by omega
  obtain ⟨S, hS, hs⟩ := hR.high r.ring.closed r.empty r.supermodular.reward r.zero
    setup.threshold ((hard (Nat.mul_pos ht setup.threshold)).mpr big)
  exact ⟨S, hS, (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg t)).trans hs⟩

section
variable {E : Type} [DecidableEq E] {L : Finset (Finset E)} {F : Finset E → ℝ}
  {X B Y Z : Finset E} {b b' : ℝ}

private theorem costOfPrescribedRemoval_aux_nonneg (base : B ∈ deletion L X)
    (mem : B \ Y ∈ L) : 0 ≤ c F (M (deletion L X) F) B Y :=
  sub_nonneg.mpr (intersectionAndUnionRewards_aux_cap
    (mem_filter.mpr ⟨mem, (mem_filter.mp base).2.mono_left sdiff_subset⟩))

private theorem costOfPrescribedRemoval_aux_uncross (r : Reward L F) (R : ℝ)
    (hy : Removable L B Y) (hz : Removable L B Z) :
    Removable L B (Y ∪ Z) ∧ Removable L B (Y ∩ Z) ∧
      c F R B (Y ∩ Z) + c F R B (Y ∪ Z) ≤ c F R B Y + c F R B Z := by
  have hu : B \ (Y ∪ Z) = (B \ Y) ∩ (B \ Z) := by
    ext; simp only [mem_sdiff, mem_union, mem_inter]; tauto
  have hi : B \ (Y ∩ Z) = (B \ Y) ∪ (B \ Z) := by
    ext; simp only [mem_sdiff, mem_union, mem_inter]; tauto
  refine ⟨⟨union_subset hy.1 hz.1, hu.symm ▸ r.ring.closed.inter hy.2 hz.2⟩,
    ⟨inter_subset_left.trans hy.1, hi.symm ▸ r.ring.closed.union hy.2 hz.2⟩, ?_⟩
  unfold c
  rw [hu, hi]
  linarith only [r.supermodular.reward hy.2 hz.2]

private theorem costOfPrescribedRemoval_aux_add (r : Reward L F) (base : B ∈ deletion L X)
    (hy : Removable L B Y ∧ c F (M (deletion L X) F) B Y ≤ b)
    (hz : Removable L B Z ∧ c F (M (deletion L X) F) B Z ≤ b') :
    (Removable L B (Y ∪ Z) ∧ c F (M (deletion L X) F) B (Y ∪ Z) ≤ b+b') ∧
    (Removable L B (Y ∩ Z) ∧ c F (M (deletion L X) F) B (Y ∩ Z) ≤ b+b') := by
  obtain ⟨u, i, sub⟩ := costOfPrescribedRemoval_aux_uncross r (M (deletion L X) F) hy.1 hz.1
  have nn (W : Finset E) (hw : Removable L B W) := costOfPrescribedRemoval_aux_nonneg
    (F := F) base hw.2
  exact ⟨⟨u, by linarith only [sub, nn _ i, hy.2, hz.2]⟩,
    ⟨i, by linarith only [sub, nn _ u, hy.2, hz.2]⟩⟩

/-- For a nonempty collection the first set supplies the starting cost. -/
private theorem costOfPrescribedRemoval_aux_union {ι : Type}
    (r : Reward L F) (base : B ∈ deletion L X) (Y : ι → Finset E) (p : ι → ℝ)
    (paid : ∀ i, Removable L B (Y i) ∧ c F (M (deletion L X) F) B (Y i) ≤ p i)
    {I : Finset ι} (ne : I.Nonempty) :
    Removable L B (I.biUnion Y) ∧ c F (M (deletion L X) F) B (I.biUnion Y) ≤ ∑ i ∈ I, p i := by
  induction I using Finset.induction_on with
  | empty => simp at ne
  | @insert i I hi ih =>
    rcases I.eq_empty_or_nonempty with rfl | rest
    · simpa using paid i
    rw [biUnion_insert, sum_insert hi]
    exact (costOfPrescribedRemoval_aux_add r base (paid i) (ih rest)).1

end

section
variable {E : Type} [DecidableEq E] [Fintype E] {d : ℕ}

private def shrinkingTheBlocks_aux_forget (U : Finset E) (Z : Finset ↥U) :=
  Z.map (Function.Embedding.subtype _)

omit [DecidableEq E] [Fintype E] in
private theorem shrinkingTheBlocks_aux_univ (U : Finset E) :
    shrinkingTheBlocks_aux_forget U univ = U := by
  ext x
  simp [shrinkingTheBlocks_aux_forget]

/-- Restrict the coefficient form to the individual slot spaces by
extending each input vector by zero off its slot. -/
private theorem shrinkingTheBlocks_aux_form {p : ℕ} [Fact p.Prime]
    (a : Finset E → ZMod p) (U : Fin d → Finset E) :
    ∃ W : (Π j, ↥(U j) → ZMod p) →ₘₗ[ZMod p] ZMod p,
      ∀ Z : ∀ j, Finset ↥(U j), W (fun j ↦ bits (ZMod p) (Z j)) =
        T a (fun j ↦ shrinkingTheBlocks_aux_forget (U j) (Z j)) := by
  let l (v : Fin d → E) (j : Fin d) : (↥(U j) → ZMod p) →ₗ[ZMod p] ZMod p :=
    if h : v j ∈ U j then LinearMap.proj ⟨v j, h⟩ else 0
  let W (v : Fin d → E) := (MultilinearMap.mkPiRing (ZMod p) (Fin d) (a (univ.image v))).compLinearMap (l v)
  refine ⟨∑ v ∈ univ.filter Function.Injective, W v, fun Z ↦ ?_⟩
  let D := fun j ↦ shrinkingTheBlocks_aux_forget (U j) (Z j)
  have ev (v : Fin d → E) (j) :
      l v j (bits (ZMod p) (Z j)) = if v j ∈ D j then 1 else 0 := by
    by_cases hv : v j ∈ U j
    · have e : v j ∈ D j ↔ (⟨v j, hv⟩ : ↥(U j)) ∈ Z j :=
        mem_map' (Function.Embedding.subtype _) (a := ⟨v j, hv⟩)
      simp [l, hv, e, bits]
    have miss : v j ∉ D j := (Z j).notMem_map_subtype_of_not_property hv
    simp [l, hv, miss]
  change _ = T a D
  simp only [_root_.sum_apply, W, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, ev, T]
  simp only [sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases ok : ∀ i, v i ∈ D i
  · simp [ok]
  obtain ⟨i, hi⟩ := not_forall.mp ok
  rw [prod_eq_zero (mem_univ i) (ite_eq_right hi)]
  simp [ok]

private theorem shrinkingTheBlocks_aux_protect {p : ℕ} [Fact p.Prime]
    {L : Finset (Finset E)} {F : Finset E → ℝ} {X B O : Finset E}
    {b : ℝ} {a : Finset E → ZMod p} {U : Fin d → Finset E}
    (r : Reward L F) (base : B ∈ deletion L X) (live : T a U ≠ 0)
    (ho : Removable L B O ∧ c F (M (deletion L X) F) B O ≤ b)
    (hu : ∀ j, Removable L B (O ∪ U j) ∧ c F (M (deletion L X) F) B (O ∪ U j) ≤ b) :
    let R := M (deletion L X) F
    ∃ x : Fin d → E, (∀ j, x j ∈ U j) ∧
      ∀ H : Fin d → Finset E, ∀ t : ℝ, b ≤ t → (∀ j, H j ⊆ U j) →
        (∀ j, Removable L B (O ∪ H j) ∧ c F R B (O ∪ H j) ≤ t) → (∀ j, x j ∈ H j) →
        ∃ Z : Fin d → Finset E, (∀ j, Z j ⊆ H j) ∧
          (∀ j, Removable L B (O ∪ Z j) ∧ c F R B (O ∪ Z j) ≤ 3*t) ∧ T a Z ≠ 0 := by
  intro R
  let Y := fun j (Z : Finset ↥(U j)) ↦ O ∪ shrinkingTheBlocks_aux_forget (U j) Z
  let P := fun j ↦ univ.filter fun Z ↦ Removable L B (Y j Z)
  let cost := fun j Z ↦ c F R B (Y j Z)
  have empty (j) : Y j ∅ = O := by simp [Y, shrinkingTheBlocks_aux_forget]
  have full (j) : Y j univ = O ∪ U j := by simp only [Y, shrinkingTheBlocks_aux_univ]
  have mem (j Z) : Z ∈ P j ↔ Removable L B (Y j Z) := by simp [P]
  have hc (j) : Cost (P j) (cost j) := by
    have both : ∀ A ∈ P j, ∀ C ∈ P j, A ∪ C ∈ P j ∧ A ∩ C ∈ P j ∧
        cost j (A ∩ C) + cost j (A ∪ C) ≤ cost j A + cost j C := by
      intro A ha C hc
      have sub := costOfPrescribedRemoval_aux_uncross r R ((mem j A).mp ha) ((mem j C).mp hc)
      have ue : Y j A ∪ Y j C = Y j (A ∪ C) := by
        simp only [Y, shrinkingTheBlocks_aux_forget, map_union]
        ext; simp only [mem_union]; tauto
      have ie : Y j A ∩ Y j C = Y j (A ∩ C) := by
        simp only [Y, shrinkingTheBlocks_aux_forget, map_inter, union_inter_distrib_left]
      rw [ue, ie] at sub
      exact ⟨(mem _ _).mpr sub.1, (mem _ _).mpr sub.2.1, sub.2.2⟩
    exact ⟨⟨fun _ ha _ hc ↦ (both _ ha _ hc).1, fun _ ha _ hc ↦ (both _ ha _ hc).2.1⟩,
      (mem j _).mpr (by rw [empty]; exact ho.1), (mem j _).mpr (by rw [full]; exact (hu j).1),
      fun Z hZ ↦ costOfPrescribedRemoval_aux_nonneg base ((mem j Z).mp hZ).2,
      fun _ _ ha hc ↦ (both _ ha _ hc).2.2⟩
  obtain ⟨W, ev⟩ := shrinkingTheBlocks_aux_form a U
  have nz : W (fun j ↦ bits (ZMod p) univ) ≠ 0 := by
    rw [ev]
    simpa only [shrinkingTheBlocks_aux_univ] using live
  obtain ⟨x, protect⟩ := protectingAMultilinearValue (ZMod p) d _ W P cost hc nz
  refine ⟨fun i ↦ (x i).val, fun i ↦ (x i).property, ?_⟩
  intro H t ht sub pay marks
  let K := fun j ↦ (H j).subtype (· ∈ U j)
  have eq j : shrinkingTheBlocks_aux_forget (U j) (K j) = H j :=
    subtype_map_of_mem (fun _ h ↦ sub j h)
  have he j : Y j (K j) = O ∪ H j := by simp only [Y, eq]
  obtain ⟨Z, hz, nz⟩ := protect K (fun j ↦ ⟨(mem _ _).mpr (by rw [he]; exact (pay j).1),
    mem_subtype.mpr (marks j)⟩)
  rw [ev] at nz
  refine ⟨_, ?_, ?_, nz⟩
  · intro j
    exact (Finset.map_subset_map.mpr (hz j).2.1).trans (eq j).subset
  intro j
  refine ⟨(mem j _).mp (hz j).1, (hz j).2.2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  let _ : Nonempty (Fin d) := ⟨j⟩
  refine max_le (ciSup_le fun i ↦ max_le ?_ ?_) (ciSup_le fun i ↦ ?_)
  · unfold cost
    rw [empty]
    exact ho.2.trans ht
  · unfold cost
    rw [full]
    exact (hu i).2.trans ht
  · unfold cost
    rw [he]
    exact (pay i).2

private theorem shrinkingTheBlocks_aux_single {p : ℕ} [Fact p.Prime]
    {L : Finset (Finset E)} {F : Finset E → ℝ} {X B : Finset E}
    {b : ℝ} {a : Finset E → ZMod p} (A : Block E d)
    (r : Reward L F) (base : B ∈ deletion L X) (good : A.In B a)
    (pay : ∀ Y, A.Prescribed Y → Removable L B Y ∧ c F (M (deletion L X) F) B Y ≤ b) :
    let R := M (deletion L X) F
    ∃ x : Fin d → E, (∀ j, x j ∈ A.slot j) ∧ ∀ S ∈ L, (∀ j, x j ∉ S) →
      ∃ Z : Fin d → Finset E, (∀ j, Z j ⊆ A.slot j \ S) ∧ T a Z ≠ 0 ∧
        ∀ Y, (A.shrink S Z).Prescribed Y → Removable L B Y ∧
          c F R B Y ≤ (6 * d + 2 : ℝ) * (c F R B (A.whole \ S) + b) := by
  intro R
  have ho := pay A.O (.inr ⟨∅, by simp⟩)
  have hu (j) := pay (A.O ∪ A.slot j) (.inr ⟨{j}, by simp⟩)
  have hb : 0 ≤ b := (costOfPrescribedRemoval_aux_nonneg base ho.1.2).trans ho.2
  obtain ⟨x, hx, keep⟩ := shrinkingTheBlocks_aux_protect r base good.2.2.2 ho hu
  refine ⟨x, hx, fun S hs miss ↦ ?_⟩
  let H := A.whole \ S
  let y := c F R B H
  have rh : Removable L B H ∧ c F R B H ≤ y := by
    refine ⟨⟨sdiff_subset.trans good.1, ?_⟩, le_rfl⟩
    have e : B \ H = (B \ A.whole) ∪ (B ∩ S) := by
      ext; simp only [H, mem_sdiff, mem_union, mem_inter]; tauto
    rw [e]
    exact r.ring.closed.union (pay _ (.inr ⟨univ, rfl⟩)).1.2
      (r.ring.closed.inter (mem_filter.mp base).1 hs)
  have nn : 0 ≤ y := costOfPrescribedRemoval_aux_nonneg base rh.1.2
  have sub (j) : A.slot j ⊆ A.whole :=
    (subset_biUnion_of_mem A.slot (mem_univ j)).trans subset_union_right
  have cost (j) : Removable L B (A.O ∪ (A.slot j \ S)) ∧
      c F R B (A.O ∪ (A.slot j \ S)) ≤ b + (b+y) := by
    have eq : A.O ∪ (A.slot j \ S) = A.O ∪ ((A.O ∪ A.slot j) ∩ H) := by
      ext v
      have h : v ∈ A.slot j → v ∈ A.whole := fun h ↦ sub j h
      simp only [H, mem_union, mem_sdiff, mem_inter]
      tauto
    rw [eq]
    exact (costOfPrescribedRemoval_aux_add r base ho
      (costOfPrescribedRemoval_aux_add r base (hu j) rh).2).1
  obtain ⟨Z, inside, hz, live⟩ := keep _ _ (by linarith only [hb, nn] : b ≤ b + (b+y))
    (fun _ ↦ sdiff_subset) cost (fun j ↦ mem_sdiff.mpr ⟨hx j, miss j⟩)
  refine ⟨Z, inside, live, ?_⟩
  have parts (J : Finset (Fin d)) : Removable L B (A.O ∪ J.biUnion Z) ∧
      c F R B (A.O ∪ J.biUnion Z) ≤ b + J.card * (3 * (b + (b+y))) := by
    induction J using Finset.induction_on with
    | empty => simpa using ho
    | @insert i J fresh ih =>
      have eq : A.O ∪ (Z i ∪ J.biUnion Z) = (A.O ∪ Z i) ∪ (A.O ∪ J.biUnion Z) := by
        ext; simp only [mem_union]; tauto
      rw [biUnion_insert, eq, card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, ← add_assoc, add_comm _ (3 * (b + (b+y)))]
      exact (costOfPrescribedRemoval_aux_add r base (hz i) ih).1
  intro Y hY
  have extra : 0 ≤ (d:ℝ) * (y+b) := mul_nonneg (Nat.cast_nonneg _) (add_nonneg nn hb)
  rcases hY with rfl | ⟨J, rfl⟩
  · obtain ⟨mem, bound⟩ := pay ∅ (.inl rfl)
    refine ⟨mem, bound.trans ?_⟩
    change b ≤ (6 * (d:ℝ) + 2) * (y+b)
    linarith only [hb, nn, extra]
  have incl : J.biUnion Z ⊆ H := biUnion_subset.mpr fun j _ ↦
    (inside j).trans (sdiff_subset_sdiff (sub j) Subset.rfl)
  have eq : (A.shrink S Z).O ∪ J.biUnion (A.shrink S Z).slot = (A.O ∪ J.biUnion Z) ∩ H := by
    rw [union_inter_distrib_right, inter_eq_left.mpr incl]
    have e : A.O ∩ H = A.O \ S := by
      ext v
      have h : v ∈ A.O → v ∈ A.whole := fun hv ↦ mem_union_left _ hv
      simp only [H, mem_inter, mem_sdiff]
      tauto
    rw [e]; rfl
  rw [eq]
  obtain ⟨mem, bound⟩ := (costOfPrescribedRemoval_aux_add r base (parts J) rh).2
  refine ⟨mem, bound.trans ?_⟩
  have card : (J.card : ℝ) ≤ d := by exact_mod_cast (show J.card ≤ d by simpa using card_le_univ J)
  have cmp := mul_le_mul card (show 3 * (b + (b+y)) ≤ 6 * (y+b) by linarith)
    (by positivity) (Nat.cast_nonneg _)
  change b + J.card * (3 * (b + (b+y))) + y ≤ (6 * (d:ℝ) + 2) * (y+b)
  linarith only [cmp, hb, nn]

end

/-- The disjoint-removal inequality applies inside the deletion with
protected set B ∩ S. It charges this intersection only once. -/
private theorem sumOfRemovalCosts_aux_estimate {E : Type} [DecidableEq E] [Fintype E]
    {L : Finset (Finset E)} {F : Finset E → ℝ} {B X S : Finset E}
    {d m : ℕ} {A : Fin m → Block E d} {b : ℝ}
    (r : Reward L F) (base : B ∈ deletion L X) (hs : S ∈ L)
    (apart : Pairwise fun i j ↦ Disjoint (A i).whole (A j).whole)
    (paid : ∀ i, Removable L B (A i).whole ∧ c F (M (deletion L X) F) B (A i).whole ≤ b) :
    SumBound F (M (deletion L X) F) b B S A := by
  let R := M (deletion L X) F
  have inter : B ∩ S ∈ deletion L X := mem_filter.mpr
    ⟨r.ring.closed.inter (mem_filter.mp base).1 hs, (mem_filter.mp base).2.mono_left inter_subset_left⟩
  refine ⟨?_, sub_nonneg.mpr (intersectionAndUnionRewards_aux_cap inter)⟩
  obtain ⟨f, cmp⟩ := classesOfCheapSets_aux_specialize
  have sup : ∀ᶠ n in atTop, ∀ Y Z, f n (F Y + F Z) ≤ f n (F (Y ∩ Z) + F (Y ∪ Z)) ↔
      F Y + F Z ≤ F (Y ∩ Z) + F (Y ∪ Z) :=
    eventually_all.mpr fun _ ↦ eventually_all.mpr fun _ ↦ cmp _ _
  obtain ⟨n, sm, cap, costs, final⟩ := (sup.and ((eventually_all.mpr fun Y ↦ cmp (F Y) R).and
    ((eventually_all.mpr fun i ↦ cmp (c F R B (A i).whole) b).and
    (cmp (∑ i, h F R B S A i) ((m:ℝ)*b + R - F (B ∩ S)))))).exists
  simp only [map_add] at sm
  have hr : PolyHit.Reward L (fun Y ↦ f n (F Y)) :=
    ⟨r.empty, r.ring.closed.union, r.ring.closed.inter, by rw [r.zero, map_zero],
      fun _ _ y z ↦ (sm _ _).mpr (r.supermodular.reward y z)⟩
  have one (i) : B \ (A i).whole ∈ deletion L X ∧ f n R - f n (F (B \ (A i).whole)) ≤ f n b := by
    refine ⟨mem_filter.mpr ⟨(paid i).1.2, (mem_filter.mp base).2.mono_left sdiff_subset⟩, ?_⟩
    rw [← map_sub]
    exact (costs i).mpr (paid i).2
  have estimate := (PolyHit.removalSum univ (fun i ↦ (A i).whole) (hr.restrict X)
    (fun Y hy ↦ (cap Y).mpr (intersectionAndUnionRewards_aux_cap hy)) base inter
    (fun i _ ↦ (paid i).1.1) (fun _ _ _ _ ne ↦ apart ne) (fun i _ ↦ one i)).2
  have eq (i) : (A i).whole \ (B ∩ S) = (A i).whole \ S := by
    ext x
    have h : x ∈ (A i).whole → x ∈ B := fun hx ↦ (paid i).1.1 hx
    simp only [mem_sdiff, mem_inter]
    tauto
  apply final.mp
  rw [map_sum, map_sub, map_add, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, add_sub_assoc]
  simpa only [eq, card_univ, Fintype.card_fin, inter_left_idem, h, c, map_sub] using estimate

/-- Lemma P.8 (Shrinking the blocks). Assume the least-maximum deletion and
the m admissible blocks there from Section P.5. One vertex in each slot ensures
that every S ∈ ℒ avoiding them satisfies (P.5) and allows all slots to shrink
outside S with T nonzero. Every prescribed choice Yᵢ in the shrunken block i
is removable with c(Yᵢ) ≤ (6d + 2)(hᵢ + b), where b = (q + 1)M. -/
theorem shrinkingTheBlocks (params : Parameters) (d m e q : ℕ) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (X B : Finset E)
    (A : Fin m → Block E d) (setup : ShrinkSetting D e q X B A) :
    let M := M (deletion D.L X) D.𝔉
    let b := (q + 1 : ℝ) * M
    ∃ Ξ, OnePerSlot A Ξ ∧ ∀ S ∈ D.L, Disjoint S Ξ →
      SumBound D.𝔉 M b B S A ∧ ∃ Z, Shrunken D M b B S A Z := by
  intro R b
  let _ : Fact params.p.Prime := ⟨params.prime⟩
  have r := setup.admissible.reward
  have base : B ∈ deletion D.L X := setup.blocks.member
  have good (i) : (A i).In B D.a := setup.blocks.blocks i
  have pay (i) (Y) (hy : (A i).Prescribed Y) : Removable D.L B Y ∧ c D.𝔉 R B Y ≤ b := by
    let C := fun k ↦ if k = i then Y else ∅
    have prescribed (k) : (A k).Prescribed (C k) := by
      by_cases h : k = i
      · subst k; simpa [C] using hy
      exact .inl (ite_eq_right h)
    have eq : univ.biUnion C = Y := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, _, hk⟩ := mem_biUnion.mp hx
        by_cases e : k = i <;> simp [C, e] at hk
        exact hk
      exact fun hx ↦ mem_biUnion.mpr ⟨i, mem_univ _, by simpa [C] using hx⟩
    have res := setup.blocks.removals C prescribed
    change B \ univ.biUnion C ∈ deletion D.L X ∧ -(q:ℝ)*R ≤ D.𝔉 (B \ univ.biUnion C) at res
    rw [eq] at res
    refine ⟨⟨?_, (mem_filter.mp res.1).1⟩, ?_⟩
    · rcases hy with rfl | ⟨J, rfl⟩
      · exact empty_subset _
      refine Subset.trans (union_subset_union Subset.rfl ?_) (good i).1
      exact biUnion_subset.mpr fun j _ ↦ subset_biUnion_of_mem _ (mem_univ j)
    · unfold c b
      linarith only [res.2]
  choose x hx keep using fun i ↦ shrinkingTheBlocks_aux_single (A i) r base (good i) (pay i)
  let pick := fun u : Fin m × Fin d ↦ x u.1 u.2
  let Ξ := univ.image pick
  have mark (i j) : x i j ∈ Ξ := mem_image_of_mem pick (mem_univ (i,j))
  have sub (i j) : (A i).slot j ⊆ (A i).whole :=
    (subset_biUnion_of_mem (A i).slot (mem_univ j)).trans subset_union_right
  have unique (i j k l) (h : x i j ∈ (A k).slot l) : i = k ∧ j = l := by
    have e : i = k := by
      by_contra ne
      exact disjoint_left.mp (setup.blocks.disjoint ne) (sub i j (hx i j)) (sub k l h)
    subst k
    refine ⟨rfl, ?_⟩
    by_contra ne
    exact disjoint_left.mp ((good i).2.2.1 ne) (hx i j) h
  have inj : Function.Injective pick := by
    rintro ⟨i, j⟩ ⟨k, l⟩ eq
    change x i j = x k l at eq
    obtain ⟨rfl, rfl⟩ := unique i j k l (eq.symm ▸ hx k l)
    rfl
  refine ⟨Ξ, ⟨?_, ?_⟩, fun S hs miss ↦ ?_⟩
  · simp [Ξ, card_image_of_injective _ inj, Fintype.card_prod]
  · intro k l
    apply card_eq_one.mpr
    refine ⟨x k l, Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr ⟨mark k l, hx k l⟩))⟩
    intro v hv
    obtain ⟨hv, mem⟩ := mem_inter.mp hv
    obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hv
    obtain ⟨rfl, rfl⟩ := unique i j k l mem
    exact mem_singleton_self _
  · refine ⟨sumOfRemovalCosts_aux_estimate r base hs setup.blocks.disjoint
      (fun i ↦ pay i _ (.inr ⟨univ, rfl⟩)), ?_⟩
    choose Z hZ using fun i ↦ keep i S hs
      (fun j h ↦ disjoint_left.mp miss h (mark i j))
    exact ⟨Z, hZ⟩

/-- Equation (P.5) (Sum of removal costs). Under the hypotheses of Lemma P.8,
the chosen vertices ensure that the costs sum to at most mb + M − 𝔉(B ∩ S)
and the last difference is nonnegative. -/
theorem sumOfRemovalCosts (params : Parameters) (d m e q : ℕ) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (X B : Finset E)
    (A : Fin m → Block E d) (setup : ShrinkSetting D e q X B A) :
    let M := M (deletion D.L X) D.𝔉
    let b := (q + 1 : ℝ) * M
    ∃ Ξ, OnePerSlot A Ξ ∧ ∀ S ∈ D.L, Disjoint S Ξ →
      (∑ i, h D.𝔉 M B S A i) ≤ m * b + M - D.𝔉 (B ∩ S) ∧ M - D.𝔉 (B ∩ S) ≥ 0 := by
  intro R b
  obtain ⟨P, hp, good⟩ := shrinkingTheBlocks params d m e q E D X B A setup
  exact ⟨P, hp, fun S hs miss ↦ (good S hs miss).1⟩

/-- Equation (P.6) (Cost of a prescribed removal). For S and shrunken blocks as
in Lemma P.8 the union Y of the choices Yᵢ is removable. For every nonempty I
containing all indices i with Yᵢ ≠ ∅, we have
𝔉(B ∖ Y) = M − c(Y) ≥ M − (6d + 2) ∑ i ∈ I, (hᵢ + b). -/
theorem costOfPrescribedRemoval (params : Parameters) (d m e q : ℕ) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (X B : Finset E)
    (A : Fin m → Block E d) (setup : ShrinkSetting D e q X B A)
    (Ξ : Finset E) (hΞ : OnePerSlot A Ξ) (S : Finset E) (hS : S ∈ D.L)
    (havoid : Disjoint S Ξ) (Z : Fin m → Fin d → Finset E)
    (Y : Fin m → Finset E) (hY : ∀ i, ((A i).shrink S (Z i)).Prescribed (Y i)) :
    let M := M (deletion D.L X) D.𝔉
    let b := (q + 1 : ℝ) * M
    let η : ℝ := 6 * d + 2
    Shrunken D M b B S A Z →
    let U := univ.biUnion Y
    Removable D.L B U ∧ ∀ I : Finset (Fin m), I.Nonempty → (∀ i, Y i ≠ ∅ → i ∈ I) →
      D.𝔉 (B \ U) = M - c D.𝔉 M B U ∧
        M - c D.𝔉 M B U ≥ M - η * ∑ i ∈ I, (h D.𝔉 M B S A i + b) := by
  intro R b η shrink U
  have base : B ∈ deletion D.L X := setup.blocks.member
  have paid := fun i ↦ (shrink i).2.2 (Y i) (hY i)
  have bound {I : Finset (Fin m)} (hn : I.Nonempty) :=
    costOfPrescribedRemoval_aux_union setup.admissible.reward base Y
      (fun i ↦ η * (h D.𝔉 R B S A i + b)) paid hn
  let i₀ : Fin m := ⟨0, setup.count⟩
  refine ⟨(bound (I := univ) ⟨i₀, mem_univ _⟩).1, fun I ne covers ↦ ?_⟩
  have eq : U = I.biUnion Y := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨i, covers i (nonempty_iff_ne_empty.mp ⟨x, hxi⟩), hxi⟩
    exact biUnion_subset.mpr fun i _ ↦ subset_biUnion_of_mem Y (mem_univ i)
  refine ⟨by simp [c], sub_le_sub_left ?_ _⟩
  rw [eq, mul_sum]
  exact (bound ne).2

section

variable {E : Type} [DecidableEq E] {p : Parameters} {d m e q q₁ : ℕ}
  {D : TestData E p} {X B S Ξ : Finset E} {A : Fin m → Block E d}
  {Z : Fin m → Fin d → Finset E} {C : Block E d}

/-- Coefficients after fixing the bits in B to one. -/
private def glueBlocks_aux_fix (B : Finset E) {r : ℕ} (a : Finset E → ZMod r) (I : Finset E) :=
  if Disjoint I B then ∑ J ∈ B.powerset, a (I ∪ J) else 0

private def glueBlocks_aux_second (D : TestData E p) (B Ξ : Finset E) (b : ℝ) : TestData E p :=
  ⟨deletion D.L Ξ, fun U ↦ D.𝔉 U - (if U = ∅ then 0 else b),
    glueBlocks_aux_fix B D.a, fun i ↦ glueBlocks_aux_fix B (D.P i)⟩

/-- Split each monomial into its part off B and its part in B. -/
private theorem glueBlocks_aux_value {r : ℕ} (a : Finset E → ZMod r) (B S : Finset E) :
    value (glueBlocks_aux_fix B a) S = value a (B ∪ S) := by
  unfold value glueBlocks_aux_fix
  rw [← sum_filter, ← sum_product']
  apply sum_bij' (fun ij _ ↦ ij.1 ∪ ij.2) (fun U _ ↦ (U \ B, U ∩ B))
  · rintro ⟨I, J⟩ h
    obtain ⟨hi, hj⟩ := mem_product.mp h
    exact mem_powerset.mpr (union_subset
      ((mem_powerset.mp (mem_filter.mp hi).1).trans subset_union_right)
      ((mem_powerset.mp hj).trans subset_union_left))
  · intro U hU
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, disjoint_sdiff_self_left⟩,
      mem_powerset.mpr inter_subset_right⟩
    intro x hx
    obtain ⟨mem, miss⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (mem_powerset.mp hU mem)).resolve_left miss
  · rintro ⟨I, J⟩ h
    obtain ⟨hi, hj⟩ := mem_product.mp h
    have dis : Disjoint I B := (mem_filter.mp hi).2
    have sub : J ⊆ B := mem_powerset.mp hj
    apply Prod.ext
    · simp only [union_sdiff_distrib, sdiff_eq_self_of_disjoint dis,
        sdiff_eq_empty_iff_subset.mpr sub, union_empty]
    · simp only [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp dis, inter_eq_left.mpr sub,
        empty_union]
  · exact fun U _ ↦ sdiff_union_inter U B
  · exact fun _ _ ↦ rfl

private theorem glueBlocks_aux_degree {r : ℕ} {a : Finset E → ZMod r}
    (ha : DegreeAtMost d a) (B : Finset E) : DegreeAtMost d (glueBlocks_aux_fix B a) := by
  intro I hi
  unfold glueBlocks_aux_fix
  split
  · exact sum_eq_zero fun J _ ↦ ha _ (hi.trans_le (card_le_card subset_union_left))
  · rfl

private def glueBlocks_aux_trim (C : Block E d) (B : Finset E) : Block E d :=
  ⟨C.O \ B, fun i ↦ C.slot i \ B⟩

/-- The mixed difference of the fixed polynomial is the original top
form on the parts of the slots outside the fixed set. -/
private theorem glueBlocks_aux_last [Fintype E] {r : ℕ} {a : Finset E → ZMod r}
    (ha : DegreeAtMost d a) (hc : C.In S (glueBlocks_aux_fix B a)) :
    (glueBlocks_aux_trim C B).In (B ∪ S) a := by
  let t : PolyHit.Tile E (Fin d) := ⟨C.O, C.slot⟩
  have hf : PolyHit.Degree (Fintype.card (Fin d)) (value a) := by
    rw [Fintype.card_fin]
    exact ⟨a, ha, fun _ ↦ rfl⟩
  have ap : PolyHit.Apart univ C.slot := fun i _ j _ ne ↦ hc.2.2.1 ne
  have good : t.Good S (fun U ↦ value a (B ∪ U)) := by
    refine ⟨hc.1, ap, hc.2.1, ?_⟩
    rw [← funext (glueBlocks_aux_value a B)]
    exact (oneBlock_aux_top (glueBlocks_aux_degree ha B) ap).symm.trans_ne hc.2.2.2
  have g := PolyHit.tileTransfer hf good
  exact ⟨g.sub, g.free, fun i j ↦ g.apart i (mem_univ _) j (mem_univ _),
    (oneBlock_aux_top ha g.apart).trans_ne g.active⟩

private theorem glueBlocks_aux_untrim {Y : Finset E}
    (hy : (glueBlocks_aux_trim C B).Prescribed Y) :
    ∃ W, C.Prescribed W ∧ Y = W \ B := by
  rcases hy with rfl | ⟨J, rfl⟩
  · exact ⟨∅, .inl rfl, by simp⟩
  exact ⟨_, .inr ⟨J, rfl⟩, PolyHit.Tile.trim_cut (⟨C.O, C.slot⟩ : PolyHit.Tile E (Fin d)) B J⟩

private theorem glueBlocks_aux_subset {Y : Finset E} (hy : C.Prescribed Y) : Y ⊆ C.whole := by
  rcases hy with rfl | ⟨J, rfl⟩
  · exact empty_subset _
  exact PolyHit.Tile.cut_sub (⟨C.O, C.slot⟩ : PolyHit.Tile E (Fin d)) J

private theorem glueBlocks_aux_old [Fintype E] {r : ℕ} {a : Finset E → ZMod r}
    {W : Fin d → Finset E} (hc : C.In B a) (sub : ∀ j, W j ⊆ C.slot j \ S)
    (nz : T a W ≠ 0) :
    (C.shrink S W).In (B ∪ S) a ∧ (C.shrink S W).whole ⊆ C.whole \ S := by
  have bound : (C.shrink S W).whole ⊆ C.whole \ S := by
    rw [Block.whole, Block.whole, union_sdiff_distrib, ← PolyHit.union_restrict]
    exact union_subset_union Subset.rfl (biUnion_mono fun i _ ↦ sub i)
  refine ⟨⟨bound.trans (sdiff_subset.trans (hc.1.trans subset_union_left)), ?_, ?_, nz⟩, bound⟩
  · exact fun i ↦ (hc.2.1 i).mono sdiff_subset ((sub i).trans sdiff_subset)
  · exact fun i j ne ↦ (hc.2.2.1 ne).mono ((sub i).trans sdiff_subset) ((sub j).trans sdiff_subset)

private theorem glueBlocks_aux_union (Y : Fin (m+1) → Finset E) :
    univ.biUnion Y = (univ.biUnion fun i : Fin m ↦ Y i.castSucc) ∪ Y (Fin.last m) := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact .inl ⟨j, hi⟩
    exact .inr hi
  rintro (⟨i, hi⟩ | hl)
  · exact ⟨_, hi⟩
  exact ⟨_, hl⟩

private theorem glueBlocks_aux_nonneg {L : Finset (Finset E)} {F : Finset E → ℝ}
    (r : Reward L F) (X : Finset E) : 0 ≤ M (deletion L X) F := by
  rw [← r.zero]
  exact intersectionAndUnionRewards_aux_cap (mem_filter.mpr ⟨r.empty, by simp⟩)

private theorem glueBlocks_aux_mono {L : Finset (Finset E)} {F : Finset E → ℝ}
    (r : Reward L F) (X : Finset E) : M (deletion L X) F ≤ M L F := by
  refine csSup_le ⟨_, ∅, mem_filter.mpr ⟨r.empty, by simp⟩, rfl⟩ ?_
  rintro _ ⟨S, hs, rfl⟩
  exact intersectionAndUnionRewards_aux_cap (mem_filter.mp hs).1

private theorem glueBlocks_aux_base [Fintype E] (setup : ShrinkSetting D e q X B A) :
    -(q : ℝ) * M (deletion D.L X) D.𝔉 ≤ D.𝔉 B := by
  have bound := setup.blocks.removals (fun _ ↦ ∅) (fun _ ↦ .inl rfl)
  have emp : (univ.biUnion fun _ : Fin m ↦ (∅ : Finset E)) = ∅ := by ext; simp
  simpa only [emp, sdiff_empty, TestData.delete, ge_iff_le] using bound.2

/-- Passing from the charged reward back to the original reward only
increases the value of each remaining set. -/
private theorem glueBlocks_aux_new [Fintype E] {b : ℝ} (hb : 0 ≤ b)
    (next : AdmissibleBlocks (glueBlocks_aux_second D B Ξ b) S (fun _ : Fin 1 ↦ C) q₁)
    {Y : Finset E} (hy : C.Prescribed Y) :
    S \ Y ∈ D.L ∧ -(q₁ : ℝ) * M D.L D.𝔉 ≤ D.𝔉 (S \ Y) := by
  let D' := glueBlocks_aux_second D B Ξ b
  have le (U) : D'.𝔉 U ≤ D.𝔉 U := by
    unfold D' glueBlocks_aux_second
    dsimp only
    exact sub_le_self _ (by split <;> first | exact hb | exact le_rfl)
  have cap : M D'.L D'.𝔉 ≤ M D.L D.𝔉 := by
    refine csSup_le ⟨_, S, next.member, rfl⟩ ?_
    rintro _ ⟨U, hu, rfl⟩
    exact (le U).trans (intersectionAndUnionRewards_aux_cap (mem_filter.mp hu).1)
  have pay := next.removals (fun _ ↦ Y) (fun _ ↦ hy)
  change S \ univ.biUnion (fun _ : Fin 1 ↦ Y) ∈ D'.L ∧
    -(q₁ : ℝ) * M D'.L D'.𝔉 ≤ D'.𝔉 (S \ univ.biUnion (fun _ : Fin 1 ↦ Y)) at pay
  have eq : univ.biUnion (fun _ : Fin 1 ↦ Y) = Y := by ext; simp
  rw [eq] at pay
  refine ⟨(mem_filter.mp pay.1).1, le_trans ?_ (pay.2.trans (le _))⟩
  exact mul_le_mul_of_nonpos_left cap (neg_nonpos.mpr (Nat.cast_nonneg _))

/-- Use all m indices in (P.6). The sum bound pays for the intersection
with S once, independently of the number of nonempty removals. -/
private theorem glueBlocks_aux_price [Fintype E] (setup : ShrinkSetting D e q X B A)
    (hΞ : OnePerSlot A Ξ) (hs : S ∈ D.L) (miss : Disjoint S Ξ)
    (low : -(q₁ : ℝ) * M D.L D.𝔉 ≤ D.𝔉 S)
    (Y : Fin m → Finset E) (hy : ∀ i, ((A i).shrink S (Z i)).Prescribed (Y i)) :
    let R := M (deletion D.L X) D.𝔉
    let b := (q + 1 : ℝ) * R
    SumBound D.𝔉 R b B S A → Shrunken D R b B S A Z →
    let η : ℝ := 6 * d + 2
    let U := B \ univ.biUnion Y
    U ∈ D.L ∧ -(η * (2 * m * (q + 1) + q + q₁ + 2)) * M D.L D.𝔉 ≤ D.𝔉 U := by
  intro R b total shrunk η U
  obtain ⟨rem, price⟩ := costOfPrescribedRemoval p d m e q E D X B A setup Ξ hΞ S hs miss Z Y hy shrunk
  have ne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, setup.count⟩, mem_univ _⟩
  obtain ⟨eq, bound⟩ := price univ ne (fun i _ ↦ mem_univ i)
  rw [← eq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at bound
  let H := ∑ i, h D.𝔉 R B S A i
  change R - η * (H + m * b) ≤ D.𝔉 U at bound
  have r := setup.admissible.reward
  have hb : B ∈ D.L := (mem_filter.mp setup.blocks.member).1
  have meet := (intersectionAndUnionRewards E _ _ r B S hb hs).1
  have base : -(q : ℝ) * R ≤ D.𝔉 B := glueBlocks_aux_base setup
  have cap : R ≤ M D.L D.𝔉 := glueBlocks_aux_mono r X
  have nn : 0 ≤ R := glueBlocks_aux_nonneg r X
  have sum : H ≤ m * b + R - D.𝔉 (B ∩ S) := total.1
  have bb : b ≤ (q + 1 : ℝ) * M D.L D.𝔉 :=
    mul_le_mul_of_nonneg_left cap (by positivity)
  have cost : H + m * b ≤ (2 * m * (q + 1) + q + q₁ + 2 : ℝ) * M D.L D.𝔉 := by
    linarith only [sum, cap, base, meet, low, mul_le_mul_of_nonneg_left bb (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg q)]
  refine ⟨rem.2, ?_⟩
  have pos : 0 ≤ η := by unfold η; positivity
  linarith only [nn, bound, mul_le_mul_of_nonneg_left cost pos]

private theorem glueBlocks_aux_remainder {W Y : Finset E} (miss : Disjoint Y S) :
    (B ∪ S) \ (Y ∪ (W \ B)) = (B \ Y) ∪ (S \ W) := by
  ext x
  have h : x ∈ Y → x ∉ S := fun hx ↦ disjoint_left.mp miss hx
  simp only [mem_sdiff, mem_union]
  tauto

end

/-- Proof of Lemma P.5 (Gluing). In the second instance, fixing the bits of B to one
collects the coefficients of I ∪ J for J ⊆ B at each I disjoint from B. Given one block
in S there and the estimates of Lemma P.8 for S, append the part of that block outside B
to the shrunken blocks. These m + 1 blocks in B ∪ S are admissible with constant qNext. -/
theorem glueBlocks (params : Parameters) (d m e q q₁ : ℕ) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (X B : Finset E)
    (A : Fin m → Block E d) (setup : ShrinkSetting D e q X B A)
    (Ξ : Finset E) (hΞ : OnePerSlot A Ξ) (S : Finset E) (C : Block E d)
    (Z : Fin m → Fin d → Finset E) :
    let M := M (deletion D.L X) D.𝔉
    let b := (q + 1 : ℝ) * M
    let fixBits (p : ℕ) (a : Finset E → ZMod p) (I : Finset E) :=
      if Disjoint I B then ∑ J ∈ B.powerset, a (I ∪ J) else 0
    let D' : TestData E params :=
      { L := deletion D.L Ξ
        𝔉 := fun U ↦ D.𝔉 U - (if U = ∅ then 0 else b)
        a := fixBits params.p D.a
        P := fun i ↦ fixBits (params.primes i) (D.P i) }
    AdmissibleBlocks D' S (fun _ : Fin 1 ↦ C) q₁ →
    SumBound D.𝔉 M b B S A → Shrunken D M b B S A Z →
    let last : Block E d := ⟨C.O \ B, fun j ↦ C.slot j \ B⟩
    let blocks : Fin (m + 1) → Block E d := Fin.snoc (fun i ↦ (A i).shrink S (Z i)) last
    let qNext := (6 * d + 2) * (2 * m * (q + 1) + q + q₁ + 2) + q₁ + 1
    AdmissibleBlocks D (B ∪ S) blocks qNext := by
  intro R b fixBits D' next total shrunk last blocks qNext
  change AdmissibleBlocks (glueBlocks_aux_second D B Ξ b) S (fun _ : Fin 1 ↦ C) q₁ at next
  let old (i : Fin m) := (A i).shrink S (Z i)
  have cast (i : Fin m) : blocks i.castSucc = old i := Fin.snoc_castSucc ..
  have final : blocks (Fin.last m) = last := Fin.snoc_last ..
  have r := setup.admissible.reward
  have base : B ∈ D.L := (mem_filter.mp setup.blocks.member).1
  have hs : S ∈ D.L := (mem_filter.mp next.member).1
  have miss : Disjoint S Ξ := (mem_filter.mp next.member).2
  have nn : 0 ≤ R := glueBlocks_aux_nonneg r X
  have hb : 0 ≤ b := by unfold b; positivity
  have prior (i) : (old i).In (B ∪ S) D.a ∧ (old i).whole ⊆ (A i).whole \ S :=
    glueBlocks_aux_old (setup.blocks.blocks i) (shrunk i).1 (shrunk i).2.1
  have fresh : C.In S (glueBlocks_aux_fix B D.a) := next.blocks 0
  have lastSub : last.whole ⊆ S := by
    have eq : last.whole = C.whole \ B :=
      PolyHit.Tile.trim_whole (⟨C.O, C.slot⟩ : PolyHit.Tile E (Fin d)) B
    rw [eq]
    exact sdiff_subset.trans fresh.1
  have free (i) : Disjoint (old i).whole S := disjoint_sdiff_self_left.mono_left (prior i).2
  refine ⟨r.ring.closed.union base hs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← glueBlocks_aux_value D.a B S]
    exact next.primary
  · intro i
    rw [← glueBlocks_aux_value (D.P i) B S]
    exact next.secondary i
  · rw [Fin.forall_fin_succ']
    constructor
    · intro i
      rw [cast]
      exact (prior i).1
    rw [final]
    exact glueBlocks_aux_last setup.admissible.primaryDegree fresh
  · intro i j ne
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · rw [cast, cast]
      exact (setup.blocks.disjoint (fun e ↦ ne (congrArg Fin.castSucc e))).mono
        ((prior i).2.trans sdiff_subset) ((prior j).2.trans sdiff_subset)
    · rw [cast, final]
      exact (free i).mono_right lastSub
    · rw [final, cast]
      exact ((free j).mono_right lastSub).symm
    exact (ne rfl).elim
  intro Y hy
  let Y₀ (i : Fin m) := Y i.castSucc
  have prescribed (i) : (old i).Prescribed (Y₀ i) := by
    rw [← cast]
    exact hy _
  have away : Disjoint (univ.biUnion Y₀) S := by
    rw [disjoint_biUnion_left]
    exact fun i _ ↦ (free i).mono_left (glueBlocks_aux_subset (prescribed i))
  have tail := hy (Fin.last m)
  rw [final] at tail
  obtain ⟨W, hw, eq⟩ := glueBlocks_aux_untrim (C := C) (B := B) tail
  have low : -(q₁ : ℝ) * M D.L D.𝔉 ≤ D.𝔉 S := by
    simpa using (glueBlocks_aux_new hb next (Y := ∅) (.inl rfl)).2
  obtain ⟨left, pay⟩ := glueBlocks_aux_price setup hΞ hs miss low Y₀ prescribed total shrunk
  obtain ⟨right, newPay⟩ := glueBlocks_aux_new hb next hw
  dsimp only
  rw [glueBlocks_aux_union, eq, glueBlocks_aux_remainder away]
  refine ⟨r.ring.closed.union left right, ?_⟩
  have join := (intersectionAndUnionRewards E _ _ r _ _ left right).2
  have cap := intersectionAndUnionRewards_aux_cap (F := D.𝔉) (r.ring.closed.inter left right)
  unfold qNext
  push_cast
  linarith only [pay, newPay, join, cap]

section

variable {E : Type} [DecidableEq E] {p : Parameters} {d m e q : ℕ}
  {D : TestData E p} {X B Ξ : Finset E} {A : Fin m → Block E d}

private theorem manyBlocksStep_aux_delete (hD : Admissible D d) (X : Finset E) :
    Admissible (D.delete X) d := by
  have r := hD.reward
  refine ⟨⟨⟨?_, ?_⟩, mem_filter.mpr ⟨r.empty, by simp⟩, ?_, r.zero⟩,
    hD.primaryDegree, hD.secondaryDegree, hD.passesEmpty, hD.vanishes, ?_⟩
  · intro U hu V hv
    obtain ⟨u, du⟩ := mem_filter.mp hu
    obtain ⟨v, dv⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨r.ring.closed.union u v, disjoint_union_left.mpr ⟨du, dv⟩⟩
  · intro U hu V hv
    obtain ⟨u, du⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨r.ring.closed.inter u (mem_filter.mp hv).1, du.mono_left inter_subset_left⟩
  · exact fun _ _ u v ↦ r.supermodular (mem_filter.mp u).1 (mem_filter.mp v).1
  · exact fun U hu ↦ hD.detects U (mem_filter.mp hu).1

private theorem manyBlocksStep_aux_least [Fintype E] (hd : 1 ≤ d) (he : 1 ≤ e)
    (hD : Admissible D d) (big : e ≤ τ D.L D.𝔉) :
    ∃ X, DeletionSetting D d e X := by
  let choices := univ.filter fun X : Finset E ↦ e ≤ τ (deletion D.L X) D.𝔉
  have empty : ∅ ∈ choices := mem_filter.mpr ⟨mem_univ _, by simpa [deletion] using big⟩
  obtain ⟨X, hx, best⟩ := choices.exists_min_image (fun Y ↦ M (deletion D.L Y) D.𝔉) ⟨_, empty⟩
  exact ⟨X, hd, hD, he, big, (mem_filter.mp hx).2,
    fun Y hy ↦ best Y (mem_filter.mpr ⟨mem_univ _, hy⟩)⟩

private theorem manyBlocksStep_aux_positive [Fintype E] (s : DeletionSetting D d e X) :
    0 < M (deletion D.L X) D.𝔉 := by
  have big := (le_tau_iff_large s.admissible.reward.zero).mp s.least.1
  obtain ⟨U, hu, _, pos⟩ := big ∅ (by rw [card_empty]; exact s.threshold)
  have positive : 0 < D.𝔉 U := by
    by_contra miss
    simp [miss] at pos
  exact positive.trans_le (intersectionAndUnionRewards_aux_cap hu)

/-- Subtracting a nonnegative charge on the nonempty sets preserves
supermodularity. In the disjoint case the intersection pays no charge. -/
private theorem manyBlocksStep_aux_charge {L : Finset (Finset E)} {F : Finset E → ℝ}
    (r : Reward L F) {b : ℝ} (hb : 0 ≤ b) :
    Reward L (fun U ↦ F U - (if U = ∅ then 0 else b)) := by
  refine ⟨r.ring, r.empty, ?_, by simp [r.zero]⟩
  intro U V hu hv
  simp only [Pi.neg_apply, ← neg_add, neg_le_neg_iff]
  by_cases u : U = ∅
  · simp [u]
  by_cases v : V = ∅
  · simp [v, r.zero]
  have uv : U ∪ V ≠ ∅ := (nonempty_iff_ne_empty.mpr u).mono subset_union_left |>.ne_empty
  rw [ite_eq_right u, ite_eq_right v, ite_eq_right uv]
  split <;> linarith only [hb, r.supermodular.reward hu hv]

/-- The second instance tests B ∪ U. Its charge ensures that a positive
U has a positive union with B in the original family. -/
private theorem manyBlocksStep_aux_second [Fintype E] (setup : ShrinkSetting D e q X B A)
    (Ξ : Finset E) :
    let R := M (deletion D.L X) D.𝔉
    let b := (q + 1 : ℝ) * R
    Admissible (glueBlocks_aux_second D B Ξ b) d := by
  intro R b
  have hD := setup.admissible
  have r := hD.reward
  have base : B ∈ deletion D.L X := setup.blocks.member
  have pos : 0 < R := manyBlocksStep_aux_positive setup.toDeletionSetting
  have nn : 0 ≤ b := by unfold b; positivity
  refine ⟨manyBlocksStep_aux_charge (manyBlocksStep_aux_delete hD Ξ).reward nn,
    glueBlocks_aux_degree hD.primaryDegree B,
    fun i ↦ glueBlocks_aux_degree (hD.secondaryDegree i) B, ?_, ?_, ?_⟩
  · intro i
    change value (glueBlocks_aux_fix B (D.P i)) ∅ ≠ 0
    rw [glueBlocks_aux_value, union_empty]
    exact setup.blocks.secondary i
  · change value (glueBlocks_aux_fix B D.a) ∅ = 0
    rw [glueBlocks_aux_value, union_empty]
    exact setup.blocks.primary
  intro U hu positive passing
  have mem : U ∈ D.L := (mem_filter.mp hu).1
  change 0 < D.𝔉 U - (if U = ∅ then 0 else b) at positive
  have paid : b < D.𝔉 U := by
    split at positive
    · next he => simp [he, r.zero] at positive
    exact sub_pos.mp positive
  have inside : B ∩ U ∈ deletion D.L X :=
    mem_filter.mpr ⟨r.ring.closed.inter (mem_filter.mp base).1 mem,
      (mem_filter.mp base).2.mono_left inter_subset_left⟩
  have gain : 0 < D.𝔉 (B ∪ U) := by
    have cap : D.𝔉 (B ∩ U) ≤ R := intersectionAndUnionRewards_aux_cap inside
    have low : -(q : ℝ) * R ≤ D.𝔉 B := glueBlocks_aux_base setup
    have join := (intersectionAndUnionRewards E _ _ r B U (mem_filter.mp base).1 mem).2
    unfold b at paid
    linarith only [paid, cap, low, join]
  change value (glueBlocks_aux_fix B D.a) U = 1
  rw [glueBlocks_aux_value]
  apply hD.detects _ (r.ring.closed.union (mem_filter.mp base).1 mem) gain
  intro i
  rw [← glueBlocks_aux_value (D.P i) B U]
  exact passing i

/-- After excluding the marked slots and any fewer than e₁ additional
points, Lemma P.7 still supplies a set whose reward exceeds the charge. -/
private theorem manyBlocksStep_aux_large [Fintype E] (setup : ShrinkSetting D e q X B A)
    (hΞ : OnePerSlot A Ξ) {e₁ : ℕ}
    (big : (q + 2) * e + m * d + e₁ ≤ τ D.L D.𝔉) :
    let R := M (deletion D.L X) D.𝔉
    let b := (q + 1 : ℝ) * R
    let D' := glueBlocks_aux_second D B Ξ b
    e₁ ≤ τ D'.L D'.𝔉 := by
  intro R b D'
  have pos : 0 < R := manyBlocksStep_aux_positive setup.toDeletionSetting
  have zero : D'.𝔉 ∅ = 0 := by simp [D', glueBlocks_aux_second, setup.admissible.reward.zero]
  apply (le_tau_iff_large zero).mpr
  intro H small
  have bound : (q + 2) * e + (Ξ ∪ H).card ≤ τ D.L D.𝔉 := by
    apply le_trans _ big
    rw [add_assoc]
    exact Nat.add_le_add_left ((card_union_le Ξ H).trans
      (Nat.add_le_add hΞ.1.le small.le)) _
  obtain ⟨S, hs, high⟩ := largeRewardsAfterDeletion p d e E D X setup.toDeletionSetting
    (q + 2) (by omega) (Ξ ∪ H) bound
  obtain ⟨mem, dis⟩ := mem_filter.mp hs
  obtain ⟨miss, free⟩ := disjoint_union_right.mp dis
  have better : b < D.𝔉 S := by
    change (↑(q + 2) : ℝ) * R ≤ D.𝔉 S at high
    push_cast at high
    unfold b
    linarith only [pos, high]
  have paid : 0 < D'.𝔉 S := by
    change 0 < D.𝔉 S - (if S = ∅ then 0 else b)
    have nn : 0 ≤ b := by unfold b; positivity
    split <;> linarith only [nn, better]
  exact ⟨S, mem_filter.mpr ⟨mem, miss⟩, free, by simp [paid]⟩

end

/-- Proof of Lemma P.5 (A second instance). Assume τ ≥ (q + 2)e + md + e₁ and
the given blocks in the deletion of least maximum. After deleting Ξ and charging
b on nonempty sets, the transversal number is at least e₁. -/
theorem secondInstanceTransversal (params : Parameters) (d m e q e₁ : ℕ) (E : Type)
    [Fintype E] [DecidableEq E] (D : TestData E params) (X B : Finset E)
    (A : Fin m → Block E d) (setup : ShrinkSetting D e q X B A)
    (Ξ : Finset E) (hΞ : OnePerSlot A Ξ)
    (hτ : (q + 2) * e + m * d + e₁ ≤ τ D.L D.𝔉) :
    let M := M (deletion D.L X) D.𝔉
    let b := (q + 1 : ℝ) * M
    e₁ ≤ τ (deletion D.L Ξ) (fun U ↦ D.𝔉 U - (if U = ∅ then 0 else b)) := by
  exact manyBlocksStep_aux_large setup hΞ hτ

/-- Lemma P.5, induction step in Section P.6. Use the m-block bound on the deletion
of least maximum and the one-block bound on the second instance. Gluing gives the
specified threshold and removal constant for m + 1 blocks. -/
theorem manyBlocksStep (params : Parameters) (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (e₁ q₁ e q : ℕ) (he₁ : 1 ≤ e₁) (he : 1 ≤ e)
    (base : BlockBound params d 1 e₁ q₁) (ih : BlockBound params d m e q) :
    let η := 6 * d + 2
    let eNext := (q + 2) * e + m * d + e₁
    let qNext := η * (2 * m * (q + 1) + q + q₁ + 2) + q₁ + 1
    BlockBound params d (m + 1) eNext qNext := by
  intro η eNext qNext E _ _ D hD big
  have large : e ≤ τ D.L D.𝔉 := by
    apply le_trans _ big
    unfold eNext
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < q + 2)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  obtain ⟨X, setting⟩ := manyBlocksStep_aux_least hd he hD large
  obtain ⟨B, A, stock⟩ := ih E (D.delete X) (manyBlocksStep_aux_delete hD X) setting.least.1
  have setup : ShrinkSetting D e q X B A := ⟨setting, hm, stock⟩
  obtain ⟨Ξ, marks, keep⟩ := shrinkingTheBlocks params d m e q E D X B A setup
  let b := (q + 1 : ℝ) * M (deletion D.L X) D.𝔉
  let D' := glueBlocks_aux_second D B Ξ b
  have size : e₁ ≤ τ D'.L D'.𝔉 :=
    secondInstanceTransversal params d m e q e₁ E D X B A setup Ξ marks big
  obtain ⟨S, C, next⟩ := base E D' (manyBlocksStep_aux_second setup Ξ) size
  have hs : S ∈ deletion D.L Ξ := next.member
  obtain ⟨total, Z, shrunk⟩ := keep S (mem_filter.mp hs).1 (mem_filter.mp hs).2
  have same : (fun _ : Fin 1 ↦ C 0) = C :=
    funext fun i ↦ congrArg C (Subsingleton.elim _ i)
  rw [← same] at next
  exact ⟨_, _, glueBlocks params d m e q q₁ E D X B A setup Ξ marks S (C 0) Z next total shrunk⟩

/-- Lemma P.5 (Many blocks). For any bound ϱ at degree d − 1, start with the constants
of Lemma P.6. Iterating the recurrence in Section P.6 gives a threshold eₘ and a
removal constant qₘ for m pairwise disjoint admissible blocks. -/
theorem manyBlocks (params : Parameters) (d : ℕ) (hd : 1 ≤ d)
    (ϱ : ℕ) (ih : PrimaryBound params (d - 1) ϱ) (m : ℕ) (hm : 1 ≤ m) :
    let n := n₀ params d
    let e₁ := n + ϱ
    let q₁ := n + d.choose 2 + d
    let η := 6 * d + 2
    let step (bounds : ℕ × ℕ) (k : ℕ) :=
      let (e, q) := bounds
      ((q + 2) * e + k * d + e₁, η * (2 * k * (q + 1) + q + q₁ + 2) + q₁ + 1)
    -- Start with Lemma P.6 and pass from k to k + 1 blocks for k = 1, …, m − 1.
    let (e, q) := (List.range' 1 (m - 1)).foldl step (e₁, q₁)
    BlockBound params d m e q := by
  intro n e₁ q₁ η step
  have hn : 1 ≤ n := by
    unfold n n₀ commonCubeLength
    apply List.foldlRecOn (motive := fun s : ℕ ↦ 1 ≤ s)
    · exact le_rfl
    · intro s hs p _
      exact hs.trans (Nat.le_mul_of_pos_right _ (Nat.add_pos_left Nat.one_pos _))
  have he₁ : 1 ≤ e₁ := hn.trans (Nat.le_add_right _ _)
  have base : BlockBound params d 1 e₁ q₁ := oneBlock params d hd ϱ ih
  let bounds (k : ℕ) := (List.range' 1 (k - 1)).foldl step (e₁, q₁)
  have build : 1 ≤ (bounds m).1 ∧ BlockBound params d m (bounds m).1 (bounds m).2 := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨he₁, base⟩
    | succ k hk prev =>
      have next : bounds (k + 1) = step (bounds k) k := by
        unfold bounds
        rw [show k + 1 - 1 = k - 1 + 1 by omega, List.range'_1_concat,
          show 1 + (k - 1) = k by omega, List.foldl_append]
        rfl
      rw [next]
      generalize bounds k = pair at prev ⊢
      obtain ⟨e, q⟩ := pair
      exact ⟨he₁.trans (Nat.le_add_left _ _),
        manyBlocksStep params d k hd hk e₁ q₁ e q he₁ prev.1 base prev.2⟩
  change let (e, q) := bounds m; BlockBound params d m e q
  generalize bounds m = pair at build ⊢
  cases pair
  exact build.2

/-- Lemma P.5 (Many blocks). Assuming Proposition P.3 at degree d − 1, for
each positive m there are uniform constants eₘ and qₘ giving m disjoint
admissible blocks whenever the transversal number is at least eₘ. -/
theorem manyBlocksExists (params : Parameters) (d : ℕ) (hd : 1 ≤ d)
    (ih : ∃ ϱ, PrimaryBound params (d - 1) ϱ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ e q : ℕ, BlockBound params d m e q := by
  obtain ⟨ρ, lower⟩ := ih
  have expose (p : ℕ × ℕ) (h : let (e, q) := p; BlockBound params d m e q) :
      ∃ e q, BlockBound params d m e q := by
    cases p
    exact ⟨_, _, h⟩
  exact expose _ (manyBlocks params d hd ρ lower m hm)

end GroupOptimization.DeltaModularIP
