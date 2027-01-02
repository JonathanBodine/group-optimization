import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ThreeTerminalsAndTheMinorSetHelpers
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.TuSectionForRowSpacesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open Shared.splittingFromLongestPartitions_aux_Proof
open private largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open ProgramBounds (Fast Solves)

namespace tuSectionForRowSpaces_aux_data

open Shared Shared.Gain Shared.Terrain
open Shared.tuSectionForRowSpaces_aux_Proof
open minorBoundOfSystem_aux_Proof fewZeroPins_aux_Proof Finset

variable {S : TUBlocks n} {r v q : ℕ}

private def tuSectionForRowSpaces_aux_neg (Λ : TerminalList v) :=
  univ.filter fun u ↦ Λ.sign u = some (-1)

private abbrev tuSectionForRowSpaces_aux_frame (S : TUBlocks n) (f : Fin S.t → Fin n) :
    Terminals.Frame n :=
  ⟨S.m, S.v, S.M, S.P, Function.extend f S.part (fun _ ↦ ∅),
    Function.extend f (fun i ↦ fewZeroPins_aux_sites (S.Λ i)) (fun _ ↦ ∅),
    Function.extend f (fun i ↦ tuSectionForRowSpaces_aux_neg (S.Λ i)) (fun _ ↦ ∅)⟩

private theorem tuSectionForRowSpaces_aux_sign {f : Fin S.t → Fin n} (hf : Function.Injective f)
    {i : Fin S.t} {u : Fin S.v} {a : ℤˣ} (hu : (S.Λ i).sign u = some a) :
    (tuSectionForRowSpaces_aux_frame S f).signs (f i) u = a := by
  rcases Int.units_eq_one_or a with h|h <;> subst a <;>
    simp [Terminals.Frame.signs, tuSectionForRowSpaces_aux_frame, hf.extend_apply,
      tuSectionForRowSpaces_aux_neg, hu]

private theorem tuSectionForRowSpaces_aux_balanced {f : Fin S.t → Fin n}
    (hf : Function.Injective f) (V : Finset (Fin S.v))
    (no : ¬ ∃ C : S.linkGraph.Cycle, C.Unbalanced ∧ Set.range C.vertex ⊆ ↑V) :
    (tuSectionForRowSpaces_aux_frame S f).balanced V := by
  obtain ⟨s, good⟩ := threeTerminalsAndTheMinorSet_aux_signed.signs S V no
  let η : Fin S.v → ℤ := fun i ↦ if h : i ∈ V then (s ⟨i, h⟩ : ℤ) else 1
  refine ⟨η, ?_, ?_⟩
  · intro i
    unfold η
    split
    · rename_i h
      rcases Int.units_eq_one_or (s ⟨i,h⟩) with e|e <;> simp [e]
    simp
  intro j u hu w hw a b
  by_cases hj : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [tuSectionForRowSpaces_aux_frame, hf.extend_apply, fewZeroPins_aux_sites,
      mem_filter, mem_univ, true_and] at a b
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp a
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp b
    by_cases ne : u = w
    · subst w; rfl
    obtain ⟨e, he, ae⟩ := minorBoundOfSystem_aux_pair hd ht ne
    have eq : s ⟨u,hu⟩ * s ⟨w,hw⟩ = d * t :=
      (good e ⟨_,hu⟩ ⟨_,hw⟩ he).symm.trans (by simpa using ae)
    have prod : s ⟨u,hu⟩ * d = s ⟨w,hw⟩ * t := by
      calc
        _ = s ⟨w,hw⟩ * (s ⟨u,hu⟩ * s ⟨w,hw⟩) * d := by
          rw [mul_left_comm, Int.units_mul_self, mul_one]
        _ = _ := by rw [eq, mul_assoc, mul_comm d, mul_assoc, Int.units_mul_self, mul_one]
    rw [tuSectionForRowSpaces_aux_sign hf hd, tuSectionForRowSpaces_aux_sign hf ht]
    unfold η
    rw [dite_eq_left hu, dite_eq_left hw]
    exact congrArg Units.val prod
  simp [tuSectionForRowSpaces_aux_frame, Function.extend_apply' _ _ _ hj] at a

private theorem tuSectionForRowSpaces_aux_coherent (hs : S.System) (hi : S.Independent)
    (pack : S.linkGraph.PackingAtMost q) :
    ∃ F : Terminals.Frame n, Coherent F q ∧ F.space = row (S.M.fromRows S.P) := by
  choose f mem using fun i ↦ (hs.1.1 i).1
  have uniq {i j u} (a : u ∈ S.part i) (b : u ∈ S.part j) : i = j := by
    by_contra ne
    exact disjoint_left.mp (hs.1.2.1 ne) a b
  have hf : Function.Injective f := fun i j h ↦ uniq (mem i) (h.symm ▸ mem j)
  let F := tuSectionForRowSpaces_aux_frame S f
  have part (i) : F.S (f i) = S.part i := hf.extend_apply S.part (fun _ ↦ ∅) i
  have owner {a j} (h : a ∈ F.S j) : ∃ i, f i = j ∧ a ∈ S.part i := by
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      exact ⟨i, rfl, by rwa [part] at h⟩
    simp [F, Function.extend_apply' _ _ _ hj] at h
  have sys : SignedCycles.System S := ⟨hs.1, hs.2.1, hs.2.2.2⟩
  refine ⟨F, ⟨?_, ?_, minorBoundOfSystem_aux_private sys, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    obtain ⟨i, hj⟩ := hs.2.1 j
    refine ⟨f i, by change j ∈ F.S (f i); rwa [part], ?_⟩
    intro k hk
    obtain ⟨l, rfl, hl⟩ := owner hk
    exact congrArg f (uniq hl hj)
  · intro l
    obtain ⟨i, h⟩ := hs.1.2.2 l
    exact ⟨f i, by rw [part]; exact h⟩
  · have swap : ((overQ F.P).fromRows (overQ F.M)).row =
        (overQ (S.M.fromRows S.P)).row ∘ (Equiv.sumComm _ _) := by
      funext i; cases i <;> rfl
    rw [swap]
    exact LinearIndependent.comp hi _ (Equiv.sumComm _ _).injective
  · intro j z cz on
    obtain ⟨i, y, cy, exp, eq⟩ := minorBoundOfSystem_aux_local sys cz
    obtain ⟨a, ha⟩ := Function.ne_iff.mp cy.1
    have ne : z a.val ≠ 0 := by rw [eq]; simpa [minorBoundOfSystem_aux_pad] using ha
    obtain ⟨l, rfl, hl⟩ := owner (a := a.val) (j := j) (Classical.byContradiction fun h ↦ ne (on _ h))
    obtain rfl := uniq a.property hl
    have incl : (S.Λ i).entries ⊆ F.terminals (f i) := by
      rintro x (⟨_,rfl⟩|⟨u,b,hb,rfl⟩)
      · exact Set.mem_insert _ _
      refine Set.mem_insert_of_mem _ ⟨u, ?_, ?_⟩
      · change u ∈ F.sites (f i)
        simpa [F, tuSectionForRowSpaces_aux_frame, hf.extend_apply] using fewZeroPins_aux_site _ hb
      · unfold Terminals.Frame.site F
        rw [tuSectionForRowSpaces_aux_sign hf hb]; rfl
    change ∃ x ∈ F.terminals (f i), ∃ y ∈ F.terminals (f i), S.P *ᵥ z = x - y
    rw [exp]
    rcases hs.2.2.2 i y cy with h|⟨x,hx,v,hv,h⟩
    · exact ⟨0, Set.mem_insert _ _, 0, Set.mem_insert _ _, by rw [h, sub_self]⟩
    exact ⟨x, incl hx, v, incl hv, h⟩
  · intro m V dis bad
    by_contra! h
    let g := Fin.castLEEmb (show q+1 ≤ m from h)
    have ex (i : Fin (q+1)) : ∃ C : S.linkGraph.Cycle,
        C.Unbalanced ∧ Set.range C.vertex ⊆ ↑(V (g i)) :=
      Classical.byContradiction fun no ↦
        bad _ (tuSectionForRowSpaces_aux_balanced (S := S) hf _ no)
    choose C neg sub using ex
    refine pack ⟨C, neg, fun i j ne ↦ ?_⟩
    exact Disjoint.mono (sub i) (sub j) (Finset.disjoint_coe.mpr (dis (g.injective.ne ne)))
  · exact (Complement.stack_space S.M S.P).symm.trans
      (StackedBound.span_of_stack S.M S.P).symm

private theorem tuSectionForRowSpaces_aux_copies {C : Matrix (Fin n) (Fin r) ℤ}
    (hc : CopyMatrix C) (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ (π : Fin r → Fin n) (τ : Fin r → ℤ), (∀ i, |τ i| = 1) ∧
      kernel (copied A π τ) = (kernel A).comap (overQ C).mulVecLin := by
  choose π s hs using hc.1
  let τ := fun i ↦ (s i : ℤ)
  refine ⟨π, τ, ?_, ?_⟩
  · intro i
    rcases Int.units_eq_one_or (s i) with h|h <;> simp [τ,h]
  have mat : copied A π τ = A * C := by
    ext i j
    have col (l) : C l j = signedUnit (π j) (s j) l := congrFun (hs j) l
    rw [Matrix.mul_apply]
    simp [col, signedUnit, mul_ite, tuSectionForRowSpaces_aux_Proof.copied, signedCols, τ]
  rw [mat]
  ext x
  change overQ (A * C) *ᵥ x = 0 ↔ overQ A *ᵥ overQ C *ᵥ x = 0
  rw [mulVec_mulVec, overQ, Matrix.map_mul]; rfl

private theorem tuSectionForRowSpaces_aux_signing (A : Matrix (Fin m) (Fin n) ℤ)
    (ε : Fin n → ℤˣ) :
    kernel (signedCols A fun i ↦ ε i) = signedSpace (kernel A) ε := by
  exact (fewZeroPins_aux_sign_eq A ε).symm

private theorem tuSectionForRowSpaces_aux_words {A : Matrix (Fin m) (Fin n) ℤ}
    {c : ℕ} (J : Set (Fin n)) (one : 1 ∈ sect (kernel A) J) (few : FewWords (sect (kernel A) J) c) :
    A *ᵥ (fun i ↦ if i ∈ J.toFinset then 1 else 0) = 0 ∧ PackLimit A J.toFinset c := by
  constructor
  · obtain ⟨x, ker, off, val⟩ := Shared.Binary.mem_sectionSpace.mp one
    let u : Fin n → ℤ := fun i ↦ if i ∈ J.toFinset then 1 else 0
    have eq : intVec ℚ u = x := by
      funext i
      by_cases hi : i ∈ J
      · simpa [intVec, u, hi] using (show x i = 1 from congrFun val ⟨i,hi⟩).symm
      simpa [intVec, u, hi] using (show x i = 0 from congrFun off ⟨i,hi⟩).symm
    change overQ A *ᵥ x = 0 at ker
    have cast : intVec ℚ (A *ᵥ u) = overQ A *ᵥ intVec ℚ u :=
      funext ((Int.castRingHom ℚ).map_mulVec A u)
    rw [eq, ker] at cast
    change A *ᵥ u = 0
    simpa [funext_iff, intVec] using cast
  intro t y word load
  by_contra! lt
  let e := Fin.castLEEmb (show c+1 ≤ t from lt)
  let z (i : Fin (c+1)) (j : J) := y (e i) j.val
  refine few ⟨z, ?_, ?_⟩
  · intro i
    obtain ⟨on, bits, ker, nz⟩ := word (e i)
    have off (j : Fin n) (hj : j ∉ J) : y (e i) j = 0 := on j (by simpa)
    refine ⟨fun j ↦ bits _, ?_, ?_⟩
    · intro h
      apply nz
      funext j
      by_cases hj : j ∈ J
      · exact congrFun h ⟨j,hj⟩
      exact off j hj
    refine Shared.Binary.mem_sectionSpace.mpr ⟨intVec ℚ (y (e i)), ?_, ?_, rfl⟩
    · change overQ A *ᵥ intVec ℚ (y (e i)) = 0
      funext j
      refine ((Int.castRingHom ℚ).map_mulVec A _ j).symm.trans ?_
      simp [ker]
    · funext j
      exact Int.cast_eq_zero.mpr (off _ j.property)
  intro i j ne
  apply Set.disjoint_left.mpr
  intro a hi hj
  have hi' := ((word (e i)).2.1 a.val).resolve_left hi
  have hj' := ((word (e j)).2.1 a.val).resolve_left hj
  have h := (sum_le_sum_of_subset_of_nonneg (s := {e i,e j}) (f := fun l ↦ y l a.val)
    (subset_univ _) (fun l _ _ ↦ by rcases (word l).2.1 a.val with h|h <;> simp [h])).trans (load a.val)
  simp [e.injective.ne ne, hi', hj'] at h

private theorem tuSectionForRowSpaces_aux_regular (A : Matrix (Fin m) (Fin n) ℤ) (B : Finset (Fin n))
    (reg : HasTUBasis (Shared.Binary.dual (Cap.rowSpace (restrictCols B A)))) :
    TUKernel (sect (kernel A) (B : Set (Fin n))) := by
  have h : Cap.rho (Cap.rowSpace (restrictCols B A)) = 1 := by
    have h := rho_eq_one_iff_hasTUBasis.mpr reg
    rwa [Cap.rho_dual] at h
  let e := B.orderIsoOfFin rfl
  let f : (↑(B : Set (Fin n))) → Fin B.card := e.symm
  let π := B.orderEmbOfFin rfl
  have comp : π ∘ f = (Subtype.val : B → Fin n) :=
    funext fun i ↦ congrArg Subtype.val (e.apply_symm_apply i)
  obtain ⟨a, T, pres, tu⟩ := hasTUBasis_of_rho_eq_one h
  have project : Cap.rowSpace (T.submatrix id f) =
      Shared.Binary.project (Cap.rowSpace A) (B : Set (Fin n)) := by
    have read {r : ℕ} {I K : Type} (T : Matrix (Fin r) I ℤ) (g : K → I) :
        Cap.rowSpace (T.submatrix id g) = Replication.copies (Cap.rowSpace T) g :=
      Replication.span_read _ _
    have eq : Cap.rowSpace T = Cap.rowSpace (A.submatrix id π) := pres.2
    rw [read, eq, read, Replication.copies_comp, comp]
    rfl
  refine ⟨a, T.submatrix id f, tu.submatrix _ _, ?_⟩
  have ker : kernel A = Shared.Binary.dual (Cap.rowSpace A) := (Cap.dual_rowSpace A).symm
  rw [ker, sect_eq, ← Shared.Binary.dual_project, ← project]
  exact Cap.dual_rowSpace _

private theorem tuSectionForRowSpaces_aux_component {A : Matrix (Fin m) (Fin n) ℤ}
    {U : Matrix (Fin r) (Fin n) ℤ} (eq : kernel A = kernel U) :
    Component A U id := by
  have dual : Shared.Binary.dual (Cap.rowSpace A) =
      Shared.Binary.dual (Cap.rowSpace U) :=
    (Cap.dual_rowSpace _).trans (eq.trans (Cap.dual_rowSpace _).symm)
  have rows : Cap.rowSpace A = Cap.rowSpace U := by
    simpa only [Shared.Binary.dual_dual] using congrArg Shared.Binary.dual dual
  exact ⟨Function.injective_id, fun _ h ↦ real_kernel_mono rows.ge h,
    fun _ _ _ h _ ↦ real_kernel_mono rows.le h⟩

end tuSectionForRowSpaces_aux_data
open tuSectionForRowSpaces_aux_data Shared Shared.Gain
  Shared.Terrain Shared.tuSectionForRowSpaces_aux_Proof Finset in
/-- Lemma 18.4 (A TU section for row spaces). In the signed space U on copies,
move a small nonnegative vector to a TU section inside its support, preserving
the integral level and increasing its infinity norm by at most a bounded factor. -/
theorem tuSectionForRowSpaces (c D q k₀ : ℕ) (hc : 1 ≤ c) (hD : 1 ≤ D) :
    ∃ cᵣ : ℝ, 0 < cᵣ ∧ ∀ {n r m : ℕ} (S : TUBlocks n) (C : Matrix (Fin n) (Fin r) ℤ)
      (J : Set (Fin r)) (ε : Fin r → ℤˣ) (T_U : Matrix (Fin m) (Fin r) ℤ)
      (F_U : Matrix (Fin k₀) (Fin r) ℤ),
      S.System → S.Independent → S.linkGraph.PackingAtMost q → CopyMatrix C →
      let R' := (row (S.M.fromRows S.P)).comap (overQ C).mulVecLin
      let U := signedSpace R' ε
      1 ∈ sect R' J → FewWords (sect R' J) c → U = kernel T_U →
      LinearIndependent ℚ (overQ (T_U.fromRows F_U)).row → DeltaModular (T_U.fromRows F_U) D →
      ∀ x ∈ U, 0 ≤ x → Function.support x ⊆ J →
        (∃ b : Fin k₀ → ℤ, overQ F_U *ᵥ x = intVec ℚ b) → ‖x‖ ≤ 1 / cᵣ →
        ∃ J' ⊆ Function.support x, ∃ x' ∈ U, 0 ≤ x' ∧ Function.support x' ⊆ J' ∧
          overQ F_U *ᵥ x' = overQ F_U *ᵥ x ∧ ‖x'‖ ≤ cᵣ * ‖x‖ ∧ TUKernel (sect U J') := by
  let a := (sectionFactor k₀ D c q : ℝ)
  have ap : 0 < a := by unfold a sectionFactor sectionHeight; positivity
  refine ⟨2 * a, by positivity, ?_⟩
  intro n r m S C J ε A W hs hi pack cp R U one few eq full delta x hx px sub level small
  obtain ⟨b, hb⟩ := level
  obtain ⟨H, good, sp⟩ := tuSectionForRowSpaces_aux_coherent hs hi pack
  obtain ⟨T, pr⟩ := Cap.exists_presentation (Shared.Binary.dual H.space)
  have kt : kernel T = row (S.M.fromRows S.P) := by
    change LinearMap.ker (T.map (Int.castRingHom ℚ)).mulVecLin = _
    rw [← Cap.dual_rowSpace, pr.2, Shared.Binary.dual_dual, sp]
  obtain ⟨π, τ, unit, copy⟩ := tuSectionForRowSpaces_aux_copies cp T
  rw [kt] at copy
  let V := tuSectionForRowSpaces_aux_Proof.copied T π τ
  have kv : kernel V = R := copy
  rw [← kv] at one few
  obtain ⟨vo, lim⟩ := tuSectionForRowSpaces_aux_words J one few
  let σ := fun j ↦ (ε j : ℤ)
  have signs (j) : |σ j| = 1 := by
    rcases Int.units_eq_one_or (ε j) with h|h <;> simp [σ,h]
  let L := signedCols V σ
  have kl : kernel L = U := (tuSectionForRowSpaces_aux_signing V ε).trans
    (congrArg (fun X ↦ signedSpace X ε) kv)
  have comp : Component A L id := tuSectionForRowSpaces_aux_component (eq.symm.trans kl.symm)
  have minor : MaxMinors (A.fromRows W) D := by
    have h := largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max full
    exact ⟨h.pivot, fun i ↦ (h.bound i).trans ((rankMinorMax_le_iff _ _).mpr delta)⟩
  let z := fun i ↦ (x i : ℝ)
  have on : On J.toFinset (z ∘ id) := by
    intro i h
    exact Rat.cast_eq_zero.mpr (Classical.byContradiction fun ne ↦ h (Set.mem_toFinset.mpr (sub ne)))
  have lev : Leveled A W b ‖x‖ z := by
    rw [eq] at hx
    change overQ A *ᵥ x = 0 at hx
    refine ⟨fun i ↦ ⟨by unfold z; exact_mod_cast (show 0 ≤ x i from px i), ?_⟩, ?_, ?_⟩
    · calc
        z i ≤ ‖(x i : ℝ)‖ := le_abs_self _
        _ = ‖x i‖ := Rat.norm_cast_real _
        _ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl i
    · funext i
      have h := congrArg (fun t : ℚ ↦ (t : ℝ)) (congrFun hx i)
      simpa [z, realMatrix, overQ, mulVec, dotProduct] using h
    · funext i
      have h := congrArg (fun t : ℚ ↦ (t : ℝ)) (congrFun hb i)
      simpa [z, realMatrix, overQ, mulVec, dotProduct, realGain, intVec] using h
  have low : ‖x‖ ≤ 1 / a := small.trans (one_div_le_one_div_of_le ap (by linarith))
  obtain ⟨y, inside, load, reg⟩ := tuSectionForRowSpaces_aux_sectionSelection k₀ D c q
    hD hc H good T pr.2 π τ unit J.toFinset vo lim σ signs A W id comp minor
      ‖x‖ z b (norm_nonneg _) low on lev
  let B := univ.filter fun i ↦ y i ≠ 0
  have byx : (B : Set (Fin r)) ⊆ Function.support x := by
    intro i h hi
    exact (mem_filter.mp h).2 (inside i (by simp [z, hi]))
  have regB : HasTUBasis (Shared.Binary.dual (Cap.rowSpace (restrictCols B L))) := by
    have pos : positions id B = B := by ext; simp [positions]
    change HasTUBasis (Shared.Binary.dual (Cap.rowSpace (restrictCols (positions id B) L))) at reg
    rwa [pos] at reg
  have tu := tuSectionForRowSpaces_aux_regular L B regB
  rw [kl] at tu
  have yn : On B y := by intro i hi; by_contra ne; exact hi (mem_filter.mpr ⟨mem_univ _,ne⟩)
  let rhs : Fin m ⊕ Fin k₀ → ℤ := Sum.elim 0 b
  have he : realMatrix (A.fromRows W) *ᵥ y = fun i ↦ (rhs i : ℝ) := by
    funext i
    cases i with
    | inl i =>
      change (realMatrix A *ᵥ y) i = ((0 : ℤ) : ℝ)
      simp [load.2.1]
    | inr i => exact congrFun load.2.2 i
  obtain ⟨w, pw, onw, norm, aw⟩ := tuSectionForRowSpaces_aux_approx minor rhs B y yn
    (show 0 ≤ a * ‖x‖ by positivity) ((le_div_iff₀' ap).mp low) load.1 he
  refine ⟨B, byx, w, ?_, pw, ?_, ?_, by rwa [mul_assoc], ?_⟩
  · rw [eq]
    change overQ A *ᵥ w = 0
    funext i
    exact (congrFun aw (Sum.inl i)).trans (Int.cast_zero)
  · exact fun i h ↦ Classical.byContradiction fun hi ↦ h (onw _ hi)
  · rw [hb]
    exact funext fun i ↦ congrFun aw (Sum.inr i)
  · convert tu using 1

end GroupOptimization.DeltaModularIP.StableBox
end
