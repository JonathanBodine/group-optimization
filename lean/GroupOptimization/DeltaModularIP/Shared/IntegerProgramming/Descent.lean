import GroupOptimization.DeltaModularIP.Shared.Binary.TangleClosure
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Contract
import GroupOptimization.DeltaModularIP.Shared.Saturation.Regular
import GroupOptimization.DeltaModularIP.Shared.Grid.Pack

/-!
# A rational lift of a regular binary space

Select a rational row basis of the original totally unimodular witness.
A nonzero maximal minor of this basis must be a unit. Consequently its
rows already generate the saturated binary reduction, even when the
original witness had dependent rows.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared

open Matrix Submodule

variable {ι : Type} {r : ℕ}

/-- Select an integral presentation by retaining independent rows. -/
theorem Cap.exists_presentation_submatrix (T : Matrix (Fin r) ι ℤ) :
    ∃ (k : ℕ) (f : Fin k ↪ Fin r), Cap.Presents (T.submatrix f id) (Cap.rowSpace T) := by
  classical
  obtain ⟨κ, g, hg, hs, hi⟩ :=
    exists_linearIndependent' ℚ (T.map (Int.castRingHom ℚ)).row
  let _ : Finite κ := Finite.of_injective g hg
  let _ := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, ⟨g ∘ e, hg.comp e.injective⟩, hi.comp e e.injective, ?_⟩
  change span ℚ (Set.range (((T.map (Int.castRingHom ℚ)).row ∘ g) ∘ e)) = _
  rw [e.surjective.range_comp]
  exact hs

namespace Binary

open Saturation

variable [Fintype ι]

/-- A TU witness itself gives the required lift, with the same labels. -/
theorem tu_lift {T : Matrix (Fin r) ι ℤ} (hT : T.IsTotallyUnimodular) :
    Cap.AtMost (Cap.rowSpace T) 1 ∧ modTwo (Cap.rowSpace T) = rowSpace T := by
  obtain ⟨k, f, hA⟩ := Cap.exists_presentation_submatrix T
  let A := T.submatrix f id
  have hle (I : Fin k → ι) : Cap.magnitude A I ≤ 1 := by
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype _).mp
      (hT.submatrix f id) (Fin k) id I
    rw [Cap.magnitude, ← hs]
    cases s <;> decide
  refine ⟨⟨k, A, hA, fun I ↦ (Nat.div_le_self _ _).trans (hle I)⟩, ?_⟩
  obtain ⟨I, hi⟩ := hA.exists_ne_zero
  have hone : Cap.magnitude A I = 1 := le_antisymm (hle I) (Nat.pos_of_ne_zero hi)
  have hc : ¬ 2 ∣ Cap.content A := by
    intro hd
    have he := dvd_trans hd (Cap.content_dvd A I)
    rw [hone] at he
    exact (by decide : ¬ 2 ∣ (1 : ℕ)) he
  apply le_antisymm
  · rw [← rowSpace_eq_modTwo_of_odd_content hA hc]
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact subset_span ⟨f i, rfl⟩
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_modTwo.mpr ⟨T i, subset_span ⟨i, rfl⟩, rfl⟩

/-- Every regular binary space is a saturated reduction at cap one. -/
theorem Regular.exists_lift {U : Submodule (ZMod 2) (ι → ZMod 2)} (h : Regular U) :
    ∃ L : Submodule ℚ (ι → ℚ), Cap.AtMost L 1 ∧ modTwo L = U := by
  obtain ⟨_, T, hT, rfl⟩ := h
  exact ⟨Cap.rowSpace T, tu_lift hT⟩

end Binary

end GroupOptimization.DeltaModularIP.Shared

/-! # Regularity under duality and coordinate minors

We use cap-one rational lifts throughout, so closure needs no independent
matroid representation theorem.
-/

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Saturation Module

variable {ι : Type} [Fintype ι]

namespace Binary

variable {U : Submodule (ZMod 2) (ι → ZMod 2)}

theorem Regular.dual (h : Regular U) : Regular (Binary.dual U) := by
  obtain ⟨L,hL,rfl⟩ := h.exists_lift
  rw [← modTwo_dual]
  exact regular_modTwo_of_atMost_one (Cap.atMost_dual_iff.mpr hL)

@[simp] theorem regular_dual_iff : Regular (dual U) ↔ Regular U :=
  ⟨fun h ↦ by simpa using h.dual,Regular.dual⟩

theorem Regular.project (h : Regular U) (S : Set ι) : Regular (Binary.project U S) := by
  classical
  obtain ⟨L,hL,rfl⟩ := h.exists_lift
  rw [project_modTwo_of_atMost_one hL]
  exact regular_modTwo_of_atMost_one (hL.project S)

theorem Regular.sectionSpace (h : Regular U) (S : Set ι) :
    Regular (Binary.sectionSpace U S) := by
  classical
  rw [← regular_dual_iff,dual_sectionSpace]
  exact h.dual.project S

variable (U)

theorem regularDistance_dual_le : regularDistance (dual U) ≤ regularDistance U := by
  obtain ⟨R,hR,he⟩ := exists_closest U
  exact (hR.dual.bound _).trans_eq ((distance_dual U R).trans he)

@[simp] theorem regularDistance_dual : regularDistance (dual U) = regularDistance U :=
  le_antisymm (regularDistance_dual_le U)
    (by simpa using regularDistance_dual_le (dual U))

theorem regularDistance_le_corank :
    regularDistance U ≤ Fintype.card ι - finrank (ZMod 2) U := by
  rw [← finrank_dual,← regularDistance_dual]
  exact regularDistance_le_finrank _

theorem regularDistance_project_le (S : Set ι) :
    regularDistance (project U S) ≤ regularDistance U := by
  obtain ⟨R,hR,he⟩ := exists_closest U
  exact ((hR.project S).bound _).trans ((distance_project_le U R S).trans_eq he)

theorem regularDistance_sectionSpace_le (S : Set ι) :
    regularDistance (sectionSpace U S) ≤ regularDistance U := by
  obtain ⟨R,hR,he⟩ := exists_closest U
  exact ((hR.sectionSpace S).bound _).trans ((distance_sectionSpace_le U R S).trans_eq he)

end Binary

@[simp] theorem d₂_dual (L : Submodule ℚ (ι → ℚ)) : d₂ (dual L) = d₂ L := by
  simp [d₂]

theorem d₂_eq_zero_of_cap_one {L : Submodule ℚ (ι → ℚ)} (h : Cap.AtMost L 1) :
    d₂ L = 0 :=
  (regular_modTwo_of_atMost_one h).zero

/-- The structural theorem at the first determinant bound. -/
theorem boundedDistanceAt_one : BoundedDistanceAt 1 :=
  ⟨0,fun _ h ↦ (d₂_eq_zero_of_cap_one h).le⟩

end GroupOptimization.DeltaModularIP.Shared

/-! # Iterated projection and section on changing label sets -/

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Saturation

namespace Minor

variable {K ι κ η : Type} [Field K] {U : Submodule K (ι → K)}
  {V : Submodule K (κ → K)} {W : Submodule K (η → K)}

theorem trans (h : Minor U V) (g : Minor V W) : Minor U W := by
  induction g with
  | refl => exact h
  | project _ S ih => exact ih.project S
  | sectionSpace _ S ih => exact ih.sectionSpace S

theorem finite [Finite ι] (h : Minor U V) : Finite κ := by
  induction h with
  | refl => infer_instance
  | project _ S ih | sectionSpace _ S ih => exact Subtype.finite

theorem dual [e : Fintype ι] [f : Fintype κ] (h : Minor U V) :
    Minor (Binary.dual U) (Binary.dual V) := by
  revert f
  induction h with
  | refl =>
    intro f
    obtain rfl := Subsingleton.elim f e
    exact .refl
  | @project κ V h S ih =>
    intro f
    have := h.finite
    let := Fintype.ofFinite κ
    rw [dual_project]
    exact (ih (f := this)).sectionSpace S
  | @sectionSpace κ V h S ih =>
    intro f
    have := h.finite
    let := Fintype.ofFinite κ
    rw [dual_sectionSpace]
    exact (ih (f := this)).project S

theorem regularDistance_le [Fintype ι] {X : Submodule (ZMod 2) (ι → ZMod 2)}
    {Y : Submodule (ZMod 2) (κ → ZMod 2)} (h : Minor X Y) :
    regularDistance Y ≤ regularDistance X := by
  induction h with
  | refl => exact le_rfl
  | @project κ V h S ih =>
    have := h.finite
    let := Fintype.ofFinite κ
    exact (regularDistance_project_le V S).trans ih
  | @sectionSpace κ V h S ih =>
    have := h.finite
    let := Fintype.ofFinite κ
    exact (regularDistance_sectionSpace_le V S).trans ih

theorem pair_rational {L : Submodule ℚ (ι → ℚ)} {M : Submodule ℚ (κ → ℚ)} (h : Minor L M) :
    ∃ N, PairedMinor L M N := by
  induction h with
  | refl => exact ⟨_,.refl⟩
  | project _ S ih =>
    obtain ⟨_,g⟩ := ih
    exact ⟨_,g.project S⟩
  | sectionSpace _ S ih =>
    obtain ⟨_,g⟩ := ih
    exact ⟨_,g.sectionSpace S⟩

end Minor

namespace PairedMinor

variable {ι κ : Type} {L : Submodule ℚ (ι → ℚ)} {M : Submodule ℚ (κ → ℚ)}
  {N : Submodule (ZMod 2) (κ → ZMod 2)}

theorem rational (h : PairedMinor L M N) : Minor L M := by
  induction h with
  | refl => exact .refl
  | project _ S ih => exact ih.project S
  | sectionSpace _ S ih => exact ih.sectionSpace S

theorem binary (h : PairedMinor L M N) : Minor (modTwo L) N := by
  induction h with
  | refl => exact .refl
  | project _ S ih => exact ih.project S
  | sectionSpace _ S ih => exact ih.sectionSpace S

end PairedMinor

end GroupOptimization.DeltaModularIP.Shared

/-! # Distance paid for by the decrease of normalized cap

The extra factor in the projection–section inequality bounds the discrepancy
between taking a minor before reduction and taking it after reduction. We
retain the cap of the smaller space to allow iteration without multiplying
the error by the number of steps.
-/

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Saturation Cap Module

variable {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (S : Set ι) [Fintype S]

theorem distance_modTwo_sectionSpace :
    distance (modTwo (sectionSpace L S)) (sectionSpace (modTwo L) S) =
      finrank ℚ (project L Sᶜ) - finrank (ZMod 2) (project (modTwo L) Sᶜ) := by
  rw [distance_of_le (modTwo_sectionSpace_le L S),finrank_modTwo,
    sectionSpace_gain_eq_project_loss]

theorem distance_modTwo_project :
    distance (modTwo (project L S)) (project (modTwo L) S) =
      finrank ℚ (project L S) - finrank (ZMod 2) (project (modTwo L) S) := by
  rw [distance_comm,distance_of_le (project_modTwo_le L S),finrank_modTwo]

theorem sectionSpace_distance_mul_cap :
    2 ^ distance (modTwo (sectionSpace L S)) (sectionSpace (modTwo L) S) *
      rho (sectionSpace L S) ≤ rho L := by
  classical
  rw [distance_modTwo_sectionSpace]
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (rho_pos _))).trans
    (rank_loss_pow_mul_rho_project_mul_section_le L S)

theorem project_distance_mul_cap :
    2 ^ distance (modTwo (project L S)) (project (modTwo L) S) *
      rho (project L S) ≤ rho L := by
  have h := sectionSpace_distance_mul_cap (dual L) S
  rwa [← dual_project,modTwo_dual,modTwo_dual,← dual_project,distance_dual,
    rho_dual,rho_dual] at h

/-- The input distance need not be zero. This permits the same estimate at
each stage of a rational and binary minor sequence. -/
theorem step_distance_mul_cap {κ : Type} [Fintype κ]
    (N : Submodule (ZMod 2) (ι → ZMod 2)) (M : Submodule ℚ (κ → ℚ))
    (f : Submodule (ZMod 2) (ι → ZMod 2) → Submodule (ZMod 2) (κ → ZMod 2))
    (hf : distance (f (modTwo L)) (f N) ≤ distance (modTwo L) N)
    (h : 2 ^ distance (modTwo M) (f (modTwo L)) * rho M ≤ rho L) :
    2 ^ distance (modTwo M) (f N) * rho M ≤ 2 ^ distance (modTwo L) N * rho L := by
  have ht := (distance_triangle (modTwo M) (f (modTwo L)) (f N)).trans
    (Nat.add_le_add_left hf _)
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) ht)).trans
  rw [pow_add,mul_comm (2 ^ distance (modTwo M) (f (modTwo L))),mul_assoc]
  exact Nat.mul_le_mul_left _ h

end GroupOptimization.DeltaModularIP.Shared

/-! # Uniform discrepancy between corresponding rational and binary minors -/

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Saturation Cap

variable {ι κ : Type} [e : Fintype ι] [f : Fintype κ] {L : Submodule ℚ (ι → ℚ)}
  {M : Submodule ℚ (κ → ℚ)} {N : Submodule (ZMod 2) (κ → ZMod 2)} {D : ℕ}

namespace PairedMinor

/-- A single multiplicative bound holds for any number of interleaved
projections and sections, with no restriction on their ranks. -/
theorem distance_mul_cap (h : PairedMinor L M N) :
    2 ^ distance (modTwo M) N * rho M ≤ rho L := by
  revert f
  induction h with
  | refl =>
    intro f
    obtain rfl := Subsingleton.elim f e
    simp
  | @project κ M N h S ih =>
    intro f
    have := h.rational.finite
    let := Fintype.ofFinite κ
    exact (step_distance_mul_cap M N (Binary.project M S) (fun X ↦ Binary.project X S)
      (distance_project_le _ _ _) (project_distance_mul_cap M S)).trans ih
  | @sectionSpace κ M N h S ih =>
    intro f
    have := h.rational.finite
    let := Fintype.ofFinite κ
    exact (step_distance_mul_cap M N (Binary.sectionSpace M S) (fun X ↦ Binary.sectionSpace X S)
      (distance_sectionSpace_le _ _ _) (sectionSpace_distance_mul_cap M S)).trans ih

/-- The logarithmic bound keeps track of the residual cap. -/
theorem distance_add_log (h : PairedMinor L M N) :
    distance (modTwo M) N + Nat.log 2 (rho M) ≤ Nat.log 2 (rho L) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (rho_pos M).ne')).trans h.distance_mul_cap

theorem distance_le_log (h : PairedMinor L M N) (hL : Cap.AtMost L D) :
    distance (modTwo M) N ≤ Nat.log 2 D :=
  (Nat.le_add_right _ _).trans (h.distance_add_log.trans
    (Nat.log_mono_right (rho_le_iff.mpr hL)))

/-- Transfer a comparison in either direction, paying only for rank lost
since the start of the sequence. -/
theorem comparison (h : PairedMinor L M N) :
    d₂ M + Nat.log 2 (rho M) ≤ regularDistance N + Nat.log 2 (rho L) ∧
    regularDistance N + Nat.log 2 (rho M) ≤ d₂ M + Nat.log 2 (rho L) := by
  have h₁ := regularDistance_triangle (modTwo M) N
  have h₂ := regularDistance_triangle N (modTwo M)
  rw [distance_comm] at h₂
  have := h.distance_add_log
  unfold d₂
  omega

end PairedMinor

namespace Minor

theorem rho_le (h : Minor L M) : rho M ≤ rho L := by
  obtain ⟨N,g⟩ := h.pair_rational
  exact (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 2) _)).trans g.distance_mul_cap

theorem d₂_add_log_le (h : Minor L M) :
    d₂ M + Nat.log 2 (rho M) ≤ d₂ L + Nat.log 2 (rho L) := by
  obtain ⟨N,g⟩ := h.pair_rational
  exact g.comparison.1.trans (Nat.add_le_add_right g.binary.regularDistance_le _)

end Minor

end GroupOptimization.DeltaModularIP.Shared

/-! # Composition for coordinate minors up to a final relabelling -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared

open Finset Matrix Module Binary Function Replication
open scoped Classical

variable {K E F G : Type} [Field K] {U V : Submodule K (E → K)}
    {X : Submodule K (F → K)} {Y : Submodule K (G → K)}

theorem Minor.has (h : Minor U X) : HasMinor U X :=
  ⟨F,X,h,Equiv.refl F,copies_id _⟩

theorem HasMinor.relabel (h : HasMinor U X) (e : G ≃ F) : HasMinor U (copies X e) := by
  obtain ⟨I,W,m,f,rfl⟩ := h
  exact ⟨I,W,m,e.trans f,(copies_comp W f e).symm⟩

theorem HasMinor.project (h : HasMinor U X) (S : Set F) :
    HasMinor U (Binary.project X S) := by
  obtain ⟨I,W,m,e,rfl⟩ := h
  let f : S ≃ ↥(e '' S) := e.subtypeEquiv (fun i ↦ (e.injective.mem_set_image).symm)
  refine ⟨_,_,m.project (e '' S),f,?_⟩
  rw [copies,Binary.project,Binary.project,copies,← Submodule.map_comp,← Submodule.map_comp]
  rfl

theorem HasMinor.sectionSpace (h : HasMinor U X) (S : Set F) :
    HasMinor U (Binary.sectionSpace X S) := by
  obtain ⟨I,W,m,e,rfl⟩ := h
  let f : S ≃ ↥(e '' S) := e.subtypeEquiv (fun i ↦ (e.injective.mem_set_image).symm)
  refine ⟨_,_,m.sectionSpace (e '' S),f,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_copies.mp hx
    obtain ⟨z,hz,zero,rfl⟩ := mem_sectionSpace.mp hy
    refine mem_sectionSpace.mpr ⟨_,mem_copies.mpr ⟨z,hz,rfl⟩,?_,rfl⟩
    funext i
    exact congrFun zero ⟨e i,fun hi ↦ i.2 (e.injective.mem_set_image.mp hi)⟩
  intro hx
  obtain ⟨y,hy,zero,rfl⟩ := mem_sectionSpace.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_copies.mp hy
  refine mem_copies.mpr ⟨_,mem_sectionSpace.mpr ⟨z,hz,?_,rfl⟩,rfl⟩
  funext i
  obtain ⟨i,hi⟩ := i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun zero ⟨j,fun hj ↦ hi ⟨j,hj,rfl⟩⟩

theorem HasMinor.next (h : HasMinor U X) (g : Minor X Y) : HasMinor U Y := by
  induction g with
  | refl => exact h
  | project _ S ih => exact ih.project S
  | sectionSpace _ S ih => exact ih.sectionSpace S

theorem HasMinor.trans (h : HasMinor U X) (g : HasMinor X Y) : HasMinor U Y := by
  obtain ⟨I,W,m,e,rfl⟩ := g
  exact (h.next m).relabel e

theorem HasMinor.read_inj (h : HasMinor U X) {f : G → F} (hf : Injective f) :
    HasMinor U (copies X f) := by
  let e := Equiv.ofInjective f hf
  have eq : copies (Binary.project X (Set.range f)) e = copies X f := by
    rw [copies,Binary.project,← Submodule.map_comp]
    rfl
  exact eq ▸ (h.project (Set.range f)).relabel e

end GroupOptimization.DeltaModularIP.Shared

end

/-! # Transport a layout or a sequence of minor operations to a nearby space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared

open Finset Matrix Module Binary Function Replication
open scoped Classical

variable {K E F G : Type} [Field K] {U V : Submodule K (E → K)}
    {X : Submodule K (F → K)} {Y : Submodule K (G → K)}

theorem Minor.transport [Fintype E] (m : Minor U X) (V : Submodule K (E → K)) :
    ∃ Y : Submodule K (F → K), Minor V Y ∧ distance X Y ≤ distance U V := by
  induction m with
  | refl => exact ⟨_,.refl,le_rfl⟩
  | @project I W h S ih =>
    have := h.finite
    let := Fintype.ofFinite I
    obtain ⟨Z,m,d⟩ := ih
    exact ⟨_,m.project S,(distance_project_le W Z S).trans d⟩
  | @sectionSpace I W h S ih =>
    have := h.finite
    let := Fintype.ofFinite I
    obtain ⟨Z,m,d⟩ := ih
    exact ⟨_,m.sectionSpace S,(distance_sectionSpace_le W Z S).trans d⟩

theorem Grid.transferMinor :
    open Cap Saturation in
    ∀ {K E F : Type} [Field K] [Fintype E] [Fintype F]
      (U V : Submodule K (E → K)) (X : Submodule K (F → K)),
        HasMinor U X → ∃ Y : Submodule K (F → K), HasMinor V Y ∧ distance X Y ≤ distance U V := by
  intro K E F _ _ _ U V X h
  obtain ⟨I,W,m,e,rfl⟩ := h
  let := Fintype.ofEquiv _ e
  obtain ⟨Z,p,d⟩ := m.transport V
  exact ⟨_,p.has.relabel e,(distance_map_le W Z (read K e)).trans d⟩

end GroupOptimization.DeltaModularIP.Shared

end

/-! # Duals of represented minors

A bijective change of the surviving labels preserves the dot product.
This extends duality for coordinate minors to minors up to relabelling.
-/

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Replication

variable {E F : Type} [Fintype E] [Fintype F]

private theorem dual_relabel {K : Type} [Field K] (U : Submodule K (E → K)) (e : F ≃ E) :
    copies (dual U) e = dual (copies U e) := by
  have dot (x y : E → K) : read K e x ⬝ᵥ read K e y = x ⬝ᵥ y :=
    e.sum_comp (fun i ↦ x i * y i)
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    apply mem_dual.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (dot x y).trans (mem_dual.mp hy x hx)
  intro hz
  have eq : read K e (z ∘ e.symm) = z := funext fun i ↦ congrArg z (e.symm_apply_apply i)
  refine ⟨_,mem_dual.mpr ?_,eq⟩
  intro x hx
  rw [← dot,eq]
  exact mem_dual.mp hz _ ⟨x,hx,rfl⟩

theorem HasMinor.dual {K : Type} [Field K] {U : Submodule K (E → K)}
    {V : Submodule K (F → K)} (h : HasMinor U V) :
    HasMinor (Binary.dual U) (Binary.dual V) := by
  obtain ⟨I,W,m,e,rfl⟩ := h
  let _ := Fintype.ofEquiv F e
  exact ⟨_,_,m.dual,e,dual_relabel W e⟩

namespace Grid

variable {n : ℕ} {U : Submodule (ZMod 2) (E → ZMod 2)}
    {V : Submodule (ZMod 2) (F → ZMod 2)}

theorem OmitBoth.dual (h : OmitBoth n U) : OmitBoth n (Binary.dual U) :=
  ⟨h.2,by rw [dual_dual]; exact h.1⟩

theorem OmitBoth.hasMinor (h : OmitBoth n U) (m : HasMinor U V) : OmitBoth n V :=
  ⟨fun g ↦ h.1 (m.trans g),fun g ↦ h.2 (m.dual.trans g)⟩

end Grid

end GroupOptimization.DeltaModularIP.Shared

/-! # Consequences of the low-cut test -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Cap Saturation

variable {ι κ : Type} {L : Submodule ℚ (ι → ℚ)} {M : Submodule ℚ (κ → ℚ)}
  {S : Set ι} {w a D n : ℕ}

variable [Fintype ι]

/-- The binary cut can lose rank on both projections. Saturation preserves
the total dimension, so two copies of the logarithmic bound suffice. -/
theorem LowCut.order_le (h : LowCut w L S) (hD : rho L ≤ D) :
    cutOrder L S ≤ w + 2 * Nat.log 2 D := by
  rcases h with h | h
  · exact h.trans (Nat.le_add_right _ _)
  have hs := rank_loss_le_log_of_atMost (rho_le_iff.mp hD) S
  have ht := rank_loss_le_log_of_atMost (rho_le_iff.mp hD) Sᶜ
  rw [cutOrder, finrank_modTwo] at h
  rw [cutOrder]
  omega

end GroupOptimization.DeltaModularIP.Shared

/-! # Projected and supported caps on the two shores -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Cap Saturation

variable {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
  [Fintype S] [Fintype ↥(Sᶜ : Set ι)]

/-- Duality exchanges projection and section on the *same* labels. -/
theorem Cap.rho_project_mul_section_compl_le :
    rho (project L S) * rho (sectionSpace L Sᶜ) ≤ rho L := by
  have h := rho_project_mul_section_le (dual L) S
  rwa [← dual_sectionSpace, ← dual_project, rho_dual, rho_dual, rho_dual, mul_comm] at h

private theorem factor_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a * b ≤ a) : b = 1 :=
  le_antisymm (Nat.le_of_mul_le_mul_left (by simpa using h) ha) hb

/-- When a factor attains the cap, the opposite factor is one. -/
theorem Cap.rho_project_compl_eq_one_of_section_eq
    (h : rho (sectionSpace L S) = rho L) : rho (project L Sᶜ) = 1 := by
  apply factor_one (rho_pos L) (rho_pos _)
  simpa only [h, mul_comm] using rho_project_mul_section_le L S

theorem Cap.rho_section_compl_eq_one_of_project_eq
    (h : rho (project L S) = rho L) : rho (sectionSpace L Sᶜ) = 1 := by
  apply factor_one (rho_pos L) (rho_pos _)
  simpa only [h] using rho_project_mul_section_compl_le L S

/-- If neither pair descends, the maximizing projection and section must
lie on the same shore. -/
theorem Cap.descent_alternative (hd : 1 < rho L) :
    (rho (project L S) < rho L ∧ rho (project L Sᶜ) < rho L) ∨
    (rho (sectionSpace L S) < rho L ∧ rho (sectionSpace L Sᶜ) < rho L) ∨
    (rho (project L S) = rho L ∧ rho (sectionSpace L S) = rho L ∧
      rho (project L Sᶜ) = 1 ∧ rho (sectionSpace L Sᶜ) = 1) ∨
    (rho (project L Sᶜ) = rho L ∧ rho (sectionSpace L Sᶜ) = rho L ∧
      rho (project L S) = 1 ∧ rho (sectionSpace L S) = 1) := by
  rcases (rho_project_le L S).eq_or_lt with hp | hp
  · have ht := rho_section_compl_eq_one_of_project_eq L S hp
    rcases (rho_section_le L S).eq_or_lt with hs | hs
    · exact .inr (.inr (.inl ⟨hp, hs, rho_project_compl_eq_one_of_section_eq L S hs, ht⟩))
    · exact .inr (.inl ⟨hs, ht.trans_lt hd⟩)
  rcases (rho_project_le L Sᶜ).eq_or_lt with hq | hq
  · have hs : rho (sectionSpace L S) = 1 := by
      apply factor_one (rho_pos L) (rho_pos _)
      simpa only [hq] using rho_project_mul_section_le L S
    rcases (rho_section_le L Sᶜ).eq_or_lt with ht | ht
    · have hp' : rho (project L S) = 1 := by
        apply factor_one (rho_pos L) (rho_pos _)
        simpa only [ht, mul_comm] using rho_project_mul_section_compl_le L S
      exact .inr (.inr (.inr ⟨hq, ht, hp', hs⟩))
    · exact .inr (.inl ⟨hs.trans_lt hd, ht⟩)
  · exact .inl ⟨hp, hq⟩

/-- The common spectral multiplier is one at equality. A rank loss would
force the product to be at most half the cap. -/
theorem tightCut :
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
      [Fintype S] [Fintype ↥(Sᶜ : Set ι)],
      rho (project L Sᶜ) * rho (sectionSpace L S) = rho L →
        project (modTwo L) Sᶜ = modTwo (project L Sᶜ) ∧
        modTwo (sectionSpace L S) = sectionSpace (modTwo L) S ∧
        ∀ x ∈ spectrum (project L Sᶜ), ∀ y ∈ spectrum (sectionSpace L S),
          x * y ∈ spectrum L := by
  intro ι _ L S _ _ h
  have he : project (modTwo L) Sᶜ = modTwo (project L Sᶜ) := by
    apply (project_modTwo_eq_iff L Sᶜ).mpr
    rcases (finrank_project_modTwo_le L Sᶜ).eq_or_lt with he | hl
    · exact he
    · have hb := twice_rho_project_mul_section_le_of_rank_loss L S hl
      rw [mul_assoc, h] at hb
      have := rho_pos L
      omega
  refine ⟨he, (modTwo_sectionSpace_eq_iff L S).mpr he, ?_⟩
  obtain ⟨m, hm, hm'⟩ := spectrum_cut L S
  have hb := le_csSup (spectrum_finite L).bddAbove
    (hm' _ (rho_mem_spectrum _) _ (rho_mem_spectrum _))
  rw [mul_assoc, h, mul_comm] at hb
  have hm1 := factor_one (rho_pos L) hm hb
  simpa only [hm1, one_mul] using hm'

/-- A section retaining the full cap inherits its entire spectrum from the
original space, and its binary reduction is the actual binary section. -/
theorem sectionSpace_of_rho_eq (h : rho (sectionSpace L S) = rho L) :
    modTwo (sectionSpace L S) = sectionSpace (modTwo L) S ∧
      spectrum (sectionSpace L S) ⊆ spectrum L := by
  have hq := rho_project_compl_eq_one_of_section_eq L S h
  obtain ⟨_, he, hm⟩ := tightCut L S (by rw [hq, one_mul, h])
  refine ⟨he, fun y hy ↦ ?_⟩
  simpa only [hq, one_mul] using hm _ (rho_mem_spectrum _) y hy

/-- The corresponding assertion for projections follows by duality. -/
theorem project_of_rho_eq (h : rho (project L S) = rho L) :
    project (modTwo L) S = modTwo (project L S) ∧
      spectrum (project L S) ⊆ spectrum L := by
  have hs := sectionSpace_of_rho_eq (dual L) S (by rw [← dual_project, rho_dual, rho_dual, h])
  rw [← dual_project, modTwo_dual, modTwo_dual, ← dual_project, spectrum_dual,
    spectrum_dual] at hs
  exact ⟨by simpa using congrArg dual hs.1.symm, hs.2⟩

end GroupOptimization.DeltaModularIP.Shared

/-! # Descent on both shores of a cut

Compare the original reduction with the sums of separately saturated
projections and sections. Both inclusions have gap exactly the rational
cut order, even if the binary cut order is smaller.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Cap Saturation Module

variable {ι : Type}

namespace Binary

variable {K : Type} [Field K] (U : Submodule K (ι → K)) (S : Set ι)

theorem le_cutSum_project : U ≤ cutSum S (project U S) (project U Sᶜ) :=
  fun x hx ↦ mem_cutSum.mpr ⟨mem_project.mpr ⟨x, hx, rfl⟩, mem_project.mpr ⟨x, hx, rfl⟩⟩

theorem cutSum_sectionSpace_le : cutSum S (sectionSpace U S) (sectionSpace U Sᶜ) ≤ U := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := mem_cutSum.mp hx
  obtain ⟨y, hy, hy₀, hyx⟩ := mem_sectionSpace.mp h₁
  obtain ⟨z, hz, hz₀, hzx⟩ := mem_sectionSpace.mp h₂
  have he : x = y + z := by
    funext i
    rw [Pi.add_apply]
    by_cases hi : i ∈ S
    · have hz' : z i = 0 := congrFun hz₀ ⟨i, fun hn ↦ hn hi⟩
      rw [hz', add_zero]
      exact (congrFun hyx ⟨i, hi⟩).symm
    · have hy' : y i = 0 := congrFun hy₀ ⟨i, hi⟩
      rw [hy', zero_add]
      exact (congrFun hzx ⟨i, hi⟩).symm
  exact he.symm ▸ U.add_mem hy hz

end Binary

variable (L : Submodule ℚ (ι → ℚ)) (S : Set ι)

theorem modTwo_le_cutSum_project :
    modTwo L ≤ cutSum S (modTwo (project L S)) (modTwo (project L Sᶜ)) := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := mem_cutSum.mp (le_cutSum_project (modTwo L) S hx)
  exact mem_cutSum.mpr ⟨project_modTwo_le L S h₁, project_modTwo_le L Sᶜ h₂⟩

variable [Fintype ι]

theorem cutSum_sectionSpace_le_modTwo :
    cutSum S (modTwo (sectionSpace L S)) (modTwo (sectionSpace L Sᶜ)) ≤ modTwo L := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := mem_cutSum.mp hx
  exact cutSum_sectionSpace_le (modTwo L) S
    (mem_cutSum.mpr ⟨modTwo_sectionSpace_le L S h₁, modTwo_sectionSpace_le L Sᶜ h₂⟩)

theorem distance_cutSum_project :
    distance (modTwo L) (cutSum S (modTwo (project L S)) (modTwo (project L Sᶜ))) =
      cutOrder L S := by
  classical
  rw [distance_of_le (modTwo_le_cutSum_project L S), finrank_cutSum,
    finrank_modTwo, finrank_modTwo, finrank_modTwo, cutOrder]

theorem distance_cutSum_sectionSpace :
    distance (modTwo L) (cutSum S (modTwo (sectionSpace L S)) (modTwo (sectionSpace L Sᶜ))) =
      cutOrder L S := by
  classical
  rw [distance_comm, distance_of_le (cutSum_sectionSpace_le_modTwo L S), finrank_cutSum,
    finrank_modTwo, finrank_modTwo, finrank_modTwo]
  have := finrank_sectionSpace_add_finrank_project L S
  have h := cutOrder_add_finrank_sectionSpace L Sᶜ
  rw [cutOrder_compl] at h
  omega

theorem d₂_le_project_add_cutOrder :
    d₂ L ≤ d₂ (project L S) + d₂ (project L Sᶜ) + cutOrder L S := by
  rw [add_comm _ (cutOrder L S), ← distance_cutSum_project]
  exact (regularDistance_triangle _ _).trans
    (Nat.add_le_add_left (regularDistance_cutSum_le S _ _) _)

theorem d₂_le_sectionSpace_add_cutOrder :
    d₂ L ≤ d₂ (sectionSpace L S) + d₂ (sectionSpace L Sᶜ) + cutOrder L S := by
  rw [add_comm _ (cutOrder L S), ← distance_cutSum_sectionSpace]
  exact (regularDistance_triangle _ _).trans
    (Nat.add_le_add_left (regularDistance_cutSum_le S _ _) _)

end GroupOptimization.DeltaModularIP.Shared

/-! # Spectral descent across a cut

Cardinality equality makes the projection–section cap bound tight.
Consequently the reduction on the surviving factor commutes with the
operation. When both factors on one shore survive, the difference of their
ranks computes the same cut order over both fields.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Cap Saturation Module

variable {ι : Type} [Fintype ι] {L : Submodule ℚ (ι → ℚ)}

theorem hasTUBasis_of_rho_eq_one (h : rho L = 1) : HasTUBasis L := by
  obtain ⟨r, B, _, hb, ht, _⟩ := exists_tu_presentation_of_atMost_one (rho_le_iff.mp h.le)
  exact ⟨r, B, hb, ht⟩

/-- The cap-one and TU formulations of the opposite-shore requirement agree. -/
theorem rho_eq_one_iff_hasTUBasis : rho L = 1 ↔ HasTUBasis L := by
  refine ⟨hasTUBasis_of_rho_eq_one, ?_⟩
  rintro ⟨_, B, hp, ht⟩
  rw [← hp.2]
  exact le_antisymm (rho_le_iff.mpr (Binary.tu_lift ht).1) (rho_pos _)


end GroupOptimization.DeltaModularIP.Shared

/-! # From normalized minors to regular row matroids

The cap of the column space controls an actual rational representation.
In the cap-one case a TU presentation has precisely the same independent
row sets as the original matrix, even for a dependent family of columns.
-/


/-! # From structural approximation and promised optimization to the problem

The two hypotheses below are independent formalization targets.
-/

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Saturation

variable {D a : ℕ}

/-- Full determinants of A give a normalized cap bound for the rational
kernel, even when the original columns generate a nonprimitive lattice. -/
theorem Instance.Promised.kernel (I : Instance) (h : I.Promised D) :
    Cap.AtMost I.kernel D :=
  Cap.atMost_ker I.A h.1 h.2

theorem DistanceSolverAt.solve (solve : DistanceSolverAt D a)
    (bound : ∀ I : Instance, I.Promised D → d₂ I.kernel ≤ a) : SolvableAt D :=
  SolvesOn.restrict solve (fun I h ↦ ⟨h,bound I h⟩)

end GroupOptimization.DeltaModularIP.Shared
