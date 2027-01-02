import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Descent

/-! # One simultaneous charge for the terminal equations

Each violated equation gives a strict decrease in the dimension modulo the
input. Pin its support and iterate, bounding the loss to the intersection
by restricting once to the union of the selected supports.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.DeltaModularIP.Shared.Binary

section Deficit

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

theorem distance_eq_max_deficit (U R : Submodule K E) :
    distance U R = max (deficit U R) (deficit R U) := by
  unfold distance deficit
  rw [inf_comm R U]
  omega

variable [FiniteDimensional K E] {V R U : Submodule K E}

theorem deficit_eq_sup (R U : Submodule K E) :
    deficit R U = finrank K ↥(R ⊔ U) - finrank K U := by
  have := Submodule.finrank_sup_add_finrank_inf_eq R U
  unfold deficit
  omega

theorem deficit_mono (h : V ≤ R) (U : Submodule K E) : deficit V U ≤ deficit R U := by
  rw [deficit_eq_sup, deficit_eq_sup]
  exact Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le_sup_right h U)) _

/-- A constraint containing both the shrunken comparison and the input,
but missing some word of the old comparison, removes a quotient dimension. -/
theorem deficit_lt_of_constraint {C : Submodule K E}
    (h : V ≤ R) (hV : V ≤ C) (hU : U ≤ C) (hR : ¬ R ≤ C) :
    deficit V U < deficit R U := by
  have hle : V ⊔ U ≤ R ⊔ U := sup_le_sup_right h U
  have hdim : finrank K ↥(V ⊔ U) < finrank K ↥(R ⊔ U) := by
    by_contra! hdim
    have he := Submodule.eq_of_le_of_finrank_le hle hdim
    exact hR (le_sup_left.trans (he.ge.trans (sup_le hV hU)))
  have := Submodule.finrank_mono (show U ≤ V ⊔ U from le_sup_right)
  rw [deficit_eq_sup, deficit_eq_sup]
  omega

variable {F : Type} [AddCommGroup F] [Module K F]

/-- Pulling back inside the locally admissible domain adds its private
kernel once, provided every target word can be lifted. -/
theorem finrank_inf_comap_of_le_map (P : Submodule K E) (f : E →ₗ[K] F)
    {X : Submodule K F} (hX : X ≤ P.map f) :
    finrank K ↥(P ⊓ X.comap f) = finrank K X + finrank K ↥(P ⊓ LinearMap.ker f) := by
  have hm : (P ⊓ X.comap f).map f = X := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hX hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hk : LinearMap.ker f ≤ X.comap f := by
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
    exact X.zero_mem
  have hd := finrank_map_add_finrank_inf_ker (P ⊓ X.comap f) f
  rw [hm, inf_assoc, inf_eq_right.mpr hk] at hd
  exact hd.symm

/-- The input, comparison and intersection all gain the same dimension
in the reverse step. Interchanging the arguments gives the other deficit. -/
theorem deficit_inf_comap_of_le_map (P : Submodule K E) (f : E →ₗ[K] F)
    {X Y : Submodule K F} (hX : X ≤ P.map f) (hY : Y ≤ P.map f) :
    deficit (P ⊓ X.comap f) (P ⊓ Y.comap f) = deficit X Y := by
  have he : (P ⊓ X.comap f) ⊓ (P ⊓ Y.comap f) = P ⊓ (X ⊓ Y).comap f := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_comap]
    tauto
  have hXY : X ⊓ Y ≤ P.map f := inf_le_inf hX hY |>.trans inf_le_left
  unfold deficit
  rw [he, finrank_inf_comap_of_le_map P f hX, finrank_inf_comap_of_le_map P f hXY]
  omega

theorem deficit_comap_of_le_range (f : E →ₗ[K] F)
    {X Y : Submodule K F} (hX : X ≤ LinearMap.range f) (hY : Y ≤ LinearMap.range f) :
    deficit (X.comap f) (Y.comap f) = deficit X Y := by
  rw [← Submodule.map_top] at hX hY
  simpa only [top_inf_eq] using deficit_inf_comap_of_le_map ⊤ f hX hY

end Deficit

variable {ι : Type} {R : Submodule (ZMod 2) (ι → ZMod 2)} {S : Finset ι}

theorem mem_pin {x : ι → ZMod 2} :
    x ∈ pin R S ↔ x ∈ R ∧ ∀ a ∈ S, x a = 0 := by
  rw [pin, Submodule.mem_inf, LinearMap.mem_ker]
  exact and_congr_right fun _ ↦
    ⟨fun h a ha ↦ congrFun h ⟨a, ha⟩, fun h ↦ funext fun i ↦ h i i.property⟩

theorem pin_le (R : Submodule (ZMod 2) (ι → ZMod 2)) (S : Finset ι) : pin R S ≤ R :=
  inf_le_left

theorem pin_union [DecidableEq ι] (R : Submodule (ZMod 2) (ι → ZMod 2)) (S T : Finset ι) :
    pin R (S ∪ T) = pin (pin R S) T := by
  ext x
  simp only [mem_pin, Finset.mem_union]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨⟨hx, fun a ha ↦ h a (.inl ha)⟩, fun a ha ↦ h a (.inr ha)⟩,
    fun ⟨⟨hx, hs⟩, ht⟩ ↦ ⟨hx, fun a ha ↦ ha.elim (hs a) (ht a)⟩⟩

variable [Fintype ι]

/-- The section on the surviving labels together with the zero space on
the opposite shore gives precisely the pinned space on all original labels. -/
theorem Regular.pin (hR : Regular R) (S : Finset ι) : Regular (Binary.pin R S) := by
  have h (J : Set ι) : Regular (R ⊓ LinearMap.ker (restrictCoords (ZMod 2) Jᶜ)) := by
    have he : R ⊓ LinearMap.ker (restrictCoords (ZMod 2) Jᶜ) =
        Binary.cutSum J (Binary.sectionSpace R J) ⊥ := by
      ext x
      rw [Submodule.mem_inf, LinearMap.mem_ker, mem_cutSum, mem_sectionSpace, Submodule.mem_bot]
      refine ⟨fun ⟨hx, h0⟩ ↦ ⟨⟨x, hx, h0, rfl⟩, h0⟩, ?_⟩
      rintro ⟨⟨y, hy, hy0, hyx⟩, hx0⟩
      have he : y = x := by
        funext i
        by_cases hi : i ∈ J
        · exact congrFun hyx ⟨i, hi⟩
        · exact congrFun (hy0.trans hx0.symm) ⟨i, hi⟩
      exact ⟨he ▸ hy, hx0⟩
    rw [he]
    exact (hR.sectionSpace J).cutSum regular_bot
  have hh := h (S : Set ι)ᶜ
  rw [compl_compl] at hh
  exact hh

theorem deficit_pin_le (U R : Submodule (ZMod 2) (ι → ZMod 2)) (S : Finset ι) :
    deficit U (pin R S) ≤ deficit U R + S.card := by
  let p := restrictCoords (ZMod 2) (S : Set ι)
  have hd := finrank_map_add_finrank_inf_ker (U ⊓ R) p
  have hb : finrank (ZMod 2) ((U ⊓ R).map p) ≤ S.card := by
    simpa using ((U ⊓ R).map p).finrank_le
  unfold deficit pin
  rw [← inf_assoc]
  dsimp only [p] at hd hb
  omega

theorem exists_sparse_pins (U R : Submodule (ZMod 2) (ι → ZMod 2)) (k : ℕ)
    (F : Set ((ι → ZMod 2) →ₗ[ZMod 2] ZMod 2))
    (hF : ∀ f ∈ F, SparseEquation k f ∧ U ≤ LinearMap.ker f) :
    ∃ S : Finset ι, S.card ≤ k * deficit R U ∧ ∀ f ∈ F, pin R S ≤ LinearMap.ker f := by
  classical
  induction hn : deficit R U using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    by_cases hall : ∀ f ∈ F, R ≤ LinearMap.ker f
    · exact ⟨∅, Nat.zero_le _, fun f hf ↦ (pin_le R ∅).trans (hall f hf)⟩
    push Not at hall
    obtain ⟨f, hf, hbad⟩ := hall
    obtain ⟨⟨S, hs, hw⟩, hu⟩ := hF f hf
    have hv : pin R S ≤ LinearMap.ker f :=
      fun x hx ↦ LinearMap.mem_ker.mpr (hw x (mem_pin.mp hx).2)
    have hlt := (deficit_lt_of_constraint (pin_le R S) hv hu hbad).trans_eq hn
    obtain ⟨T, ht, hgood⟩ := ih _ hlt (pin R S) rfl
    refine ⟨S ∪ T, ?_, by rw [pin_union]; exact hgood⟩
    calc
      _ ≤ S.card + T.card := Finset.card_union_le S T
      _ ≤ k + k * deficit (pin R S) U := Nat.add_le_add hs ht
      _ = k * (deficit (pin R S) U + 1) := by rw [Nat.mul_succ, add_comm]
      _ ≤ k * n := Nat.mul_le_mul_left _ hlt

/-- One set of pins enforces every equation at a cost controlled by the
width and the comparison deficit, independently of the number of equations. -/
theorem sparseRepair :
    ∀ {ι : Type} [Fintype ι] (U R : Submodule (ZMod 2) (ι → ZMod 2)) (k : ℕ)
      (F : Set ((ι → ZMod 2) →ₗ[ZMod 2] ZMod 2)),
      Regular R → (∀ f ∈ F, SparseEquation k f ∧ U ≤ LinearMap.ker f) →
      ∃ S : Finset ι, S.card ≤ k * deficit R U ∧ Regular (pin R S) ∧ pin R S ≤ R ∧
        (∀ f ∈ F, pin R S ≤ LinearMap.ker f) ∧
        deficit U (pin R S) ≤ deficit U R + k * deficit R U ∧
        deficit (pin R S) U ≤ deficit R U := by
  intro ι _ U R k F hR hF
  obtain ⟨S, hs, he⟩ := exists_sparse_pins U R k F hF
  exact ⟨S, hs, hR.pin S, pin_le R S, he,
    (deficit_pin_le U R S).trans (Nat.add_le_add_left hs _), deficit_mono (pin_le R S) U⟩

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Sum of codimensions and its regular minimum -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Module

section Metric

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] (U V W : Submodule K E)

@[simp] theorem codimSum_self : codimSum U U = 0 := by
  unfold codimSum deficit
  rw [inf_idem, Nat.sub_self, add_zero]

theorem codimSum_comm : codimSum U V = codimSum V U := Nat.add_comm _ _

theorem distance_le_codimSum : distance U V ≤ codimSum U V := by
  rw [distance_eq_max_deficit, codimSum]
  omega

theorem codimSum_le_twice_distance : codimSum U V ≤ 2 * distance U V := by
  rw [distance_eq_max_deficit, codimSum]
  omega

variable [FiniteDimensional K E]

theorem codimSum_add_twice_finrank_inf :
    codimSum U V + 2 * finrank K ↥(U ⊓ V) = finrank K U + finrank K V := by
  have := Submodule.finrank_mono (inf_le_left : U ⊓ V ≤ U)
  have := Submodule.finrank_mono (inf_le_right : U ⊓ V ≤ V)
  unfold codimSum deficit
  rw [inf_comm V U]
  omega

omit [FiniteDimensional K E] in
theorem codimSum_of_le {A B : Submodule K E} (h : A ≤ B) :
    codimSum A B = finrank K B - finrank K A := by
  unfold codimSum deficit
  rw [inf_eq_left.mpr h, inf_eq_right.mpr h, Nat.sub_self, zero_add]

/-- The two overlaps inside the middle space intersect in a subspace of
the outer overlap, and their sum has dimension at most the middle rank. -/
theorem codimSum_triangle : codimSum U W ≤ codimSum U V + codimSum V W := by
  have := codimSum_add_twice_finrank_inf U V
  have := codimSum_add_twice_finrank_inf V W
  have := codimSum_add_twice_finrank_inf U W
  have := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ V) (V ⊓ W)
  have := Submodule.finrank_mono
    (show (U ⊓ V) ⊔ (V ⊓ W) ≤ V from sup_le inf_le_right inf_le_left)
  have := Submodule.finrank_mono
    (show (U ⊓ V) ⊓ (V ⊓ W) ≤ U ⊓ W from inf_le_inf inf_le_left inf_le_right)
  omega

end Metric

variable {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

theorem exists_min_cost : ∃ R, Regular R ∧ codimSum U R = regularCost U := by
  have h : {k : ℕ | ∃ R, Regular R ∧ codimSum U R = k}.Nonempty :=
    ⟨_, ⊥, regular_bot, rfl⟩
  exact Nat.sInf_mem h

theorem regularCost_le {R : Submodule (ZMod 2) (ι → ZMod 2)} (hR : Regular R) :
    regularCost U ≤ codimSum U R :=
  Nat.sInf_le (s := {k : ℕ | ∃ R, Regular R ∧ codimSum U R = k}) ⟨R, hR, rfl⟩

theorem regularCost_le_iff (a : ℕ) :
    regularCost U ≤ a ↔ ∃ R, Regular R ∧ codimSum U R ≤ a := by
  obtain ⟨R, hr, he⟩ := exists_min_cost U
  exact ⟨fun h ↦ ⟨R, hr, he.trans_le h⟩, fun ⟨_, h, hb⟩ ↦ (regularCost_le U h).trans hb⟩

theorem regularDistance_le_regularCost : regularDistance U ≤ regularCost U := by
  obtain ⟨R, hr, he⟩ := exists_min_cost U
  exact (hr.bound U).trans ((distance_le_codimSum U R).trans_eq he)

theorem regularCost_le_twice_regularDistance : regularCost U ≤ 2 * regularDistance U := by
  obtain ⟨R, hr, he⟩ := exists_closest U
  rw [← he]
  exact (regularCost_le U hr).trans (codimSum_le_twice_distance U R)

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # The cost across a cut

Intersecting a pair of independent products separates exactly. Without
independence, cutting the overlap into its section and opposite projection
still gives a lower bound for the cost.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Module

variable {K ι : Type} [Field K] [Fintype ι]

theorem codimSum_cutSum (X : Set ι)
    (A B : Submodule K (X → K)) (C D : Submodule K (↥(Xᶜ) → K)) :
    codimSum (cutSum X A C) (cutSum X B D) = codimSum A B + codimSum C D := by
  classical
  have he : cutSum X A C ⊓ cutSum X B D = cutSum X (A ⊓ B) (C ⊓ D) := by
    ext x
    simp only [Submodule.mem_inf, mem_cutSum]
    tauto
  have h := codimSum_add_twice_finrank_inf (cutSum X A C) (cutSum X B D)
  rw [he, finrank_cutSum, finrank_cutSum, finrank_cutSum] at h
  have := codimSum_add_twice_finrank_inf A B
  have := codimSum_add_twice_finrank_inf C D
  omega

variable (U R : Submodule K (ι → K)) (X : Set ι)

theorem codimSum_section_project_le :
    codimSum (sectionSpace U X) (sectionSpace R X) +
      codimSum (project U Xᶜ) (project R Xᶜ) ≤ codimSum U R := by
  classical
  have := Submodule.finrank_mono
    (show sectionSpace (U ⊓ R) X ≤ sectionSpace U X ⊓ sectionSpace R X from
      le_inf (sectionSpace_mono inf_le_left _) (sectionSpace_mono inf_le_right _))
  have := Submodule.finrank_mono
    (show project (U ⊓ R) Xᶜ ≤ project U Xᶜ ⊓ project R Xᶜ from
      le_inf (project_mono inf_le_left _) (project_mono inf_le_right _))
  have := finrank_sectionSpace_add_finrank_project U X
  have := finrank_sectionSpace_add_finrank_project R X
  have := finrank_sectionSpace_add_finrank_project (U ⊓ R) X
  have := codimSum_add_twice_finrank_inf U R
  have := codimSum_add_twice_finrank_inf (sectionSpace U X) (sectionSpace R X)
  have := codimSum_add_twice_finrank_inf (project U Xᶜ) (project R Xᶜ)
  omega

theorem codimSum_section_project :
    codimSum (sectionSpace U X) (project U X) = cutOrder U X := by
  rw [codimSum_of_le (sectionSpace_le_project U X),
    ← cutOrder_add_finrank_sectionSpace U X, Nat.add_sub_cancel]

theorem codimSum_cutSum_project :
    codimSum U (cutSum X (project U X) (project U Xᶜ)) = cutOrder U X := by
  rw [codimSum_of_le (le_cutSum_project U X), finrank_cutSum, cutOrder]

theorem codimSum_cutSum_section :
    codimSum U (cutSum X (sectionSpace U X) (sectionSpace U Xᶜ)) = cutOrder U X := by
  rw [codimSum_comm, codimSum_of_le (cutSum_sectionSpace_le U X), finrank_cutSum]
  have := finrank_sectionSpace_add_finrank_project U X
  have h := cutOrder_add_finrank_sectionSpace U Xᶜ
  rw [cutOrder_compl] at h
  omega

/-- The mixed product and the input each contain the two sections at
codimension equal to the order of the cut. -/
theorem codimSum_cutSum_project_section_le :
    codimSum U (cutSum X (project U X) (sectionSpace U Xᶜ)) ≤ 2 * cutOrder U X := by
  apply (codimSum_triangle U (cutSum X (sectionSpace U X) (sectionSpace U Xᶜ)) _).trans
  rw [codimSum_cutSum_section, codimSum_cutSum, codimSum_section_project,
    codimSum_self, add_zero, two_mul]

theorem cutOrder_le_add_codimSums :
    cutOrder R X ≤ cutOrder U X + codimSum (sectionSpace U X) (sectionSpace R X) +
      codimSum (project U X) (project R X) := by
  classical
  have h := codimSum_triangle (sectionSpace R X) (sectionSpace U X) (project R X)
  rw [codimSum_section_project, codimSum_comm (sectionSpace R X)] at h
  have hp := codimSum_triangle (sectionSpace U X) (project U X) (project R X)
  rw [codimSum_section_project] at hp
  omega

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Local bounds for an optimal regular comparison

Keep the regular projection of the input on the chosen shore. On its
complement use first the projection, then the section of the comparison.
Optimality against these two products gives the bounds in the replacement
argument.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

variable {ι : Type} [Fintype ι] {U R : Submodule (ZMod 2) (ι → ZMod 2)} {X : Set ι}

theorem codimSum_le_project_of_optimal
    (hR : Regular R) (hmin : codimSum U R = regularCost U) (hX : Regular (project U X)) :
    codimSum U R ≤ cutOrder U X + codimSum (project U Xᶜ) (project R Xᶜ) := by
  rw [hmin]
  apply (regularCost_le U (hX.cutSum (hR.project Xᶜ))).trans
  apply (codimSum_triangle U (cutSum X (project U X) (project U Xᶜ)) _).trans
  rw [codimSum_cutSum_project, codimSum_cutSum, codimSum_self, zero_add]

theorem codimSum_le_section_of_optimal
    (hR : Regular R) (hmin : codimSum U R = regularCost U) (hX : Regular (project U X)) :
    codimSum U R ≤ 2 * cutOrder U X + codimSum (sectionSpace U Xᶜ) (sectionSpace R Xᶜ) := by
  rw [hmin]
  apply (regularCost_le U (hX.cutSum (hR.sectionSpace Xᶜ))).trans
  apply (codimSum_triangle U (cutSum X (project U X) (sectionSpace U Xᶜ)) _).trans
  rw [codimSum_cutSum, codimSum_self, zero_add]
  exact Nat.add_le_add_right (codimSum_cutSum_project_section_le U X) _

theorem local_cost_bounds
    (hR : Regular R) (hmin : codimSum U R = regularCost U) (hX : Regular (project U X)) :
    codimSum (sectionSpace U X) (sectionSpace R X) ≤ cutOrder U X ∧
    codimSum (project U X) (project R X) ≤ 2 * cutOrder U X ∧
    cutOrder R X ≤ 4 * cutOrder U X := by
  have hs := (codimSum_section_project_le U R X).trans
    (codimSum_le_project_of_optimal hR hmin hX)
  have hp := (codimSum_section_project_le U R Xᶜ).trans
    (codimSum_le_section_of_optimal hR hmin hX)
  rw [compl_compl] at hp
  have := cutOrder_le_add_codimSums U R X
  omega

/-- Additivity, the section and projection lower bound, and the local
estimates for every optimal comparison at a regular projected shore. -/
theorem comparisonCost :
    (∀ {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      (U V W : Submodule K E), codimSum U W ≤ codimSum U V + codimSum V W) ∧
    (∀ {K ι : Type} [Field K] [Fintype ι] (X : Set ι)
      (A B : Submodule K (X → K)) (C D : Submodule K (↥(Xᶜ) → K)),
      codimSum (cutSum X A C) (cutSum X B D) = codimSum A B + codimSum C D) ∧
    (∀ {K ι : Type} [Field K] [Fintype ι] (U R : Submodule K (ι → K)) (X : Set ι),
      codimSum (sectionSpace U X) (sectionSpace R X) +
        codimSum (project U Xᶜ) (project R Xᶜ) ≤ codimSum U R) ∧
    (∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)),
      (∃ R, Regular R ∧ codimSum U R = regularCost U) ∧
      regularDistance U ≤ regularCost U ∧ regularCost U ≤ 2 * regularDistance U ∧
      (∀ a, regularCost U ≤ a ↔ ∃ R, Regular R ∧ codimSum U R ≤ a) ∧
      ∀ (R : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι),
        Regular R → codimSum U R = regularCost U → Regular (project U X) →
        let t := cutOrder U X
        codimSum U R ≤ t + codimSum (project U Xᶜ) (project R Xᶜ) ∧
        codimSum U R ≤ 2 * t + codimSum (sectionSpace U Xᶜ) (sectionSpace R Xᶜ) ∧
        codimSum (sectionSpace U X) (sectionSpace R X) ≤ t ∧
        codimSum (project U X) (project R X) ≤ 2 * t ∧
        cutOrder R X ≤ 4 * t) := by
  refine ⟨fun U V W ↦ codimSum_triangle U V W, fun X A B C D ↦ codimSum_cutSum X A B C D,
    fun U R X ↦ codimSum_section_project_le U R X, ?_⟩
  intro ι _ U
  exact ⟨exists_min_cost U, regularDistance_le_regularCost U,
    regularCost_le_twice_regularDistance U, regularCost_le_iff U,
    fun _ _ hR hmin hX ↦ ⟨codimSum_le_project_of_optimal hR hmin hX,
      codimSum_le_section_of_optimal hR hmin hX, local_cost_bounds hR hmin hX⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Cost and cut order under bijective changes of labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Module Replication

variable {K X Y : Type} [Field K] (e : X ≃ Y)

theorem finrank_copies_equiv (U : Submodule K (Y → K)) :
    finrank K (copies U e) = finrank K U :=
  (Submodule.equivMapOfInjective _ (read_injective e.surjective) U).finrank_eq.symm

theorem codimSum_equiv (U V : Submodule K (Y → K)) :
    codimSum (copies U e) (copies V e) = codimSum U V := by
  have hinf (A B : Submodule K (Y → K)) : copies A e ⊓ copies B e = copies (A ⊓ B) e :=
    (Submodule.map_inf _ (read_injective e.surjective)).symm
  unfold codimSum deficit
  rw [hinf U V,hinf V U]
  simp only [finrank_copies_equiv]

theorem finrank_project_equiv (U : Submodule K (Y → K)) (S : Set Y) :
    finrank K (project (copies U e) (e ⁻¹' S)) = finrank K (project U S) := by
  let f : ↥(e ⁻¹' S) ≃ S := e.subtypeEquivOfSubtype (p := (· ∈ S))
  rw [← finrank_copies_equiv f (project U S),project,project,copies,copies,
    ← Submodule.map_comp,← Submodule.map_comp]
  rfl

theorem cutOrder_equiv (U : Submodule K (Y → K)) (S : Set Y) :
    cutOrder (copies U e) (e ⁻¹' S) = cutOrder U S := by
  rw [cutOrder,← Set.preimage_compl,finrank_project_equiv,finrank_project_equiv,
    finrank_copies_equiv,cutOrder]

variable (U : Submodule (ZMod 2) (Y → ZMod 2))

theorem regular_copies_equiv_iff : Regular (copies U e) ↔ Regular U := by
  refine ⟨fun h ↦ ?_,regular e⟩
  have hr : Function.RightInverse e.symm e := e.apply_symm_apply
  rw [← copies_leftInverse U hr]
  exact regular e.symm h

private theorem regularCost_equiv_le : regularCost (copies U e) ≤ regularCost U := by
  obtain ⟨R,hR,he⟩ := exists_min_cost U
  exact (regularCost_le _ (regular e hR)).trans_eq ((codimSum_equiv e U R).trans he)

theorem regularCost_equiv : regularCost (copies U e) = regularCost U := by
  have hr : Function.RightInverse e.symm e := e.apply_symm_apply
  refine le_antisymm (regularCost_equiv_le e U) ?_
  simpa only [copies_leftInverse _ hr] using regularCost_equiv_le e.symm (copies U e)

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # The two comparison deficits under expansion

Working with the two directed quantities separately lets us pay for
enforcing the short equations only once, before the first reverse step.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Module Replication

section Linear

variable {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  (U V W : Submodule K E)

theorem deficit_inf_le : deficit (U ⊓ W) (V ⊓ W) ≤ deficit U V := by
  have h : (U ⊓ W) ⊓ (V ⊓ W) = (U ⊓ W) ⊓ V := by
    exact le_antisymm (inf_le_inf_left _ inf_le_left)
      (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
  have := deficit_mono (inf_le_left : U ⊓ W ≤ U) V
  unfold deficit at *
  rwa [h]

variable [AddCommGroup F] [Module K F]

theorem deficit_map_le (f : E →ₗ[K] F) :
    deficit (U.map f) (V.map f) ≤ deficit U V := by
  have := finrank_map_add_finrank_inf_ker U f
  have := finrank_map_add_finrank_inf_ker (U ⊓ V) f
  have := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker f)
    (inf_le_left : U ⊓ V ≤ U))
  have := Submodule.finrank_mono (show (U ⊓ V).map f ≤ U.map f ⊓ V.map f from
    le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right))
  unfold deficit
  omega

end Linear

variable {ι κ μ : Type} [Finite ι] [Finite κ] {K : Type} [Field K]

theorem deficit_directSum (P : Submodule K (ι → K)) (U V : Submodule K (κ → K)) :
    deficit (directSum P U) (directSum P V) = deficit U V := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  have hi : directSum P U ⊓ directSum P V = directSum P (U ⊓ V) := by
    ext x
    simp only [Submodule.mem_inf, mem_directSum]
    tauto
  rw [deficit, hi, finrank_directSum, finrank_directSum, deficit]
  omega

theorem deficit_matching_le (P : Submodule (ZMod 2) (ι → ZMod 2))
    (U V : Submodule (ZMod 2) (κ → ZMod 2)) (a : μ → ι) (b : μ → κ) :
    deficit (matching P U a b) (matching P V a b) ≤ deficit U V :=
  (deficit_inf_le (directSum P U) (directSum P V) _).trans_eq (deficit_directSum P U V)

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Pulling a layout back along an injection of labels -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Replication

variable {K ι κ : Type} [Field K] [Fintype ι]
  {U : Submodule K (ι → K)} {V : Submodule K (κ → K)} {w : ℕ} {S : Set ι}

/-- One transport argument covers both relabelling and restriction.
Subtrees which lose all their labels are still legal. -/
theorem Layout.preimage (h : Layout U w S) {f : κ → ι} (hf : Function.Injective f)
    (hc : ∀ X, cutOrder V (f ⁻¹' X) ≤ cutOrder U X) : Layout V w (f ⁻¹' S) := by
  induction h with
  | @leaf S hs hcut =>
    let e : ↥(f ⁻¹' S) → S := fun x ↦ ⟨f x, x.property⟩
    have hi : Function.Injective e :=
      fun _ _ he ↦ Subtype.ext (hf (congrArg Subtype.val he))
    exact .leaf ((Nat.card_le_card_of_injective e hi).trans hs) ((hc S).trans hcut)
  | @fork S T hd _ _ hcut ih it =>
    have h := (hc (S ∪ T)).trans hcut
    rw [Set.preimage_union] at h ⊢
    exact .fork (hd.preimage f) ih it h

theorem branchWidth_copies_le (e : κ ≃ ι) (U : Submodule K (ι → K)) :
    branchWidth (copies U e) ≤ branchWidth U :=
  branchWidth_le_of_layout (Layout.preimage (branchAtMost_width U) e.injective
    (fun S ↦ (cutOrder_equiv e U S).le))

theorem branchWidth_equiv [Fintype κ] (e : κ ≃ ι) (U : Submodule K (ι → K)) :
    branchWidth (copies U e) = branchWidth U := by
  apply le_antisymm (branchWidth_copies_le e U)
  have hr : Function.RightInverse e.symm e := e.apply_symm_apply
  simpa only [copies_leftInverse _ hr] using branchWidth_copies_le e.symm (copies U e)

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Pinning the appended coordinates and deleting markers -/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Replication

variable {ι κ μ : Type}
variable {U : Submodule (ZMod 2) (ι → ZMod 2)} {V : Submodule (ZMod 2) (κ → ZMod 2)}
variable {a : μ → ι} {b : μ → κ}

theorem mem_matching {x : ι ⊕ κ → ZMod 2} :
    x ∈ matching U V a b ↔ x ∈ directSum U V ∧ ∀ k, x (.inl (a k)) = x (.inr (b k)) := by
  rw [matching,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,funext_iff]
  rfl

theorem Regular.glue (h : Regular (matching U V a b)) : Regular (Binary.glue U V a b) :=
  regular _ h

namespace Glue

/-- Append the values of a linear map, keeping all the original coordinates. -/
def withChecks (F : (ι → ZMod 2) →ₗ[ZMod 2] (μ → ZMod 2)) :
    (ι → ZMod 2) →ₗ[ZMod 2] (ι ⊕ μ → ZMod 2) :=
  (joinWords (ZMod 2) ι μ).comp (LinearMap.id.prod F)

/-- Imposing zero checks is a section of the graph followed by relabelling. -/
theorem regular_inf_ker [Fintype ι] [Fintype μ]
    (F : (ι → ZMod 2) →ₗ[ZMod 2] (μ → ZMod 2))
    (h : Regular (U.map (withChecks F))) : Regular (U ⊓ LinearMap.ker F) := by
  let S : Set (ι ⊕ μ) := Set.range Sum.inl
  let f : ι → S := fun i ↦ ⟨.inl i,i,rfl⟩
  suffices copies (sectionSpace (U.map (withChecks F)) S) f = U ⊓ LinearMap.ker F by
    rw [← this]
    exact regular f (h.sectionSpace S)
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨_,⟨u,hu,rfl⟩,hzero,rfl⟩ := mem_sectionSpace.mp hy
    refine ⟨hu,LinearMap.mem_ker.mpr ?_⟩
    funext j
    exact congrFun hzero ⟨.inr j,by simp [S]⟩
  · rintro ⟨hx,hz⟩
    refine ⟨_,mem_sectionSpace.mpr ⟨_,⟨x,hx,rfl⟩,?_,rfl⟩,rfl⟩
    funext j
    rcases j with ⟨i | k,hj⟩
    · exact (hj ⟨i,rfl⟩).elim
    · exact congrFun (LinearMap.mem_ker.mp hz) k

end Glue

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # The binary row space of the augmented matrix

Signs disappear modulo two. Its row space is the graph of the two marker
differences on the direct sum, so its zero section enforces agreement.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary.Glue

open Matrix Replication

variable {ι κ : Type} {r s : ℕ} {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin s) κ ℤ}
variable {a : Fin 2 → ι} {b : Fin 2 → κ} {e f : Fin 2 → ℤ}

def checks (a : Fin 2 → ι) (b : Fin 2 → κ) :
    (ι ⊕ κ → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
  read (ZMod 2) (Sum.inl ∘ a) - read (ZMod 2) (Sum.inr ∘ b)

private theorem sign_mod_two {z : ℤ} (h : z = 1 ∨ z = -1) : (z : ZMod 2) = 1 := by
  rcases h with rfl | rfl <;> decide

private theorem checked_row (ha : Compatible A a e) (hb : Compatible B b f)
    (i : Fin r ⊕ Fin s) :
    ((checkedMatrix A B a b e f).map (Int.castRingHom (ZMod 2))).row i =
      withChecks (checks a b)
        (((fromBlocks A 0 0 B).map (Int.castRingHom (ZMod 2))).row i) := by
  funext j
  cases j with
  | inl => rfl
  | inr k =>
    cases i with
    | inl i =>
      change ((A i (a k) * e k : ℤ) : ZMod 2) = (A i (a k) : ZMod 2) - ((0 : ℤ) : ZMod 2)
      simp [sign_mod_two (ha.unit k)]
    | inr i =>
      change ((B i (b k) * f k : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) - (B i (b k) : ZMod 2)
      simp [sign_mod_two (hb.unit k),CharTwo.neg_eq]

theorem rowSpace_checkedMatrix (ha : Compatible A a e) (hb : Compatible B b f) :
    rowSpace ((checkedMatrix A B a b e f).submatrix finSumFinEquiv.symm id) =
      (directSum (rowSpace A) (rowSpace B)).map (withChecks (checks a b)) := by
  rw [← rowSpace_blockDiagonal,rowSpace,rowSpace,Submodule.map_span,← Set.range_comp]
  exact congrArg (Submodule.span _) (congrArg Set.range (funext fun i ↦
    checked_row ha hb (finSumFinEquiv.symm i)))

/-- A pair of compatible columns on each side suffices for regularity of
the space of matching words, even before markers are removed. -/
theorem regular_matching [Fintype ι] [Fintype κ]
    (hA : A.IsTotallyUnimodular) (hB : B.IsTotallyUnimodular)
    (ha : Compatible A a e) (hb : Compatible B b f) :
    Regular (matching (rowSpace A) (rowSpace B) a b) := by
  apply regular_inf_ker (checks a b)
  exact ⟨r+s,_,(checkedMatrix_tu hA hB ha hb).submatrix _ _,rowSpace_checkedMatrix ha hb⟩

end GroupOptimization.DeltaModularIP.Shared.Binary.Glue

/-! # Regularity of edge and triangle gluings -/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Glue

variable {ι κ : Type}
variable {U : Submodule (ZMod 2) (ι → ZMod 2)} {V : Submodule (ZMod 2) (κ → ZMod 2)}

/-- The third agreement follows from the two independent checks. -/
theorem matching_triangle_weak {a : Fin 3 → ι} {b : Fin 3 → κ}
    (ha : Triangle U a) (hb : ∀ y ∈ V, y (b 2) = y (b 0) + y (b 1)) :
    matching U V a b = matching U V (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) := by
  ext x
  rw [mem_matching,mem_matching]
  refine ⟨fun h ↦ ⟨h.1,fun i ↦ h.2 i.castSucc⟩,fun h ↦ ⟨h.1,fun i ↦ ?_⟩⟩
  obtain ⟨hx,hy⟩ := mem_directSum.mp h.1
  fin_cases i
  · exact h.2 0
  · exact h.2 1
  · exact (ha.relation hx).trans ((congrArg₂ (· + ·) (h.2 0) (h.2 1)).trans
      (hb _ hy).symm)

variable [Fintype ι] [Fintype κ]

/-- Repeating an equality gives two compatible checks. No non-loop
assumption is needed for this way of imposing a single equality. -/
theorem Regular.matching_edge (hU : Regular U) (hV : Regular V) (i : ι) (j : κ) :
    Regular (matching U V (fun _ : Unit ↦ i) (fun _ ↦ j)) := by
  obtain ⟨r,A,hA,rfl⟩ := hU
  obtain ⟨s,B,hB,rfl⟩ := hV
  have h := regular_matching hA hB (edge_compatible A i) (edge_compatible B j)
  convert h using 1
  ext x
  simp only [mem_matching,forall_const]

theorem Regular.matching_triangle_weak (hU : Regular U) (hV : Regular V)
    {a : Fin 3 → ι} {b : Fin 3 → κ} (ha : Triangle U a)
    (hb : ∀ y ∈ V, y (b 2) = y (b 0) + y (b 1)) :
    Regular (matching U V a b) := by
  rw [Binary.matching_triangle_weak ha hb]
  obtain ⟨r,A,hA,rfl⟩ := hU
  obtain ⟨s,B,hB,rfl⟩ := hV
  obtain ⟨_,he⟩ := triangle_compatible hA ha
  obtain ⟨_,hf⟩ := compatible_of_relation hB hb
  exact regular_matching hA hB he hf

theorem Regular.matching_triangle (hU : Regular U) (hV : Regular V)
    {a : Fin 3 → ι} {b : Fin 3 → κ} (ha : Triangle U a) (hb : Triangle V b) :
    Regular (matching U V a b) :=
  hU.matching_triangle_weak hV ha (fun _ hy ↦ hb.relation hy)

theorem edgeGluing :
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (U : Submodule (ZMod 2) (ι → ZMod 2)) (V : Submodule (ZMod 2) (κ → ZMod 2))
      (i : ι) (j : κ), Regular U → Regular V → Nonloop U i → Nonloop V j →
        Regular (glue U V (fun _ : Unit ↦ i) (fun _ ↦ j)) := by
  intro ι κ _ _ U V i j hU hV _ _
  exact (hU.matching_edge hV i j).glue

theorem triangleGluing :
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (U : Submodule (ZMod 2) (ι → ZMod 2)) (V : Submodule (ZMod 2) (κ → ZMod 2))
      (a : Fin 3 → ι) (b : Fin 3 → κ), Regular U → Regular V → Triangle U a → Triangle V b →
        Regular (glue U V a b) := by
  intro ι κ _ _ U V a b hU hV ha hb
  exact (hU.matching_triangle hV ha hb).glue

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Push a sparse equation through a single matching

The pushed equation agrees on every locally admissible word, whether
or not the right component is in the actual space. This is the support
argument in the simultaneous charge.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary.Port

variable {ι κ μ : Type} {k : ℕ} {P : Submodule (ZMod 2) (ι → ZMod 2)}
variable {V : Submodule (ZMod 2) (κ → ZMod 2)} {a : μ → ι} {b : μ → κ}
variable (f : (ι ⊕ κ → ZMod 2) →ₗ[ZMod 2] ZMod 2)

def left : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  f.comp ((joinWords (ZMod 2) ι κ).comp (LinearMap.inl _ _ _))

def right : (κ → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  f.comp ((joinWords (ZMod 2) ι κ).comp (LinearMap.inr _ _ _))

theorem split (z : ι ⊕ κ → ZMod 2) :
    f z = left f (z ∘ Sum.inl) + right f (z ∘ Sum.inr) := by
  change f z = f (Sum.elim (z ∘ Sum.inl) 0) + f (Sum.elim 0 (z ∘ Sum.inr))
  rw [← map_add]
  congr 1
  funext i
  cases i <;> simp

theorem push (ha : Reads P a) (hs : SparseEquation k f)
    (hf : matching P V a b ≤ LinearMap.ker f) :
    ∃ g : (κ → ZMod 2) →ₗ[ZMod 2] ZMod 2, SparseEquation k g ∧
      ∀ z : ι ⊕ κ → ZMod 2, z ∘ Sum.inl ∈ P →
        (∀ j, z (.inl (a j)) = z (.inr (b j))) → g (z ∘ Sum.inr) = f z := by
  classical
  obtain ⟨S,hS,hzero⟩ := hs
  have hright (y : κ → ZMod 2) (hy : ∀ j ∈ S.toRight, y j = 0) : right f y = 0 := by
    apply hzero (Sum.elim 0 y)
    rintro (i | j) h
    · rfl
    · exact hy j (Finset.mem_toRight.mpr h)
  by_cases hleft : ∀ x ∈ P, left f x = 0
  · refine ⟨right f,⟨S.toRight,Finset.card_toRight_le.trans hS,hright⟩,fun z hz _ ↦ ?_⟩
    rw [split f z,hleft _ hz,zero_add]
  have hpriv (x) (hx : x ∈ P) (h : ∀ j, x (a j) = 0) : left f x = 0 :=
    LinearMap.mem_ker.mp (hf ((mem_matching (x := Sum.elim x 0)).mpr
      ⟨mem_directSum.mpr ⟨hx,V.zero_mem⟩,h⟩))
  obtain ⟨j,hj⟩ := (ha (left f) hpriv).resolve_left hleft
  have hpos : 0 < S.toLeft.card := by
    by_contra! hn
    apply hleft
    intro x _
    apply hzero (Sum.elim x 0)
    rintro (i | t) h
    · exact (hn.not_gt (Finset.card_pos.mpr ⟨i,Finset.mem_toLeft.mpr h⟩)).elim
    · rfl
  refine ⟨LinearMap.proj (b j) + right f,⟨insert (b j) S.toRight,?_,?_⟩,?_⟩
  · apply (Finset.card_insert_le ..).trans
    have := Finset.card_toLeft_add_card_toRight (u := S)
    omega
  · intro y hy
    change y (b j) + right f y = 0
    rw [hy _ (Finset.mem_insert_self ..),hright y (fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)),
      zero_add]
  · intro z hz hm
    rw [split f z,hj _ hz]
    change z (.inr (b j)) + _ = z (.inl (a j)) + _
    rw [hm j]

end GroupOptimization.DeltaModularIP.Shared.Binary.Port

/-! # Preserving all equations of bounded width across an expansion

Only the actual space must admit lifts. For the comparison, the push
identity holds on every pair that matches, even at lower marker rank.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Port

variable {ι κ μ : Type} {k : ℕ} {P : Submodule (ZMod 2) (ι → ZMod 2)}
variable {V R : Submodule (ZMod 2) (κ → ZMod 2)}

theorem Covers.of_matching {a : μ → ι} {b : μ → κ}
    (h : Covers k V R) (ha : Reads P a) (hl : Lifts P V a b) :
    Covers k (matching P V a b) (matching P R a b) := by
  intro f hs hf
  obtain ⟨g,hg,he⟩ := Port.push f ha hs hf
  have hv : V ≤ LinearMap.ker g := by
    intro y hy
    obtain ⟨x,hx,hm⟩ := hl y hy
    have hw : Sum.elim x y ∈ matching P V a b :=
      mem_matching.mpr ⟨mem_directSum.mpr ⟨hx,hy⟩,hm⟩
    exact LinearMap.mem_ker.mpr ((he (Sum.elim x y) hx hm).trans (LinearMap.mem_ker.mp (hf hw)))
  intro z hz
  obtain ⟨hp,hm⟩ := mem_matching.mp hz
  obtain ⟨hx,hy⟩ := mem_directSum.mp hp
  exact LinearMap.mem_ker.mpr ((he z hx hm).symm.trans (LinearMap.mem_ker.mp (h g hg hv hy)))

private theorem matching_empty (P : Submodule (ZMod 2) (ι → ZMod 2))
    (V : Submodule (ZMod 2) (κ → ZMod 2)) :
    matching P V (Empty.elim : Empty → ι) Empty.elim = directSum P V := by
  ext z
  rw [mem_matching]
  exact ⟨And.left,fun hz ↦ ⟨hz,fun j ↦ j.elim⟩⟩

theorem Covers.directSum (h : Covers k V R) (P : Submodule (ZMod 2) (ι → ZMod 2)) :
    Covers k (Binary.directSum P V) (Binary.directSum P R) := by
  rw [← matching_empty,← matching_empty]
  exact h.of_matching (fun _ hg ↦ Or.inl (fun x hx ↦ hg x hx (fun j ↦ j.elim)))
    (fun _ _ ↦ ⟨0,P.zero_mem,fun j ↦ j.elim⟩)

theorem Covers.matching_edge (h : Covers k V R) {i : ι} (hi : Nonloop P i) (j : κ) :
    Covers k (matching P V (fun _ : Unit ↦ i) (fun _ ↦ j))
      (matching P R (fun _ : Unit ↦ i) (fun _ ↦ j)) :=
  h.of_matching (reads_edge hi) (lifts_edge hi j)

theorem Covers.matching_triangle (h : Covers k V R) {a : Fin 3 → ι} {b : Fin 3 → κ}
    (ha : Triangle P a) (hb : ∀ y ∈ V, y (b 2) = y (b 0) + y (b 1)) :
    Covers k (matching P V a b) (matching P R a b) :=
  h.of_matching (reads_triangle ha) (lifts_triangle ha hb)

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Equality of the third marker with the sum of the first two

No distinctness or rank assumption is needed on the comparison markers.
One width-three equation enforces the required relation.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

variable {ι κ μ : Type} {P : Submodule (ZMod 2) (ι → ZMod 2)}
variable {V R : Submodule (ZMod 2) (κ → ZMod 2)}

theorem mem_matching_elim {a : μ → ι} {b : μ → κ} {x : ι → ZMod 2} {y : κ → ZMod 2} :
    Sum.elim x y ∈ matching P V a b ↔ x ∈ P ∧ y ∈ V ∧ ∀ j, x (a j) = y (b j) := by
  rw [mem_matching,mem_directSum,and_assoc]
  rfl

def triangleForm (b : Fin 3 → κ) : (κ → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  let p : κ → ((κ → ZMod 2) →ₗ[ZMod 2] ZMod 2) := LinearMap.proj
  p (b 2) - (p (b 0) + p (b 1))

theorem mem_ker_triangleForm {b : Fin 3 → κ} {y : κ → ZMod 2} :
    y ∈ LinearMap.ker (triangleForm b) ↔ y (b 2) = y (b 0) + y (b 1) := by
  rw [LinearMap.mem_ker,triangleForm,LinearMap.sub_apply,sub_eq_zero]
  rfl

theorem sparse_triangleForm (b : Fin 3 → κ) : SparseEquation 3 (triangleForm b) := by
  classical
  refine ⟨Finset.univ.image b,Finset.card_image_le.trans (by simp),fun y hy ↦ ?_⟩
  have hz (j) : y (b j) = 0 := hy _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  apply LinearMap.mem_ker.mp
  rw [mem_ker_triangleForm,hz,hz,hz,add_zero]

theorem Covers.triangle (hcov : Covers 3 V R) {b : Fin 3 → κ}
    (hb : ∀ y ∈ V, y (b 2) = y (b 0) + y (b 1)) :
    ∀ y ∈ R, y (b 2) = y (b 0) + y (b 1) := by
  have hV : V ≤ LinearMap.ker (triangleForm b) :=
    fun y hy ↦ mem_ker_triangleForm.mpr (hb y hy)
  exact fun _ hy ↦ mem_ker_triangleForm.mp (hcov _ (sparse_triangleForm b) hV hy)

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Regularity when the comparison loses marker rank

In the reverse steps the comparison may have lost
one or both independent coordinates at the port. The surviving binary
relation suffices for the signed dependence argument.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {P : Submodule (ZMod 2) (ι → ZMod 2)} {V R : Submodule (ZMod 2) (κ → ZMod 2)}

theorem Regular.matching_triangle_of_covers (hP : Regular P) (hR : Regular R)
    (hcov : Covers 3 V R) {a : Fin 3 → ι} {b : Fin 3 → κ} (ha : Triangle P a)
    (hb : ∀ y ∈ V, y (b 2) = y (b 0) + y (b 1)) :
    Regular (matching P R a b) :=
  hP.matching_triangle_weak hR ha (hcov.triangle hb)

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Carrying the repaired comparison through all reverse steps -/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Replication

variable {ι κ η : Type} {k : ℕ}
  {C R : Submodule (ZMod 2) (ι → ZMod 2)} {U : Submodule (ZMod 2) (κ → ZMod 2)}
  {V : Submodule (ZMod 2) (η → ZMod 2)}

theorem Covers.copies (h : Covers k C R) (π : κ → ι) :
    Covers k (Replication.copies C π) (Replication.copies R π) := by
  classical
  rintro f ⟨S,hs,hsupp⟩ hf
  have h' : SparseEquation k (f.comp (read (ZMod 2) π)) := by
    refine ⟨S.image π,Finset.card_image_le.trans hs,fun x hx ↦ hsupp _ ?_⟩
    exact fun i hi ↦ hx _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  have hr := h _ h' (fun x hx ↦ hf (mem_copies.mpr ⟨x,hx,rfl⟩))
  rintro _ ⟨x,hx,rfl⟩
  exact hr hx

theorem Expansion.trans (h : Expansion C U) (h' : Expansion U V) : Expansion C V := by
  induction h' with
  | refl => exact h
  | read _ f ih => exact ih.read f
  | independent _ hp ih => exact ih.independent hp
  | edge _ hp hi j ih => exact ih.edge hp hi j
  | triangle _ hp ha hb ih => exact ih.triangle hp ha hb

/-- No further repair is necessary, even if a later triangle uses markers
from several previous expansions. -/
theorem Expansion.transport (h : Expansion C U) [Finite κ] (hr : Regular R)
    (hc : Covers 3 C R) :
    ∃ T, Regular T ∧ Covers 3 U T ∧ deficit U T ≤ deficit C R ∧ deficit T U ≤ deficit R C := by
  induction h with
  | refl => exact ⟨R,hr,hc,le_rfl,le_rfl⟩
  | read _ f ih =>
    obtain ⟨T,ht,hc',hu,hv⟩ := ih
    exact ⟨_,regular f ht,hc'.copies f,
      (deficit_map_le _ T _).trans hu,(deficit_map_le T _ _).trans hv⟩
  | independent _ hp ih =>
    obtain ⟨T,ht,hc',hu,hv⟩ := ih
    exact ⟨_,hp.directSum ht,hc'.directSum _,
      (deficit_directSum _ _ _).trans_le hu,(deficit_directSum _ _ _).trans_le hv⟩
  | @edge κ η _ _ _ _ _ hp i hi j ih =>
    let := Fintype.ofFinite κ
    let := Fintype.ofFinite η
    obtain ⟨T,ht,hc',hu,hv⟩ := ih
    exact ⟨_,hp.matching_edge ht i j,hc'.matching_edge hi j,
      (deficit_matching_le _ _ _ _ _).trans hu,(deficit_matching_le _ _ _ _ _).trans hv⟩
  | @triangle κ η _ _ _ _ _ hp a ha b hb ih =>
    let := Fintype.ofFinite κ
    let := Fintype.ofFinite η
    obtain ⟨T,ht,hc',hu,hv⟩ := ih
    exact ⟨_,hp.matching_triangle_of_covers ht hc' ha hb,hc'.matching_triangle ha hb,
      (deficit_matching_le _ _ _ _ _).trans hu,(deficit_matching_le _ _ _ _ _).trans hv⟩

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # A single repair controls arbitrarily many nested binary gluings -/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {C : Submodule (ZMod 2) (ι → ZMod 2)} {U : Submodule (ZMod 2) (κ → ZMod 2)}

theorem Expansion.comparison (h : Expansion C U) (R : Submodule (ZMod 2) (ι → ZMod 2))
    (hr : Regular R) :
    ∃ T, Regular T ∧ deficit U T ≤ deficit C R + 3 * deficit R C ∧
      deficit T U ≤ deficit R C := by
  let F := {f | SparseEquation 3 f ∧ C ≤ LinearMap.ker f}
  obtain ⟨_,_,ht,_,hf,hu,hv⟩ := sparseRepair C R 3 F hr fun _ hf ↦ hf
  obtain ⟨T,hT,_,hp,hq⟩ := h.transport ht fun f h₁ h₂ ↦ hf f ⟨h₁,h₂⟩
  exact ⟨T,hT,hp.trans hu,hq.trans hv⟩

theorem Expansion.bound (h : Expansion C U) :
    regularDistance U ≤ 4 * regularDistance C := by
  obtain ⟨R,hr,he⟩ := exists_closest C
  obtain ⟨T,hT,h₁,h₂⟩ := h.comparison R hr
  refine (hT.bound U).trans ?_
  rw [distance_eq_max_deficit] at he ⊢
  omega

/-- A single terminal repair suffices for an entire finite sequence. -/
theorem nestedRestoration :
    open Replication in
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (C : Submodule (ZMod 2) (ι → ZMod 2)) (U : Submodule (ZMod 2) (κ → ZMod 2)),
      Expansion C U →
      (∀ R, Regular R → ∃ T, Regular T ∧
        deficit U T ≤ deficit C R + 3 * deficit R C ∧ deficit T U ≤ deficit R C) ∧
      regularDistance U ≤ 4 * regularDistance C := by
  intro ι κ _ _ C U h
  exact ⟨h.comparison,h.bound⟩

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Distance under an independent regular summand or a single equality -/


/-! # Zero columns preserve the normalized spectrum and binary distance

Every nonzero full minor uses only the original labels. Restriction to
those labels therefore preserves the content as well as each nonzero
magnitude. The resulting equality of caps gives exact binary projection.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Module Matrix Cap Saturation

variable {ι : Type} (S : Set ι) (U : Submodule ℚ (S → ℚ))

theorem project_padded : project (padded S U) S = U := by
  classical
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_cutSum.mp hy).1
  intro hx
  let y : ι → ℚ := fun i ↦ if h : i ∈ S then x ⟨i,h⟩ else 0
  have onS : restrictCoords ℚ S y = x := by funext i; simp [y]
  refine mem_project.mpr ⟨y, mem_cutSum.mpr ⟨onS.symm ▸ hx, ?_⟩, onS⟩
  rw [Submodule.mem_bot]
  funext i
  simp [y, show i.val ∉ S from i.property]

theorem project_padded_compl : project (padded S U) Sᶜ = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨y, hy, rfl⟩
  exact (mem_cutSum.mp hy).2

private theorem minor_supported {r : ℕ} {A : Matrix (Fin r) ι ℤ}
    (hA : Presents A (padded S U)) {I : Fin r → ι} (hi : magnitude A I ≠ 0) :
    ∀ j, I j ∈ S := by
  intro j
  by_contra hj
  apply Int.natAbs_ne_zero.mp hi
  apply det_eq_zero_of_column_eq_zero j
  intro k
  have hk : (fun i ↦ (A k i : ℚ)) ∈ padded S U := by
    rw [← hA.2]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hz := (mem_cutSum.mp hk).2
  rw [Submodule.mem_bot] at hz
  exact Int.cast_eq_zero.mp (show (A k (I j) : ℚ) = 0 from congrFun hz ⟨I j,hj⟩)

variable [Fintype ι] [Fintype S]

theorem spectrum_padded : spectrum (padded S U) = spectrum U := by
  classical
  obtain ⟨A,hA⟩ := exists_presentation (padded S U)
  let B := A.submatrix id (fun i : S ↦ i.val)
  have hB : Presents B U := by
    have hr : finrank ℚ (project (padded S U) S) = finrank ℚ (padded S U) := by
      rw [project_padded, padded, finrank_cutSum, finrank_bot, add_zero]
    simpa only [project_padded] using presents_project_of_full_rank hA S hr
  have hc : content A = content B := by
    apply Nat.dvd_antisymm
    · exact Finset.dvd_gcd fun J _ ↦ content_dvd A (fun j ↦ (J j).val)
    refine Finset.dvd_gcd fun I _ ↦ ?_
    by_cases hi : magnitude A I = 0
    · rw [hi]; exact dvd_zero _
    exact content_dvd B (fun j ↦ ⟨I j,minor_supported S U hA hi j⟩)
  rw [hA.spectrum_eq, hB.spectrum_eq]
  ext d
  constructor
  · rintro ⟨hne,I,rfl⟩
    have hs := minor_supported S U hA ((normalized_ne_zero_iff A I).mp hne)
    refine ⟨hne,fun j ↦ ⟨I j,hs j⟩,?_⟩
    rw [normalized, normalized, hc]
    rfl
  rintro ⟨hne,J,rfl⟩
  refine ⟨hne,fun j ↦ (J j).val,?_⟩
  rw [normalized, normalized, hc]
  rfl

/-- Both parameters of a shore are unchanged by extension by zero. -/
theorem padded_eq :
    ∀ {ι : Type} [Fintype ι] (S : Set ι) [Fintype S] (U : Submodule ℚ (S → ℚ)),
      Cap.rho (padded S U) = Cap.rho U ∧ d₂ (padded S U) = d₂ U := by
  classical
  intro ι _ S _ U
  have cap : rho (padded S U) = rho U := by rw [rho, spectrum_padded, rho]
  refine ⟨cap, le_antisymm ?_ ?_⟩
  · have hz : d₂ (⊥ : Submodule ℚ (↥(Sᶜ) → ℚ)) = 0 :=
      d₂_eq_zero_of_cap_one (by simp)
    have h := d₂_le_project_add_cutOrder (padded S U) S
    rw [cutOrder, project_padded, project_padded_compl, hz, padded, finrank_cutSum,
      Nat.sub_self, add_zero, add_zero] at h
    exact h
  have he := (project_of_rho_eq (padded S U) S (by rw [project_padded, cap])).1
  have h := regularDistance_project_le (modTwo (padded S U)) S
  rw [he, project_padded] at h
  exact h

end GroupOptimization.DeltaModularIP.Shared.Binary
