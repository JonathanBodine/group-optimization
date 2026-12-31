import GeneralDeltaChallenges.SparseRepair
import GeneralDeltaIP.Regularity.Closure
import GeneralDeltaIP.Sum.Regular

/-! # One simultaneous charge for the terminal equations of c388fcad589b5103

Each violated equation gives a strict decrease in the dimension modulo the
input. Pin its support and iterate, bounding the loss to the intersection
by restricting once to the union of the selected supports.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.GeneralDeltaIP.Binary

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

theorem sparseRepair : SparseRepair := by
  intro ι _ U R k F hR hF
  obtain ⟨S, hs, he⟩ := exists_sparse_pins U R k F hF
  exact ⟨S, hs, hR.pin S, pin_le R S, he,
    (deficit_pin_le U R S).trans (Nat.add_le_add_left hs _), deficit_mono (pin_le R S) U⟩

end GroupOptimization.GeneralDeltaIP.Binary
