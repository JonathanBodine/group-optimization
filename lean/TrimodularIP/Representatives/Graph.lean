import TrimodularIP.Representatives.CircuitLifts

/-!
# Adjoining integral forms to a vector space

The graph in Lemma 4.3(c) has ordinary coordinates on the left and
exchange coordinates on the right. Coordinate restrictions on the left
and projections on the right preserve this description.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {q : ι → ℤ} {x : ι → ℝ}

/-- The parametrization of the appended graph by its ordinary positions. -/
def graphMap (F : κ → ι → ℤ) : (ι → ℝ) →ₗ[ℝ] ((ι ⊕ κ) → ℝ) where
  toFun x := Sum.elim x fun j ↦ realVec (F j) ⬝ᵥ x
  map_add' x y := by
    ext i
    cases i with
    | inl a => rfl
    | inr j => exact dotProduct_add _ _ _
  map_smul' c x := by
    ext i
    cases i with
    | inl a => rfl
    | inr j => exact dotProduct_smul _ _ _

def graphVec (F : κ → ι → ℤ) (q : ι → ℤ) : (ι ⊕ κ) → ℤ :=
  Sum.elim q fun j ↦ F j ⬝ᵥ q

def graph (V : Submodule ℝ (ι → ℝ)) (F : κ → ι → ℤ) := V.map (graphMap F)

@[simp] theorem graphMap_inl (F : κ → ι → ℤ) (x : ι → ℝ) (i : ι) :
    graphMap F x (.inl i) = x i := rfl

@[simp] theorem graphMap_inr (F : κ → ι → ℤ) (x : ι → ℝ) (j : κ) :
    graphMap F x (.inr j) = realVec (F j) ⬝ᵥ x := rfl

@[simp] theorem graphVec_inl (F : κ → ι → ℤ) (q : ι → ℤ) (i : ι) :
    graphVec F q (.inl i) = q i := rfl

@[simp] theorem graphVec_inr (F : κ → ι → ℤ) (q : ι → ℤ) (j : κ) :
    graphVec F q (.inr j) = F j ⬝ᵥ q := rfl

@[simp] theorem real_graphVec (F : κ → ι → ℤ) (q : ι → ℤ) :
    realVec (graphVec F q) = graphMap F (realVec q) := by
  ext i
  cases i <;> simp [realVec_dot]

theorem graphMap_injective (F : κ → ι → ℤ) : Injective (graphMap F) :=
  fun _ _ he ↦ funext fun i ↦ congrFun he (.inl i)

theorem graphMap_mem (F : κ → ι → ℤ) (hx : x ∈ V) : graphMap F x ∈ graph V F :=
  ⟨x, hx, rfl⟩

theorem graph_mem {z : (ι ⊕ κ) → ℝ} : z ∈ graph V F ↔ ∃ x ∈ V, graphMap F x = z :=
  Iff.rfl

variable [Fintype κ]

/-- Every ordinary circuit remains a circuit after appending the forms. -/
theorem baseCircuit (F : κ → ι → ℤ) (hq : Circuit V q) :
    Circuit (graph V F) (graphVec F q) := by
  refine ⟨?_, ?_⟩
  · rw [real_graphVec]
    refine ⟨fun h ↦ hq.elementary.ne ((graphMap_injective F) (h.trans (map_zero _).symm)),
      graphMap_mem _ hq.elementary.mem, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hn hs
    have hs' : support z ⊆ support (realVec q) := fun i hi ↦ hs (a := .inl i) hi
    obtain ⟨t, ht⟩ := hq.elementary.line hz hs'
    have ht' : t ≠ 0 := by
      intro h
      apply hn
      rw [ht, h, zero_smul, map_zero]
    refine Set.Subset.antisymm hs (fun i hi ↦ ?_)
    change graphMap F z i ≠ 0
    rw [ht, map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero ht' hi
  · apply Nat.eq_one_of_dvd_one
    rw [← hq.primitive]
    refine Finset.dvd_gcd fun i _ ↦ ?_
    exact gcd_dvd (f := fun a ↦ (graphVec F q a).natAbs) (mem_univ (.inl i))

theorem form_bound (hG : UnitSpace (graph V F)) (hq : Circuit V q) (j : κ) :
    |F j ⬝ᵥ q| ≤ 1 := hG.unit _ (baseCircuit F hq) (.inr j)

omit [Fintype κ] in
theorem graph_inside (V : Submodule ℝ (ι → ℝ)) (F : κ → ι → ℤ) (S : Set ι) :
    graph (inside V S) F = inside (graph V F) {a | ∀ i, a = .inl i → i ∈ S} := by
  ext z
  rw [mem_inside, graph_mem, graph_mem]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hm, hs⟩ := mem_inside.mp hx
    exact ⟨⟨x, hm, rfl⟩, by rintro _ ha i rfl; exact hs ha⟩
  · rintro ⟨⟨x, hx, rfl⟩, hs⟩
    refine ⟨x, mem_inside.mpr ⟨hx, fun i hi ↦ ?_⟩, rfl⟩
    exact hs (a := .inl i) hi i rfl

/-- Retain just the exchange positions in T, replacing others by zero. -/
def keepForms (F : κ → ι → ℤ) (T : Set κ) := hide Tᶜ F

omit [Fintype κ] in
theorem graph_keep (V : Submodule ℝ (ι → ℝ)) (F : κ → ι → ℤ) (T : Set κ) :
    graph V (keepForms F T) = project (graph V F) (Sum.inr '' Tᶜ) := by
  classical
  have eq (x : ι → ℝ) :
      hide (Sum.inr '' Tᶜ) (graphMap F x) = graphMap (keepForms F T) x := by
    ext i
    cases i with
    | inl a => simp [hide]
    | inr j =>
      by_cases h : j ∈ T <;> simp [hide, keepForms, h]
  ext z
  rw [graph_mem, mem_project]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, graphMap_mem _ hx, eq x⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, hx, (eq x).symm⟩

theorem unit_graph_inside (hG : UnitSpace (graph V F)) (S : Set ι) :
    UnitSpace (graph (inside V S) F) := by
  rw [graph_inside]
  exact unit_inside hG _

theorem unit_graph_keep (hG : UnitSpace (graph V F)) (T : Set κ) :
    UnitSpace (graph V (keepForms F T)) := by
  rw [graph_keep]
  exact unit_project hG _

end GroupOptimization.TrimodularIP.Representatives
