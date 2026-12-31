import GeneralDeltaChallenges.Trace
import GeneralDeltaIP.Sum.Basic
import GeneralDeltaIP.Binary.CutOrder

/-! # Gluing two projections by equal trace

Surjectivity on each side preserves both projections. The common trace
on the glued space has kernel equal to the sum of the two private spaces.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Trace

open Module Replication

variable {K X Y Z : Type} [Field K]
variable {A : Side K X Z} {B : Side K Y Z}

theorem Side.exists_word (A : Side K X Z) (z : Z → K) : ∃ x ∈ A.space, A.trace x = z :=
  show z ∈ A.space.map A.trace from A.onto.symm ▸ Submodule.mem_top

theorem mem_privateSpace {x : X → K} : x ∈ A.privateSpace ↔ x ∈ A.space ∧ A.trace x = 0 :=
  Iff.rfl

theorem mem_glue {u : X ⊕ Y → K} :
    u ∈ glue A B ↔ u ∘ Sum.inl ∈ A.space ∧ u ∘ Sum.inr ∈ B.space ∧
      A.trace (u ∘ Sum.inl) = B.trace (u ∘ Sum.inr) := by
  rw [glue, Submodule.mem_inf, Binary.mem_directSum, LinearMap.mem_ker,
    LinearMap.sub_apply, sub_eq_zero, and_assoc]
  rfl

theorem mem_glue_elim {x : X → K} {y : Y → K} :
    Sum.elim x y ∈ glue A B ↔ x ∈ A.space ∧ y ∈ B.space ∧ A.trace x = B.trace y :=
  mem_glue

variable (A B)

theorem copies_glue_inl : copies (glue A B) Sum.inl = A.space := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (mem_glue.mp hu).1
  intro hx
  obtain ⟨y, hy, he⟩ := B.exists_word (A.trace x)
  exact ⟨Sum.elim x y, mem_glue_elim.mpr ⟨hx, hy, he.symm⟩, rfl⟩

theorem copies_glue_inr : copies (glue A B) Sum.inr = B.space := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (mem_glue.mp hu).2.1
  intro hy
  obtain ⟨x, hx, he⟩ := A.exists_word (B.trace y)
  exact ⟨Sum.elim x y, mem_glue_elim.mpr ⟨hx, hy, he⟩, rfl⟩

theorem mem_glue_left (x : X → K) :
    Sum.elim x (0 : Y → K) ∈ glue A B ↔ x ∈ A.privateSpace := by
  rw [mem_glue_elim, mem_privateSpace, map_zero, and_iff_right B.space.zero_mem]

theorem mem_glue_right (y : Y → K) :
    Sum.elim (0 : X → K) y ∈ glue A B ↔ y ∈ B.privateSpace := by
  rw [mem_glue_elim, mem_privateSpace, map_zero, and_iff_right A.space.zero_mem, eq_comm]

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem Side.finrank_space (A : Side K X Z) :
    finrank K A.space = finrank K A.privateSpace + Nat.card Z := by
  have h := Binary.finrank_map_add_finrank_inf_ker A.space A.trace
  rw [A.onto, finrank_top, finrank_pi, add_comm, ← Nat.card_eq_fintype_card] at h
  exact h.symm

theorem finrank_glue :
    finrank K (glue A B) = finrank K A.privateSpace + finrank K B.privateSpace + Nat.card Z := by
  let f := A.trace.comp (read K (Sum.inl : X → X ⊕ Y))
  have hm : (glue A B).map f = ⊤ := by
    rw [← A.onto, ← copies_glue_inl A B, copies, Submodule.map_comp]
  have hk : glue A B ⊓ LinearMap.ker f = Binary.directSum A.privateSpace B.privateSpace := by
    ext u
    rw [Submodule.mem_inf, mem_glue, LinearMap.mem_ker, Binary.mem_directSum,
      mem_privateSpace, mem_privateSpace]
    constructor
    · rintro ⟨⟨hx, hy, he⟩, h0⟩
      exact ⟨⟨hx, h0⟩, hy, he.symm.trans h0⟩
    · rintro ⟨⟨hx, h0⟩, hy, h1⟩
      exact ⟨⟨hx, hy, h0.trans h1.symm⟩, h0⟩
  have h := Binary.finrank_map_add_finrank_inf_ker (glue A B) f
  rw [hm, hk, finrank_top, finrank_pi, Binary.finrank_directSum,
    ← Nat.card_eq_fintype_card, add_comm] at h
  exact h.symm

omit [Fintype X] [Fintype Y] in
/-- Reading along a list of coordinates has the dimension of projection
onto its range, even when some coordinates are repeated. -/
theorem finrank_project_range (U : Submodule K (Y → K)) (f : X → Y) :
    finrank K (Binary.project U (Set.range f)) = finrank K (copies U f) := by
  let g : X → Set.range f := fun x ↦ ⟨f x, x, rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have he : copies (Binary.project U (Set.range f)) g = copies U f := by
    rw [copies, Binary.project, ← Submodule.map_comp]
    rfl
  rw [← he]
  exact (Submodule.equivMapOfInjective _ (read_injective hg) _).finrank_eq

theorem cutOrder_glue :
    Binary.cutOrder (glue A B) (Set.range Sum.inl) = Nat.card Z := by
  have he : (Set.range (Sum.inl : X → X ⊕ Y))ᶜ = Set.range Sum.inr := by
    ext i
    cases i <;> simp
  rw [Binary.cutOrder, he, finrank_project_range, finrank_project_range,
    copies_glue_inl, copies_glue_inr, A.finrank_space, B.finrank_space, finrank_glue]
  omega

theorem glueStructure : GlueStructure :=
  fun A B ↦ ⟨copies_glue_inl A B, copies_glue_inr A B, mem_glue_left A B,
    mem_glue_right A B, finrank_glue A B, cutOrder_glue A B⟩

end GroupOptimization.GeneralDeltaIP.Trace
