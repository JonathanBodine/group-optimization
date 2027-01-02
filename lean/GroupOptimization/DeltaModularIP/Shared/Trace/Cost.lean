import GroupOptimization.DeltaModularIP.Shared.Binary.SparseRepair

/-! # Gluing two projections by equal trace

Surjectivity on each side preserves both projections. The common trace
on the glued space has kernel equal to the sum of the two private spaces.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Trace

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

end GroupOptimization.DeltaModularIP.Shared.Trace

/-! # Generating the glued space from private words and trace lifts -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Trace

variable {K X Y Z : Type} [Field K]

/-- Choose one lift of each coordinate vector of the trace. Subtracting
the corresponding linear combination leaves two independent private words. -/
theorem glue_le_of_generators [Fintype Z] [DecidableEq Z]
    {A : Side K X Z} {B : Side K Y Z} {G : Submodule K (X ⊕ Y → K)}
    (ha : ∀ x ∈ A.privateSpace, Sum.elim x (0 : Y → K) ∈ G)
    (hb : ∀ y ∈ B.privateSpace, Sum.elim (0 : X → K) y ∈ G)
    (hz : ∀ i : Z, ∃ u ∈ G, u ∈ glue A B ∧ A.trace (u ∘ Sum.inl) = Pi.single i 1) :
    glue A B ≤ G := by
  choose v hv hv' htrace using hz
  let T := A.trace.comp (Replication.read K (Sum.inl : X → X ⊕ Y))
  have hT (i : Z) : T (v i) = Pi.single i 1 := htrace i
  intro u hu
  let w := ∑ i, T u i • v i
  have hw : w ∈ G := G.sum_mem fun i _ ↦ G.smul_mem _ (hv i)
  have hw' : w ∈ glue A B := (glue A B).sum_mem fun i _ ↦ (glue A B).smul_mem _ (hv' i)
  have he : T w = T u := by
    simp only [w, map_sum, map_smul, hT]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  obtain ⟨hx, hy, hxy⟩ := mem_glue.mp ((glue A B).sub_mem hu hw')
  have h0 : T (u - w) = 0 := by rw [map_sub, he, sub_self]
  have hp := ha _ (mem_privateSpace.mpr ⟨hx, h0⟩)
  have hq := hb _ (mem_privateSpace.mpr ⟨hy, hxy.symm.trans h0⟩)
  have hd : u - w ∈ G := by
    have hsplit : u - w = Sum.elim ((u - w) ∘ Sum.inl) (0 : Y → K) +
        Sum.elim (0 : X → K) ((u - w) ∘ Sum.inr) := by
      funext i
      cases i <;> simp
    rw [hsplit]
    exact G.add_mem hp hq
  exact (sub_add_cancel u w) ▸ G.add_mem hd hw

end GroupOptimization.DeltaModularIP.Shared.Trace

/-! # Computing the replacement cost from local trace pairs

Read the two traces on the left of a common word. Membership in each
gluing makes these also its two traces on the right. Independent witnesses
of one trace pair on both shores combine into a common word.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Trace

open Module Replication

variable {K X Y Z W : Type} [Field K]
variable {A : Side K X Z} {R : Side K X W}

theorem mem_pairs {z : (Z → K) × (W → K)} :
    z ∈ pairs A R ↔ ∃ x ∈ A.space, x ∈ R.space ∧ A.trace x = z.1 ∧ R.trace x = z.2 := by
  constructor
  · rintro ⟨x, ⟨hx, hr⟩, rfl⟩
    exact ⟨x, hx, hr, rfl, rfl⟩
  · rintro ⟨x, hx, hr, hz, hw⟩
    exact ⟨x, ⟨hx, hr⟩, Prod.ext hz hw⟩

variable (A) (B : Side K Y Z) (R) (S : Side K Y W)

theorem map_inf_glue :
    (glue A B ⊓ glue R S).map ((A.trace.prod R.trace).comp (read K Sum.inl)) =
      pairs A R ⊓ pairs B S := by
  ext z
  rw [Submodule.mem_inf, mem_pairs, mem_pairs]
  constructor
  · rintro ⟨u, ⟨hu, hv⟩, rfl⟩
    obtain ⟨hx, hy, hz⟩ := mem_glue.mp hu
    obtain ⟨hr, hs, hw⟩ := mem_glue.mp hv
    exact ⟨⟨_, hx, hr, rfl, rfl⟩, ⟨_, hy, hs, hz.symm, hw.symm⟩⟩
  · rintro ⟨⟨x, hx, hr, hxz, hxw⟩, y, hy, hs, hyz, hyw⟩
    exact ⟨Sum.elim x y, ⟨mem_glue_elim.mpr ⟨hx, hy, hxz.trans hyz.symm⟩,
      mem_glue_elim.mpr ⟨hr, hs, hxw.trans hyw.symm⟩⟩, Prod.ext hxz hxw⟩

theorem ker_inf_glue :
    (glue A B ⊓ glue R S) ⊓ LinearMap.ker ((A.trace.prod R.trace).comp (read K Sum.inl)) =
      Binary.directSum (A.privateSpace ⊓ R.privateSpace) (B.privateSpace ⊓ S.privateSpace) := by
  ext u
  simp only [Submodule.mem_inf, mem_glue, LinearMap.mem_ker,
    Binary.mem_directSum, mem_privateSpace]
  constructor
  · rintro ⟨⟨⟨hx, hy, hz⟩, hr, hs, hw⟩, h0⟩
    have hxz : A.trace (u ∘ Sum.inl) = 0 := congrArg Prod.fst h0
    have hxw : R.trace (u ∘ Sum.inl) = 0 := congrArg Prod.snd h0
    exact ⟨⟨⟨hx, hxz⟩, hr, hxw⟩, ⟨hy, hz.symm.trans hxz⟩, hs, hw.symm.trans hxw⟩
  · rintro ⟨⟨⟨hx, hxz⟩, hr, hxw⟩, ⟨hy, hyz⟩, hs, hyw⟩
    exact ⟨⟨⟨hx, hy, hxz.trans hyz.symm⟩, hr, hs, hxw.trans hyw.symm⟩, Prod.ext hxz hxw⟩

variable [Fintype X] [Fintype Y]

theorem finrank_inf_glue :
    finrank K ↥(glue A B ⊓ glue R S) =
      finrank K ↥(A.privateSpace ⊓ R.privateSpace) +
      finrank K ↥(B.privateSpace ⊓ S.privateSpace) + finrank K ↥(pairs A R ⊓ pairs B S) := by
  have h := Binary.finrank_map_add_finrank_inf_ker (glue A B ⊓ glue R S)
    ((A.trace.prod R.trace).comp (read K Sum.inl))
  rw [map_inf_glue, ker_inf_glue, Binary.finrank_directSum, add_comm] at h
  exact h.symm

/-- The intersection term counts the trace pairs simultaneously realizable
on both shores. The addition form avoids truncated subtraction. -/
theorem costIdentity :
    ∀ {K X Y Z W : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
      (A : Side K X Z) (B : Side K Y Z) (R : Side K X W) (S : Side K Y W),
      Binary.codimSum (glue A B) (glue R S) + 2 * finrank K ↥(pairs A R ⊓ pairs B S) =
        Binary.codimSum A.privateSpace R.privateSpace +
        Binary.codimSum B.privateSpace S.privateSpace + Nat.card Z + Nat.card W := by
  intro K X Y Z W _ _ _ _ _ A B R S
  have h := Binary.codimSum_add_twice_finrank_inf (glue A B) (glue R S)
  rw [finrank_glue, finrank_glue, finrank_inf_glue] at h
  have := Binary.codimSum_add_twice_finrank_inf A.privateSpace R.privateSpace
  have := Binary.codimSum_add_twice_finrank_inf B.privateSpace S.privateSpace
  omega

end GroupOptimization.DeltaModularIP.Shared.Trace

/-! # Projection and section on the left side of a trace gluing -/

namespace GroupOptimization.DeltaModularIP.Shared.Trace

open Replication

variable {K X Y Z : Type} [Field K]

/-- Identify the original labels with the left shore of the disjoint union. -/
noncomputable def inlEquiv (X Y : Type) : X ≃ Set.range (Sum.inl : X → X ⊕ Y) :=
  Equiv.ofInjective _ Sum.inl_injective

variable (A : Side K X Z) (B : Side K Y Z)

theorem project_glue_inl :
    copies (Binary.project (glue A B) (Set.range Sum.inl)) (inlEquiv X Y) = A.space := by
  change copies (copies (glue A B) Subtype.val) (inlEquiv X Y) = _
  rw [copies_comp]
  exact copies_glue_inl A B

theorem section_glue_inl :
    copies (Binary.sectionSpace (glue A B) (Set.range Sum.inl)) (inlEquiv X Y) =
      A.privateSpace := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨u,hu,hz,rfl⟩ := Binary.mem_sectionSpace.mp hy
    have hr : u ∘ Sum.inr = (0 : Y → K) := by
      funext j
      exact congrFun hz ⟨.inr j,by simp⟩
    obtain ⟨hx,_,he⟩ := mem_glue.mp hu
    rw [hr,map_zero] at he
    exact mem_privateSpace.mpr ⟨hx,he⟩
  · intro hx
    refine ⟨_,Binary.mem_sectionSpace.mpr ⟨_,(mem_glue_left A B x).mpr hx,?_,rfl⟩,rfl⟩
    funext j
    rcases j with ⟨i | j,hj⟩
    · exact (hj ⟨i,rfl⟩).elim
    · rfl

end GroupOptimization.DeltaModularIP.Shared.Trace

/-! # Local cost and comparison trace rank

Apply the optimal comparison estimate to the cut along the left
summand and transfer both sections back to their original labels.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Trace

variable {X Y : Type} [Fintype X] [Fintype Y] {t b : ℕ}
variable {A : Side (ZMod 2) X (Fin t)} {B : Side (ZMod 2) Y (Fin t)}
variable {R : Side (ZMod 2) X (Fin b)} {S : Side (ZMod 2) Y (Fin b)}

theorem local_bounds (hR : Binary.Regular (glue R S))
    (hmin : Binary.codimSum (glue A B) (glue R S) = Binary.regularCost (glue A B))
    (hA : Binary.Regular A.space) :
    Binary.codimSum A.privateSpace R.privateSpace ≤ t ∧ b ≤ 4 * t := by
  have hp : Binary.Regular (Binary.project (glue A B) (Set.range Sum.inl)) := by
    rw [← Binary.regular_copies_equiv_iff (inlEquiv X Y),project_glue_inl]
    exact hA
  obtain ⟨hs,_,hb⟩ := Binary.local_cost_bounds hR hmin hp
  rw [← Binary.codimSum_equiv (inlEquiv X Y),section_glue_inl,section_glue_inl] at hs
  simpa only [cutOrder_glue,Nat.card_fin] using And.intro hs hb

end GroupOptimization.DeltaModularIP.Shared.Trace
