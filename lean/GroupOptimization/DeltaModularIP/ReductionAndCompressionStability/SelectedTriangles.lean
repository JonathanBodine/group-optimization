import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.ClearingRanks
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.SelectedCut
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.SelectedTrianglesHelpers
import GroupOptimization.DeltaModularIP.Shared.Mark.Shrink

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

private theorem selectedTriangles_aux_triple [Fintype E] {U : BinarySpace E} {R D : Set E}
    (sim : Simplification U R) (rank : finrank (ZMod 2) (Binary.project U D) = 2)
    (supplies : Shared.Wing.Shows U D Set.univ) :
    ∃ t : Fin 3 → R, Binary.Triangle U (Subtype.val ∘ t) ∧
      Set.range (fun j ↦ column U (t j).val) = {φ | φ ∈ columnSpan U D ∧ φ ≠ 0} := by
  obtain ⟨i, hi, j, hj, attain, detect⟩ := Mark.Representatives.pair rank
  obtain ⟨x, hx, xi, xj⟩ := attain 1 0
  obtain ⟨y, hy, yi, yj⟩ := attain 0 1
  obtain ⟨k, _, sum⟩ := supplies.sums i hi j hj ⟨x, hx, by simp [xi, xj]⟩
  have rep (l : E) (z) (hz : z ∈ U) (one : z l = 1) :
      ∃ q : R, ∀ w ∈ U, w q = w l := by
    obtain ⟨q, hq, eq⟩ := (sim.cover l).resolve_left (fun h ↦ one_ne_zero (one.symm.trans (h z hz)))
    exact ⟨⟨q, hq⟩, fun w hw ↦ (eq w hw).symm⟩
  obtain ⟨a, ha⟩ := rep i x hx xi
  obtain ⟨b, hb⟩ := rep j y hy yj
  obtain ⟨c, hc⟩ := rep k x hx (by simp [sum x hx, xi, xj])
  let t : Fin 3 → R := ![a, b, c]
  have ab : a.val ≠ b.val := fun eq ↦ by simpa [ha x hx, hb x hx, xi, xj] using congrArg x eq
  have ac : a.val ≠ c.val := fun eq ↦ by
    simpa [ha y hy, hc y hy, sum y hy, yi, yj] using congrArg y eq
  have bc : b.val ≠ c.val := fun eq ↦ by
    simpa [hb x hx, hc x hx, sum x hx, xi, xj] using congrArg x eq
  have tri : Binary.Triangle U (Subtype.val ∘ t) := by
    constructor
    · intro u v
      fin_cases u <;> fin_cases v <;> simp [t, ab, ac, bc, ab.symm, ac.symm, bc.symm]
    intro u v w
    change (∃ z ∈ U, z a = u ∧ z b = v ∧ z c = w) ↔ w = u + v
    constructor
    · rintro ⟨z, hz, rfl, rfl, rfl⟩
      rw [ha z hz, hb z hz, hc z hz, sum z hz]
    rintro rfl
    obtain ⟨z, hz, l, r⟩ := attain u v
    exact ⟨z, hz, (ha z hz).trans l, (hb z hz).trans r, by rw [hc z hz, sum z hz, l, r]⟩
  refine ⟨t, tri, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨z, hz, nz⟩ := sim.live _ (t q).property
    refine ⟨?_, fun eq ↦ nz (DFunLike.congr_fun eq ⟨z, hz⟩)⟩
    have left : column U a ∈ columnSpan U D :=
      ⟨LinearMap.proj (⟨i, hi⟩ : D), LinearMap.ext fun v ↦ (ha v v.property).symm⟩
    have right : column U b ∈ columnSpan U D :=
      ⟨LinearMap.proj (⟨j, hj⟩ : D), LinearMap.ext fun v ↦ (hb v v.property).symm⟩
    fin_cases q
    · exact left
    · exact right
    have eq : column U c = column U a + column U b := LinearMap.ext fun v ↦ tri.relation v.property
    change column U c ∈ columnSpan U D
    rw [eq]
    exact (columnSpan U D).add_mem left right
  rintro φ ⟨⟨f, rfl⟩, ne⟩
  let g := f.comp (read (ZMod 2) (Subtype.val : D → E))
  have kill (z) (hz : z ∈ U) (zero : ∀ l, z ((Subtype.val ∘ t) l) = 0) : g z = 0 := by
    have off := detect z hz ((ha z hz).symm.trans (zero 0)) ((hb z hz).symm.trans (zero 1))
    exact (congrArg f (show (fun i : D ↦ z i.val) = 0 from
      funext fun i ↦ off i i.property)).trans (map_zero _)
  obtain ⟨q, eq⟩ := (Binary.Port.reads_triangle tri g kill).resolve_left
    (fun h ↦ ne (LinearMap.ext fun v ↦ h v v.property))
  exact ⟨q, LinearMap.ext fun v ↦ (eq v v.property).symm⟩

private theorem selectedTriangles_aux_rank [Fintype E] (U : BinarySpace E) (D : Set E) :
    finrank (ZMod 2) (columnSpan U D) = r U D := by
  rw [columnSpan, LinearMap.finrank_range_dualMap_eq_finrank_range,
    LinearMap.range_comp, Submodule.range_subtype]
  rfl

private theorem selectedTriangles_aux_union (U : BinarySpace E) (D D' : Set E) :
    columnSpan U (D ∪ D') = columnSpan U D ⊔ columnSpan U D' := by
  let f (X : Set E) := (read (ZMod 2) (Subtype.val : X → E)).comp U.subtype
  have ker : LinearMap.ker (f (D ∪ D')) = LinearMap.ker (f D) ⊓ LinearMap.ker (f D') := by
    ext v
    simp only [Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · intro h
      exact ⟨funext fun i ↦ congrFun h ⟨i.val, .inl i.property⟩,
        funext fun i ↦ congrFun h ⟨i.val, .inr i.property⟩⟩
    rintro ⟨h, h'⟩
    funext i
    exact i.property.elim (fun hi ↦ congrFun h ⟨i.val, hi⟩) (fun hi ↦ congrFun h' ⟨i.val, hi⟩)
  unfold columnSpan
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, ← Subspace.dualAnnihilator_inf_eq, ker]

private theorem selectedTriangles_aux_separate [Fintype E] [Fintype C] {V : BinarySpace E}
    {p : E → C} {J : Set E} {M : Finset C} (sel : Selection V p J M) (many : 4 ≤ M.card) :
    Pairwise (Disjoint on fun i : ↥M ↦ columnSpan (cleared V J) (block p i.val)) := by
  intro i j ne
  let L : Finset C := {i.val, j.val}
  let Z := block p i.val ∪ block p j.val
  have whole : Whole p Z := by
    intro a b eq h
    exact h.elim (fun h ↦ .inl (eq.symm.trans h)) (fun h ↦ .inr (eq.symm.trans h))
  have size : L.card = 2 := Finset.card_pair (fun h ↦ ne (Subtype.ext h))
  have left : 2 ≤ blockCount p M Z := by
    rw [← size]
    apply Finset.card_le_card
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | h
    · exact Finset.mem_filter.mpr ⟨i.property, Set.subset_union_left⟩
    rw [Finset.mem_singleton.mp h]
    exact Finset.mem_filter.mpr ⟨j.property, Set.subset_union_right⟩
  have right : 2 ≤ blockCount p M Zᶜ := by
    have le : 2 ≤ (M \ L).card := by have := Finset.le_card_sdiff L M; omega
    refine le.trans (Finset.card_le_card fun c hc ↦ ?_)
    obtain ⟨mem, off⟩ := Finset.mem_sdiff.mp hc
    refine Finset.mem_filter.mpr ⟨mem, fun e he he' ↦ off ?_⟩
    rw [← (show p e = c from he)]
    rcases he' with h | h
    · exact Finset.mem_insert.mpr (.inl h)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr h))
  let U := cleared V J
  have low : 4 ≤ r U Z := by
    have bound := (sel.cuts Z whole).trans_eq (clearingRanks V p J Z sel.bases whole).2
    exact ((Nat.mul_le_mul_left 2 (le_min left right)).trans bound).trans (Nat.sub_le _ _)
  have dim (c : ↥M) : finrank (ZMod 2) (columnSpan U (block p c.val)) = 2 := by
    rw [selectedTriangles_aux_rank]
    have hp : Block.Pivots V p J := sel.bases
    exact (hp.fiber_rank _).trans ((conn_eq _ _).symm.trans (sel.bad _ c.property).1)
  apply disjoint_iff.mpr
  apply Submodule.finrank_eq_zero.mp
  have eq := Submodule.finrank_sup_add_finrank_inf_eq
    (columnSpan U (block p i.val)) (columnSpan U (block p j.val))
  rw [← selectedTriangles_aux_union, selectedTriangles_aux_rank, dim, dim] at eq
  change r U Z + _ = 2 + 2 at eq
  change finrank (ZMod 2) ↥(columnSpan U (block p i.val) ⊓ columnSpan U (block p j.val)) = 0
  omega

/-- Equation (B.7) in Lemma B.13. The simplified center K contains disjoint
triangles satisfying the cut condition of Claim B.J. For each selected block
the underlying columns in the cleared space are exactly its three directions. -/
theorem selectedTriangles [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (J R : Set E) (M : Finset C) (sel : Selection V p J M)
    (simpR : Simplification (cleared V J) R) (many : 6 ≤ M.card) :
    let U := cleared V J
    let K := proj U R
    ∃ t : ↥M → Fin 3 → R, DisjointTriples t ∧ (∀ i, Triangle K (t i)) ∧
      (∀ i, Set.range (fun j ↦ column U (t i j).val) =
        {φ | φ ∈ columnSpan U (block p i.val) ∧ φ ≠ 0}) ∧
      SelectedCuts K t := by
  intro U K
  let sim := simpR
  have hp : Block.Pivots V p J := sel.bases
  have rank (i : ↥M) : finrank (ZMod 2) (Binary.project (cleared V J) (block p i.val)) = 2 :=
    (hp.fiber_rank _).trans ((conn_eq _ _).symm.trans (sel.bad _ i.property).1)
  choose t tri dirs using fun i : ↥M ↦ selectedTriangles_aux_triple sim (rank i)
    (selectedCut_aux_shows sel i.val)
  have dis : DisjointTriples t := by
    refine ⟨fun i j k eq ↦ (tri i).1 (congrArg Subtype.val eq), fun i j ne ↦
      Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨q, rfl⟩ ⟨r, same⟩
    have mem (i : ↥M) (q) : column (cleared V J) (t i q).val ∈
        {φ | φ ∈ columnSpan (cleared V J) (block p i.val) ∧ φ ≠ 0} := by
      rw [← dirs]; exact Set.mem_range_self q
    have h := (mem j r).1
    rw [same] at h
    exact (mem i q).2 (Submodule.disjoint_def.mp
      (selectedTriangles_aux_separate sel (by omega) ne) _ (mem i q).1 h)
  exact ⟨t, dis, fun i ↦ (selectedTriangles_aux_proj U R (t i)).mpr (tri i), dirs,
    selectedCut V p J R M sel simpR t many dis dirs⟩

end GroupOptimization.DeltaModularIP.Reduction
end
