import Challenges.DeltaModularIP.Shared.Matroids
import Challenges.DeltaModularIP.Shared.ReadoutBounds
import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairDrop

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

section ReadoutLemmas

open Relations PairRepair

variable {O X Y : Type}

omit [Fintype E] in
section

theorem readoutCalculus_aux_graph (D : Display E O)
    (x : E ⊕ O → ZMod 2) :
    x ∈ D.readout ↔ ∃ u : D.T, phys E O x = u.val ∧ marks E O x = D.P u := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl, rfl⟩
  · rintro ⟨u, h, g⟩
    refine ⟨u, funext fun i ↦ ?_⟩
    cases i with
    | inl i => exact congrFun h.symm i
    | inr i => exact congrFun g.symm i

theorem readoutCalculus_aux_display (D : Display E O)
    (f : (E → ZMod 2) →ₗ[ZMod 2] (O → ZMod 2)) (h : ExtendsDisplay D f) :
    D.readout = display D.T f := by
  ext x
  rw [readoutCalculus_aux_graph, (displaySpec D.T f).2.2.2]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨hu.symm ▸ u.property, by rw [hu, h u, he]⟩
  · rintro ⟨hu, he⟩
    exact ⟨⟨_, hu⟩, rfl, he.trans (h ⟨_, hu⟩)⟩

theorem readoutCalculus_aux_extension (D : Display E O) :
    ∃ f, ExtendsDisplay D f := by
  obtain ⟨f, hf⟩ := D.P.exists_extend
  exact ⟨f, fun x ↦ DFunLike.congr_fun hf x⟩

end

variable [Fintype O]

theorem readoutCalculus_aux_criterion (D : Display E O) :
    D.PairBound ↔ PairGen D.readout := by
  constructor
  · intro bound
    obtain ⟨f, hf⟩ := readoutCalculus_aux_extension D
    rw [readoutCalculus_aux_display D f hf]
    intro Y
    let U := Block.center D.T Y
    have eq : Relations.attainable (display D.T f) Y = U.map f := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨mem, off⟩ := mem_cut.mp hx
        obtain ⟨hu, he⟩ := ((displaySpec D.T f).2.2.2 _).mp mem
        exact ⟨_, mem_cut.mpr ⟨hu, fun i hi ↦ off _ ⟨i, hi, rfl⟩⟩, he.symm⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨mem, off⟩ := mem_cut.mp hx
        refine ⟨Sum.elim x (f x), mem_cut.mpr
          ⟨((displaySpec D.T f).2.2.2 _).mpr ⟨mem, rfl⟩, ?_⟩, rfl⟩
        rintro _ ⟨i, hi, rfl⟩
        exact off _ hi
    rw [eq]
    apply Submodule.map_le_iff_le_comap.mpr
    refine (span_elementary _).trans (Submodule.span_le.mpr ?_)
    intro x hx
    have elem := Generation.unpin hx
    refine Submodule.subset_span ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rw [show f x = D.P ⟨x, elem.1⟩ from hf ⟨x, elem.1⟩]
    exact bound _ elem
  · intro gen x hx
    let y := Sum.elim x.val (D.P x)
    have mem : y ∈ D.readout := (readoutCalculus_aux_graph _ _).mpr ⟨x, rfl, rfl⟩
    have elem : Pair.Elementary D.readout y := by
      refine ⟨mem, fun z ↦ hx.2.1 (congrArg (phys E O) z |>.trans (map_zero _)), ?_⟩
      intro w hw ne sub
      obtain ⟨u, hu, ho⟩ := (readoutCalculus_aux_graph D _).mp hw
      have us : support u.val ⊆ support x.val := by
        rw [← hu]
        exact fun i hit ↦ @sub (.inl i) hit
      have casesU : u.val = 0 ∨ u.val = x.val :=
        or_iff_not_imp_left.mpr fun nz ↦
          Relations.bits_equal (Set.Subset.antisymm us (hx.2.2 _ u.property nz us))
      rcases casesU with z | h
      · have zu : u = 0 := Subtype.ext z
        rw [zu, map_zero] at ho
        exact (ne (funext fun i ↦ by
          cases i with
          | inl i => exact congrFun (hu.trans z) i
          | inr i => exact congrFun ho i)).elim
      · have ux : u = x := Subtype.ext h
        have eq : w = y := funext fun i ↦ by
          cases i with
          | inl i => exact congrFun (hu.trans h) i
          | inr i => exact congrFun (ho.trans (congrArg D.P ux)) i
        exact eq.symm ▸ Set.Subset.rfl
    exact Generation.small gen elem

omit [Fintype E] [Fintype O] in
private theorem readoutCalculus_aux_kernel (D : Display E O) :
    vanishing D.readout = D.physicalKernel := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hz⟩, rfl⟩
    obtain ⟨u, hu, he⟩ := (readoutCalculus_aux_graph D y).mp hy
    exact ⟨u, LinearMap.mem_ker.mpr (he.symm.trans (LinearMap.mem_ker.mp hz)), hu.symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Sum.elim u.val (D.P u), ⟨(readoutCalculus_aux_graph D _).mpr ⟨u, rfl, rfl⟩,
      LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hu)⟩, rfl⟩

theorem readoutCalculus_aux_extract (D : Display E O) (S : ReadoutRelation E O)
    (b : ℕ) (pairs : PairGen S) (near : dist D.readout S ≤ b) :
    ∃ D' : Display E O, D'.PairBound ∧ dist D.T D'.T ≤ b ∧
      dist D.physicalKernel D'.physicalKernel ≤ b ∧ dist D.readout D'.readout ≤ 2*b ∧
      (∀ P, ExtendsDisplay D P → ∃ P', ExtendsDisplay D' P' ∧
        finrank (ZMod 2) (LinearMap.range (P - P')) ≤ b) ∧ D'.readout ≤ S := by
  obtain ⟨f, hf⟩ := readoutCalculus_aux_extension D
  have eq := readoutCalculus_aux_display D f hf
  obtain ⟨faithful, dom, _, _⟩ := displaySpec D.T f
  rw [← eq] at faithful dom
  obtain ⟨Q, sub, inj, gen, projQ, van, spent⟩ :=
    clearVertical D.readout S b faithful near pairs
  obtain ⟨g, eg, _⟩ := mapCorrection D.T f S Q b (eq ▸ near) sub inj
  let D' : Display E O := ⟨domain Q, g.comp (domain Q).subtype⟩
  have eq' : D'.readout = Q :=
    (readoutCalculus_aux_display D' g (fun _ ↦ rfl)).trans eg.symm
  refine ⟨D', (readoutCalculus_aux_criterion _).mpr (by rw [eq']; exact gen), ?_, ?_, ?_, ?_,
    eq'.trans_le sub⟩
  · change dist D.T (domain Q) ≤ b
    rw [projQ, ← dom]
    exact (Binary.distance_map_le _ _ (phys E O)).trans near
  · rw [← readoutCalculus_aux_kernel, ← readoutCalculus_aux_kernel, eq', van]
    exact (Binary.distance_map_le _ _ (phys E O)).trans
      ((Binary.distance_inf_le _ _ (LinearMap.ker (marks E O))).trans near)
  · rw [eq', two_mul]
    exact (Binary.distance_triangle _ S _).trans (Nat.add_le_add near spent)
  · intro P hp
    have h : Binary.distance (display D.T P) S ≤ b := by
      rw [← readoutCalculus_aux_display D P hp]
      exact near
    obtain ⟨P', e, cost⟩ := mapCorrection D.T P S Q b h sub inj
    refine ⟨P', ?_, cost⟩
    intro x
    have mem : Sum.elim x.val (D'.P x) ∈ D'.readout :=
      (readoutCalculus_aux_graph D' _).mpr ⟨x, rfl, rfl⟩
    rw [eq', e] at mem
    exact (((displaySpec (domain Q) P').2.2.2 _).mp mem).2.symm

omit [Fintype E] [Fintype O] in
theorem readoutCalculus_aux_map [Fintype X] (S : ReadoutRelation E O)
    (f : (E ⊕ O → ZMod 2) →ₗ[ZMod 2] (E ⊕ X → ZMod 2))
    (g : (O → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2))
    (left : ∀ x e, f x (.inl e) = x (.inl e))
    (right : ∀ x, marks E X (f x) = g (marks E O x))
    (short : ∀ x, wt (g x) ≤ wt x) (pairs : PairGen S) : PairGen (S.map f) := by
  intro D
  have eq : Relations.attainable (S.map f) D = (Relations.attainable S D).map g := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨⟨x, hx, rfl⟩, zero⟩ := mem_cut.mp hy
      refine ⟨_, ⟨x, mem_cut.mpr ⟨hx, ?_⟩, rfl⟩, (right x).symm⟩
      rintro _ ⟨e, he, rfl⟩
      exact (left x e).symm.trans (zero _ ⟨e, he, rfl⟩)
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨mem, zero⟩ := mem_cut.mp hx
      refine ⟨_, mem_cut.mpr ⟨⟨x, mem, rfl⟩, ?_⟩, right x⟩
      rintro _ ⟨e, he, rfl⟩
      exact (left x e).trans (zero _ ⟨e, he, rfl⟩)
  rw [eq]
  apply Submodule.map_le_iff_le_comap.mpr
  refine (pairs D).trans (Submodule.span_le.mpr ?_)
  rintro x ⟨mem, small⟩
  exact Submodule.subset_span ⟨⟨x, mem, rfl⟩, (short x).trans small⟩

end ReadoutLemmas
end GroupOptimization.DeltaModularIP
end
