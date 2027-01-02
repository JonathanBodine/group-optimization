import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.CylindricalGrids
import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.ExteriorSystems
import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.TestsAtLinkedBoundaryHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

variable {Γ : Multigraph V E}

variable {k : ℕ}

open UniqueMinor renaming pathWidth → pw

/-! ## Statements in Appendix D.24 -/

open Shared

private theorem testsAtLinkedBoundary_aux_short [Fintype E] [Fintype Θ]
    (S : System E Θ) : AdmitsError (Sᵥ S) (Fintype.card Θ) :=
  (exteriorSystems_aux_error ..).mpr (LinkedTest.short S)

private theorem testsAtLinkedBoundary_aux_rows [Fintype E] (S : System E Θ) :
    ∃ r, ∃ A : Matrix (Fin r) E (ZMod 2), LinearIndependent (ZMod 2) A.row ∧
      ∀ w, A *ᵥ w = 0 ↔ Sum.elim w 0 ∈ S := by
  let U := S.comap (together (LinearMap.id : Bits E →ₗ[ZMod 2] Bits E) 0)
  let D := Binary.dual U
  let b := Module.finBasis (ZMod 2) D
  let A := Matrix.of fun i ↦ (b i).val
  refine ⟨_, A, b.linearIndependent.map' D.subtype (LinearMap.ker_eq_bot.mpr
    D.subtype_injective), fun w ↦ ?_⟩
  change A *ᵥ w = 0 ↔ w ∈ U
  have dual : Binary.dual D = U := Binary.dual_dual _
  conv_rhs => rw [← dual, Binary.mem_dual]
  constructor
  · intro h
    have kill : (dotProductBilin (ZMod 2) (ZMod 2) w).comp D.subtype = 0 := by
      apply b.ext
      intro i
      exact (dotProduct_comm w _).trans (congrFun h i)
    intro y hy
    exact (dotProduct_comm y w).trans (DFunLike.congr_fun kill ⟨y, hy⟩)
  intro h
  exact funext fun i ↦ h _ (b i).property

private theorem testsAtLinkedBoundary_aux_spd [Fintype J] [Fintype Θ]
    (A : Matrix J Θ (ZMod 2)) (c : ℕ) :
    spd A ≤ c ↔ PairRepair.editRows A.row Set.univ c := by
  constructor
  · intro le
    have mem : ∃ B : Matrix J Θ (ZMod 2), (A - B).rank = spd A ∧
        ∀ i, (support (B i)).ncard ≤ 2 := by
      exact Nat.sInf_mem (s := {r | ∃ B, (A - B).rank = r ∧ ∀ i, (support (B i)).ncard ≤ 2})
        ⟨_, 0, rfl, fun i ↦ by change (support (0 : Bits Θ)).ncard ≤ 2; simp⟩
    obtain ⟨B, rank, small⟩ := mem
    rw [← rank, rank_eq_finrank_span_row] at le
    refine ⟨_, le, fun i _ ↦ ⟨A i - B i, Submodule.subset_span ⟨i, rfl⟩, ?_⟩⟩
    change Relations.wt (A i - (A i - B i)) ≤ 2
    rw [sub_sub_cancel]
    exact small i
  rintro ⟨U, dim, close⟩
  choose e he small using fun j ↦ close j trivial
  let B := Matrix.of fun i ↦ A i - e i
  refine le_trans (b := (A - B).rank) ?_ ?_
  · unfold spd
    apply Nat.sInf_le
    exact ⟨B, rfl, small⟩
  rw [rank_eq_finrank_span_row]
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_)) dim
  rintro _ ⟨i, rfl⟩
  change A i - (A i - e i) ∈ U
  rw [sub_sub_cancel]
  exact he i

private theorem testsAtLinkedBoundary_aux_fan (Γ : Multigraph V F) (θ : Θ ↪ V)
    (o : Θ) (n : ℕ) (A : ApexCopy Γ n) (P : {x // x ≠ o} → Γ.Path)
    (ho : A.vertex none = θ o)
    (apart : Pairwise fun i j ↦ Disjoint (range (P i).vertex) (range (P j).vertex))
    (hp : ∀ i, (P i).first = θ i ∧ θ o ∉ range (P i).vertex ∧ (P i).last ∈ A.top ∧
      range (P i).vertex ∩ A.square = {(P i).last}) :
    ∃ (R : Option (Grid.Vertex n) → Set V) (j : Θ → Option (Fin (n+1))),
      Injective j ∧ WallGraph.Model Γ.left Γ.right Set.univ Cylinder.src Cylinder.dst R ∧
        ∀ i, θ i ∈ R (Cylinder.post (j i)) := by
  choose τ hτ using fun i ↦ (hp i).2.2.1
  let X := {x // x ≠ o}
  let q : X → Option (Grid.Vertex n) := fun i ↦ some (τ i, 0)
  have tip (i : X) : A.vertex (q i) = (P i).last := hτ i
  have inj : Injective τ := by
    intro i j eq
    by_contra ne
    have h : (P i).last = (P j).last := by rw [← tip, ← tip, show q i = q j by simp [q, eq]]
    exact Set.disjoint_left.mp (apart ne) (Set.mem_range_self (Fin.last _)) ⟨_, h.symm⟩
  let j := fun x : Θ ↦ if hx : x = o then none else some (τ ⟨x, hx⟩)
  let R := fun w ↦ {v | v = A.vertex w ∨ ∃ i, q i = w ∧ v ∈ range (P i).vertex}
  have hit (i : X) (w) (h : A.vertex w ∈ range (P i).vertex) : w = q i := by
    cases w with
    | none => exact ((hp i).2.1 (ho ▸ h)).elim
    | some w =>
      have hh : A.vertex (some w) ∈ range (P i).vertex ∩ A.square := ⟨h, w, rfl⟩
      rw [(hp i).2.2.2] at hh
      exact A.vertex.injective ((Set.mem_singleton_iff.mp hh).trans (tip i).symm)
  refine ⟨R, j, ?_, ⟨fun w ↦ ⟨_, Or.inl rfl⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro u v he
    by_cases hu : u = o <;> by_cases hv : v = o <;> simp [j, hu, hv] at he ⊢
    exact congrArg Subtype.val (inj he)
  · rintro i l v (rfl | ⟨u, rfl, hu⟩) (h | ⟨w, rfl, hw⟩)
    · exact A.vertex.injective h
    · exact hit w i hw
    · exact (hit u l (h ▸ hu)).symm
    have eq : u = w := by
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) hu hw
    rw [eq]
  · intro w x adj
    have const (v) (hv : v ∈ R w) : x v = x (A.vertex w) := by
      rcases hv with rfl | ⟨i, rfl, k, rfl⟩
      · rfl
      have same (l : Fin ((P i).length+1)) : x ((P i).vertex l) = x (P i).first := by
        induction l using Fin.induction with
        | zero => rfl
        | succ l ih =>
          exact (adj _ (Or.inr ⟨i, rfl, l.castSucc, rfl⟩)
            _ (Or.inr ⟨i, rfl, l.succ, rfl⟩) ⟨_, trivial, (P i).follows l⟩).symm.trans ih
      rw [tip, same]
      exact (same (Fin.last _)).symm
    exact fun u hu v hv ↦ (const _ hu).trans (const _ hv).symm
  · intro e
    exact ⟨_, Or.inl rfl, _, Or.inl rfl, A.edge e, trivial, A.follows e⟩
  intro i
  by_cases hi : i = o
  · subst i
    simp only [j, dite_true]
    exact Or.inl ho.symm
  simp only [j, dite_eq_right hi]
  exact Or.inr ⟨⟨i, hi⟩, rfl, 0, (hp _).1⟩

private theorem testsAtLinkedBoundary_aux_reindex [Fintype E] [Fintype F]
    (U : BinarySpace E) (σ : F ↪ E) :
    layers (U.map (read (ZMod 2) σ)) ≤ layers U := by
  exact Shared.Device.Reading.injective U σ.injective

private theorem testsAtLinkedBoundary_aux_wheel [Fintype J]
    (M : Matrix J (Fin (n+1)) (ZMod 2))
    (h : Readout.limited (SquareTest.wheel M.row) k) :
    layers (gridReadings (apexGrid n) Sum.inl M) ≤ k := by
  obtain ⟨U, hu, bound⟩ := h
  let σ := Sum.swap (α := Fin (n+1) ⊕ GridEdge n) (β := J)
  have eq : gridReadings (apexGrid n) Sum.inl M = U.map (read (ZMod 2) σ) := by
    have eval (a : Bits (Option (GridVertex n))) :
        together (apexGrid n).gradient (M.mulVecLin.comp
          ((read (ZMod 2) Sum.inl).comp (apexGrid n).gradient)) a =
        read (ZMod 2) σ (SquareTest.wheel M.row (fun v ↦ a none + a (some v))) := by
      funext i
      rcases i with (i | e) | j
      · rfl
      · change a (some (Interior.left e)) + a (some (Interior.right e)) =
          Grid.difference n (fun v ↦ a none + a (some v)) e
        rw [Interior.value, add_add_add_comm (a none), CharTwo.add_self_eq_zero, zero_add]
      rfl
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, (hu _).mpr ⟨_, rfl⟩, (eval a).symm⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, rfl⟩ := (hu z).mp hz
    let x : Bits (Option (GridVertex n)) := fun v ↦ v.elim 0 y
    refine ⟨x, ?_⟩
    simpa [x] using eval x
  rw [eq]
  exact (testsAtLinkedBoundary_aux_reindex U (Equiv.sumComm _ _).toEmbedding).trans bound

private theorem testsAtLinkedBoundary_aux_apex [Fintype E] [Fintype Θ] [Fintype F]
    (B : TestBounds k) (S : System E Θ) (hinv : TranslationInvariant S)
    (Γ : Multigraph V F) (θ : Θ ↪ V) (hlayers : layers (glued S Γ θ) ≤ k)
    (o : Θ) (h : LinkedApex Γ θ o) (I : Set E) (T : Matrix I Θ (ZMod 2))
    (pin : ∀ w a, Sum.elim w a ∈ pinTo S I ↔ w = T *ᵥ a) : spd T ≤ B.c₃ + 1 := by
  obtain ⟨n, A, P, hn, ho, _, apart, hp, _⟩ := h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨R, j, hj, gridModel, root⟩ :=
    testsAtLinkedBoundary_aux_fan Γ θ o _ A P ho apart hp
  have small : Cylinder.graphTest S Γ.left Γ.right θ k := by
    refine ⟨glued S Γ θ, fun z ↦ ⟨?_, ?_⟩, hlayers⟩
    · rintro ⟨⟨w, a⟩, h, rfl⟩
      exact ⟨⟨(w, a), h⟩, rfl⟩
    rintro ⟨⟨⟨w, a⟩, h⟩, rfl⟩
    exact ⟨(w, a), h, rfl⟩
  have fan := Cylinder.fanTest S j hinv (Cylinder.transfer S Γ.left Γ.right _ _ _ R θ _
    k gridModel root small)
  have obs : Exterior.observe S I Subtype.val = Exterior.table T.row := by
    have he : Exterior.observe S I Subtype.val = pinTo S I := by
      rw [pinTo, exteriorSystems_aux_pins]
      rfl
    rw [he]
    ext z
    rw [← exteriorSystems_aux_split z, pin, Exterior.tableSpec]
    exact funext_iff
  have part := LinkedTest.observeTest S (LinkedTest.axle j) LinkedTest.spokeGrid I
    Subtype.val T.row obs
  rw [LinkedTest.padTest] at part
  have lim := Readout.inheritFlags _ _ part k fan
  let M := Matrix.of (LinkedTest.pad j T.row)
  have cost := B.apexTest m M (testsAtLinkedBoundary_aux_wheel M lim)
  exact (testsAtLinkedBoundary_aux_spd T _).mpr
    (LinkedTest.restore j T.row hj ((testsAtLinkedBoundary_aux_spd M _).mp cost))

private theorem testsAtLinkedBoundary_aux_unpermute [Fintype Θ] (C : Fin d ≃ Θ)
    (A : Matrix J Θ (ZMod 2)) (c : ℕ)
    (h : spd (cycd (Equiv.refl _) (A.submatrix id C)) ≤ c ∨
      lmd (A.submatrix id C) ≤ c) : spd (cycd C A) ≤ c ∨ lmd A ≤ c := by
  have lift (M : Matrix J Θ (ZMod 2)) (B : Matrix J (Fin d) (ZMod 2)) :
      (M - B.submatrix id C.symm).rank = (M.submatrix id C - B).rank := by
    rw [← rank_submatrix (M - B.submatrix id C.symm) (Equiv.refl _) C]
    congr 1
    ext i j
    simp
  have eq : cycd (Equiv.refl _) (A.submatrix id C) = (cycd C A).submatrix id C := by
    ext i j
    simp [cycd, nextVertex]
  rw [eq] at h
  rcases h with h | h
  · left
    let M := cycd C A
    let S := {r | ∃ B, (M.submatrix id C - B).rank = r ∧ ∀ i, (support (B i)).ncard ≤ 2}
    have ne : S.Nonempty := ⟨_, 0, rfl, fun i ↦ by
      change (support (0 : Bits (Fin d))).ncard ≤ 2; simp⟩
    obtain ⟨B, rank, sparse⟩ := Nat.sInf_mem ne
    refine (le_trans (b := sInf S) ?_ h)
    unfold spd
    apply Nat.sInf_le
    refine ⟨B.submatrix id C.symm, (lift M B).trans rank, fun i ↦ ?_⟩
    rw [← Set.ncard_image_of_injective _ C.symm.injective]
    exact (Set.ncard_le_ncard (show C.symm '' support (B.submatrix id C.symm i) ⊆
      support (B i) from by rintro _ ⟨j, hj, rfl⟩; exact hj)).trans (sparse i)
  right
  let S := {r | ∃ B, (A.submatrix id C - B).rank = r ∧ BinaryCharts.LaminarRowSupports B}
  have ne : S.Nonempty := ⟨_, 0, rfl, fun i j ↦ .inr (.inl (Set.Subset.refl _))⟩
  obtain ⟨B, rank, good⟩ := Nat.sInf_mem ne
  refine (le_trans (b := sInf S) ?_ h)
  unfold lmd
  apply Nat.sInf_le
  refine ⟨B.submatrix id C.symm, (lift A B).trans rank, fun i j ↦ ?_⟩
  rcases good i j with h | h | h
  · exact Or.inl (Set.disjoint_left.mpr fun {a} ha hb ↦
      Set.disjoint_left.mp h (show C.symm a ∈ support (B i) from ha) hb)
  · exact Or.inr (Or.inl (fun {a} ha ↦ h (a := C.symm a) ha))
  exact Or.inr (Or.inr (fun {a} ha ↦ h (a := C.symm a) ha))

private theorem testsAtLinkedBoundary_aux_perimeter [Fintype J]
    (M : Matrix J (Disk.Rim n) (ZMod 2)) (U : BinarySpace (J ⊕ GridEdge (n+1)))
    (hu : ∀ x, x ∈ U ↔ ∃ a, Disk.perimeterReadings M.row a = x) (bound : layers U ≤ k) :
    layers (gridReadings (grid (n+1)) (perimeter n) M) ≤ k := by
  let σ := (Equiv.sumComm (GridEdge (n+1)) J).toEmbedding
  have eq : gridReadings (grid (n+1)) (perimeter n) M = U.map (read (ZMod 2) σ) := by
    have eval (a : Bits (GridVertex (n+1))) :
        together (grid (n+1)).gradient (M.mulVecLin.comp
          ((read (ZMod 2) (perimeter n)).comp (grid (n+1)).gradient)) a =
        read (ZMod 2) σ (Disk.perimeterReadings M.row a) := by
      have he : (grid (n+1)).gradient a = Disk.differences a :=
        by
          funext i
          cases i <;> exact add_comm _ _ |>.trans (CharTwo.sub_eq_add _ _).symm
      change Sum.elim ((grid (n+1)).gradient a) (M *ᵥ ((grid (n+1)).gradient a ∘ perimeter n)) = _
      rw [he]
      funext i
      cases i <;> rfl
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, (hu _).mpr ⟨_, rfl⟩, (eval a).symm⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := (hu z).mp hz
    exact ⟨a, eval a⟩
  rw [eq]
  exact (testsAtLinkedBoundary_aux_reindex U σ).trans bound

private def testsAtLinkedBoundary_aux_graph (Γ : Multigraph V F) : Disk.Graph V F :=
  ⟨Γ.left, Γ.right⟩

private theorem testsAtLinkedBoundary_aux_chart [Fintype E] [Fintype Θ] [Fintype R]
    (A : Matrix R E (ZMod 2)) (H : Matrix R Θ (ZMod 2)) (I : Set E) (hi : ColumnBasis A I)
    (C : Fin (d+1) ≃ Θ) (w : Bits E) (a : Bits Θ) :
    A *ᵥ w = H *ᵥ (incGap C *ᵥ a) ↔ chart A A I hi *ᵥ w =
      (chart A H I hi).submatrix id C *ᵥ Disk.gaps d (a ∘ C) := by
  have eq : (chart A H I hi).submatrix id C *ᵥ Disk.gaps d (a ∘ C) =
      chart A H I hi *ᵥ (incGap C *ᵥ a) := by
    funext i
    apply Fintype.sum_of_injective C C.injective
    · intro j hj
      exact (hj (C.surjective j)).elim
    intro j
    rw [incGap, LinearMap.toMatrix'_mulVec]
    change _ * (a (C j) + a (C (Disk.next d j))) =
      _ * (a (C j) + a (C (finRotate (d+1) (C.symm (C j)))))
    rw [C.symm_apply_apply, testsAtLinkedBoundary_aux_next]
    rfl
  rw [eq]
  simp only [chart, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
    LinearEquiv.coe_coe, EmbeddingLike.apply_eq_iff_eq, mulVecLin_apply]

private theorem testsAtLinkedBoundary_aux_sample [Fintype E] [Fintype Θ] [Fintype V]
    [Fintype F] [Fintype R] (S : System E Θ) (Γ : Multigraph V F) (θ : Θ ↪ V)
    (hlayers : layers (glued S Γ θ) ≤ k) (C : Fin (d+1) ≃ Θ)
    (A : Matrix R E (ZMod 2)) (H : Matrix R Θ (ZMod 2))
    (hp : ∀ w a, Sum.elim w a ∈ S ↔ A *ᵥ w = H *ᵥ (incGap C *ᵥ a))
    (I : Set E) (hi : ColumnBasis A I)
    (L : Disk.Drawing (testsAtLinkedBoundary_aux_graph Γ)) (D₁ D₂ : Set PlaneWall.Sphere)
    (hc : Disk.crossing L D₁ D₂ (θ ∘ C) (n+1)) (hn : 3 ≤ n+1) (hs : 4*(n+1) ≤ d+1)
    (J : Disk.Rim n ↪o Fin (d+1)) :
    layers (gridReadings (grid (n+1)) (perimeter n)
      (((chart A H I hi).submatrix id C).submatrix id J)) ≤ k := by
  let _ : DecidableEq I := Classical.typeDecidableEq I
  let M := chart A A I hi
  let b : I ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  have ident : M.submatrix id b = 1 := by
    let B := LinearEquiv.ofBijective (A.submatrix id (Subtype.val : I → E)).mulVecLin hi
    ext i j
    have eq : A *ᵥ Pi.single (b j) 1 = B (Pi.single j 1) := by
      change _ = A.submatrix id (Subtype.val : I → E) *ᵥ Pi.single j 1
      rw [mulVec_single_one, mulVec_single_one]
      rfl
    have hm : M *ᵥ Pi.single (b j) 1 = Pi.single j 1 := by
      unfold M
      rw [chart, LinearMap.toMatrix'_mulVec]
      exact (congrArg B.symm eq).trans (B.symm_apply_apply _)
    rw [mulVec_single_one] at hm
    rw [Matrix.one_apply]
    have hh := congrFun hm i
    rw [Pi.single_apply] at hh
    exact hh
  have hr : LinearIndependent (ZMod 2) M.row := by
    apply vecMul_injective_iff.mp
    intro x y he
    have eq : x ᵥ* M.submatrix id b = y ᵥ* M.submatrix id b :=
      funext fun i ↦ congrFun he (b i)
    rwa [ident, vecMul_one, vecMul_one] at eq
  let σ := (Equiv.sumComm F E).toEmbedding
  let U := (glued S Γ θ).map (read (ZMod 2) σ)
  have space : Disk.cylinderSpace (testsAtLinkedBoundary_aux_graph Γ) (θ ∘ C)
      M ((chart A H I hi).submatrix id C) U := by
    have he (a) : (testsAtLinkedBoundary_aux_graph Γ).gradient (ZMod 2) a = Γ.gradient a := by
      funext i
      change a (Γ.right i) - a (Γ.left i) = a (Γ.left i) + a (Γ.right i)
      rw [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
    intro z
    constructor
    · rintro ⟨_, ⟨⟨w, a⟩, hw, rfl⟩, rfl⟩
      exact ⟨a, (he a).symm, (testsAtLinkedBoundary_aux_chart A H I hi C w (a ∘ θ)).mp
        ((hp _ _).mp hw)⟩
    rintro ⟨a, ha, hw⟩
    rw [he] at ha
    let w := read (ZMod 2) Sum.inr z
    have mem := (hp w (a ∘ θ)).mpr ((testsAtLinkedBoundary_aux_chart A H I hi C w (a ∘ θ)).mpr hw)
    refine ⟨_, ⟨(w, a), mem, rfl⟩, ?_⟩
    funext i
    cases i with
    | inl i => exact congrFun ha.symm i
    | inr i => rfl
  have minor := (Disk.cylindricalGrids d (n+1) (by omega) L D₁ D₂ _ hc).2 n hn hs rfl
    M ((chart A H I hi).submatrix id C) hr b (by
      rw [ident]
      convert! (show IsUnit (1 : Matrix I I (ZMod 2)).det by simp) using 2) J U space
  have canonical {K : Type} [Fintype K]
      (A : Matrix K E (ZMod 2)) (B : Matrix K (Fin (d+1)) (ZMod 2))
      (e : K ↪ E) (he : A.submatrix id e = 1) (U : BinarySpace (F ⊕ E))
      (h : Disk.gridMinor U A B e J) :
      layers (gridReadings (grid (n+1)) (perimeter n) (B.submatrix id J)) ≤ layers U := by
    unfold Disk.gridMinor at h
    rw [he, inv_one, Matrix.one_mul] at h
    obtain ⟨W', hw', Y', f', _, _, eq'⟩ := h
    exact testsAtLinkedBoundary_aux_perimeter _ W' hw'
      (by
        rw [← eq']
        exact (Shared.Device.Reading.injective _ f'.injective).trans
          ((Nat.le_add_left _ _).trans (Shared.Flag.concat U Y')))
  exact (canonical M _ b ident U minor).trans
    ((testsAtLinkedBoundary_aux_reindex _ σ).trans hlayers)

private theorem testsAtLinkedBoundary_aux_annulus [Fintype E] [Fintype Θ] [Fintype V]
    [Fintype F] [Fintype R] (B : TestBounds k) (S : System E Θ) (Γ : Multigraph V F)
    (θ : Θ ↪ V) (hlayers : layers (glued S Γ θ) ≤ k) (C : Fin (d+1) ≃ Θ)
    (A : Matrix R E (ZMod 2)) (H : Matrix R Θ (ZMod 2))
    (hr : LinearIndependent (ZMod 2) A.row) (hp : Presents S A (H * incGap C))
    (hs : 4*B.p ≤ d+1) (L : Disk.Drawing (testsAtLinkedBoundary_aux_graph Γ))
    (D₁ D₂ : Set PlaneWall.Sphere) (hc : Disk.crossing L D₁ D₂ (θ ∘ C) B.p) :
    AdmitsError (Sᵥ S) B.bL ∨ AdmitsError (Sg S C) B.bL := by
  have hn : 3 ≤ B.p := le_max_left _ _
  have hm : B.m₀ ≤ 4*B.p := by unfold TestBounds.p; omega
  have charts (I) (hi : ColumnBasis A I) :
      spd (cycd C (chart A H I hi)) ≤ B.c' ∨ lmd (chart A H I hi) ≤ B.c' := by
    apply testsAtLinkedBoundary_aux_unpermute
    apply (B.samples hm hs _).2
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show B.p ≠ 0 by omega)
    rw [hn'] at hn hc hs ⊢
    intro J
    apply B.perimeterTest n
    apply testsAtLinkedBoundary_aux_sample S Γ θ hlayers C A H _ I hi L D₁ D₂ hc hn hs J
    intro w a
    rw [hp, mulVec_mulVec]
  have le : B.b₂ B.c' ≤ B.bL := (le_max_right _ _).trans (le_max_left _ _)
  rcases B.transport B.c' (by omega : 0 < d+1) C S A H hr hp charts with
    ⟨T, he, hg, hc⟩ | ⟨T, he, hg, hc⟩
  · exact Or.inl ⟨T, he, hg, hc.trans le⟩
  exact Or.inr ⟨T, he, hg, hc.trans le⟩

private theorem testsAtLinkedBoundary_aux_circular {p : ℝ} (pos : 0 < p)
    (g : AddCircle p → PlaneWall.Sphere) (hc : Continuous g) (hi : Injective g)
    (l : Fin (d+1) → ℝ) (mono : StrictMono l) (hl : ∀ i, l i ∈ Set.Ico 0 p) :
    Disk.Circular (range g) (fun i ↦ g (l i)) := by
  let _ : Fact (0 < p) := ⟨pos⟩
  let f (t : ℝ) := g t
  have cont : Continuous f := hc.comp (AddCircle.continuous_mk' p)
  have inj (x : ℝ) : Set.InjOn f (Set.Ico x (x+p)) :=
    fun _ ht _ hs he ↦ (AddCircle.coe_eq_coe_iff_of_mem_Ico ht hs).mp (hi he)
  have low (i) : l 0 ≤ l i := mono.monotone (Fin.zero_le i)
  have high (i) : l i < l 0+p := by linarith [(hl i).2, (hl 0).1]
  have per : f (l 0+p) = f (l 0) := congrArg g (AddCircle.coe_add_period p _)
  refine ⟨fun i j h ↦ mono.injective (inj (l 0) ⟨low i, high i⟩ ⟨low j, high j⟩ h), ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact Set.mem_range_self _
  by_cases small : d+1 ≤ 2
  · exact .inl small
  let r (i : Fin (d+1)) := if i = Fin.last d then l 0+p else l (Disk.next d i)
  have next (i : Fin d) : r i.castSucc = l i.succ := by
    simp [r, Disk.next]
  have stop : r (Fin.last d) = l 0+p := by simp [r]
  have ends (i) : f (r i) = g (l (Disk.next d i)) := by
    cases i using Fin.lastCases with
    | last => rw [stop, per, Disk.next, Fin.lastCases_last]
    | cast i => rw [next, Disk.next, Fin.lastCases_castSucc]
  have gap (i) : l i < r i ∧ r i ≤ l 0+p ∧ r i < l i+p := by
    cases i using Fin.lastCases with
    | last =>
      rw [stop]
      have lt : (0 : Fin (d+1)) < Fin.last d := by change 0 < d; omega
      exact ⟨high _, le_rfl, by linarith [mono lt]⟩
    | cast i =>
      rw [next]
      exact ⟨mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ), (high _).le,
        by linarith [(hl i.succ).2, (hl i.castSucc).1]⟩
  have sep (i j) (lt : i < j) : r i ≤ l j := by
    cases i using Fin.lastCases with
    | last => exact (not_lt.mpr (Fin.le_last _) lt).elim
    | cast i => rw [next]; exact mono.monotone (show i.succ ≤ j from lt)
  let A := fun i ↦ f '' Set.Icc (l i) (r i)
  refine Or.inr ⟨A, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [← ends]
    exact Disk.DrawingFacts.arcOfInterval f (gap i).1 cont.continuousOn
      ((inj _).mono (Set.Icc_subset_Ico_right (gap i).2.2))
  · ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      exact Set.mem_range_self _
    rintro ⟨a, rfl⟩
    let t := (AddCircle.equivIco p (l 0) a).val
    have ht : t ∈ Set.Ico (l 0) (l 0+p) := (AddCircle.equivIco p (l 0) a).property
    let S := Finset.univ.filter (fun i ↦ l i ≤ t)
    have live : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩⟩
    let i := S.max' live
    have le : t ≤ r i := by
      by_contra! h
      by_cases e : i = Fin.last d
      · rw [e, stop] at h
        exact h.not_ge ht.2.le
      let j := i.castPred e
      have ij : j.castSucc = i := Fin.castSucc_castPred _ _
      rw [← ij, next] at h
      have hh : j.succ ≤ i := Finset.le_max' S _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h.le⟩)
      rw [← ij] at hh
      exact (show j.castSucc < j.succ from Fin.castSucc_lt_succ).not_ge hh
    exact ⟨i, t, ⟨(Finset.mem_filter.mp (S.max'_mem live)).2, le⟩,
      congrArg g AddCircle.coe_equivIco⟩
  have boundary (i j) (ne : i ≠ j) (z) (h : z ∈ A i) (h' : z ∈ A j) :
      z ∈ ({g (l i), g (l (Disk.next d i))} : Set PlaneWall.Sphere) := by
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨s, hs, he⟩ := h'
    rw [← ends]
    by_cases t₀ : t = l i
    · exact Or.inl (congrArg f t₀)
    by_cases t₁ : t = r i
    · exact Or.inr (congrArg f t₁)
    exfalso
    have lt : l i < t := lt_of_le_of_ne ht.1 (Ne.symm t₀)
    have rt : t < r i := lt_of_le_of_ne ht.2 t₁
    have tt : t ∈ Set.Ico (l 0) (l 0+p) :=
      ⟨(low i).trans ht.1, rt.trans_le (gap i).2.1⟩
    rcases (hs.2.trans (gap j).2.1).eq_or_lt with eq | le
    · have h0 := inj (l 0) ⟨le_rfl, high 0⟩ tt (per.symm.trans ((congrArg f eq.symm).trans he))
      exact (lt_of_le_of_lt (low i) lt).ne h0
    have st := inj (l 0) ⟨(low j).trans hs.1, le⟩ tt he
    rcases lt_or_gt_of_ne ne with h | h
    · exact rt.not_ge ((sep _ _ h).trans (hs.1.trans_eq st))
    exact lt.not_ge (st.symm.le.trans (hs.2.trans (sep _ _ h)))
  exact fun i j ne z h ↦ ⟨boundary i j ne z h.1 h.2, boundary j i ne.symm z h.2 h.1⟩

private theorem testsAtLinkedBoundary_aux_order {Γ : Multigraph V F}
    (δ : Drawing Γ) (θ : Θ ↪ V) (C : Fin (d+1) ≃ Θ) (D : Set Sphere)
    (hc : InCircularOrder δ θ C D) :
    Disk.Circular (testsAtLinkedBoundary_aux_sphere '' D)
      (fun i ↦ testsAtLinkedBoundary_aux_sphere (δ.point (θ (C i)))) := by
  obtain ⟨m, v, f, hv, atBend⟩ := hc
  obtain ⟨_, g, cont, inj, eq, bend⟩ := testsAtLinkedBoundary_aux_loop hv
  let l := fun i ↦ ((f i).val : ℝ)
  have mono : StrictMono l := by
    intro i j h
    dsimp only [l]
    exact_mod_cast (show (f i).val < (f j).val from f.strictMono h)
  have le (i) : l i ∈ Set.Ico 0 (m : ℝ) :=
    ⟨Nat.cast_nonneg _, by dsimp only [l]; exact_mod_cast (f i).isLt⟩
  have h := testsAtLinkedBoundary_aux_circular (lt_of_le_of_lt (le 0).1 (le 0).2) g cont inj l mono le
  rw [eq] at h
  have he : (fun i ↦ g (l i)) =
      (fun i ↦ testsAtLinkedBoundary_aux_sphere (δ.point (θ (C i)))) := by
    funext i
    rw [Drawing.point, atBend]
    exact bend _
  rwa [he] at h

private theorem testsAtLinkedBoundary_aux_disk {D : Set Sphere} (h : PolygonalDisk D) :
    Disk.ClosedDisk (testsAtLinkedBoundary_aux_sphere '' D) := by
  obtain ⟨C, S, hc, hs, rfl⟩ := h
  obtain ⟨curve, poly⟩ := testsAtLinkedBoundary_aux_curve hc
  exact ⟨_, _, curve, poly, testsAtLinkedBoundary_aux_side hs, Homeomorph.image_closure _ _⟩

private def testsAtLinkedBoundary_aux_drawing {Γ : Multigraph V F} (δ : Drawing Γ) :
    Disk.Drawing (testsAtLinkedBoundary_aux_graph Γ) where
  atV := ⟨testsAtLinkedBoundary_aux_sphere ∘ δ.point,
    testsAtLinkedBoundary_aux_sphere.injective.comp (OnePoint.coe_injective.comp δ.pos.injective)⟩
  edge e := testsAtLinkedBoundary_aux_sphere '' δ.edge e
  shape e := by
    change if Γ.left e = Γ.right e then _ else _
    have h := δ.shape e
    split <;> rename_i he
    · rw [ite_eq_left he] at h
      exact ⟨(testsAtLinkedBoundary_aux_curve h.1).1, Set.mem_image_of_mem _ h.2⟩
    rw [ite_eq_right he] at h
    exact (testsAtLinkedBoundary_aux_arc h).1
  vertices e v h :=
    (δ.vertices v e).mp (testsAtLinkedBoundary_aux_sphere.injective.mem_set_image.mp h)
  intersections e f ne := by
    rw [← Set.image_inter testsAtLinkedBoundary_aux_sphere.injective]
    rintro _ ⟨x, hx, rfl⟩
    rcases δ.meet e f ne hx with rfl | h
    · exact ⟨Γ.left e, rfl⟩
    rw [Set.mem_singleton_iff.mp h]
    exact ⟨Γ.right e, rfl⟩

private theorem testsAtLinkedBoundary_aux_cycles {Γ : Multigraph V F} (δ : Drawing Γ)
    (D₁ D₂ : Set Sphere) (r : ℕ) (h : NestedCycles δ D₁ D₂ r) :
    Disk.nestedCycles (testsAtLinkedBoundary_aux_drawing δ)
      (testsAtLinkedBoundary_aux_sphere '' D₁) (testsAtLinkedBoundary_aux_sphere '' D₂) r := by
  let e := testsAtLinkedBoundary_aux_sphere
  let L := testsAtLinkedBoundary_aux_drawing δ
  have convertCycle (Q : Γ.Cycle) : ∃ Q' : Disk.Cycle (testsAtLinkedBoundary_aux_graph Γ),
      range Q'.v = range Q.vertex ∧ Q'.trace L = e '' δ.curve Q := by
    obtain ⟨n, hn, v, f, follow⟩ := Q
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨⟨n, v, f, fun i ↦ ?_⟩, rfl, ?_⟩
      · have h := follow i
        rw [testsAtLinkedBoundary_aux_next] at h
        exact h
      change (⋃ i, e '' δ.edge (f i)) = e '' (⋃ j ∈ range f, δ.edge j)
      rw [Set.biUnion_range, Set.image_iUnion]
  obtain ⟨C, apart, hc⟩ := h
  choose Q hq ht using fun i ↦ convertCycle (C i)
  choose U W hu hw ne start stop nest using fun i ↦ (hc i).2
  refine ⟨Q, fun i ↦ e '' W i, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hq, hq]
    exact apart hij
  · intro i
    rw [ht, ← Set.image_union, ← Homeomorph.image_frontier, ← Homeomorph.image_frontier]
    refine ⟨?_, testsAtLinkedBoundary_aux_side (hw i), Set.image_mono (stop i),
      _, testsAtLinkedBoundary_aux_side (hu i), (Set.image_injective.mpr e.injective).ne (ne i),
      Set.image_mono (start i)⟩
    exact fun _ h ↦ Set.disjoint_left.mp ((Set.disjoint_image_iff e.injective).mpr (hc i).1) h
  intro i j hij
  rw [ht]
  exact Set.image_mono (nest i j hij)

private theorem testsAtLinkedBoundary_aux_crossing (Γ : Multigraph V F)
    (θ : Θ ↪ V) (C : Fin (d+1) ≃ Θ) (p : ℕ) (h : LinkedAnnulus Γ θ C p) :
    ∃ (L : Disk.Drawing (testsAtLinkedBoundary_aux_graph Γ)) (D₁ D₂ : Set PlaneWall.Sphere),
      Disk.crossing L D₁ D₂ (θ ∘ C) p := by
  obtain ⟨δ, D₁, D₂, P, h₁, h₂, dis, outside, order, apart, ends, cycles⟩ := h
  let e := testsAtLinkedBoundary_aux_sphere
  let L := testsAtLinkedBoundary_aux_drawing δ
  refine ⟨L, e '' D₁, e '' D₂, ⟨testsAtLinkedBoundary_aux_disk h₁,
    testsAtLinkedBoundary_aux_disk h₂, (Set.disjoint_image_iff e.injective).mpr dis, ?_, ?_⟩,
    ?_, ?_, testsAtLinkedBoundary_aux_cycles δ _ _ _ cycles⟩
  · refine ⟨fun v ↦ ⟨Complex.equivRealProdCLM.symm (δ.pos v), rfl⟩, fun i ↦ ?_⟩
    have hs := δ.shape i
    split at hs
    · exact (testsAtLinkedBoundary_aux_curve hs.1).2
    exact (testsAtLinkedBoundary_aux_arc hs).2
  · have sub : L.image ⊆ e '' δ.image := by
      rintro z (⟨v, rfl⟩ | hz)
      · exact ⟨δ.point v, Or.inl (Set.mem_range_self v), rfl⟩
      obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
      exact ⟨w, Or.inr (Set.mem_iUnion₂.mpr ⟨i, trivial, hw⟩), rfl⟩
    rw [Disk.annulus, ← Homeomorph.image_interior, ← Homeomorph.image_interior, ← Set.image_union]
    exact fun _ hz ↦ Set.disjoint_left.mp ((Set.disjoint_image_iff e.injective).mpr outside)
      (sub hz)
  · rw [← Homeomorph.image_frontier]
    exact testsAtLinkedBoundary_aux_order δ θ C _ order
  let Q := fun i ↦ P (C i)
  refine ⟨fun i ↦ ⟨(Q i).length, (Q i).vertex, (Q i).edge, (Q i).follows⟩,
    fun _ _ h ↦ apart (C.injective.ne h), fun i ↦ ⟨(ends (C i)).1, ?_⟩⟩
  rw [← Homeomorph.image_frontier]
  exact Set.mem_image_of_mem e (ends (C i)).2

/-- Lemma D.53 (Tests at a linked boundary). For a free translation invariant
system with at most k nonregular layers after gluing, the apex test gives vertex
error bL. A short cyclic list gives vertex error d without a drawing assumption.
On a long list the annulus test gives vertex or gap error bL. -/
theorem testsAtLinkedBoundary [Fintype E] [Fintype Θ] [Fintype V] [Fintype F]
    (k : ℕ) (B : TestBounds k) (S : System E Θ) (hfree : Free S)
    (hinv : TranslationInvariant S) (Γ : Multigraph V F) (θ : Θ ↪ V)
    (hlayers : layers (glued S Γ θ) ≤ k) :
    (∀ o, LinkedApex Γ θ o → AdmitsError (Sᵥ S) B.bL) ∧
    ∀ (d : ℕ) (_ : 1 ≤ d) (C : Fin d ≃ Θ),
      (d < 4 * B.p → AdmitsError (Sᵥ S) d) ∧
      (4 * B.p ≤ d → LinkedAnnulus Γ θ C B.p →
        AdmitsError (Sᵥ S) B.bL ∨ AdmitsError (Sg S C) B.bL) := by
  obtain ⟨r, A, hr, hk⟩ := testsAtLinkedBoundary_aux_rows S
  obtain ⟨N, hp, _, _, _, _, _, _, charts, bound, gaps⟩ :=
    exteriorSystems S hfree hinv A hr hk B.b₁ B.threeBases
  constructor
  · intro o linked
    obtain ⟨T, even, pairs, cost⟩ := bound (B.c₃ + 1) fun I hi ↦
      testsAtLinkedBoundary_aux_apex B S hinv Γ θ hlayers o linked I _ (charts I hi).2
    exact ⟨T, even, pairs, cost.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  intro d hd C
  constructor
  · intro _
    simpa only [← Fintype.card_congr C, Fintype.card_fin] using testsAtLinkedBoundary_aux_short S
  intro hs h
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨H, eq, _⟩ := gaps _ hd C
    rw [eq] at hp
    obtain ⟨L, D₁, D₂, crossing⟩ := testsAtLinkedBoundary_aux_crossing Γ θ C _ h
    exact testsAtLinkedBoundary_aux_annulus B S Γ θ hlayers C A H hr hp hs L D₁ D₂ crossing

end GroupOptimization.DeltaModularIP.DiskAmalgam
end
