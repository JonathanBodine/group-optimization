import GroupOptimization.Statements.SporadicMatroids
import GroupOptimization.Matroid.SplitterTheorem

/-! # The exceptional regular splitter and the separation induced by R12

We use the local criteria of Splitter (Truemper, *Matroid Decomposition*, §11.3).
In each forbidden binary display, a specified sequence of pivots exposes the
three-by-four Fano block or its transpose. The sign constraints on its minors
contradict total unimodularity. All finite case checks use kernel reduction.
-/

namespace GroupOptimization.SporadicMatroids

open Matrix Set Submodule GroupOptimization.BinaryMatroids GroupOptimization.MatroidMinors GroupOptimization.Splitter
open scoped BigOperators

private abbrev F := ZMod 2
variable {α I J : Type} {M : Matroid α}

/-- A support matrix in standard coordinates can be signed totally unimodularly. -/
private def Lift (B : Matrix I J F) : Prop :=
  ∃ A : Matrix I J ℤ, Polyhedra.TotallyUnimodular A ∧ A.map (fun z ↦ (z : F)) = B

private theorem Lift.sub {B : Matrix I J F} (h : Lift B) {K L : Type} (f : K → I) (g : L → J) :
    Lift (B.submatrix f g) := by
  obtain ⟨A,hA,rfl⟩ := h
  exact ⟨A.submatrix f g,hA.submatrix f g,rfl⟩

private theorem Lift.transpose {B : Matrix I J F} (h : Lift B) : Lift B.transpose := by
  obtain ⟨A,hA,rfl⟩ := h
  exact ⟨A.transpose,hA.transpose,rfl⟩

/-- Standard coordinates in a specified matroid basis, retaining the integer TU lift. -/
private theorem standardize [Fintype α] [Fintype I] [DecidableEq I] (hM : Regular M)
    (b : I ↪ α) (hb : M.IsBase (range b)) :
    ∃ P : Matrix I α F, Lift P ∧ (∀ i, P.col (b i) = Pi.single i 1) ∧
      ∀ S ⊆ M.E, M.Indep S ↔ LinearIndepOn F P.col S := by
  classical
  obtain ⟨n,A,ht,hq⟩ := hM
  let φ := Int.castRingHom F
  let V := A.map φ
  have hV : Represents V M := (tuReduction _ _ ht M).mp hq
  have hi := (hV _ hb.subset_ground).mp hb.indep
  have hli := (linearIndepOn_range_iff b.injective V.col).mp hi
  let C := A.submatrix id b
  obtain ⟨f,hf⟩ := (independent_iff_square (C.map φ)).mp hli
  let D := C.submatrix f id
  let H := A.submatrix f id
  have hz : φ D.det ≠ 0 := by rw [φ.map_det]; exact hf
  obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff_fintype _).mp ht I f b
  change (s : ℤ) = D.det at hs
  have hu : IsUnit D.det := by
    rw [← hs] at hz ⊢
    cases s <;> first | decide | exact (hz rfl).elim
  have htu : Polyhedra.TotallyUnimodular (D⁻¹ * H) := by
    apply Polyhedra.tu_basis_coordinates _ _ _ hu
    have he : D.fromCols H = A.submatrix f (Sum.elim b id) := by ext i (j | j) <;> rfl
    exact he ▸ ht.submatrix f (Sum.elim b id)
  let P := (D⁻¹ * H).map φ
  have hone : P.submatrix id b = 1 := by
    change ((D⁻¹ * H).submatrix id b).map φ = 1
    have he : (D⁻¹ * H).submatrix id b = D⁻¹ * D := by ext; rfl
    rw [he,nonsing_inv_mul _ hu,Matrix.map_one _ φ.map_zero φ.map_one]
  have hpid (i : I) : P.col (b i) = Pi.single i 1 := by
    ext k
    have hh := congrFun (congrFun hone k) i
    simpa [Pi.single_apply,Matrix.one_apply,eq_comm] using hh
  let T := ((D⁻¹).map φ).mulVecLin.comp (LinearMap.funLeft F F f)
  have hcol : P.col = T ∘ V.col := by
    ext j k
    change ((D⁻¹ * H).map φ) k j = _
    rw [Matrix.map_mul (f := φ)]
    rfl
  have hTI : LinearIndependent F (T ∘ V.col ∘ b) := by
    have he : T ∘ V.col ∘ b = fun i ↦ Pi.single i 1 := funext fun i ↦
      (congrFun hcol (b i)).symm.trans (hpid i)
    rw [he,show (fun i : I ↦ Pi.single i (1 : F)) = (Pi.basisFun F I : I → I → F) from
      funext fun i ↦ (Pi.basisFun_apply F I i).symm]
    exact (Pi.basisFun F I).linearIndependent
  have hd := Submodule.range_ker_disjoint hTI
  refine ⟨P,⟨_,htu,rfl⟩,hpid,fun S hS ↦ (hV S hS).trans ?_⟩
  rw [hcol]
  apply Iff.symm
  apply T.linearIndepOn_iff_of_injOn
  apply LinearMap.injOn_of_disjoint_ker _ hd
  apply span_le.mpr
  -- All ground columns are spanned by the chosen basis.
  rintro _ ⟨e,he,rfl⟩
  change V.col e ∈ span F (range (V.col ∘ b))
  rw [range_comp]
  exact hi.mem_span_iff.mpr (fun h ↦ hb.mem_of_insert_indep
    ((hV _ (insert_subset (hS he) hb.subset_ground)).mpr h))

private def fano : Matrix (Fin 3) (Fin 4) F :=
  !![1,0,1,1; 1,1,0,1; 0,1,1,1]

/-- The full column forces sign compatibility on each pair column, and then
the determinant of the three pair columns has absolute value two. -/
private theorem no_fano : ¬ Lift fano := by
  rintro ⟨A,hA,hpat⟩
  let p : Fin 4 := 0
  let q : Fin 4 := 1
  let s : Fin 4 := 2
  let t : Fin 4 := 3
  have hc (j : Fin 4) := congrArg (fun B : Matrix (Fin 3) (Fin 4) F ↦ B.col j) hpat
  have hp := hc p
  have hq := hc q
  have hs := hc s
  have ht := hc t
  have bit (i j) : ((A i j : ℤ) : F) = 0 ↔ A i j = 0 := by
    obtain ⟨k,hk⟩ := hA.apply i j; rw [← hk]; cases k <;> decide
  have sign (i j) (hh : ((A i j : ℤ) : F) = 1) : A i j = 1 ∨ A i j = -1 := by
    obtain ⟨k,hk⟩ := hA.apply i j; rw [← hk] at hh ⊢; cases k <;> first | decide | exact (zero_ne_one hh).elim
  have zeroP : A 2 p = 0 := (bit ..).mp (congrFun hp 2)
  have zeroQ : A 0 q = 0 := (bit ..).mp (congrFun hq 0)
  have zeroS : A 1 s = 0 := (bit ..).mp (congrFun hs 1)
  have minor2 (i k : Fin 3) (j l : Fin 4) : Polyhedra.Ternary (A i j * A k l - A i l * A k j) := by
    obtain ⟨d,hd⟩ := (isTotallyUnimodular_iff A).mp hA 2 ![i,k] ![j,l]
    rw [det_fin_two] at hd; change (d : ℤ) = A i j * A k l - A i l * A k j at hd
    rw [← hd]; unfold Polyhedra.Ternary; cases d <;> decide
  have compat (a b c d : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
      (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) (hm : Polyhedra.Ternary (a*d-c*b)) : a*d = c*b := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
      rcases hd with rfl|rfl <;> norm_num [Polyhedra.Ternary] at *
  have st (i : Fin 3) : A i t = 1 ∨ A i t = -1 := sign i t (by fin_cases i <;> exact congrFun ht _)
  have sp := sign 0 p (congrFun hp 0); have sq := sign 1 q (congrFun hq 1); have ss := sign 2 s (congrFun hs 2)
  have h1 := compat _ _ _ _ sp (sign 1 p (congrFun hp 1)) (st 0) (st 1) (minor2 0 1 p t)
  have h2 := compat _ _ _ _ sq (sign 2 q (congrFun hq 2)) (st 1) (st 2) (minor2 1 2 q t)
  have h3 := compat _ _ _ _ ss (sign 0 s (congrFun hs 0)) (st 2) (st 0) (minor2 2 0 s t)
  have nz (a : ℤ) (ha : a = 1 ∨ a = -1) : a ≠ 0 := by omega
  have heq : A 0 p * A 1 q * A 2 s = A 0 s * A 1 p * A 2 q := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (nz _ (st 1)) (nz _ (st 2))) (nz _ (st 0)))
    calc _ = (A 0 p * A 1 t) * (A 1 q * A 2 t) * (A 2 s * A 0 t) := by ring
         _ = _ := by rw [h1,h2,h3]; ring
  obtain ⟨d,hd⟩ := (isTotallyUnimodular_iff A).mp hA 3 id ![p,q,s]
  rw [det_fin_three] at hd
  simp only [submatrix_apply,id_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    zeroP,zeroQ,mul_zero,zero_mul,add_zero,sub_zero] at hd
  change (d : ℤ) = A 0 p * A 1 q * A 2 s - A 0 p * A 1 s * A 2 q + A 0 s * A 1 p * A 2 q at hd
  rw [zeroS,mul_zero,zero_mul,sub_zero,← heq] at hd
  have := mul_ne_zero (mul_ne_zero (nz _ sp) (nz _ sq)) (nz _ ss)
  cases d <;> simp at hd <;> omega

private def pivotBit {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) (p : Fin m × Fin n) :
    Matrix (Fin m) (Fin n) F :=
  fun i j ↦ if B p.1 p.2 = 0 ∨ i = p.1 ∨ j = p.2 then B i j else B i j + B i p.2 * B p.1 j

private theorem Lift.pivot {m n : ℕ} {B : Matrix (Fin m) (Fin n) F}
    (h : Lift B) (p : Fin m × Fin n) : Lift (pivotBit B p) := by
  obtain ⟨A,ht,rfl⟩ := h
  by_cases h : (A p.1 p.2 : F) = 0
  · refine ⟨A,ht,?_⟩
    ext i j
    change (A i j : F) = if (A p.1 p.2 : F) = 0 ∨ i = p.1 ∨ j = p.2 then _ else _
    simp [h]
  obtain ⟨u,hu⟩ := ht.apply p.1 p.2
  have hz : |A p.1 p.2| = 1 ∧ (A p.1 p.2 : F) = 1 := by
    rw [← hu] at h ⊢
    cases u <;> first | decide | exact (h rfl).elim
  refine ⟨_,Polyhedra.tu_pivot ht p.1 p.2 hz.1,?_⟩
  ext i j
  change (Polyhedra.pivot A p.1 p.2 i j : F) = if (A p.1 p.2 : F) = 0 ∨ i = p.1 ∨ j = p.2 then (A i j : F) else _
  by_cases hi : i = p.1 <;> by_cases hj : j = p.2 <;>
    simp [Polyhedra.pivot,hi,hj,hz.2,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,Matrix.map_apply]

/-- A list of basis pivots followed by a three-by-four submatrix, possibly
in the transpose. All indices refer to the current display. -/
private inductive Cert (m n : ℕ) where
  | direct (p : List (Fin m × Fin n)) (r : Fin 3 → Fin m) (c : Fin 4 → Fin n)
  | dual (p : List (Fin m × Fin n)) (r : Fin 3 → Fin n) (c : Fin 4 → Fin m)

private def Cert.test {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) : Cert m n → Bool
  | .direct p r c => decide (((p.foldl pivotBit B).submatrix r c) = fano)
  | .dual p r c => decide (((p.foldl pivotBit B).transpose.submatrix r c) = fano)

private theorem Cert.sound {m n : ℕ} {B : Matrix (Fin m) (Fin n) F} (h : Lift B)
    (c : Cert m n) : c.test B = false := by
  have step (p : List (Fin m × Fin n)) (A : Matrix (Fin m) (Fin n) F) (hA : Lift A) :
      Lift (p.foldl pivotBit A) := by
    induction p generalizing A with
    | nil => exact hA
    | cons x xs ih => exact ih _ (hA.pivot x)
  cases c with
  | direct p r c =>
    apply decide_eq_false
    intro he
    exact no_fano (he ▸ (step p B h).sub r c)
  | dual p r c =>
    apply decide_eq_false
    intro he
    exact no_fano (he ▸ (step p B h).transpose.sub r c)

private theorem no_hit {m n : ℕ} {B : Matrix (Fin m) (Fin n) F} (h : Lift B)
    (cs : List (Cert m n)) : cs.any (Cert.test B) = false :=
  List.any_eq_false.mpr (fun c _ ↦ by simp [c.sound h])

section Displays

open scoped Classical

private abbrev units (I : Type) [DecidableEq I] (i : I) : I → F := Pi.single i 1
private noncomputable abbrev cols (B : Matrix I J F) : I ⊕ J → I → F :=
  Sum.elim (units I) B.col
private abbrev basisLabels (l : I ⊕ J ↪ α) : I ↪ α := Function.Embedding.inl.trans l
private abbrev otherLabels (l : I ⊕ J ↪ α) : J ↪ α := Function.Embedding.inr.trans l

private theorem independent_units [Fintype I] [DecidableEq I] :
    LinearIndependent F (units I) := by
  rw [show units I = (Pi.basisFun F I : I → I → F) from funext fun i ↦ (Pi.basisFun_apply F I i).symm]
  exact (Pi.basisFun F I).linearIndependent

private theorem display_base [Fintype I] {B : Matrix I J F} {l : I ⊕ J ↪ α} (h : Displays B l M) :
    M.IsBase (range (basisLabels l)) := by
  let S := range (Sum.inl : I → I ⊕ J)
  have him : l '' S = range (basisLabels l) := by rw [← range_comp]; rfl
  have hi : LinearIndepOn F (cols B) S :=
    (linearIndepOn_range_iff Sum.inl_injective _).mpr independent_units
  have hb := (h.2 S).mpr hi
  rw [← him]
  apply hb.isBase_of_forall_insert
  rintro x ⟨hx,hx'⟩ hxi
  obtain ⟨j,rfl⟩ := h.1 ▸ hx
  have hnot : j ∉ S := fun hj ↦ hx' (mem_image_of_mem _ hj)
  rw [← image_insert_eq] at hxi
  have hli := (h.2 _).mp hxi
  change LinearIndepOn F (cols B) (insert j S) at hli
  have hout := (linearIndepOn_insert hnot).mp hli |>.2
  have htop : span F (cols B '' S) = ⊤ := by
    rw [show cols B '' S = range (units I) from (range_comp ..).symm]
    rw [show units I = (Pi.basisFun F I : I → I → F) from funext fun i ↦ (Pi.basisFun_apply F I i).symm]
    exact (Pi.basisFun F I).span_eq
  exact hout (htop ▸ Submodule.mem_top)

private def exchange (i : I) (j : J) : Set (I ⊕ J) :=
  insert (Sum.inr j) (Sum.inl '' ({i} : Set I)ᶜ)

private theorem exchange_test [Fintype I] (B : Matrix I J F) (i : I) (j : J) :
    LinearIndepOn F (cols B) (exchange i j) ↔ B i j ≠ 0 := by
  rw [exchange,linearIndepOn_insert (by simp)]
  have hi : LinearIndepOn F (cols B) (Sum.inl '' ({i} : Set I)ᶜ) :=
    (independent_units.linearIndepOn _).image_of_comp Sum.inl (cols B)
  rw [and_iff_right hi,image_image]
  change _ ∉ Pi.spanSubset F ({i} : Set I)ᶜ ↔ _
  simp [Pi.mem_spanSubset_iff,cols,Matrix.col]
  rfl

private theorem coordinates_agree [Fintype I] {B : Matrix I J F} {l : I ⊕ J ↪ α}
    (P : Matrix I α F) (hp : ∀ i, P.col (l (.inl i)) = Pi.single i 1)
    (he : ∀ S, LinearIndepOn F (P.col ∘ l) S ↔ LinearIndepOn F (cols B) S) :
    P.submatrix id (otherLabels l) = B := by
  let Q := P.submatrix id (otherLabels l)
  have hv : P.col ∘ l = cols Q := by
    funext x
    cases x with
    | inl i => exact hp i
    | inr j => rfl
  rw [hv] at he
  ext i j
  have hh := (exchange_test Q i j).symm.trans ((he _).trans (exchange_test B i j))
  exact (by decide : ∀ a b : F, (a ≠ 0 ↔ b ≠ 0) → a = b) _ _ hh

private theorem indexed_indep {K : Type} (v : α → I → F) (l : K ↪ α) (S : Set K) :
    LinearIndepOn F v (l '' S) ↔ LinearIndepOn F (v ∘ l) S :=
  ⟨fun h ↦ h.comp_of_image l.injective.injOn, fun h ↦ h.image_of_comp l _⟩

private theorem lift_display [Fintype α] [Fintype I] {B : Matrix I J F} {l : I ⊕ J ↪ α}
    (hM : Regular M) (h : Displays B l M) : Lift B := by
  obtain ⟨P,hP,hpid,hrep⟩ := standardize hM (basisLabels l) (display_base h)
  have he := coordinates_agree P hpid (B := B) (l := l) fun S ↦
    (indexed_indep P.col l S).symm.trans (((hrep _ (h.1 ▸ image_subset_range ..)).symm).trans (h.2 S))
  exact he ▸ hP.sub id (otherLabels l)

private theorem lift_admits [Fintype α] [Fintype I] {B : Matrix I J F}
    (h : AdmitsDisplay {N : Matroid α | Regular N} B) : Lift B := by
  obtain ⟨N,hN,l,hl⟩ := h
  exact lift_display hN hl

/-- Transfer a concrete tableau along a row permutation and a column labelling. -/
private theorem model_display {n r : ℕ} {R : Matroid (Fin n)} {A : Matrix (Fin r) (Fin n) F}
    (hE : R.E = univ) (hA : Represents A R) (label : Fin n ↪ α)
    (q : I ⊕ J ≃ Fin n) (p : I ≃ Fin r) (B : Matrix I J F)
    (hc : ∀ j i, A (p i) (q j) = cols B j i) :
    Displays B (q.toEmbedding.trans label) (R.mapEmbedding label) := by
  have hg : range (q.toEmbedding.trans label) = range label := by
    change range (label ∘ q) = _
    rw [range_comp,q.surjective.range_eq,image_univ]
  refine ⟨by simp [hE], fun S ↦ ?_⟩
  have him : (q.toEmbedding.trans label) '' S = label '' (q '' S) := (image_image label q S).symm
  rw [him,Matroid.mapEmbedding,Matroid.map_image_indep_iff (hE ▸ subset_univ _),hA _ (hE ▸ subset_univ _)]
  have hq := indexed_indep A.col q.toEmbedding S
  let T := LinearMap.funLeft F F p
  have hi : Function.Injective T := fun x y eq ↦ funext fun i ↦
    (p.apply_symm_apply i) ▸ congrFun eq (p.symm i)
  have he : T ∘ A.col ∘ q = cols B := funext fun j ↦ funext (hc j)
  apply hq.trans
  change LinearIndepOn F (A.col ∘ q) S ↔ LinearIndepOn F (cols B) S
  rw [← he,T.linearIndepOn_iff_of_injOn hi.injOn]

private theorem exchange_isBase {l : I ⊕ J ↪ α} (hb : M.IsBase (range (basisLabels l)))
    (i : I) (j : J) : M.IsBase (l '' exchange i j) ↔ M.Indep (l '' exchange i j) := by
  constructor
  · exact fun h ↦ h.indep
  intro h
  let b := basisLabels l
  have hn : l (.inr j) ∉ range b := by
    rintro ⟨k,hk⟩; exact Sum.inl_ne_inr (l.injective hk)
  have he : l '' exchange i j = insert (l (.inr j)) (range b \ {b i}) := by
    rw [exchange,image_insert_eq,image_image]
    change insert _ (b '' ({i} : Set I)ᶜ) = _
    rw [image_compl_eq_range_sdiff_image b.injective,image_singleton]
  rw [he] at h ⊢
  exact hb.exchange_isBase_of_indep hn h

/-- The complementary-basis display of the dual is the transpose. Its entry
test exchanges the same two labels in the two complementary bases. -/
private theorem dual_display [Fintype α] [Fintype I] [Fintype J] {B : Matrix I J F}
    {l : I ⊕ J ↪ α} (h : Displays B l M) (hm : Regular M) :
    Displays B.transpose ((Equiv.sumComm J I).toEmbedding.trans l) M.dual := by
  let σ := Equiv.sumComm J I
  let k := σ.toEmbedding.trans l
  have hE : M.dual.E = range k := by
    change M.E = range (l ∘ σ); rw [range_comp,σ.surjective.range_eq,image_univ,h.1]
  have him (S : Set (J ⊕ I)) : k '' S = l '' (σ '' S) := (image_image l σ S).symm
  have hcompl : M.E \ range (basisLabels l) = range (basisLabels k) := by
    have hleft : range (basisLabels l) = l '' range (Sum.inl : I → I ⊕ J) :=
      range_comp l Sum.inl
    have hright : range (basisLabels k) = l '' range (Sum.inr : J → I ⊕ J) :=
      range_comp l Sum.inr
    rw [h.1,hleft,hright,← image_compl_eq_range_sdiff_image l.injective]
    congr 1; ext (i | j) <;> simp
  have hb := display_base h
  have hbd := hcompl ▸ hb.compl_isBase_dual
  obtain ⟨P,_,hpid,hrep⟩ := standardize (regular_dual hm) (basisLabels k) hbd
  let Q := P.submatrix id (otherLabels k)
  have hv : P.col ∘ k = cols Q := by
    funext x; cases x with
    | inl i => exact hpid i
    | inr j => rfl
  have hQ : Displays Q k M.dual := ⟨hE,fun S ↦ by
    rw [hrep _ (hE ▸ image_subset_range ..),indexed_indep P.col k,hv]⟩
  suffices he : Q = B.transpose by rwa [← he]
  ext j i
  have hc : M.E \ (k '' exchange j i) = l '' exchange i j := by
    rw [him,h.1,← image_compl_eq_range_sdiff_image l.injective]
    congr 1
    ext (x | y) <;> simp [exchange,σ]
  have htests := calc
    Q j i ≠ 0 ↔ M.dual.Indep (k '' exchange j i) :=
      (exchange_test Q j i).symm.trans (hQ.2 _).symm
    _ ↔ M.dual.IsBase (k '' exchange j i) := (exchange_isBase hbd j i).symm
    _ ↔ M.IsBase (l '' exchange i j) := by
      rw [Matroid.dual_isBase_iff (show k '' exchange j i ⊆ M.E from hE ▸ image_subset_range ..),hc]
    _ ↔ B i j ≠ 0 := (exchange_isBase hb i j).trans ((h.2 _).trans (exchange_test B i j))
  exact (by decide : ∀ a b : F, (a ≠ 0 ↔ b ≠ 0) → a = b) _ _ htests

end Displays

section Relabel

open scoped Classical

private theorem regular_map {β : Type} (l : α ↪ β) (f : β → α) (hf : Function.LeftInverse f l)
    (hm : Regular M) : Regular (M.mapEmbedding l) := by
  obtain ⟨r,A,htu,hA⟩ := hm
  refine ⟨r,A.submatrix id f,htu.submatrix _ _,?_⟩
  intro S hS
  obtain ⟨T,hT,rfl⟩ := subset_image_iff.mp hS
  rw [Matroid.mapEmbedding,Matroid.map_image_indep_iff hT,hA T hT]
  let P := (A.submatrix id f).map (fun z ↦ (z : ℚ))
  have h : P.col ∘ l = (A.map (fun z ↦ (z : ℚ))).col := by
    funext x i; change ((A i (f (l x)) : ℤ) : ℚ) = _; rw [hf x]; rfl
  change _ ↔ LinearIndepOn ℚ P.col (l '' T)
  rw [← h]
  exact ⟨fun hi ↦ hi.image_of_comp l P.col,fun hi ↦ hi.comp_of_image l.injective.injOn⟩

private theorem regular_closed (α : Type) [Fintype α] :
    ClosedBinaryClass {N : Matroid α | Regular N} := fun _ h ↦
  ⟨regular_binary h,fun _ hm ↦ regular_minor h hm, fun σ ↦ regular_map σ.toEmbedding σ.symm σ.left_inv h⟩

private theorem conn_map {β : Type} (l : α ↪ β) {k : ℕ} :
    KConnected k (M.mapEmbedding l) ↔ KConnected k M := by
  have hr {S : Set α} (hS : S ⊆ M.E) : rank (M.mapEmbedding l) (l '' S) = rank M S :=
    congrArg ENat.toNat (M.eRk_map l.injective.injOn hS)
  have hs {S : Set α} (hS : S ⊆ M.E) (j : ℕ) :
      IsSeparation j (M.mapEmbedding l) (l '' S) ↔ IsSeparation j M S := by
    simp only [IsSeparation,connectivity,Matroid.mapEmbedding_ground_eq,← image_sdiff l.injective,
      hr hS,hr sdiff_subset,hr Subset.rfl,l.injective.injOn.ncard_image,hS,image_mono (f := l) hS,true_and]
  constructor
  · exact fun h j hj S hsep ↦ h j hj _ ((hs hsep.1 j).mpr hsep)
  intro h j hj S hsep
  obtain ⟨T,hT,rfl⟩ := subset_image_iff.mp hsep.1
  exact h j hj T ((hs hT j).mp hsep)

private theorem conn_dual [Fintype α] : KConnected 3 M.dual ↔ KConnected 3 M := by
  have h (j : ℕ) (S : Set α) : IsSeparation j M.dual S ↔ IsSeparation j M S := by
    unfold IsSeparation
    simp only [Matroid.dual_ground,and_congr_right_iff]
    intro hs _ _
    rw [connectivity_dual M hs]
  simp only [KConnected,h]

private theorem small_indep [Fintype α] (hc : KConnected 3 M) (hn : 4 ≤ M.E.ncard)
    {S : Set α} (hS : S ⊆ M.E) (hs : S.ncard ≤ 2) : M.Indep S := by
  have hcard := ncard_sdiff_add_ncard_of_subset hS
  have hl : S.ncard ≤ connectivity M S := le_of_not_gt
    (fun h ↦ hc S.ncard (by omega) S ⟨hS,le_rfl,by omega,h⟩)
  have hu := rank_mono M (sdiff_subset (s := M.E) (t := S))
  have := rank_ground_le M hS
  have hk : rank M S ≤ S.ncard := by
    rw [← Nat.cast_le (α := ℕ∞),cast_rank,S.toFinite.cast_ncard_eq]
    exact M.eRk_le_encard S
  unfold connectivity at hl
  exact indep_iff_rank.mpr (by omega)

end Relabel

/-! ## Certificates for the exceptional displays

In each certificate the first list gives the pivots, then the two tuples select
the rows and columns in the order of the Fano block. The fresh index comes last.
-/

private def tenTests : List (Cert 5 6) :=
  [.direct [(0,4)] ![1,2,4] ![2,3,5,1],
   .direct [] ![0,1,2] ![0,2,5,1],
   .direct [] ![0,1,3] ![1,2,4,5],
   .direct [] ![2,3,4] ![2,4,5,3],
   .direct [(1,0)] ![2,3,4] ![5,4,1,3],
   .direct [(0,0)] ![2,3,4] ![2,5,1,3],
   .direct [(0,0)] ![1,2,3] ![5,3,4,2],
   .direct [] ![1,2,3] ![1,3,5,2],
   .direct [(0,1)] ![1,3,4] ![2,3,5,4]]

private def colTests : List (Cert 6 7) :=
  [.direct [(0,2)] ![1,2,4] ![1,4,3,6],
   .direct [] ![0,2,4] ![0,4,2,6],
   .direct [(0,2)] ![2,3,4] ![1,6,4,0],
   .direct [(1,1)] ![2,4,5] ![4,2,6,3],
   .direct [(1,1)] ![0,3,4] ![0,3,2,6],
   .direct [(0,0)] ![2,4,5] ![4,3,6,2],
   .dual [] ![0,1,6] ![2,1,0,3],
   .direct [(0,2)] ![2,3,5] ![1,5,6,0],
   .direct [(1,3)] ![2,3,5] ![0,5,6,1],
   .direct [(1,3)] ![2,3,4] ![0,6,4,1],
   .direct [(0,0)] ![3,4,5] ![6,3,5,2],
   .direct [(1,1)] ![3,4,5] ![6,2,5,3]]

private def rowTests : List (Cert 6 7) :=
  [.direct [(1,1)] ![0,3,4] ![3,4,6,2],
   .direct [(0,0)] ![1,2,4] ![3,4,6,2],
   .direct [(0,3)] ![1,2,5] ![6,5,3,0],
   .direct [(1,1)] ![2,3,5] ![4,3,6,5],
   .direct [(0,0)] ![2,3,4] ![5,6,2,4],
   .direct [(0,0)] ![1,2,5] ![2,5,6,3],
   .direct [(1,1)] ![0,3,5] ![2,5,6,3],
   .direct [(1,1)] ![2,3,4] ![5,2,6,4],
   .dual [(0,0)] ![3,5,6] ![5,3,0,2],
   .direct [(0,2)] ![1,2,4] ![6,4,2,0],
   .direct [(0,0)] ![2,3,5] ![4,6,3,5],
   .dual [(0,0)] ![2,4,6] ![4,3,0,2],
   .dual [] ![2,3,6] ![1,5,4,0],
   .dual [] ![2,3,6] ![0,5,4,1]]

private def mixTests : List (Cert 7 7) :=
  [.direct [(0,2)] ![2,4,6] ![4,2,1,0],
   .direct [(0,0)] ![2,4,6] ![4,3,0,2],
   .direct [(1,1)] ![2,4,6] ![4,2,0,3]]

private def mix2Tests : List (Cert 7 7) :=
  [.dual [] ![0,1,6] ![3,1,0,6],
   .dual [] ![2,3,6] ![5,1,0,6],
   .dual [(0,0)] ![2,4,6] ![4,6,3,2],
   .dual [(0,0)] ![2,5,6] ![5,6,2,3]]

private def tenBlock : Matrix (Fin 5) (Fin 5) F :=
  r10Block.map (fun z ↦ (z : F))

/-- Basis order 2,3 | 0,1,4,5 and nonbasis order 6,7,10,11 | 8,9. -/
private def twelveBlock : Matrix (Fin 6) (Fin 6) F :=
  !![1,0,1,0,0,0; 0,1,0,1,0,0; 1,1,0,0,1,0;
     1,1,0,0,0,1; 0,0,1,1,1,0; 0,0,1,1,0,1]

private def appendCol {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) (v : Fin m → F) :
    Matrix (Fin m) (Fin (n+1)) F := fun i ↦ Fin.lastCases (v i) (B i)

private def border (u v : Fin 6 → F) (a : F) : Matrix (Fin 7) (Fin 7) F :=
  Fin.lastCases (Fin.lastCases a u) (appendCol twelveBlock v)

private def equalPairs (e : Fin 4 → F) : Prop := e 0 = e 1 ∧ e 2 = e 3
private instance (e : Fin 4 → F) : Decidable (equalPairs e) :=
  inferInstanceAs (Decidable (e 0 = e 1 ∧ e 2 = e 3))

private def row6 (e : Fin 4 → F) (f : Fin 2 → F) : Fin 6 → F :=
  fun j ↦ Fin.addCases e f j
private def col6 (g : Fin 2 → F) (h : Fin 4 → F) : Fin 6 → F :=
  fun i ↦ Fin.addCases g h i
private def topRows : Matrix (Fin 2) (Fin 4) F := !![1,0,1,0; 0,1,0,1]
private def middle : Matrix (Fin 4) (Fin 4) F := !![1,1,0,0; 1,1,0,0; 0,0,1,1; 0,0,1,1]
private def bottomCols : Matrix (Fin 4) (Fin 2) F := !![1,0; 0,1; 1,0; 0,1]

private def bits {n : ℕ} (m : Fin (2^n)) (i : Fin n) : F :=
  bif m.val.testBit i then 1 else 0

private theorem encode {n : ℕ} (v : Fin n → F) : ∃ m : Fin (2^n), v = bits m := by
  induction n with
  | zero => exact ⟨0,funext fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih (v ∘ Fin.succ)
    let b := decide (v 0 = 1)
    refine ⟨⟨Nat.bit b m,?_⟩,?_⟩
    · rw [Nat.bit_val,pow_succ]
      have := m.isLt
      cases b <;> simp <;> omega
    · funext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · change v 0 = bif (Nat.bit b m.val).testBit 0 then 1 else 0
        rw [Nat.testBit_bit_zero]
        exact (by decide : ∀ x : F, x = bif decide (x = 1) then 1 else 0) (v 0)
      · change v i.succ = bif (Nat.bit b m.val).testBit (i.val+1) then 1 else 0
        rw [Nat.testBit_bit_succ]; exact congrFun hm i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem ten_cases (v : Fin 5 → F)
    (ht : Lift (appendCol tenBlock v)) :
    v = 0 ∨ (∃ i : Fin 5, v = Pi.single i 1) ∨ ∃ j : Fin 5, v = tenBlock.col j := by
  have checked : ∀ (mv : Fin (2^5)),
      let v := bits (n := 5) mv
      (v = 0 ∨ (∃ i : Fin 5, v = Pi.single i 1) ∨ ∃ j : Fin 5, v = tenBlock.col j) ∨ tenTests.any (Cert.test (appendCol tenBlock v)) = true := by decide
  obtain ⟨mv,rfl⟩ := encode v
  exact (checked mv).resolve_right (by rw [no_hit ht]; decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem col_cases (g : Fin 2 → F) (h : Fin 4 → F)
    (ht : Lift (appendCol twelveBlock (col6 g h))) :
    g = 0 ∨ (∃ i : Fin 2, g = Pi.single i 1 ∧ h = 0) ∨ (∃ j : Fin 4, g = topRows.col j ∧ h = middle.col j) ∨ (g = ![1,1] ∧ h = 0) := by
  have checked : ∀ (mg : Fin (2^2)) (mh : Fin (2^4)),
      let g := bits (n := 2) mg
      let h := bits (n := 4) mh
      (g = 0 ∨ (∃ i : Fin 2, g = Pi.single i 1 ∧ h = 0) ∨ (∃ j : Fin 4, g = topRows.col j ∧ h = middle.col j) ∨ (g = ![1,1] ∧ h = 0)) ∨ colTests.any (Cert.test (appendCol twelveBlock (col6 g h))) = true := by decide
  obtain ⟨mg,rfl⟩ := encode g
  obtain ⟨mh,rfl⟩ := encode h
  exact (checked mg mh).resolve_right (by rw [no_hit ht]; decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem row_cases (e : Fin 4 → F) (f : Fin 2 → F)
    (ht : Lift (appendCol twelveBlock.transpose (row6 e f))) :
    equalPairs e ∨ f = 0 := by
  have checked : ∀ (me : Fin (2^4)) (mf : Fin (2^2)),
      let e := bits (n := 4) me
      let f := bits (n := 2) mf
      (equalPairs e ∨ f = 0) ∨ rowTests.any (Cert.test (appendCol twelveBlock.transpose (row6 e f))) = true := by decide
  obtain ⟨me,rfl⟩ := encode e
  obtain ⟨mf,rfl⟩ := encode f
  exact (checked me mf).resolve_right (by rw [no_hit ht]; decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem mixed_one_cases (e : Fin 4 → F) (h : Fin 4 → F)
    (ht : Lift (border (row6 e 0) (col6 0 h) 1)) :
    equalPairs e ∨ h = 0 ∨ (∃ i : Fin 2, e = topRows.row i) ∨ ∃ j : Fin 4, e = Pi.single j 1 := by
  have checked : ∀ (me : Fin (2^4)) (mh : Fin (2^4)),
      let e := bits (n := 4) me
      let h := bits (n := 4) mh
      (equalPairs e ∨ h = 0 ∨ (∃ i : Fin 2, e = topRows.row i) ∨ ∃ j : Fin 4, e = Pi.single j 1) ∨ mixTests.any (Cert.test (border (row6 e 0) (col6 0 h) 1)) = true := by decide
  obtain ⟨me,rfl⟩ := encode e
  obtain ⟨mh,rfl⟩ := encode h
  exact (checked me mh).resolve_right (by rw [no_hit ht]; decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem mixed_two_cases (e : Fin 4 → F) (f : Fin 2 → F)
    (ht : Lift (border (row6 e f) (col6 ![1,1] 0) 1)) :
    ¬ equalPairs e ∨ (e = 0 ∧ f = 0) := by
  have checked : ∀ (me : Fin (2^4)) (mf : Fin (2^2)),
      let e := bits (n := 4) me
      let f := bits (n := 2) mf
      (¬ equalPairs e ∨ (e = 0 ∧ f = 0)) ∨ mix2Tests.any (Cert.test (border (row6 e f) (col6 ![1,1] 0) 1)) = true := by decide
  obtain ⟨me,rfl⟩ := encode e
  obtain ⟨mf,rfl⟩ := encode f
  exact (checked me mf).resolve_right (by rw [no_hit ht]; decide)

section TwelveTests

private abbrev RI := Fin 2 ⊕ Fin 4
private abbrev CI := Fin 4 ⊕ Fin 2
private abbrev ri : Fin 6 → RI := fun i ↦ (@finSumFinEquiv 2 4).symm i
private abbrev ci : Fin 6 → CI := fun j ↦ (@finSumFinEquiv 4 2).symm j
private abbrev splitBlock := fromBlocks topRows 0 middle bottomCols
private def fresh {n : ℕ} {K : Type} (f : Fin n → K) : Fin (n+1) → K ⊕ Unit :=
  Fin.lastCases (.inr ()) (Sum.inl ∘ f)

private theorem identifyCol (g : Fin 2 → F) (h : Fin 4 → F) :
    (fromCols splitBlock (replicateCol Unit (Sum.elim g h))).submatrix ri (fresh ci) =
      appendCol twelveBlock (col6 g h) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem identifyRow (e : Fin 4 → F) (f : Fin 2 → F) :
    (fromRows splitBlock (replicateRow Unit (Sum.elim e f))).transpose.submatrix ci (fresh ri) =
      appendCol twelveBlock.transpose (row6 e f) := by
  ext j i; fin_cases i <;> fin_cases j <;> rfl

private theorem identifyBorder (e : Fin 4 → F) (f g : Fin 2 → F) (h : Fin 4 → F) (a : F) :
    (fromBlocks splitBlock (replicateCol Unit (Sum.elim g h)) (replicateRow Unit (Sum.elim e f))
      (fun _ : Unit ↦ fun _ : Unit ↦ a)).submatrix (fresh ri) (fresh ci) =
        border (row6 e f) (col6 g h) a := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem border_col {u v : Fin 6 → F} {a : F} (ht : Lift (border u v a)) :
    Lift (appendCol twelveBlock v) := by
  have he : (border u v a).submatrix Fin.castSucc id = appendCol twelveBlock v := by
    ext i j; fin_cases i <;> rfl
  exact he ▸ ht.sub Fin.castSucc id

private theorem equalPairs_iff (e : Fin 4 → F) :
    equalPairs e ↔ e ∈ span F (range middle.row) := by
  constructor
  · intro h
    have he := (by decide : ∀ x : Fin 4 → F, equalPairs x →
      x = x 0 • middle.row 0 + x 2 • middle.row 2) e h
    rw [he]
    exact add_mem (smul_mem _ _ (subset_span (mem_range_self 0)))
      (smul_mem _ _ (subset_span (mem_range_self 2)))
  · intro h
    induction h using span_induction with
    | mem v hv => obtain ⟨i,rfl⟩ := hv; exact (by decide : ∀ i, equalPairs (middle.row i)) i
    | zero => exact ⟨rfl,rfl⟩
    | add a b _ _ ha hb => exact ⟨congrArg₂ (· + ·) ha.1 hb.1,congrArg₂ (· + ·) ha.2 hb.2⟩
    | smul r a _ ha => exact ⟨congrArg (r • ·) ha.1, congrArg (r • ·) ha.2⟩

private theorem zero_augmented {e : Fin 4 → F} (he : equalPairs e) :
    Sum.elim e (fun _ : Unit ↦ (0 : F)) ∈
      span F (range (fromCols middle (replicateCol Unit (0 : Fin 4 → F))).row) := by
  let A := fromCols middle (replicateCol Unit (0 : Fin 4 → F))
  have heq : Sum.elim e (fun _ : Unit ↦ (0 : F)) = e 0 • A.row 0 + e 2 • A.row 2 := by
    exact (by decide : ∀ x : Fin 4 → F, equalPairs x →
      Sum.elim x (fun _ : Unit ↦ (0 : F)) = x 0 • A.row 0 + x 2 • A.row 2) e he
  rw [heq]
  exact add_mem (smul_mem _ _ (subset_span (mem_range_self 0)))
    (smul_mem _ _ (subset_span (mem_range_self 2)))

/-- In mixed case two the column test leaves only the column with top entries
`[1,1]` and zero bottom entries once the forbidden parallels are removed. -/
private theorem all_exclusions (α : Type) [Fintype α] :
    ExcludesObstructions {N : Matroid α | Regular N} topRows middle bottomCols := by
  constructor
  · intro e f he hf ha
    have hh := (lift_admits ha).transpose.sub ci (fresh ri)
    rw [identifyRow] at hh
    exact (row_cases e f hh).elim (fun h ↦ he ((equalPairs_iff e).mp h)) hf
  constructor
  · intro g h hg hh ha
    have ht := (lift_admits ha).sub ri (fresh ci)
    rw [identifyCol] at ht
    rcases col_cases g h ht with h0 | ⟨i,_,rfl⟩ | ⟨j,_,rfl⟩ | ⟨_,rfl⟩
    · exact hg h0
    · exact hh (zero_mem _)
    · exact hh (subset_span (mem_range_self j))
    · exact hh (zero_mem _)
  intro e f g h a hm ha
  have ht := (lift_admits ha).sub (fresh ri) (fresh ci)
  rw [identifyBorder] at ht
  rcases hm with ⟨he,rfl,rfl,hh,rfl,hrow,hunit⟩ | ⟨hg,_,he,hef,ha',hcol,hunit⟩
  · rcases mixed_one_cases e h ht with hp | hn | ⟨i,hi⟩ | ⟨j,hj⟩
    · exact he ((equalPairs_iff e).mp hp)
    · exact hh hn
    · exact hrow i hi
    · apply hunit j ((by decide : ∀ j, topRows.col j ≠ 0) j)
      rw [hj]; ext k; by_cases hk : k = j <;> simp [hk]
  · rcases col_cases g h (border_col ht) with hz | ⟨i,rfl,rfl⟩ | ⟨j,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hg hz
    · apply hunit i (fun hh ↦ (by decide : ∀ k, ¬ equalPairs (topRows.row k)) i
        ((equalPairs_iff _).mpr hh))
      ext (k | k) <;> simp [Pi.single_apply]
    · have hex := (by decide : ∀ j, ∃ k, k ≠ j ∧ middle.col k = middle.col j) j
      obtain ⟨k,hk,heq⟩ := hex
      exact hcol j (subset_span ⟨k,hk,heq⟩) rfl
    · have hpair := (equalPairs_iff e).mpr he
      have hone : a = 1 := by
        rcases (by decide : ∀ x : F, x = 0 ∨ x = 1) a with rfl | h
        · exact (ha' (zero_augmented hpair)).elim
        · exact h
      subst a
      rcases mixed_two_cases e f ht with hn | ⟨hz,hf⟩
      · exact hn hpair
      · exact hef hf hz

end TwelveTests

section Twelve

private def rp : Fin 6 ≃ Fin 6 where
  toFun := ![2,3,0,1,4,5]
  invFun := ![2,3,0,1,4,5]
  left_inv := by decide
  right_inv := by decide
private def cp : Fin 6 ≃ Fin 6 where
  toFun := ![0,1,4,5,2,3]
  invFun := ![0,1,4,5,2,3]
  left_inv := by decide
  right_inv := by decide
private abbrev permRows : RI ≃ Fin 6 := finSumFinEquiv.trans rp
private abbrev permCols : CI ≃ Fin 6 := finSumFinEquiv.trans cp
private abbrev perm12 : RI ⊕ CI ≃ Fin 12 := (permRows.sumCongr permCols).trans finSumFinEquiv

private theorem twelve_display {R : Matroid (Fin 12)} (hR : IsR12 R) (label : Fin 12 ↪ α) :
    Displays splitBlock (perm12.toEmbedding.trans label) (R.mapEmbedding label) := by
  apply model_display hR.1 hR.2 label perm12 permRows
  rintro (j | j)
  · intro i
    have hid := (by decide : ∀ i j : RI, tableau r12Block (permRows i) (perm12 (.inl j)) =
      if i = j then 1 else 0) i j
    by_cases he : i = j <;> simpa [cols,units,Pi.single_apply,he] using hid
  · decide +revert

private theorem first_shore (label : Fin 12 ↪ α) :
    firstShore (perm12.toEmbedding.trans label) = label '' b12 := by
  let l := perm12.toEmbedding
  have hs : firstShore l = b12 := by
    ext i
    change ((∃ j : Fin 2, perm12 (.inl (.inl j)) = i) ∨
      (∃ j : Fin 4, perm12 (.inr (.inl j)) = i)) ↔ i ∉ a12
    simp only [a12,mem_insert_iff,mem_singleton_iff]
    decide +revert
  rw [← hs,firstShore,firstShore,image_union,← range_comp,← range_comp]
  rfl

private theorem middle_rank_le : middle.rank ≤ 2 := by
  let L : Matrix (Fin 4) (Fin 2) F := !![1,0;1,0;0,1;0,1]
  let R : Matrix (Fin 2) (Fin 4) F := !![1,1,0,0;0,0,1,1]
  have h : middle = L * R := by decide
  rw [h]
  exact (rank_mul_le_left _ _).trans (by simpa using L.rank_le_card_width)

private theorem six_a : a12.ncard = 6 := by
  have he : a12 = (({0,1,4,5,8,9} : Finset (Fin 12)) : Set (Fin 12)) := by ext; simp [a12]
  rw [he,ncard_coe_finset]; decide
private theorem six_b : b12.ncard = 6 := by
  have h := ncard_add_ncard_compl a12
  rw [six_a,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  change a12ᶜ.ncard = 6
  omega

/-- Apply the obstruction criterion with first shore `b12`, then take the
complement. Six prescribed minor labels survive on each side. -/
theorem r12_induced : R12InducedSeparation := by
  intro α _ M R l hr hc hR hm
  let N := R.mapEmbedding l
  let L := perm12.toEmbedding.trans l
  have hd := twelve_display hR l
  have hE : N.E = l '' univ := by simp [N,hR.1]
  have hb : l '' b12 ⊆ N.E := hE ▸ image_mono (subset_univ _)
  have hcompl : N.E \ l '' b12 = l '' a12 := by
    rw [hE,← image_sdiff l.injective]
    simp [b12]
  have hconn := (conn_map l).mpr ((exceptionalModels.2.2.2 R hR).2.2)
  have hbc : (l '' b12).ncard = 6 := l.injective.injOn.ncard_image.trans six_b
  have hac : (l '' a12).ncard = 6 := l.injective.injOn.ncard_image.trans six_a
  have hcut := connectivity_firstShore topRows middle bottomCols L hd
  rw [first_shore] at hcut
  have hupper : connectivity N (l '' b12) ≤ 2 := hcut.trans_le middle_rank_le
  have hlower : 2 ≤ connectivity N (l '' b12) := le_of_not_gt fun hn ↦
    hconn 2 (by decide) _ ⟨hb,by omega,by rw [hcompl,hac]; decide,hn⟩
  have hsep : IsExactSeparation 3 N (firstShore L) := by
    rw [first_shore]
    exact ⟨⟨hb,by omega,by rw [hcompl,hac]; decide,by omega⟩,by omega⟩
  obtain ⟨T,hT,htr⟩ := (Splitter.main.2 α _ (regular_closed α)).2.1 2 4 4 2
    topRows middle bottomCols (all_exclusions α) M hr N hm L hd hsep
  rw [first_shore] at htr
  have him : (M.E \ T) ∩ N.E = l '' a12 := by
    rw [← hcompl,← htr]
    ext x
    have hx : x ∈ N.E → x ∈ M.E := fun h ↦ hm.subset h
    simp only [mem_sdiff,mem_inter_iff]
    tauto
  have hs : M.E \ (M.E \ T) = T := sdiff_sdiff_cancel_left hT.1.1
  have hbs : l '' b12 ⊆ T := htr ▸ inter_subset_left
  have has : l '' a12 ⊆ M.E \ T := him ▸ inter_subset_left
  have hb4 : 4 ≤ T.ncard := (show 4 ≤ (l '' b12).ncard by omega).trans (ncard_le_ncard hbs)
  have ha4 : 4 ≤ (M.E \ T).ncard := (show 4 ≤ (l '' a12).ncard by omega).trans (ncard_le_ncard has)
  have hc' := (connectivityLaws M T hT.1.1).1
  refine ⟨M.E \ T,⟨⟨sdiff_subset,by omega,by rw [hs]; omega,by rw [hc']; exact hT.1.2.2.2⟩,
    by rw [hc']; exact hT.2⟩,ha4,by rwa [hs],him⟩

end Twelve

section Ten

private theorem ten_display {R : Matroid (Fin 10)} (hR : IsR10 R) (label : Fin 10 ↪ α) :
    Displays tenBlock (finSumFinEquiv.toEmbedding.trans label) (R.mapEmbedding label) := by
  apply model_display hR.1 hR.2 label (@finSumFinEquiv 5 5) (Equiv.refl (Fin 5)) tenBlock
  rintro (j | j)
  · intro i
    have hid := (by decide : ∀ i j : Fin 5,
      ((tableau r10Block i ((@finSumFinEquiv 5 5) (.inl j)) : ℤ) : F) = if i = j then 1 else 0) i j
    by_cases he : i = j <;> simpa [cols,units,Pi.single_apply,he,Matrix.map_apply] using hid
  · decide +revert

private theorem r10_delete [Fintype α] {H : Matroid α} (hH : Regular H)
    (l : Fin 5 ⊕ Fin 5 ↪ α) {x : α} (hx : x ∈ H.E)
    (h : Displays tenBlock l (H.delete {x})) : ¬ KConnected 3 H := by
  intro hc
  have hold (j : Fin 5 ⊕ Fin 5) : l j ∈ H.E \ {x} := by
    change l j ∈ (H.delete {x}).E; rw [h.1]; exact mem_range_self j
  have hsize : 4 ≤ H.E.ncard := by
    have hr : range l ⊆ H.E := by rintro _ ⟨j,rfl⟩; exact (hold j).1
    have hn : (range l).ncard = 10 := by simp [ncard_range_of_injective l.injective,Nat.card_eq_fintype_card]
    have := ncard_le_ncard hr
    omega
  have hco : H.Coindep {x} := small_indep (conn_dual.mpr hc) hsize
    (singleton_subset_iff.mpr hx) (by simp)
  have hb := (hco.delete_isBase_iff.mp (display_base h)).1
  obtain ⟨P,ht,hpid,hrep⟩ := standardize hH (basisLabels l) hb
  have he := coordinates_agree (B := tenBlock) (l := l) P (fun i ↦ (hpid i).trans (by
    ext k; by_cases hh : k = i <;> simp [hh])) (fun S ↦ by
    have hS : l '' S ⊆ H.E := by rintro _ ⟨j,_,rfl⟩; exact (hold j).1
    have hd : Disjoint (l '' S) {x} := disjoint_left.mpr (by rintro _ ⟨j,_,rfl⟩; exact (hold j).2)
    rw [← indexed_indep,← hrep _ hS,← h.2 S,Matroid.delete_indep_iff,and_iff_left hd])
  let pick : Fin 6 → α := Fin.lastCases x (otherLabels l)
  have hb' : P.submatrix id pick = appendCol tenBlock (P.col x) := by
    ext i j
    induction j using Fin.lastCases with
    | last => rfl
    | cast j =>
      simpa only [submatrix_apply,id_eq,pick,appendCol,Fin.lastCases_castSucc] using congrFun (congrFun he i) j
  have hne : P.col x ≠ 0 := ((hrep _ (singleton_subset_iff.mpr hx)).mp
    (small_indep hc hsize (singleton_subset_iff.mpr hx) (by simp))).ne_zero (mem_singleton x)
  have hdiff (j : Fin 5 ⊕ Fin 5) : P.col x ≠ P.col (l j) := by
    let S : Set α := {x,l j}
    have hs : S ⊆ H.E := insert_subset hx (singleton_subset_iff.mpr (hold j).1)
    have hi := (hrep S hs).mp (small_indep hc hsize hs (by rw [show S.ncard = 2 from ncard_pair (fun he ↦ (hold j).2 he.symm)]))
    intro eq
    exact (hold j).2 (hi.injOn (mem_insert x _) (mem_insert_of_mem x (mem_singleton _)) eq).symm
  rcases ten_cases _ (hb' ▸ ht.sub id pick) with hn | ⟨i,hi⟩ | ⟨j,hj⟩
  · exact hne hn
  · exact hdiff (.inl i) (hi.trans (hpid i).symm)
  · exact hdiff (.inr j) (hj.trans (congrArg (fun A : Matrix (Fin 5) (Fin 5) F ↦ A.col j) he).symm)

private theorem ten_not_wheel [Fintype α] {R : Matroid (Fin 10)} (hR : IsR10 R)
    (l : Fin 10 ↪ α) : ¬ IsWheel (R.mapEmbedding l) := by
  rintro ⟨r,_,W,g,hW,heq⟩
  have hn := congrArg (fun N : Matroid α ↦ N.E.ncard) heq
  simp only [Matroid.mapEmbedding_ground_eq,g.injective.injOn.ncard_image,l.injective.injOn.ncard_image,
    hR.1,hW.1,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at hn
  obtain rfl : r = 5 := by omega
  have hm := exceptionalModels.2.2.1 R hR
  let T : Set (Fin 10) := {0,1,5}
  have hcT : T.ncard = 3 := ncard_eq_three.mpr ⟨0,1,5,by decide,by decide,by decide,rfl⟩
  have hi : ∀ U ⊆ R.E, U.ncard ≤ 3 → R.Indep U := by
    intro U hU hcard
    by_contra hni
    obtain ⟨C,hCU,hC⟩ := ((Matroid.not_indep_iff hU).mp hni).exists_isCircuit_subset
    have hc := (ncard_le_ncard hCU).trans hcard
    have hnt := hm.2.2.2.1 C hC
    exact hC.dep.not_indep (small_indep hm.2.2.1 (by simp [hR.1]) hC.subset_ground (by omega))
  have hWE : g '' T ⊆ (R.mapEmbedding l).E := by
    rw [← heq,Matroid.mapEmbedding_ground_eq,hW.1]; exact image_mono (subset_univ _)
  obtain ⟨U,hU,hh⟩ := subset_image_iff.mp hWE
  have hnU : U.ncard = 3 := by
    rw [← l.injective.injOn.ncard_image (s := U),hh,g.injective.injOn.ncard_image,hcT]
  have hT : W.Indep T := by
    have h1 : (R.mapEmbedding l).Indep (l '' U) := (Matroid.map_image_indep_iff hU).mpr (hi U hU hnU.le)
    rw [hh,← heq] at h1
    exact (Matroid.map_image_indep_iff (hW.1 ▸ subset_univ _)).mp h1
  have hli := (hW.2 T (hW.1 ▸ subset_univ _)).mp hT
  apply (indep_iff_no_zero_sum.mp hli T Subset.rfl (by simp [T]))
  simp only [colSum,T,toFinset_insert,toFinset_singleton,Finset.sum_insert (show
    (0 : Fin 10) ∉ ({1,5} : Finset (Fin 10)) by simp),Finset.sum_insert (show
    (1 : Fin 10) ∉ ({5} : Finset (Fin 10)) by simp),Finset.sum_singleton]
  decide

/-- Self-duality of the standard block gives the coextension test. The
triangle-free R10 is a nonwheel, so the local test implies the splitter claim. -/
theorem r10_splitter : R10Splitter := by
  intro α _ R l hR
  let N := R.mapEmbedding l
  have hr := (exceptionalModels.2.2.1 R hR).1
  have hN : Regular N := regular_map l (Function.invFun l) (Function.leftInverse_invFun l.injective) hr
  have hd := ten_display hR l
  have hstep (H : Matroid α) (hH : Regular H) (hs : SingleStep N H) : ¬ KConnected 3 H := by
    obtain ⟨x,hx,he | he⟩ := hs
    · exact r10_delete hH _ hx (by rw [he]; exact hd)
    have hdu := dual_display hd hN
    have hsym : tenBlock.transpose = tenBlock := by decide
    rw [hsym] at hdu
    have hdel : H.dual.delete {x} = N.dual := by rw [← he,Matroid.dual_contract]
    exact fun hc ↦ r10_delete (regular_dual hH) _ hx (by rw [hdel]; exact hdu) (conn_dual.mpr hc)
  have hc := (conn_map l).mpr (exceptionalModels.2.2.1 R hR).2.2.1
  have hn : 6 ≤ N.E.ncard := by simp [N,hR.1,ncard_range_of_injective l.injective,Nat.card_eq_fintype_card]
  refine ⟨hstep,((Splitter.main.2 α _ (regular_closed α)).1 N hN hc hn).mpr ⟨hstep,?_⟩⟩
  exact fun r hr hw ↦ (ten_not_wheel hR l ⟨r,hr,hw⟩).elim

end Ten

theorem main : Statement := ⟨r10_splitter,r12_induced⟩

end GroupOptimization.SporadicMatroids
