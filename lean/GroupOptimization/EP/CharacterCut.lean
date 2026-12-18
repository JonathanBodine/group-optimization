module

public import GroupOptimization.EP.GainGraph
public import GroupOptimization.Digraph.Menger
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section

noncomputable section

namespace GroupOptimization.GainGraphs

open scoped BigOperators Classical
variable {G V E : Type*} [AddCommGroup G]

theorem characterLaw [Fintype G] (K : AddSubgroup G) : CharacterLaw K := by
  classical
  refine ⟨AddChar.card_eq, AddChar.sum_apply_eq_ite, ?_⟩
  intro χ hχ
  constructor
  · intro g hg
    change χ (g : G ⧸ K) = 1
    rw [(QuotientAddGroup.eq_zero_iff g).2 hg, χ.map_zero_eq_one]
  · intro htop
    apply hχ
    ext z
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective K z
    have hg : g ∈ characterKernel K χ := by simp [htop]
    exact hg

private theorem extendDerivation {R S F : Type*} [CommRing R] [CommRing S] [Field F]
    [Algebra R S] [Algebra S F] [Algebra R F] [IsScalarTower R S F] [IsFractionRing S F]
    (d : Derivation R S S) :
    ∃ δ : Derivation R F F, ∀ f, δ (algebraMap S F f) = algebraMap S F (d f) := by
  let : Algebra.FormallyEtale S F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  let d' : Derivation R S F := (Algebra.linearMap S F).compDer d
  let L := d'.liftKaehlerDifferential.liftBaseChange F
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S F
  refine ⟨(L.comp e.symm.toLinearMap).compDer (KaehlerDifferential.D R F), ?_⟩
  intro f
  change L (e.symm (KaehlerDifferential.D R F (algebraMap S F f))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [L, d']

theorem exists_liftsPDeriv (V E : Type*) : ∃ δ : Partials V E, LiftsPDeriv δ := by
  classical
  choose δ hδ using fun e : E ⊕ V ↦
    extendDerivation (F := ArcField V E) (MvPolynomial.pderiv e (R := ℂ))
  exact ⟨δ, hδ⟩

variable [Fintype V] [Fintype E] (D : GainMultidigraph V E G) (K : AddSubgroup G)

theorem polynomialMatrix_at_zero (χ : Character K) :
    (polynomialMatrix D K χ).map (MvPolynomial.eval (0 : E ⊕ V → ℂ)) = 1 := by
  classical
  ext u v
  simp [polynomialMatrix, Matrix.one_apply, apply_ite, map_sum]

theorem fieldMatrix_det_ne_zero (χ : Character K) : (fieldMatrix D K χ).det ≠ 0 := by
  classical
  let ev := MvPolynomial.eval (0 : E ⊕ V → ℂ)
  have h : ev (polynomialMatrix D K χ).det = 1 := by
    calc
      _ = ((polynomialMatrix D K χ).map ev).det := ev.map_det _
      _ = 1 := by rw [show (polynomialMatrix D K χ).map ev = 1 from polynomialMatrix_at_zero D K χ,
                       Matrix.det_one]
  intro hz
  change ((polynomialMatrix D K χ).map _).det = 0 at hz
  replace hz := ((algebraMap (ArcPoly V E) (ArcField V E)).map_det (polynomialMatrix D K χ)).trans hz
  have hp := (IsFractionRing.injective (ArcPoly V E) (ArcField V E)).eq_iff.mp
    (hz.trans (map_zero _).symm)
  simp [hp, ev] at h

omit [Fintype E] in
private theorem selectSubmatrix (T : Matrix V V (ArcField V E)) {k : ℕ} (i j : Fin k → V) :
    (unitColumns V E i).transpose * T * unitColumns V E j = T.submatrix i j := by
  classical
  ext a b
  simp [Matrix.mul_apply, unitColumns, mul_ite, ite_mul]

theorem schurMinors : SchurMinors D K := by
  classical
  intro χ
  have h := fieldMatrix_det_ne_zero D K χ
  refine ⟨polynomialMatrix_at_zero D K χ, h, ?_⟩
  intro k i j
  let := Matrix.invertibleOfIsUnitDet (fieldMatrix D K χ) (isUnit_iff_ne_zero.mpr h)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, zero_sub,
    selectSubmatrix, Matrix.det_neg, Fintype.card_fin]
  unfold transfer
  ring

private theorem matrix_deriv_mul {F R I J M : Type*} [CommRing R] [CommRing F] [Algebra R F]
    [Fintype J] (d : Derivation R F F) (A : Matrix I J F) (B : Matrix J M F) :
    (A * B).map d = A.map d * B + A * B.map d := by
  ext i j
  simp [Matrix.mul_apply, map_sum, Derivation.leibniz, Finset.sum_add_distrib,
    smul_eq_mul, mul_comm, add_comm]

theorem inverseDerivatives (δ : Partials V E) : InverseDerivatives D K δ := by
  classical
  intro χ e
  let A := fieldMatrix D K χ
  have h : IsUnit A.det := isUnit_iff_ne_zero.mpr (fieldMatrix_det_ne_zero D K χ)
  have hder := matrix_deriv_mul (δ e) A A⁻¹
  rw [Matrix.mul_nonsing_inv _ h] at hder
  have hone : (1 : Matrix V V (ArcField V E)).map (δ e) = 0 := by
    ext i j
    simp [Matrix.one_apply, apply_ite]
  rw [hone] at hder
  have hneg := eq_neg_of_add_eq_zero_right hder.symm
  have hm := congrArg (fun M ↦ A⁻¹ * M) hneg
  change A⁻¹.map (δ e) = -(A⁻¹ * A.map (δ e) * A⁻¹)
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h] using hm

section RankDrop

variable {F I J T : Type*} [Field F] [Fintype T]

/-- A constant translation of the rows gives a linear combination of minors of no
larger order. This version works directly with a weighted identity and permits
repeated row and column indices. -/
private theorem weighted_shift (L : T → Matrix I J F) (w : T → F) (n : ℕ)
    (hw : ∀ k ≤ n, ∀ (i : Fin k ↪ I) (j : Fin k ↪ J),
      (∑ t, w t * ((L t).submatrix i j).det) = 0)
    (i : Fin n → I) (j : Fin n → J) (C : Matrix (Fin n) (Fin n) F) :
    (∑ t, w t * (C + (L t).submatrix i j).det) = 0 := by
  classical
  have raw (k) (hk : k ≤ n) (a : Fin k → I) (b : Fin k → J) :
      (∑ t, w t * ((L t).submatrix a b).det) = 0 := by
    by_cases ha : Function.Injective a
    · by_cases hb : Function.Injective b
      · exact hw k hk ⟨_, ha⟩ ⟨_, hb⟩
      · obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hb
        apply Finset.sum_eq_zero
        intro t _
        rw [Matrix.det_zero_of_column_eq hne (fun _ ↦ by simp [Matrix.submatrix, hxy]), mul_zero]
    · obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp ha
      apply Finset.sum_eq_zero
      intro t _
      rw [Matrix.det_zero_of_row_eq hne (funext fun _ ↦ by simp [Matrix.submatrix, hxy]), mul_zero]
  have hempty {k} (B A : Matrix (Fin k) (Fin k) F) :
      Matrix.det ((∅ : Finset (Fin k)).piecewise B A) = A.det := by
    apply congrArg Matrix.det
    ext r c
    change (if r ∈ (∅ : Finset (Fin k)) then B r else A r) c = A r c
    simp
  have mixed (k) (hk : k ≤ n) (a : Fin k → I) (b : Fin k → J)
      (B : Matrix (Fin k) (Fin k) F) (s : Finset (Fin k)) :
      (∑ t, w t * Matrix.det (s.piecewise B ((L t).submatrix a b))) = 0 := by
    induction k with
    | zero =>
      rw [Finset.eq_empty_of_isEmpty s]
      simp_rw [hempty]
      exact raw 0 hk a b
    | succ k ih =>
      rcases s.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
      · simp_rw [hempty]
        exact raw _ hk a b
      let M (t : T) : Matrix (Fin (k+1)) (Fin (k+1)) F := s.piecewise B ((L t).submatrix a b)
      let s' := Finset.univ.filter fun t : Fin k ↦ r.succAbove t ∈ s
      have hminor (c : Fin (k+1)) : (∑ t, w t * ((M t).submatrix r.succAbove c.succAbove).det) = 0 := by
        have heq (t : T) : (M t).submatrix r.succAbove c.succAbove =
            s'.piecewise (B.submatrix r.succAbove c.succAbove)
              ((L t).submatrix (a ∘ r.succAbove) (b ∘ c.succAbove)) := by
          ext p q
          by_cases hp : r.succAbove p ∈ s <;> simp [M, s', Finset.piecewise, Matrix.submatrix, hp]
        simp_rw [heq]
        exact (ih (by omega) (a ∘ r.succAbove) (b ∘ c.succAbove)
          (B.submatrix r.succAbove c.succAbove) s')
      change (∑ t, w t * (M t).det) = 0
      simp_rw [Matrix.det_succ_row (M _) r, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro c _
      have entry (t) : M t r c = B r c := by simp [M, Finset.piecewise, hr]
      simp_rw [entry, mul_left_comm (w _) _ (((M _).submatrix _ _).det)]
      rw [← Finset.mul_sum, hminor, mul_zero]
  have exp (t) : (C + (L t).submatrix i j).det =
      ∑ s : Finset (Fin n), Matrix.det (s.piecewise C ((L t).submatrix i j)) :=
    Matrix.detRowAlternating.map_add_univ _ _
  simp_rw [exp, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun s _ ↦ mixed n le_rfl i j C s

/-- Choose one ordinary column from each of the matrices, keeping all chosen
columns linearly independent. -/
private theorem independent_column_selection [Fintype I] [Fintype J] (n : ℕ)
    (M : Fin n → Matrix I J F) (hr : ∀ i, n ≤ (M i).rank) :
    ∃ j : Fin n → J, LinearIndependent F (fun i ↦ (M i).col (j i)) := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih (fun i ↦ M i.succ) (fun i ↦ Nat.le_of_succ_le (hr i.succ))
    let v := fun i ↦ (M i.succ).col (j i)
    have hout : ∃ b, (M 0).col b ∉ Submodule.span F (Set.range v) := by
      by_contra! h
      have hle : Submodule.span F (Set.range (M 0).col) ≤ Submodule.span F (Set.range v) :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
      have hdim := Submodule.finrank_mono hle
      rw [← Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card (show LinearIndependent F v from hj),
        Fintype.card_fin] at hdim
      exact (Nat.not_succ_le_self n) ((hr 0).trans hdim)
    obtain ⟨b, hb⟩ := hout
    refine ⟨Fin.cons b j, ?_⟩
    convert hj.finCons hb using 1
    ext i
    refine Fin.cases ?_ (fun t ↦ ?_) i <;> rfl

/-- Rank drop from the weighted minors. A distinct test column is assigned
to each nontrivial character, with its entries shifted by that character's column. -/
theorem rankDrop [Fintype G] (A B : Finset V) (q : G) (hw : WeightedMinors D K A B q) :
    ∃ χ : Character K, χ ≠ 1 ∧ (rankDifference D K χ A B).rank < Fintype.card (G ⧸ K) - 1 := by
  classical
  by_contra! hr
  let n := Fintype.card (G ⧸ K) - 1
  have hc : Fintype.card {χ : Character K // χ ≠ 1} = n := by
    rw [Fintype.card_subtype_compl (· = 1), Fintype.card_subtype_eq, AddChar.card_eq]
  let idx := (Fintype.equivFinOfCardEq hc).symm
  let L := fun χ ↦ portMatrix D K χ A B
  obtain ⟨col, hcol⟩ := independent_column_selection n (fun p ↦ rankDifference D K (idx p).val A B)
    (fun p ↦ hr _ (idx p).property)
  let M : Matrix A (Fin n) (ArcField V E) := Matrix.of fun a p ↦ L 1 a (col p) - L (idx p).val a (col p)
  have hrows : n ≤ M.transpose.rank := by
    have h : LinearIndependent (ArcField V E) M.transpose.row := hcol
    simpa using h.rank_matrix.ge
  obtain ⟨row, hrow⟩ := independent_column_selection n (fun _ ↦ M.transpose) (fun _ ↦ hrows)
  let C : Matrix (Fin n) (Fin n) (ArcField V E) := Matrix.of fun p t ↦ - L (idx t).val (row p) (col t)
  let Tχ := fun χ ↦ C + (L χ).submatrix row col
  have hdet : (Tχ 1).det ≠ 0 := by
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.linearIndependent_row_iff_isUnit.mp
    convert hrow using 1
    ext p t
    simp [Tχ, C, L, M, Matrix.row, Matrix.col]
    ring
  have hkill (χ : Character K) (hχ : χ ≠ 1) : (Tχ χ).det = 0 := by
    obtain ⟨p, hp⟩ := idx.surjective ⟨χ, hχ⟩
    have he := congrArg Subtype.val hp
    apply Matrix.det_eq_zero_of_column_eq_zero p
    intro t
    simp [Tχ, C, he]
  let w := fun χ ↦ fieldConst V E (charValue K χ (-q)) * (fieldMatrix D K χ).det
  have hn := weighted_shift L w n hw row col C
  change (∑ χ, w χ * (Tχ χ).det) = 0 at hn
  rw [Finset.sum_eq_single 1 (fun χ _ hχ ↦ by rw [hkill χ hχ, mul_zero]) (by simp)] at hn
  have hw₁ : w 1 ≠ 0 := by
    simpa [w, fieldConst, charValue] using fieldMatrix_det_ne_zero D K 1
  exact (mul_ne_zero hw₁ hdet) hn

end RankDrop

private theorem rank_factor {F I J : Type*} [Field F] [Fintype I] [Fintype J] (Z : Matrix I J F) :
    ∃ (U : Matrix I (Fin Z.rank) F) (N : Matrix (Fin Z.rank) J F), Z = U * N := by
  classical
  let f := Z.mulVecLin
  let e : LinearMap.range f ≃ₗ[F] (Fin Z.rank → F) := (Module.finBasis F (LinearMap.range f)).equivFun
  let u := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let n := e.toLinearMap.comp f.rangeRestrict
  refine ⟨u.toMatrix', n.toMatrix', ?_⟩
  have he : u.comp n = f := LinearMap.ext fun v ↦ by simp [u, n]
  rw [← LinearMap.toMatrix'_comp, he]
  exact (LinearMap.toMatrix'_toLin' Z).symm

private theorem projection_matrix {F I J : Type*} [Field F] [Fintype I] [Fintype J] (U : Matrix I J F) :
    ∃ P : Matrix I I F, LinearMap.ker P.mulVecLin = LinearMap.range U.mulVecLin ∧ P * U = 0 := by
  classical
  let S := LinearMap.range U.mulVecLin
  obtain ⟨Q, hQ⟩ := S.exists_isCompl
  let p := Q.projection S hQ.symm
  have hp : LinearMap.ker p = S := Submodule.ker_projection hQ.symm
  refine ⟨p.toMatrix', ?_, ?_⟩
  · change LinearMap.ker (Matrix.toLin' p.toMatrix') = S
    rwa [Matrix.toLin'_toMatrix']
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', map_zero, ← LinearMap.range_le_ker_iff, hp]
    exact le_rfl

private theorem projected_derivative_zero {F R I J H : Type*} [Field F] [CommRing R] [Algebra R F]
    [Fintype I] [Fintype J] [Fintype H] {P : Matrix I I F} {Q : Matrix J J F}
    {U : Matrix I H F} {N : Matrix H J F} (hp : P * U = 0) (hq : N * Q.transpose = 0)
    (d : Derivation R F F) :
    P * (U * N).map d * Q.transpose = 0 := by
  rw [matrix_deriv_mul, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc P U, hp]
  simp [Matrix.mul_assoc, hq]

set_option maxHeartbeats 650000 in
private theorem field_deriv_entry (χ : Character K) {δ : Partials V E} (hd : LiftsPDeriv δ)
    (e : E ⊕ V) (u v : V) :
    δ e (fieldMatrix D K χ u v) =
      -(if (withLoops D).tail e = u ∧ (withLoops D).head e = v
        then fieldConst V E (charValue K χ ((withLoops D).gain e)) else 0) := by
  classical
  let H := withLoops D
  change δ e (algebraMap _ _ (polynomialMatrix D K χ u v)) = _
  rw [hd]
  have term (a : E ⊕ V) : MvPolynomial.pderiv e
      (if H.tail a = u ∧ H.head a = v then MvPolynomial.X a * MvPolynomial.C (charValue K χ (H.gain a))
        else 0) =
      if a = e then (if H.tail e = u ∧ H.head e = v then MvPolynomial.C (charValue K χ (H.gain e))
        else 0) else 0 := by
    by_cases ha : a = e
    · subst a
      by_cases ht : H.tail e = u ∧ H.head e = v <;> simp [ht]
    · by_cases ht : H.tail a = u ∧ H.head a = v <;> simp [ha, ht]
  change algebraMap _ _ (MvPolynomial.pderiv e ((1 : Matrix V V (ArcPoly V E)) u v - ∑ a,
    if H.tail a = u ∧ H.head a = v then MvPolynomial.X a * MvPolynomial.C (charValue K χ (H.gain a)) else 0)) = _
  simp only [map_sub, map_sum, term, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change _ = -(if H.tail e = u ∧ H.head e = v then fieldConst V E (charValue K χ (H.gain e)) else 0)
  by_cases he : H.tail e = u ∧ H.head e = v <;> simp [Matrix.one_apply, apply_ite, he, fieldConst]

private theorem transfer_deriv_entry (χ : Character K) {δ : Partials V E} (hd : LiftsPDeriv δ)
    (e : E ⊕ V) (u v : V) :
    δ e (transfer D K χ u v) = fieldConst V E (charValue K χ ((withLoops D).gain e)) *
      (transfer D K χ u ((withLoops D).tail e) * transfer D K χ ((withLoops D).head e) v) := by
  classical
  have h := congrFun (congrFun (inverseDerivatives D K δ χ e) u) v
  change δ e (transfer D K χ u v) = _ at h
  rw [h]
  simp [Matrix.mul_apply, field_deriv_entry D K χ hd, ite_and, mul_ite, eq_comm, mul_assoc, mul_comm, mul_left_comm]

private theorem projected_outer_eq {A B : Finset V} {χ : Character K} {δ : Partials V E}
    (hd : LiftsPDeriv δ) (PA : Matrix A A (ArcField V E)) (PB : Matrix B B (ArcField V E))
    (e : E ⊕ V) (hz : PA * (rankDifference D K χ A B).map (δ e) * PB.transpose = 0) :
    let H := withLoops D
    let p := fun η ↦ projectedColumn PA (transfer D K η)
    let s := fun η ↦ projectedRow PB (transfer D K η)
    Matrix.vecMulVec (p 1 (H.tail e)) (s 1 (H.head e)) =
      fieldConst V E (charValue K χ (H.gain e)) • Matrix.vecMulVec (p χ (H.tail e)) (s χ (H.head e)) := by
  classical
  let col (η : Character K) := fun a : A ↦ transfer D K η a.val ((withLoops D).tail e)
  let row (η : Character K) := fun b : B ↦ transfer D K η ((withLoops D).head e) b.val
  let c := fieldConst V E (charValue K χ ((withLoops D).gain e))
  have he : (rankDifference D K χ A B).map (δ e) =
      Matrix.vecMulVec (col 1) (row 1) - c • Matrix.vecMulVec (col χ) (row χ) := by
    ext a b
    change δ e (transfer D K 1 a.val b.val - transfer D K χ a.val b.val) = _
    change _ = col 1 a * row 1 b - c * (col χ a * row χ b)
    simp only [map_sub, transfer_deriv_entry D K _ hd, col, row, c]
    simp [charValue, fieldConst]
  rw [he, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, sub_eq_zero] at hz
  simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose] at hz
  exact hz

private theorem chain_arcs {u : V} {vs : List V} (h : (u :: vs).IsChain D.digraph.Adj) :
    ∃ xs, Follows D u xs ((u :: vs).getLast (by simp)) ∧ xs.map D.head = vs := by
  induction vs generalizing u with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons v vs ih =>
    obtain ⟨⟨e, he, he'⟩, hc⟩ := List.isChain_cons_cons.mp h
    obtain ⟨xs, hxs, hmap⟩ := ih hc
    exact ⟨e :: xs, ⟨he, he' ▸ hxs⟩, by simp [he', hmap]⟩

private theorem lift_dirpath (P : DirectedPaths.DirPath D.digraph) :
    ∃ p : ArcPath D, p.start = P.start ∧ p.finish = P.finish ∧ p.toWalk.verts = P.verts := by
  obtain ⟨W, hn⟩ := P
  obtain ⟨ls, hne, hc⟩ := W
  cases ls with
  | nil => contradiction
  | cons u vs =>
    obtain ⟨xs, hxs, he⟩ := chain_arcs D hc
    let w : Walk D := ⟨u, (u :: vs).getLast (by simp), xs, hxs⟩
    have hv : w.verts = u :: vs := by simp [w, Walk.verts, he]
    exact ⟨⟨w, hv ▸ hn⟩, rfl, rfl, hv⟩

private theorem walk_to_dirwalk (W : Walk D) :
    ∃ w : DirectedPaths.DirWalk D.digraph, w.start = W.start ∧ w.finish = W.finish ∧ w.verts = W.verts := by
  have hc {v u : V} {xs : List E} (h : Follows D u xs v) : (u :: xs.map D.head).IsChain D.digraph.Adj := by
    induction xs generalizing u with
    | nil => exact .singleton _
    | cons e xs ih => exact List.isChain_cons_cons.mpr ⟨⟨e, h.1, rfl⟩, ih h.2⟩
  let w : DirectedPaths.DirWalk D.digraph := ⟨W.verts, List.cons_ne_nil _ _, hc W.follows⟩
  refine ⟨w, rfl, ?_, rfl⟩
  change W.verts.getLast _ = W.finish
  simp [walk_verts_eq, List.getLast_append_singleton]

private theorem cut_of_vanishing (hev : PathEvaluation D K) {r : ℕ} {S T : Set V}
    (hm : VanishingAdjugateMinors (polynomialMatrix D K 1) r S T) :
    ∃ X : Finset V, X.card ≤ r ∧ Separates D S T X := by
  classical
  by_contra! h
  have surviving (X : Finset V) (hx : X.card < r + 1) :
      ∃ s ∈ S.toFinset, ∃ t ∈ T.toFinset, DirectedPaths.WalkAvoiding D.digraph s t X := by
    have hn := h X (Nat.le_of_lt_succ hx)
    unfold Separates at hn
    push Not at hn
    obtain ⟨W, hs, ht, hW⟩ := hn
    obtain ⟨w, h₁, h₂, hw⟩ := walk_to_dirwalk D W
    exact ⟨_, Set.mem_toFinset.mpr hs, _, Set.mem_toFinset.mpr ht, w, h₁, h₂, (fun v hv ↦ hW v (hw ▸ hv))⟩
  obtain ⟨L, hs, ht⟩ := (DirectedPaths.setMenger D.digraph S.toFinset T.toFinset (r+1)).mpr surviving
  choose p hstart hfinish hvs using fun i ↦ lift_dirpath D (L.paths i)
  let U : ArcLinkage D (r+1) := ⟨p, fun i j hij ↦ by simpa only [hvs] using L.disjoint hij⟩
  let a : Fin (r+1) ↪ V := ⟨fun i ↦ (U.path i).start, U.start_injective⟩
  let b : Fin (r+1) ↪ V := ⟨fun i ↦ (U.path i).finish, U.finish_injective⟩
  have ha (i) : a i ∈ S := by
    change (p i).start ∈ S
    rw [hstart]
    exact Set.mem_toFinset.mp (hs (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hb (i) : b i ∈ T := by
    change (p i).finish ∈ T
    rw [hfinish]
    exact Set.mem_toFinset.mp (ht (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hpoly := hm a b ha hb
  have he := (hev _ U).2.2
  change MvPolynomial.eval (pathPoint U) (((polynomialMatrix D K 1).adjugate.submatrix a b).det) = 1 at he
  simp [hpoly] at he

private theorem column_minor_zero {F : Type*} [Field F] {r : ℕ} {A : Finset V}
    (T : Matrix V V F) (U : Matrix A (Fin r) F) (P : Matrix A A F)
    (hp : LinearMap.ker P.mulVecLin = LinearMap.range U.mulVecLin)
    (i j : Fin (r+1) → V) (hi : ∀ b, i b ∈ A)
    (hj : ∀ b, P.mulVec (fun a : A ↦ T a.val (j b)) = 0) : (T.submatrix i j).det = 0 := by
  classical
  have hr (b) : (fun a : A ↦ T a.val (j b)) ∈ LinearMap.range U.mulVecLin := by
    rw [← hp]
    exact hj b
  choose c hc using hr
  let U' := U.submatrix (fun b ↦ ⟨i b, hi b⟩) id
  let N' : Matrix (Fin r) (Fin (r+1)) F := Matrix.of fun a b ↦ c b a
  have he : T.submatrix i j = U' * N' := by
    ext a b
    exact (congrFun (hc b) ⟨i a, hi a⟩).symm
  by_contra hn
  have hrank := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  have hle := (Matrix.rank_mul_le_left U' N').trans U'.rank_le_width
  rw [← he, hrank, Fintype.card_fin] at hle
  omega

private theorem adjugate_minor_of_transfer {k : ℕ} (i j : Fin k → V)
    (h : ((transfer D K 1).submatrix i j).det = 0) :
    ((polynomialMatrix D K 1).adjugate.submatrix i j).det = 0 := by
  classical
  let φ := algebraMap (ArcPoly V E) (ArcField V E)
  let M := polynomialMatrix D K 1
  have hu := fieldMatrix_det_ne_zero D K 1
  rw [transfer, Matrix.inv_def, Ring.inverse_eq_inv] at h
  change ((fieldMatrix D K 1).det⁻¹ • ((fieldMatrix D K 1).adjugate.submatrix i j)).det = 0 at h
  rw [Matrix.det_smul] at h
  have hz := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (inv_ne_zero hu))
  apply IsFractionRing.injective (ArcPoly V E) (ArcField V E)
  change φ ((M.adjugate.submatrix i j).det) = φ 0
  rw [map_zero, φ.map_det_submatrix]
  change ((φ.mapMatrix M.adjugate).submatrix i j).det = 0
  rw [φ.map_adjugate]
  exact hz

private theorem projected_minors {A B : Finset V} {r : ℕ} (U : Matrix A (Fin r) (ArcField V E))
    (N : Matrix (Fin r) B (ArcField V E)) (PA : Matrix A A (ArcField V E)) (PB : Matrix B B (ArcField V E))
    (hp : LinearMap.ker PA.mulVecLin = LinearMap.range U.mulVecLin)
    (hq : LinearMap.ker PB.mulVecLin = LinearMap.range N.transpose.mulVecLin) :
    VanishingAdjugateMinors (polynomialMatrix D K 1) r A {u | projectedColumn PA (transfer D K 1) u = 0} ∧
    VanishingAdjugateMinors (polynomialMatrix D K 1) r {u | projectedRow PB (transfer D K 1) u = 0} B := by
  constructor
  · intro i j hi hj
    exact adjugate_minor_of_transfer D K i j (column_minor_zero (transfer D K 1) U PA hp i j hi hj)
  · intro i j hi hj
    apply adjugate_minor_of_transfer D K i j
    rw [← Matrix.det_transpose]
    exact column_minor_zero (transfer D K 1).transpose N.transpose PB hq j i hj hi

private def constantHom (V E : Type*) : ℂ →+* ArcField V E :=
  (algebraMap (ArcPoly V E) (ArcField V E)).comp MvPolynomial.C

private def fieldCharacter (χ : Character K) : AddChar G (ArcField V E) :=
  (constantHom V E).toMonoidHom.compAddChar (χ.compAddMonoidHom (QuotientAddGroup.mk' K))

private theorem outer_factors {F I J : Type*} [Field F] {p a : I → F} {s b : J → F}
    (hp : p ≠ 0) (hs : s ≠ 0) (h : Matrix.vecMulVec p s = Matrix.vecMulVec a b) :
    ∃ scl : Fˣ, a = (scl : F) • p ∧ b = (scl : F)⁻¹ • s := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.mp hp
  obtain ⟨j, hj⟩ : ∃ j, s j ≠ 0 := Function.ne_iff.mp hs
  have he (x y) : p x * s y = a x * b y := congrFun (congrFun h x) y
  have hn : a i * b j ≠ 0 := he i j ▸ mul_ne_zero hi hj
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hn
  let t := Units.mk0 (a i / p i) (div_ne_zero ha hi)
  refine ⟨t, ?_, ?_⟩
  · ext x
    change a x = a i / p i * p x
    field_simp
    apply mul_right_cancel₀ hb
    linear_combination p x * (he i j) - p i * (he x j)
  · ext y
    change b y = (a i / p i)⁻¹ * s y
    rw [inv_div]
    field_simp
    linear_combination -(he i y)

section PathPoint

private def edgeMatrix (e : E) : Matrix V V ℂ := Matrix.single (D.tail e) (D.head e) 1

private theorem list_path_det (xs : List E) (ho : xs.Pairwise fun e f ↦ D.head f ≠ D.tail e)
    (hn : ∀ e ∈ xs, D.tail e ≠ D.head e) : (1 - (xs.map (edgeMatrix D)).sum).det = 1 := by
  classical
  induction xs with
  | nil => simp
  | cons e xs ih =>
    obtain ⟨hcross, hrest⟩ := List.pairwise_cons.mp ho
    have hdet := ih hrest (fun f hf ↦ hn _ (List.mem_cons_of_mem e hf))
    let N := (xs.map (edgeMatrix D)).sum
    let U := edgeMatrix D e
    have hNU : N * U = 0 := by
      change (xs.map (edgeMatrix D)).sum * U = 0
      rw [← List.sum_map_mul_right]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact Matrix.single_mul_single_of_ne 1 _ _ _ (hcross _ ha) _
    have hfact : 1 - (U + N) = (1 - N) * (1 - U) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hNU, sub_zero]
      abel
    change (1 - (U + N)).det = 1
    rw [hfact, Matrix.det_mul, hdet, one_mul]
    simpa only [U, edgeMatrix, Matrix.transvection, Matrix.single_neg, sub_eq_add_neg] using
      Matrix.det_transvection_of_ne (D.tail e) (D.head e) (hn e List.mem_cons_self) (-1 : ℂ)

private theorem polynomial_entry (χ : Character K) (u v : V) :
    polynomialMatrix D K χ u v =
      (if u = v then 1 - MvPolynomial.X (.inr u) else 0) -
      ∑ e : E, if D.tail e = u ∧ D.head e = v then MvPolynomial.X (.inl e) *
        MvPolynomial.C (charValue K χ (D.gain e)) else 0 := by
  classical
  simp only [polynomialMatrix, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_sum_type]
  simp only [withLoops, Sum.elim_inl, Sum.elim_inr, id_eq, charValue, map_zero, AddChar.map_zero_eq_one,
    MvPolynomial.C_1, mul_one]
  simp_rw [ite_and]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : u = v <;> simp [h, ← ite_and] <;> ring
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : D.tail e = u ∧ D.head e = v <;> simp [he]

private theorem evaluated_path_matrix {k} (U : ArcLinkage D k) :
    (polynomialMatrix D K 1).map (MvPolynomial.eval (pathPoint U)) =
      1 - ∑ e ∈ U.allArcs.toFinset, edgeMatrix D e := by
  classical
  ext a b
  let t := U.allArcs.toFinset
  change MvPolynomial.eval (pathPoint U) (polynomialMatrix D K 1 a b) = _
  rw [polynomial_entry, map_sub, map_sum, Matrix.sub_apply, Matrix.sum_apply]
  congr 1
  · by_cases h : a = b <;> simp [h, Matrix.one_apply, pathPoint]
  · calc
      _ = ∑ e ∈ t, MvPolynomial.eval (pathPoint U)
          (if D.tail e = a ∧ D.head e = b then MvPolynomial.X (.inl e) * MvPolynomial.C (charValue K 1 (D.gain e)) else 0) := by
        apply (Finset.sum_subset (Finset.subset_univ t) ?_).symm
        intro e _ he
        have he' : ¬ ∃ i, e ∈ (U.path i).arcs := by simpa [t] using he
        by_cases h : D.tail e = a ∧ D.head e = b <;> simp [h, pathPoint, he']
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        have he' : ∃ i, e ∈ (U.path i).arcs := by simpa [t] using he
        by_cases h : D.tail e = a ∧ D.head e = b <;> simp [h, pathPoint, he', edgeMatrix, Matrix.single_apply, charValue]

private theorem sum_edges_mul {T : Finset E} (M : Matrix V V ℂ) (u v : V) :
    ((∑ e ∈ T, edgeMatrix D e) * M) u v =
      ∑ e ∈ T, if u = D.tail e then M (D.head e) v else 0 := by
  classical
  rw [Finset.sum_mul, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : u = D.tail e <;> simp [edgeMatrix, h]

theorem pathEvaluation : PathEvaluation D K := by
  classical
  intro k U
  let ev := MvPolynomial.eval (pathPoint U)
  let T := U.allArcs.toFinset
  let M := (polynomialMatrix D K 1).map ev
  have hM : M = 1 - ∑ e ∈ T, edgeMatrix D e := evaluated_path_matrix D K U
  have hinj := U.allArcs_src_nodup
  have hdet : M.det = 1 := by
    rw [hM, List.sum_toFinset _ (hinj.of_map _)]
    exact list_path_det D _ U.ordered_arcs.1 U.ordered_arcs.2
  have hpolydet : ev (polynomialMatrix D K 1).det = 1 := (ev.map_det _).trans hdet
  let Z := M.adjugate
  have hIM : M * Z = 1 := by simp [Z, Matrix.mul_adjugate, hdet]
  have rowEq (u v : V) :
      Z u v - (∑ e ∈ T, if u = D.tail e then Z (D.head e) v else 0) = (1 : Matrix V V ℂ) u v := by
    have h := congrFun (congrFun hIM u) v
    rwa [hM, sub_mul, one_mul, Matrix.sub_apply, sum_edges_mul] at h
  have endVal (i j : Fin k) : Z (U.path i).finish (U.path j).finish = if i = j then 1 else 0 := by
    have h := rowEq (U.path i).finish (U.path j).finish
    have ha (e) (he : e ∈ T) : (U.path i).finish ≠ D.tail e :=
      (U.tail_ne_finish (List.mem_toFinset.mp he) i).symm
    simpa only [Finset.sum_ite_of_false ha, Finset.sum_const_zero, sub_zero, Matrix.one_apply,
      U.finish_injective.eq_iff] using h
  have eq_arc (e) (he : e ∈ T) (j : Fin k) : Z (D.tail e) (U.path j).finish = Z (D.head e) (U.path j).finish := by
    have h := rowEq (D.tail e) (U.path j).finish
    rw [Matrix.one_apply, if_neg (U.tail_ne_finish (List.mem_toFinset.mp he) j), Finset.sum_eq_single e] at h
    · simpa [sub_eq_zero] using h
    · intro f hf hne
      rw [if_neg (fun hf' ↦ hne (List.inj_on_of_nodup_map hinj (List.mem_toFinset.mp hf) (List.mem_toFinset.mp he) hf'.symm))]
    · exact fun h ↦ (h he).elim
  have along {u v : V} {xs : List E} (hf : Follows D u xs v) (ht : ∀ e ∈ xs, e ∈ T) (j : Fin k) :
      Z u (U.path j).finish = Z v (U.path j).finish := by
    induction xs generalizing u with
    | nil => obtain rfl : u = v := hf; rfl
    | cons e xs ih =>
      rw [← hf.1, eq_arc e (ht _ List.mem_cons_self)]
      exact ih hf.2 (fun a ha ↦ ht a (List.mem_cons_of_mem _ ha))
  let a := fun i ↦ (U.path i).start
  let b := fun j ↦ (U.path j).finish
  let N := (polynomialMatrix D K 1).adjugate.submatrix a b
  have hN : N.map ev = 1 := by
    have ha : (polynomialMatrix D K 1).adjugate.map ev = Z := ev.map_adjugate _
    ext i j
    change ((polynomialMatrix D K 1).adjugate.map ev) (a i) (b j) = _
    rw [ha, Matrix.one_apply]
    exact (along (U.path i).follows (fun e he ↦ List.mem_toFinset.mpr
      (ArcLinkage.mem_allArcs.mpr ⟨i, he⟩)) j).trans (endVal i j)
  exact ⟨hpolydet, hN, (ev.map_det N).trans (congrArg Matrix.det hN |>.trans Matrix.det_one)⟩

end PathPoint

private def fieldX (a : E ⊕ V) : ArcField V E := algebraMap (ArcPoly V E) _ (MvPolynomial.X a)

private theorem fieldMatrix_entry (χ : Character K) (u v : V) :
    fieldMatrix D K χ u v =
      (if u = v then 1 - fieldX (Sum.inr u) else 0) -
      ∑ e : E, if D.tail e = u ∧ D.head e = v then
        fieldX (.inl e) * fieldConst V E (charValue K χ (D.gain e)) else 0 := by
  classical
  simp only [fieldMatrix, Matrix.map_apply, polynomial_entry, map_sub, map_sum]
  congr 1
  · by_cases h : u = v <;> simp [h, fieldX]
  · apply Finset.sum_congr rfl
    intro e _
    by_cases h : D.tail e = u ∧ D.head e = v <;> simp [h, fieldX, fieldConst]

private theorem port_transfers {A B : Finset V} (hp : ExteriorPorts D A B) (χ : Character K) :
    (∀ a ∈ A, ∀ v, transfer D K χ v a = transfer D K 1 v a) ∧
    (∀ b ∈ B, ∀ v, transfer D K χ b v = transfer D K 1 b v) := by
  classical
  constructor
  · intro a ha
    let c : ArcField V E := 1 - fieldX (.inr a)
    have hcol (η : Character K) (v) : fieldMatrix D K η v a = if v = a then c else 0 := by
      rw [fieldMatrix_entry, Finset.sum_eq_zero (fun e _ ↦ if_neg (fun (h : D.tail e = v ∧ D.head e = a) ↦ (hp.2 e).1 (h.2 ▸ ha))), sub_zero]
      split_ifs with h
      · rw [h]
      · rfl
    have hinv (η : Character K) (v) : transfer D K η v a * c = (1 : Matrix V V (ArcField V E)) v a := by
      have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (fieldMatrix_det_ne_zero D K η))) v) a
      simpa [Matrix.mul_apply, hcol, mul_ite, transfer] using h
    have hne : c ≠ 0 := by
      intro h
      have he := hinv 1 a
      simp [h] at he
    exact fun v ↦ mul_right_cancel₀ hne ((hinv χ v).trans (hinv 1 v).symm)
  · intro b hb
    let c : ArcField V E := 1 - fieldX (.inr b)
    have hrow (η : Character K) (v) : fieldMatrix D K η b v = if b = v then c else 0 := by
      rw [fieldMatrix_entry, Finset.sum_eq_zero (fun e _ ↦ if_neg (fun (h : D.tail e = b ∧ D.head e = v) ↦ (hp.2 e).2 (h.1 ▸ hb))), sub_zero]
    have hinv (η : Character K) (v) : c * transfer D K η b v = (1 : Matrix V V (ArcField V E)) b v := by
      have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (fieldMatrix_det_ne_zero D K η))) b) v
      simpa [Matrix.mul_apply, hrow, ite_mul, transfer] using h
    have hne : c ≠ 0 := by
      intro h
      have he := hinv 1 b
      simp [h] at he
    exact fun v ↦ mul_left_cancel₀ hne ((hinv χ v).trans (hinv 1 v).symm)

private theorem scale_unique {F I : Type*} [Field F] {x : I → F} (hx : x ≠ 0)
    {a : F} (h : a • x = x) : a = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  apply mul_right_cancel₀ hi
  simpa only [Pi.smul_apply, smul_eq_mul, one_mul] using congrFun h i

private theorem telescope_of_cut (χ : Character K) {A B : Finset V} (hp : ExteriorPorts D A B)
    (PA : Matrix A A (ArcField V E)) (PB : Matrix B B (ArcField V E)) {X₁ X₂ : Finset V}
    (hc : Separates D A {u | projectedColumn PA (transfer D K 1) u = 0} X₁)
    (hr : Separates D {u | projectedRow PB (transfer D K 1) u = 0} B X₂)
    (he : ∀ e : E ⊕ V,
      let H := withLoops D
      let p := fun η ↦ projectedColumn PA (transfer D K η)
      let s := fun η ↦ projectedRow PB (transfer D K η)
      Matrix.vecMulVec (p 1 (H.tail e)) (s 1 (H.head e)) =
        fieldConst V E (charValue K χ (H.gain e)) • Matrix.vecMulVec (p χ (H.tail e)) (s χ (H.head e))) :
    Telescoping D K χ A B PA PB (X₁ ∪ X₂) := by
  classical
  let p := fun η ↦ projectedColumn PA (transfer D K η)
  let s := fun η ↦ projectedRow PB (transfer D K η)
  have make (u) : ∃ a : (ArcField V E)ˣ, p 1 u ≠ 0 → s 1 u ≠ 0 →
      p χ u = (a : ArcField V E) • p 1 u ∧ s χ u = (a : ArcField V E)⁻¹ • s 1 u := by
    by_cases h₁ : p 1 u = 0
    · exact ⟨1, fun h ↦ (h h₁).elim⟩
    by_cases h₂ : s 1 u = 0
    · exact ⟨1, fun _ h ↦ (h h₂).elim⟩
    have hloop : Matrix.vecMulVec (p 1 u) (s 1 u) = Matrix.vecMulVec (p χ u) (s χ u) := by
      simpa [p, s, withLoops, charValue, fieldConst] using he (.inr u)
    obtain ⟨a, ha⟩ := outer_factors h₁ h₂ hloop
    exact ⟨a, fun _ _ ↦ ha⟩
  choose scale hscale using make
  refine ⟨scale, ?_⟩
  intro W ha hb hav
  have hn (u) (hu : u ∈ W.verts) : p 1 u ≠ 0 ∧ s 1 u ≠ 0 := by
    obtain ⟨P, Q, hps, hpf, hqs, hqf, hpav, hqav⟩ := W.split_avoiding hav hu
    exact ⟨fun hz ↦ hc P (hps ▸ ha) (hpf ▸ hz) (fun v hv h ↦ hpav v hv (Finset.mem_union_left _ h)),
      fun hz ↦ hr Q (hqs ▸ hz) (hqf ▸ hb) (fun v hv h ↦ hqav v hv (Finset.mem_union_right _ h))⟩
  have hscaleAt u hu := hscale u (hn u hu).1 (hn u hu).2
  obtain ⟨hA, hB⟩ := port_transfers D K hp χ
  have start : scale W.start = 1 := by
    apply Units.ext
    have heq : p χ W.start = p 1 W.start := by simp [p, projectedColumn, hA W.start ha]
    exact scale_unique (hn _ (start_mem_verts W)).1 ((hscaleAt _ (start_mem_verts W)).1.symm.trans heq)
  have finish : scale W.finish = 1 := by
    apply Units.ext
    have heq : s χ W.finish = s 1 W.finish := by simp [s, projectedRow, hB W.finish hb]
    exact inv_eq_one.mp (scale_unique (hn _ (finish_mem_verts W)).2 ((hscaleAt _ (finish_mem_verts W)).2.symm.trans heq))
  let ψ := fieldCharacter (V := V) (E := E) K χ
  have step (e) (hem : e ∈ W.arcs) : (scale (D.head e) : ArcField V E) = ψ (D.gain e) * scale (D.tail e) := by
    have hu := tail_mem_verts W hem
    have hv := head_mem_verts W hem
    obtain ⟨i, hi⟩ : ∃ i, p 1 (D.tail e) i ≠ 0 := Function.ne_iff.mp (hn _ hu).1
    obtain ⟨j, hj⟩ : ∃ j, s 1 (D.head e) j ≠ 0 := Function.ne_iff.mp (hn _ hv).2
    have heq := congrFun (congrFun (he (.inl e)) i) j
    change p 1 (D.tail e) i * s 1 (D.head e) j = ψ (D.gain e) * (p χ (D.tail e) i * s χ (D.head e) j) at heq
    rw [(hscaleAt _ hu).1, (hscaleAt _ hv).2] at heq
    simp only [Pi.smul_apply, smul_eq_mul] at heq
    field_simp [hi, hj] at heq
    exact heq
  refine ⟨fun u hu ↦ ⟨(hn u hu).1, (hn u hu).2, hscaleAt u hu⟩, start, finish, step, ?_⟩
  have chain {u v : V} {xs : List E} (hw : Follows D u xs v) (hxs : ∀ e ∈ xs, e ∈ W.arcs) :
      (scale v : ArcField V E) = ψ ((xs.map D.gain).sum) * scale u := by
    induction xs generalizing u with
    | nil => obtain rfl : u = v := hw; simp
    | cons e xs ih =>
      rw [ih hw.2 (fun e' h ↦ hxs _ (List.mem_cons_of_mem _ h)), step e (hxs _ List.mem_cons_self)]
      simp [hw.1, AddChar.map_add_eq_mul, mul_left_comm, mul_comm, mul_assoc]
  have ht := chain W.follows (fun _ h ↦ h)
  rw [start, finish] at ht
  apply (constantHom V E).injective
  change ψ ((W.arcs.map D.gain).sum) = (constantHom V E) 1
  simpa using ht.symm

section Weighted

private def slotGain : Option E → G
  | none => 0
  | some e => D.gain e

private def compatible {k : ℕ} (i j : Fin k → V) : V ⊕ Fin k → V ⊕ Fin k → Option E → Prop
  | .inl u, .inl v, none => u = v
  | .inl u, .inl v, some e => D.tail e = u ∧ D.head e = v
  | .inr p, .inl v, none => v = i p
  | .inl u, .inr p, none => u = j p
  | _, _, _ => False

/-- The nonzero terms of a bordered determinant select a partial matching of
tails to heads. Any unmatched tail or head comes from the border. -/
private theorem term_omits {k l : ℕ} {A B : Finset V} (i : Fin k → A) (j : Fin k → B)
    (σ : Equiv.Perm (V ⊕ Fin k)) (pick : V ⊕ Fin k → Option E)
    (h : ∀ x, compatible D (fun p ↦ i p) (fun p ↦ j p) x (σ x) (pick x))
    {q : G} (homit : ExteriorOmits D A B l K q) (hk : k ≤ l) :
    (∑ x, slotGain D (pick x)) - q ∉ K := by
  classical
  let T := Finset.univ.filter fun e : E ↦ pick (.inl (D.tail e)) = some e
  have memT (e) : e ∈ T ↔ pick (.inl (D.tail e)) = some e := by simp [T]
  have someRow {x e} (hx : pick x = some e) : x = .inl (D.tail e) ∧ σ x = .inl (D.head e) := by
    have H := h x
    rw [hx] at H
    cases x with
    | inl u =>
      cases he : σ (.inl u) with
      | inl v => simpa [he, compatible, eq_comm] using H
      | inr p => simp [he, compatible] at H
    | inr p => cases he : σ (.inr p) <;> simp [he, compatible] at H
  have tail_inj : Set.InjOn D.tail T := by
    intro a ha b hb he
    have h₁ := (memT a).mp ha
    rw [he, (memT b).mp hb] at h₁
    exact (Option.some.inj h₁).symm
  have head_inj : Set.InjOn D.head T := by
    intro a ha b hb he
    have h₁ := (someRow ((memT a).mp ha)).2
    rw [he, ← (someRow ((memT b).mp hb)).2] at h₁
    exact tail_inj ha hb (Sum.inl.inj (σ.injective h₁))
  let I := Finset.univ.image fun p ↦ (i p).val
  let J := Finset.univ.image fun p ↦ (j p).val
  have starts : T.image D.tail \ T.image D.head ⊆ I := by
    intro v hv
    obtain ⟨ht, hh⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨e, he, hev⟩ := Finset.mem_image.mp ht
    have hepick : pick (.inl v) = some e := hev ▸ (memT e).mp he
    obtain ⟨x, hx⟩ := σ.surjective (.inl v)
    have H := h x
    rw [hx] at H
    cases o : pick x with
    | some a =>
      obtain ⟨heq, hh'⟩ := someRow o
      have ha := (memT a).mpr (heq ▸ o)
      exact (hh (Finset.mem_image.mpr ⟨a, ha, Sum.inl.inj (hh'.symm.trans hx)⟩)).elim
    | none =>
      rw [o] at H
      cases x with
      | inr p => exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, H.symm⟩
      | inl u =>
        change u = v at H
        subst u
        simp [hepick] at o
  have ends : T.image D.head \ T.image D.tail ⊆ J := by
    intro v hv
    obtain ⟨ht, hh⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨e, he, hev⟩ := Finset.mem_image.mp ht
    have hin : σ (.inl (D.tail e)) = .inl v := hev ▸ (someRow ((memT e).mp he)).2
    have H := h (.inl v)
    cases o : pick (.inl v) with
    | some a =>
      have ha := Sum.inl.inj (someRow o).1
      exact (hh (Finset.mem_image.mpr ⟨a, (memT a).mpr (ha ▸ o), ha.symm⟩)).elim
    | none =>
      rw [o] at H
      cases ho : σ (.inl v) with
      | inr p =>
        rw [ho] at H
        exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, H.symm⟩
      | inl u =>
        rw [ho] at H
        change v = u at H
        subst u
        exact (hh (Finset.mem_image.mpr ⟨e, he, Sum.inl.inj (σ.injective (hin.trans ho.symm))⟩)).elim
  have heq : (∑ x, slotGain D (pick x)) = ∑ e ∈ T, D.gain e := by
    let row := fun e ↦ (Sum.inl (D.tail e) : V ⊕ Fin k)
    calc
      _ = ∑ x ∈ T.image row, slotGain D (pick x) := by
        apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro x _ hx
        cases hp : pick x with
        | none => rfl
        | some e =>
          have he := (someRow hp).1
          exact (hx (Finset.mem_image.mpr ⟨e, (memT e).mpr (he ▸ hp), he.symm⟩)).elim
      _ = _ := by
        rw [Finset.sum_image (fun a ha b hb h ↦ tail_inj ha hb (Sum.inl.inj h))]
        apply Finset.sum_congr rfl
        intro a ha
        simp [row, (memT a).mp ha, slotGain]
  obtain ⟨k', hcount, F, hst, hend, hgain⟩ := family_of_selected_arcs T tail_inj head_inj
  have hle : I.card ≤ k := Finset.card_image_le.trans_eq (by simp)
  have hi : I ⊆ A := by rintro _ hv; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv; exact (i p).property
  have hj : J ⊆ B := by rintro _ hv; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv; exact (j p).property
  rw [heq, ← hgain]
  exact homit k' (hcount.trans ((Finset.card_le_card starts).trans (hle.trans hk))) F
    (hst.trans (starts.trans hi)) (hend.trans (ends.trans hj))

private def slotCoeff {k : ℕ} (i j : Fin k → V) : V ⊕ Fin k → V ⊕ Fin k → Option E → ArcField V E
  | .inl u, .inl v, none => if u = v then 1 - fieldX (.inr u) else 0
  | .inl u, .inl v, some e => if D.tail e = u ∧ D.head e = v then -fieldX (.inl e) else 0
  | .inr p, .inl v, none => if v = i p then 1 else 0
  | .inl u, .inr p, none => if u = j p then 1 else 0
  | _, _, _ => 0

private theorem compatible_of_ne_zero {k : ℕ} (i j : Fin k → V) (x y : V ⊕ Fin k) (a : Option E)
    (h : slotCoeff D i j x y a ≠ 0) : compatible D i j x y a := by
  classical
  cases x <;> cases y <;> cases a <;> simp only [slotCoeff, compatible] at *
  all_goals first | contradiction | (by_contra hc; simp [hc] at h)

private abbrev border {k : ℕ} (χ : Character K) (i j : Fin k → V) :=
  Matrix.fromBlocks (fieldMatrix D K χ) (unitColumns V E j) (unitColumns V E i).transpose 0

private theorem border_entry {k} (χ : Character K) (i j : Fin k → V) (x y : V ⊕ Fin k) :
    border D K χ i j x y = ∑ a : Option E, slotCoeff D i j x y a *
      fieldCharacter (V := V) (E := E) K χ (slotGain D a) := by
  classical
  rw [Fintype.sum_option]
  cases x with
  | inr p => cases y <;> simp [border, unitColumns, slotCoeff, slotGain]
  | inl u =>
    cases y with
    | inr p => simp [border, unitColumns, slotCoeff, slotGain]
    | inl v =>
      change fieldMatrix D K χ u v = _
      rw [fieldMatrix_entry, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp only [slotCoeff, slotGain, AddChar.map_zero_eq_one, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : D.tail e = u ∧ D.head e = v <;> simp [h, fieldCharacter, constantHom, fieldConst, charValue]

private theorem sum_fieldCharacter [Fintype G] (g : G) (hg : g ∉ K) :
    ∑ χ : Character K, fieldCharacter (V := V) (E := E) K χ g = 0 := by
  classical
  change ∑ χ : Character K, constantHom V E (χ (g : G ⧸ K)) = 0
  rw [← map_sum, AddChar.sum_apply_eq_ite, if_neg (fun h ↦ hg ((QuotientAddGroup.eq_zero_iff g).mp h)), map_zero]

private theorem prod_fieldCharacter {I : Type*} [Fintype I] (χ : Character K) (f : I → G) :
    ∏ i, fieldCharacter (V := V) (E := E) K χ (f i) = fieldCharacter K χ (∑ i, f i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih, AddChar.map_add_eq_mul]

/-- Expand the bordered determinant by its permutation and by the arc chosen
in each row. All character dependence then lies in the total selected gain. -/
private theorem border_expansion {k : ℕ} (χ : Character K) (i j : Fin k → V) :
    (border D K χ i j).det = ∑ σ : Equiv.Perm (V ⊕ Fin k), ∑ pick : V ⊕ Fin k → Option E,
      ((Equiv.Perm.sign σ : ℤ) : ArcField V E) * (∏ x, slotCoeff D i j x (σ x) (pick x)) *
        fieldCharacter K χ (∑ x, slotGain D (pick x)) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [Matrix.transpose_apply, border_entry D K]
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro pick _
  rw [Finset.prod_mul_distrib, prod_fieldCharacter, mul_assoc]

private theorem weightedBorder [Fintype G] {k l : ℕ} {A B : Finset V}
    (i : Fin k → A) (j : Fin k → B) {q : G} (ho : ExteriorOmits D A B l K q) (hk : k ≤ l) :
    (∑ χ : Character K, fieldCharacter K χ (-q) *
      (border D K χ (fun p ↦ i p) (fun p ↦ j p)).det) = 0 := by
  classical
  simp_rw [border_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro σ _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro pick _
  let coeff (x : V ⊕ Fin k) := slotCoeff D (fun p ↦ i p) (fun p ↦ j p) x (σ x) (pick x)
  let g := ∑ x, slotGain D (pick x)
  let c := ((Equiv.Perm.sign σ : ℤ) : ArcField V E) * ∏ x, coeff x
  change (∑ χ : Character K, fieldCharacter K χ (-q) * (c * fieldCharacter K χ g)) = 0
  have ht (χ : Character K) :
      fieldCharacter K χ (-q) * (c * fieldCharacter K χ g) = c * fieldCharacter K χ (g - q) := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [ht]
  rw [← Finset.mul_sum]
  by_cases hc : ∀ x, coeff x ≠ 0
  · have hm := term_omits D K i j σ pick (fun x ↦ compatible_of_ne_zero D _ _ _ _ _ (hc x)) ho hk
    rw [sum_fieldCharacter K (V := V) (E := E) (g - q) hm, mul_zero]
  · obtain ⟨x, hx⟩ := not_forall.mp hc
    have hz : ∏ x, coeff x = 0 := Finset.prod_eq_zero (Finset.mem_univ x) (not_ne_iff.mp hx)
    simp [c, hz]

theorem weightedMinors [Fintype G] {A B : Finset V} {q : G}
    (ho : ExteriorOmits D A B (Fintype.card (G ⧸ K) - 1) K q) : WeightedMinors D K A B q := by
  classical
  intro k hk i j
  let a := i.trans (Function.Embedding.subtype (fun v ↦ v ∈ A))
  let b := j.trans (Function.Embedding.subtype (fun v ↦ v ∈ B))
  have h := weightedBorder D K i j ho hk
  change (∑ χ : Character K, fieldConst V E (charValue K χ (-q)) * (border D K χ a b).det) = 0 at h
  have hχ (χ : Character K) := (schurMinors D K χ).2.2 k a b
  change ∀ χ : Character K, (border D K χ a b).det = (-1 : ArcField V E) ^ k *
    (fieldMatrix D K χ).det * ((portMatrix D K χ A B).submatrix i j).det at hχ
  apply (mul_eq_zero.mp (show (-1 : ArcField V E) ^ k * _ = 0 from ?_)).resolve_left (by simp)
  rw [Finset.mul_sum, ← h]
  apply Finset.sum_congr rfl
  intro χ _
  rw [hχ]
  ring

end Weighted

/-- Use the same two projections for the vanishing minors, Menger cuts,
and vertex scales. Both cuts have size at most the rank of the difference. -/
private theorem cuts_of_rank (χ : Character K) {A B : Finset V} (hp : ExteriorPorts D A B)
    {δ : Partials V E} (hd : LiftsPDeriv δ) :
    ∃ X₁ X₂ : Finset V, RankCutCertificate D K χ A B δ X₁ X₂ ∧
      (X₁ ∪ X₂).card ≤ 2 * (rankDifference D K χ A B).rank ∧
      ∀ W : Walk D, W.start ∈ A → W.finish ∈ B → W.Avoids (X₁ ∪ X₂) →
        W.gain ∈ characterKernel K χ := by
  classical
  let Z := rankDifference D K χ A B
  obtain ⟨U, N, hZ⟩ := rank_factor Z
  obtain ⟨PA, hA, hU⟩ := projection_matrix U
  obtain ⟨PB, hB, hNt⟩ := projection_matrix N.transpose
  have hN : N * PB.transpose = 0 := by
    simpa using congrArg Matrix.transpose hNt
  have ann (e : E ⊕ V) : PA * Z.map (δ e) * PB.transpose = 0 :=
    (congrArg (fun M : Matrix A B (ArcField V E) ↦ PA * M.map (δ e) * PB.transpose) hZ).trans
      (projected_derivative_zero hU hN (δ e))
  have outer := fun e ↦ projected_outer_eq D K hd PA PB e (ann e)
  obtain ⟨hmA, hmB⟩ := projected_minors D K U N PA PB hA hB
  obtain ⟨X₁, hX₁, hsep₁⟩ := cut_of_vanishing D K (pathEvaluation D K) hmA
  obtain ⟨X₂, hX₂, hsep₂⟩ := cut_of_vanishing D K (pathEvaluation D K) hmB
  have ht := telescope_of_cut D K χ hp PA PB hsep₁ hsep₂ outer
  refine ⟨X₁, X₂, ⟨U, N, PA, PB, hZ, hA, hB, hU, hN, ?_, hmA, hmB, hX₁, hsep₁, hX₂, hsep₂, ht⟩,
    (Finset.card_union_le X₁ X₂).trans ?_, ?_⟩
  · intro e
    exact ⟨(congrArg (fun M : Matrix A B (ArcField V E) ↦ M.map (δ e)) hZ).trans (matrix_deriv_mul _ U N),
      ann e, outer e⟩
  · change X₁.card + X₂.card ≤ 2 * Z.rank
    omega
  · obtain ⟨_, hscale⟩ := ht
    intro W hs hf hv
    exact (hscale W hs hf hv).2.2.2.2

theorem exteriorCutLaw [Fintype G] {A B : Finset V} (hp : ExteriorPorts D A B)
    {δ : Partials V E} (hd : LiftsPDeriv δ) : ExteriorCutLaw D K A B δ := by
  classical
  intro q
  let d := Fintype.card (G ⧸ K)
  have cut (hw : WeightedMinors D K A B q) :
      ∃ χ : Character K, χ ≠ 1 ∧ (rankDifference D K χ A B).rank < d - 1 ∧
        ∃ X₁ X₂ : Finset V, RankCutCertificate D K χ A B δ X₁ X₂ ∧
          (X₁ ∪ X₂).card ≤ 2 * (d - 2) ∧
          ∀ W : Walk D, W.start ∈ A → W.finish ∈ B → W.Avoids (X₁ ∪ X₂) →
            W.gain ∈ characterKernel K χ := by
    obtain ⟨χ, hχ, hr⟩ := rankDrop D K A B q hw
    obtain ⟨X₁, X₂, hc, hsize, hwalk⟩ := cuts_of_rank D K χ hp hd
    change (rankDifference D K χ A B).rank < d - 1 at hr
    exact ⟨χ, hχ, hr, X₁, X₂, hc, by omega, hwalk⟩
  refine ⟨weightedMinors D K, cut, ?_⟩
  intro ho access
  obtain ⟨χ, hχ, _, X₁, X₂, _, hsize, hwalk⟩ := cut (weightedMinors D K ho)
  obtain ⟨hsub, hproper⟩ := (characterLaw K).2.2 χ hχ
  have hdG : d ≤ Fintype.card G :=
    Fintype.card_le_of_surjective _ (QuotientAddGroup.mk'_surjective K)
  obtain ⟨W, hs, hf, hv, hg⟩ := access (X₁ ∪ X₂) (by omega) (characterKernel K χ) hsub hproper
  exact hg (hwalk W hs hf hv)

end GroupOptimization.GainGraphs
end
