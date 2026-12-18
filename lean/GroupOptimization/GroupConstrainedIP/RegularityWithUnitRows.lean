import GroupOptimization.GroupConstrainedIP.Programs.RowPrograms
import GroupOptimization.GroupConstrainedIP.Lemmas.RegularityWithUnitRows
import GroupOptimization.GroupConstrainedIP.BoundedRankError
import GroupOptimization.GroupConstrainedIP.ConstraintsBoundedOnCircuitDirections

/-!
# Theorem 13.1. Regularity with unit rows after deletions of bounded rank

Claim 13.A finds the two deletion masks. Corollary E.4 restricts the graph
of A to a finite box and saves an improving direction when needed.
On the retained rectangle, the identity basis makes normalization trivial.
Theorem 1.6 and Claim 12.A then identify the unit blocks and bound the
rank of the remaining error.

The search enumerates attainable readings of a row basis of the error.
Lemma 12.2 bounds these rows on circuit directions, so Corollary 10.4
solves each translated problem. The final comparison uses the working cost.
All three subroutines run on the same integer machine.
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix

open Polyhedra Deleted Circuits FiniteBox Certificates
open scoped Classical

variable {p n : ℕ}


/-! ### Unit blocks on the retained rectangle -/

local notation "graphM" => RowProgram.graph

private def regularityWithUnitRows_aux_unit (z : ℤ) : ℤ := if |z| = 1 then z else 0

private theorem regularityWithUnitRows_aux_sign (z : ℤ) :
    (if (z : ℚ) < 0 then -1 else if (z : ℚ) = 0 then 0 else 1 : ℤ) =
      (if z < 0 then -1 else if z = 0 then 0 else 1) := by
  simp

private theorem regularityWithUnitRows_aux_core {Δ : ℕ} {A : Mat ℤ p n} (ha : AllMinors A Δ)
    (hg : Regular.RegularRows (overQ (graphM A))) :
    let B := A.map regularityWithUnitRows_aux_unit
    TotallyUnimodular B ∧ (overQ (A - B)).rank ≤ Δ - 1 ∧
    ∃ (u : Fin p → ℕ) (t : Fin n → ℕ), ∀ i j,
      B i j = if u i = t j then A i j else 0 := by
  let M := graphM A
  let r := Fin.castAdd p (n := n)
  have hb : M.submatrix r id = 1 := by ext; simp [M,r,RowProgram.graph]
  have hq : (overQ M).submatrix r id = 1 := by
    ext i j
    simp [overQ,M,r,RowProgram.graph,Matrix.one_apply]
  have hd : (M.submatrix r id).det ≠ 0 := by simp [hb]
  have he : Regular.normalize (overQ M) r = overQ M := by
    simp [Regular.normalize,hq]
  have hs := (scalingTest.1 (overQ M) r (by simp [hq])).mp hg
  have ht := blockStructure M r hg hd
  have hr := (boundedRankError M hg r hd).2
  rw [he] at hs ht hr
  obtain ⟨htu,u,t,sc⟩ := hs
  obtain ⟨blocks,_,tu⟩ := ht u t sc htu
  let B := A.map regularityWithUnitRows_aux_unit
  let f : Fin p → Fin (n+p) := Fin.natAdd n
  have eq : (Regular.unitPart (overQ M)).submatrix f id = overQ B := by
    ext i j
    simp [B,f,M,Regular.unitPart,overQ,RowProgram.graph,regularityWithUnitRows_aux_unit,← Int.cast_abs]
  have sign : (signMatrix (Regular.unitPart (overQ M))).submatrix f id = B := by
    ext i j
    have v := congrFun (congrFun eq i) j
    change Regular.unitPart (overQ M) (f i) j = (B i j : ℚ) at v
    simp only [submatrix_apply, id_eq, signMatrix, of_apply,v, regularityWithUnitRows_aux_sign,B,map_apply,regularityWithUnitRows_aux_unit]
    by_cases hz : |A i j| = 1
    · rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)] at hz
      rcases hz with h|h <;> norm_num [h]
    simp [hz]
  refine ⟨?_, ?_, ?_⟩
  · change TotallyUnimodular B
    rw [← sign]
    exact tu.submatrix _ _
  · have count : (Regular.integerMagnitudes M).card ≤ Δ := by
      have sub : Regular.integerMagnitudes M ⊆ Finset.Icc 1 Δ := by
        intro z hz
        obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hz
        obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn,RowProgram.graph_minors ha _ g id⟩
      simpa using Finset.card_le_card sub
    have er : overQ (A - B) = (overQ M - Regular.unitPart (overQ M)).submatrix f id := by
      change _ = (overQ M).submatrix f id - (Regular.unitPart (overQ M)).submatrix f id
      rw [eq]
      ext i j
      simp [overQ,M,f,RowProgram.graph]
    rw [er]
    exact (rank_submatrix_le _ _ _).trans (hr.trans (Nat.sub_le_sub_right count _))
  refine ⟨fun i ↦ Encodable.encode (u (f i)), fun j ↦ Encodable.encode (t j),fun i j ↦ ?_⟩
  change B i j = _
  rw [← sign, submatrix_apply, id_eq, blocks]
  simp only [Encodable.encode_injective.eq_iff]
  split_ifs with h
  · have w := sc.2.2 (f i) j
    rw [h,div_self (sc.2.1 j).ne',one_mul] at w
    apply Int.cast_injective (α := ℚ)
    rw [← w]
    simp [M,f,overQ,RowProgram.graph]
  rfl

private theorem regularityWithUnitRows_aux_reindex {ι κ : Type} {A : Matrix ι κ ℤ}
    (h : Regular.RegularRows (overQ A)) (f : Fin p ≃ ι) (g : Fin n ≃ κ) :
    Regular.RegularRows (overQ (A.submatrix f g)) := by
  obtain ⟨s,T,ht,hT⟩ := h
  let e := LinearEquiv.funCongrLeft ℚ ℚ g
  refine ⟨s,T.submatrix f id,ht.submatrix _ _,fun S ↦ ?_⟩
  change LinearIndepOn ℚ (e.toLinearMap ∘ ((overQ A).row ∘ f)) S ↔
    LinearIndepOn ℚ ((overQ T).row ∘ f) S
  rw [e.toLinearMap.linearIndepOn_iff_of_injOn e.injective.injOn,
      linearIndepOn_equiv,linearIndepOn_equiv,hT]

private theorem regularityWithUnitRows_aux_rect {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {Δ : ℕ} {A : Matrix ι κ ℤ} (ha : AllMinors A Δ)
    (hg : Regular.RegularRows (overQ ((1 : Matrix κ κ ℤ).fromRows A))) :
    let B := A.map regularityWithUnitRows_aux_unit
    TotallyUnimodular B ∧ (overQ (A - B)).rank ≤ Δ - 1 ∧
    ∃ (u : ι → ℕ) (t : κ → ℕ), ∀ i j, B i j = if u i = t j then A i j else 0 := by
  let f := (Fintype.equivFin ι).symm
  let g := (Fintype.equivFin κ).symm
  let e := finSumFinEquiv.symm.trans (Equiv.sumCongr g f)
  have he : ((1 : Matrix κ κ ℤ).fromRows A).submatrix e g = graphM (A.submatrix f g) := by
    ext i j
    induction i using Fin.addCases <;> simp [e,RowProgram.graph,Matrix.one_apply]
  have h := regularityWithUnitRows_aux_reindex hg e g
  rw [he] at h
  obtain ⟨ht,hr,u,t,hb⟩ := regularityWithUnitRows_aux_core (Extra.sub ha f g) h
  have tu := ht.submatrix f.symm g.symm
  change TotallyUnimodular (((A.map regularityWithUnitRows_aux_unit).submatrix f g).submatrix f.symm g.symm) at tu
  change ((overQ (A - A.map regularityWithUnitRows_aux_unit)).submatrix f g).rank ≤ Δ - 1 at hr
  rw [rank_submatrix] at hr
  refine ⟨?_,hr,u ∘ f.symm,t ∘ g.symm,?_⟩
  · simpa [submatrix_submatrix] using tu
  intro i j
  simpa using hb (f.symm i) (g.symm j)

private theorem regularityWithUnitRows_aux_rank_sum (M N : Mat ℚ p n) :
    (M + N).rank ≤ M.rank + N.rank := by
  simp only [Matrix.rank]
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  rw [mulVecLin_apply, add_mulVec]
  exact Submodule.mem_sup.mpr ⟨M *ᵥ x, ⟨x,rfl⟩, N *ᵥ x, ⟨x,rfl⟩, rfl⟩

private theorem regularityWithUnitRows_aux_rank_cols {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℚ) (S : Finset κ) (h : ∀ i j, j ∉ S → M i j = 0) :
    M.rank ≤ (M.submatrix id (Subtype.val : S → κ)).rank := by
  rw [rank_eq_finrank_span_cols,rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  by_cases hj : j ∈ S
  · exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  rw [show M.col j = 0 from funext fun i ↦ h i j hj]
  exact Submodule.zero_mem _

private theorem regularityWithUnitRows_aux_rank_rect (M : Mat ℚ p n) (R : Finset (Fin p)) (S : Finset (Fin n))
    (hr : ∀ i j, i ∉ R → M i j = 0) (hs : ∀ i j, j ∉ S → M i j = 0) :
    M.rank ≤ (M.submatrix (Subtype.val : R → Fin p) (Subtype.val : S → Fin n)).rank := by
  rw [← rank_transpose]
  apply (regularityWithUnitRows_aux_rank_cols Mᵀ R (fun i j ↦ hr j i)).trans
  rw [← rank_transpose]
  exact regularityWithUnitRows_aux_rank_cols (M.submatrix (Subtype.val : R → Fin p) id) S (fun i j ↦ hs i j)

private def regularityWithUnitRows_aux_part (A : Mat ℤ p n) (J : Finset (Fin n)) (R : Finset (Fin p)) :
    Mat ℤ p n := Matrix.of fun i j ↦
  if i ∈ R ∨ j ∈ J then 0 else regularityWithUnitRows_aux_unit (A i j)

section
variable {A : Mat ℤ p n} {J : Finset (Fin n)} {R : Finset (Fin p)} {Δ h k : ℕ}

/-- The three rank contributions come from the deleted columns, the deleted
rows on the remaining columns, and the retained rectangle. The scale classes
start at two, reserving zero for the deleted columns and one for the deleted
rows. Each identity row receives its own column's class. -/
private theorem regularityWithUnitRows_aux_split (ha : AllMinors A Δ)
    (hg : RegularDeletionWitness A h k J R) :
    let B := regularityWithUnitRows_aux_part A J R
    TotallyUnimodular (graphM B) ∧ (overQ (A - B)).rank ≤ h+k+(Δ-1) ∧
    (∀ i j, |(A - B) i j| ≤ (Δ : ℤ)) ∧
    ∃ (u : Fin p → ℕ) (t : Fin n → ℕ), ∀ i j, B i j = if u i = t j then A i j else 0 := by
  let B := regularityWithUnitRows_aux_part A J R
  let C := Near.restrict A Rᶜ Jᶜ
  obtain ⟨ht,hr,u,t,blocks⟩ := regularityWithUnitRows_aux_rect (A := C) (Extra.sub ha _ _) hg.2.2
  have erec : Near.restrict B Rᶜ Jᶜ = C.map regularityWithUnitRows_aux_unit := by
    ext i j
    have hi := Finset.mem_compl.mp i.property
    have hj := Finset.mem_compl.mp j.property
    simp [Near.restrict,C,B,regularityWithUnitRows_aux_part,hi,hj]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← erec] at ht
    let D := B.submatrix id (Subtype.val : ↥(Jᶜ) → Fin n)
    have hd : AllMinors D 1 := by
      apply Extra.with_zero_rows (Extra.tu_all ht)
      intro i
      by_cases hi : i ∈ R
      · exact Or.inr (by ext; simp [D,B,regularityWithUnitRows_aux_part,hi])
      exact Or.inl ⟨⟨i,Finset.mem_compl.mpr hi⟩,rfl⟩
    have hb : AllMinors Bᵀ 1 := by
      apply Extra.with_zero_rows (Extra.transpose hd)
      intro j
      by_cases hj : j ∈ J
      · exact Or.inr (by ext; simp [B,regularityWithUnitRows_aux_part,hj])
      exact Or.inl ⟨⟨j,Finset.mem_compl.mpr hj⟩,rfl⟩
    have ht' : AllMinors B 1 := Extra.transpose hb
    intro d f g _ _
    apply (Affine.sign_iff_abs_le _).mpr
    have := RowProgram.graph_minors ht' d f g
    rw [← Int.natCast_natAbs]
    exact_mod_cast this
  · let X : Mat ℚ p n := Matrix.of fun i j ↦ if j ∈ J then A i j else 0
    let Y : Mat ℚ p n := Matrix.of fun i j ↦ if i ∈ R ∧ j ∉ J then A i j else 0
    let Z := overQ (A-B) - X - Y
    have hx : X.rank ≤ h := by
      refine (regularityWithUnitRows_aux_rank_cols X J (by intros; simp_all only [X,of_apply,ite_false])).trans ?_
      rw [show X.submatrix id (Subtype.val : J → Fin n) =
          overQ (A.submatrix id (Subtype.val : J → Fin n)) by ext; simp [X,overQ]]
      exact hg.1
    have hy : Y.rank ≤ k := by
      apply (regularityWithUnitRows_aux_rank_rect Y R Jᶜ (by intro i j hi; simp [Y,hi])
        (by intro i j hj; simp [Y,show j ∈ J by simpa using hj])).trans
      rw [show Y.submatrix (Subtype.val : R → Fin p) (Subtype.val : ↥(Jᶜ) → Fin n) =
          overQ (Near.restrict A R Jᶜ) by
        ext i j
        simp [Y,overQ,Near.restrict,Finset.mem_compl.mp j.property]]
      exact hg.2.1
    have hz : Z.rank ≤ Δ-1 := by
      have row (i j) (hi : i ∉ Rᶜ) : Z i j = 0 := by
        by_cases hj : j ∈ J <;> simp [Z,overQ,X,Y,B,regularityWithUnitRows_aux_part,hj,show i ∈ R by simpa using hi]
      have col (i j) (hj : j ∉ Jᶜ) : Z i j = 0 := by
        simp [Z,overQ,X,Y,B,regularityWithUnitRows_aux_part,show j ∈ J by simpa using hj]
      refine (regularityWithUnitRows_aux_rank_rect Z Rᶜ Jᶜ row col).trans ?_
      rw [← erec] at hr
      convert hr using 2
      ext i j
      simp [Z,X,Y,C,Near.restrict,overQ,Finset.mem_compl.mp j.property,
        Finset.mem_compl.mp i.property]
    change (overQ (A-B)).rank ≤ _
    rw [show overQ (A-B) = X+Y+Z by unfold Z; abel]
    exact (regularityWithUnitRows_aux_rank_sum _ _).trans
      (Nat.add_le_add ((regularityWithUnitRows_aux_rank_sum _ _).trans (Nat.add_le_add hx hy)) hz)
  · intro i j
    have ha' := ha 1 (fun _ ↦ i) (fun _ ↦ j)
    rw [det_fin_one,submatrix_apply] at ha'
    simp only [Matrix.sub_apply,regularityWithUnitRows_aux_part,of_apply,regularityWithUnitRows_aux_unit]
    have hi : |A i j| ≤ (Δ : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast ha'
    split_ifs <;> simp [hi]
  refine ⟨fun i ↦ if hi : i ∈ Rᶜ then u ⟨i,hi⟩ + 2 else 1,
    fun j ↦ if hj : j ∈ Jᶜ then t ⟨j,hj⟩ + 2 else 0, ?_⟩
  intro i j
  by_cases hi : i ∈ R
  · by_cases hj : j ∈ J <;> simp [regularityWithUnitRows_aux_part,hi,hj]
  by_cases hj : j ∈ J
  · simp [regularityWithUnitRows_aux_part,hi,hj]
  have e := blocks ⟨i,Finset.mem_compl.mpr hi⟩ ⟨j,Finset.mem_compl.mpr hj⟩
  simpa [regularityWithUnitRows_aux_part,hi,hj,C,Near.restrict] using e

end

/-! ### Circuit directions and the error rows -/

private theorem regularityWithUnitRows_aux_graph_mul (B : Mat ℤ p n) (x : Vec ℤ n) :
    graphM B *ᵥ x = Fin.append x (B *ᵥ x) := by
  ext i
  induction i using Fin.addCases <;> simp [RowProgram.graph,mulVec,dotProduct,Matrix.one_apply]

private theorem regularityWithUnitRows_aux_full (B : Mat ℤ p n) : (overQ (graphM B)).rank = n := by
  have e : (overQ (graphM B)).submatrix (Fin.castAdd p) id = (1 : Mat ℚ n n) := by
    ext i j
    simp [RowProgram.graph,overQ,Matrix.one_apply]
  apply le_antisymm (by simpa using (overQ (graphM B)).rank_le_card_width)
  simpa only [e,rank_one,Fintype.card_fin] using
    (overQ (graphM B)).rank_submatrix_le (Fin.castAdd p (n := n)) id

private theorem regularityWithUnitRows_aux_activity {A B : Mat ℤ p n} {Δ : ℕ}
    (ha : AllMinors A Δ) (ht : TotallyUnimodular (graphM B))
    (hb : ∃ (u : Fin p → ℕ) (t : Fin n → ℕ), ∀ i j, B i j = if u i = t j then A i j else 0)
    (v : Vec ℤ n) (hv : IndexedCircuitDirection (graphM B) v) (i : Fin p) :
    |((A - B) *ᵥ v) i| ≤ ((Δ+1 : ℕ) : ℤ) := by
  obtain ⟨u,t,he⟩ := hb
  let M := overQ (graphM A)
  have sub (i j) : (graphM B i j : ℚ) = if Fin.append t u i = t j then M i j else 0 := by
    induction i using Fin.addCases with
    | left l =>
      by_cases h : l = j <;> simp [M,overQ,RowProgram.graph,h]
    | right l => simp [M,overQ,RowProgram.graph,he]
  have unit (j) : ∃ i, M i = (1 : Mat ℚ n n) j ∧ Fin.append t u i = t j := by
    refine ⟨Fin.castAdd p j,?_,Fin.append_left ..⟩
    ext l
    simp [M,overQ,RowProgram.graph,Matrix.one_apply]
  have h := (circuitsOnEachBlock M (graphM B) (Fin.append t u) t ht sub unit v hv).2 (Fin.natAdd n i)
  have er : M.map (Rat.castHom ℝ) = realMat (graphM A) := by
    ext
    simp [M,overQ,realMat]
  rw [er] at h
  have hm : μ (columns (graphM A)) ≤ Δ := minorHeight (RowProgram.graph_minors ha)
  have hz : ((M - overQ (graphM B)) *ᵥ intVec ℚ v) (Fin.natAdd n i) =
      (((A-B) *ᵥ v) i : ℚ) := by
    simp [M,overQ,RowProgram.graph,mulVec,dotProduct,intVec]
  rw [hz] at h
  have hh : |(((A-B) *ᵥ v) i : ℚ)| ≤ (Δ : ℚ) + 1 :=
    h.trans (add_le_add_left (Nat.cast_le.mpr hm) _)
  exact_mod_cast hh

/-! ### Enumerating the values of an error basis

Store a point of the finite box with each attainable basis reading and label.
It gives the entire integral shift by multiplication. No nonintegral shifts
are proposed. The remaining row intervals are enforced in the trial. -/

private def regularityWithUnitRows_aux_basis (E : Mat ℤ p n) :=
  E.submatrix (Greedy.order (overQ E) ∅ rfl) id

private theorem regularityWithUnitRows_aux_determines (E : Mat ℤ p n) (x y : Vec ℤ n)
    (h : regularityWithUnitRows_aux_basis E *ᵥ x = regularityWithUnitRows_aux_basis E *ᵥ y) :
    E *ᵥ x = E *ᵥ y := by
  let M := overQ E
  let f := Greedy.order M ∅ rfl
  have span (i) : M i ∈ Submodule.span ℚ (Set.range (M ∘ f)) := by
    erw [Set.range_comp,(Greedy.order_spec M ∅ rfl).1]
    exact (Greedy.scan_spec M (List.finRange p) (Greedy.basis_spec M ∅).2.1).2.2.2 i
      (List.mem_finRange i)
  have he : overQ (regularityWithUnitRows_aux_basis E) *ᵥ (intVec ℚ x - intVec ℚ y) = 0 := by
    erw [mulVec_sub,← cast_mulVec,← cast_mulVec,h,sub_self]
  have hz : overQ E *ᵥ (intVec ℚ x - intVec ℚ y) = 0 := by
    ext i
    apply Deleted.span_zero _ (span i)
    rintro _ ⟨j,rfl⟩
    exact congrFun he j
  rw [mulVec_sub,sub_eq_zero,overQ,← cast_mulVec,← cast_mulVec] at hz
  exact funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun hz i)

private def regularityWithUnitRows_aux_table (E : Mat ℤ p n) (B : Deleted.Box p n) (D : ℕ) :=
  (Window.mk B.l B.u).table (B.widthIndex D) (Window.effect (regularityWithUnitRows_aux_basis E) B.L.γ) B.c.val

private abbrev regularityWithUnitRows_aux_base (T E : Mat ℤ p n) (B : Deleted.Box p n) (v : Vec ℤ n) :
    RowIntervalProblem :=
  ⟨n+p,n,B.L,graphM T,some ∘ Fin.append B.l (B.a - E *ᵥ v),
    some ∘ Fin.append B.u (B.b - E *ᵥ v),B.c⟩

private abbrev regularityWithUnitRows_aux_eqns (E : Mat ℤ p n) (v : Vec ℤ n) : AdditionalRows n :=
  let W := regularityWithUnitRows_aux_basis E
  ⟨(overQ E).rank,W,some ∘ (W *ᵥ v),some ∘ (W *ᵥ v)⟩

private def regularityWithUnitRows_aux_trial (T E : Mat ℤ p n) (B : Deleted.Box p n) (v : Vec ℤ n) :=
  (regularityWithUnitRows_aux_eqns E v).input (regularityWithUnitRows_aux_base T E B v).input

private theorem regularityWithUnitRows_aux_fixed (l u x : Vec ℤ n) :
    Within (some ∘ l) (some ∘ u) x ↔ l ≤ x ∧ x ≤ u := by
  simp [Within,Pi.le_def]

private theorem regularityWithUnitRows_aux_trial_iff (A T : Mat ℤ p n) (B : Deleted.Box p n) (v x : Vec ℤ n) :
    let E := A-T
    let I := regularityWithUnitRows_aux_base T E B v
    Within I.lower I.upper (I.T *ᵥ x) ∧ (regularityWithUnitRows_aux_eqns E v).Allows x ∧ evaluate B.L.γ x = B.L.r ↔
      RowProgram.allowed A B x ∧ E *ᵥ x = E *ᵥ v := by
  let E := A-T
  have iff : (regularityWithUnitRows_aux_eqns E v).Allows x ↔ E *ᵥ x = E *ᵥ v := by
    unfold AdditionalRows.Allows regularityWithUnitRows_aux_eqns
    rw [regularityWithUnitRows_aux_fixed]
    refine ⟨fun h ↦ regularityWithUnitRows_aux_determines E _ _ (le_antisymm h.2 h.1),fun h ↦ ?_⟩
    have h' : regularityWithUnitRows_aux_basis E *ᵥ x = regularityWithUnitRows_aux_basis E *ᵥ v :=
      funext fun i ↦ congrFun h (Greedy.order (overQ E) ∅ rfl i)
    exact ⟨h'.ge,h'.le⟩
  change (Within _ _ (graphM T *ᵥ x) ∧ (regularityWithUnitRows_aux_eqns E v).Allows x ∧ _) ↔ _
  rw [iff]
  by_cases he : E *ᵥ x = E *ᵥ v
  · have ea : T *ᵥ x + E *ᵥ v = A *ᵥ x := by
      rw [← he,← add_mulVec,show T + E = A by unfold E; abel]
    unfold E at ea he ⊢
    simp only [regularityWithUnitRows_aux_graph_mul,regularityWithUnitRows_aux_fixed,
      RowProgram.allowed,Pi.le_def,Fin.forall_fin_add,
      Fin.append_left,Fin.append_right,Pi.sub_apply,sub_le_iff_le_add,le_sub_iff_add_le,
      ← Pi.add_apply,ea,he,forall_and]
    tauto
  unfold E at he ⊢
  simp [he]

private def regularityWithUnitRows_aux_raw (x : Option (Vec ℤ n)) : Value :=
  Value.ipAnswer (match x with | none => Answer.infeasible | some y => Answer.optimal y)

private theorem regularityWithUnitRows_aux_trial_ok (A T : Mat ℤ p n) (B : Deleted.Box p n) (v : Vec ℤ n)
    (a : Answer n) (ha : (regularityWithUnitRows_aux_base T (A-T) B v).Correct (regularityWithUnitRows_aux_eqns (A-T) v) a) :
    ∃ x, Value.ipAnswer a = regularityWithUnitRows_aux_raw x ∧
      RowProgram.best (fun y ↦ RowProgram.allowed A B y ∧ (A-T) *ᵥ y = (A-T) *ᵥ v) B.c x := by
  cases a with
  | infeasible =>
    exact ⟨none,rfl,fun _ h ↦ by contradiction,
      fun y hy ↦ (ha y ((regularityWithUnitRows_aux_trial_iff A T B v y).mpr hy)).elim⟩
  | optimal x =>
    refine ⟨some x,rfl,?_,fun y hy ↦ ⟨x,rfl,ha.2 y ((regularityWithUnitRows_aux_trial_iff A T B v y).mpr hy)⟩⟩
    rintro y h
    cases h
    exact (regularityWithUnitRows_aux_trial_iff A T B v x).mp ha.1
  | unbounded x d =>
    have hd := ha.2.1.1
    have h0 : graphM T *ᵥ d = 0 := by
      ext i
      exact le_antisymm (hd.2 i _ rfl) (hd.1 i _ rfl)
    have e : d = 0 := by
      rw [regularityWithUnitRows_aux_graph_mul] at h0
      exact funext fun i ↦ by simpa using congrFun h0 (i.castAdd p)
    have hneg : evaluate B.c.val d < 0 := ha.2.2
    simp [e,evaluate] at hneg

private theorem regularityWithUnitRows_aux_combine {A T : Mat ℤ p n} {B : Deleted.Box p n} {Δ : ℕ}
    (hw : B.WidthBound Δ)
    (v : Fin (regularityWithUnitRows_aux_table (A-T) B Δ).length → Option (Vec ℤ n))
    (ht : ∀ i, RowProgram.best (fun y ↦ RowProgram.allowed A B y ∧
      (A-T) *ᵥ y = (A-T) *ᵥ (regularityWithUnitRows_aux_table (A-T) B Δ).get i) B.c (v i)) :
    RowProgram.best (RowProgram.allowed A B) B.c (RowProgram.min B.c v) := by
  have h := RowProgram.min_spec B.c v
  constructor
  · intro x hx
    obtain ⟨i,hi⟩ := h.1 x hx
    exact ((ht i).1 x hi).1
  intro y hy
  let W := Window.mk B.l B.u
  have hs : W.Short (B.widthIndex Δ) := hw.1
  obtain ⟨z,hz,he,_⟩ := (Window.table_correct (Window.effect (regularityWithUnitRows_aux_basis (A-T)) B.L.γ)
    B.c.val hs).2.2 y hy.1
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
  have eq : (A-T) *ᵥ z = (A-T) *ᵥ y :=
    regularityWithUnitRows_aux_determines _ _ _ ((Window.effect_eq ..).mp he).1
  obtain ⟨x,hx,hxy⟩ := (ht i).2 y ⟨hy,eq.symm.trans (congrArg _ hi.symm)⟩
  obtain ⟨w,hw',hwx⟩ := h.2 x ⟨i,hx⟩
  exact ⟨w,hw',hwx.trans hxy⟩

private structure regularityWithUnitRows_aux_Group where
  G : Type
  add : AddCommGroup G
  finite : Fintype G

attribute [local instance] regularityWithUnitRows_aux_Group.add regularityWithUnitRows_aux_Group.finite

local notation "NearGroup" => regularityWithUnitRows_aux_Group
local notation "NearRuns" => RowProgram.uniform
local notation "NearEnv" => RowProgram.env
local notation "NearData" => RowProgram.Data

private def regularityWithUnitRows_aux_pack (T E : Mat ℤ p n) (B : Deleted.Box p n) : Value :=
  .pair (.pair (.integerMatrix T) (.integerMatrix E)) (.pair B.L.input (.pair (.fractions B.c)
    (.pair (.pair (.integerVector B.l) (.integerVector B.u))
      (.pair (.integerVector B.a) (.integerVector B.b)))))

section
variable {Ω : Type 1} {p n : Ω → ℕ} {D : Env Ω}
  {A T E : ∀ u, Mat ℤ (p u) (n u)} {B : ∀ u, Deleted.Box (p u) (n u)}
  {v : ∀ u, Vec ℤ (n u)} {g : Ω → NearGroup} {x : Ω → Value}

private theorem regularityWithUnitRows_aux_ends {v : ∀ u, Vec ℤ (n u)}
    (hv : SP D (fun u ↦ .integerVector (v u))) :
    SP D (fun u ↦ .ends (some ∘ v u)) := by
  refine hv.len.vec fun F l hi ↦ ?_
  exact (Run.yes F).both ((hv.pull l).get (i := fun i ↦ i.2) hi)

private theorem regularityWithUnitRows_aux_minus {v w : ∀ u, Vec ℤ (n u)}
    (hv : SP D (fun u ↦ .integerVector (v u))) (hw : SP D (fun u ↦ .integerVector (w u))) :
    SP D (fun u ↦ .integerVector (v u - w u)) := by
  refine hv.len.vector fun _ l hi ↦ ?_
  exact (((hv.pull l).entry hi).subQ ((hw.pull l).entry hi)).congr fun _ ↦ by simp

private theorem regularityWithUnitRows_aux_matrix (ha : SP D (fun u ↦ .integerMatrix (A u)))
    (hn : SP D (fun u ↦ .idx (n u))) :
    SP D (fun u ↦ .integerMatrix (graphM (A u))) := by
  have one : SP D (fun u ↦ .integerMatrix (1 : Mat ℤ (n u) (n u))) :=
    hn.identityMatrix.congr fun u ↦ congrArg Value.mat (show _ = overQ (1 : Mat ℤ (n u) (n u)) by
      ext; simp [overQ,Matrix.one_apply])
  exact stackProgram one ha

private theorem regularityWithUnitRows_aux_basis_code (he : SP D (fun u ↦ .integerMatrix (E u))) :
    SP D (fun u ↦ .integerMatrix (regularityWithUnitRows_aux_basis (E u))) := by
  have a : SP D (fun u ↦ .mat (overQ (E u))) := he
  have b := a.greedyOrder a.len.empty (r := fun u ↦ (overQ (E u)).rank) (fun _ ↦ rfl)
  refine b.len.vec fun _ l hi ↦ ?_
  exact (he.pull l).get (i := fun i ↦ Greedy.order (overQ (E i.1)) ∅ rfl i.2)
    ((b.pull l).indexAt hi)

private theorem regularityWithUnitRows_aux_trial_code
    (h : SP D (fun u ↦ .pair (regularityWithUnitRows_aux_pack (T u) (E u) (B u)) (.heights (v u)))) :
    SP D (fun u ↦ regularityWithUnitRows_aux_trial (T u) (E u) (B u) (v u)) := by
  have m := regularityWithUnitRows_aux_matrix h.fst.fst.fst h.snd.len
  have z := h.fst.fst.snd.matrixVecZ h.snd
  have b := h.fst.snd.snd.snd
  have l := regularityWithUnitRows_aux_ends (appendProgram b.fst.fst (regularityWithUnitRows_aux_minus b.snd.fst z))
  have r := regularityWithUnitRows_aux_ends (appendProgram b.fst.snd (regularityWithUnitRows_aux_minus b.snd.snd z))
  have w := regularityWithUnitRows_aux_basis_code h.fst.fst.snd
  have e := regularityWithUnitRows_aux_ends (w.matrixVecZ h.snd)
  exact (h.fst.snd.fst.both (m.both (l.both (r.both h.fst.snd.snd.fst)))).both
    (w.both (e.both e))

private theorem regularityWithUnitRows_aux_table_code {Δ b : ℕ}
    (h : SP D (fun u ↦ regularityWithUnitRows_aux_pack (T u) (E u) (B u)))
    (hs : ∀ u, D.oracle u = silent)
    (hr : ∀ u, (overQ (E u)).rank ≤ b) (he : ∀ u i j, |E u i j| ≤ (Δ : ℤ))
    (hw : ∀ u, (B u).WidthBound Δ) :
    ISP D (fun u ↦ .list .heights (regularityWithUnitRows_aux_table (E u) (B u) Δ)) := by
  have w := h.snd.snd.snd.fst
  have hl := h.snd.fst
  have r := (((Run.const D 2).mul (w.fst.len.add h.fst.snd.len)).mul hl.fst.len).mul
    (Run.const D Δ)
  refine ISP.windowTable (W := fun u ↦ ⟨(B u).l,(B u).u⟩) (h := b)
    hs hl (regularityWithUnitRows_aux_basis_code h.fst.snd) w r h.snd.snd.fst (.const Δ) ?_ ?_ (fun u ↦ (hw u).1)
  · intro u
    exact (rank_le_card_height _).trans (by simpa using hr u)
  intro u i j
  exact he u _ j

private theorem regularityWithUnitRows_aux_point {a : ∀ u, Option (Vec ℤ (n u))}
    (hn : SP D (fun u ↦ .idx (n u))) (ha : SP D (fun u ↦ regularityWithUnitRows_aux_raw (a u))) :
    SP D (fun u ↦ RowProgram.ans (a u)) := by
  let tail := fun u ↦ match a u with
    | some v => Value.pair (.bit false) (.integerVector v)
    | none => .bit false
  have h : SP D (fun u ↦ .pair (.bit (a u).isSome) (tail u)) := by
    refine ha.congr fun u ↦ ?_
    unfold tail
    cases a u <;> rfl
  refine h.fst.holds.branchOn ?_ ?_
  · intro F l
    have v : SP F (fun u ↦ .pair (.bit false) (.integerVector ((a u.1).getD 0))) := by
      refine (h.snd.pull l).congr fun i ↦ ?_
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp i.2
      simp [tail,hx]
    exact (h.fst.pull l).both v.snd
  intro F l
  refine ((Run.no F).both (hn.zeroHeights.pull l)).congr fun i ↦ ?_
  rw [Option.not_isSome_iff_eq_none.mp i.2]
  rfl

/-- Call Corollary 10.4 on one translated instance, retaining only its finite answer. -/
private theorem regularityWithUnitRows_aux_one {Δ b : ℕ}
    (iso : ∀ u, (B u).L.G ≃+ (g u).G) (ha : ∀ u, AllMinors (A u) Δ)
    (ht : ∀ u, TotallyUnimodular (graphM (T u)))
    (hr : ∀ u, (overQ (A u - T u)).rank ≤ b)
    (blocks : ∀ u, ∃ (s : Fin (p u) → ℕ) (t : Fin (n u) → ℕ), ∀ i j,
      T u i j = if s i = t j then A u i j else 0)
    (hx : ∀ u, x u = .pair (regularityWithUnitRows_aux_pack (T u) (A u - T u) (B u)) (.heights (v u))) :
    ∃ ans : ∀ u, Option (Vec ℤ (n u)), NearRuns g x (fun u ↦ RowProgram.ans (ans u)) ∧
      ∀ u, RowProgram.best (fun y ↦ RowProgram.allowed (A u) (B u) y ∧
        (A u-T u) *ᵥ y = (A u-T u) *ᵥ v u) (B u).c (ans u) := by
  let E := fun u ↦ A u - T u
  let I := fun u ↦ regularityWithUnitRows_aux_base (T u) (E u) (B u) (v u)
  let Q := fun u ↦ regularityWithUnitRows_aux_eqns (E u) (v u)
  let query := fun u ↦ (Q u).input (I u).input
  let sz := fun u ↦ (I u).size + (Q u).count
  have arg : SP (NearEnv query) query := Run.arg _
  have size : Time (fun u ↦ (query u).words) sz :=
    ((arg.fst.snd.fst.len.idx_time.add arg.fst.snd.snd.snd.snd.fst.len.idx_time).add
      arg.fst.fst.fst.len.idx_time).add arg.snd.fst.len.idx_time
  obtain ⟨q,d,e,_,_,hq⟩ := constraintsBoundedOnCircuitDirections b (Δ+1)
  have run (a : NearGroup) : ∃ C, ∀ u, g u = a →
      Solves q (d (Fintype.card a.G)) (e (Fintype.card a.G)) (sz u) (query u)
        ((I u).Correct (Q u)) C := by
    obtain ⟨C,hC⟩ := hq a.G
    refine ⟨C,fun u eq ↦ ?_⟩
    have eqv := iso u
    rw [eq] at eqv
    have card : Fintype.card a.G = (I u).L.m := by
      rw [← Fintype.card_congr eqv.toEquiv,← Fintype.card_congr (B u).L.e,Fintype.card_fin]
    rw [card]
    refine hC (I u) (Q u) eqv (hr u) (ht u) (regularityWithUnitRows_aux_full _) ?_
    exact fun i y hy ↦ regularityWithUnitRows_aux_activity (ha u) (ht u) (blocks u) y hy
      (Greedy.order (overQ (E u)) ∅ rfl i)
  obtain ⟨y,hy,ok⟩ := RowProgram.invoke (g := g) (q := q) (accept :=
    fun u z ↦ ∃ a, z = .ipAnswer a ∧ (I u).Correct (Q u) a) size fun a ↦ by
      obtain ⟨C,hC⟩ := run a
      exact ⟨_,_,C,hC⟩
  choose a ya ha' using ok
  choose ans eq spec using fun u ↦ regularityWithUnitRows_aux_trial_ok (A u) (T u) (B u) (v u) (a u) (ha' u)
  rw [funext (fun u ↦ (ya u).trans (eq u))] at hy
  have src := (Run.arg (NearEnv x)).congr hx
  have prep : NearRuns g x query := RowProgram.sp _ (regularityWithUnitRows_aux_trial_code src)
  have pre := RowProgram.pair (RowProgram.sp g src.snd.len) (RowProgram.comp prep hy)
  refine ⟨ans,RowProgram.comp pre (RowProgram.sp _ ?_),spec⟩
  have a := Run.arg (NearEnv (fun u ↦ Value.pair (.idx (n u)) (regularityWithUnitRows_aux_raw (ans u))))
  exact regularityWithUnitRows_aux_point a.fst a.snd

end

section
variable {Ω : Type 1} {p n : Ω → ℕ} {D : Env Ω}
  {A : ∀ u, Mat ℤ (p u) (n u)} {B : ∀ u, Deleted.Box (p u) (n u)}
  {J : ∀ u, Finset (Fin (n u))} {R : ∀ u, Finset (Fin (p u))}
  {g : Ω → NearGroup} {x : Ω → Value}

private theorem regularityWithUnitRows_aux_trials {Δ h k : ℕ}
    (iso : ∀ u, (B u).L.G ≃+ (g u).G) (ha : ∀ u, AllMinors (A u) Δ)
    (hg : ∀ u, RegularDeletionWitness (A u) h k (J u) (R u))
    (hw : ∀ u, (B u).WidthBound Δ) :
    let T := fun u ↦ regularityWithUnitRows_aux_part (A u) (J u) (R u)
    let src := fun u ↦ regularityWithUnitRows_aux_pack (T u) (A u - T u) (B u)
    ∃ ans : ∀ u, Option (Vec ℤ (n u)), NearRuns g src (fun u ↦ RowProgram.ans (ans u)) ∧
      ∀ u, RowProgram.best (RowProgram.allowed (A u) (B u)) (B u).c (ans u) := by
  intro T src
  let E := fun u ↦ A u - T u
  let L := fun u ↦ regularityWithUnitRows_aux_table (E u) (B u) Δ
  let req := RowProgram.item src (fun _ ↦ Value.heights) L
  have split := fun u ↦ regularityWithUnitRows_aux_split (ha u) (hg u)
  have arg : SP (NearEnv src) src := Run.arg _
  have tab : NearRuns g src (fun u ↦ .list .heights (L u)) :=
    RowProgram.isp _ (regularityWithUnitRows_aux_table_code arg (fun _ ↦ rfl)
      (fun u ↦ (split u).2.1) (fun u ↦ (split u).2.2.1) hw)
  obtain ⟨v,hv,ok⟩ := regularityWithUnitRows_aux_one (Ω := Scan L)
    (g := fun i ↦ g i.1) (A := fun i ↦ A i.1) (B := fun i ↦ B i.1) (T := fun i ↦ T i.1)
    (v := fun i ↦ (L i.1).get i.2) (x := req)
    (fun i ↦ iso i.1) (fun i ↦ ha i.1) (fun i ↦ (split i.1).1)
    (fun i ↦ (split i.1).2.1) (fun i ↦ (split i.1).2.2.2) (fun _ ↦ rfl)
  refine ⟨fun u ↦ RowProgram.min (B u).c (fun j : Fin (L u).length ↦ v ⟨u,j⟩),?_,?_⟩
  · exact RowProgram.batch_min (L := L) (v := v) (enc := fun _ ↦ Value.heights)
      (RowProgram.sp _ arg.snd.snd.fst) tab hv
  exact fun u ↦ regularityWithUnitRows_aux_combine (T := T u) (hw u) _ (fun i ↦ ok ⟨u,i⟩)

private theorem regularityWithUnitRows_aux_part_code (ha : SP D (fun u ↦ .integerMatrix (A u)))
    (hj : SP D (fun u ↦ .mask (J u))) (hr : SP D (fun u ↦ .mask (R u))) :
    SP D (fun u ↦ .integerMatrix (regularityWithUnitRows_aux_part (A u) (J u) (R u))) := by
  refine ha.len.vec fun _ l hi ↦ ?_
  have row := (ha.pull l).get (i := fun i ↦ i.2) hi
  have del := (hr.pull l).mem hi
  refine row.len.vector fun F r hk ↦ ?_
  have a := (row.pull r).entry hk
  have z := (del.pull r).disj ((hj.pull (r.trans l)).mem hk)
  have unit := (a.absQ.eqQ (Run.oneQ F)).iteQ a (Run.zeroQ F)
  refine (z.iteQ (Run.zeroQ F) unit).congr fun i ↦ ?_
  simp [regularityWithUnitRows_aux_part,regularityWithUnitRows_aux_unit,← Int.cast_abs]

private theorem regularityWithUnitRows_aux_error_code {T : ∀ u, Mat ℤ (p u) (n u)}
    (ha : SP D (fun u ↦ .integerMatrix (A u))) (ht : SP D (fun u ↦ .integerMatrix (T u))) :
    SP D (fun u ↦ .integerMatrix (A u - T u)) := by
  refine ha.len.vec fun _ l hi ↦ ?_
  exact regularityWithUnitRows_aux_minus (v := fun i : Steps p ↦ A i.1 i.2) (w := fun i : Steps p ↦ T i.1 i.2)
    ((ha.pull l).get hi) ((ht.pull l).get hi)

private theorem regularityWithUnitRows_aux_find {Δ h k : ℕ} (hΔ : 1 ≤ Δ)
    (ha : ∀ u, AllMinors (A u) Δ) (hg : ∀ u, Near.RegularDeletion (A u) h k)
    (hm : SP (NearEnv x) (fun u ↦ .integerMatrix (A u))) (hn : SP (NearEnv x) (fun u ↦ .idx (n u))) :
    ∃ (J : ∀ u, Finset (Fin (n u))) (R : ∀ u, Finset (Fin (p u))),
      NearRuns g x (fun u ↦ .pair (.mask (J u)) (.mask (R u))) ∧
      ∀ u, RegularDeletionWitness (A u) h k (J u) (R u) := by
  obtain ⟨q,d,e,hq⟩ := recognition.2 Δ h k hΔ
  let query := fun u ↦ Value.pair (.idx (n u)) (.integerMatrix (A u))
  have arg : SP (NearEnv query) query := Run.arg _
  have size : Time (fun u ↦ (query u).words) (fun u ↦ p u + n u) :=
    arg.snd.len.idx_time.add arg.fst.idx_time
  obtain ⟨y,hy,ok⟩ := RowProgram.invoke (g := g) (q := q) (accept := fun u z ↦
    ∃ (J : Finset (Fin (n u))) (R : Finset (Fin (p u))), z = .pair (.mask J) (.mask R) ∧
      RegularDeletionWitness (A u) h k J R) size
    (fun _ ↦ ⟨d,e,1,fun u _ ↦ hq _ _ _ (ha u) (hg u)⟩)
  choose J R eq ok using ok
  rw [funext eq] at hy
  exact ⟨J,R,RowProgram.comp (RowProgram.sp _ (hn.both hm)) hy,ok⟩

end

/-! ### Preparing and reading the finite-interval subroutine -/

private def regularityWithUnitRows_aux_input (I : NearData p n) := boxInput I.L I.c I.A I.l I.u I.a I.b
private def regularityWithUnitRows_aux_ok (I : NearData p n) := BoxOptimum I.L I.c I.A I.l I.u I.a I.b
private def regularityWithUnitRows_aux_reply {m : ℕ} (r : LinearReply m) (lo hi : Vec ℤ m) :=
  Value.pair r.encode (.pair (.integerVector lo) (.integerVector hi))

private def regularityWithUnitRows_aux_tag {m : ℕ} : LinearReply m → ℕ
  | .infeasible => 0
  | .optimal _ => 1
  | .unbounded _ _ _ => 2

private def regularityWithUnitRows_aux_payload {m : ℕ} : LinearReply m → Value
  | .infeasible => .bit false
  | .optimal x => .fractions x
  | .unbounded x r d => .pair (.fractions x) (.pair (.fractions r) (.integerVector d))

section
variable {Ω : Type 1} {p n m : Ω → ℕ} {D : Env Ω}
  {I : ∀ u, NearData (p u) (n u)} {g : Ω → NearGroup}
  {r : ∀ u, LinearReply (n u+p u)} {lo hi : ∀ u, Vec ℤ (n u+p u)}

private theorem regularityWithUnitRows_aux_ones (hn : SP D (fun u ↦ .idx (n u))) :
    SP D (fun u ↦ .rats (fun _ : Fin (n u) ↦ ((1 : ℕ) : ℚ))) := by
  refine hn.vector fun E _ _ ↦ ?_
  simpa using Run.oneQ E

private theorem regularityWithUnitRows_aux_pres_code (h : SP D (fun u ↦ regularityWithUnitRows_aux_input (I u))) :
    SP D (fun u ↦ (RowProgram.pres (I u)).input) := by
  have lab : SP D (fun u ↦ (I u).L.input) := h.fst.fst
  have a := h.fst.snd.fst
  have c : SP D (fun u ↦ .fractions (I u).c) := h.fst.snd.snd.snd.snd
  have hn := c.fst.len
  have hp := a.len
  have z : SP D (fun u ↦ .labels (I u).L.e (0 : Vec (I u).L.G (p u))) :=
    hp.vec fun _ l _ ↦ lab.labellingGroup.fst.pull l
  have labels := Run.concat (U := fun u ↦ (I u).L.G)
    (encode := fun u ↦ Value.groupIndex (I u).L.e)
    (x := fun u ↦ (I u).L.γ) (y := fun u ↦ (0 : Vec (I u).L.G (p u))) lab.snd.fst z
  have lower := Run.concat (U := fun _ ↦ Option ℤ) (encode := fun _ ↦ Value.endpoint)
    (x := fun u ↦ (I u).l) (y := fun u ↦ (I u).a) h.snd.fst h.fst.snd.snd.fst
  have upper := Run.concat (U := fun _ ↦ Option ℤ) (encode := fun _ ↦ Value.endpoint)
    (x := fun u ↦ (I u).u) (y := fun u ↦ (I u).b) h.snd.snd h.fst.snd.snd.snd.fst
  have den := Run.concat (U := fun _ ↦ ℕ) (encode := fun _ j ↦ Value.rat j)
    (x := fun u ↦ (I u).c.den) (y := fun u ↦ (1 : Vec ℕ (p u))) c.snd (regularityWithUnitRows_aux_ones hp)
  have cost := (appendProgram c.fst (zeroProgram hp)).both den
  have mat : SP D (fun u ↦ .mat (overQ (graphM (I u).A))) := regularityWithUnitRows_aux_matrix a hn
  have one := regularityWithUnitRows_aux_ones (hn.add hp)
  have basis : SP D (fun u ↦ .vec (n u) fun j ↦ .fractions ((RowProgram.pres (I u)).v j)) :=
    hn.vec fun _ l hj ↦ ((mat.pull l).matrixColumn hj).both (one.pull l)
  have point := (zeroProgram (hn.add hp)).both one
  exact (Run.yes D).both ((lab.fst.both (labels.both lab.snd.snd)).both
    (lower.both (upper.both (cost.both (basis.both point)))))

private theorem regularityWithUnitRows_aux_call_finite {Δ : ℕ} (iso : ∀ u, (I u).L.G ≃+ (g u).G)
    (ha : ∀ u, AllMinors (I u).A Δ) :
    ∃ (r : ∀ u, LinearReply (n u+p u)) (lo hi : ∀ u, Vec ℤ (n u+p u)),
      NearRuns g (fun u ↦ regularityWithUnitRows_aux_input (I u)) (fun u ↦ regularityWithUnitRows_aux_reply (r u) (lo u) (hi u)) ∧
      ∀ u, let S := RowProgram.pres (I u)
           (r u).Correct S.relaxation S.c.val S.L.γ ∧
             S.Preserves Δ ((r u).workingCost S.c.val) (lo u) (hi u) := by
  let src := fun u ↦ regularityWithUnitRows_aux_input (I u)
  let S := fun u ↦ RowProgram.pres (I u)
  let query := fun u ↦ Value.pair (S u).input (.idx Δ)
  have prep : NearRuns g src query :=
    RowProgram.sp _ ((regularityWithUnitRows_aux_pres_code (I := I) (Run.arg (NearEnv src))).both (Run.const _ Δ))
  have a : SP (NearEnv query) query := Run.arg _
  have sz : Time (fun u ↦ (query u).words) (fun u ↦ (S u).size + Δ) :=
    ((a.fst.snd.snd.snd.snd.snd.fst.len.idx_time.add a.fst.snd.snd.fst.len.idx_time).add
      a.fst.snd.fst.fst.len.idx_time).add (.const Δ)
  obtain ⟨q,d,e,hq⟩ := RowProgram.preprocess
  obtain ⟨y,hy,ok⟩ := RowProgram.invoke (g := g) (q := q) (accept := fun u ↦ Preprocessed (S u) Δ)
    sz fun G ↦ by
      obtain ⟨C,hC⟩ := hq G.G
      refine ⟨d (Fintype.card G.G),e (Fintype.card G.G),C,fun u eq ↦ ?_⟩
      have e' := iso u
      rw [eq] at e'
      rw [← Fintype.card_congr e'.toEquiv,← Fintype.card_congr (I u).L.e,Fintype.card_fin]
      exact hC _ _ e' (ha u)
  choose r lo hi eq spec using ok
  rw [funext eq] at hy
  exact ⟨r,lo,hi,RowProgram.comp prep hy,spec⟩

private theorem regularityWithUnitRows_aux_unpack {r : ∀ u, LinearReply (m u)}
    (hr : SP D (fun u ↦ (r u).encode)) :
    SP D (fun u ↦ .pair (.idx (regularityWithUnitRows_aux_tag (r u))) (regularityWithUnitRows_aux_payload (r u))) := by
  refine hr.congr fun u ↦ ?_
  cases r u <;> rfl

private theorem regularityWithUnitRows_aux_work_code {c : ∀ u, Fractions (n u)}
    (hc : SP D (fun u ↦ .fractions (c u))) (hr : SP D (fun u ↦ (r u).encode)) :
    SP D (fun u ↦ .fractions (RowProgram.work (c u) (r u))) := by
  have zero := (zeroProgram hc.fst.len).both (regularityWithUnitRows_aux_ones hc.fst.len)
  refine (((regularityWithUnitRows_aux_unpack hr).fst.eq (Run.one D)).ite hc zero).congr fun u ↦ ?_
  cases r u <;> rfl

private theorem regularityWithUnitRows_aux_left {v : ∀ u, Vec ℤ (n u + p u)}
    (hv : SP D (fun u ↦ .integerVector (v u))) (hn : SP D (fun u ↦ .idx (n u))) :
    SP D (fun u ↦ .integerVector (v u ∘ Fin.castAdd (p u))) := by
  refine hn.vector fun _ l hi ↦ ?_
  exact (hv.pull l).entry (j := fun i ↦ i.2.castAdd (p i.1)) hi

private theorem regularityWithUnitRows_aux_right {v : ∀ u, Vec ℤ (n u + p u)}
    (hv : SP D (fun u ↦ .integerVector (v u))) (hn : SP D (fun u ↦ .idx (n u)))
    (hp : SP D (fun u ↦ .idx (p u))) :
    SP D (fun u ↦ .integerVector (v u ∘ Fin.natAdd (n u))) := by
  refine hp.vector fun _ l hi ↦ ?_
  exact (hv.pull l).entry (j := fun i ↦ i.2.natAdd (n i.1)) ((hn.pull l).add hi)

private theorem regularityWithUnitRows_aux_clip {a b : ∀ u, Vec (Option ℤ) (m u)}
    {l h : ∀ u, Vec ℤ (m u)}
    (ha : SP D (fun u ↦ .ends (a u))) (hb : SP D (fun u ↦ .ends (b u)))
    (hl : SP D (fun u ↦ .integerVector (l u))) (hh : SP D (fun u ↦ .integerVector (h u))) :
    SP D (fun u ↦ .pair (.integerVector fun i ↦ max ((a u i).getD (l u i)) (l u i))
      (.integerVector fun i ↦ min ((b u i).getD (h u i)) (h u i))) := by
  apply Run.both
  · refine hl.len.vector fun _ t i ↦ ?_
    have bound := (ha.pull t).get (i := fun i ↦ i.2) i
    have x := (hl.pull t).entry i
    have y := bound.fst.holds.iteQ bound.snd x
    refine ((y.leQ x).iteQ x y).congr fun u ↦ ?_
    cases he : a u.1 u.2 <;> simp [he,max_def]
  refine hh.len.vector fun _ t i ↦ ?_
  have bound := (hb.pull t).get (i := fun i ↦ i.2) i
  have x := (hh.pull t).entry i
  refine ((bound.fst.holds.iteQ bound.snd x).minQ x).congr fun u ↦ ?_
  cases he : b u.1 u.2 <;> simp [he]

private theorem regularityWithUnitRows_aux_pack_code
    {J : ∀ u, Finset (Fin (n u))} {R : ∀ u, Finset (Fin (p u))}
    (h : SP D (fun u ↦ regularityWithUnitRows_aux_input (I u)))
    (del : SP D (fun u ↦ .pair (.mask (J u)) (.mask (R u))))
    (hr : SP D (fun u ↦ regularityWithUnitRows_aux_reply (r u) (lo u) (hi u))) :
    SP D (fun u ↦ let T := regularityWithUnitRows_aux_part (I u).A (J u) (R u)
      regularityWithUnitRows_aux_pack T ((I u).A - T) (RowProgram.box (I u) (r u) (lo u) (hi u))) := by
  have m := h.fst.snd.fst
  have c := h.fst.snd.snd.snd.snd
  have ht := regularityWithUnitRows_aux_part_code m del.fst del.snd
  have err := regularityWithUnitRows_aux_error_code m ht
  have cost := regularityWithUnitRows_aux_work_code c hr.fst
  have hn := c.fst.len
  have vars := regularityWithUnitRows_aux_clip h.snd.fst h.snd.snd
    (regularityWithUnitRows_aux_left hr.snd.fst hn) (regularityWithUnitRows_aux_left hr.snd.snd hn)
  have rows := regularityWithUnitRows_aux_clip h.fst.snd.snd.fst h.fst.snd.snd.snd.fst
    (regularityWithUnitRows_aux_right hr.snd.fst hn m.len) (regularityWithUnitRows_aux_right hr.snd.snd hn m.len)
  exact (ht.both err).both (h.fst.fst.both (cost.both (vars.both rows)))

end

section
variable {Ω : Type 1} {p n : Ω → ℕ} {D : Env Ω}
  {I : ∀ u, NearData (p u) (n u)} {g : Ω → NearGroup}
  {r : ∀ u, LinearReply (n u+p u)} {ans : ∀ u, Option (Vec ℤ (n u))}

private theorem regularityWithUnitRows_aux_finish_code
    (hr : SP D (fun u ↦ (r u).encode)) (ha : SP D (fun u ↦ RowProgram.ans (ans u))) :
    SP D (fun u ↦ .ipAnswer (RowProgram.finish (r u) (ans u))) := by
  have reply := regularityWithUnitRows_aux_unpack hr
  refine ha.fst.holds.branchOn ?_ ?_
  · intro F l
    refine ((reply.fst.pull l).eq (Run.const F 2)).branchOn ?_ ?_
    · intro K m
      let S := {u : {u // (ans u).isSome = true} // regularityWithUnitRows_aux_tag (r u.1) = 2}
      have witness (i : S) : ∃ x w d, r i.1.1 = .unbounded x w d := by
        have h := i.2
        cases he : r i.1.1 <;> simp [he,regularityWithUnitRows_aux_tag] at h ⊢
      choose x w d he using witness
      have payload : SP K (fun i ↦ .pair (.fractions (x i))
          (.pair (.fractions (w i)) (.integerVector (d i)))) := by
        refine (reply.snd.pull (m.trans l)).congr fun i ↦ ?_
        rw [he i]
        rfl
      have a := ha.snd.pull (m.trans l)
      have dir := regularityWithUnitRows_aux_left payload.snd.snd a.len
      refine ((Run.yes K).both ((Run.yes K).both (a.both dir))).congr fun i ↦ ?_
      obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp i.1.2
      rw [hy,he i]
      rfl
    intro K m
    refine ((Run.yes K).both ((Run.no K).both (ha.snd.pull (m.trans l)))).congr fun i ↦ ?_
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp i.1.2
    rw [hy]
    have h := i.2
    cases he : r i.1.1 <;> first | rfl | simp [he,regularityWithUnitRows_aux_tag] at h
  intro F l
  refine ((Run.no F).both (Run.no F)).congr fun i ↦ ?_
  rw [Option.not_isSome_iff_eq_none.mp i.2]
  cases r i.1 <;> rfl

/-- A test may short-circuit the search. Both continuations have polynomial
bounds, and the executed branch alone contributes to the actual cost. -/
private theorem regularityWithUnitRows_aux_cond {Ω : Type 1} {g : Ω → NearGroup} {x y z : Ω → Value}
    {b : Ω → Bool} (test : NearRuns g x (fun u ↦ .bit (b u)))
    (yes : NearRuns g x y) (no : NearRuns g x z) :
    NearRuns g x (fun u ↦ if b u then y u else z u) := by
  obtain ⟨p,hp⟩ := test
  obtain ⟨q,hq⟩ := yes
  obtain ⟨r,hr⟩ := no
  refine ⟨.branch p q r,?_⟩
  intro ι N P f a e h
  obtain ⟨t,he,ht,hw⟩ := hp f a e h
  obtain ⟨v,hv,vt,vw⟩ := hq f a e h
  obtain ⟨w,hw',wt,ww⟩ := hr f a e h
  refine ⟨fun i ↦ (t i).join (if b (f i) then v i else w i),?_,?_,?_⟩
  · intro i
    have hh := he i
    simp only [Function.comp_apply] at hh ⊢
    cases eq : b (f i) <;> simp only [eq,Bool.false_eq_true,ite_false,ite_true] at hh ⊢
    · exact .branchF hh (hw' i)
    exact .branchT hh (hv i)
  · refine ((ht.add (vt.max wt)).add (.const 1)).mono fun i ↦ ?_
    simp only [Cost.join]
    split <;> omega
  refine (hw.max (vw.max ww)).mono fun i ↦ ?_
  simp only [Cost.join]
  split <;> omega

private theorem regularityWithUnitRows_aux_solve {Δ h k : ℕ} (hΔ : 1 ≤ Δ)
    (iso : ∀ u, (I u).L.G ≃+ (g u).G) (ha : ∀ u, AllMinors (I u).A Δ)
    (hg : ∀ u, Near.RegularDeletion (I u).A h k) :
    ∃ a : ∀ u, Answer (n u),
      NearRuns g (fun u ↦ regularityWithUnitRows_aux_input (I u)) (fun u ↦ .ipAnswer (a u)) ∧
      ∀ u, regularityWithUnitRows_aux_ok (I u) (a u) := by
  let src := fun u ↦ regularityWithUnitRows_aux_input (I u)
  have arg : SP (NearEnv src) src := Run.arg _
  obtain ⟨J,R,del,good⟩ := regularityWithUnitRows_aux_find (g := g) (x := src) hΔ ha hg arg.fst.snd.fst arg.snd.fst.len
  obtain ⟨r,lo,hi,prep,spec⟩ := regularityWithUnitRows_aux_call_finite (I := I) (g := g) iso ha
  let B := fun u ↦ RowProgram.box (I u) (r u) (lo u) (hi u)
  let T := fun u ↦ regularityWithUnitRows_aux_part (I u).A (J u) (R u)
  let pack := fun u ↦ regularityWithUnitRows_aux_pack (T u) ((I u).A - T u) (B u)
  let data := fun u ↦ Value.pair (src u)
    (.pair (.pair (.mask (J u)) (.mask (R u))) (regularityWithUnitRows_aux_reply (r u) (lo u) (hi u)))
  have start : NearRuns g src data :=
    RowProgram.pair (RowProgram.id g src) (RowProgram.pair del prep)
  have ar : SP (NearEnv data) data := Run.arg _
  have build : NearRuns g data pack := RowProgram.sp _ (regularityWithUnitRows_aux_pack_code (I := I)
    (J := J) (R := R) (r := r) (lo := lo) (hi := hi) ar.fst ar.snd.fst ar.snd.snd)
  obtain ⟨v,trials,hv⟩ := regularityWithUnitRows_aux_trials (B := B) (g := g) iso ha good
    (fun u ↦ RowProgram.width (I u) (spec u).2)
  let out := fun u ↦ Value.pair (r u).encode (RowProgram.ans (v u))
  have result : NearRuns g data out :=
    RowProgram.pair (RowProgram.sp _ ar.snd.snd.fst) (RowProgram.comp build trials)
  have z : SP (NearEnv out) out := Run.arg _
  have finish := RowProgram.comp result
    (RowProgram.sp _ (regularityWithUnitRows_aux_finish_code (r := r) (ans := v) z.fst z.snd))
  have flag := RowProgram.sp g ((regularityWithUnitRows_aux_unpack (r := r) ar.snd.snd.fst).fst.eq (Run.zero _))
  have fail : NearRuns g data (fun _ ↦ Value.pair (.bit false) (.bit false)) :=
    RowProgram.sp _ ((Run.no _).both (Run.no _))
  let ans := fun u ↦ if regularityWithUnitRows_aux_tag (r u) = 0 then Answer.infeasible
    else RowProgram.finish (r u) (v u)
  refine ⟨ans,RowProgram.comp start ?_,?_⟩
  · have done := regularityWithUnitRows_aux_cond flag fail finish
    rw [show (fun u ↦ Value.ipAnswer (ans u)) = (fun u ↦
      if decide (regularityWithUnitRows_aux_tag (r u) = 0) then Value.pair (.bit false) (.bit false)
      else Value.ipAnswer (RowProgram.finish (r u) (v u))) by
        funext u
        by_cases he : regularityWithUnitRows_aux_tag (r u) = 0 <;> simp [he,ans,Value.ipAnswer]]
    exact done
  intro u
  unfold ans
  split
  next hz =>
    have hf := (spec u).1
    have he : r u = .infeasible := by
      cases h : r u <;> simp [h,regularityWithUnitRows_aux_tag] at hz ⊢
    rw [he] at hf
    exact fun x hx ↦ hf _ ((RowProgram.feasible_iff (I u) x).mpr hx).1
  exact RowProgram.finish_ok (I u) (r := r u) (lo := lo u) (hi := hi u)
    (spec u).1 (spec u).2 (hv u)

end

/-! ### Initialization and the empty column set -/

private def regularityWithUnitRows_aux_size (I : NearData p n) := p+n+I.L.m

private def regularityWithUnitRows_aux_nil (I : NearData p n) : Answer n :=
  if (Within I.a I.b 0 ∧ Within I.l I.u 0) ∧ (0 : I.L.G) = I.L.r then
    .optimal I.c.num else .infeasible

private theorem regularityWithUnitRows_aux_nil_ok (I : NearData p n) (hn : n = 0) :
    regularityWithUnitRows_aux_ok I (regularityWithUnitRows_aux_nil I) := by
  have eq (x : Vec ℤ n) : x = 0 := funext fun i ↦ by have := i.isLt; omega
  unfold regularityWithUnitRows_aux_nil
  split
  next h =>
    refine ⟨?_,fun y _ ↦ by rw [eq y,eq I.c.num]⟩
    simpa only [eq I.c.num,mulVec_zero,evaluate,Pi.zero_apply,zero_smul,
      Finset.sum_const_zero] using h
  next h =>
    intro x hx
    apply h
    simpa only [eq x,mulVec_zero,evaluate,Pi.zero_apply,zero_smul,Finset.sum_const_zero] using hx

section
variable {Ω : Type 1} {p n : Ω → ℕ}

private theorem regularityWithUnitRows_aux_words (I : ∀ u, NearData (p u) (n u)) :
    Time (fun u ↦ regularityWithUnitRows_aux_size (I u)) (fun u ↦ (regularityWithUnitRows_aux_input (I u)).words) := by
  let N := fun u ↦ regularityWithUnitRows_aux_size (I u)
  have hp : Time N p := Small.base.mono fun u ↦ by unfold N regularityWithUnitRows_aux_size; omega
  have hn : Time N n := Small.base.mono fun u ↦ by unfold N regularityWithUnitRows_aux_size; omega
  let rows : Ω → StrictIP.Data := fun u ↦ ⟨p u,n u,(I u).L,(I u).A,0,(I u).c⟩
  have hr : Time N (fun u ↦ (rows u).input.words) := Certificates.Rows.words.pull rows
  have ends := fun {v : Ω → ℕ} (h : Time N v) ↦ ((h.mul (.const 3)).add h).add (.const 1)
  have eq {k : ℕ} (x : Vec (Option ℤ) k) : (Value.ends x).words = k * 3 + k + 1 := by
    simp [Value.ends,Value.endpoint,Value.words]
  refine ((((hr.add (ends hp)).add (ends hp)).add (ends hn)).add (ends hn) |>.add (.const 4)).mono
    fun u ↦ ?_
  simp only [regularityWithUnitRows_aux_input,boxInput,rowInput,rows,StrictIP.Data.input,Value.words,eq]
  omega

private def regularityWithUnitRows_aux_mainEnv (I : ∀ u, NearData (p u) (n u)) :=
  make (fun u ↦ regularityWithUnitRows_aux_size (I u)) (fun u ↦ regularityWithUnitRows_aux_input (I u)) (regularityWithUnitRows_aux_words I)

private theorem regularityWithUnitRows_aux_nil_code (I : ∀ u, NearData (p u) (n u)) :
    Act (regularityWithUnitRows_aux_mainEnv I) (fun u ↦ .ipAnswer (regularityWithUnitRows_aux_nil (I u))) := by
  let E := regularityWithUnitRows_aux_mainEnv I
  have h : Seed.SP E (fun u ↦ regularityWithUnitRows_aux_input (I u)) := Seed.Run.arg _
  have rows := testZeroEndpoints h.fst.snd.snd.fst h.fst.snd.snd.snd.fst
  have vars := testZeroEndpoints h.snd.fst h.snd.snd
  have label : Seed.SP E (fun u ↦ .bit (decide ((0 : (I u).L.G) = (I u).L.r))) :=
    ((Seed.labellingGroup h.fst.fst).fst.eq h.fst.fst.snd.snd).iff fun _ ↦ by
      simp [← Fin.ext_iff]
  have opt := (Seed.Run.yes E).both ((Seed.Run.no E).both h.fst.snd.snd.snd.snd.fst)
  have fail := (Seed.Run.no E).both (Seed.Run.no E)
  have code : Seed.SP E (fun u ↦ .ipAnswer (regularityWithUnitRows_aux_nil (I u))) := by
    refine (((rows.conj vars).conj label).ite opt fail).congr fun u ↦ ?_
    unfold regularityWithUnitRows_aux_nil
    split <;> rfl
  have src : Act E (fun u ↦ regularityWithUnitRows_aux_input (I u)) := Act.arg _ rfl
  obtain ⟨_,tab⟩ := src.fst.fst.fst
  obtain ⟨_,same⟩ := src
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun u ↦ ((I u).L.e.symm 0).pos) pad.out)
  obtain ⟨_,run⟩ := Seed.Integral.discrete (fun _ ↦ rfl) code
  exact ⟨_,((init.comp init.out.first).pair same).comp run⟩

/-- A positive column count supplies a positive displayed denominator.
This initializes the rational unit without requiring a literal instruction. -/
private theorem regularityWithUnitRows_aux_start (I : ∀ u, NearData (p u) (n u)) (hn : ∀ u, 0 < n u) :
    Act (regularityWithUnitRows_aux_mainEnv I) (fun u ↦ RowProgram.pad (regularityWithUnitRows_aux_input (I u))) := by
  let E := regularityWithUnitRows_aux_mainEnv I
  have src : Act E (fun u ↦ regularityWithUnitRows_aux_input (I u)) := Act.arg _ rfl
  exact Act.begin (E := E) (fun _ ↦ rfl) src src.fst.snd.snd.snd.snd hn
    (((Run.one E).both (Run.oneQ E)).both (Run.arg E))

private theorem regularityWithUnitRows_aux_positive {g : Ω → NearGroup} {I : ∀ u, NearData (p u) (n u)}
    {a : ∀ u, Answer (n u)}
    (hn : ∀ u, 0 < n u)
    (hp : NearRuns g (fun u ↦ regularityWithUnitRows_aux_input (I u)) (fun u ↦ .ipAnswer (a u)))
    (ok : ∀ u, regularityWithUnitRows_aux_ok (I u) (a u)) :
    ∃ q, ∀ G, ∃ d e, ∀ u, g u = G →
      Solves q d e (regularityWithUnitRows_aux_size (I u)) (regularityWithUnitRows_aux_input (I u)) (regularityWithUnitRows_aux_ok (I u)) := by
  obtain ⟨p₀,t,he,ht,hw⟩ := regularityWithUnitRows_aux_start I hn
  obtain ⟨q,hq⟩ := hp
  refine ⟨.comp p₀ q,fun G ↦ ?_⟩
  let f := Subtype.val (p := fun u ↦ g u = G)
  let N := fun i ↦ regularityWithUnitRows_aux_size (I (f i))
  let P := fun i b ↦ (regularityWithUnitRows_aux_input (I (f i))).width ≤ b
  let x := fun i ↦ regularityWithUnitRows_aux_input (I (f i))
  have start : Seed.Integral.Runs N P x p₀ (RowProgram.pad ∘ x) :=
    ⟨t ∘ f,fun i ↦ he (f i),ht.pull f,hw.pull f⟩
  have fit : Seed.Integral.Fits N P x :=
    ⟨(regularityWithUnitRows_aux_words I).pull f,Small.budget fun _ _ h ↦ h⟩
  obtain ⟨_,run,tm,e,bit⟩ := start.comp (hq f G (fun i ↦ i.2) fit)
  obtain ⟨d,hd⟩ := tm.bound
  refine ⟨d,e,fun u eq ↦ ?_⟩
  let i : {u // g u = G} := ⟨u,eq⟩
  refine ⟨_,_,run i,(Seed.Integral.noCalls (run i)).1,?_,?_,a u,rfl,ok u⟩
  · rw [one_mul]; exact hd i
  rw [one_mul]; exact bit i (x i).width le_rfl

end

/-- Bundle the reference group with its isomorphism only for indexing the
families of running time bounds. The executable input is exactly the box input. -/
private structure regularityWithUnitRows_aux_Instance (Δ h k : ℕ) where
  G : NearGroup
  p : ℕ
  n : ℕ
  I : NearData p n
  iso : I.L.G ≃+ G.G
  minors : AllMinors I.A Δ
  deletion : Near.RegularDeletion I.A h k

private theorem regularityWithUnitRows_aux_program (Δ h k : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ q, ∀ G : NearGroup, ∃ d e, ∀ u : regularityWithUnitRows_aux_Instance Δ h k, u.G = G →
      Solves q d e (regularityWithUnitRows_aux_size u.I) (regularityWithUnitRows_aux_input u.I) (regularityWithUnitRows_aux_ok u.I) := by
  let U := regularityWithUnitRows_aux_Instance Δ h k
  let V := {u : U // 0 < u.n}
  let I := fun u : V ↦ u.val.I
  let g := fun u : V ↦ u.val.G
  obtain ⟨a,run,ok⟩ := regularityWithUnitRows_aux_solve (I := I) (g := g) hΔ (fun u ↦ u.val.iso)
    (fun u ↦ u.val.minors) (fun u ↦ u.val.deletion)
  obtain ⟨q,hq⟩ := regularityWithUnitRows_aux_positive (I := I) (g := g) (a := a) (fun u ↦ u.property) run ok
  let E := regularityWithUnitRows_aux_mainEnv (fun u : U ↦ u.I)
  have src : Act E (fun u ↦ regularityWithUnitRows_aux_input u.I) := Act.arg _ rfl
  obtain ⟨check,t,test,tt,tw⟩ := src.snd.fst.len.empty
  obtain ⟨nil,b,empty,bt,bw⟩ := regularityWithUnitRows_aux_nil_code (fun u : U ↦ u.I)
  refine ⟨.branch check nil q,fun G ↦ ?_⟩
  obtain ⟨d,e,solve⟩ := hq G
  obtain ⟨d',hd⟩ := Time.bound (((tt.add bt).add ((Small.base.add (.const 2)).pow d)).add
    (.const 1))
  obtain ⟨e',he⟩ := (tw.max bw).max (((Small.base.add E.width).add (.const 2)).pow e)
  refine ⟨d',e',fun u eq ↦ ?_⟩
  have test' := test u
  have time : (t u).time + (b u).time + (regularityWithUnitRows_aux_size u.I + 2)^d + 1 ≤
      (regularityWithUnitRows_aux_size u.I + 2)^d' := hd u
  have bits : max (max (t u).bits (b u).bits)
      ((regularityWithUnitRows_aux_size u.I + (regularityWithUnitRows_aux_input u.I).width + 2)^e) ≤
      (regularityWithUnitRows_aux_size u.I + (regularityWithUnitRows_aux_input u.I).width + 2)^e' :=
    he u (regularityWithUnitRows_aux_input u.I).width le_rfl
  by_cases hz : u.n = 0
  · simp only [decide_eq_true hz] at test'
    have h := IExec.branchT (r := q) test' (empty u)
    refine ⟨_,_,h,(Seed.Integral.noCalls h).1,?_,?_,regularityWithUnitRows_aux_nil u.I,rfl,regularityWithUnitRows_aux_nil_ok u.I hz⟩ <;>
      simp only [one_mul,Cost.join] <;> omega
  simp only [decide_eq_false hz] at test'
  obtain ⟨c,y,hy,_,ht,hb,accept⟩ := solve ⟨u,Nat.pos_of_ne_zero hz⟩ eq
  have exec := IExec.branchF (q := nil) test' hy
  rw [one_mul] at ht hb
  have ct : c.time ≤ (regularityWithUnitRows_aux_size u.I + 2)^d := ht
  have cb : c.bits ≤ (regularityWithUnitRows_aux_size u.I + (regularityWithUnitRows_aux_input u.I).width + 2)^e := hb
  refine ⟨_,y,exec,(Seed.Integral.noCalls exec).1,?_,?_,accept⟩ <;>
    simp only [one_mul,Cost.join] <;> omega

/-- Theorem 13.1 (Regularity with unit rows after deletions of bounded rank).
Suppose all square minors have magnitude at most Δ, the deleted columns J have rank at most h,
and the deleted rows R restricted to the retained columns have rank at most k. If adjoining
unit rows to the remaining matrix gives a regular row matroid, solve the labelled problem
with intervals on x and Ax in deterministic strongly polynomial time without knowing J or R. -/
theorem regularityWithUnitRows (Δ h k : ℕ) (_hΔ : 1 ≤ Δ) :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n)
        (A : Matrix (Fin p) (Fin n) ℤ) (l u : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ),
        (L.G ≃+ G) → AllMinors A Δ → Near.RegularDeletion A h k →
        Solves q d e (p + n + L.m) (boxInput L c A l u l' u') (BoxOptimum L c A l u l' u') := by
  obtain ⟨q,hq⟩ := regularityWithUnitRows_aux_program Δ h k _hΔ
  refine ⟨q,?_⟩
  intro G inst fin
  let group : NearGroup := ⟨G,inst,fin⟩
  obtain ⟨d,e,solve⟩ := hq group
  refine ⟨d,e,?_⟩
  intro p n L c A l u l' u' iso ha hg
  exact solve ⟨group,p,n,⟨L,c,A,l,u,l',u'⟩,iso,ha,hg⟩ rfl

end GroupConstrainedIP

end GroupOptimization
