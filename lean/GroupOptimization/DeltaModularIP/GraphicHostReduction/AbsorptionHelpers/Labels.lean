import GroupOptimization.DeltaModularIP.GraphicHostReduction.AbsorptionHelpers.Project

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

open Coordinates

variable {m n p ν : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X ν)
    (η : ℤˣ) (sep : D.Separator η) (dim : finrank ℚ (shared H X) = ν) (hy : SpansAnchors H Xᶜ)

private def absorption_aux_pad (_D : Coordinates H X ν) {E : Type} (N : Matrix (Fin ν) E ℤ) :
    Matrix (Fin (privateSize H X ν .Y + ν)) E ℤ :=
  Matrix.of fun i j ↦ Fin.append (0 : Fin (privateSize H X ν .Y) → ℤ) (N.col j) i

private theorem absorption_aux_padMul {E : Type} [Fintype E] (N : Matrix (Fin ν) E ℤ) (z : E → ℤ) :
    absorption_aux_pad D N *ᵥ z =
      Fin.append (0 : Fin (privateSize H X ν .Y) → ℤ) (N *ᵥ z) := by
  ext i
  induction i using Fin.addCases <;> simp [absorption_aux_pad,mulVec,dotProduct,Matrix.col]

private theorem absorption_aux_starExport (bound : ν ≤ 2)
    (M : Matrix (Fin p) (Fin n) ℤ) (N : Matrix (Fin ν) (Fin n) ℤ)
    (tu : TU (fromBlocks M 0 N (absorption_aux_T D η))) (unit : UnitColumns M)
    (z) (hz : Circuit (kernel M) z) :
    let A := absorption_aux_host D η sep dim hy
    let x := absorption_aux_pad D N *ᵥ z
    x = 0 ∨ ∃ c ∈ absorption_aux_targets A (absorption_aux_starvec D η),
      x = A.C.col c ∨ x = -A.C.col c := by
  intro A x
  apply absorption_aux_export _ (absorption_aux_starhit D η sep dim hy)
  have y : N *ᵥ z = 0 ∨ ∃ u, firstConfiguration_aux_pm (N *ᵥ z) ((absorption_aux_T D η).col u) := by
    rcases absorption_aux_clear M N _ tu unit z hz with h|⟨R,t,f,h⟩
    · exact Or.inl h
    rcases absorption_aux_column D η bound R t f with e|⟨u,e⟩
    · left
      rcases h with h|h <;> simp [h,e]
    right
    refine ⟨u,?_⟩
    rcases h with h|h <;> rcases e with e|e <;> simp [firstConfiguration_aux_pm,h,e]
  unfold x
  erw [absorption_aux_padMul]
  rcases y with h|⟨u,h⟩
  · left
    rw [h]
    ext i
    induction i using Fin.addCases <;> simp <;> rfl
  right
  have coords (i) : absorption_aux_starvec D η u (finSumFinEquiv i) =
      Sum.elim (0 : Fin (privateSize H X ν .Y) → ℚ) (D.common u.val) i := by
    change ((absorption_aux_project D u.val) ∘ finSumFinEquiv) i = _
    rw [absorption_aux_apply,onSide,privateBasesAndResiduals_aux_zero D dim (sep.1 _ u.property)]
  refine ⟨u,?_⟩
  rcases h with h|h
  · left
    rw [h]
    ext i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    rw [coords]
    cases j <;> simp [Matrix.col,absorption_aux_Tcast D η sep]
  right
  rw [h]
  ext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  erw [Pi.neg_apply,coords]
  cases j <;> simp [Matrix.col,absorption_aux_Tcast D η sep]

end

section

variable {m n n' ν p : ℕ} {H : Host m} {X : Finset (Fin H.h)} {I : Type} [Fintype I] [DecidableEq I]
  (D : Coordinates H X ν) (η : ℤˣ) (F : I → Site n H)
  (sep : D.Separator η) (dim : finrank ℚ (shared H X) = ν) (hy : SpansAnchors H Xᶜ)

private theorem absorption_aux_Binj {R E : Type} [DecidableEq R] (M : Matrix R E ℤ)
    (b : R → E) (eq : M.submatrix id b = 1) : Function.Injective b := by
  intro i j h
  by_contra ne
  have e : (M.submatrix id b) i i = (M.submatrix id b) i j := by simp [h]
  rw [eq] at e
  simp [ne] at e

private def absorption_aux_star (bound : ν ≤ 2) (onX : ∀ i, absorption_aux_onX X (F i))
    (S : Finset (Fin n')) (ne : S.Nonempty) (r : Fin p ≃ absorption_aux_R D F)
    (e : S ≃ absorption_aux_E X F) : Site n' (absorption_aux_host D η sep dim hy) :=
  let M := absorption_aux_M D F
  let N := absorption_aux_N D F
  let B := absorption_aux_B D F
  let g := e.symm ∘ B ∘ r
  have bm : (M.submatrix r e).submatrix id g = 1 := by
    ext i j
    change M (r i) (e (e.symm (B (r j)))) = _
    rw [Equiv.apply_symm_apply]
    change ((absorption_aux_M D F).submatrix id (absorption_aux_B D F)) (r i) (r j) = _
    rw [(absorption_aux_identity D F).1]
    simp [Matrix.one_apply]
  have tu : TU (fromBlocks (M.submatrix r e) 0 (N.submatrix id e) (absorption_aux_T D η)) := by
    have eq : fromBlocks (M.submatrix r e) 0 (N.submatrix id e) (absorption_aux_T D η) =
        (fromBlocks M 0 N (absorption_aux_T D η)).submatrix (Sum.map r id) (Sum.map e id) := by
      ext (i|i) (j|j) <;> rfl
    rw [eq]
    exact (absorption_aux_stackTU D η F sep dim onX).submatrix _ _
  { F := S
    nonempty := ne
    r := p
    M := M.submatrix r e
    B := ⟨g,absorption_aux_Binj _ _ bm⟩
    tu := tu.submatrix Sum.inl Sum.inl
    identity := bm
    P := absorption_aux_pad D (N.submatrix id e)
    zeroOn := by
      intro i
      have eq : (N.submatrix id e).col (g i) = 0 := by
        ext j
        change N j (e (e.symm (B (r i)))) = _
        rw [Equiv.apply_symm_apply]
        exact congrFun (congrFun (absorption_aux_identity D F).2 j) (r i)
      change Fin.append (0 : Fin (privateSize H X ν .Y) → ℤ) ((N.submatrix id e).col (g i)) = 0
      rw [eq]
      ext j
      induction j using Fin.addCases <;> simp
    T := absorption_aux_targets _ (absorption_aux_starvec D η)
    assigned := absorption_aux_starassign D η sep dim hy bound
    exports := by
      intro z hz
      let o := (S.orderIsoOfFin rfl).toEquiv
      let A := (M.submatrix r e).submatrix id o
      let P := (N.submatrix id e).submatrix id o
      have row : UnitColumns A := by
        refine ⟨o.symm ∘ g,?_⟩
        ext i j
        change M (r i) (e (o (o.symm (g j)))) = _
        rw [Equiv.apply_symm_apply]
        exact congrFun (congrFun bm i) j
      have full : TU (fromBlocks A 0 P (absorption_aux_T D η)) := by
        have eq : fromBlocks A 0 P (absorption_aux_T D η) =
            (fromBlocks (M.submatrix r e) 0 (N.submatrix id e) (absorption_aux_T D η)).submatrix
              id (Sum.map o id) := by
          ext (i|i) (j|j) <;> rfl
        rw [eq]
        exact tu.submatrix _ _
      have circ : Circuit (kernel A) (z ∘ o) := by
        apply firstConfiguration_aux_transport A o.symm
        rw [show A.submatrix id o.symm = M.submatrix r e by
          ext i j; simp [A]]
        exact hz
      have eq : absorption_aux_pad D (N.submatrix id e) *ᵥ z =
          absorption_aux_pad D P *ᵥ (z ∘ o) := by
        rw [absorption_aux_padMul,absorption_aux_padMul]
        unfold P
        rw [← firstConfiguration_aux_reindex _ o,Function.comp_assoc,Equiv.self_comp_symm,
          Function.comp_id]
      erw [eq]
      exact absorption_aux_starExport D η sep dim hy bound A P full row _ circ }

end

section

open Coordinates

variable {m n ν : ℕ} {H : Host m} {X : Finset (Fin H.h)} {I : Type} [Fintype I] [DecidableEq I]
  (D : Coordinates H X ν) (F : I → Site n H)

omit [DecidableEq I] in
private theorem absorption_aux_jointSum (x : absorption_aux_cols F → ℚ) :
    overQ (absorption_aux_joint F) *ᵥ x =
      ∑ i, overQ (F i).P *ᵥ (x ∘ absorption_aux_inc F i) := by
  ext i
  simp only [Finset.sum_apply,mulVec,dotProduct,Fintype.sum_sigma]
  rfl

omit [DecidableEq I] in
private theorem absorption_aux_Wsum (x : absorption_aux_E X F → ℚ) :
    overQ (absorption_aux_W X F) *ᵥ x = overQ (absorption_aux_joint F) *ᵥ (x ∘ Sum.inl) +
      ∑ j : ↥X, x (.inr j) • (overQ H.C).col j.val := by
  ext i
  simp [absorption_aux_W,overQ,mulVec,dotProduct,Fintype.sum_sum_type,Finset.sum_apply,
    Matrix.col,mul_comm]

private theorem absorption_aux_equations (x : absorption_aux_E X F → ℚ) :
    x ∈ kernel (absorption_aux_M D F) ↔
      (∀ i, (x ∘ Sum.inl) ∘ absorption_aux_inc F i ∈ kernel (F i).M) ∧
      D.part .X (overQ (absorption_aux_W X F) *ᵥ x) = 0 := by
  rw [← absorption_aux_kernel]
  have old (i) : (overQ (absorption_aux_M D F) *ᵥ x) (.inl i) =
      (overQ (absorption_aux_diag F) *ᵥ (x ∘ Sum.inl)) i := by
    simp [absorption_aux_M,overQ,mulVec,dotProduct,Fintype.sum_sum_type]
  have new (i) : (overQ (absorption_aux_M D F) *ᵥ x) (.inr i) =
      D.part .X (overQ (absorption_aux_W X F) *ᵥ x) i := by
    rw [part,mulVec_mulVec,← absorption_aux_Qmul]
    rfl
  change overQ (absorption_aux_M D F) *ᵥ x = 0 ↔
    overQ (absorption_aux_diag F) *ᵥ (x ∘ Sum.inl) = 0 ∧ _
  constructor
  · exact fun h ↦ ⟨funext fun i ↦ (old i).symm.trans (congrFun h _),
      funext fun i ↦ (new i).symm.trans (congrFun h _)⟩
  rintro ⟨a,b⟩
  ext (i|i)
  · exact (old i).trans (congrFun a i)
  exact (new i).trans (congrFun b i)

private theorem absorption_aux_padQ {E : Type} [Fintype E] (N : Matrix (Fin ν) E ℤ) (x : E → ℚ) :
    overQ (absorption_aux_pad D N) *ᵥ x =
      Fin.append (0 : Fin (privateSize H X ν .Y) → ℚ) (overQ N *ᵥ x) := by
  ext i
  induction i using Fin.addCases <;> simp [absorption_aux_pad,mulVec,dotProduct,Matrix.col,overQ]

omit [DecidableEq I] in
private theorem absorption_aux_starSum (dim : finrank ℚ (shared H X) = ν)
    (x : absorption_aux_E X F → ℚ)
    (mem : overQ (absorption_aux_W X F) *ᵥ x ∈ spanOf (overQ H.C) X) :
    overQ (absorption_aux_pad D (absorption_aux_N D F)) *ᵥ x =
      absorption_aux_project D (overQ (absorption_aux_W X F) *ᵥ x) := by
  have part := privateBasesAndResiduals_aux_other D dim (Z := .X) (Z' := .Y) (by intro h; cases h) mem
  have eq : overQ (absorption_aux_N D F) *ᵥ x =
      D.common (overQ (absorption_aux_W X F) *ᵥ x) := by
    ext i
    rw [common,mulVec_mulVec,← absorption_aux_Qmul]
    rfl
  rw [absorption_aux_padQ,eq]
  ext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  have he := congrFun (absorption_aux_apply D (overQ (absorption_aux_W X F) *ᵥ x)) j
  rw [Function.comp_apply,onSide,part] at he
  rw [he]
  cases j <;> simp

end

section

variable {b : Block} (K : Configuration b) (X : Finset (Fin K.H.h))

abbrev absorption_aux_n := b.size + (K.newCols + X.card)

def absorption_aux_isX (j : Fin K.s) := absorption_aux_onX X (K.site j)

abbrev absorption_aux_XS := {j // absorption_aux_isX K X j}

abbrev absorption_aux_YS := {j // ¬absorption_aux_isX K X j}

def absorption_aux_F (i : absorption_aux_XS K X) := K.site i.val

def absorption_aux_labels : Fin (b.size + K.newCols) ⊕ ↥X ≃ Fin (absorption_aux_n K X) :=
  ((Equiv.sumCongr (Equiv.refl _) (X.orderIsoOfFin rfl).toEquiv.symm).trans
    finSumFinEquiv).trans (finCongr (Nat.add_assoc _ _ _))

def absorption_aux_old : Fin (b.size + K.newCols) ↪ Fin (absorption_aux_n K X) :=
  ⟨absorption_aux_labels K X ∘ Sum.inl,
    (absorption_aux_labels K X).injective.comp Sum.inl_injective⟩

private def absorption_aux_tag : absorption_aux_E X (absorption_aux_F K X) ↪ Fin (absorption_aux_n K X) :=
  ⟨Sum.elim (fun i ↦ absorption_aux_old K X i.2.val) (fun j ↦ absorption_aux_labels K X (.inr j)),by
    rintro (⟨i,k⟩|i) (⟨j,l⟩|j) e
    · have a : k.val = l.val := (absorption_aux_old K X).injective e
      have eq : i = j := by
        apply Subtype.ext
        have mem : k.val ∈ (K.site j.val).F := a.symm ▸ l.property
        exact (K.partition k.val).unique k.property mem
      subst j
      exact congrArg (fun t ↦ Sum.inl (Sigma.mk i t) : (absorption_aux_F K X i).F →
        absorption_aux_E X (absorption_aux_F K X)) (Subtype.ext a)
    · have h : (Sum.inl k.val : Fin (b.size + K.newCols) ⊕ ↥X) = Sum.inr j :=
        (absorption_aux_labels K X).injective e
      cases h
    · have h : (Sum.inr i : Fin (b.size + K.newCols) ⊕ ↥X) = Sum.inl l.val :=
        (absorption_aux_labels K X).injective e
      cases h
    · exact congrArg Sum.inr (Sum.inr.inj ((absorption_aux_labels K X).injective e))⟩

def absorption_aux_range {E : Type} [Fintype E] {n : ℕ} (t : E ↪ Fin n) :=
  Finset.univ.map t

private def absorption_aux_enum {E : Type} [Fintype E] {n : ℕ} (t : E ↪ Fin n) :
    E ≃ ↥(absorption_aux_range t) :=
  (Equiv.ofBijective (fun j : E ↦ (⟨j,Finset.mem_univ j⟩ : ↥(Finset.univ : Finset E)))
    ⟨fun _ _ e ↦ congrArg Subtype.val e,fun j ↦ ⟨j.val,Subtype.ext rfl⟩⟩).trans (Finset.equivMap t Finset.univ)

private def absorption_aux_S := absorption_aux_range (absorption_aux_tag K X)

private theorem absorption_aux_nonempty {ν : ℕ} (least : LeastSeparation K.H ν X) :
    (absorption_aux_S K X).Nonempty := by
  have nx : X.Nonempty := by
    have h : rankOf (overQ K.H.C) X ≤ X.card := by
      refine (finrank_span_le_ncard _ (Set.toFinite _)).trans (le_trans Set.ncard_image_le ?_)
      rw [Set.ncard_coe_finset]
    exact Finset.card_pos.mp ((Nat.succ_pos ν).trans_le (least.2.1.2.1.trans h))
  obtain ⟨j,hj⟩ := nx
  exact ⟨_,(absorption_aux_enum (absorption_aux_tag K X) (.inr ⟨j,hj⟩)).property⟩

private theorem absorption_aux_tagOld (a : Fin (b.size + K.newCols)) :
    absorption_aux_old K X a ∈ absorption_aux_S K X ↔
      ∃ i : absorption_aux_XS K X, a ∈ (K.site i.val).F := by
  constructor
  · intro h
    obtain ⟨⟨i,k⟩|j,_,e⟩ := Finset.mem_map.mp h
    · have ea : k.val = a := (absorption_aux_old K X).injective e
      exact ⟨i,ea ▸ k.property⟩
    have e' : (Sum.inr j : Fin (b.size + K.newCols) ⊕ ↥X) = .inl a :=
      (absorption_aux_labels K X).injective e
    cases e'
  rintro ⟨i,h⟩
  exact Finset.mem_map.mpr ⟨.inl ⟨i,⟨a,h⟩⟩,Finset.mem_univ _,rfl⟩

def absorption_aux_ylist := Finset.univ.filter fun i ↦ ¬absorption_aux_isX K X i

def absorption_aux_sites : Fin ((absorption_aux_ylist K X).card + 1) ≃
    Option (absorption_aux_YS K X) :=
  (finSuccEquiv _).trans (Equiv.optionCongr (((absorption_aux_ylist K X).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight (fun i ↦ by simp [absorption_aux_ylist]))))

variable {X} {ν : ℕ} (D : Coordinates K.H X ν) (η : ℤˣ)
  (sep : D.Separator η) (least : LeastSeparation K.H ν X) (hy : SpansAnchors K.H Xᶜ)

def absorption_aux_rowTag : absorption_aux_R D (absorption_aux_F K X) ↪
    Fin (absorption_aux_n K X) :=
  Function.Embedding.trans
    ⟨absorption_aux_B D (absorption_aux_F K X),
      absorption_aux_Binj _ _ (absorption_aux_identity D (absorption_aux_F K X)).1⟩
    (absorption_aux_tag K X)

def absorption_aux_order :=
  ((absorption_aux_range (absorption_aux_rowTag K D)).orderIsoOfFin rfl).toEquiv.trans
    (absorption_aux_enum (absorption_aux_rowTag K D)).symm

def absorption_aux_group : Option (absorption_aux_YS K X) →
    Site (absorption_aux_n K X) (absorption_aux_host D η sep least.2.1.1 hy)
  | none => absorption_aux_star D η (absorption_aux_F K X) sep least.2.1.1 hy least.1
      (fun i ↦ i.property) (absorption_aux_S K X) (absorption_aux_nonempty K X least)
      (absorption_aux_order K D) (absorption_aux_enum (absorption_aux_tag K X)).symm
  | some j => absorption_aux_ysite D η sep least.2.1.1 hy (absorption_aux_old K X) (K.site j.val) j.property

end

section

variable {b : Block} (K : Configuration b) {X : Finset (Fin K.H.h)} {ν : ℕ}
  (D : Coordinates K.H X ν) (η : ℤˣ) (sep : D.Separator η)
  (least : LeastSeparation K.H ν X) (hy : SpansAnchors K.H Xᶜ)

private theorem absorption_aux_partition (f : Fin (absorption_aux_n K X)) :
    ∃! j, f ∈ (absorption_aux_group K D η sep least hy (absorption_aux_sites K X j)).F := by
  apply ((absorption_aux_sites K X).existsUnique_congr_right
    (q := fun j ↦ f ∈ (absorption_aux_group K D η sep least hy j).F)).mpr
  obtain ⟨a|c,rfl⟩ := (absorption_aux_labels K X).surjective f
  · have star : absorption_aux_labels K X (.inl a) ∈
        (absorption_aux_group K D η sep least hy none).F ↔
        ∃ i : absorption_aux_XS K X, a ∈ (K.site i.val).F :=
      absorption_aux_tagOld K X a
    have other (i : absorption_aux_YS K X) :
        absorption_aux_labels K X (.inl a) ∈ (absorption_aux_group K D η sep least hy (some i)).F ↔
          a ∈ (K.site i.val).F := by
      change absorption_aux_old K X a ∈ (K.site i.val).F.map (absorption_aux_old K X) ↔ _
      exact Finset.mem_map' _
    obtain ⟨j,hj,uniq⟩ := K.partition a
    by_cases h : absorption_aux_isX K X j
    · refine ⟨none,star.mpr ⟨⟨j,h⟩,hj⟩,?_⟩
      rintro (_|i) hi
      · rfl
      exact (i.property ((uniq _ ((other i).mp hi)).symm ▸ h)).elim
    · refine ⟨some ⟨j,h⟩,(other _).mpr hj,?_⟩
      rintro (_|i) hi
      · obtain ⟨i,hi⟩ := star.mp hi
        exact (h (uniq _ hi ▸ i.property)).elim
      exact congrArg some (Subtype.ext (uniq _ ((other i).mp hi)))
  refine ⟨none,?_,?_⟩
  · exact (absorption_aux_enum (absorption_aux_tag K X) (.inr c)).property
  rintro (_|i) hi
  · rfl
  change _ ∈ (K.site i.val).F.map (absorption_aux_old K X) at hi
  obtain ⟨a,_,e⟩ := Finset.mem_map.mp hi
  have h : (Sum.inl a : Fin (b.size + K.newCols) ⊕ ↥X) = .inr c :=
    (absorption_aux_labels K X).injective e
  cases h

private theorem absorption_aux_oldVal (X : Finset (Fin K.H.h))
    (x : Fin (b.size + K.newCols) → ℚ) (z : ↥X → ℚ) (j : Fin (b.size + K.newCols)) :
    (Sum.elim x z ∘ (absorption_aux_labels K X).symm) (absorption_aux_old K X j) = x j := by
  change Sum.elim x z ((absorption_aux_labels K X).symm (absorption_aux_labels K X (.inl j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem absorption_aux_newVal (X : Finset (Fin K.H.h))
    (x : Fin (b.size + K.newCols) → ℚ) (z : ↥X → ℚ) (j : X) :
    (Sum.elim x z ∘ (absorption_aux_labels K X).symm) (absorption_aux_labels K X (.inr j)) =
      z j := by
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  rfl

end

section

variable {b : Block} (K : Configuration b) {X : Finset (Fin K.H.h)} {ν : ℕ}
  (D : Coordinates K.H X ν) (η : ℤˣ) (sep : D.Separator η)
  (least : LeastSeparation K.H ν X) (hy : SpansAnchors K.H Xᶜ)

private def absorption_aux_vec {m n : ℕ} {H : Host m} (x : Fin n → ℚ) (A : Site n H) :=
  fun j : A.F ↦ x j.val

private def absorption_aux_out {m n : ℕ} {H : Host m} (x : Fin n → ℚ) (A : Site n H) :=
  overQ A.P *ᵥ absorption_aux_vec x A

private def absorption_aux_valid {m n : ℕ} {H : Host m} (x : Fin n → ℚ) (A : Site n H) :=
  absorption_aux_vec x A ∈ kernel A.M

private theorem absorption_aux_relabel {R U V E : Type} [Fintype R] [DecidableEq R] [Fintype V] [Fintype E]
    (A : Matrix R E ℤ) (r : U ≃ R) (e : V ≃ E) (x : V → ℚ) :
    x ∈ kernel (A.submatrix r e) ↔ x ∘ e.symm ∈ kernel A := by
  rw [absorption_aux_move A r e]
  change (overQ A).submatrix id e *ᵥ x = 0 ↔ overQ A *ᵥ (x ∘ e.symm) = 0
  rw [firstConfiguration_aux_reindex]

private theorem absorption_aux_yRelation (x : Fin (b.size + K.newCols) → ℚ) (z : ↥X → ℚ)
    (i : absorption_aux_YS K X) :
    let A := absorption_aux_group K D η sep least hy (some i)
    let y := Sum.elim x z ∘ (absorption_aux_labels K X).symm
    (absorption_aux_valid y A ↔ absorption_aux_valid x (K.site i.val)) ∧
    absorption_aux_out y A = absorption_aux_project D (absorption_aux_out x (K.site i.val)) := by
  intro A y
  let F := K.site i.val
  let e := (Finset.equivMap (absorption_aux_old K X) F.F).symm
  let u : ↥(F.F.map (absorption_aux_old K X)) → ℚ := fun j ↦ y j.val
  have back : u ∘ e.symm = absorption_aux_vec x F :=
    funext fun j ↦ absorption_aux_oldVal K X x z j.val
  constructor
  · change u ∈ kernel (F.M.submatrix (Equiv.refl _) e) ↔ absorption_aux_vec x F ∈ kernel F.M
    rw [absorption_aux_relabel,back]
  change (overQ (absorption_aux_restrict D F.P)).submatrix id e *ᵥ u =
    absorption_aux_project D (overQ F.P *ᵥ absorption_aux_vec x F)
  rw [← firstConfiguration_aux_reindex,back,absorption_aux_restrictQ]

private def absorption_aux_Xsum (X : Finset (Fin K.H.h)) (z : Fin (b.size + K.newCols) → ℚ) :=
  ∑ i : absorption_aux_XS K X, absorption_aux_out z (K.site i.val)

private theorem absorption_aux_xRelation (x : Fin (b.size + K.newCols) → ℚ) (z : ↥X → ℚ) :
    let A := absorption_aux_group K D η sep least hy none
    let y := Sum.elim x z ∘ (absorption_aux_labels K X).symm
    let U := absorption_aux_Xsum K X x + ∑ c : ↥X, z c • (overQ K.H.C).col c.val
    (absorption_aux_valid y A ↔
      (∀ i : absorption_aux_XS K X, absorption_aux_valid x (K.site i.val)) ∧
      D.part .X U = 0) ∧
    absorption_aux_out y A = absorption_aux_project D U := by
  intro A y U
  let F := absorption_aux_F K X
  let e := (absorption_aux_enum (absorption_aux_tag K X)).symm
  let u := fun j : absorption_aux_range (absorption_aux_tag K X) ↦ y j.val
  let w := u ∘ e.symm
  have fresh (j) : w (.inr j) = z j := absorption_aux_newVal K X x z j
  have old (i) : (w ∘ Sum.inl) ∘ absorption_aux_inc F i = absorption_aux_vec x (F i) :=
    funext fun j ↦ absorption_aux_oldVal K X x z j.val
  have sum : overQ (absorption_aux_W X F) *ᵥ w = U := by
    rw [absorption_aux_Wsum, absorption_aux_jointSum]
    unfold U
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (overQ (F i).P *ᵥ ·) (old i)
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· • (overQ K.H.C).col j.val) (fresh j)
  have mem : overQ (absorption_aux_W X F) *ᵥ w ∈ spanOf (overQ K.H.C) X := by
    rw [sum]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.sum_mem _ fun i _ ↦ absorption_aux_image K X i.val .X i.property _
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j.val, j.property, rfl⟩)
  constructor
  · change u ∈ kernel ((absorption_aux_M D F).submatrix (absorption_aux_order K D) e) ↔ _
    erw [absorption_aux_relabel,absorption_aux_equations D F w,sum]
    simp_rw [old]
    rfl
  change (overQ (absorption_aux_pad D (absorption_aux_N D F))).submatrix id e *ᵥ u = _
  erw [← firstConfiguration_aux_reindex,absorption_aux_starSum D F least.2.1.1 w mem,sum]

end

section

variable {b : Block} (K : Configuration b) {X : Finset (Fin K.H.h)} {ν : ℕ}
  (D : Coordinates K.H X ν) (η : ℤˣ) (sep : D.Separator η)
  (least : LeastSeparation K.H ν X) (hy : SpansAnchors K.H Xᶜ)

theorem absorption_aux_fullRelation (x : Fin (b.size + K.newCols) → ℚ)
    (z : ↥X → ℚ) (ξ : zeroSum b.m) :
    relation (absorption_aux_host D η sep least.2.1.1 hy)
      (absorption_aux_group K D η sep least hy ∘ absorption_aux_sites K X)
      (Sum.elim x z ∘ (absorption_aux_labels K X).symm) ξ ↔
    (∀ j, absorption_aux_valid x (K.site j)) ∧
      (∑ j, absorption_aux_out x (K.site j)) +
        (∑ c : ↥X, z c • (overQ K.H.C).col c.val) = K.H.ω ξ := by
  let y := Sum.elim x z ∘ (absorption_aux_labels K X).symm
  let G := absorption_aux_group K D η sep least hy
  let e := absorption_aux_sites K X
  let Z := ∑ c : ↥X, z c • (overQ K.H.C).col c.val
  let U := absorption_aux_Xsum K X x + Z
  let V := ∑ i : absorption_aux_YS K X, absorption_aux_out x (K.site i.val)
  let W := (∑ j, absorption_aux_out x (K.site j)) + Z
  let P := absorption_aux_project D
  have split : W = U + V := by
    unfold W
    rw [← Equiv.sum_comp (Equiv.sumCompl (absorption_aux_isX K X)),Fintype.sum_sum_type]
    exact add_right_comm (absorption_aux_Xsum K X x) V Z
  have valid : (∀ j, absorption_aux_valid y (G (e j))) ↔
      (∀ j, absorption_aux_valid x (K.site j)) ∧ D.part .X U = 0 := by
    rw [e.forall_congr_right (q := fun j ↦ absorption_aux_valid y (G j))]
    constructor
    · intro h
      obtain ⟨a,c⟩ := (absorption_aux_xRelation K D η sep least hy x z).1.mp (h none)
      refine ⟨fun j ↦ ?_,c⟩
      by_cases t : absorption_aux_isX K X j
      · exact a ⟨j,t⟩
      exact (absorption_aux_yRelation K D η sep least hy x z ⟨j,t⟩).1.mp (h (some ⟨j,t⟩))
    rintro ⟨h,c⟩ (_|i)
    · exact (absorption_aux_xRelation K D η sep least hy x z).1.mpr ⟨fun j ↦ h j.val,c⟩
    exact (absorption_aux_yRelation K D η sep least hy x z i).1.mpr (h i.val)
  have total : (∑ j, absorption_aux_out y (G (e j))) = P W := by
    rw [Equiv.sum_comp e (fun i ↦ absorption_aux_out y (G i)),Fintype.sum_option,split,map_add]
    refine congrArg₂ (· + ·) (absorption_aux_xRelation K D η sep least hy x z).2 ?_
    unfold V
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (absorption_aux_yRelation K D η sep least hy x z i).2
  have zero : D.part .X V = 0 := by
    apply privateBasesAndResiduals_aux_other D least.2.1.1 (Z := .Y) (by intro h; cases h)
    exact Submodule.sum_mem _ fun i _ ↦ absorption_aux_image K X i.val .Y i.property _
  have hω : D.part .X (K.H.ω ξ) = 0 :=
    privateBasesAndResiduals_aux_other D least.2.1.1 (Z := .Y) (by intro h; cases h)
      (absorption_aux_anchors hy ξ)
  have part : D.part .X W = D.part .X U := by
    rw [split]
    exact (map_add (privateBasesAndResiduals_aux_part D .X) U V).trans
      (show D.part .X U + D.part .X V = D.part .X U by rw [zero,add_zero])
  change (∀ j, absorption_aux_valid y (G (e j))) ∧
      (∑ j, absorption_aux_out y (G (e j))) = P (K.H.ω ξ) ↔
    (∀ j, absorption_aux_valid x (K.site j)) ∧ W = K.H.ω ξ
  rw [valid,total,← part]
  constructor
  · rintro ⟨⟨a,hx⟩,eq⟩
    have h := congrArg (· ∘ finSumFinEquiv) eq
    unfold P at h
    rw [absorption_aux_apply,absorption_aux_apply] at h
    refine ⟨a,privateBasesAndResiduals_aux_eq D ?_ (funext fun i ↦ congrFun h (.inr i))⟩
    rintro (_|_)
    · exact hx.trans hω.symm
    exact funext fun i ↦ congrFun h (.inl i)
  rintro ⟨a,eq⟩
  exact ⟨⟨a,by rw [eq,hω]⟩,congrArg P eq⟩

theorem absorption_aux_relation (x : Fin (b.size + K.newCols) → ℚ) (ξ : zeroSum b.m) :
    let y := fun i : Fin (absorption_aux_n K X) ↦
      if hi : i.val < b.size + K.newCols then x ⟨i.val, hi⟩ else 0
    relation (absorption_aux_host D η sep least.2.1.1 hy)
      (absorption_aux_group K D η sep least hy ∘ absorption_aux_sites K X) y ξ ↔
    relation K.H K.site x ξ := by
  intro y
  have ext : y = Sum.elim x 0 ∘ (absorption_aux_labels K X).symm := by
    funext i
    obtain ⟨j|j, rfl⟩ := (absorption_aux_labels K X).surjective i
    · refine Eq.trans ?_ (absorption_aux_oldVal K X x 0 j).symm
      change (if h : j.val < b.size + K.newCols then x ⟨j.val, h⟩ else 0) = x j
      rw [dite_eq_left j.isLt]
    refine Eq.trans ?_ (absorption_aux_newVal K X x 0 j).symm
    have h : ¬(absorption_aux_labels K X (.inr j)).val < b.size + K.newCols :=
      Nat.not_lt.mpr (Nat.le_add_right _ ((X.orderIsoOfFin rfl).symm j).val)
    exact dite_eq_right h
  rw [ext, absorption_aux_fullRelation K D η sep least hy]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  rfl

def absorption_aux_K : Configuration b where
  newCols := K.newCols + X.card
  H := absorption_aux_host D η sep least.2.1.1 hy
  s := (absorption_aux_ylist K X).card + 1
  site := absorption_aux_group K D η sep least hy ∘ absorption_aux_sites K X
  partition := absorption_aux_partition K D η sep least hy
  recovers := by
    intro x ξ
    let u := Fin.append x (0 : Fin K.newCols → ℚ)
    have ext : (fun i : Fin (absorption_aux_n K X) ↦
        if hi : i.val < b.size + K.newCols then u ⟨i.val, hi⟩ else 0) =
        Fin.append x (0 : Fin (K.newCols + X.card) → ℚ) := by
      funext i
      induction i using Fin.addCases with
      | left j =>
        have h : (Fin.castAdd (K.newCols + X.card) j).val < b.size + K.newCols :=
          j.isLt.trans_le (Nat.le_add_right _ _)
        rw [dite_eq_left h, Fin.append_left]
        exact Fin.append_left x (0 : Fin K.newCols → ℚ) j
      | right j =>
        rw [Fin.append_right]
        split
        · rename_i h
          have hj : j.val < K.newCols := Nat.lt_of_add_lt_add_left h
          exact Fin.append_right x (0 : Fin K.newCols → ℚ) ⟨j.val, hj⟩
        · rfl
    rw [← ext]
    exact (absorption_aux_relation K D η sep least hy u ξ).trans (K.recovers x ξ)

end

section

variable {Ω : Type} {E : Env Ω} {n d : Ω → ℕ}
  {x y : ∀ u, Fin (d u) → ℚ}

theorem absorption_aux_eqRun (hx : SP E (fun u ↦ .rats (x u)))
    (hy : SP E (fun u ↦ .rats (y u))) :
    SP E (fun u ↦ .bit (decide (x u = y u))) := by
  have h : SP E (fun u ↦ .bit (decide (∀ i, x u i = y u i))) :=
    hx.len.all fun _ l hi ↦ ((hx.pull l).entry hi).eqQ ((hy.pull l).entry hi)
  exact h.iff fun u ↦ (funext_iff).symm

theorem absorption_aux_negRun (hx : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .rats (-x u)) :=
  hx.len.vector fun _ l hi ↦ ((hx.pull l).entry hi).negQ

private theorem absorption_aux_pmRun (hx : SP E (fun u ↦ .rats (x u)))
    (hy : SP E (fun u ↦ .rats (y u))) :
    SP E (fun u ↦ .bit (decide (commonResidualSign_aux_pm (x u) (y u)))) :=
  ((absorption_aux_eqRun hx hy).disj (absorption_aux_eqRun hx (absorption_aux_negRun hy))).iff
    fun _ ↦ Iff.rfl

variable {m ν : Ω → ℕ} {H : ∀ u, Host (m u)} {X : ∀ u, Finset (Fin (H u).h)}
  {D : ∀ u, Coordinates (H u) (X u) (ν u)} {η : Ω → ℤˣ}

private theorem absorption_aux_posRun (hd : SP E (fun u ↦ (D u).encode (η u))) (Z : Side) :
    SP E (fun u ↦ .indices fun i ↦ ((D u).I Z i).val) ∧
    SP E (fun u ↦ .indices fun i ↦ ((D u).pos (.inl ⟨Z,i⟩)).val) := by
  have h : SP E (fun u ↦ (D u).privateOutput Z) := by
    cases Z
    · exact hd.snd.fst.snd.fst.fst
    exact hd.snd.fst.snd.fst.snd
  exact ⟨h.len.vec fun _ l hi ↦ ((h.pull l).get (i := Sigma.snd) hi).fst,
    h.len.vec fun _ l hi ↦ ((h.pull l).get (i := Sigma.snd) hi).snd⟩

private theorem absorption_aux_comRun (hd : SP E (fun u ↦ (D u).encode (η u))) :
    SP E (fun u ↦ .indices fun i ↦ ((D u).pos (.inr i)).val) := by
  have h := hd.snd.fst.snd.snd
  exact h.len.vec fun _ l hi ↦ ((h.pull l).get (i := Sigma.snd) hi).snd

private def absorption_aux_projection {m ν : ℕ} {H : Host m} {X : Finset (Fin H.h)}
    (D : Coordinates H X ν) :=
  ((overQ D.Q)⁻¹).submatrix (absorption_aux_index D) id

private theorem absorption_aux_projectRun (hd : SP E (fun u ↦ (D u).encode (η u))) :
    SP E (fun u ↦ .mat (absorption_aux_projection (D u))) := by
  have hq : SP E (fun u ↦ .mat (overQ (D u).Q)) := hd.snd.fst.fst
  have hi := hq.invertQ fun u ↦ isUnit_iff_ne_zero.mp (privateBasesAndResiduals_aux_unit (D u))
  exact hi.pickRows (coordinatesAtASeparation_aux_append (absorption_aux_posRun hd .Y).2
    (absorption_aux_comRun hd))

private theorem absorption_aux_rawRun (hh : SP E (fun u ↦ (H u).input))
    (hx : SP E (fun u ↦ .mask (X u))) (hd : SP E (fun u ↦ (D u).encode (η u)))
    (sep : ∀ u, (D u).Separator (η u)) :
    SP E (fun u ↦ .mat (overQ (absorption_aux_C (D u) (η u)))) ∧
      SP E (fun u ↦ .idx (absorption_aux_entries (D u) (η u)).length) := by
  have hc : SP E (fun u ↦ .mat (overQ (H u).C)) := hh.snd.fst
  have hs : SP E (fun u ↦ .list .rats ((D u).separatorColumns (η u))) := hd.snd.snd.fst.snd
  have hi := hx.findingSeparation_aux_otherShore.orderedIndices fun _ ↦ rfl
  have cols : SP E (fun u ↦ .vec (X u)ᶜ.card fun i ↦ .rats
      ((overQ (H u).C).col ((X u)ᶜ.orderEmbOfFin rfl i))) :=
    hi.len.vec fun _ l hj ↦ (hc.pull l).matrixColumn ((hi.pull l).indexAt hj)
  have entries : SP E (fun u ↦ .list .rats (absorption_aux_entries (D u) (η u))) :=
    (Run.toList (x := fun u i ↦ (overQ (H u).C).col ((X u)ᶜ.orderEmbOfFin rfl i))
      (e := fun _ ↦ Value.rats) cols).append hs
  have hp := absorption_aux_projectRun hd
  have trans : SP E (fun u ↦ .mat (absorption_aux_raw (D u) (η u))ᵀ) :=
    entries.len.vec fun _ l hi ↦ (hp.pull l).mulVec ((entries.pull l).listGet (i := Sigma.snd) hi)
  refine ⟨(trans.transposed hp.len).congr fun u ↦ ?_,entries.len⟩
  rw [absorption_aux_cast _ _ (sep u),transpose_transpose]

private theorem absorption_aux_matrixRun (hh : SP E (fun u ↦ (H u).input))
    (hx : SP E (fun u ↦ .mask (X u))) (hd : SP E (fun u ↦ (D u).encode (η u)))
    (sep : ∀ u, (D u).Separator (η u)) (dim : ∀ u, finrank ℚ (shared (H u) (X u)) = ν u)
    (hy : ∀ u, SpansAnchors (H u) (X u)ᶜ) :
    let A := fun u ↦ absorption_aux_host (D u) (η u) (sep u) (dim u) (hy u)
    SP E (fun u ↦ .mat (overQ (A u).C)) ∧ SP E (fun u ↦ .idx (A u).h) := by
  obtain ⟨hc,hn⟩ := absorption_aux_rawRun hh hx hd sep
  have hk := firstConfiguration_aux_keepRun hc hn
  exact ⟨hc.pickColumns (hk.orderedIndices fun _ ↦ rfl),hk.card⟩

end

section

variable {Ω : Type} {E : Env Ω} {m : Ω → ℕ} {H A : ∀ u, Host (m u)}
  {i j : ∀ u, Fin (m u)}

theorem absorption_aux_anchorRead (hh : SP E (fun u ↦ (H u).input))
    (hi : SP E (fun u ↦ .idx (i u).val)) (hj : SP E (fun u ↦ .idx (j u).val))
    (lt : ∀ u, i u < j u) :
    SP E (fun u ↦ .rats ((H u).ω (difference (i u) (j u)))) := by
  let c := fun u ↦ (H u).anchor (i u) (j u) (lt u)
  let a := fun u ↦ (overQ (H u).C).col (c u)
  let v := fun u ↦ (H u).ω (difference (i u) (j u))
  have tab : SP E (fun u ↦ .pair (.idx (c u).val) (.bit (decide (v u = a u)))) := by
    refine ((hh.snd.snd.get (i := i) hi).get (i := j) hj).congr fun u ↦ ?_
    rw [dite_eq_left (lt u)]
  have hc : SP E (fun u ↦ .mat (overQ (H u).C)) := hh.snd.fst
  have ha : SP E (fun u ↦ .rats (a u)) := hc.matrixColumn (t := c) tab.fst
  refine (tab.snd.ite ha (absorption_aux_negRun ha)).congr fun u ↦ ?_
  split
  · exact congrArg Value.rats (by symm; assumption)
  · exact congrArg Value.rats (((H u).anchored _ _ (lt u)).resolve_left (by assumption)).symm

private theorem absorption_aux_anchorWrite
    (hc : SP E (fun u ↦ .mat (overQ (A u).C))) (hn : SP E (fun u ↦ .idx (A u).h))
    (lt : ∀ u, i u < j u) (hv : SP E (fun u ↦ .rats ((A u).ω (difference (i u) (j u))))) :
    SP E (fun u ↦ let c := (A u).anchor (i u) (j u) (lt u)
      .pair (.idx c.val) (.bit (decide ((A u).ω (difference (i u) (j u)) = (overQ (A u).C).col c)))) := by
  let v := fun u ↦ (A u).ω (difference (i u) (j u))
  let c := fun u ↦ (A u).anchor (i u) (j u) (lt u)
  let R := fun u k ↦ commonResidualSign_aux_pm (v u) ((overQ (A u).C).col k)
  have hit (u) : R u (c u) := (A u).anchored _ _ (lt u)
  have ex (u) : ∃ k, R u k := ⟨c u,hit u⟩
  have idx : SP E (fun u ↦ .idx (c u).val) := by
    refine (hn.selectIndex (R := R) ex ?_).congr fun u ↦ ?_
    · intro F l hk
      exact absorption_aux_pmRun (hv.pull l) ((hc.pull l).matrixColumn hk)
    have par (k) (h : R u k) : Parallel ((overQ (A u).C).col k) (v u) := by
      obtain ⟨s,hs⟩ := absorption_aux_signed h
      rw [hs]
      exact ⟨absorption_aux_nz,smul_ne_zero s.ne_zero absorption_aux_nz,
        (s : ℚ)⁻¹,(inv_smul_smul₀ s.ne_zero _).symm⟩
    exact congrArg (fun k : Fin (A u).h ↦ Value.idx k.val)
      (absorption_aux_unique (A u) (par _ (pick_spec (ex u))) (par _ (hit u)))
  exact idx.both (absorption_aux_eqRun hv (hc.matrixColumn (t := c) idx))

private theorem absorption_aux_hostRun
    (hh : SP E (fun u ↦ (H u).input))
    (hc : SP E (fun u ↦ .mat (overQ (A u).C))) (hn : SP E (fun u ↦ .idx (A u).h))
    {P : ∀ u, Matrix (Fin (A u).d) (Fin (H u).d) ℚ}
    (hp : SP E (fun u ↦ .mat (P u))) (eq : ∀ u ξ, P u *ᵥ (H u).ω ξ = (A u).ω ξ) :
    SP E (fun u ↦ (A u).input) := by
  have hm : SP E (fun u ↦ .idx (m u)) := hh.snd.snd.len
  refine hn.both (hc.both (hm.vec fun F l hi ↦ (hm.pull l).vec fun G r hj ↦ ?_))
  let cmp := fun i : Steps (fun i : Steps m ↦ m i.1) ↦ i.1.2 < i.2
  have t : SP G (fun i ↦ .bit (decide (cmp i))) := (hi.pull r).lt hj
  apply t.branch
  · let s := G.on_lift cmp
    let p := s.trans (r.trans l)
    let a := fun i : {i // cmp i} ↦ i.val.1.2
    let b := fun i : {i // cmp i} ↦ i.val.2
    have lt : ∀ i, a i < b i := fun i ↦ i.property
    have v := absorption_aux_anchorRead (i := a) (j := b) (hh.pull p) (hi.pull (s.trans r))
      (hj.pull s) lt
    have w := absorption_aux_anchorWrite (i := a) (j := b) (hc.pull p) (hn.pull p) lt
      (((hp.pull p).mulVec v).congr fun i ↦ congrArg Value.rats (eq _ _))
    exact w.congr fun i ↦ by rw [dite_eq_left (show i.val.1.2 < i.val.2 from i.property)]
  exact (Run.no _).congr fun i ↦ by rw [dite_eq_right (show ¬i.val.1.2 < i.val.2 from i.property)]

end

section

variable {Ω : Type} {E : Env Ω} {m n d : Ω → ℕ} {A : ∀ u, Host (m u)}

private theorem absorption_aux_targetsRun {I : Ω → Type} [∀ u, Fintype (I u)]
    {v : ∀ u, I u → Fin (A u).d → ℚ} {l : Ω → ℕ}
    (f : ∀ u, Fin (l u) → I u) (onto : ∀ u, Function.Surjective (f u))
    (ha : SP E (fun u ↦ (A u).input))
    (hv : SP E (fun u ↦ .vec (l u) fun i ↦ .rats (v u (f u i)))) :
    SP E (fun u ↦ .mask (absorption_aux_targets (A u) (v u))) := by
  have hc : SP E (fun u ↦ .mat (overQ (A u).C)) := ha.snd.fst
  refine ha.fst.mask fun F r hj ↦ ?_
  let R := fun j : Steps (fun u ↦ (A u).h) ↦ fun i : Fin (l j.1) ↦
    commonResidualSign_aux_pm (v j.1 (f j.1 i)) ((overQ (A j.1).C).col j.2)
  refine ((hv.len.pull r).any (R := R) ?_).iff fun j ↦ ?_
  · intro G s hi
    exact absorption_aux_pmRun ((hv.pull (s.trans r)).get (i := Sigma.snd) hi)
      (((hc.pull r).matrixColumn hj).pull s)
  simp only [absorption_aux_targets,Finset.mem_filter,Finset.mem_univ,true_and,R]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨f j.1 i,hi⟩
  rintro ⟨i,hi⟩
  obtain ⟨k,rfl⟩ := onto j.1 i
  exact ⟨k,hi⟩

variable {ν : Ω → ℕ} {H : ∀ u, Host (m u)} {X : ∀ u, Finset (Fin (H u).h)}
  {D : ∀ u, Coordinates (H u) (X u) (ν u)} {η : Ω → ℤˣ}
  (sep : ∀ u, (D u).Separator (η u)) (dim : ∀ u, finrank ℚ (shared (H u) (X u)) = ν u)
  (hy : ∀ u, SpansAnchors (H u) (X u)ᶜ)

private theorem absorption_aux_yTRun {F : ∀ u, Site (n u) (H u)}
    (hh : SP E (fun u ↦ (H u).input)) (hd : SP E (fun u ↦ (D u).encode (η u)))
    (ha : SP E (fun u ↦ (absorption_aux_host (D u) (η u) (sep u) (dim u) (hy u)).input))
    (hf : SP E (fun u ↦ .mask (F u).T)) :
    SP E (fun u ↦ .mask (absorption_aux_targets (absorption_aux_host (D u) (η u) (sep u)
      (dim u) (hy u)) (absorption_aux_yvectors (D u) (F u)))) := by
  let f := fun u ↦ ((F u).T.orderIsoOfFin rfl).toEquiv
  have h := hf.orderedIndices fun _ ↦ rfl
  have hc : SP E (fun u ↦ .mat (overQ (H u).C)) := hh.snd.fst
  have hp := absorption_aux_projectRun hd
  apply absorption_aux_targetsRun (fun u ↦ f u) (fun u ↦ (f u).surjective) ha
  exact hf.card.vec fun _ l hi ↦ (hp.pull l).mulVec ((hc.pull l).matrixColumn ((h.pull l).indexAt hi))

private theorem absorption_aux_starTRun (hd : SP E (fun u ↦ (D u).encode (η u)))
    (ha : SP E (fun u ↦ (absorption_aux_host (D u) (η u) (sep u) (dim u) (hy u)).input)) :
    SP E (fun u ↦ .mask (absorption_aux_targets (absorption_aux_host (D u) (η u) (sep u)
      (dim u) (hy u)) (absorption_aux_starvec (D u) (η u)))) := by
  let L := fun u ↦ (D u).separatorColumns (η u)
  let f := fun u (i : Fin (L u).length) ↦
    (⟨(L u).get i,List.mem_toFinset.mpr ((L u).get_mem i)⟩ : ↥((D u).T (η u)))
  have onto (u) : Function.Surjective (f u) := by
    intro w
    obtain ⟨i,e⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (show w.val ∈ (L u).toFinset from w.property))
    exact ⟨i,Subtype.ext e⟩
  have hs : SP E (fun u ↦ .list .rats (L u)) := hd.snd.snd.fst.snd
  have hp := absorption_aux_projectRun hd
  apply absorption_aux_targetsRun f onto ha
  exact hs.len.vec fun _ l hi ↦ (hp.pull l).mulVec ((hs.pull l).listGet (i := Sigma.snd) hi)

end

section

variable {m n n' p : ℕ} {H : Host m} {X : Finset (Fin H.h)} {ν : ℕ}

private theorem absorption_aux_mapOrder (s : Finset (Fin n)) (f : Fin n ↪ Fin n')
    (val : ∀ i, (f i).val = i.val)
    (i : Fin s.card) (j : Fin (s.map f).card) (eq : i.val = j.val) :
    (Finset.equivMap f s).symm ((s.map f).orderIsoOfFin rfl j) = s.orderIsoOfFin rfl i := by
  have inc : StrictMono f := fun a b lt ↦ show (f a).val < (f b).val by rw [val,val]; exact lt
  have order := Finset.orderEmbOfFin_unique (s := s.map f) (Finset.card_map f)
    (fun i ↦ Finset.mem_map_of_mem f (s.orderEmbOfFin_mem rfl i)) (inc.comp (s.orderEmbOfFin rfl).strictMono)
  apply (Finset.equivMap f s).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  change (s.map f).orderEmbOfFin rfl j = (f ∘ s.orderEmbOfFin rfl) i
  exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr eq.symm).trans (congrFun order i).symm

private theorem absorption_aux_mapMatrix (s : Finset (Fin n)) (f : Fin n ↪ Fin n')
    (val : ∀ i, (f i).val = i.val) (M : Matrix (Fin p) s ℤ) :
    Value.integerMatrix (M.submatrix id (s.orderIsoOfFin rfl)) =
      .integerMatrix ((M.submatrix id (Finset.equivMap f s).symm).submatrix id
        ((s.map f).orderIsoOfFin rfl)) := by
  refine congrArg (Value.vec _) (funext fun i ↦ ?_)
  refine Value.vec_eq (Finset.card_map f).symm fun a b eq ↦ ?_
  simp only [submatrix_apply,id_eq,absorption_aux_mapOrder s f val a b eq]

private theorem absorption_aux_mapP (D : Coordinates H X ν) (F : Site n H) :
    absorption_aux_projection D * overQ (F.P.submatrix id (F.F.orderIsoOfFin rfl)) =
      overQ ((absorption_aux_restrict D F.P).submatrix id (F.F.orderIsoOfFin rfl)) := by
  ext i j
  change _ = overQ (D.Q⁻¹ * F.P) (absorption_aux_index D i) (F.F.orderIsoOfFin rfl j)
  rw [absorption_aux_Qmul]
  rfl

end

section

variable {Ω : Type} {E : Env Ω} {m n n' ν : Ω → ℕ} {H : ∀ u, Host (m u)}
  {X : ∀ u, Finset (Fin (H u).h)} {D : ∀ u, Coordinates (H u) (X u) (ν u)} {η : Ω → ℤˣ}
  (sep : ∀ u, (D u).Separator (η u)) (dim : ∀ u, finrank ℚ (shared (H u) (X u)) = ν u)
  (hy : ∀ u, SpansAnchors (H u) (X u)ᶜ)

private theorem absorption_aux_mapMask {S : ∀ u, Finset (Fin (n u))}
    (f : ∀ u, Fin (n u) ↪ Fin (n' u)) (val : ∀ u i, (f u i).val = i.val)
    (hs : SP E (fun u ↦ .mask (S u))) (hn : SP E (fun u ↦ .idx (n' u))) :
    SP E (fun u ↦ .mask ((S u).map (f u))) := by
  refine hn.mask fun F l hj ↦ ?_
  let R := fun i : Steps n' ↦ fun j : Fin (n i.1) ↦ j ∈ S i.1 ∧ j.val = i.2.val
  refine ((hs.len.pull l).any (R := R) ?_).iff fun i ↦ ?_
  · intro G r hk
    exact ((hs.pull (r.trans l)).mem hk).conj (hk.eq (hj.pull r))
  simp only [R,Finset.mem_map,Fin.ext_iff,val]

private theorem absorption_aux_yRun {F : ∀ u, Site (n u) (H u)}
    (f : ∀ u, Fin (n u) ↪ Fin (n' u)) (val : ∀ u i, (f u i).val = i.val)
    (fy : ∀ u, ¬absorption_aux_onX (X u) (F u))
    (hh : SP E (fun u ↦ (H u).input)) (hd : SP E (fun u ↦ (D u).encode (η u)))
    (ha : SP E (fun u ↦ (absorption_aux_host (D u) (η u) (sep u) (dim u) (hy u)).input))
    (hf : SP E (fun u ↦ (F u).encode)) (hn : SP E (fun u ↦ .idx (n' u))) :
    SP E (fun u ↦ (absorption_aux_ysite (D u) (η u) (sep u) (dim u) (hy u)
      (f u) (F u) (fy u)).encode) := by
  have hs := absorption_aux_mapMask f val hf.fst hn
  have ht := absorption_aux_yTRun (F := F) sep dim hy hh hd ha hf.snd.snd.snd.snd
  have hp : SP E (fun u ↦ .mat (overQ ((F u).P.submatrix id ((F u).F.orderIsoOfFin rfl)))) :=
    hf.snd.snd.snd.fst
  have h := (absorption_aux_projectRun hd).matrixMul hp hf.fst.card
  refine hs.both ((hf.snd.fst.congr ?_).both ((hf.snd.snd.fst.congr ?_).both ((h.congr ?_).both ht)))
  · exact fun u ↦ absorption_aux_mapMatrix _ _ (val u) (F u).M
  · intro u
    apply congrArg (Value.vec _)
    exact funext fun i ↦ congrArg Value.idx (val u ((F u).B i).val).symm
  · intro u
    rw [absorption_aux_mapP]
    exact absorption_aux_mapMatrix _ _ (val u) (absorption_aux_restrict (D u) (F u).P)

end

section

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {J : Ω → Type} [∀ u, Fintype (J u)]
  {k : ∀ u, J u ↪ Fin (n u)} {v : ∀ u, J u → Value}
  {L : ∀ u, List (List (J u))}

private def absorption_aux_table {J : Type} {n : ℕ} (k : J ↪ Fin n) (v : J → Value) :=
  Value.list (Value.list fun j ↦ .pair (.idx (k j).val) (v j))

omit [(u : Ω) → Fintype (J u)] in
private theorem absorption_aux_find {j : ∀ u, Fin (n u)}
    (ht : SP E (fun u ↦ absorption_aux_table (k u) (v u) (L u)))
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .bit (decide (∃ i : Fin (L u).length,
      ∃ r : Fin ((L u).get i).length, (k u (((L u).get i).get r)).val = (j u).val))) := by
  unfold absorption_aux_table at ht
  refine ht.len.any fun F l hi ↦ ?_
  have h := (ht.pull l).listGet (i := Sigma.snd) hi
  exact h.len.any fun G s hr ↦ ((h.pull s).listGet (i := Sigma.snd) hr).fst.eq (hj.pull (s.trans l))

private theorem absorption_aux_tableRun
    (cover : ∀ u j, ∃ l ∈ L u, j ∈ l)
    (ht : SP E (fun u ↦ absorption_aux_table (k u) (v u) (L u)))
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mask (absorption_aux_range (k u))) ∧
      SP E (fun u ↦ .vec (absorption_aux_range (k u)).card fun i ↦
        v u ((absorption_aux_enum (k u)).symm
          ((absorption_aux_range (k u)).orderIsoOfFin rfl i))) := by
  let R := fun u (a : Fin (n u)) (i : Fin (L u).length) ↦
    ∃ r : Fin ((L u).get i).length, (k u (((L u).get i).get r)).val = a.val
  have mem (u) (a : Fin (n u)) : (∃ i, R u a i) ↔ a ∈ absorption_aux_range (k u) := by
    constructor
    · rintro ⟨i,r,e⟩
      exact Finset.mem_map.mpr ⟨_,Finset.mem_univ _,Fin.ext e⟩
    intro ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨l,hl,hj⟩ := cover u j
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hl
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp hj
    exact ⟨i,r,rfl⟩
  have mask : SP E (fun u ↦ .mask (absorption_aux_range (k u))) := by
    refine hn.mask fun F l hj ↦ ?_
    exact (absorption_aux_find (ht.pull l) hj).iff fun i ↦ mem _ _
  refine ⟨mask,mask.card.vec fun F l hi ↦ ?_⟩
  let S := Steps (fun u ↦ (absorption_aux_range (k u)).card)
  let a := fun i : S ↦ (absorption_aux_range (k i.1)).orderIsoOfFin rfl i.2
  let j := fun i : S ↦ (absorption_aux_enum (k i.1)).symm (a i)
  have key (i) : k i.1 (j i) = (a i).val :=
    congrArg Subtype.val ((absorption_aux_enum (k i.1)).apply_symm_apply _)
  have hv : SP F (fun i ↦ .idx (a i).val.val) :=
    ((mask.orderedIndices fun _ ↦ rfl).pull l).indexAt hi
  unfold absorption_aux_table at ht
  have ex (i : S) : ∃ z, R i.1 (a i).val z := (mem _ _).mpr (a i).property
  have sel : SP F (fun i ↦ .idx (pick (ex i)).val) := by
    refine (ht.len.pull l).selectIndex (R := fun i ↦ R i.1 (a i).val) ex ?_
    intro G s hz
    have h := (ht.pull (s.trans l)).listGet (i := Sigma.snd) hz
    exact h.len.any fun _ r hr ↦ ((h.pull r).listGet (i := Sigma.snd) hr).fst.eq
      (hv.pull (r.trans s))
  let row := fun i : S ↦ (L i.1).get (pick (ex i))
  have h := (ht.pull l).listGet (i := fun i ↦ pick (ex i)) sel
  let B := fun (i : S) (r : Fin (row i).length) ↦
    (k i.1 ((row i).get r)).val = (a i).val.val
  have found (i : S) : ∃ r, B i r := pick_spec (ex i)
  have idx := h.len.selectIndex (R := B) found fun _ r hr ↦
    ((h.pull r).listGet (i := Sigma.snd) hr).fst.eq (hv.pull r)
  refine (h.listGet (i := fun i ↦ pick (found i)) idx).snd.congr fun i ↦ ?_
  exact congrArg (v i.1) ((k i.1).injective ((Fin.ext (pick_spec (found i))).trans (key i).symm))

end

section

variable {Ω : Type} {E : Env Ω} {n m p : Ω → ℕ} {J : Ω → Type} [∀ u, Fintype (J u)]
  {k : ∀ u, J u ↪ Fin (n u)} {v : ∀ u, J u → Value}

private theorem absorption_aux_sort {q : ∀ u, Fin (m u) → ℕ}
    (old : ∀ u i, Fin (q u i) → J u) (new : ∀ u, Fin (p u) → J u)
    (cover : ∀ u j, (∃ i a, old u i a = j) ∨ ∃ a, new u a = j)
    (hn : SP E (fun u ↦ .idx (n u)))
    (ho : SP E (fun u ↦ .vec (m u) fun i ↦ .vec (q u i) fun a ↦
      .pair (.idx (k u (old u i a)).val) (v u (old u i a))))
    (ht : SP E (fun u ↦ .vec (p u) fun a ↦ .pair (.idx (k u (new u a)).val) (v u (new u a)))) :
    SP E (fun u ↦ .mask (absorption_aux_range (k u))) ∧
      SP E (fun u ↦ .vec (absorption_aux_range (k u)).card fun i ↦
        v u ((absorption_aux_enum (k u)).symm
          ((absorption_aux_range (k u)).orderIsoOfFin rfl i))) := by
  let L := fun u ↦ List.ofFn (new u) :: List.ofFn fun i ↦ List.ofFn (old u i)
  let enc := fun u (a : J u) ↦ Value.pair (.idx (k u a).val) (v u a)
  have cov (u) (j : J u) : ∃ l ∈ L u, j ∈ l := by
    rcases cover u j with ⟨i,a,rfl⟩|⟨a,rfl⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩),List.mem_ofFn.mpr ⟨a,rfl⟩⟩
    exact ⟨_,List.mem_cons_self,List.mem_ofFn.mpr ⟨a,rfl⟩⟩
  have h : SP E (fun u ↦ .vec (m u) fun i ↦ .list (enc u) (List.ofFn (old u i))) := by
    exact ho.congr fun u ↦ congrArg (Value.vec _) (funext fun i ↦ (Value.list_fn (enc u) (old u i)).symm)
  have main := Run.toList (x := fun u i ↦ List.ofFn (old u i)) (e := fun u ↦ Value.list (enc u)) h
  have top := Run.toList (x := new) (e := enc) ht
  exact absorption_aux_tableRun cov (main.cons (a := fun u ↦ List.ofFn (new u)) top) hn

end

section

variable {b : Block} (K : Configuration b) (X : Finset (Fin K.H.h))

private def absorption_aux_xlist := Finset.univ.filter (absorption_aux_isX K X)

private def absorption_aux_xorder : Fin (absorption_aux_xlist K X).card ≃ absorption_aux_XS K X :=
  ((absorption_aux_xlist K X).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight (fun i ↦ by simp [absorption_aux_xlist]))

private def absorption_aux_colOrder :=
  ((absorption_aux_S K X).orderIsoOfFin rfl).toEquiv.trans
    (absorption_aux_enum (absorption_aux_tag K X)).symm

private def absorption_aux_vecW :=
  (overQ (absorption_aux_W X (absorption_aux_F K X))).submatrix id (absorption_aux_colOrder K X)

end

section

variable {Ω : Type} {E : Env Ω} {b : Ω → Block} {K : ∀ u, Configuration (b u)}
  {X : ∀ u, Finset (Fin (K u).H.h)}

private theorem absorption_aux_vote (hk : SP E (fun u ↦ (K u).encode))
    (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .mask (absorption_aux_xlist (K u) (X u))) ∧
    SP E (fun u ↦ .mask (absorption_aux_ylist (K u) (X u))) := by
  have h : SP E (fun u ↦ .mask (absorption_aux_xlist (K u) (X u))) := by
    refine hk.snd.snd.len.mask fun F l hi ↦ ?_
    have ht := ((hk.snd.snd.pull l).get (i := Sigma.snd) hi).snd.snd.snd.snd
    exact ((ht.inter (hx.pull l).findingSeparation_aux_otherShore).card.lt
      (ht.inter (hx.pull l)).card).iff fun _ ↦ by simp [absorption_aux_xlist,absorption_aux_isX,
        absorption_aux_onX]
  exact ⟨h,h.findingSeparation_aux_otherShore.congr fun u ↦ congrArg Value.mask (by
    ext; simp [absorption_aux_ylist,absorption_aux_xlist])⟩

end

section

variable {Ω : Type} {E : Env Ω} {b : Ω → Block} {K : ∀ u, Configuration (b u)}
  {X : ∀ u, Finset (Fin (K u).H.h)}

private theorem absorption_aux_count (hk : SP E (fun u ↦ (K u).encode))
    (hx : SP E (fun u ↦ .mask (X u))) : SP E (fun u ↦ .idx (absorption_aux_n (K u) (X u))) :=
  hk.fst.fst.add (hk.fst.snd.add hx.card)

private theorem absorption_aux_colsRun (hk : SP E (fun u ↦ (K u).encode))
    (hx : SP E (fun u ↦ .mask (X u))) :
    SP E (fun u ↦ .mask (absorption_aux_S (K u) (X u))) ∧
    SP E (fun u ↦ .mat (absorption_aux_vecW (K u) (X u))) := by
  let g := fun u ↦ absorption_aux_xorder (K u) (X u)
  let F := fun u ↦ absorption_aux_F (K u) (X u)
  let old := fun u i (j : Fin (F u (g u i)).F.card) ↦
    (Sum.inl ⟨g u i,(F u (g u i)).F.orderIsoOfFin rfl j⟩ : absorption_aux_E (X u) (F u))
  let new := fun u (j : Fin (X u).card) ↦
    (Sum.inr ((X u).orderIsoOfFin rfl j) : absorption_aux_E (X u) (F u))
  let k := fun u ↦ absorption_aux_tag (K u) (X u)
  let v := fun u j ↦ Value.rats ((overQ (absorption_aux_W (X u) (F u))).col j)
  have cover (u) (j : absorption_aux_E (X u) (F u)) :
      (∃ i a, old u i a = j) ∨ ∃ a, new u a = j := by
    rcases j with ⟨i,j⟩|j
    · obtain ⟨i,rfl⟩ := (g u).surjective i
      obtain ⟨a,rfl⟩ := ((F u (g u i)).F.orderIsoOfFin rfl).surjective j
      exact Or.inl ⟨i,a,rfl⟩
    obtain ⟨a,rfl⟩ := ((X u).orderIsoOfFin rfl).surjective j
    exact Or.inr ⟨a,rfl⟩
  have hc : SP E (fun u ↦ .mat (overQ (K u).H.C)) := hk.snd.fst.snd.fst
  have ho : SP E (fun u ↦ .vec (absorption_aux_xlist (K u) (X u)).card fun i ↦
      .vec (F u (g u i)).F.card fun j ↦ .pair (.idx (k u (old u i j)).val) (v u (old u i j))) := by
    have hg := (absorption_aux_vote hk hx).1.orderedIndices fun _ ↦ rfl
    refine hg.len.vec fun D l hi ↦ ?_
    have hf : SP D (fun i ↦ (F i.1 (g i.1 i.2)).encode) :=
      (hk.snd.snd.pull l).get (i := fun i ↦ (g i.1 i.2).val) ((hg.pull l).indexAt hi)
    have hP : SP D (fun i ↦ let A := F i.1 (g i.1 i.2)
        .mat (overQ (A.P.submatrix id (A.F.orderIsoOfFin rfl)))) := hf.snd.snd.snd.fst
    have ha := hf.fst.orderedIndices fun _ ↦ rfl
    refine ha.len.vec fun G s hj ↦ ?_
    exact ((ha.pull s).indexAt hj).both ((hP.pull s).matrixColumn hj)
  have ht : SP E (fun u ↦ .vec (X u).card fun j ↦
      .pair (.idx (k u (new u j)).val) (v u (new u j))) := by
    have h := hx.orderedIndices fun _ ↦ rfl
    have hn := hk.fst.fst.add hk.fst.snd
    refine h.len.vec fun D l hj ↦ ?_
    refine (((hn.pull l).add hj).both ((hc.pull l).matrixColumn ((h.pull l).indexAt hj))).congr fun i ↦ ?_
    have eq : (k i.1 (new i.1 i.2)).val = (b i.1).size + (K i.1).newCols + i.2.val := by
      change (b i.1).size + (K i.1).newCols +
        (((X i.1).orderIsoOfFin rfl).symm ((X i.1).orderIsoOfFin rfl i.2)).val = _
      rw [OrderIso.symm_apply_apply]
    rw [eq]
    rfl
  obtain ⟨hs,hv⟩ := absorption_aux_sort (k := k) (v := v) old new cover (absorption_aux_count hk hx) ho ht
  have h : SP E (fun u ↦ .mat (absorption_aux_vecW (K u) (X u))ᵀ) := hv
  exact ⟨hs,(h.transposed hc.len).congr fun u ↦ by rw [transpose_transpose]⟩

end

section

variable {b : Block} (K : Configuration b) {X : Finset (Fin K.H.h)} {ν : ℕ}
  (D : Coordinates K.H X ν)

private def absorption_aux_Mrow (r : absorption_aux_R D (absorption_aux_F K X)) :=
  fun j ↦ overQ (absorption_aux_M D (absorption_aux_F K X)) r (absorption_aux_colOrder K X j)

private theorem absorption_aux_key (X : Finset (Fin K.H.h)) (j : Fin (absorption_aux_S K X).card) :
    absorption_aux_tag K X (absorption_aux_colOrder K X j) =
      (absorption_aux_S K X).orderEmbOfFin rfl j :=
  congrArg Subtype.val ((absorption_aux_enum (absorption_aux_tag K X)).apply_symm_apply _)

private theorem absorption_aux_oldRow (i : absorption_aux_XS K X)
    (r : Fin (absorption_aux_F K X i).r) (j : Fin (absorption_aux_S K X).card) :
    let F := absorption_aux_F K X i
    absorption_aux_Mrow K D (.inl ⟨i,r⟩) j =
      ∑ a, if (F.F.orderEmbOfFin rfl a).val = ((absorption_aux_S K X).orderEmbOfFin rfl j).val then
        overQ F.M r (F.F.orderIsoOfFin rfl a) else 0 := by
  intro F
  let f := fun a ↦ (Sum.inl ⟨i,F.F.orderIsoOfFin rfl a⟩ :
    absorption_aux_E X (absorption_aux_F K X))
  let c := absorption_aux_colOrder K X j
  have eq (a) : (F.F.orderEmbOfFin rfl a).val = ((absorption_aux_S K X).orderEmbOfFin rfl j).val ↔
      f a = c := by
    rw [← absorption_aux_key]
    exact (Fin.ext_iff (a := absorption_aux_tag K X (f a)) (b := absorption_aux_tag K X c)).symm.trans
      (absorption_aux_tag K X).injective.eq_iff
  simp_rw [eq]
  change overQ (absorption_aux_M D (absorption_aux_F K X)) (.inl ⟨i,r⟩) c = _
  by_cases h : ∃ a, f a = c
  · obtain ⟨a,ha⟩ := h
    rw [← ha,Finset.sum_eq_single a]
    · rw [ite_eq_left rfl]
      simp [f,F,absorption_aux_M,absorption_aux_diag,Shared.PortMinor.privateMat,
        absorption_aux_parts,overQ]
    · intro l _ ne
      apply ite_eq_right
      intro he
      exact ne ((F.F.orderIsoOfFin rfl).injective (eq_of_heq (Sigma.mk.inj (Sum.inl.inj he)).2))
    simp
  push Not at h
  rw [Finset.sum_eq_zero fun a _ ↦ ite_eq_right (h a)]
  rcases c with ⟨k,a⟩|c
  · have ne : i ≠ k := by
      rintro rfl
      obtain ⟨j,rfl⟩ := (F.F.orderIsoOfFin rfl).surjective a
      exact h j rfl
    simp [absorption_aux_M,absorption_aux_diag,Shared.PortMinor.privateMat,overQ,ne]
  exact Int.cast_zero

private def absorption_aux_QW := (overQ D.Q)⁻¹ * absorption_aux_vecW K X

private theorem absorption_aux_newRow (i : Fin (privateSize K.H X ν .X)) :
    absorption_aux_Mrow K D (.inr i) = absorption_aux_QW K D (D.pos (.inl ⟨.X,i⟩)) := by
  ext j
  change overQ (D.Q⁻¹ * absorption_aux_W X (absorption_aux_F K X)) (D.pos (.inl ⟨.X,i⟩))
    (absorption_aux_colOrder K X j) = _
  rw [absorption_aux_Qmul]
  rfl

end

section

variable {Ω : Type} {E : Env Ω} {b : Ω → Block} {K : ∀ u, Configuration (b u)}
  {X : ∀ u, Finset (Fin (K u).H.h)} {ν : Ω → ℕ} {D : ∀ u, Coordinates (K u).H (X u) (ν u)}
  {η : Ω → ℤˣ}

private theorem absorption_aux_oldRowRun {i : ∀ u, absorption_aux_XS (K u) (X u)}
    {r : ∀ u, Fin (absorption_aux_F (K u) (X u) (i u)).r}
    (hf : SP E (fun u ↦ (absorption_aux_F (K u) (X u) (i u)).encode))
    (hr : SP E (fun u ↦ .idx (r u).val))
    (hs : SP E (fun u ↦ .mask (absorption_aux_S (K u) (X u)))) :
    SP E (fun u ↦ .rats (absorption_aux_Mrow (K u) (D u) (.inl ⟨i u,r u⟩))) := by
  let F := fun u ↦ absorption_aux_F (K u) (X u) (i u)
  let S := fun u ↦ absorption_aux_S (K u) (X u)
  have hm : SP E (fun u ↦ .mat (overQ ((F u).M.submatrix id ((F u).F.orderIsoOfFin rfl)))) :=
    hf.snd.fst
  have ho := hf.fst.orderedIndices fun _ ↦ rfl
  have ht := hs.orderedIndices fun _ ↦ rfl
  refine ht.len.vector fun B l hj ↦ ?_
  have key := (ht.pull l).indexAt hj
  have total : SP B (fun u ↦ .rat (∑ a, if ((F u.1).F.orderEmbOfFin rfl a).val =
      ((S u.1).orderEmbOfFin rfl u.2).val then overQ (F u.1).M (r u.1)
        ((F u.1).F.orderIsoOfFin rfl a) else 0)) := by
    refine (ho.len.pull l).sumQ fun C t ha ↦ ?_
    have eq := ((ho.pull (t.trans l)).indexAt ha).eq (key.pull t)
    have v := ((hm.line hr).pull (t.trans l)).entry ha
    exact (eq.ite v (Run.zeroQ C)).congr fun j ↦ by split <;> rfl
  exact total.congr fun u ↦ congrArg Value.rat (absorption_aux_oldRow _ _ _ _ _).symm

private theorem absorption_aux_posOf {n : Ω → ℕ} {S : ∀ u, Finset (Fin (n u))}
    {j : ∀ u, ↥(S u)} (hs : SP E (fun u ↦ .mask (S u)))
    (hj : SP E (fun u ↦ .idx (j u).val.val)) :
    SP E (fun u ↦ .idx (((S u).orderIsoOfFin rfl).symm (j u)).val) := by
  let f := fun u ↦ (S u).orderIsoOfFin rfl
  let R := fun u i ↦ f u i = j u
  have ex : ∀ u, ∃ i, R u i := fun u ↦ (f u).surjective _
  have h := hs.orderedIndices fun _ ↦ rfl
  refine (hs.card.selectIndex (R := R) ex ?_).congr fun u ↦ ?_
  · intro G l hi
    exact (((h.pull l).indexAt hi).eq (hj.pull l)).iff fun i ↦
      ⟨fun e ↦ Subtype.ext (Fin.ext e),fun e ↦ congrArg (fun a : ↥(S i.1) ↦ a.val.val) e⟩
  exact congrArg (fun a ↦ Value.idx (Fin.val a)) ((f u).eq_symm_apply.mpr (pick_spec (ex u)))

end

section

variable {Ω : Type} {E : Env Ω} {b : Ω → Block} {K : ∀ u, Configuration (b u)}
  {X : ∀ u, Finset (Fin (K u).H.h)} {ν : Ω → ℕ} {D : ∀ u, Coordinates (K u).H (X u) (ν u)}
  {η : Ω → ℤˣ}

set_option maxHeartbeats 800000 in
private theorem absorption_aux_rowsRun (hk : SP E (fun u ↦ (K u).encode))
    (hx : SP E (fun u ↦ .mask (X u))) (hd : SP E (fun u ↦ (D u).encode (η u)))
    (hs : SP E (fun u ↦ .mask (absorption_aux_S (K u) (X u))))
    (hw : SP E (fun u ↦ .mat (absorption_aux_QW (K u) (D u)))) :
    SP E (fun u ↦ .mask (absorption_aux_range (absorption_aux_rowTag (K u) (D u)))) ∧
    SP E (fun u ↦ .vec (absorption_aux_range (absorption_aux_rowTag (K u) (D u))).card
      fun i ↦ .rats (absorption_aux_Mrow (K u) (D u) (absorption_aux_order (K u) (D u) i))) := by
  let g := fun u ↦ absorption_aux_xorder (K u) (X u)
  let F := fun u ↦ absorption_aux_F (K u) (X u)
  let old := fun u i (j : Fin (F u (g u i)).r) ↦
    (Sum.inl ⟨g u i,j⟩ : absorption_aux_R (D u) (F u))
  let new := fun u (j : Fin (privateSize (K u).H (X u) (ν u) .X)) ↦
    (Sum.inr j : absorption_aux_R (D u) (F u))
  let k := fun u ↦ absorption_aux_rowTag (K u) (D u)
  let v := fun u j ↦ Value.rats (absorption_aux_Mrow (K u) (D u) j)
  have cover (u) (j : absorption_aux_R (D u) (F u)) :
      (∃ i a, old u i a = j) ∨ ∃ a, new u a = j := by
    rcases j with ⟨i,j⟩|j
    · obtain ⟨i,rfl⟩ := (g u).surjective i
      exact Or.inl ⟨i,j,rfl⟩
    exact Or.inr ⟨j,rfl⟩
  have ho : SP E (fun u ↦ .vec (absorption_aux_xlist (K u) (X u)).card fun i ↦
      .vec (F u (g u i)).r fun j ↦ .pair (.idx (k u (old u i j)).val) (v u (old u i j))) := by
    have hg := (absorption_aux_vote hk hx).1.orderedIndices fun _ ↦ rfl
    refine hg.len.vec fun B l hi ↦ ?_
    have hf : SP B (fun i ↦ (F i.1 (g i.1 i.2)).encode) :=
      (hk.snd.snd.pull l).get (i := fun i ↦ (g i.1 i.2).val) ((hg.pull l).indexAt hi)
    have ha := hf.snd.snd.fst
    refine ha.len.vec fun C s hj ↦ ?_
    exact ((ha.pull s).get (i := Sigma.snd) hj).both
      (absorption_aux_oldRowRun (E := C) (b := fun j ↦ b j.1.1) (K := fun j ↦ K j.1.1)
        (X := fun j ↦ X j.1.1) (ν := fun j ↦ ν j.1.1) (D := fun j ↦ D j.1.1) (i := fun j ↦ g j.1.1 j.1.2) (r := Sigma.snd)
        (hf.pull s) hj (hs.pull (s.trans l)))
  have ht : SP E (fun u ↦ .vec (privateSize (K u).H (X u) (ν u) .X) fun j ↦
      .pair (.idx (k u (new u j)).val) (v u (new u j))) := by
    obtain ⟨hI,hp⟩ := absorption_aux_posRun hd .X
    have hn := hk.fst.fst.add hk.fst.snd
    refine hI.len.vec fun B l hi ↦ ?_
    have index := absorption_aux_posOf (E := B) (S := fun i ↦ X i.1) (j := fun i ↦ ⟨(D i.1).I .X i.2,(D i.1).inside .X i.2⟩)
      (hx.pull l) ((hI.pull l).indexAt hi)
    exact ((hn.pull l).add index).both (((hw.pull l).line ((hp.pull l).indexAt hi)).congr
      fun i ↦ congrArg Value.rats (absorption_aux_newRow (K i.1) (D i.1) i.2).symm)
  exact absorption_aux_sort (k := k) (v := v) old new cover (absorption_aux_count hk hx) ho ht

end

section

variable {b : Block} (K : Configuration b) {X : Finset (Fin K.H.h)} {ν : ℕ}
  (D : Coordinates K.H X ν) (η : ℤˣ) (sep : D.Separator η)
  (least : LeastSeparation K.H ν X) (hy : SpansAnchors K.H Xᶜ)

private theorem absorption_aux_rowKeys :
    let A := absorption_aux_group K D η sep least hy none
    Value.indices (fun i ↦ (((absorption_aux_range (absorption_aux_rowTag K D)).orderEmbOfFin rfl i)).val) =
      .vec A.r fun i ↦ .idx (A.B i).val.val := by
  intro A
  apply congrArg (Value.vec _)
  funext i
  let t := absorption_aux_rowTag K D
  have key : t (absorption_aux_order K D i) = (absorption_aux_range t).orderEmbOfFin rfl i :=
    congrArg Subtype.val ((absorption_aux_enum t).apply_symm_apply _)
  exact congrArg (fun j : Fin (absorption_aux_n K X) ↦ Value.idx j.val) key.symm

private theorem absorption_aux_rowsP :
    let A := absorption_aux_group K D η sep least hy none
    let w := fun i ↦ D.pos (.inr i)
    let pad := fun _ : Fin (privateSize K.H X ν .Y) ↦
      Value.rats (0 : Fin (absorption_aux_S K X).card → ℚ)
    Value.vec (privateSize K.H X ν .Y + ν) (Fin.append pad
      (fun i ↦ Value.rats (absorption_aux_QW K D (w i)))) =
      .integerMatrix (A.P.submatrix id (A.F.orderIsoOfFin rfl)) := by
  intro A w pad
  apply congrArg (Value.vec _)
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    apply congrArg Value.rats
    ext j
    change (0 : ℚ) = ((Fin.append (0 : Fin (privateSize K.H X ν .Y) → ℤ)
      ((absorption_aux_N D (absorption_aux_F K X)).col (absorption_aux_colOrder K X j))
      (Fin.castAdd ν i) : ℤ) : ℚ)
    rw [Fin.append_left]
    exact Int.cast_zero.symm
  | right i =>
    rw [Fin.append_right]
    apply congrArg Value.rats
    ext j
    change absorption_aux_QW K D (w i) j = ((Fin.append (0 : Fin (privateSize K.H X ν .Y) → ℤ)
      ((absorption_aux_N D (absorption_aux_F K X)).col (absorption_aux_colOrder K X j))
      (Fin.natAdd (privateSize K.H X ν .Y) i) : ℤ) : ℚ)
    rw [Fin.append_right]
    change _ = overQ (D.Q⁻¹ * absorption_aux_W X (absorption_aux_F K X))
      (w i) (absorption_aux_colOrder K X j)
    rw [absorption_aux_Qmul]
    rfl

end

section

variable {Ω : Type} {E : Env Ω} {b : Ω → Block} {K : ∀ u, Configuration (b u)}
  {X : ∀ u, Finset (Fin (K u).H.h)} {ν : Ω → ℕ} {D : ∀ u, Coordinates (K u).H (X u) (ν u)}
  {η : Ω → ℤˣ}
  (sep : ∀ u, (D u).Separator (η u)) (least : ∀ u, LeastSeparation (K u).H (ν u) (X u))
  (hy : ∀ u, SpansAnchors (K u).H (X u)ᶜ)

set_option maxHeartbeats 800000 in
private theorem absorption_aux_starRun (hk : SP E (fun u ↦ (K u).encode))
    (hx : SP E (fun u ↦ .mask (X u))) (hd : SP E (fun u ↦ (D u).encode (η u)))
    (ha : SP E (fun u ↦ (absorption_aux_host (D u) (η u) (sep u) (least u).2.1.1 (hy u)).input)) :
    SP E (fun u ↦ (absorption_aux_group (K u) (D u) (η u) (sep u) (least u) (hy u) none).encode) := by
  obtain ⟨hs,hv⟩ := absorption_aux_colsRun hk hx
  have hq : SP E (fun u ↦ .mat (overQ (D u).Q)) := hd.snd.fst.fst
  have hw : SP E (fun u ↦ .mat (absorption_aux_QW (K u) (D u))) :=
    (hq.invertQ fun u ↦ isUnit_iff_ne_zero.mp (privateBasesAndResiduals_aux_unit (D u))).matrixMul hv hs.card
  obtain ⟨hr,hm⟩ := absorption_aux_rowsRun hk hx hd hs hw
  have hb := (hr.orderedIndices fun _ ↦ rfl).congr fun u ↦
    absorption_aux_rowKeys (K u) (D u) (η u) (sep u) (least u) (hy u)
  have ht := absorption_aux_starTRun sep (fun u ↦ (least u).2.1.1) hy hd ha
  have hz : SP E (fun u ↦ .vec (privateSize (K u).H (X u) (ν u) .Y) fun _ ↦
      .rats (0 : Fin (absorption_aux_S (K u) (X u)).card → ℚ)) :=
    (absorption_aux_posRun hd .Y).2.len.vec fun _ l _ ↦
      (hs.card.pull l).vector fun G _ _ ↦ Run.zeroQ G
  have hp := (hz.appendArray (hw.pickRows (absorption_aux_comRun hd))).congr fun u ↦
    absorption_aux_rowsP (K u) (D u) (η u) (sep u) (least u) (hy u)
  exact hs.both (hm.both (hb.both (hp.both ht)))

end

section

variable {Ω : Type} {E : Env Ω} {b : Ω → Block} {K : ∀ u, Configuration (b u)}
  {X : ∀ u, Finset (Fin (K u).H.h)} {ν : Ω → ℕ} {D : ∀ u, Coordinates (K u).H (X u) (ν u)}
  {η : Ω → ℤˣ}
  (sep : ∀ u, (D u).Separator (η u)) (least : ∀ u, LeastSeparation (K u).H (ν u) (X u))
  (hy : ∀ u, SpansAnchors (K u).H (X u)ᶜ)

private theorem absorption_aux_cons {s : Ω → ℕ} {v : ∀ u, Fin (s u + 1) → Value}
    (h : SP E (fun u ↦ v u 0)) (t : SP E (fun u ↦ .vec (s u) fun i ↦ v u i.succ)) :
    SP E (fun u ↦ .vec (s u + 1) (v u)) := by
  have a := Run.toList (x := fun u i ↦ v u i.succ) (e := fun _ ↦ id) t
  refine (a.cons (a := fun u ↦ v u 0) h).congr fun u ↦ ?_
  have hv := Value.list_fn id (v u)
  rw [List.ofFn_succ] at hv
  exact hv

private theorem absorption_aux_ySites (hk : SP E (fun u ↦ (K u).encode))
    (hx : SP E (fun u ↦ .mask (X u))) (hd : SP E (fun u ↦ (D u).encode (η u)))
    (ha : SP E (fun u ↦ (absorption_aux_host (D u) (η u) (sep u) (least u).2.1.1 (hy u)).input)) :
    SP E (fun u ↦ .vec (absorption_aux_ylist (K u) (X u)).card fun j ↦
      ((absorption_aux_K (K u) (D u) (η u) (sep u) (least u) (hy u)).site j.succ).encode) := by
  have h := (absorption_aux_vote hk hx).2.orderedIndices fun _ ↦ rfl
  refine h.len.vec fun B l hj ↦ ?_
  let g := fun i : Steps (fun u ↦ (absorption_aux_ylist (K u) (X u)).card) ↦
    (absorption_aux_ylist (K i.1) (X i.1)).orderEmbOfFin rfl i.2
  have fy (i) : ¬absorption_aux_onX (X i.1) ((K i.1).site (g i)) :=
    (Finset.mem_filter.mp ((absorption_aux_ylist (K i.1) (X i.1)).orderEmbOfFin_mem rfl i.2)).2
  have hf := (hk.snd.snd.pull l).get (i := g) ((h.pull l).indexAt hj)
  have main := absorption_aux_yRun (E := B) (D := fun i ↦ D i.1) (η := fun i ↦ η i.1)
    (F := fun i ↦ (K i.1).site (g i)) (fun i ↦ sep i.1) (fun i ↦ (least i.1).2.1.1)
    (fun i ↦ hy i.1) (fun i ↦ absorption_aux_old (K i.1) (X i.1)) (fun _ _ ↦ rfl)
    fy (hk.snd.fst.pull l) (hd.pull l) (ha.pull l) hf ((absorption_aux_count hk hx).pull l)
  refine main.congr fun i ↦ ?_
  change _ = (absorption_aux_group (K i.1) (D i.1) (η i.1) (sep i.1) (least i.1) (hy i.1)
    (absorption_aux_sites (K i.1) (X i.1) i.2.succ)).encode
  rw [absorption_aux_sites,Equiv.trans_apply,finSuccEquiv_succ]
  rfl

set_option maxHeartbeats 800000 in
theorem absorption_aux_program (hk : SP E (fun u ↦ (K u).encode))
    (hx : SP E (fun u ↦ .mask (X u))) (hd : SP E (fun u ↦ (D u).encode (η u))) :
    SP E (fun u ↦ (absorption_aux_K (K u) (D u) (η u) (sep u) (least u) (hy u)).encode) := by
  let dim := fun u ↦ (least u).2.1.1
  let A := fun u ↦ absorption_aux_host (D u) (η u) (sep u) (dim u) (hy u)
  obtain ⟨hc,hn⟩ := absorption_aux_matrixRun hk.snd.fst hx hd sep dim hy
  have ha : SP E (fun u ↦ (A u).input) :=
    absorption_aux_hostRun (H := fun u ↦ (K u).H) (A := A)
      (P := fun u ↦ absorption_aux_projection (D u)) hk.snd.fst hc hn
      (absorption_aux_projectRun hd) (fun _ _ ↦ rfl)
  refine (hk.fst.fst.both (hk.fst.snd.add hx.card)).both (ha.both (Q := fun _ _ ↦ True) ?_)
  apply absorption_aux_cons (s := fun u ↦ (absorption_aux_ylist (K u) (X u)).card)
    (v := fun u j ↦ ((absorption_aux_K (K u) (D u) (η u) (sep u) (least u) (hy u)).site j).encode)
  · exact absorption_aux_starRun sep least hy hk hx hd ha
  exact absorption_aux_ySites sep least hy hk hx hd ha

end

section

variable {Ω : Type} {N m n : Ω → ℕ} {H : ∀ u, Host (m u)}

theorem absorption_aux_siteWords {F : ∀ u, Site (n u) (H u)}
    (hn : Time N n) (hd : Time N (fun u ↦ (H u).d)) (hh : Time N (fun u ↦ (H u).h)) :
    Time N (fun u ↦ (F u).encode.words) := by
  have hF : Time N (fun u ↦ (F u).F.card) :=
    hn.mono fun u ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hr : Time N (fun u ↦ (F u).r) := hF.mono fun u ↦ by
    simpa using Fintype.card_le_of_embedding (F u).B
  exact WordCost.pair (WordCost.vec hn (.const 1))
    (WordCost.pair (WordCost.vec hr (WordCost.vec (hF.pull Sigma.fst) (.const 1)))
      (WordCost.pair (WordCost.vec hr (WordCost.index (hn.pull Sigma.fst)))
        (WordCost.pair (WordCost.vec hd (WordCost.vec (hF.pull Sigma.fst) (.const 1)))
          (WordCost.vec hh (.const 1)))))

end
end GroupOptimization.DeltaModularIP
end
