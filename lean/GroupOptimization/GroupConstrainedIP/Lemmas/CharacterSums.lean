import GroupOptimization.GroupConstrainedIP.Lemmas.LinkageData

/-!
# Character sums of bordered minors

Expand by permutations and then by the arc chosen in each row. Even when
the corner is nonzero, unmatched tails and heads must come from the border.
-/

noncomputable section

namespace GroupOptimization.GroupConstrainedIP
open GainGraphs
open scoped Classical

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G]

/-- Section 7.1. Independent variables for all arcs and vertices over ℂ. -/
abbrev Symbols (V E : Type) := MvPolynomial (E ⊕ V) ℂ

/-- Section 7.1. The common rational function field of all characters. -/
abbrev FunctionFieldOfGraph (V E : Type) := FractionRing (Symbols V E)

/-- Section 7.1. The generic matrix Ψχ, with a summand for each parallel arc. -/
def Ψ (D : GainMultidigraph V E G) (χ : AddChar G ℂ) : Matrix V V (FunctionFieldOfGraph V E) :=
  Matrix.of fun u v ↦ algebraMap (Symbols V E) (FunctionFieldOfGraph V E)
    ((if u = v then MvPolynomial.X (.inr u) else 0) -
      ∑ e, if D.tail e = u ∧ D.head e = v then
        MvPolynomial.X (.inl e) * MvPolynomial.C (χ (D.gain e)) else 0)

/-- Section 7.1. Restrict the inverse Tχ to A by B. -/
def linkageMatrix (D : GainMultidigraph V E G) (A B : Finset V) (χ : AddChar G ℂ) :=
  ((Ψ D χ)⁻¹).submatrix (Subtype.val : A → V) (Subtype.val : B → V)

namespace Borders

variable (D : GainMultidigraph V E G)

private def polynomial (χ : AddChar G ℂ) : Matrix V V (Symbols V E) :=
  Matrix.of fun u v ↦ (if u = v then MvPolynomial.X (.inr u) else 0) -
    ∑ e, if D.tail e = u ∧ D.head e = v then
      MvPolynomial.X (.inl e) * MvPolynomial.C (χ (D.gain e)) else 0

theorem nonsingular (χ : AddChar G ℂ) : (Ψ D χ).det ≠ 0 := by
  let ev := MvPolynomial.eval (Sum.elim (fun _ : E ↦ (0 : ℂ)) (fun _ : V ↦ 1))
  have h : ev (polynomial D χ).det = 1 := by
    rw [ev.map_det]
    have hm : (polynomial D χ).map ev = 1 := by
      ext u v
      simp [ev, polynomial, Matrix.one_apply, apply_ite, map_sum]
    change ((polynomial D χ).map ev).det = 1
    rw [hm, Matrix.det_one]
  intro hz
  change ((polynomial D χ).map (algebraMap (Symbols V E) (FunctionFieldOfGraph V E))).det = 0 at hz
  replace hz := ((algebraMap (Symbols V E) (FunctionFieldOfGraph V E)).map_det (polynomial D χ)).trans hz
  have hp := (IsFractionRing.injective (Symbols V E) (FunctionFieldOfGraph V E)).eq_iff.mp
    (hz.trans (map_zero _).symm)
  simp [hp] at h

private def unitColumns (V E : Type) {k : ℕ} (j : Fin k → V) :
    Matrix V (Fin k) (FunctionFieldOfGraph V E) :=
  Matrix.of fun v b ↦ if v = j b then 1 else 0

omit [Fintype E] in
private theorem selectSubmatrix (T : Matrix V V (FunctionFieldOfGraph V E)) {k : ℕ} (i j : Fin k → V) :
    (unitColumns V E i).transpose * T * unitColumns V E j = T.submatrix i j := by
  classical
  ext a b
  simp [Matrix.mul_apply, unitColumns, mul_ite, ite_mul]

private def fieldX (a : E ⊕ V) : FunctionFieldOfGraph V E :=
  algebraMap (Symbols V E) _ (MvPolynomial.X a)

private def fieldCharacter (χ : AddChar G ℂ) : AddChar G (FunctionFieldOfGraph V E) :=
  (algebraMap ℂ (FunctionFieldOfGraph V E)).toMonoidHom.compAddChar χ

private theorem entry (χ : AddChar G ℂ) (u v : V) :
    Ψ D χ u v =
      (if u = v then fieldX (Sum.inr u) else 0) -
      ∑ e : E, if D.tail e = u ∧ D.head e = v then
        fieldX (.inl e) * fieldCharacter (V := V) (E := E) χ (D.gain e) else 0 := by
  simp only [Ψ, Matrix.of_apply, map_sub, map_sum]
  congr 1
  · by_cases h : u = v <;> simp [h, fieldX]
  · apply Finset.sum_congr rfl
    intro e _
    by_cases h : D.tail e = u ∧ D.head e = v
    · simp only [ite_eq_left h, map_mul]
      rfl
    · simp [h]

section Weighted

private def slotGain : Option E → G
  | none => 0
  | some e => D.gain e

private def compatible {k : ℕ} (i j : Fin k → V) : V ⊕ Fin k → V ⊕ Fin k → Option E → Prop
  | .inl u, .inl v, none => u = v
  | .inl u, .inl v, some e => D.tail e = u ∧ D.head e = v
  | .inr p, .inl v, none => v = i p
  | .inl u, .inr p, none => u = j p
  | .inr _, .inr _, none => True
  | _, _, _ => False

/-- The nonzero terms of a bordered determinant select a partial matching of
tails to heads. Any unmatched tail or head comes from the border. -/
private theorem term_omits [Fintype G] {k : ℕ} {A B : Finset V} (i : Fin k → A) (j : Fin k → B)
    (σ : Equiv.Perm (V ⊕ Fin k)) (pick : V ⊕ Fin k → Option E)
    (h : ∀ x, compatible D (fun p ↦ i p) (fun p ↦ j p) x (σ x) (pick x))
    {q : G} (homit : Wall.Missing D A B q) (hk : k ≤ Fintype.card G - 1) :
    (∑ x, slotGain D (pick x)) ≠ q := by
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

variable {k : ℕ} (C : Matrix (Fin k) (Fin k) (FunctionFieldOfGraph V E))

private def slotCoeff (i j : Fin k → V) : V ⊕ Fin k → V ⊕ Fin k → Option E → FunctionFieldOfGraph V E
  | .inl u, .inl v, none => if u = v then fieldX (.inr u) else 0
  | .inl u, .inl v, some e => if D.tail e = u ∧ D.head e = v then -fieldX (.inl e) else 0
  | .inr p, .inl v, none => if v = i p then 1 else 0
  | .inl u, .inr p, none => if u = j p then 1 else 0
  | .inr p, .inr q, none => C p q
  | _, _, _ => 0

private theorem compatible_of_ne_zero (i j : Fin k → V) (x y : V ⊕ Fin k) (a : Option E)
    (h : slotCoeff D C i j x y a ≠ 0) : compatible D i j x y a := by
  classical
  cases x <;> cases y <;> cases a <;> simp only [slotCoeff, compatible] at *
  all_goals first | contradiction | (by_contra hc; simp [hc] at h)

abbrev border (χ : AddChar G ℂ) (i j : Fin k → V) :=
  Matrix.fromBlocks (Ψ D χ) (unitColumns V E j) (unitColumns V E i).transpose C

private theorem border_entry (χ : AddChar G ℂ) (i j : Fin k → V) (x y : V ⊕ Fin k) :
    border D C χ i j x y = ∑ a : Option E, slotCoeff D C i j x y a *
      fieldCharacter (V := V) (E := E) χ (slotGain D a) := by
  classical
  rw [Fintype.sum_option]
  cases x with
  | inr p => cases y <;> simp [border, unitColumns, slotCoeff, slotGain]
  | inl u =>
    cases y with
    | inr p => simp [border, unitColumns, slotCoeff, slotGain]
    | inl v =>
      change Ψ D χ u v = _
      rw [entry, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp only [slotCoeff, slotGain, AddChar.map_zero_eq_one, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : D.tail e = u ∧ D.head e = v <;> simp [h]

private theorem sum_fieldCharacter [Fintype G] (g : G) (hg : g ≠ 0) :
    ∑ χ : AddChar G ℂ, fieldCharacter (V := V) (E := E) χ g = 0 := by
  classical
  change ∑ χ : AddChar G ℂ, algebraMap ℂ (FunctionFieldOfGraph V E) (χ g) = 0
  rw [← map_sum, AddChar.sum_apply_eq_ite, ite_eq_right hg, map_zero]

private theorem prod_fieldCharacter {I : Type*} [Fintype I] (χ : AddChar G ℂ) (f : I → G) :
    ∏ i, fieldCharacter (V := V) (E := E) χ (f i) = fieldCharacter χ (∑ i, f i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih, AddChar.map_add_eq_mul]

/-- Expand the bordered determinant by its permutation and by the arc chosen
in each row. All character dependence then lies in the total selected gain. -/
private theorem border_expansion (χ : AddChar G ℂ) (i j : Fin k → V) :
    (border D C χ i j).det = ∑ σ : Equiv.Perm (V ⊕ Fin k), ∑ pick : V ⊕ Fin k → Option E,
      ((Equiv.Perm.sign σ : ℤ) : FunctionFieldOfGraph V E) * (∏ x, slotCoeff D C i j x (σ x) (pick x)) *
        fieldCharacter χ (∑ x, slotGain D (pick x)) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [Matrix.transpose_apply, border_entry D C]
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro pick _
  rw [Finset.prod_mul_distrib, prod_fieldCharacter, mul_assoc]

theorem weightedBorder [Fintype G] {A B : Finset V}
    (i : Fin k → A) (j : Fin k → B) {q : G} (ho : Wall.Missing D A B q) (hk : k ≤ Fintype.card G - 1) :
    (∑ χ : AddChar G ℂ, fieldCharacter χ (-q) *
      (border D C χ (fun p ↦ i p) (fun p ↦ j p)).det) = 0 := by
  classical
  simp_rw [border_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro σ _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro pick _
  let coeff (x : V ⊕ Fin k) := slotCoeff D C (fun p ↦ i p) (fun p ↦ j p) x (σ x) (pick x)
  let g := ∑ x, slotGain D (pick x)
  let c := ((Equiv.Perm.sign σ : ℤ) : FunctionFieldOfGraph V E) * ∏ x, coeff x
  change (∑ χ : AddChar G ℂ, fieldCharacter χ (-q) * (c * fieldCharacter χ g)) = 0
  have ht (χ : AddChar G ℂ) :
      fieldCharacter χ (-q) * (c * fieldCharacter χ g) = c * fieldCharacter χ (g - q) := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [ht]
  rw [← Finset.mul_sum]
  by_cases hc : ∀ x, coeff x ≠ 0
  · have hm := term_omits D i j σ pick (fun x ↦ compatible_of_ne_zero D C _ _ _ _ _ (hc x)) ho hk
    rw [sum_fieldCharacter (V := V) (E := E) (g - q) (sub_ne_zero.mpr hm), mul_zero]
  · obtain ⟨x, hx⟩ := not_forall.mp hc
    have hz : ∏ x, coeff x = 0 := Finset.prod_eq_zero (Finset.mem_univ x) (not_ne_iff.mp hx)
    simp [c, hz]

end Weighted

variable [Fintype G] (A B : Finset V) (ρ : G)

theorem relation (h : Wall.Missing D A B ρ) (k : ℕ) (hk : k ≤ Fintype.card G - 1)
    (I : Fin k → A) (J : Fin k → B) (C : Matrix (Fin k) (Fin k) (FunctionFieldOfGraph V E)) :
    (∑ χ : AddChar G ℂ, algebraMap ℂ (FunctionFieldOfGraph V E) (χ (-ρ)) *
      (Ψ D χ).det * (C - (linkageMatrix D A B χ).submatrix I J).det) = 0 := by
  rw [← weightedBorder D C I J h hk]
  apply Finset.sum_congr rfl
  intro χ _
  let := Matrix.invertibleOfIsUnitDet (Ψ D χ) (isUnit_iff_ne_zero.mpr (nonsingular D χ))
  rw [border, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, selectSubmatrix, mul_assoc]
  rfl

end Borders
end GroupOptimization.GroupConstrainedIP
