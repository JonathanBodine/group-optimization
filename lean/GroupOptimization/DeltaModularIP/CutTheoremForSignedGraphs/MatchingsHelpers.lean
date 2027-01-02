import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.RationalFunctionsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut

theorem characterSumsOfPfaffians_aux_end (H : PortGraph V E R G) (x : Node E R) :
    ¬ H.Turn x (mate x) ∧ ¬ H.Turn (mate x) x := by
  rcases x with ⟨e|f,b⟩
  · cases b <;> simp [Turn,mate,vertex,H.loopless e,(H.loopless e).symm]
  · have h : ¬ IsEnd (leaf f : Node E R) := fun h ↦ h ⟨f,rfl⟩
    cases b <;> simp [Turn,mate,show ¬ IsEnd ((Sum.inr f,true) : Node E R) from h]

theorem characterSumsOfPfaffians_aux_asymm (H : PortGraph V E R G)
    (x y : Node E R) (h : H.IsLink x y) : ¬ H.IsLink y x := by
  rintro (⟨hy,rfl⟩|⟨t,hy⟩)
  · rcases h with ⟨hx,_⟩|⟨t,_⟩
    · simp [mate,hy] at hx
    exact (characterSumsOfPfaffians_aux_end H y).2 t
  · rcases h with ⟨_,rfl⟩|⟨_,hx⟩
    · exact (characterSumsOfPfaffians_aux_end H x).2 t
    have eq := t.2.2.2
    rw [hx,hy] at eq
    exact (show (1 : ℤˣ) ≠ -1 by decide) eq

theorem characterSumsOfPfaffians_aux_skew [AddCommGroup G]
    (H : PortGraph V E R G) (χ : AddChar G ℂ) : (H.T χ)ᵀ = - H.T χ := by
  ext x y
  by_cases h : H.IsLink x y
  · simp [T,h,characterSumsOfPfaffians_aux_asymm H x y h]
  by_cases g : H.IsLink y x <;> simp [T,h,g]

section

variable [Field K] {M : Set I} [Fintype J] [DecidableEq J]
  {A B : Matrix J J (Functions I K)}

theorem deletingObjects_aux_det
    (h : ∀ i j, rationalFunctions_aux_rel M (A i j) (B i j)) :
    rationalFunctions_aux_rel M A.det B.det ∧
      ∀ i j, rationalFunctions_aux_rel M (A.adjugate i j) (B.adjugate i j) := by
  let S := rationalFunctions_aux_graph M K
  let L : Matrix J J S := Matrix.of fun i j ↦ ⟨(A i j,B i j),h i j⟩
  let p := (RingHom.fst (Functions I K) (Functions I K)).comp S.subtype
  let q := (RingHom.snd (Functions I K) (Functions I K)).comp S.subtype
  have hp : p.mapMatrix L = A := rfl
  have hq : q.mapMatrix L = B := rfl
  constructor
  · rw [← hp,← hq,← p.map_det,← q.map_det]
    exact L.det.property
  intro i j
  rw [← hp,← hq,← p.map_adjugate,← q.map_adjugate]
  exact (L.adjugate i j).property

theorem deletingObjects_aux_inverse
    (h : ∀ i j, rationalFunctions_aux_rel M (A i j) (B i j)) (hb : B.det ≠ 0) (i j : J) :
    rationalFunctions_aux_rel M (A⁻¹ i j) (B⁻¹ i j) := by
  obtain ⟨hd,ha⟩ := deletingObjects_aux_det h
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact rationalFunctions_aux_mul (rationalFunctions_aux_inv hd hb) (ha i j)

end

section

variable [AddCommGroup G] (H : PortGraph V E R G) (χ : AddChar G ℂ)
  (O : Set (Object E R))

def deletingObjects_aux_B : Matrix (Node E R) (Node E R) H.𝔽 :=
  Matrix.of fun x y ↦ if y = mate x ∨ (x.1 ∉ O ∧ y.1 ∉ O) then H.T χ x y else 0

theorem deletingObjects_aux_symm (x y : Node E R) :
    deletingObjects_aux_B H χ O y x = -deletingObjects_aux_B H χ O x y := by
  have iff : x = mate y ↔ y = mate x := by
    constructor <;> rintro rfl <;> rw [walkDigraph_aux_mate]
  have skew : H.T χ y x = -H.T χ x y :=
    congrArg (fun A ↦ A x y) (characterSumsOfPfaffians_aux_skew H χ)
  simp [deletingObjects_aux_B,skew,iff,and_comm,neg_ite]

private theorem deletingObjects_aux_link {x y : Node E R} (a : H.IsLink x y) :
    rationalFunctions_aux_rel (H.incidentTransitions O)
      (H.T χ x y) (deletingObjects_aux_B H χ O x y) := by
  let l : H.Link := ⟨(x,y),a⟩
  have r := rationalFunctions_aux_mul
    (rationalFunctions_aux_const (H.incidentTransitions O) (χ (H.linkLabel l)))
    (rationalFunctions_aux_poly (H.incidentTransitions O) (MvPolynomial.X l))
  rw [atZero,MvPolynomial.eval₂Hom_X'] at r
  have eq : l ∈ H.incidentTransitions O ↔ ¬ (y = mate x ∨ (x.1 ∉ O ∧ y.1 ∉ O)) := by
    change H.Transition x y ∧ (x.1 ∈ O ∨ y.1 ∈ O) ↔ _
    constructor
    · rintro ⟨t,h⟩ (rfl|g)
      · exact (characterSumsOfPfaffians_aux_end H x).1 t.1
      · exact h.elim g.1 g.2
    intro h
    exact ⟨a.resolve_left fun p ↦ h (Or.inl p.2), by tauto⟩
  simp only [deletingObjects_aux_B,Matrix.of_apply,T,dite_eq_left a]
  by_cases h : y = mate x ∨ (x.1 ∉ O ∧ y.1 ∉ O) <;>
    simp only [eq,h,not_true_eq_false,not_false_eq_true,ite_true,ite_false,mul_zero] at r ⊢ <;>
    exact r

theorem deletingObjects_aux_entries (x y : Node E R) :
    rationalFunctions_aux_rel (H.incidentTransitions O)
      (H.T χ x y) (deletingObjects_aux_B H χ O x y) := by
  by_cases h : H.IsLink x y
  · exact deletingObjects_aux_link H χ O h
  by_cases g : H.IsLink y x
  · have eq : H.T χ x y = -H.T χ y x :=
      congrArg (fun A ↦ A y x) (characterSumsOfPfaffians_aux_skew H χ)
    rw [eq,deletingObjects_aux_symm H χ O y x]
    exact rationalFunctions_aux_neg (deletingObjects_aux_link H χ O g)
  simpa [deletingObjects_aux_B,T,h,g] using
    (rationalFunctions_aux_zero (K := ℂ) (H.incidentTransitions O))

theorem deletingObjects_aux_further {P : Set (Object E R)} (hp : O ⊆ P)
    (x y : Node E R) : rationalFunctions_aux_rel (H.incidentTransitions P)
      (deletingObjects_aux_B H χ O x y) (deletingObjects_aux_B H χ P x y) := by
  by_cases h : y = mate x ∨ (x.1 ∉ O ∧ y.1 ∉ O)
  · rw [deletingObjects_aux_B,Matrix.of_apply,ite_eq_left h]
    exact deletingObjects_aux_entries H χ P x y
  have g : ¬ (y = mate x ∨ (x.1 ∉ P ∧ y.1 ∉ P)) :=
    fun e ↦ h (e.imp_right fun p ↦ ⟨mt (@hp _) p.1,mt (@hp _) p.2⟩)
  simp only [deletingObjects_aux_B,Matrix.of_apply,ite_eq_right h,ite_eq_right g]
  exact rationalFunctions_aux_zero _

theorem deletingObjects_aux_base (x : Node E R) :
    deletingObjects_aux_B H χ O x (mate x) ≠ 0 := by
  have main (o : Object E R) :
      deletingObjects_aux_B H χ O (o,false) (o,true) ≠ 0 := by
    have l : H.IsLink (o,false) (o,true) := Or.inl ⟨rfl,rfl⟩
    rw [deletingObjects_aux_B,Matrix.of_apply,ite_eq_left (Or.inl (show (o,true) = mate (o,false) from rfl))]
    simp only [T,Matrix.of_apply]
    split
    · apply mul_ne_zero
      · exact ((χ.val_isUnit _).map (algebraMap ℂ H.𝔽)).ne_zero
      · exact IsFractionRing.to_map_eq_zero_iff.not.mpr (MvPolynomial.X_ne_zero _)
    · contradiction
  rcases x with ⟨o,_|_⟩
  · exact main o
  rw [deletingObjects_aux_symm]
  exact neg_ne_zero.mpr (main o)

variable [Fintype E] [Fintype R]

theorem deletingObjects_aux_unit : IsUnit (deletingObjects_aux_B H χ O).det := by
  let B := deletingObjects_aux_B H χ Set.univ
  apply isUnit_iff_ne_zero.mpr
  apply rationalFunctions_aux_lift (deletingObjects_aux_det
    (deletingObjects_aux_further H χ O (Set.subset_univ O))).1
  let D : Matrix (Node E R) (Node E R) H.𝔽 :=
    Matrix.of fun x y ↦ if x = mate y then (B y x)⁻¹ else 0
  apply det_ne_zero_of_right_inverse (B := D)
  ext x y
  rw [Matrix.mul_apply,Finset.sum_eq_single (mate x)]
  · by_cases e : x = y
    · subst y
      simp [D,B,deletingObjects_aux_base]
    have g : mate x ≠ mate y := fun h ↦ e (by
      simpa only [walkDigraph_aux_mate] using congrArg mate h)
    simp [D,g,e]
  · intro z _ hz
    simp [deletingObjects_aux_B,hz]
  · simp

end

section

variable (H : PortGraph V E R G)

def matchings_aux_base (o : Object E R) : H.Link :=
  ⟨((o,false),(o,true)),Or.inl ⟨rfl,rfl⟩⟩

end
end GroupOptimization.DeltaModularIP.Cut
end
