import GeneralDeltaChallenges.AstraWalksLinks
import GeneralDeltaIP.FlowEquality.WickSwap
import GeneralDeltaIP.FlowEquality.Specialize

/-! # Order changes and the baseline specialization -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}

theorem reorder {K U : Type} [Field K] {L R : List U} (h : L.Perm R) (A : List U) :
    ∃ s : K, signed K s ∧ ∀ B : U → U → K, Skew B →
      pf B (A ++ L) = s * pf B (A ++ R) := by
  induction h generalizing A with
  | nil => exact ⟨1,.inl rfl,fun _ _ ↦ (one_mul _).symm⟩
  | cons x _ ih =>
    simpa using ih (A ++ [x])
  | swap x y L =>
    exact ⟨-1,.inr rfl,fun B sk ↦ by simpa using Wick.swap sk A y x L⟩
  | trans _ _ ih jh =>
    obtain ⟨a,m,r⟩ := ih A
    obtain ⟨b,n,t⟩ := jh A
    refine ⟨a*b,?_,fun B sk ↦ by rw [r B sk,t B sk,mul_assoc]⟩
    rcases m with rfl|rfl <;> rcases n with rfl|rfl <;> simp [signed]

theorem signed_ne {K : Type} [Field K] {s : K} (h : signed K s) : s ≠ 0 := by
  rcases h with rfl|rfl <;> simp

variable [Fintype I] [Fintype P]

theorem skew_T (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (χ : AddChar G ℂ) :
    Skew (fun x y ↦ T f p γ χ x y) :=
  fun x y ↦ congrArg (fun M ↦ M y x) (generic_skew (dirs f p) (twist (toll f p γ) χ))

theorem unit_T (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (χ : AddChar G ℂ) :
    IsUnit (T f p γ χ).det := by
  have h := generic_unit (dirs f p) (twist (toll f p γ) χ) (fun _ ↦ by simp [twist,charge])
  unfold T
  convert h using 2

theorem full_pf (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (χ : AddChar G ℂ)
    (h : full L) : pf (fun x y ↦ T f p γ χ x y) L ≠ 0 := by
  let A := (univ : Finset (I ⊕ P)).toList
  have n : A.Nodup := nodup_toList _
  have d : L.Perm (states A) := (List.perm_ext_iff_of_nodup h.1 (states_nodup n)).mpr
    (fun x ↦ by simp [h.2 x,A])
  obtain ⟨s,u,e⟩ := reorder (K := FieldOf f p) d []
  have eq := e _ (skew_T f p γ χ)
  rw [List.nil_append,List.nil_append] at eq
  rw [eq]
  exact mul_ne_zero (signed_ne u) (generic_pf (dirs f p) (twist (toll f p γ) χ) (fun _ ↦ by simp [twist,charge]) A n)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
