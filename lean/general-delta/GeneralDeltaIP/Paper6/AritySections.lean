import GeneralDeltaChallenges.Paper6AritySections
import GeneralDeltaIP.Paper6.ArityGlobal

/-! # Signed flags and price extension on a union of input components -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Finset Matrix Module Function Polyhedra Binary PortMinor PortSign
open Gain.Reading Stable.Clause
open scoped Classical

variable {I Y : Type} {s t w r : ℕ} {h m n v : I → ℕ}
  {A : Panel Y t h m n} {R : ∀ i, Network (m i) (n i) (v i)}
  {e : Fin t ⊕ Fresh R ≃ Fin s}

namespace Section

variable {u : ℕ} (S : Section A u) {a : Flag t}

theorem restore (ha : ∀ i, a = some i → i.1 ∈ Set.range S.sites) :
    lift S.sites (S.pull a) = a := by
  rcases a with _|⟨j,b⟩
  · rfl
  have h := ha (j,b) rfl
  rw [pull,dite_eq_left h]
  exact congrArg some (Prod.ext (Classical.choose_spec h) rfl)

theorem restrict_labels (i : ↥S.keep) (j : Site (m i)) :
    lift S.sites (S.restrict.labels i j) = A.labels i j :=
  S.restore fun a he ↦ (S.labels i j a he).mp i.property

theorem restrict_first (y : ↥S.keepFixed) :
    lift S.sites (S.restrict.fixed y).1 = (A.fixed y).1 :=
  S.restore fun a he ↦ (S.first y a he).mp y.property

theorem restrict_second (y : ↥S.keepFixed) :
    lift S.sites (S.restrict.fixed y).2 = (A.fixed y).2 :=
  S.restore fun a he ↦ (S.second y a he).mp y.property

theorem labels_distinct [DecidableEq I] (ready : A.Ready) (i : ↥S.keep) :
    Injective (site ∘ S.restrict.labels i) := by
  intro a b eq
  apply ready.distinct i
  simp only [Function.comp_apply] at eq ⊢
  rw [← S.restrict_labels i a,← S.restrict_labels i b,site_lift,site_lift,eq]

theorem native_simple [DecidableEq I] (ready : A.Ready) (y : ↥S.keepFixed) :
    Legal (S.restrict.fixed y) := by
  intro eq
  have h : site (A.fixed y).1 = site (A.fixed y).2 := by
    rw [← S.restrict_first y,← S.restrict_second y,site_lift,site_lift,eq]
  exact congrArg S.pull (ready.simple _ h)

def pad (x : Fin u → ℚ) : Fin t → ℚ := extend S.sites x 0

theorem pad_apply (x : Fin u → ℚ) : S.pad x ∘ S.sites = x := by
  ext i
  exact S.sites.injective.extend_apply x 0 i

theorem inside (x : Fin u → ℚ) {b : Flag u} (h : lift S.sites b = a) :
    price (S.pad x) a = price x b := by
  rw [← h,price_lift,pad_apply]

theorem outside (x : Fin u → ℚ) (ha : ∀ i, a = some i → i.1 ∉ Set.range S.sites) :
    price (S.pad x) a = 0 := by
  cases a with
  | none => simp [price,sign]
  | some j =>
    rw [price_site,pad,Function.extend_apply' _ _ _ (ha j rfl)]
    simp

end Section

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
