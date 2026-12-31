import GeneralDeltaChallenges.PriceProducts
import GeneralDeltaIP.PairPricing.Validate
import GeneralDeltaIP.RaiseSheet.Padding

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals.Product

open Finset Matrix GroupConstrainedIP Gain Gain.RaiseSheet
open scoped Classical

variable {n : ℕ} {J : Base} {X : Finset (Fin J.n)} {I : Box J.n}

abbrev restrictBase (J : Base) (X : Finset (Fin J.n)) : Base where
  n := X.card
  h := J.h
  T := restrictCols X J.T
  f := J.f
  L := ⟨J.L.m,J.L.G,J.L.add,J.L.e,J.L.γ ∘ X.orderEmbOfFin rfl,J.L.r⟩
  extra := J.extra

def restrictBox (X : Finset (Fin n)) (I : Box n) : Box X.card where
  lower := I.lower ∘ X.orderEmbOfFin rfl
  upper := I.upper ∘ X.orderEmbOfFin rfl
  bounds _ := I.bounds _

private theorem keep_sum {G : Type} [AddCommMonoid G] (X : Finset (Fin n)) (f : Fin n → G)
    (zero : ∀ i ∉ X, f i = 0) :
    (∑ i, f (X.orderEmbOfFin rfl i)) = ∑ i, f i := by
  rw [← sum_subset (subset_univ X) (show ∀ i ∈ univ, i ∉ X → f i = 0 from fun i _ ↦ zero i)]
  refine sum_bij (fun i _ ↦ X.orderEmbOfFin rfl i) (fun i _ ↦ X.orderEmbOfFin_mem rfl i)
    (fun _ _ _ _ h ↦ (X.orderEmbOfFin rfl).injective h) ?_ (fun _ _ ↦ rfl)
  intro i hi
  obtain ⟨j,rfl⟩ := (X.range_orderEmbOfFin rfl).ge hi
  exact ⟨j,mem_univ _,rfl⟩

def pins (I : Box n) (X : Finset (Fin n)) := On X I.lower ∧ On X I.upper

private theorem supported (p : pins I X) {x : Fin J.n → ℤ} (hx : J.feasible I x) : On X x := by
  intro i hi
  have b := hx.1 i
  rw [p.1 i hi,p.2 i hi] at b
  exact le_antisymm b.2 b.1

private theorem feasibility (p : pins I X) {x : Fin J.n → ℤ} (h : On X x) :
    (restrictBase J X).feasible (restrictBox X I) (x ∘ X.orderEmbOfFin rfl) ↔ J.feasible I x := by
  have eq : label (J.L.γ ∘ X.orderEmbOfFin rfl) (x ∘ X.orderEmbOfFin rfl) = label J.L.γ x :=
    keep_sum X (fun i ↦ x i • J.L.γ i) fun i hi ↦ by simp [h i hi]
  unfold Base.feasible
  refine and_congr ?_ (and_congr (congrArg (· = J.f) (restrict_int J.T h)).to_iff
    (congrArg (· = J.L.r) eq).to_iff)
  constructor
  · intro box i
    by_cases hi : i ∈ X
    · obtain ⟨j,rfl⟩ := (X.range_orderEmbOfFin rfl).ge hi
      exact box j
    rw [h i hi,p.1 i hi,p.2 i hi]
    exact ⟨le_rfl,le_rfl⟩
  exact fun box _ ↦ box _

theorem no_solution (p : pins I X)
    (none : ¬∃ y, (restrictBase J X).feasible (restrictBox X I) y) :
    ¬∃ x, J.feasible I x :=
  fun ⟨_,hx⟩ ↦ none ⟨_,(feasibility p (supported p hx)).mpr hx⟩

theorem optimal_pad (p : pins I X) {c : Fin J.n → ℤ} {y : Fin X.card → ℤ}
    (win : Duo.Wins (restrictBase J X) (restrictBox X I) (c ∘ X.orderEmbOfFin rfl) y) :
    Duo.Wins J I c (pad X y) := by
  have retr : pad X y ∘ X.orderEmbOfFin rfl = y := funext (at_col y)
  have cost (x : Fin J.n → ℤ) (h : On X x) :
      (c ∘ X.orderEmbOfFin rfl) ⬝ᵥ (x ∘ X.orderEmbOfFin rfl) = c ⬝ᵥ x :=
    keep_sum X (fun i ↦ c i * x i) fun i hi ↦ by simp [h i hi]
  refine ⟨(feasibility p (off y)).mp (by rw [retr]; exact win.1),?_⟩
  intro x hx
  have hz := supported p hx
  rw [← cost _ (off y),retr,← cost _ hz]
  exact win.2 _ ((feasibility p hz).mpr hx)

end GroupOptimization.GeneralDeltaIP.Terminals.Product
