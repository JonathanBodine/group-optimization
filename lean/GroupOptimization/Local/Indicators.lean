module

public import GroupOptimization.Local.Degree
public import GroupOptimization.Local.Pins

/-!
# Polynomials for local observations

On an ordered support a trace equals the prescribed one exactly when it
is neither shorter nor longer. Both comparisons need at most one bit, so
their conjunction has degree one on the domain. A pattern on d supports
therefore has degree at most d even if the supports overlap.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V K G : Type*} [DecidableEq V] {D : Finset (Finset V)} {d : ℕ}

/-- Dependence on at most d ordered traces. Empty supports allow padding. -/
def Reads (D : Finset (Finset V)) (d : ℕ) (g : Finset V → G) : Prop :=
  ∃ C : Fin d → Finset V, (∀ i, Ordered D (C i)) ∧
    ∀ X ∈ D, ∀ Y ∈ D, (∀ i, X ∩ C i = Y ∩ C i) → g X = g Y

namespace Low

variable [CommRing K] [Nontrivial K] {P C Y : Finset V}

theorem missing (v : V) : Low D 1 (fun X ↦ (absent X v : K)) :=
  ⟨MvPolynomial.X v, (MvPolynomial.totalDegree_X v).le, fun _ _ ↦ MvPolynomial.eval_X _⟩

theorem disjoint (hp : P.card ≤ 1) :
    Low D 1 (fun X ↦ if Disjoint X P then (1 : K) else 0) := by
  by_cases h : P = ∅
  · simpa [h] using (const 1 : Low D 1 (fun _ ↦ (1 : K)))
  obtain ⟨v, rfl⟩ := card_eq_one.mp (le_antisymm hp (card_pos.mpr (nonempty_iff_ne_empty.mpr h)))
  refine (missing (D := D) (K := K) v).congr fun X _ ↦ ?_
  by_cases hv : v ∈ X <;> simp [absent, hv]

theorem contains (hp : P.card ≤ 1) :
    Low D 1 (fun X ↦ if P ⊆ X then (1 : K) else 0) := by
  by_cases h : P = ∅
  · simpa [h] using (const 1 : Low D 1 (fun _ ↦ (1 : K)))
  obtain ⟨v, rfl⟩ := card_eq_one.mp (le_antisymm hp (card_pos.mpr (nonempty_iff_ne_empty.mpr h)))
  refine ((const 1).sub (missing (D := D) (K := K) v)).congr fun X _ ↦ ?_
  by_cases hv : v ∈ X <;> simp [absent, hv]

theorem trace (ho : Ordered D C) (hy : Y ∈ D) :
    Low D 1 (fun X ↦ if X ∩ C = Y ∩ C then (1 : K) else 0) := by
  obtain ⟨P, hp, _, hu⟩ := ho.upper Y
  obtain ⟨Q, hq, _, hl⟩ := ho.lower Y
  refine (((disjoint (D := D) (K := K) hp).add (contains hq)).sub (const 1)).congr fun X hx ↦ ?_
  simp only [hu X hx, hl X hx]
  by_cases he : X ∩ C = Y ∩ C
  · simp [he]
  rw [ite_eq_right he]
  rcases ho hx hy with h | h
  · rw [ite_eq_left h, ite_eq_right (fun k ↦ he (Subset.antisymm h k))]
    simp
  rw [ite_eq_right (fun k ↦ he (Subset.antisymm k h)), ite_eq_left h]
  simp

theorem pattern {C : Fin d → Finset V} (ho : ∀ i, Ordered D (C i)) (hy : Y ∈ D) :
    Low D d (fun X ↦ if (∀ i, X ∩ C i = Y ∩ C i) then (1 : K) else 0) := by
  let a := fun i (X : Finset V) ↦ if X ∩ C i = Y ∩ C i then (1 : K) else 0
  have h := prod (s := univ) (a := a) fun i _ ↦ trace (ho i) hy
  rw [card_univ, Fintype.card_fin] at h
  refine h.congr fun X _ ↦ ?_
  by_cases he : ∀ i, X ∩ C i = Y ∩ C i
  · simp [a, he]
  rw [ite_eq_right he]
  obtain ⟨i, hi⟩ := not_forall.mp he
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

end Low

namespace Reads

variable {g : Finset V → G}

/-- A single membership bit fits whenever d is positive. -/
theorem vertex (v : V) (a b : G) (hd : 1 ≤ d) :
    Reads D d (fun X ↦ if v ∈ X then a else b) := by
  refine ⟨fun _ ↦ {v}, fun i X Y _ _ ↦ ?_, fun X _ Y _ h ↦ ?_⟩
  · by_cases hx : v ∈ X
    · exact Or.inr fun w hw ↦ mem_inter.mpr ⟨by simpa [(mem_singleton.mp (mem_inter.mp hw).2)]
        using hx, (mem_inter.mp hw).2⟩
    exact Or.inl fun w hw ↦ False.elim (hx (by
      rw [← mem_singleton.mp (mem_inter.mp hw).2]
      exact (mem_inter.mp hw).1))
  have he : v ∈ X ↔ v ∈ Y := by
    simpa using congrArg (fun S ↦ v ∈ S) (h ⟨0, hd⟩)
  simp only [he]

/-- Switch among polynomial expressions by reading the observed local label.
Only realized patterns are needed even for an infinite label type. -/
theorem switch [CommRing K] [Nontrivial K] (h : Reads D d g) {e : ℕ}
    {f : G → Finset V → K} (hf : ∀ b, Low D e (f b)) :
    Low D (d+e) (fun X ↦ f (g X) X) := by
  obtain ⟨C, ho, h⟩ := h
  let t (X : Finset V) := fun i ↦ X ∩ C i
  let P := D.image t
  choose y hy he using fun p : ↥P ↦ mem_image.mp p.property
  let bit (p : ↥P) (X : Finset V) := if ∀ i, X ∩ C i = y p ∩ C i then (1 : K) else 0
  have hb (p : ↥P) : Low D d (bit p) := Low.pattern ho (hy p)
  have ha := Low.sum (s := P.attach) (a := fun p X ↦ bit p X * f (g (y p)) X)
    fun p _ ↦ (hb p).mul (hf _)
  refine ha.congr fun X hx ↦ ?_
  let p : ↥P := ⟨t X, mem_image_of_mem t hx⟩
  have hp : ∀ i, X ∩ C i = y p ∩ C i := fun i ↦ congrFun (he p).symm i
  rw [sum_eq_single_of_mem p (mem_attach _ _)]
  · rw [show bit p X = 1 from ite_eq_left hp, one_mul, h X hx _ (hy p) hp]
  intro q _ hq
  have hne : ¬ ∀ i, X ∩ C i = y q ∩ C i := fun r ↦
    hq (Subtype.ext ((he q).symm.trans (funext r).symm))
  rw [show bit q X = 0 from ite_eq_right hne, zero_mul]

end Reads

end GroupOptimization.Positive.Local
