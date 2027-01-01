import GeneralDeltaIP.AstraPacking.Strips

/-! # Repeated point clips and essential vertices -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
open Finset Packing
open scoped Classical

variable {V G R : Type} [AddCommGroup G] [PartialOrder V] [Fintype V] [DecidableEq V]
  [Fintype G] [Fintype R] {f : V → G} {S : Set G} {H : AddSubgroup G}
  {X : R → Finset V} {w u : R → ℝ} {h : V → ℝ} {q L : ℕ}

variable {E : Type} {A : Finset E} {p : E → ℝ} {Y : E → Finset V}
  {g : G}

def Spaced (A : Finset E) (p : E → ℝ) (L : ℕ) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2*(L : ℝ) < |p x - p y|

omit [Fintype V] [DecidableEq V] in
theorem repeated (groups : ContainsGroups S H) (feas : Feasible f h S q L)
    (card : Fintype.card G ≤ q) (size : Fintype.card G ≤ A.card)
    (clip : ∀ i ∈ A, Clip h (p i) (p i) (Y i)) (sep : Spaced A p L)
    (same : ∀ i ∈ A, value f (Y i) = g) : g ∈ H := by
  apply unmarked groups
  intro n hn
  obtain ⟨B,sub,eq⟩ := exists_subset_card_eq (hn.trans size)
  have ok : Fintype.card B ≤ q := by simpa [eq] using hn.trans card
  have good := feas ok (fun i ↦ p i) (fun i ↦ p i) (fun i ↦ Y i)
    (fun i ↦ clip i (sub i.property)) (by
      intro i j ne
      have hs := lt_abs.mp (sep _ (sub i.property) _ (sub j.property) (mt Subtype.ext ne))
      rcases hs with h|h
      · right; linarith
      · left; linarith)
  rw [sum_congr rfl (fun (i : B) _ ↦ same i (sub i.property)),sum_const,card_univ,
    Fintype.card_coe,eq] at good
  exact good

omit [Fintype G] in
theorem critical {x : V} (mono : Monotone h) (hx : f x ∉ H) :
    ∃ U, Clip h (h x) (h x) U ∧ value f U ∉ H := by
  let U := univ.filter (fun y ↦ h x < h y ∨ x < y)
  have inU y : y ∈ U ↔ h x < h y ∨ x < y := by simp [U]
  have hu : Clip h (h x) (h x) U := by
    refine ⟨?_,?_,?_⟩
    · intro y hy z le
      exact (inU z).mpr (((inU y).mp hy).imp (fun h ↦ h.trans_le (mono le))
        (fun h ↦ h.trans_le le))
    · intro y hy
      exact ((inU y).mp hy).elim (fun h ↦ h.le) (fun h ↦ mono h.le)
    · exact fun y hy ↦ le_of_not_gt (fun h ↦ hy ((inU y).mpr (Or.inl h)))
  by_cases mark : value f U ∈ H
  · have out : x ∉ U := by simp [inU]
    refine ⟨insert x U,⟨?_,?_,?_⟩,?_⟩
    · intro y hy z le
      rcases mem_insert.mp hy with rfl|h
      · rcases le.eq_or_lt with rfl|h
        · exact mem_insert_self _ _
        exact mem_insert_of_mem ((inU z).mpr (.inr h))
      exact mem_insert_of_mem (hu.up _ h _ le)
    · intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact le_rfl
      exact hu.lower _ h
    · exact fun y hy ↦ hu.upper y (fun h ↦ hy (mem_insert_of_mem h))
    intro bad
    apply hx
    simpa [value,out] using H.sub_mem bad mark
  exact ⟨U,hu,mark⟩

theorem spacing (groups : ContainsGroups S H) (feas : Feasible f h S q L)
    (card : Fintype.card G ≤ q) (mono : Monotone h) (A : Finset V)
    (ess : ∀ x ∈ A, f x ∉ H) (sep : Spaced A h L) : A.card ≤ q*q := by
  by_contra! big
  choose! Y clips marked using fun x hx ↦ critical mono (ess x hx)
  obtain ⟨g,_,size⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := A) (t := univ) (f := fun x ↦ value f (Y x)) (n := Fintype.card G)
    (fun _ _ ↦ mem_univ _) univ_nonempty (by
      rw [card_univ]
      exact (Nat.mul_le_mul card card).trans big.le)
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le Fintype.card_pos size)
  apply marked x (mem_filter.mp hx).1
  rw [(mem_filter.mp hx).2]
  exact repeated groups feas card size (fun i hi ↦ clips i (mem_filter.mp hi).1)
    (fun i hi j hj ↦ sep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
    (fun i hi ↦ (mem_filter.mp hi).2)

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
