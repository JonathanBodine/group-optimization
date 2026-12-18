module

public import GroupOptimization.IP.Spectrum

/-!
# Exact deletion costs on restricted packing spectra

For Auxiliary wall reduction for Theorem 1.3. Removing vertices is represented by restricting
the support of allowed cycles. The deletion equality of IP.Spectrum
identifies this convention with deleting the vertices and incident arcs.
-/

@[expose] public section

namespace GroupOptimization.Wall

open GainGraphs WallAccess PackingTransversals Finset
open scoped Classical

universe u v z

variable {V : Type u} {E : Type v} {G : Type z} [AddCommGroup G]
  {D : GainMultidigraph V E G} {A : Finset V} {b j k S : ℕ}

def SolvedAt (D : GainMultidigraph V E G) (A : Finset V) (b : ℕ) : Prop :=
  ∃ (X : Finset V) (H : AddSubgroup G), X.card ≤ b ∧ spectrumOn D (A \ X) = H

theorem SolvedAt.mono (h : SolvedAt D A b) {c : ℕ} (hc : b ≤ c) : SolvedAt D A c := by
  obtain ⟨X,H,hX,he⟩ := h
  exact ⟨X,H,hX.trans hc,he⟩

theorem SolvedAt.prepend {X : Finset V} (h : SolvedAt D (A \ X) b) :
    SolvedAt D A (X.card + b) := by
  obtain ⟨Y,H,hY,he⟩ := h
  exact ⟨X ∪ Y,H,(card_union_le ..).trans (Nat.add_le_add_left hY _),by
    rwa [sdiff_sdiff_left] at he⟩

theorem SolvedAt.of_trapped (h : Trapped D A ⊥) : SolvedAt D A b := by
  refine ⟨∅,⊥,by simp,?_⟩
  rw [sdiff_empty]
  exact Set.Subset.antisymm (trapped_iff.mp h) fun g hg ↦
    (AddSubgroup.mem_bot.mp hg).symm ▸ zero_mem_on A

theorem nonzero_of_unsolved (h : ¬ SolvedAt D A b) :
    ∃ C : SimpleCycle D, C.verts ⊆ A ∧ C.gain ≠ 0 := by
  by_contra! hn
  exact h (.of_trapped fun C hC ↦ AddSubgroup.mem_bot.mpr (hn C hC))

theorem region_le [Fintype V] (D : GainMultidigraph V E G) (A : Finset V) :
    spectrumOn D A ⊆ gainSpectrum D :=
  spectrumOn_univ (D := D) ▸ spectrumOn_mono (subset_univ A)

theorem nonfull_of_unsolved [Fintype V] (h : ¬ SolvedAt D univ b) :
    gainSpectrum D ≠ Set.univ := fun he ↦
  h ⟨∅,⊤,by simp,by simp [spectrumOn_univ,he]⟩

theorem nontrivial_region [Fintype G] {C : SimpleCycle D} (hC : C.verts ⊆ A) (hc : C.gain ≠ 0) :
    2 ≤ (spectrumOn D A).ncard := by
  have h : ({C.gain,0} : Set G) ⊆ spectrumOn D A := by
    simp [Set.insert_subset_iff,cycle_mem_on C hC,zero_mem_on]
  simpa [hc] using Set.ncard_le_ncard h

theorem order_bounds [Fintype V] [Fintype G] (h : ¬ SolvedAt D univ b) :
    2 ≤ (gainSpectrum D).ncard ∧ (gainSpectrum D).ncard ≤ Fintype.card G := by
  obtain ⟨C,hC,hg⟩ := nonzero_of_unsolved h
  exact ⟨by simpa [spectrumOn_univ] using nontrivial_region hC hg,
    by simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card (gainSpectrum D)⟩

def budget (j k S : ℕ) := j^2 * k^2 * S

theorem budget_mono {i l : ℕ} (hi : i ≤ j) (hl : l ≤ k) : budget i l S ≤ budget j k S := by
  unfold budget
  gcongr

theorem budget_halves (hj : 2 ≤ j) (hk : 1 ≤ k) :
    S + 2 * budget (j / 2) k S ≤ budget j k S := by
  have hj' : 2 * (j / 2) ≤ j := by omega
  have ha : 1 + 2 * (j / 2)^2 ≤ j^2 := by
    have h : 1 ≤ j / 2 := by omega
    nlinarith [Nat.pow_le_pow_left hj' 2]
  have hb := Nat.mul_le_mul_right (k^2) ha
  have hc : 1 + 2 * (j / 2)^2 * k^2 ≤ j^2*k^2 := by nlinarith
  unfold budget
  simpa only [add_mul,one_mul,mul_assoc] using Nat.mul_le_mul_right S hc

/-- The induction statement for a fixed pair of orders. -/
def Solver (j k S : ℕ) : Prop :=
  ∀ (G : Type z) [AddCommGroup G] [Fintype G], Fintype.card G = j →
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] (D : GainMultidigraph V E G),
    (gainSpectrum D).ncard = k → SolvedAt D univ (budget j k S)

def Earlier (j k S : ℕ) : Prop :=
  ∀ i l, i < j ∨ (i = j ∧ l < k) → Solver.{u,v,z} i l S

variable [Fintype V] [Fintype E] [Fintype G]

theorem Solver.region (h : Solver.{u,v,z} j k S) (hj : Fintype.card G = j)
    (hk : (spectrumOn D A).ncard = k) : SolvedAt D A (budget j k S) := by
  obtain ⟨X,H,hX,he⟩ := h G hj V _ (onArcs D (inside D A))
    (by rw [← spectrumOn_univ,restrict_spectrum,inter_univ,hk])
  refine ⟨X,H,hX,?_⟩
  rw [restrict_spectrum,← inter_sdiff_assoc,inter_univ] at he
  exact he

omit [Fintype G] in
theorem SolvedAt.proper (h : SolvedAt D univ b) (hm : gainSpectrum D ≠ Set.univ) :
    ∃ (X : Finset V) (H : AddSubgroup G), X.card ≤ b ∧ H ≠ ⊤ ∧
      gainSpectrum (D.deleteVerts X) = H := by
  obtain ⟨X,H,hX,he⟩ := h
  refine ⟨X,H,hX,?_,by rw [IP.Spectrum.deletion_eq,he]⟩
  rintro rfl
  exact hm (Set.eq_univ_of_forall fun g ↦ region_le D (univ \ X) (he ▸ AddSubgroup.mem_top g))

end GroupOptimization.Wall
