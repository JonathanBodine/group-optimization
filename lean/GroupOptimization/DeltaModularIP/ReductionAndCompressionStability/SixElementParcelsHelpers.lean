import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions
import GroupOptimization.DeltaModularIP.Shared.Mark.Pool

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

theorem sixElementParcels_aux_count [Fintype C] {t : C → Fin 3 → E}
    {X : Set E} (whole : KeepsWhole t X) :
    m t X = (Mark.side t Finset.univ X).card := by
  have eq : {i | Set.range (t i) ⊆ X} = (Mark.side t Finset.univ X : Set C) := by
    ext i
    simp only [Mark.side, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    refine ⟨fun h ↦ .inl ⟨h (Set.mem_range_self _), h (Set.mem_range_self _)⟩, fun hv ↦ ?_⟩
    rcases whole i with sub | sub
    · exact sub
    have off (j) : t i j ∉ X := sub (Set.mem_range_self j)
    simp [Mark.votes, off] at hv
  rw [m, eq, Set.ncard_coe_finset]

theorem sixElementParcels_aux_compl {t : C → Fin 3 → E} {X : Set E}
    (h : KeepsWhole t X) : KeepsWhole t Xᶜ := by
  intro i
  rw [compl_compl]
  exact (h i).symm

theorem sixElementParcels_aux_frame [Fintype E] [Fintype C] {V : BinarySpace E}
    {t : C → Fin 3 → E} (many : 6 ≤ Nat.card C) (dis : DisjointTriples t)
    (sum : ∀ i, Mark.SumLaw V (t i)) (cuts : SelectedCuts V t) : Mark.Frame V t := by
  have sep : Mark.Separated t Finset.univ := by
    intro c _ d _ ne i j eq
    exact Set.disjoint_left.mp (dis.2 ne) (Set.mem_range_self i) ⟨j, eq.symm⟩
  refine ⟨by rwa [← Nat.card_eq_fintype_card], sep, dis.1, sum, ?_⟩
  intro S
  obtain ⟨X, clean, side, le⟩ := Mark.round V t Finset.univ S sep (fun i _ ↦ sum i)
  have whole : KeepsWhole t X := by
    intro i
    by_cases h : Mark.votes (t i) X
    · exact .inl (Set.range_subset_iff.mpr fun j ↦ (clean i (Finset.mem_univ _) j).mpr h)
    exact .inr (Set.range_subset_iff.mpr fun j hx ↦ h ((clean i (Finset.mem_univ _) j).mp hx))
  have h := cuts X whole
  rw [sixElementParcels_aux_count whole, sixElementParcels_aux_count
    (sixElementParcels_aux_compl whole), conn_eq] at h
  have a := Mark.Thinning.partition t Finset.univ X
  have b := Mark.Thinning.partition t Finset.univ S
  rw [side] at h a
  omega

theorem sixElementParcels_aux_shape (b : Bool) (x : Fin 3 ⊕ Fin 3 → ZMod 2) :
    (x (.inl 2) = x (.inl 0) + x (.inl 1) ∧
      ∀ j, x (.inl j) = Mark.decode b (x ∘ Sum.inr) j) ↔ Parcel b x := by
  have cancel : ∀ a b : ZMod 2, a + (a + b) = b := by decide
  have pair : ∀ z a b : ZMod 2, (z + a) + (z + b) = a + b := by decide
  constructor
  · rintro ⟨sum, eq⟩
    refine ⟨x (.inl 0), x (.inl 1), ?_, ?_⟩
    · funext j
      fin_cases j <;> first | rfl | exact sum
    cases b
    · change x ∘ Sum.inr = _
      funext j
      fin_cases j
      · exact (eq 0).symm
      · exact (eq 1).symm
      exact (eq 2).symm.trans sum
    refine ⟨x (.inr 0), ?_⟩
    funext j
    fin_cases j
    · rfl
    · change x (.inr 1) = x (.inr 0) + x (.inl 0)
      rw [eq 0]
      exact (cancel _ _).symm
    change x (.inr 2) = x (.inr 0) + x (.inl 1)
    rw [eq 1]
    exact (cancel _ _).symm
  rintro ⟨a, c, L, R⟩
  change (x ∘ Sum.inl) 2 = (x ∘ Sum.inl) 0 + (x ∘ Sum.inl) 1 ∧
    ∀ j, (x ∘ Sum.inl) j = _
  rw [L]
  refine ⟨rfl, ?_⟩
  cases b
  · change x ∘ Sum.inr = _ at R
    rw [R]
    exact fun j ↦ rfl
  obtain ⟨z, hz⟩ := R
  rw [hz]
  intro j
  fin_cases j
  · exact (cancel z a).symm
  · exact (cancel z c).symm
  exact (pair z a c).symm

end GroupOptimization.DeltaModularIP.Reduction
end
