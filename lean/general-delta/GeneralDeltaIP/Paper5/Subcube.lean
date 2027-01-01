import GeneralDeltaIP.Paper5.Freeze

/-! # A common-value subcube over one prime -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

variable {V K ι : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
variable {s b p : ℕ} [Fact p.Prime]

theorem freezeAll (f : Fin b → Finset V → ZMod p) (deg : ∀ i, Degree d (f i))
    (U : Fin s → Finset V) (many : ∀ i, 1 + (p-1)*b*d*(1+s)^d ≤ (U i).card)
    (S : Finset (Fin s)) :
    ∃ L : Fin s → Finset V, (∀ i ∈ S, L i ⊆ U i ∧ (L i).Nonempty) ∧
      ∀ (j : Fin b) (T : Finset (Fin s)), T ⊆ S → T.card ≤ d → f j (T.biUnion L) = f j ∅ := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ ∅,by simp,?_⟩
    intro j T sub _
    simp [subset_empty.mp sub]
  | @insert i S hi ih =>
    obtain ⟨L,valid,fixed⟩ := ih
    obtain ⟨Y,sub,ne,fit⟩ := freezeMore f deg L (U i) (many i)
    let M := Function.update L i Y
    have eq (k) (hk : k ∈ S) : M k = L k :=
      Function.update_of_ne (show k ≠ i from fun e ↦ hi (e ▸ hk)) _ _
    have splitBlocks (T : Finset (Fin s)) (h : T ⊆ S) : T.biUnion M = T.biUnion L :=
      biUnion_congr rfl (fun k hk ↦ eq k (h hk))
    refine ⟨M,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl | h
      · simpa only [M,Function.update_self] using And.intro sub ne
      rw [eq k h]
      exact valid k h
    intro j T h lim
    by_cases m : i ∈ T
    · have inside : T.erase i ⊆ S := by
        intro k hk
        exact (mem_insert.mp (h (mem_of_mem_erase hk))).resolve_left (ne_of_mem_erase hk)
      have le := (card_le_card (erase_subset i T)).trans lim
      rw [← insert_erase m,biUnion_insert,splitBlocks _ inside,union_comm,
        show M i = Y from Function.update_self _ _ _,fit j _ le,fixed j _ inside le]
    have inside : T ⊆ S := fun k hk ↦
      (mem_insert.mp (h hk)).resolve_left (fun e ↦ m (e ▸ hk))
    rw [splitBlocks T inside,fixed j T inside lim]

theorem subcube (f : Fin b → Finset V → ZMod p) (deg : ∀ i, Degree d (f i))
    (many : cubeStep d b s p ≤ Fintype.card V) :
    ∃ u : Finset (Fin s) → Finset V, UnaryMap u ∧ u ∅ = ∅ ∧
      (∀ X, X.Nonempty → (u X).Nonempty) ∧ ∀ j X, f j (u X) = f j ∅ := by
  obtain ⟨U,size,apart⟩ := pools (s := s) (b := 1+(p-1)*b*d*(1+s)^d) many
  obtain ⟨L,valid,fixed⟩ := freezeAll f deg U (fun i ↦ (size i).ge) univ
  let u (T : Finset (Fin s)) := T.biUnion L
  have one : UnaryMap u := poolUnary (U := L) fun i j v hi hj ↦
    apart i j v ((valid i (mem_univ _)).1 hi) ((valid j (mem_univ _)).1 hj)
  refine ⟨u,one,by simp [u],?_,?_⟩
  · rintro S ⟨i,hi⟩
    obtain ⟨v,hv⟩ := (valid i (mem_univ _)).2
    exact ⟨v,mem_biUnion.mpr ⟨i,hi,hv⟩⟩
  intro j X
  apply sub_eq_zero.mp
  have h : Degree d (fun T ↦ f j (u T) - f j ∅) :=
    ((substitution (deg j) one).add (Degree.const (-f j ∅))).congr fun T ↦
      (sub_eq_add_neg _ _).symm
  exact determined h (fun T lim ↦ sub_eq_zero.mpr (fixed j T (subset_univ _) lim)) X

end GroupOptimization.GeneralDeltaIP.Paper.S5
