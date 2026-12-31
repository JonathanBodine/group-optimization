import GeneralDeltaChallenges.TraversalWidth
import GeneralDeltaIP.TraversalMesh.Results
import GeneralDeltaIP.LinearWidth.Results

/-! # A carrier cannot pass from the full prefix to the empty prefix -/

namespace GroupOptimization.GeneralDeltaIP.Traversal

open Binary Function
open scoped Classical

private theorem empty_side {E V : Type} [Fintype V] {a b : E → V}
    {L : Set (Set V)} {w : ℕ} (apart : L.Pairwise Disjoint) (many : w + 2 ≤ L.ncard) :
    ¬ hasSide a b ∅ L w := by
  rintro ⟨D, few, u, carry⟩
  obtain ⟨A, ha, B, hb, ad, bd, ne⟩ := cleanTwo L D apart (by omega)
  have hit (C) (hc : C ∈ L) (cd : Disjoint C D) : u ∈ C := by
    obtain ⟨v, hv, same⟩ := carry C hc cd
    have eq := same (fun x ↦ if x = u then 1 else 0) (by intro e h; exact h.elim)
    by_contra miss
    have diff : v ≠ u := fun e ↦ miss (e ▸ hv)
    simp [diff] at eq
  exact Set.disjoint_left.mp (apart ha hb ne) (hit A ha ad) (hit B hb bd)

theorem wide_of_step (cut : OneCut) (choice : EitherSide) (step : SideChange) : Wide := by
  intro E V _ _ a b L P w mesh many long
  by_contra! small
  obtain ⟨ord, low⟩ := (linearWidthProperties (WallGraph.graph a b)).1
  let X (k : ℕ) := {e | (ord e).val < k}
  have bound (k) : orderCut a b (X k) ≤ w := (low k).trans small
  have none : ¬ hasSide a b ∅ L w := empty_side mesh.left (by omega)
  have absent (k) (le : k ≤ Fintype.card E) : ¬ hasSide a b (X k) L w := by
    induction k with
    | zero => simpa [X] using none
    | succ k ih =>
      let e := ord.symm ⟨k, le⟩
      have pos : (ord e).val = k := by simp [e]
      have fresh : e ∉ X k := by simp [X, pos]
      have next : X (k+1) = insert e (X k) := by
        ext i
        change (ord i).val < k+1 ↔ i = e ∨ (ord i).val < k
        rw [← ord.injective.eq_iff, Fin.ext_iff, pos]
        omega
      have following := bound (k+1)
      rw [next] at following ⊢
      exact fun h ↦ ih (by omega) (step a b L P (X k) e w mesh many long fresh
        (bound k) following h)
  have all : X (Fintype.card E) = Set.univ :=
    Set.eq_univ_of_forall fun e ↦ (ord e).isLt
  have last := bound (Fintype.card E)
  have endSide := absent (Fintype.card E) le_rfl
  rw [all] at last endSide
  obtain ⟨D, few, solve⟩ := cut a b Set.univ w last
  rcases choice a b L P _ _ D mesh (Set.union_compl_self _) solve (by omega) (by omega)
      with left | right
  · exact endSide ⟨D, few, left⟩
  rw [Set.compl_univ] at right
  exact none ⟨D, few, right⟩

theorem traversals_of_wide (w : Wide) : Traversals := by
  intro E V I J _ _ _ _ a b L P k left right across along cross many long
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  have linj : Injective L := by
    intro i j eq
    obtain ⟨x, hx, _⟩ := cross i j₀
    exact by_contra fun ne ↦ Set.disjoint_left.mp (left ne) hx (eq ▸ hx)
  have pinj : Injective P := by
    intro i j eq
    obtain ⟨x, _, hx⟩ := cross i₀ i
    exact by_contra fun ne ↦ Set.disjoint_left.mp (right ne) hx (eq ▸ hx)
  apply w a b (Set.range L) (Set.range P) k
  · constructor
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
      exact left (fun eq ↦ ne (congrArg L eq))
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
      exact right (fun eq ↦ ne (congrArg P eq))
    · rintro _ ⟨i, rfl⟩
      exact across i
    · rintro _ ⟨j, rfl⟩
      exact along j
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact cross i j
  · rwa [Set.ncard_range_of_injective linj, Nat.card_eq_fintype_card]
  rwa [Set.ncard_range_of_injective pinj, Nat.card_eq_fintype_card]

end GroupOptimization.GeneralDeltaIP.Traversal
