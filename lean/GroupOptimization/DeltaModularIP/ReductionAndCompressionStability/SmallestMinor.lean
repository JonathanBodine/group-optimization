import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.SixElementParcelsHelpers
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.SmallestMinorHelpers
import GroupOptimization.DeltaModularIP.Shared.Mark.Shrink

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

private theorem smallestMinor_aux_disjoint [Fintype E] [Fintype C] {V : BinarySpace E}
    {t : C → Fin 3 → E} (fr : Mark.Frame V t) :
    Pairwise (Disjoint on fun i ↦ columnSpan V (Set.range (t i))) := by
  intro i j ne
  apply disjoint_iff.mpr
  apply eq_bot_iff.mpr
  rintro f ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  change f = 0
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy, l, r, off⟩ := Mark.Distinct.assignments fr ne (x.val (t i 0)) (x.val (t i 1))
  have same : (fun e : Set.range (t i) ↦ x.val e) = fun e ↦ y e.val := by
    funext e
    obtain ⟨k, hk⟩ := e.property
    rw [← hk]
    fin_cases k
    · exact l.symm
    · exact r.symm
    change x.val (t i 2) = y (t i 2)
    rw [fr.sums i _ x.property, fr.sums i _ hy, l, r]
  have zero : (fun e : Set.range (t j) ↦ y e.val) = 0 := by
    funext e
    obtain ⟨k, hk⟩ := e.property
    exact hk ▸ off k
  calc
    f x = a (fun e : Set.range (t i) ↦ x.val e) := DFunLike.congr_fun ha.symm x
    _ = f ⟨y, hy⟩ := by rw [same]; exact DFunLike.congr_fun ha ⟨y, hy⟩
    _ = b (fun e : Set.range (t j) ↦ y e.val) := DFunLike.congr_fun hb.symm ⟨y, hy⟩
    _ = 0 := by rw [zero, map_zero]

/-- Claim B.J (Reduction to a smallest minor). In the reduction in Lemma B.13
there are at least six disjoint selected triples with zero column sums, and
(B.7) holds. A smallest minor retaining the triples and (B.7) is internally
four-connected and simple, and the triples are triangles with pairwise
independent spans. -/
theorem smallestMinor [Fintype E] [Fintype C] [Fintype F] (V : BinarySpace E)
    (t : C → Fin 3 → E) (many : 6 ≤ Nat.card C) (dis : DisjointTriples t)
    (sums : ∀ i, ∑ j, column V (t i j) = 0) (cuts : SelectedCuts V t)
    (W : BinarySpace F) (s : C → Fin 3 → F) (minor : KeepsTriples V t W s)
    (kept : SelectedCuts W s)
    (least : ∀ {G : Type} [Fintype G] (U : BinarySpace G) (u : C → Fin 3 → G),
      KeepsTriples V t U u → SelectedCuts U u → Nat.card F ≤ Nat.card G) :
    InternallyFourConnected W ∧ (∀ e, column W e ≠ 0) ∧ Injective (column W) ∧
    (∀ i, Triangle W (s i)) ∧ Pairwise (Disjoint on fun i ↦ columnSpan W (Set.range (s i))) := by
  have law (i) : Mark.SumLaw V (t i) := by
    intro x hx
    have z := DFunLike.congr_fun (sums i) (⟨x, hx⟩ : V)
    rw [Fin.sum_univ_three, LinearMap.add_apply, LinearMap.add_apply] at z
    exact (by decide : ∀ a b c : ZMod 2, a + b + c = 0 → c = a + b) _ _ _ z
  have frame := sixElementParcels_aux_frame many dis law cuts
  have tag := smallestMinor_aux_keeps.mp minor
  have fr : Mark.Frame W s := by
    obtain ⟨f, H, inj, _, eq, rfl⟩ := tag
    refine sixElementParcels_aux_frame many ⟨?_, ?_⟩ ?_ kept
    · intro i a b e
      apply dis.1 i
      rw [← eq, ← eq, e]
    · intro i j ne
      apply Set.disjoint_left.mpr
      rintro _ ⟨a, rfl⟩ ⟨b, e⟩
      apply frame.separate j (Finset.mem_univ _) i (Finset.mem_univ _) ne.symm b a
      rw [← eq, ← eq, e]
    rintro i _ ⟨x, hx, rfl⟩
    simpa only [Replication.read_apply, eq] using frame.sums i x hx.1
  have small : Mark.Smallest W s := by
    refine ⟨fr, ?_⟩
    intro G _ U u tag' links
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    apply least U u (smallestMinor_aux_keeps.mpr (tag.trans tag'))
    intro X whole
    rw [sixElementParcels_aux_count whole, sixElementParcels_aux_count
      (sixElementParcels_aux_compl whole), conn_eq]
    simpa only [add_zero] using links X
  have four := Mark.rigid W s small
  have simple := Mark.simpleFrame W s small
  refine ⟨⟨(three_iff _).mpr ⟨four.1, fun S ↦ (four.2 S).1⟩, ?_⟩, ?_, ?_,
    (Mark.tripleTest W s fr).1, smallestMinor_aux_disjoint fr⟩
  · intro S
    simpa only [Nat.card_coe_set_eq, conn_eq] using (four.2 S).2
  · intro i eq
    obtain ⟨x, hx, ne⟩ := simple.live i (Set.mem_univ _)
    exact ne (DFunLike.congr_fun eq ⟨x, hx⟩)
  exact fun i j eq ↦ simple.distinct i (Set.mem_univ _) j (Set.mem_univ _)
    (fun x hx ↦ DFunLike.congr_fun eq ⟨x, hx⟩)

end GroupOptimization.DeltaModularIP.Reduction
end
