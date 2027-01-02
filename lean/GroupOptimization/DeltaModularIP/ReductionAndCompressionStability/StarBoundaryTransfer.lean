import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.BasicProperties
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.BoundarySpace
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.SixElementParcelsHelpers
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.StarBoundary

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

private theorem starBoundaryTransfer_aux_cycle {H : Graph E T} {t : Fin 3 → E} {v : Fin 3 → T}
    (cycle : Mark.IsCycle ⟨H.tail, H.head⟩ t v) :
    (∀ j k, j ≠ k → ∃ e ∈ Set.range t, H.joins e (v j) (v k)) ∧
    ∀ x : T → ZMod 2, (∀ j, x (H.head (t j)) = x (H.tail (t j))) ↔
      ∀ j, x (v j) = x (v 0) := by
  obtain ⟨_, h₀, h₁, h₂⟩ := cycle
  have rev {e a b} (h : H.joins e a b) : H.joins e b a := h.symm
  constructor
  · intro j k ne
    fin_cases j <;> fin_cases k <;> try exact (ne rfl).elim
    · exact ⟨_, Set.mem_range_self 0, h₀⟩
    · exact ⟨_, Set.mem_range_self 1, h₁⟩
    · exact ⟨_, Set.mem_range_self 0, rev h₀⟩
    · exact ⟨_, Set.mem_range_self 2, h₂⟩
    · exact ⟨_, Set.mem_range_self 1, rev h₁⟩
    exact ⟨_, Set.mem_range_self 2, rev h₂⟩
  intro x
  have same {e a b} (h : H.joins e a b) :
      x (H.head e) = x (H.tail e) ↔ x b = x a := by
    rcases h with ⟨l, r⟩ | ⟨l, r⟩
    · rw [l, r]
    rw [l, r, eq_comm]
  constructor
  · intro h j
    fin_cases j
    · rfl
    · exact (same h₀).mp (h 0)
    exact (same h₁).mp (h 1)
  intro h j
  fin_cases j
  · exact (same h₀).mpr (h 1)
  · exact (same h₁).mpr (h 2)
  exact (same h₂).mpr ((h 2).trans (h 1).symm)

private theorem starBoundaryTransfer_aux_graph (H : Graph E T) (t : C → Fin 3 → E)
    (dis : DisjointTriples t) (v : C → Fin 3 → T) :
    ∃ G : Graph E (T ⊕ C),
      (∀ e, (∀ i, e ∉ Set.range (t i)) →
        G.tail e = .inl (H.tail e) ∧ G.head e = .inl (H.head e)) ∧
      (∀ i j, G.tail (t i j) = .inr i ∧ G.head (t i j) = .inl (v i j)) ∧
      ∀ i, G.Star (t i) := by
  let label := fun p : C × Fin 3 ↦ t p.1 p.2
  have inj : Injective label := by
    rintro ⟨i, j⟩ ⟨k, l⟩ eq
    have same : i = k := by
      by_contra ne
      exact Set.disjoint_left.mp (dis.2 ne) (Set.mem_range_self j) ⟨l, eq.symm⟩
    subst k
    exact Prod.ext rfl (dis.1 _ eq)
  let tail : C × Fin 3 → T ⊕ C := fun p ↦ Sum.inr p.1
  let head : C × Fin 3 → T ⊕ C := fun p ↦ Sum.inl (v p.1 p.2)
  let oldTail : E → T ⊕ C := Sum.inl ∘ H.tail
  let oldHead : E → T ⊕ C := Sum.inl ∘ H.head
  let G : Graph E (T ⊕ C) :=
    ⟨Function.extend label tail oldTail, Function.extend label head oldHead⟩
  have off (e) (h : ∀ i, e ∉ Set.range (t i)) :
      G.tail e = .inl (H.tail e) ∧ G.head e = .inl (H.head e) := by
    have miss : ¬ ∃ p, label p = e := fun ⟨p, eq⟩ ↦ h p.1 ⟨p.2, eq⟩
    exact ⟨Function.extend_apply' tail oldTail e miss, Function.extend_apply' head oldHead e miss⟩
  have edge (i j) : G.tail (t i j) = .inr i ∧ G.head (t i j) = .inl (v i j) :=
    ⟨inj.extend_apply tail oldTail (i, j), inj.extend_apply head oldHead (i, j)⟩
  refine ⟨G, off, edge, fun i ↦ ⟨.inr i, Set.Subset.antisymm ?_ ?_⟩⟩
  · rintro _ ⟨j, rfl⟩
    exact .inl (edge i j).1
  intro e he
  change G.tail e = .inr i ∨ G.head e = .inr i at he
  by_cases h : ∃ k, e ∈ Set.range (t k)
  · obtain ⟨k, j, rfl⟩ := h
    rw [(edge k j).1, (edge k j).2] at he
    have eq : k = i := Sum.inr.inj (he.resolve_right (by simp))
    subst k
    exact Set.mem_range_self _
  obtain ⟨l, r⟩ := off e (not_exists.mp h)
  simp [l, r] at he

/-- On a shore containing whole triples, the new readings have the same kernel
as the old readings together with one independent center difference per triple. -/
private theorem starBoundaryTransfer_aux_rank [Fintype E] [Fintype T] [Fintype C]
    {H : Graph E T} {t : C → Fin 3 → E} {v : C → Fin 3 → T} {G : Graph E (T ⊕ C)}
    (cycle : ∀ i, Mark.IsCycle ⟨H.tail, H.head⟩ (t i) (v i))
    (off : ∀ e, (∀ i, e ∉ Set.range (t i)) →
      G.tail e = .inl (H.tail e) ∧ G.head e = .inl (H.head e))
    (edge : ∀ i j, G.tail (t i j) = .inr i ∧ G.head (t i j) = .inl (v i j))
    (X : Set E) (whole : KeepsWhole t X) : r G.cut X = r H.cut X + m t X := by
  let S := {i | Set.range (t i) ⊆ X}
  let old := (read (ZMod 2) (Subtype.val : X → E)).comp (H.gradient (ZMod 2))
  let new := (read (ZMod 2) (Subtype.val : X → E)).comp (G.gradient (ZMod 2))
  let base := read (ZMod 2) (Sum.inl : T → T ⊕ C)
  let extra := read (ZMod 2) (fun i : S ↦ (Sum.inr i.val : T ⊕ C)) -
    read (ZMod 2) (fun i : S ↦ (Sum.inl (v i.val 0) : T ⊕ C))
  let both := (old.rangeRestrict.comp base).prod extra
  have full : Surjective both := by
    rintro ⟨⟨_, x, rfl⟩, y⟩
    let z : C → ZMod 2 := fun i ↦ if h : i ∈ S then y ⟨i, h⟩ + x (v i 0) else 0
    refine ⟨Sum.elim x z, Prod.ext rfl (funext fun i ↦ ?_)⟩
    change z i.val - x (v i.val 0) = y i
    simp [z, i.property]
  have inside (i j) (h : t i j ∈ X) : i ∈ S :=
    (whole i).resolve_right (fun away ↦ away (Set.mem_range_self j) h)
  have ker : LinearMap.ker new = LinearMap.ker both := by
    ext w
    let x : T → ZMod 2 := fun u ↦ w (.inl u)
    have equiv (i) := (starBoundaryTransfer_aux_cycle (cycle i)).2 x
    have nzero : w ∈ LinearMap.ker new ↔ ∀ e ∈ X, w (G.head e) = w (G.tail e) := by
      rw [LinearMap.mem_ker]
      exact ⟨fun h e he ↦ sub_eq_zero.mp (congrFun h ⟨e, he⟩),
        fun h ↦ funext fun e ↦ sub_eq_zero.mpr (h _ e.property)⟩
    have bzero : w ∈ LinearMap.ker both ↔
        (∀ e ∈ X, x (H.head e) = x (H.tail e)) ∧
          ∀ i ∈ S, w (.inr i) = x (v i 0) := by
      rw [LinearMap.mem_ker, Prod.ext_iff]
      constructor
      · rintro ⟨l, r⟩
        exact ⟨fun e he ↦ sub_eq_zero.mp (congrFun (congrArg Subtype.val l) ⟨e, he⟩),
          fun i hi ↦ sub_eq_zero.mp (congrFun r ⟨i, hi⟩)⟩
      rintro ⟨l, r⟩
      exact ⟨Subtype.ext (funext fun e ↦ sub_eq_zero.mpr (l _ e.property)),
        funext fun i ↦ sub_eq_zero.mpr (r _ i.property)⟩
    rw [nzero, bzero]
    constructor
    · intro h
      have spoke (i) (hi : i ∈ S) (j) : x (v i j) = w (.inr i) := by
        have eq := h (t i j) (hi (Set.mem_range_self j))
        rw [(edge i j).1, (edge i j).2] at eq
        exact eq
      refine ⟨fun e he ↦ ?_, fun i hi ↦ (spoke i hi 0).symm⟩
      by_cases hit : ∃ i, e ∈ Set.range (t i)
      · obtain ⟨i, j, rfl⟩ := hit
        have eq := spoke i (inside i j he)
        exact (equiv i).mpr (fun k ↦ (eq k).trans (eq 0).symm) j
      obtain ⟨l, r⟩ := off e (not_exists.mp hit)
      have eq := h e he
      rw [l, r] at eq
      exact eq
    rintro ⟨h, fresh⟩ e he
    by_cases hit : ∃ i, e ∈ Set.range (t i)
    · obtain ⟨i, j, rfl⟩ := hit
      have hi := inside i j he
      rw [(edge i j).1, (edge i j).2]
      exact ((equiv i).mp (fun k ↦ h _ (hi (Set.mem_range_self k))) j).trans (fresh i hi).symm
    obtain ⟨l, r⟩ := off e (not_exists.mp hit)
    rw [l, r]
    exact h e he
  have dim := new.finrank_range_add_finrank_ker
  rw [ker] at dim
  have same := Nat.add_right_cancel (dim.trans both.finrank_range_add_finrank_ker.symm)
  rw [LinearMap.range_eq_top.mpr full, finrank_top, Module.finrank_prod, finrank_pi,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at same
  unfold new old at same
  rw [LinearMap.range_comp, LinearMap.range_comp] at same
  exact same

/-- Equation (B.6) from the original triangles of Lemma B.12. In the graphic case
each selected cycle becomes a star at a fresh center, with the same three vertices
as neighbors. All other edges keep their endpoints. In the simple cographic case
the stars are already present. In both cases the graphic cut order agrees with the
original order on every whole-triple cut, giving the bound of `starBoundary`. -/
theorem starBoundaryTransfer [Fintype E] [Fintype T] [Fintype C] (H : Graph E T)
    (t : C → Fin 3 → E) (dis : DisjointTriples t) :
    let transfer (V : BinarySpace E) {U : Type} (G : Graph E U) :=
      (∀ X, KeepsWhole t X → conn G.cut X = conn V X) ∧
      ∀ X, KeepsWhole t X → 0 < m t X → m t X ≤ m t Xᶜ →
        2 * m t X + 1 ≤ (G.boundary X).ncard
    ((∀ i, Triangle H.cut (t i)) → SelectedCuts H.cut t →
      ∃ G : Graph E (T ⊕ C),
        (∀ e, (∀ i, e ∉ Set.range (t i)) → G.joins e (.inl (H.tail e)) (.inl (H.head e))) ∧
        (∀ i, ∃ v : Fin 3 ↪ T,
          (∀ j k, j ≠ k → ∃ e ∈ Set.range (t i), H.joins e (v j) (v k)) ∧
          ∀ j, G.joins (t i j) (.inr i) (.inl (v j))) ∧
        (∀ i, G.Star (t i)) ∧ transfer H.cut G) ∧
    (H.Simple → (∀ i, H.Star (t i)) → (∀ i, Triangle (dual H.cut) (t i)) →
      SelectedCuts (dual H.cut) t → transfer (dual H.cut) H) := by
  intro transfer
  have finish (V : BinarySpace E) {U : Type} [Fintype U] (G : Graph E U)
      (stars : ∀ i, G.Star (t i)) (cuts : SelectedCuts V t)
      (same : ∀ X, KeepsWhole t X → conn G.cut X = conn V X) : transfer V G := by
    have lower : SelectedCuts G.cut t := fun X whole ↦
      (cuts X whole).trans_eq (same X whole).symm
    exact ⟨same, starBoundary G t dis stars lower⟩
  constructor
  · intro tri cuts
    let B : Mark.Ends E T := ⟨H.tail, H.head⟩
    choose v cycle using fun i ↦ Mark.cycle B (t i) (tri i)
    obtain ⟨G, off, edge, stars⟩ := starBoundaryTransfer_aux_graph H t dis v
    refine ⟨G, fun e he ↦ .inl (off e he), fun i ↦ ⟨⟨v i, (cycle i).1⟩,
      (starBoundaryTransfer_aux_cycle (cycle i)).1, fun j ↦ .inl (edge i j)⟩, stars,
      finish H.cut G stars cuts ?_⟩
    intro X whole
    have rank := starBoundaryTransfer_aux_rank (H := H) cycle off edge
    have total := rank Set.univ (fun _ ↦ .inl (Set.subset_univ _))
    have count : m t Set.univ = Fintype.card C := by
      simp [m, Nat.card_eq_fintype_card]
    rw [rank_univ, rank_univ, count] at total
    have sum : m t Xᶜ + m t X = Fintype.card C := by
      rw [sixElementParcels_aux_count (sixElementParcels_aux_compl whole),
        sixElementParcels_aux_count whole, ← Finset.card_univ]
      exact Mark.Thinning.partition t Finset.univ X
    rw [(boundarySpace G.cut X).1, (boundarySpace H.cut X).1,
      rank X whole, rank Xᶜ (sixElementParcels_aux_compl whole), total]
    omega
  intro _ stars _ cuts
  exact finish (dual H.cut) H stars cuts fun X _ ↦
    (basicProperties H.cut H.cut H.cut X).2.2.2.1.1.symm

end GroupOptimization.DeltaModularIP.Reduction
end
