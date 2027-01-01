import GeneralDeltaIP.Paper3.KpToggleMerge
import GeneralDeltaIP.Paper3.KpToggleSelect

/-!
# Simultaneously forcing many odd territories for every prescribed word
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Toggle

open Signed Routing Function
open Module (finrank)
open scoped Classical


variable {V I J H : Type} [Fintype V] {G : Net V}

namespace Merge

variable {C : (I ⊕ J) → Set V} {W : I → V → ZMod 2}
    (s : ∀ i, Switch G C i (W i)) (S : Finset I)

/-- The only part of a selected home that varies is the part of the
corresponding anchor that stays with it. -/
theorem at_home (inj : Injective fun i ↦ (s i).home) (ok : safe s S) {i : I} (hi : i ∈ S) :
    region s S (s i).home = C (.inr (s i).home) ∪ keep s S i := by
  ext x
  constructor
  · rintro ((hx|⟨a,eq,hx⟩)|⟨a,eq,hx⟩)
    · exact .inl hx
    · exact .inr (inj eq ▸ hx)
    have off : ¬active s S a := fun h ↦ ok i hi a h.1 eq.symm
    simp [give,off] at hx
  exact fun h ↦ .inl (h.imp_right fun p ↦ ⟨i,rfl,p⟩)

theorem odd_home (full : Full G C) (inj : Injective fun i ↦ (s i).home)
    (ok : safe s S) {i : I} (hi : i ∈ S) :
    weight (W i) (region s S (s i).home) ≠ 0 := by
  rw [at_home s S inj ok hi]
  by_cases h : active s S i
  · have d : Disjoint (C (.inr (s i).home) ∪ keep s S i) (give s S i) :=
      Disjoint.sup_left (Disjoint.mono_right (give_sub s S i) (full.2.1 Sum.inr_ne_inl))
        (partition s S i).2
    have sum := weight_union (W i) d
    rw [Set.union_assoc,(partition s S i).1,h.2] at sum
    intro zero
    rw [zero,zero_add] at sum
    have eq : give s S i = (s i).moved := by simp [give,h]
    exact (s i).odd (eq ▸ sum.symm)
  simp only [keep,h,ite_false]
  exact fun z ↦ h ⟨hi,z⟩

end Merge

theorem count_odd [Fintype J] {r m : ℕ} {w : H → V → ZMod 2} {P : J → Set V}
    (f : (H × Fin r) × Fin m → J) (inj : Injective f)
    (hit : ∀ i, ∃ j, weight (w i.1) (P (f (i,j))) ≠ 0) (h : H) :
    r ≤ {j | weight (w h) (P j) ≠ 0}.ncard := by
  choose k good using hit
  let g (a : Fin r) := f ((h,a),k (h,a))
  have ginj : Injective g :=
    fun a b eq ↦ (Prod.mk.inj (Prod.mk.inj (inj eq)).1).2
  have sub : Set.range g ⊆ {j | weight (w h) (P j) ≠ 0} := by
    rintro _ ⟨a,rfl⟩
    exact good (h,a)
  have le := Set.ncard_le_ncard sub
  rwa [Set.ncard_range_of_injective ginj,Nat.card_eq_fintype_card,Fintype.card_fin] at le

/-- Convert one complete model of marked branches and spares into a
spanning model in which every word has at least r odd branch sums. -/
theorem simultaneous [Fintype H] [Fintype J] {k r m : ℕ}
    {C : (((H × Fin r) × Fin m) ⊕ J) → Set V} {w : H → V → ZMod 2}
    (c : Connected G Set.univ) (cut : ∀ v, Connected G {v}ᶜ)
    (full : Full G C) (cover : (⋃ j, C j) = Set.univ)
    (marks : ∀ i, ∃ z ∈ C (.inl i), w i.1.1 z ≠ 0)
    (num : Fintype.card (H × Fin r) ≤ k) (margin : 2 * (k * (1 + 2*k)) < m)
    (space : Fintype.card (((H × Fin r) × Fin m) × Fin 3) ≤ Fintype.card J) :
    ∃ P : J → Set V, Full G P ∧ (⋃ j, P j) = Set.univ ∧
      ∀ h, r ≤ {j | weight (w h) (P j) ≠ 0}.ncard := by
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le space
  obtain ⟨s,inj⟩ := all_switches (W := fun i ↦ w i.1.1) c cut full cover marks f f.injective
  obtain ⟨S,ok,hit⟩ := select inj (Merge.different s inj) num margin
  refine ⟨Merge.region s S,Merge.full_region s S full ok,Merge.cover_region s S cover,?_⟩
  apply count_odd _ inj
  intro i
  obtain ⟨j,hj⟩ := hit i
  exact ⟨j,Merge.odd_home s S full inj ok hj⟩

end Kp.Toggle

end GroupOptimization.GeneralDeltaIP.Paper.S3
