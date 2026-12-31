import GeneralDeltaChallenges.TerminalMatching

/-! # In every forward closed region the matching injects nonterminals
into unmarked vertices. -/

namespace GroupOptimization.GeneralDeltaIP.Terminal.Following

open scoped Classical

variable {V : Type} {U T D : Set V} {N : V → Set V} {p : V → V}

inductive Reaches (U T : Set V) (p : V → V) : V → V → Prop
  | stop {t} (ht : t ∈ T) : Reaches U T p t t
  | step {x t} (hx : x ∈ U) (path : Reaches U T p (p x) t) : Reaches U T p x t

theorem Reaches.target {x t : V} (h : Reaches U T p x t) : t ∈ T := by
  induction h with
  | stop ht => exact ht
  | step _ _ ih => exact ih

theorem Reaches.unique (apart : Disjoint U T) {x t : V} (h : Reaches U T p x t)
    {s : V} (k : Reaches U T p x s) : t = s := by
  induction h with
  | stop ht =>
    cases k with
    | stop => rfl
    | step hx _ => exact (Set.disjoint_left.mp apart hx ht).elim
  | step hx _ ih =>
    cases k with
    | stop ht => exact (Set.disjoint_left.mp apart hx ht).elim
    | step _ path => exact ih path

theorem count [Fintype V] (choices : Choices U N p)
    (next : ∀ x ∈ U, p x ∈ (U ∪ T) \ D)
    (X : Set V) (sub : X ⊆ U ∪ T) (closed : ∀ x ∈ X, x ∈ U → p x ∈ X) :
    (X ∩ D).ncard ≤ (X ∩ T).ncard := by
  have inU (x : ↥(X \ T)) : x.val ∈ U := (sub x.property.1).resolve_right x.property.2
  let f : ↥(X \ T) → ↥(X \ D) := fun x ↦
    ⟨p x.val, closed _ x.property.1 (inU x), (next _ (inU x)).2⟩
  have inj : Function.Injective f := fun x y eq ↦
    Subtype.ext (choices.1 (inU x) (inU y) (congrArg Subtype.val eq))
  have le := Fintype.card_le_of_injective f inj
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq] at le
  have a := Set.ncard_inter_add_ncard_sdiff_eq_ncard X T
  have b := Set.ncard_inter_add_ncard_sdiff_eq_ncard X D
  omega

theorem arrive [Fintype V] (choices : Choices U N p)
    (next : ∀ x ∈ U, p x ∈ (U ∪ T) \ D) (sub : D ⊆ U ∪ T) :
    ∀ x ∈ D, ∃ t, Reaches U T p x t := by
  let X := {x ∈ U ∪ T | ¬ ∃ t, Reaches U T p x t}
  have closed : ∀ x ∈ X, x ∈ U → p x ∈ X := by
    intro x hx hu
    exact ⟨(next x hu).1, fun ⟨t,h⟩ ↦ hx.2 ⟨t,.step hu h⟩⟩
  have le := count choices next X (fun _ h ↦ h.1) closed
  have zero : X ∩ T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦
    ht.1.2 ⟨t,.stop ht.2⟩
  rw [zero, Set.ncard_empty] at le
  intro x hx
  by_contra h
  exact ((Set.ncard_pos (X ∩ D).toFinite).mpr ⟨x,⟨sub hx,h⟩,hx⟩).not_ge le

end GroupOptimization.GeneralDeltaIP.Terminal.Following
