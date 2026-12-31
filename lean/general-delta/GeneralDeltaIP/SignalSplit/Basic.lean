import GeneralDeltaChallenges.RelationSignals
import GeneralDeltaIP.GroupLiteral.Basic

/-! # Splitting the signals when one copy is released

Deleting one of two equal copies must allow a mismatch. Pinning the
exterior to the support of a mismatching lift then leaves at most one
nonzero signal. The same argument applies to its sum with the original lift.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function
open scoped Classical

namespace SignalSplit

variable {K X D J : Type} {B : Space K} {q : Bits K →ₗ[ZMod 2] Bits X}
    {h : Bits K →ₗ[ZMod 2] Bits D} {p : D → J} {v x : Bits K}
    {z t : Bits J} {d e : D}

theorem line_light {U : Space J} (gen : Generated U) (mem : z ∈ U)
    (line : ∀ t ∈ U, t = 0 ∨ t = z) : wt z ≤ 2 := by
  by_contra large
  have bot : Submodule.span (ZMod 2) (light U) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro t ⟨ht,small⟩
    exact (line t ht).resolve_right fun e ↦ large (e ▸ small)
  have zero : z = 0 := bot (gen mem)
  simp [zero,wt] at large

theorem equal (test : Testbed B q h p) (hx : x ∈ B) (hv : v ∈ B)
    (eq : q x = q v) : h x = h v := by
  have zero := test.zero _ (B.sub_mem hx hv) (by rw [map_sub,eq,sub_self])
  rw [map_sub] at zero
  exact sub_eq_zero.mp zero

theorem smaller (test : Testbed B q h p) (iso : Isolated B q h p v z)
    (ne : d ≠ e) (same : p d = p e) (hx : x ∈ B) (sub : support (q x) ⊆ support (q v))
    (mis : ∀ a, h x a = t (p a) + (Pi.single d 1 : Bits D) a) :
    ¬ support (q v) ⊆ support (q x) := by
  intro rev
  have he := equal test hx iso.mem (bits_equal (Set.Subset.antisymm sub rev))
  have eq : h x d = h x e := by rw [he,iso.read,iso.read,same]
  rw [mis,mis,same,Pi.single_eq_same,Pi.single_eq_of_ne ne.symm] at eq
  exact one_ne_zero (add_left_cancel eq)

theorem both {A : Set X} {y : Bits K} (hx : support (q x) ⊆ A)
    (hy : support (q y) ⊆ A) : support (q (x+y)) ⊆ A := by
  rw [map_add]
  exact (support_add _ _).trans (Set.union_subset hx hy)

theorem omit_copy (d : D) : {d}ᶜ ≠ (Set.univ : Set D) := by
  intro eq
  have hd : d ∈ ({d}ᶜ : Set D) := eq.symm ▸ Set.mem_univ _
  exact hd rfl

theorem classify (agree : ∀ a ∈ ({d}ᶜ : Set D), h x a = t (p a)) :
    (∀ a, h x a = t (p a)) ∨
    (∀ a, h x a = t (p a) + (Pi.single d 1 : Bits D) a) := by
  by_cases ok : h x d = t (p d)
  · left
    intro a
    by_cases eq : a = d
    · exact eq.symm ▸ ok
    exact agree a eq
  right
  intro a
  by_cases eq : a = d
  · subst a
    rw [Pi.single_eq_same]
    exact (by decide : ∀ u w : ZMod 2, u ≠ w → u = w + 1) _ _ ok
  rw [Pi.single_eq_of_ne eq,add_zero]
  exact agree a eq

theorem mismatch (test : Testbed B q h p) (iso : Isolated B q h p v z) (d : D) :
    ∃ x ∈ B, support (q x) ⊆ support (q v) ∧
      ∃ t : Bits J, ∀ a, h x a = t (p a) + (Pi.single d 1 : Bits D) a := by
  by_contra none
  have gen := test.fewer (support (q v)) _ (omit_copy d)
  have small : wt z ≤ 2 := by
    refine line_light gen ⟨v,iso.mem,Set.Subset.refl _,fun a _ ↦ iso.read a⟩ ?_
    rintro t ⟨x,hx,sub,agree⟩
    have exact_read := (classify agree).resolve_right fun mis ↦ none ⟨x,hx,sub,t,mis⟩
    rcases iso.line _ hx sub _ exact_read with zero|eq
    · left
      funext j
      obtain ⟨a,rfl⟩ := test.onto j
      rw [← exact_read,test.zero _ hx zero]
      rfl
    right
    funext j
    obtain ⟨a,rfl⟩ := test.onto j
    rw [← exact_read,equal test hx iso.mem eq,iso.read]
  exact (Nat.not_succ_le_self 2) (iso.heavy.trans small)

end SignalSplit

end GroupOptimization.GeneralDeltaIP.Relations
