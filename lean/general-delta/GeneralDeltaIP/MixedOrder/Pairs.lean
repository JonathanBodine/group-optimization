import GeneralDeltaChallenges.LaneSelection
import GroupOptimization.Combinatorics.PairRamsey
import Mathlib.Data.Finset.Sort

/-! # Matching the orders on two lines

A mixed pair has exactly one port on either line. Sort pairs by
their position on the first line and use Erdős–Szekeres on the
second line to find a common order up to reversal.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.MixedOrder

open DirectedPaths Finset
open scoped Classical

variable {m w n : ℕ}

theorem positions (M : Ports m w) :
    ∃ p : Bool → ↥(mixedEnds M) → Fin w, (∀ d, Function.Injective (p d)) ∧
      (∀ d j, ∃ b, M (j.val, b) = (d, p d j)) ∧
      (∀ j b, p (M (j.val, b)).1 j = (M (j.val, b)).2) := by
  have ne (j : mixedEnds M) := (mem_filter.mp j.property).2
  have side (d : Bool) (j : mixedEnds M) : ∃ b, (M (j.val, b)).1 = d := by
    by_cases h : (M (j.val, false)).1 = d
    · exact ⟨false, h⟩
    refine ⟨true, ?_⟩
    have diff := ne j
    cases d <;> cases hl : (M (j.val, false)).1 <;>
      cases hr : (M (j.val, true)).1 <;> simp_all
  choose b hb using side
  let p (d) (j : mixedEnds M) := (M (j.val, b d j)).2
  have eq (d) (j : mixedEnds M) : M (j.val, b d j) = (d, p d j) :=
    Prod.ext (hb d j) rfl
  refine ⟨p, ?_, fun d j ↦ ⟨b d j, eq d j⟩, ?_⟩
  · intro d i j same
    have h : M (i.val, b d i) = M (j.val, b d j) := by rw [eq, eq, same]
    exact Subtype.ext (congrArg Prod.fst (M.injective h))
  intro j a
  let d := (M (j.val, a)).1
  have same : b d j = a := by
    have h : (M (j.val, b d j)).1 = (M (j.val, a)).1 := hb _ _
    generalize b d j = c at h ⊢
    cases c <;> cases a
    · rfl
    · exact (ne j h).elim
    · exact (ne j h.symm).elim
    · rfl
  change (M (j.val, b d j)).2 = _
  rw [same]

theorem ordered {U : Type} [Fintype U] (p : Bool → U → Fin w)
    (inj : ∀ d, Function.Injective (p d)) (pos : 0 < n)
    (size : (n-1)*(n-1) < Fintype.card U) :
    ∃ g : Fin n → U, ∀ d, StrictMono (p d ∘ g) ∨ StrictAnti (p d ∘ g) := by
  let A := univ.image (p false)
  have large : (n-1)*(n-1) < A.card := by
    rwa [show A.card = Fintype.card U by
      unfold A
      rw [card_image_of_injective _ (inj false), card_univ]]
  have lift (i) : ∃ x, p false x = A.orderEmbOfFin rfl i := by
    obtain ⟨x, _, eq⟩ := mem_image.mp (A.orderEmbOfFin_mem rfl i)
    exact ⟨x, eq⟩
  choose a ha using lift
  have mono : StrictMono (p false ∘ a) := by
    intro i j lt
    simp only [Function.comp_apply, ha]
    exact (A.orderEmbOfFin rfl).strictMono lt
  have ai : Function.Injective a := fun _ _ h ↦ mono.injective (congrArg (p false) h)
  have seq : ∃ S : Finset (Fin A.card), n ≤ S.card ∧
      (StrictMonoOn (p true ∘ a) S ∨ StrictAntiOn (p true ∘ a) S) := by
    rcases erdosSzekeres (Fin w) _ _ _ (p true ∘ a) ((inj true).comp ai) large with
      ⟨S, hs, up⟩ | ⟨S, hs, down⟩
    · exact ⟨S, by omega, Or.inl up⟩
    exact ⟨S, by omega, Or.inr down⟩
  obtain ⟨S, hs, trend⟩ := seq
  obtain ⟨T, sub, card⟩ := exists_subset_card_eq hs
  let e := T.orderEmbOfFin card
  have mem (i) : e i ∈ S := sub (T.orderEmbOfFin_mem card i)
  refine ⟨a ∘ e, ?_⟩
  rintro (_ | _)
  · exact Or.inl (mono.comp e.strictMono)
  rcases trend with up | down
  · exact Or.inl fun i j lt ↦ up (mem i) (mem j) (e.strictMono lt)
  exact Or.inr fun i j lt ↦ down (mem i) (mem j) (e.strictMono lt)

end GroupOptimization.GeneralDeltaIP.Flow.MixedOrder
