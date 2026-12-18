module

public import GroupOptimization.Local.Fixed

/-!
# Transporting local tables to additions and deletions

Translate a family to a new origin, retaining the same support sets. In the
addition case the map back to the original family preserves meet and join.
In the deletion case it exchanges them. The slack comparison also permits
raising the reward of the empty set under the appropriate cost bound.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G] {d : ℕ}
variable {I J : Finset ι} {L D : Finset (Finset V)} {F H : Finset V → ℝ}
variable {f : Finset V → Finset V} {Y X : Finset V} {a b : ι → G} {u : G} {P : ℝ}

/-- A change of domain that preserves uncrossing with possibly larger slack. -/
structure Pullback (L D : Finset (Finset V)) (F H : Finset V → ℝ)
    (f : Finset V → Finset V) : Prop where
  maps : ∀ ⦃X⦄, X ∈ D → f X ∈ L
  pairs : ∀ ⦃X Y⦄, X ∈ D → Y ∈ D →
    (f (X ∩ Y) = f X ∩ f Y ∧ f (X ∪ Y) = f X ∪ f Y) ∨
    (f (X ∩ Y) = f X ∪ f Y ∧ f (X ∪ Y) = f X ∩ f Y)
  ordered : ∀ C, Ordered L C → Ordered D C
  traces : ∀ ⦃X Y⦄, X ∈ D → Y ∈ D → ∀ C, X ∩ C = Y ∩ C → f X ∩ C = f Y ∩ C
  cost : ∀ ⦃X Y⦄, X ∈ D → Y ∈ D → slack F (f X) (f Y) ≤ slack H X Y

theorem Pullback.supermodular (hp : Pullback L D F H f) (hF : RewardSupermodular L F) :
    RewardSupermodular D H := by
  intro X Y hx hy
  have hc := hp.cost hx hy
  unfold slack at hc
  linarith [hF (hp.maps hx) (hp.maps hy)]

namespace Menu

variable {M : Menu V G ι d}

/-- Keep only the active tables outside I. The chosen fixed labels become
part of the base label, and subtracting u makes the reference total zero. -/
def pull (M : Menu V G ι d) (f : Finset V → Finset V) (I : Finset ι) (a : ι → G) (u : G) :
    Menu V G ι d where
  chain := M.chain
  base X := M.base (f X) + (∑ j ∈ I, a j) - u
  offer j X := M.offer j (f X)
  defaultLabel j X := M.defaultLabel j (f X)

/-- Validity under either orientation of the domain map. -/
theorem Valid.pull (h : M.Valid L J F) (hp : Pullback L D F H f) :
    (M.pull f I a u).Valid D (J \ I) H := by
  constructor
  · intro X Y hx hy
    dsimp only [Menu.pull]
    have he := h.modular (hp.maps hx) (hp.maps hy)
    have he' : M.base (f (X ∩ Y)) + M.base (f (X ∪ Y)) = M.base (f X) + M.base (f Y) := by
      rcases hp.pairs hx hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, he]
      rw [h1, h2, add_comm, he]
    rw [sub_add_sub_comm, sub_add_sub_comm (M.base (f X) + _),
      add_add_add_comm, he', add_add_add_comm]
  · exact fun j hj i ↦ hp.ordered _ (h.ordered _ (mem_sdiff.mp hj).1 i)
  · intro j hj X Y hx hy he
    exact h.depends j (mem_sdiff.mp hj).1 (hp.maps hx) (hp.maps hy)
      (fun i ↦ hp.traces hx hy _ (he i))
  · exact fun j hj _ _ _ hx ↦ h.nonneg j (mem_sdiff.mp hj).1 (hp.maps hx)
  · exact fun j hj _ hx ↦ h.defaults j (mem_sdiff.mp hj).1 (hp.maps hx)
  intro j hj X Y b c p q hx hy hb hc
  obtain ⟨r, s, v, w, hr, hs, he, hcost⟩ :=
    h.uncross j (mem_sdiff.mp hj).1 (hp.maps hx) (hp.maps hy) hb hc
  dsimp only [Menu.pull]
  have hw := hcost.trans (add_le_add_right (hp.cost hx hy) (p + q))
  rcases hp.pairs hx hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact ⟨r, s, v, w, hr, hs, he, hw⟩
  rw [h1, h2]
  exact ⟨s, r, w, v, hs, hr, (add_comm _ _).trans he, (add_comm _ _).trans_le hw⟩

omit [DecidableEq V] in
theorem Fixed.zero (hf : M.Fixed J I Y u a b P) (he : f ∅ = Y) :
    (M.pull f I a u).total (J \ I) ∅ = 0 := by
  dsimp only [total, value, pull]
  rw [he]
  have hx : (∑ j ∈ J \ I, M.defaultLabel j Y) = ∑ j ∈ J \ I, a j :=
    sum_congr rfl fun j hj ↦
      (hf.outside _ (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2).symm
  rw [hx, ← hf.label, value, ← sum_sdiff hf.sub]
  abel

/-- Any forbidden total in the new domain yields an original forbidden total
at the corresponding set, with additional cost at most P. -/
theorem Fixed.lift [Fintype G] (hf : M.Fixed J I Y u a b P) (h : M.Valid L J F)
    (hy : Y ∈ L) (hx : f X ∈ L) (hs : ∀ j ∈ I, M.Same j (f X) Y)
    {c : ι → G} {q : ι → ℝ} (hc : (M.pull f I a u).Choices (J \ I) X c q)
    {Z : Finset G}
    (ht : (M.pull f I a u).value (J \ I) X c ∈ enlarged Z u (fun j ↦ b j - a j) I) :
    ∃ w p, M.Choices J (f X) w p ∧ M.value J (f X) w ∈ Z ∧
      (∑ j ∈ J, p j) ≤ P + ∑ j ∈ J \ I, q j := by
  obtain ⟨B, hb, hlabel⟩ := mem_enlarged.mp ht
  obtain ⟨w, p, hw, he, hcost⟩ := hf.combine h hy hx hs hb hc
  refine ⟨w, p, hw, ?_, hcost⟩
  have hval : M.value J (f X) w = (M.pull f I a u).value (J \ I) X c +
      u + ∑ j ∈ B, (b j - a j) := by
    rw [he]
    dsimp only [value, pull]
    abel
  rwa [hval]

theorem Valid.cost_nonneg (h : M.Valid L J F) (hx : X ∈ L)
    {c : ι → G} {p : ι → ℝ} (hc : M.Choices J X c p) :
    0 ≤ ∑ j ∈ J, p j :=
  sum_nonneg fun j hj ↦ h.nonneg j hj hx (hc j hj)

end Menu

end GroupOptimization.Positive.Local
