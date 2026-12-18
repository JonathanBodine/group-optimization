module

public import GroupOptimization.Local.Sumsets

/-!
# Quotienting out periods of the forbidden set

The forbidden set is a union of whole cosets of its period subgroup. Project
every label, allowing any offered option with the indicated image and the
original penalty. Every projected selection lifts independently. The group
order strictly decreases for a nontrivial period, and the complement of the
forbidden set does not grow.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V G H ι : Type*} [DecidableEq V] [AddCommGroup G] [AddCommGroup H] {d : ℕ}
variable {J : Finset ι} {L : Finset (Finset V)} {F : Finset V → ℝ}
variable {M : Menu V G ι d} {Z : Finset G}

/-- The original forbidden set contains every lift of a projected obstruction. -/
theorem period_preimage {x : G}
    (hx : QuotientAddGroup.mk' (periods Z) x ∈ Z.image (QuotientAddGroup.mk' (periods Z))) :
    x ∈ Z := by
  obtain ⟨y, hy, he⟩ := mem_image.mp hx
  have h : x - y ∈ periods Z := QuotientAddGroup.eq_iff_sub_mem.mp he.symm
  simpa using mem_periods.mp h hy

theorem smaller_quotient [Fintype G] (hne : ¬ ∀ z ∈ periods Z, z = 0) :
    Fintype.card (G ⧸ periods Z) < Fintype.card G := by
  refine Fintype.card_lt_of_surjective_not_injective _ (QuotientAddGroup.mk'_surjective _) ?_
  intro hi
  apply hne
  intro z hz
  exact hi (QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using hz))

theorem complement_image_le [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H)
    (h : Function.Surjective f) (Z : Finset G) :
    Fintype.card H - (Z.image f).card ≤ Fintype.card G - Z.card := by
  rw [← card_compl, ← card_compl]
  have hs : (Z.image f)ᶜ ⊆ Zᶜ.image f := by
    intro x hx
    obtain ⟨y, rfl⟩ := h x
    exact mem_image.mpr ⟨y, mem_compl.mpr (fun hy ↦
      mem_compl.mp hx (mem_image_of_mem f hy)), rfl⟩
  exact (card_le_card hs).trans card_image_le

namespace Menu

/-- Project all labels while retaining the patterns and penalties. -/
def project (M : Menu V G ι d) (f : G →+ H) : Menu V H ι d where
  chain := M.chain
  base X := f (M.base X)
  offer j X b p := ∃ a, M.offer j X a p ∧ f a = b
  defaultLabel j X := f (M.defaultLabel j X)

omit [DecidableEq V] in
theorem project_total (M : Menu V G ι d) (f : G →+ H) (J : Finset ι) (X : Finset V) :
    (M.project f).total J X = f (M.total J X) := by
  simp [project, total, value, map_sum]

theorem Valid.project (h : M.Valid L J F) (f : G →+ H) : (M.project f).Valid L J F := by
  constructor
  · intro X Y hx hy
    dsimp only [Menu.project]
    rw [← map_add, h.modular hx hy, map_add]
  · exact h.ordered
  · intro j hj X Y hx hy hs
    obtain ⟨hd, ho⟩ := h.depends j hj hx hy hs
    dsimp only [Menu.project]
    rw [hd, ho]
    exact ⟨rfl, rfl⟩
  · rintro j hj X _ p hx ⟨a, ha, _⟩
    exact h.nonneg j hj hx ha
  · exact fun j hj X hx ↦ ⟨_, h.defaults j hj hx, rfl⟩
  rintro j hj X Y _ _ p q hx hy ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  obtain ⟨u, v, r, s, hu, hv, he, hc⟩ := h.uncross j hj hx hy ha hb
  exact ⟨f u, f v, r, s, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩,
    by rw [← map_add, he, map_add], hc⟩

omit [DecidableEq V] in
theorem Safe.project (hs : M.Safe L J F Z) :
    (M.project (QuotientAddGroup.mk' (periods Z))).Safe L J F
      (Z.image (QuotientAddGroup.mk' (periods Z))) := by
  intro X hx a p ha ht
  let f := QuotientAddGroup.mk' (periods Z)
  have hex (j) : ∃ b, j ∈ J → M.offer j X b (p j) ∧ f b = a j := by
    by_cases hj : j ∈ J
    · obtain ⟨b, hb⟩ := ha j hj
      exact ⟨b, fun _ ↦ hb⟩
    exact ⟨0, fun h ↦ (hj h).elim⟩
  choose b hb using hex
  have he : f (M.value J X b) = (M.project f).value J X a := by
    dsimp only [value, Menu.project]
    rw [map_add, map_sum, sum_congr rfl (fun j hj ↦ (hb j hj).2)]
  exact hs _ hx b p (fun j hj ↦ (hb j hj).1)
    (period_preimage (by change f _ ∈ _; rw [he]; exact ht))

end Menu

theorem bound_mono {m n z w : ℕ} (hm : m ≤ n) (hc : m - z ≤ n - w) (d : ℕ) :
    bound m d z ≤ bound n d w := by
  unfold bound
  refine Nat.mul_le_mul hc (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  unfold threshold depth
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hm)

/-- The transversal for a nontrivial period quotient applies unchanged. -/
theorem BoundAt.project [Fintype G]
    (ih : BoundAt V ι d (Z.image (QuotientAddGroup.mk' (periods Z)))) :
    BoundAt V ι d Z := by
  intro L J F M hL h0 hF hz h ht hZ hs
  let f := QuotientAddGroup.mk' (periods Z)
  obtain ⟨P, hp, hit⟩ := ih L J F (M.project f) hL h0 hF hz (h.project f)
    (by rw [Menu.project_total, ht, map_zero])
    (mem_image.mpr ⟨0, hZ, map_zero _⟩) hs.project
  have hf : Function.Surjective f := QuotientAddGroup.mk'_surjective _
  exact ⟨P, hp.trans (bound_mono (Fintype.card_le_of_surjective f hf)
    (complement_image_le f hf Z) d), hit⟩

end GroupOptimization.Positive.Local
