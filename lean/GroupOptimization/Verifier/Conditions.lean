import GroupOptimization.Verifier.Triangle

/-!
# Conditions to check on a candidate tree

A system of integer potential differences with a common positive
scale tests each separation. This permits the use of rational linear
solves. The scales and potentials need not be part of the certificate.
-/

namespace GroupOptimization.Verifier

open StarRefinement Polyhedra LaminarTrees
open private label_at_end from GroupOptimization.TU.StarRefinement

variable {T : SumTree} {l : Link} {n : ℕ}

def Cut (T : SumTree) (l : Link) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ u : Vector, ∀ k ∈ T.links,
    u k.left - u k.right = (q : ℤ) * (if k.id = l.id then 1 else 0)

structure Conditions (T : SumTree) (n : ℕ) : Prop where
  bags : (T.bags.map Bag.id).Nodup
  links : (T.links.map Link.id).Nodup
  inj : ∀ b ∈ T.bags, Function.Injective b.label
  small : ∀ b ∈ T.bags, Small b.rep
  overlap : ∀ b ∈ T.bags, ∀ c ∈ T.bags, b.id ≠ c.id → ∀ a ∈ b.labels, a ∈ c.labels →
    ∃ l ∈ T.links, Joins l b.id c.id ∧ a ∈ l.keys
  cut : ∀ l ∈ T.links, Cut T l
  length : ∀ l ∈ T.links, l.keys.length ≤ 3
  fresh : ∀ l ∈ T.links, ∀ a ∈ l.keys, n ≤ a
  line : ∀ l ∈ T.links, 2 ≤ l.keys.length → Line T l

theorem Conditions.shape (h : Conditions T n) : Shape T n := by
  refine ⟨fun _ hb _ hc ↦ List.inj_on_of_nodup_map h.bags hb hc, h.inj,
    fun _ hb ↦ (h.small _ hb).valid, h.overlap, ?_, h.length, h.fresh,
    fun _ hl he ↦ (h.line _ hl he).toggle⟩
  intro l hl
  obtain ⟨q,hq,u,hu⟩ := h.cut _ hl
  have h₀ : u l.left ≠ u l.right := by
    have hh := hu l hl
    simp only [mul_one,↓reduceIte] at hh
    omega
  refine ⟨fun a ↦ decide (u l.left = u a), by simp [h₀], ?_⟩
  intro k hk hn
  have he : k.id ≠ l.id := fun ha ↦ hn (List.inj_on_of_nodup_map h.links hk hl ha)
  have hh := hu k hk
  simp only [ite_eq_right he,mul_zero,sub_eq_zero] at hh
  simp [hh]

theorem cut_of_topology (h : T.topology) (hl : l ∈ T.links) : Cut T l := by
  classical
  let ls := T.links.filter fun k ↦ k.id != l.id
  let u (a : ℕ) : ℤ := if joined ls l.left a then 1 else 0
  refine ⟨1,by decide,u,fun k hk ↦ ?_⟩
  by_cases he : k.id = l.id
  · obtain rfl : k = l := List.inj_on_of_nodup_map h.2.2.1 hk hl he
    have hr : joined ls k.left k.left := .refl _
    have hn : ¬joined ls k.left k.right := (h.2.2.2.1 _ hl).2.2
    simp [u, hr, hn]
  have hj : joined ls k.left k.right :=
    .rel _ _ ⟨k,List.mem_filter.mpr ⟨hk,by simp [he]⟩,rfl,rfl⟩
  have heq : joined ls l.left k.left ↔ joined ls l.left k.right :=
    ⟨fun ht ↦ .trans _ _ _ ht hj,fun ht ↦ .trans _ _ _ ht (.symm _ _ hj)⟩
  simp [u,heq,he]

theorem overlap_of_labelling (h : T.labelling n) {b c : Bag} (hb : b ∈ T.bags)
    (hc : c ∈ T.bags) (hi : b.id ≠ c.id) {a : ℕ} (ha : a ∈ b.labels) (ha' : a ∈ c.labels) :
    ∃ l ∈ T.links, Joins l b.id c.id ∧ a ∈ l.keys := by
  have hn : n ≤ a := le_of_not_gt fun hh ↦
    hi (congrArg Bag.id ((h.2.1 ⟨a,hh⟩).unique ⟨hb,ha⟩ ⟨hc,ha'⟩))
  obtain ⟨l,hl,hj,hk⟩ := (h.2.2.2.2 b hb a hn).mp ha
  have hm := label_at_end h hc hl hk ha'
  refine ⟨l,hl,?_,hk⟩
  unfold Link.incident at hj hm
  unfold Joins
  grind

theorem permitted_length (h : T.proper n) (hl : l ∈ T.links) :
    l.keys.length = 0 ∨ l.keys.length = 1 ∨ l.keys.length = 3 := by
  obtain ⟨b,hb,hi⟩ := List.mem_map.mp (h.1.2.2.2.1 _ hl).1
  obtain ⟨_,_,he⟩ := h.2.2.1 _ hb
  have hh := he l hl (.inl hi)
  simp only [ProperEnd] at hh
  split at hh <;> first | exact hh.elim | omega

theorem conditions_ok {k : ℕ} {A : Mat ℤ k n} {o : Output} (ho : o.Correct A) :
    Conditions o.tree n := by
  obtain ⟨_,_,h,_,_⟩ := ho.2.2.1
  refine ⟨h.1.2.1, h.1.2.2.1, fun b hb ↦ (h.2.1.1 b hb).1, ?_,
    fun _ hb _ hc hi _ ha ha' ↦ overlap_of_labelling h.2.1 hb hc hi ha ha',
    fun _ hl ↦ cut_of_topology h.1 hl, ?_, h.2.1.2.2.2.1, ?_⟩
  · intro b hb
    obtain ⟨_,hs⟩ := spec_at ho hb
    exact small_of_spec hs
  · intro l hl
    have := permitted_length h hl
    omega
  intro l hl he
  have := permitted_length h hl
  exact common_line ho hl (by omega)

end GroupOptimization.Verifier
