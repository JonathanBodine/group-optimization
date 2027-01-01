import GeneralDeltaIP.Paper2.TUDisplays

/-! # Choosing a common orientation for a signed triangle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Assembly

open Matrix Polyhedra StarRefinement LaminarTrees
open scoped Classical

open private triangle_line from GroupOptimization.TU.LaminarTreeAlg

variable {n : ℕ} {o : Output}

theorem Valid.slot (h : Valid o n) (i : Index o) {l : Link} (hl : l ∈ o.tree.links)
    (hi : l.incident (bag o i).id) {a : ℕ} (ha : a ∈ l.keys) :
    ∃ k, (bag o i).label k = a :=
  (h.proper.2.1.2.2.2.2 _ (bag_mem o i) a
    (h.proper.2.1.2.2.2.1 l hl a ha)).mpr ⟨l,hl,hi,ha⟩

theorem Valid.arity (h : Valid o n) (i : Index o) {l : Link} (hl : l ∈ o.tree.links)
    (hi : l.incident (bag o i).id) :
    l.keys.length ≤ 1 ∨ l.keys.length = 3 := by
  obtain ⟨_,_,_,ends,_⟩ := (h.spec i).2
  have hp := ends l hl hi
  unfold ProperEnd at hp
  dsimp only at hp
  split at hp <;> first | contradiction | omega

def axis (o : Output) (i : Index o) (l : Link) (a : ℕ) : ℤ :=
  if a ∈ l.keys then
    ∑ k, if (bag o i).label k = a then signed ((bag o i).neg k) 1 else 0
  else 0

theorem Valid.axis_on (h : Valid o n) (i : Index o) (l : Link) (k : Fin (bag o i).edges)
    (hk : k ∈ keys o i l) :
    axis o i l ((bag o i).label k) = signed ((bag o i).neg k) 1 := by
  change (bag o i).label k ∈ l.keys at hk
  simp [axis,hk,(h.injective i).eq_iff]

theorem Valid.axis_unit (h : Valid o n) (i : Index o) {l : Link} (hl : l ∈ o.tree.links)
    (hi : l.incident (bag o i).id) {a : ℕ} (ha : a ∈ l.keys) :
    axis o i l a = 1 ∨ axis o i l a = -1 := by
  obtain ⟨k,rfl⟩ := h.slot i hl hi ha
  rw [h.axis_on i l k ha]
  unfold signed
  split <;> simp

theorem Valid.annihilate (h : Valid o n) {i j : Index o} {l : Link}
    (hl : l ∈ o.tree.links) (hi : (bag o i).id = l.left) (hj : (bag o j).id = l.right)
    (len : l.keys.length = 3) :
    (data o i).matrix *ᵥ reading o i (axis o i l) = 0 ∧
    (data o j).matrix *ᵥ reading o j (axis o i l) = 0 := by
  have shape : reading o i (axis o i l) =
      (keys o i l).indicator (fun _ ↦ (1 : ℤ)) := by
    ext k
    by_cases hk : k ∈ keys o i l
    · simp [reading,h.axis_on i l k hk,hk,signed]
      split_ifs <;> simp
    · have off : (bag o i).label k ∉ l.keys := hk
      simp [reading,signed,axis,off,hk]
  have a := h.positive i hl (.inl hi) len
  rw [← shape] at a
  refine ⟨a,(h.allows _ _).mp ?_⟩
  apply (h.proper.2.2.2 l hl len _ (bag_mem o i) hi _ (bag_mem o j) hj (axis o i l) ?_).mp
  · exact (h.allows _ _).mpr a
  · intro v hv
    exact ite_eq_right (show v ∉ l.keys from hv)

private theorem short_eq {xs : List ℕ} (hs : xs.length ≤ 1) {a b : ℕ}
    (ha : a ∈ xs) (hb : b ∈ xs) : a = b := by
  match xs with
  | [] => contradiction
  | [c] => simp at ha hb; exact ha.trans hb.symm
  | _ :: _ :: _ => simp at hs

private theorem common {i j : Index o} {l : Link} (h : Valid o n)
    (hl : l ∈ o.tree.links) (hi : (bag o i).id = l.left) (hj : (bag o j).id = l.right) :
    ∀ a ∈ keys o j l, ∀ b ∈ keys o j l, reading o j (axis o i l) a =
      reading o j (axis o i l) b := by
  rcases h.arity j hl (.inr hj) with short|len
  · intro a ha b hb
    rw [h.injective j (short_eq short ha hb)]
  obtain ⟨M,hm,_,ends,_⟩ := (h.spec j).2
  have ep := ends l hl (.inr hj)
  simp only [ProperEnd,len] at ep
  refine (triangle_line hm ep.2.1 (h.positive j hl (.inr hj) len) ?_).mp
    (h.annihilate hl hi hj len).2
  intro k hk
  have off : (bag o j).label k ∉ l.keys := hk
  simp [reading,signed,axis,off]

theorem Valid.opposition (h : Valid o n) : Opposition o := by
  intro l hl i j hi hj
  by_cases he : (keys o j l).Nonempty
  · obtain ⟨t,ht⟩ := he
    let u := reading o j (axis o i l) t
    have hu : u = 1 ∨ u = -1 := by
      rcases h.axis_unit i hl (.inl hi) (a := (bag o j).label t) ht with e|e <;>
        simp [u,reading,e,signed]
    refine ⟨-u,by omega,?_⟩
    intro x a b ha heq
    have hb : b ∈ keys o j l := by
      change (bag o j).label b ∈ l.keys
      rw [← heq]
      exact ha
    have e := common h hl hi hj t ht b hb
    change u = signed ((bag o j).neg b) (axis o i l ((bag o j).label b)) at e
    rw [← heq, h.axis_on i l a ha] at e
    rw [e]
    simp only [reading,heq,signed]
    split_ifs <;> ring
  · refine ⟨1,.inl rfl,?_⟩
    intro x a b ha heq
    exact (he ⟨b,show (bag o j).label b ∈ l.keys by rw [← heq]; exact ha⟩).elim

end GroupOptimization.GeneralDeltaIP.Paper.S2.Assembly
