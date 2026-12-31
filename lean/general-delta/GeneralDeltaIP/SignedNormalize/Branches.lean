import GeneralDeltaIP.SignedNormalize.Basic

/-! # Switching on the left and combining pairs of branches -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed.Normalizing

open Function
open scoped Classical

variable {V I K R : Type} {G J : Net V} {B : I → Set V} {S : Set V}
    {H : R → Net V} {p : R → V → ZMod 2}

theorem connect (h : Connected J S)
    (edges : ∀ x ∈ S, ∀ y ∈ S, ∀ b, J.adj x y b → G.adj x y 0) :
    Connected G.clean S := by
  intro x hx y hy
  have reach := (h x hx y hy).reaches
  clear hy
  induction reach with
  | refl => exact Joined.refl hx
  | @tail u v _ step ih =>
    obtain ⟨⟨a,adj⟩,mem⟩ := step
    exact ih.extend (b := 0) ⟨edges u ih.right v mem a adj,rfl⟩ mem

/-- A constant change on a branch preserves its common zero connections. -/
theorem change (sub : J.Sub G) (conn : Connected J S)
    (line : ∀ x y b, J.adj x y b → ∀ β, ((H β).shift (p β)).adj x y 0)
    (q : R → V → ZMod 2) (c : R → ZMod 2)
    (constant : ∀ β, ∀ x ∈ S, q β x = p β x + c β) :
    Connected (common G H q).clean S := by
  apply connect conn
  intro x hx y hy b edge
  refine ⟨rfl,⟨b,sub edge⟩,fun β ↦ ?_⟩
  change (H β).adj x y (q β x + 0 + q β y)
  rw [constant β x hx,constant β y hy,
    (by decide : ∀ u v a : ZMod 2, u + a + 0 + (v + a) = u + 0 + v) (p β x) (p β y)]
  exact line x y b edge β

theorem branches (full : Full G B) (sub : J.Sub G) (conn : ∀ i, Connected J (B i))
    (line : ∀ x y b, J.adj x y b → ∀ β, ((H β).shift (p β)).adj x y 0)
    (l r : K ↪ I) (ne : ∀ i j, l i ≠ r j) (c : R → ZMod 2)
    (cross : ∀ i j, ∃ x ∈ B (l i), ∃ y ∈ B (r j), (∃ b, G.adj x y b) ∧
      ∀ β, ((H β).shift (p β)).adj x y (c β)) :
    ∃ q, Model (common G H q) (fun i ↦ B (l i) ∪ B (r i)) := by
  let L := ⋃ i, B (l i)
  let q := fun β x ↦ p β x + if x ∈ L then c β else 0
  have dis (i j) := full.2.1 (ne i j)
  have left (i : K) (β) (x) (hx : x ∈ B (l i)) : q β x = p β x + c β := by
    have mem : x ∈ L := Set.mem_iUnion.mpr ⟨i,hx⟩
    simp only [q,ite_eq_left mem]
  have right (i : K) (β) (y) (hy : y ∈ B (r i)) : q β y = p β y + 0 := by
    have out : y ∉ L := by
      intro mem
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp mem
      exact Set.disjoint_left.mp (dis j i) hj hy
    simp only [q,ite_eq_right out]
  have join (i j : K) : Joins (common G H q) (B (l i)) (B (r j)) 0 := by
    obtain ⟨x,hx,y,hy,adj,bits⟩ := cross i j
    refine ⟨x,hx,y,hy,rfl,adj,fun β ↦ ?_⟩
    change (H β).adj x y (q β x + 0 + q β y)
    rw [left i β x hx,right j β y hy,add_zero,add_zero]
    exact bits β
  refine ⟨q,?_⟩
  constructor
  · intro i
    exact (full.1 _).mono Set.subset_union_left
  · intro i j different
    exact Disjoint.sup_left
      (Disjoint.sup_right (full.2.1 (l.injective.ne different)) (dis i j))
      (Disjoint.sup_right (dis j i).symm (full.2.1 (r.injective.ne different)))
  · intro i
    obtain ⟨x,hx,y,hy,edge⟩ := join i i
    exact (change sub (conn _) line q c (left i)).join
      (change sub (conn _) line q (fun _ ↦ 0) (right i)) (c := 0)
      ⟨x,hx,y,hy,edge,rfl⟩
  · intro i j _
    obtain ⟨x,hx,y,hy,edge⟩ := join i j
    exact ⟨x,.inl hx,y,.inr hy,edge⟩

end GroupOptimization.GeneralDeltaIP.Signed.Normalizing
