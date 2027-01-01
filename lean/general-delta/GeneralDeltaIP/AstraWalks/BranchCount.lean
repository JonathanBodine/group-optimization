import GeneralDeltaIP.AstraWalks.EndpointSite
import GeneralDeltaIP.AstraWalks.SparseCycles

/-! # Counting contacts, including extended terminal arms -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
variable {S Z D : Finset (Place V I P)} {w u v : Place V I P}
  {ξ : ℕ} {e : Link f p} {A B : Finset (Place V I P)}

theorem no_final [Fintype V]
    (a : Sum.inl x ∈ topDom (walkGraph f p) S Z D)
    (b : Sum.inl y ∈ topDom (walkGraph f p) S Z D)
    (l : region f p S Z (.inl x) (origin f p e))
    (r : region f p S Z (.inl x) (target f p e))
    (t : ∀ u ∈ A, region f p S Z (.inl y) u) (ne : x ≠ y) :
    Disjoint (extra f p e) (ground A) := by
  apply disjoint_left.mpr
  intro v m n
  obtain ⟨c,h⟩ := (mem_filter.mp n).2
  have d := t _ h
  rcases end_reached (e := e) (s := (v,c)) m with g|g
  · exact ne (Sum.inl.inj (topDom_unique a b l (Dom.prev d l.1 g (by simp))))
  exact ne (Sum.inl.inj (topDom_unique a b r (Dom.prev d r.1 g (by simp))))

variable {J : Type} [Fintype J] [Fintype V] [Fintype I]

theorem branch_count (pack : FewCycles f q) (w : J → Node I P)
    (e : J → Link f p) (A B : J → Finset (Place V I P))
    (inj : Function.Injective w) (sep : Pairwise fun i j ↦ Disjoint (extra f p (e i)) (extra f p (e j)))
    (top : ∀ i, Sum.inl (w i) ∈ topDom (walkGraph f p) S Z D)
    (l : ∀ i, Branch f p S Z D (.inl (w i)) (origin f p (e i)) (A i))
    (r : ∀ i, Branch f p S Z D (.inl (w i)) (target f p (e i)) (B i)) :
    Fintype.card J ≤ 7*q := by
  let root (i : J) : Place V I P := .inl (w i)
  let hit (R : Finset (Place V I P)) :=
    univ.filter fun j ↦ Signs.flip (root j) ∉ R ∧ touches f p S Z R (root j)
  let charge (i) := univ.filter fun j ↦ region f p S Z (root j) (Signs.flip (root i))
  let F (i) := charge i ∪ (hit (A i) ∪ hit (B i))
  have light {v x R} (a : Branch f p S Z D v x R) : (hit R).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨_,ni,ti⟩ := mem_filter.mp hi
    obtain ⟨_,nj,tj⟩ := mem_filter.mp hj
    exact inj (Sum.inl.inj (a.unique _ (top i) _ (top j) ni nj ti tj))
  have small (i) : (F i).card ≤ 3 := by
    have single : (charge i).card ≤ 1 := by
      apply card_le_one.mpr
      intro u a v b
      exact inj (Sum.inl.inj (topDom_unique (top u) (top v) (mem_filter.mp a).2 (mem_filter.mp b).2))
    exact (card_union_le _ _).trans (Nat.add_le_add single
      ((card_union_le _ _).trans (Nat.add_le_add (light (l i)) (light (r i)))))
  have dom (i) (x) (t : x ∈ A i ∪ B i) : region f p S Z (root i) x :=
    (mem_union.mp t).elim ((l i).dom x) ((r i).dom x)
  have last (i j : J) (ne : i ≠ j) :
      Disjoint (extra f p (e i)) (ground (A j ∪ B j)) :=
    no_final (top i) (top j) ((l i).dom _ (l i).last) ((r i).dom _ (r i).last) (dom j)
      (fun h ↦ ne (inj h))
  refine sparse_cycles pack F small _ (fun i ↦ arm_negative (l i) (r i)) ?_
  intro i j ne ni nj
  apply Disjoint.mono within_sub within_sub
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  refine ⟨⟨?_,(last j i ne.symm).symm⟩,last i j ne,sep ne⟩
  apply disjoint_left.mpr
  intro v m n
  obtain ⟨g,hg⟩ := (mem_filter.mp m).2
  obtain ⟨k,hk⟩ := (mem_filter.mp n).2
  have diff : g ≠ k := by
    rintro rfl
    exact ne (inj (Sum.inl.inj (topDom_unique (top i) (top j) (dom i _ hg) (dom j _ hk))))
  have eq : Signs.flip (Sum.inr (v,g) : Place V I P) = .inr (v,k) := by
    cases g <;> cases k <;> first | rfl | exact (diff rfl).elim
  have out : Signs.flip (root j) ∉ A i ∪ B i :=
    fun h ↦ ni (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,dom i _ h⟩))
  have opp : region f p S Z (root j) (Signs.flip (.inr (v,g))) := by rw [eq]; exact dom j _ hk
  apply nj
  refine mem_union_right _ ?_
  rcases mem_union.mp hg with m|m
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,mt (mem_union_left _) out,_,m,opp⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mt (mem_union_right _) out,_,m,opp⟩)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports