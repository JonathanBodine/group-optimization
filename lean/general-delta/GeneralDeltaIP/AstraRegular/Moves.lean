import GeneralDeltaIP.Paper2.TUGreedy
import GeneralDeltaIP.AstraRegular.Preserve

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Tree

open Set BinaryMatroids TriangleSums TableauTests Paper.S2.Greedy
open private Cut Cut.swap Cut.move Minority Minority.rank_eq circuit_of_three rank_le_card
  from GroupOptimization.TU.TriangleUnsplitting
open private terminal from GeneralDeltaIP.Paper2.TUGreedy

variable {α : Type} [Fintype α] {M : Matroid α} {S : Set (Set α)}
    {X Y T : Set α} {p q : Set α × Set α}

private def ThreeCut (M : Matroid α) (X Y : Set α) :=
  rank M X + rank M Y = rank M M.E + 2 ∧ 4 ≤ rank M X ∧ 4 ≤ rank M Y

omit [Fintype α] in
private theorem ThreeCut.swap (h : ThreeCut M X Y) : ThreeCut M Y X :=
  ⟨(Nat.add_comm ..).trans h.1,h.2.2,h.2.1⟩

private theorem stable_three (conn : Reduced M) (X Y : Set α) (cut : Cut M X Y)
    (h : ThreeCut M X Y) (e : α) (he : e ∈ Y) (eq : rank M (insert e X) = rank M X) :
    ThreeCut M (insert e X) (Y \ {e}) := by
  obtain ⟨sum,left,right⟩ := h
  have next := Cut.move cut he
  have le := rank_mono M (sdiff_subset : Y \ {e} ⊆ Y)
  have drop := rank_submod M (Y \ {e}) {e}
  rw [sdiff_union_of_subset (singleton_subset_iff.mpr he)] at drop
  have one := rank_le_card M {e}
  rw [ncard_singleton] at one
  have same : rank M (Y \ {e}) = rank M Y := by
    by_contra ne
    have con : connectivity M (insert e X) = 1 := by
      unfold connectivity
      rw [← next.2,eq]
      omega
    have a : 2 ≤ rank M (insert e X) := by omega
    have b : 2 ≤ rank M (M.E \ insert e X) := by rw [← next.2]; omega
    exact conn.2 _ ⟨⟨next.1,a.trans (rank_le_card M _),b.trans (rank_le_card M _),
      by omega⟩,by omega⟩ a b
  unfold ThreeCut
  rw [same,eq]
  exact ⟨sum,left,right⟩

private theorem transfer (conn : Reduced M) (cut : Cut M X Y) (h : ThreeCut M X Y)
    (hc : M.IsCircuit T) {e : α} (he : Minority T X Y e) :
    Cut M (insert e X) (Y \ {e}) ∧ ThreeCut M (insert e X) (Y \ {e}) ∧
      rank M (insert e X) = rank M X ∧ rank M (Y \ {e}) = rank M Y := by
  have eq := Minority.rank_eq he hc
  have new := stable_three conn X Y cut h e he.2.1 eq
  exact ⟨Cut.move cut he.2.1,new,eq,by have := h.1; have := new.1; omega⟩

private theorem invariant (fam : IsVirtualSeparatorFamily M S) (conn : Reduced M)
    (sep : IsExactSeparation 3 M X) (hx : 4 ≤ rank M X) (hy : 4 ≤ rank M (M.E \ X))
    (reach : Relation.ReflTransGen (Move S) (X,M.E \ X) p) :
    Cut M p.1 p.2 ∧ ThreeCut M p.1 p.2 ∧
    rank M p.1 = rank M X ∧ rank M p.2 = rank M (M.E \ X) := by
  induction reach with
  | refl =>
    have h := sep.2
    unfold connectivity at h
    exact ⟨⟨sep.1.1,rfl⟩,⟨by dsimp; omega,hx,hy⟩,rfl,rfl⟩
  | tail _ step ih =>
    obtain ⟨cut,bounds,left,right⟩ := ih
    obtain ⟨T,ht,hc,e,he,h|h⟩ := step
    · obtain ⟨c,b,u,v⟩ := transfer conn cut bounds (circuit_of_three fam ht hc) ⟨he,h.1,h.2.1⟩
      rw [h.2.2]
      exact ⟨c,b,u.trans left,v.trans right⟩
    · obtain ⟨c,b,u,v⟩ := transfer conn (Cut.swap cut) (ThreeCut.swap bounds) (circuit_of_three fam ht hc)
        ⟨he,h.1,h.2.1⟩
      rw [h.2.2]
      exact ⟨Cut.swap c,ThreeCut.swap b,v.trans left,u.trans right⟩

theorem threeMoves : ThreeMoves := by
  classical
  intro α _ M S fam conn X sep hx hy
  let reach := Relation.ReflTransGen (Move S) (X,M.E \ X)
  have inv := fun p (hp : reach p) ↦ invariant fam conn sep hx hy hp
  constructor
  · have exists_count : ∃ n, ∃ p, reach p ∧ (remaining S p).ncard = n :=
      ⟨_,_,.refl,rfl⟩
    obtain ⟨p,hp,eq⟩ := Nat.find_spec exists_count
    have cut := (inv p hp).1
    refine ⟨p,hp,(terminal fam cut).mpr ?_⟩
    rintro ⟨q,hq⟩
    have le : Nat.find exists_count ≤ (remaining S q).ncard :=
      Nat.find_min' exists_count ⟨q,hp.tail hq,rfl⟩
    have := decreases fam cut hq
    omega
  intro p hp
  obtain ⟨cut,bounds,left,right⟩ := inv p hp
  have cl := bounds.2.1.trans (rank_le_card M p.1)
  have cr := bounds.2.2.trans (rank_le_card M p.2)
  have e : connectivity M p.1 = 2 := by
    unfold connectivity
    rw [← cut.2]
    have := bounds.1
    omega
  exact ⟨cut.2,⟨⟨cut.1,by omega,by rw [← cut.2]; omega,by omega⟩,by omega⟩,left,right,
    terminal fam cut,fun _ ↦ decreases fam cut⟩

theorem laws : Laws := ⟨ranks,unsplitting,threeMoves⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Tree
