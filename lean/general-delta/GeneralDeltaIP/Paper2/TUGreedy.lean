import GeneralDeltaChallenges.Paper2TUFactors
import GroupOptimization.TU.TriangleUnsplitting

/-! # Every greedy minority move preserves both ranks -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Greedy

open Set BinaryMatroids TriangleSums
open private Cut Cut.swap Cut.move Minority Minority.rank_eq position circuit_of_three
  unsplit_one TwoCut TwoCut.swap stable_two rank_le_card from GroupOptimization.TU.TriangleUnsplitting

variable {α : Type} [Fintype α] {M : Matroid α} {S : Set (Set α)}
    {X Y T : Set α} {p q : Set α × Set α}

private theorem shrink (fam : IsVirtualSeparatorFamily M S) (cut : Cut M X Y)
    (ht : T ∈ S) (hc : T.ncard = 3) {e : α} (he : Minority T X Y e) :
    remaining S (insert e X,Y \ {e}) ⊂ remaining S (X,Y) := by
  have includes : T ⊆ insert e X := by
    intro a ha
    by_cases h : a = e
    · exact .inl h
    · exact .inr (he.2.2 ⟨ha,h⟩)
  have apart (a : α) (ha : a ∈ Y) : a ∉ X := (cut.2 ▸ ha : a ∈ M.E \ X).2
  have split : T ∈ remaining S (X,Y) := by
    refine ⟨ht,hc,fun s ↦ apart _ he.2.1 (s he.1),?_⟩
    intro s
    have size := ncard_sdiff_singleton_add_one he.1
    obtain ⟨a,ha⟩ := (ncard_pos (T \ {e}).toFinite).mp (by omega)
    exact apart _ (s ha.1) (he.2.2 ha)
  refine ⟨?_,fun back ↦ (back split).2.2.1 includes⟩
  rintro U ⟨hu,cu,hx,hy⟩
  refine ⟨hu,cu,fun sub ↦ hx (sub.trans (subset_insert ..)),?_⟩
  have ne : T ≠ U := by rintro rfl; exact hx includes
  have off : e ∉ U := fun hu' ↦ disjoint_left.mp (fam.1 ht hu ne) he.1 hu'
  exact fun sub ↦ hy (fun a ha ↦ ⟨sub ha,fun eq ↦ off (mem_singleton_iff.mp eq ▸ ha)⟩)

omit [Fintype α] in
private theorem swap_remaining (X Y : Set α) : remaining S (X,Y) = remaining S (Y,X) := by
  ext T
  simp only [remaining,mem_ofPred_eq]
  tauto

theorem decreases (fam : IsVirtualSeparatorFamily M S) (cut : Cut M p.1 p.2)
    (step : Move S p q) : (remaining S q).ncard < (remaining S p).ncard := by
  apply ncard_lt_ncard _ (remaining S p).toFinite
  rcases p with ⟨X,Y⟩
  obtain ⟨T,ht,hc,e,he,h|h⟩ := step
  · rw [h.2.2]
    exact shrink fam cut ht hc ⟨he,h.1,h.2.1⟩
  · rw [h.2.2,swap_remaining,swap_remaining X Y]
    exact shrink fam (Cut.swap cut) ht hc ⟨he,h.1,h.2.1⟩

private theorem terminal (fam : IsVirtualSeparatorFamily M S) (cut : Cut M p.1 p.2) :
    Unsplit M S p.1 ↔ ¬ ∃ q, Move S p q := by
  constructor
  · rintro done ⟨q,step⟩
    have eq : remaining S p = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro T ⟨ht,hc,a,b⟩
      rcases done.2 T ht hc with x|y
      · exact a x
      · exact b (cut.2.symm ▸ y)
    have := decreases fam cut step
    simp [eq] at this
  intro halt
  refine ⟨cut.1,fun T ht hc ↦ ?_⟩
  rw [← cut.2]
  rcases position cut (fam.2 T ht).1 hc with x|y|⟨e,he⟩|⟨e,he⟩
  · exact .inl x
  · exact .inr y
  · exact (halt ⟨_,T,ht,hc,e,he.1,.inl ⟨he.2.1,he.2.2,rfl⟩⟩).elim
  · exact (halt ⟨_,T,ht,hc,e,he.1,.inr ⟨he.2.1,he.2.2,rfl⟩⟩).elim

private theorem transfer (conn : KConnected 2 M) (cut : Cut M X Y) (h : TwoCut M X Y)
    (hc : M.IsCircuit T) {e : α} (he : Minority T X Y e) :
    Cut M (insert e X) (Y \ {e}) ∧ TwoCut M (insert e X) (Y \ {e}) ∧
      rank M (insert e X) = rank M X ∧ rank M (Y \ {e}) = rank M Y := by
  have eq := Minority.rank_eq he hc
  have new := stable_two conn X Y cut h e he.2.1 eq
  exact ⟨Cut.move cut he.2.1,new,eq,by have := h.1; have := new.1; omega⟩

private theorem invariant (fam : IsVirtualSeparatorFamily M S) (conn : KConnected 2 M)
    (sep : IsExactSeparation 2 M X) (hx : 2 ≤ rank M X) (hy : 2 ≤ rank M (M.E \ X))
    (reach : Relation.ReflTransGen (Move S) (X,M.E \ X) p) :
    Cut M p.1 p.2 ∧ TwoCut M p.1 p.2 ∧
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
    · obtain ⟨c,b,u,v⟩ := transfer conn (Cut.swap cut) (TwoCut.swap bounds) (circuit_of_three fam ht hc)
        ⟨he,h.1,h.2.1⟩
      rw [h.2.2]
      exact ⟨Cut.swap c,TwoCut.swap b,v.trans left,u.trans right⟩

theorem unsplitting : Unsplitting := by
  classical
  intro α _ M S fam
  refine ⟨fun X ↦ unsplit_one fam,?_⟩
  intro conn X sep hx hy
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
  have e : connectivity M p.1 = 1 := by
    unfold connectivity
    rw [← cut.2]
    have := bounds.1
    omega
  exact ⟨cut.2,⟨⟨cut.1,cl,by rw [← cut.2]; exact cr,by omega⟩,by omega⟩,left,right,cl,cr,
    terminal fam cut,fun _ ↦ decreases fam cut⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.Greedy
