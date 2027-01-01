import GeneralDeltaIP.Paper3.WallSmall

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations WallGraph Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall Tracks
open scoped Classical

/-!
## Shrinking a coarse apex set

Classify disjoint compasses by the exact set of deleted vertices adjacent to
their open rooms. Equal classes of size p force fewer than p−1 common
neighbors by a complete bipartite minor. All other vertices can be restored.
-/

open Finset

variable {E V : Type} {a b : E → V} {X : Set E} {D F : Set V} {g r : ℕ}

def contactsOf (R : Drawing a b X g) (D : Set V) :=
  {v ∈ D | linkedTo a b (room R D) v}

theorem sharedApex {m : ℕ} [Fintype V] (A : Fin (m+1) → Set V)
    (miss : ¬ CliqueModel a b (m+1))
    (dis : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (live : ∀ i, (A i).Nonempty) (conn : ∀ i, Tied a b Set.univ (A i))
    (off : ∀ i, Disjoint (A i) F) (hit : ∀ i, ∀ v ∈ F, linkedTo a b (A i) v) :
    F.ncard < Nat.choose (m+1) 2 := by
  by_contra! large
  have bound : m ≤ F.ncard := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right] at large
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card F by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact bound)
  let B : Fin (m+1) → Set V :=
    Fin.cons (A 0) fun i : Fin m ↦ insert (e i).val (A i.succ)
  have here (i : Fin m) : B i.succ = insert (e i).val (A i.succ) := Fin.cons_succ ..
  have keep (i) : A i ⊆ B i := by
    cases i using Fin.cases with
    | zero => exact Set.Subset.rfl
    | succ i => rw [here]; exact Set.subset_insert _ _
  have avoid (i j : Fin (m+1)) (ne : i ≠ j) : Disjoint (A i) (B j) := by
    cases j using Fin.cases with
    | zero => exact dis ne
    | succ j =>
      rw [here]
      exact Set.disjoint_left.mpr fun x hx h ↦ h.elim
        (fun eq ↦ Set.disjoint_left.mp (off i) hx (eq.symm ▸ (e j).property))
        (Set.disjoint_left.mp (dis ne) hx)
  apply miss
  refine ⟨B,fun i ↦ (live i).mono (keep i),?_,?_,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro v vi vj
    cases i using Fin.cases with
    | zero => exact Set.disjoint_left.mp (avoid _ _ ne) vi vj
    | succ i =>
      rw [here] at vi
      rcases vi with rfl | vi
      · cases j using Fin.cases with
        | zero => exact Set.disjoint_left.mp (off 0) vj (e i).property
        | succ j =>
          rw [here] at vj
          rcases vj with eq | vj
          · exact ne (congrArg Fin.succ (e.injective (Subtype.ext eq)))
          exact Set.disjoint_left.mp (off _) vj (e i).property
      exact Set.disjoint_left.mp (avoid _ _ ne) vi vj
  · intro i
    cases i using Fin.cases with
    | zero => exact conn 0
    | succ i =>
      rw [here]
      obtain ⟨x,hx,edge⟩ := hit i.succ _ (e i).property
      exact (conn _).adjoin hx edge.flip
  intro i j ne
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ j =>
      obtain ⟨x,hx,edge⟩ := hit 0 _ (e j).property
      rw [here]
      exact ⟨_,keep _ hx,_,.inl rfl,edge.flip⟩
  | succ i =>
    obtain ⟨x,hx,edge⟩ := hit j _ (e i).property
    rw [here]
    exact ⟨_,.inl rfl,_,keep _ hx,edge⟩

theorem restoreYard (R : Drawing a b X g) (high : 3 ≤ g) (odd : g%2 = 1)
    (clear : Disjoint (Set.range R.nodes) D) (eq : contactsOf R D = F) :
    yard R F = yard R D := by
  subst F
  have sub : contactsOf R D ⊆ D := fun _ h ↦ h.1
  have old := shortGround a b X g R D high odd clear
  have fresh := shortGround a b X g R _ high odd (clear.mono_right sub)
  apply congrArg (outline R ∪ ·)
  apply Set.Subset.antisymm
  · apply fresh.comp.least _ old.comp.contains
    intro u hu v hv edge
    exact old.comp.extend u hu v (fun h ↦ hv (h.imp
      (fun del ↦ ⟨del,u,hu,edge.flip⟩) id)) edge
  apply old.comp.least _ fresh.comp.contains
  exact fun u hu v hv ↦ fresh.comp.extend u hu v (fun h ↦ hv (h.imp (fun h ↦ sub h) id))

/-- Confinement is stable under taking any intermediate wall. -/
theorem confinedDivides (W : Drawing a b X r) (R : Drawing a b X g)
    (base : Grounded R D) (inside : Set.range R.nodes ⊆ Set.range W.nodes)
    (bound : Confined W R D) : Divides W R D := by
  intro u hu v hv path
  by_contra out
  have away : v ∈ (D ∪ outline R)ᶜ :=
    fun h ↦ h.elim hv.2 (fun h ↦ out (onWall R h))
  apply out
  refine bound ⟨.inr ?_,hv.1⟩
  rcases path with ⟨e,_,edge⟩ | ⟨S,off,tied,⟨x,hx,first⟩,y,hy,last⟩
  · exact base.comp.extend _ (base.comp.contains hu) _ away ⟨e,trivial,edge⟩
  have free : S ⊆ (D ∪ outline R)ᶜ := by
    intro z hz h
    exact off hz (h.elim Or.inr fun hh ↦ .inl (inside (onWall R hh)))
  have through : S ⊆ room R D := tied.closed _ hx
    (base.comp.extend _ (base.comp.contains hu) _ (free hx) first)
    (fun i _ hi j hj ↦ base.comp.extend i hi j (free hj))
  exact base.comp.extend y (through hy) v away last.flip

theorem colorClass {I : Type} [Fintype I] [Fintype V] (B : I → Set V)
    (sub : ∀ i, B i ⊆ D) (n : ℕ) (many : 2^D.ncard*n ≤ Fintype.card I) :
    ∃ (F : Set V) (e : Fin n ↪ I), F ⊆ D ∧ ∀ i, B (e i) = F := by
  have bound : D.toFinset.powerset.card * n ≤ (univ : Finset I).card := by
    rw [card_powerset,card_univ]
    simpa only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using many
  obtain ⟨T,ht,size⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := fun i ↦ (B i).toFinset)
    (fun i _ ↦ mem_powerset.mpr (Set.toFinset_subset_toFinset.mpr (sub i)))
    (powerset_nonempty _) bound
  let Q := (univ : Finset I).filter fun i ↦ (B i).toFinset = T
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card Q by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact size)
  refine ⟨T,⟨fun i ↦ (e i).val,fun _ _ h ↦ e.injective (Subtype.ext h)⟩,
    fun _ h ↦ Set.mem_toFinset.mp (mem_powerset.mp ht h),?_⟩
  intro i
  change B (e i).val = _
  rw [← (mem_filter.mp (e i).property).2, Set.coe_toFinset]

end GroupOptimization.GeneralDeltaIP.Paper.S3
