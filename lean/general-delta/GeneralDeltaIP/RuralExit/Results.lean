import GeneralDeltaChallenges.RuralExit
import GeneralDeltaIP.WallGraphSector.Results
import GroupOptimization.Digraph.Menger

/-! # Reading the four exits from a directed linkage -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open DirectedPaths WallGraph Finset
open scoped Classical

variable {E V : Type} {a b : E → V} {H : Set E} {A X Z : Set V} {q : Fin 3 → V}

private def sites (l : List (Option V)) : Set V := {v | some v ∈ l}

private theorem physical (u : V) (l : List (Option V))
    (chain : (some u :: l).IsChain (exitGraph a b H A X q).Adj) (hu : u ∈ A) :
    let R := sites (some u :: l)
    R ⊆ A ∧ Tied a b H R ∧ R ∩ X ⊆ {u} := by
  induction l generalizing u with
  | nil =>
    have eq : sites [some u] = {u} := by ext; simp [sites]
    dsimp only
    rw [eq]
    refine ⟨Set.singleton_subset_iff.mpr hu,?_,Set.inter_subset_left⟩
    rintro _ _ _ rfl _ rfl
    rfl
  | cons z l ih =>
    obtain ⟨step,rest⟩ := List.isChain_cons_cons.mp chain
    cases z with
    | none => exact False.elim step
    | some v =>
      change v ∈ A \ X ∧ Adj a b H u v at step
      obtain ⟨sub,tied,only⟩ := ih v rest step.1.1
      have eq : sites (some u :: some v :: l) = insert u (sites (some v :: l)) := by
        ext; simp [sites]
      dsimp only
      rw [eq]
      refine ⟨Set.insert_subset hu sub,tied.adjoin
        (show v ∈ sites (some v :: l) from List.mem_cons_self) step.2.flip,?_⟩
      rintro w ⟨rfl | hw,wx⟩
      · rfl
      have same : w = v := only ⟨hw,wx⟩
      exact (step.1.2 (same ▸ wx)).elim

private theorem fromSource (P : DirPath (exitGraph a b H A X q))
    (first : P.start = none) (last : P.finish ∈ some '' Z) :
    ∃ u ∈ X \ Set.range q, ∃ l, P.verts = none :: some u :: l := by
  rcases P with ⟨⟨_ | ⟨z,l⟩, ne, chain⟩, _⟩
  · exact (ne rfl).elim
  change z = none at first
  subst z
  cases l with
  | nil =>
    change none ∈ some '' Z at last
    simp at last
  | cons z l =>
    have step := (List.isChain_cons_cons.mp chain).1
    cases z with
    | none => exact False.elim step
    | some u => exact ⟨u,step,l,rfl⟩

private theorem readPath (P : DirPath (exitGraph a b H A X q))
    (u : V) (inside : X ⊆ A) (hu : u ∈ X) (last : P.finish ∈ some '' Z)
    (first : P.start = some u ∨ ∃ l, P.verts = none :: some u :: l) :
    let R := sites P.verts
    R ⊆ A ∧ Tied a b H R ∧ R ∩ X = {u} ∧ (R ∩ Z).Nonempty := by
  obtain ⟨y,hy,eq⟩ := last
  have hit : some y ∈ P.verts := eq.symm ▸ (show P.finish ∈ P.verts from List.getLast_mem _)
  have dest : (sites P.verts ∩ Z).Nonempty := ⟨y,hit,hy⟩
  obtain ⟨l,vertices,chain⟩ : ∃ l, sites P.verts = sites (some u :: l) ∧
      (some u :: l).IsChain (exitGraph a b H A X q).Adj := by
    rcases first with head | ⟨l,hl⟩
    · rcases P with ⟨⟨_ | ⟨z,l⟩, ne, chain⟩, _⟩
      · exact (ne rfl).elim
      change z = some u at head
      subst z
      exact ⟨l,rfl,chain⟩
    have chain := P.chain
    rw [hl] at chain ⊢
    exact ⟨l,by ext; simp [sites],(List.isChain_cons_cons.mp chain).2⟩
  dsimp only
  rw [vertices] at dest ⊢
  obtain ⟨sub,tied,only⟩ := physical u l chain (inside hu)
  exact ⟨sub,tied,Set.Subset.antisymm only
    (Set.singleton_subset_iff.mpr ⟨List.mem_cons_self,hu⟩),dest⟩

theorem readExits : ReadExits := by
  intro E V _ a b H A Z X q inside sub inj L left right
  let p : Fin 4 → Option V := Fin.cons none (some ∘ q)
  have pinj : Function.Injective p := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [p,inj.eq_iff]
  have pick (i) : ∃ j, (L.paths j).start = p i := by
    have mem : p i ∈ L.starts := by
      change p i ∈ (L.starts : Set (Option V))
      rw [left]
      cases i using Fin.cases with
      | zero => exact Set.mem_insert _ _
      | succ j => exact Or.inr ⟨q j,Set.mem_range_self j,by simp [p]⟩
    obtain ⟨j,_,eq⟩ := mem_image.mp mem
    exact ⟨j,eq⟩
  choose f hf using pick
  have finj : Function.Injective f := by
    intro i j eq
    apply pinj
    rw [← hf,← hf,eq]
  have dest (i) : (L.paths (f i)).finish ∈ some '' Z :=
    right (mem_image_of_mem _ (mem_univ _))
  obtain ⟨x,hx,l,verts⟩ := fromSource _ (hf 0) (dest 0)
  refine ⟨x,hx,fun i ↦ sites (L.paths (f i)).verts,?_,?_⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun v hv hw ↦ L.disjoint (finj.ne ne) hv hw
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    exact readPath _ x inside hx.1 (dest 0) (.inr ⟨l,verts⟩)
  | succ i =>
    rw [Fin.cons_succ]
    exact readPath _ (q i) inside (sub (Set.mem_range_self i)) (dest i.succ)
      (.inl (by simpa [p] using hf i.succ))

theorem augmentOf (noCut : NoCut) : Augment := by
  intro E V _ a b H A Z X q four inside big exits
  rcases linkage_or_barrier (exitGraph a b H A X q) (starts q).toFinset (some '' Z).toFinset 4 with
    ⟨L,start,stop⟩ | ⟨P,C,start,stop,_,step,small⟩
  · obtain ⟨R,dis,paths⟩ := exits
    have mem (i) : q i ∈ R i ∩ X := (paths i).2.2.1.symm ▸ Set.mem_singleton _
    have inj : Function.Injective q := by
      intro i j eq
      exact by_contra fun ne ↦ Set.disjoint_left.mp (dis ne) (mem i).1 (eq.symm ▸ (mem j).1)
    have size : (starts q).toFinset.card ≤ 4 := by
      rw [← Set.ncard_coe_finset,Set.coe_toFinset,starts]
      have h := Set.ncard_image_le (s := Set.range q) (f := some)
      rw [Set.ncard_range_of_injective inj,Nat.card_fin] at h
      exact (Set.ncard_insert_le _ _).trans (by omega)
    have all := eq_of_subset_of_card_le start (size.trans L.card_starts.ge)
    have sub : Set.range q ⊆ X := by
      rintro _ ⟨i,rfl⟩
      exact (mem i).2
    exact readExits a b H A Z X q inside sub inj L (by rw [all,Set.coe_toFinset])
      (fun _ hz ↦ Set.mem_toFinset.mp (stop hz))
  apply False.elim
  apply small.not_ge
  exact noCut a b H A Z X q four inside big exits P C
    (fun _ h ↦ start (Set.mem_toFinset.mpr h))
    (Set.disjoint_left.mpr fun _ h g ↦ disjoint_left.mp stop h (Set.mem_toFinset.mpr g)) step

end GroupOptimization.GeneralDeltaIP.Rural
