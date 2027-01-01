import GeneralDeltaIP.AstraDisk.TileAxis

/-! # The boundary traces alternate without any orientation assumptions -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {E V : Type} {a b' : E → V} {H : Set E} {t : E → Set V} {C X Y : Set V}
    {p : V → Sphere} {J : V → V → Set Sphere} {m : ℕ} {B : Squares m → Set V}
    {R T : Set (Squares m)} {U W Q : Set Sphere} {s d : Tile m} {i j : Squares m}
    {x y z : V}

lemma Axis.alternate [Finite V] {k l : Squares m}
    (f : Axis s i j k l R T) (g : NodePicture H t p J) (b : BranchGrid H t B)
    (q : SquareLoop H t p J B s Q) {u v w z : Sphere}
    (a : u ∈ Q ∩ nodeTrace H t p J (B i)) (a' : v ∈ Q ∩ nodeTrace H t p J (B j))
    (c : w ∈ Q ∩ nodeTrace H t p J (B k)) (c' : z ∈ Q ∩ nodeTrace H t p J (B l)) :
    Alternating Q u v w z := by
  have block {i R} (n : i ∉ R) :
      Disjoint (nodeTrace H t p J (B i)) (modelTrace H t p J B R) := by
    rw [← modelTrace.one]
    exact b.disjoint g (Set.disjoint_singleton_left.mpr n)
  have out (q : Squares m) (h : q = k ∨ q = l) :
      Q ∩ nodeTrace H t p J (B q) ⊆ Q \ {u,v} := by
    have sub : q ∈ insert k (insert l s.cellsᶜ) :=
      h.elim (fun e ↦ .inl e) (fun e ↦ .inr (.inl e))
    have ni : i ≠ q := fun e ↦ Set.disjoint_left.mp f.dis (.inl e.symm) sub
    have nj : j ≠ q := fun e ↦ Set.disjoint_left.mp f.dis (.inr (.inl e.symm)) sub
    rintro x ⟨m,n⟩
    refine ⟨m,?_⟩
    rintro (e|e)
    · exact Set.disjoint_left.mp (g.disjoint (b.dis ni)) a.2 (e ▸ n)
    exact Set.disjoint_left.mp (g.disjoint (b.dis nj)) a'.2 ((mem_singleton_iff.mp e) ▸ n)
  apply Disk.alternate (g.poly (branches B R)).closed (g.poly (branches B T)).closed
    (fun _ h ↦ q.covers g f.cover f.steps ⟨h,q.cover h⟩) _ a.1 a'.1
    (Set.disjoint_left.mp (block f.left) a.2)
    (Set.disjoint_left.mp (block f.right) a'.2)
    (q.pieces k f.third) (q.pieces l f.fourth) c c' (out k (.inl rfl)) (out l (.inr rfl))
  have step : ∀ i ∈ ({k,l} : Set (Squares m)), ∀ j ∈ ({k,l} : Set (Squares m)), linked i j →
      (i ∈ ({k} : Set _) ∧ j ∈ ({k} : Set _)) ∨ (i ∈ ({l} : Set _) ∧ j ∈ ({l} : Set _)) := by
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro _ (rfl|rfl) _ (rfl|rfl) e
    · exact .inl ⟨rfl,rfl⟩
    · exact (f.jump e).elim
    · exact (f.jump e.symm).elim
    exact .inr ⟨rfl,rfl⟩
  have split := q.covers g (by simp [pair_comm k l] : ({k,l} : Set _) ⊆ {k} ∪ {l}) step
  rw [modelTrace.one,modelTrace.one] at split
  intro x h
  rw [← inter_union_distrib_left]
  exact ⟨h.1,split ⟨h.1,modelTrace.mono f.cut (b.cross g h.2)⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
