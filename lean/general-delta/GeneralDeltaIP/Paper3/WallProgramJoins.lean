import GeneralDeltaIP.Paper3.WallProgramLoop

/-! # Menger at threshold zero decides directed reachability -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


namespace Board
open Diamond

variable {n m : ℕ}


open TrackNet

variable {V : Type} {G : V → V → Prop} {X Y D F : Set V}

theorem liftPath {W : Type} {H : W → W → Prop} (f : V → W) {x y : V}
    (path : Relation.ReflTransGen G x y) (lift : ∀ a b, G a b → H (f a) (f b)) :
    Relation.ReflTransGen H (f x) (f y) := by
  induction path with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (lift _ _ h)

theorem joinMono (h : joins G D X Y) (sub : D ⊆ F) : joins G F X Y := by
  obtain ⟨x,hx,y,hy,s,t,path⟩ := h
  exact ⟨x,hx,y,hy,sub s,sub t,liftPath id path fun _ _ e ↦ ⟨sub e.1,sub e.2.1,e.2.2⟩⟩

theorem joinTest (M : Menger.Routine) (G : Fin n → Fin n → Prop) (X Y D : Set (Fin n)) :
    M.flag (TrackNet.link G D) (X ∩ D) (Y ∩ D) 0 ↔ joins G D X Y := by
  constructor
  · intro ok
    obtain ⟨x,hx,y,hy,_,_,path⟩ := (M.pack _ _ _ _ ok).2 0
    exact ⟨x,hx.1,y,hy.1,hx.2,hy.2,liftPath id path fun _ _ h ↦ h.2.2⟩
  rintro ⟨x,hx,y,hy,s,t,path⟩
  by_contra no
  obtain ⟨cut,small⟩ := M.split _ _ _ _ no
  let A := M.A (TrackNet.link G D) (X ∩ D) (Y ∩ D) 0
  let B := M.B (TrackNet.link G D) (X ∩ D) (Y ∩ D) 0
  have dis : Disjoint A B := Set.disjoint_left.mpr fun i p q ↦
    (not_lt_of_ge small) (by
      have h := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr (show i ∈ A ∩ B from ⟨p,q⟩))
      rw [Set.ncard_singleton] at h
      exact h)
  have must (z) (path : Relation.ReflTransGen (TrackNet.link G D) x z) : z ∈ A := by
    induction path with
    | refl => exact cut.first ⟨hx,s⟩
    | tail _ e ih =>
      by_contra miss
      exact cut.forbid _ _ (Set.disjoint_left.mp dis ih) miss e
  exact Set.disjoint_left.mp dis (must y path) (cut.last ⟨hy,t⟩)

def meet (X D : Set (Fin n)) := X ∩ D

def matrix (G : Fin n → Fin n → Prop) :=
  Value.vec n fun x ↦ .vec n fun y ↦ .bit (decide (G x y))

section
variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
  {G : ∀ i, Fin (n i) → Fin (n i) → Prop} {X Y D : ∀ i, Set (Fin (n i))}

theorem meetCode (a : SP E fun i ↦ .mask (X i).toFinset)
    (b : SP E fun i ↦ .mask (D i).toFinset) :
    SP E fun i ↦ .mask (meet (X i) (D i)).toFinset := by
  refine a.len.mask fun _ l j ↦ ?_
  exact (((a.pull l).mem j).conj ((b.pull l).mem j)).iff fun i ↦ by
    simp only [Set.mem_toFinset]; rfl

theorem joinCode (M : Menger.Routine) (g : SP E fun i ↦ matrix (G i))
    (a : SP E fun i ↦ .mask (X i).toFinset)
    (b : SP E fun i ↦ .mask (Y i).toFinset)
    (d : SP E fun i ↦ .mask (D i).toFinset) :
    SP E fun i ↦ .bit (decide (joins (G i) (D i) (X i) (Y i))) := by
  have h : SP E (fun i ↦ matrix (TrackNet.link (G i) (D i))) := by
    refine g.len.vec fun _ l x ↦ (g.len.pull l).vec fun _ t y ↦ ?_
    have v := (((g.pull l).get (i := fun i ↦ i.2) x).pull t).get (i := fun i ↦ i.2) y
    exact ((((d.pull l).mem x).pull t).conj (((d.pull (t.trans l)).mem y).conj v)).iff
      fun i ↦ by simp only [Set.mem_toFinset]; rfl
  exact (M.flagCode g.len (Run.zero E) h (meetCode a d) (meetCode b d)).iff
    fun i ↦ joinTest _ _ _ _ _

open Wiring

theorem thinStep (M : Menger.Routine) (g : SP E fun i ↦ matrix (G i))
    (a : SP E fun i ↦ .mask (X i).toFinset) (b : SP E fun i ↦ .mask (Y i).toFinset)
    (d : SP E fun i ↦ .mask (D i).toFinset) {e : ∀ i, Fin (n i)} (j : SP E fun i ↦ .idx (e i).val) :
    SP E fun i ↦ .mask (reduce (fun Z ↦ joins (G i) Z (X i) (Y i)) (D i) (e i).val).toFinset := by
  let Z := fun i ↦ without (D i) (e i).val
  have cut : SP E (fun i ↦ .mask (Z i).toFinset) := by
    refine d.len.mask fun _ l x ↦ ?_
    exact (((d.pull l).mem x).conj (x.eq (j.pull l)).neg).iff fun _ ↦ by
      rw [Set.mem_toFinset,Set.mem_toFinset]; rfl
  have test := joinCode M g a b cut
  exact (test.ite cut d).congr fun i ↦ by
    change _ = Value.mask (if joins (G i) (Z i) (X i) (Y i) then Z i else D i).toFinset
    split <;> rfl

theorem thinCode (M : Menger.Routine) (g : SP E fun i ↦ matrix (G i))
    (a : SP E fun i ↦ .mask (X i).toFinset) (b : SP E fun i ↦ .mask (Y i).toFinset)
    (d : SP E fun i ↦ .mask (D i).toFinset) :
    SP E fun i ↦ .mask (prune (fun Z ↦ joins (G i) Z (X i) (Y i)) (D i) (n i)).toFinset := by
  let run := fun i ↦ prune (fun Z ↦ joins (G i) Z (X i) (Y i)) (D i)
  have store : Storage E n (fun i t ↦ .mask (run i t).toFinset) (fun _ _ _ ↦ True) :=
    Storage.masks g.len.idx_time
  refine g.len.fold d store fun _ l j current ↦ ?_
  exact thinStep M (D := fun i : Steps n ↦ run i.1 i.2.val) (e := fun i ↦ i.2)
    (g.pull l) (a.pull l) (b.pull l) current j

end

end Board

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
