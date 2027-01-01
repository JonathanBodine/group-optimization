import GeneralDeltaChallenges.AstraDiskAnnular
import GeneralDeltaIP.AstraDisk.SectorLabels

/-! # Ordered trails in the dual incidence graph -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

structure Mark (I F : Type) where
  key : I
  src : F
  dst : F

variable {I J E V F : Type} {a b : E → V} {c d : E → F}
    {l r : I → F} {x y z : F} {u v : V}
    {s t : Mark I F} {L M N : List (Mark I F)}

def Thread : List (Mark I F) → F → F → Prop
  | [], x,y => x = y
  | s::L,x,y => x = s.src ∧ Thread L s.dst y

def sound (l r : I → F) (s : Mark I F) := ({s.src,s.dst} : Set F) = {l s.key,r s.key}

structure Trail (l r : I → F) (L : List (Mark I F)) (x y : F) : Prop where
  spells : Thread L x y
  step : ∀ s ∈ L, sound l r s
  unique : (L.map Mark.key).Nodup

lemma Thread.append : Thread (L ++ M) x z ↔ ∃ y, Thread L x y ∧ Thread M y z := by
  induction L generalizing x with
  | nil => simp [Thread]
  | cons s L ih => simp [Thread,ih,and_assoc]

lemma Thread.add (p : Thread L x y) (q : Thread M y z) : Thread (L ++ M) x z :=
  Thread.append.mpr ⟨y,p,q⟩

lemma Thread.cycle (p : Thread (L ++ s :: M) x x) : Thread (s :: M ++ L) s.src s.src := by
  obtain ⟨y,k,e,h⟩ := Thread.append.mp p
  subst y
  exact ⟨rfl,h.add k⟩

def flip (s : Mark I F) : Mark I F := ⟨s.key,s.dst,s.src⟩

def rev (L : List (Mark I F)) := L.reverse.map flip

lemma Thread.reverse (p : Thread L x y) : Thread (rev L) y x := by
  induction L generalizing x with
  | nil => exact Eq.symm p
  | cons s L ih =>
    obtain ⟨rfl,h⟩ := p
    rw [rev,List.reverse_cons,List.map_append]
    exact (ih h).add ⟨rfl,rfl⟩

lemma Trail.reverse (p : Trail l r L x y) : Trail l r (rev L) y x := by
  refine ⟨p.spells.reverse,?_,?_⟩
  · intro s m
    obtain ⟨t,n,rfl⟩ := List.mem_map.mp m
    exact (pair_comm ..).trans (p.step t (List.mem_reverse.mp n))
  simpa [rev,List.map_reverse,show Mark.key ∘ flip = (Mark.key : Mark I F → I) from rfl] using p.unique

lemma Trail.cycle (p : Trail l r (L ++ s :: M) x x) : Trail l r (s :: M ++ L) s.src s.src := by
  refine ⟨p.spells.cycle,?_,?_⟩
  · intro t k
    apply p.step
    simp only [List.mem_append,List.mem_cons] at *
    tauto
  have eq := List.perm_append_comm (l₁ := L) (l₂ := s :: M)
  exact (eq.map _).nodup_iff.mp p.unique

lemma Thread.sum (p : Thread L x y) (f : Bits F) :
    (L.map (fun s ↦ f s.src + f s.dst)).sum = f x + f y := by
  induction L generalizing x with
  | nil =>
    obtain rfl : x = y := p
    simp [doubleZero]
  | cons s L ih =>
    obtain ⟨rfl,h⟩ := p
    rw [List.map_cons,List.sum_cons,ih h,add_assoc,← add_assoc (f s.dst),doubleZero,zero_add]

lemma Trail.sum (p : Trail l r L x y) (f : Bits F) :
    ∑ i ∈ (L.map Mark.key).toFinset, (f (l i) + f (r i)) = f x + f y := by
  rw [List.sum_toFinset _ p.unique,List.map_map,← p.spells.sum f]
  exact congrArg List.sum (List.map_inj_left.mpr fun _ m ↦ (pairAdd f (p.step _ m)).symm)

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
