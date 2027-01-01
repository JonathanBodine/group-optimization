import GeneralDeltaIP.AstraDisk.FindPair

/-! # Separation and depth of switch supports -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}
    {I : Type} {S : I → Site r} {L R : I → Grid.Vertex n}
    {F : I → Bool → Site r → Prop} {d e : I}

def blocks (L R : I → Grid.Vertex n) (d : I) : Set (Grid.Vertex n) := {L d,R d}

def pick (i j : Grid.Vertex n) (q : Prop) := if q then i else j

lemma pick.mem (q : Prop) : pick (L d) (R d) q ∈ blocks L R d := by
  unfold pick
  split
  · exact .inl rfl
  exact .inr rfl

lemma Proper.approx (g : Proper r n) (P : Site r) :
    200*(label n P).1.val < col P ∧ col P ≤ 200*(label n P).1.val+400 ∧
    100*(label n P).2.val < row P ∧ row P ≤ 100*(label n P).2.val+200 := by
  obtain ⟨w,x,y,z⟩ := g.contains P
  have := g.coord (label n P)
  unfold west south at *
  omega

def closeTo (P : Site r) (i : Grid.Vertex n) := within 2 (label n P).1.val
  (label n P).2.val i.1.val i.2.val

lemma Proper.deep (g : Proper r n) (large : 1000*(c+2) ≤ r) (m : closeTo P i)
    (central' : central P) : Paper.S3.Sparse.deep c i := by
  have := g.approx P
  unfold closeTo within close at m
  unfold central close at central'
  unfold Proper at g
  unfold Paper.S3.Sparse.deep
  omega

lemma Proper.apart (g : Proper r n) (far : spreadWall S (2000*(c+2))) (ne : d ≠ e)
    (m : closeTo (S d) i) (k : closeTo (S e) j) :
    Gap i.1.val j.1.val (c+2) ∨ Gap i.2.val j.2.val (c+2) := by
  have a := g.approx (S d)
  have b := g.approx (S e)
  have f := far d e ne
  unfold closeTo within close at m k
  unfold Gap at f ⊢
  omega

structure Batch (r n c : ℕ) (S : I → Site r) (L R : I → Grid.Vertex n)
    (F : I → Bool → Site r → Prop) : Prop where
  proper : Proper r n
  far : spreadWall S (2000*(c+2))
  cuts : ∀ i, PairSwitch (S i) (L i) (R i) (F i)

namespace Batch
variable (g : Batch r n c S L R F)
include g

lemma label_mem (d : I) : label n (S d) ∈ blocks L R d :=
  (g.cuts d).home.imp ((g.proper.location _ _).mp) ((g.proper.location _ _).mp)

lemma small (m : i ∈ blocks L R d) : closeTo (S d) i := by
  have h := (g.cuts d).adj.close
  have a := g.label_mem d
  simp only [blocks,mem_insert_iff,mem_singleton_iff] at m a
  unfold closeTo within close
  unfold within close at h
  rcases m with rfl|rfl <;> rcases a with l|l <;> rw [l] <;> omega

lemma identify (m : i ∈ blocks L R d) (k : j ∈ blocks L R e)
    (h : i = j ∨ near i j) : d = e := by
  by_contra ne
  have f := g.proper.apart g.far ne (g.small m) (g.small k)
  have l : within 1 i.1.val i.2.val j.1.val j.2.val := by
    rcases h with rfl|a
    · unfold within close; omega
    exact a.close
  unfold Gap at f
  unfold within close at l
  omega

end Batch

end Switching

end GroupOptimization.GeneralDeltaIP.Astra.Disk
