import GeneralDeltaIP.AstraDisk.Tour
import GeneralDeltaIP.AstraDisk.Paired

/-! # A connected cluster of vertices with a common linear order of ports -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {I J E V F : Type} {a b : E → V} {c d : E → F}
    {l r : I → F} {x y z : F} {u v : V}
    {s t : Mark I F} {L M N : List (Mark I F)}

abbrev Port (E : Type) := E × Bool
abbrev Record (E F : Type) := Mark (Port E) F

def owner (a b : E → V) (p : Port E) := if p.2 then b p.1 else a p.1

def twin (p : Port E) : Port E := (p.1,!p.2)

lemma twin_ne (p : Port E) : p ≠ twin p := by
  rcases p with ⟨e,_|_⟩ <;> simp [twin]

lemma both {p q : Port E} (h : q.1 = p.1) : q = p ∨ q = twin p := by
  rcases p with ⟨e,_|_⟩ <;> rcases q with ⟨g,_|_⟩ <;> simp_all [twin]

lemma owner_pair (p : Port E) :
    owner a b p = a p.1 ∧ owner a b (twin p) = b p.1 ∨
    owner a b p = b p.1 ∧ owner a b (twin p) = a p.1 := by
  rcases p with ⟨e,_|_⟩ <;> simp [owner,twin]

def ports [Fintype E] (a b : E → V) (v : V) :=
  Finset.univ.filter (fun i : Port E ↦ owner a b i = v)

def names (L : List (Record E F)) := L.map Mark.key

structure Cluster (a b : E → V) (c d : E → F) (P : Set V) (L : List (Record E F)) (x : F) :
    Prop where
  trail : Trail (c ∘ Prod.fst) (d ∘ Prod.fst) L x x
  keys : ∀ i, i ∈ names L ↔ owner a b i ∈ P
  clear : Clear (owner a b) (names L)
  span : ∀ f : Bits V, (∀ e, a e ∈ P → b e ∈ P → Close Prod.fst (names L) e →
    f (a e) = f (b e)) → ∀ u ∈ P, ∀ v ∈ P, f u = f v

structure Plan [Fintype E] (a b : E → V) (c d : E → F) : Prop where
  rotations : ∀ v, Local (c ∘ Prod.fst) (d ∘ Prod.fst) (ports a b v)
  connected : WallGraph.Tied a b univ (range a ∪ range b)
  dual : ∀ z : Bits E, (∀ f : Bits F, ∑ e, z e * (f (c e) + f (d e)) = 0) →
    ∃ w : Bits V, ∀ e, z e = w (a e) + w (b e)

lemma mem_ports [Fintype E] {p : Port E} {u : V} :
    p ∈ ports a b u ↔ owner a b p = u := by simp [ports]

lemma used_map {i : I} : i ∈ L.map Mark.key ↔ i ∈ used L :=
  List.mem_toFinset.symm

lemma Plan.start [Fintype E] (h : Plan a b c d) (p : Port E) :
    ∃ L x, Cluster a b c d {owner a b p} L x := by
  obtain ⟨L,x,t,eq⟩ := (h.rotations (owner a b p)).tour (mem_ports.mpr rfl)
  have keys (i) : i ∈ names L ↔ owner a b i = owner a b p := by
    rw [← mem_ports,← eq]
    exact used_map
  refine ⟨L,x,t,keys,?_,?_⟩
  · intro i l j r _ _ _ _ _ _ _ _ _
    exact ((keys _).mp l).trans ((keys _).mp r).symm
  rintro _ _ _ (m : _ = _) _ (n : _ = _)
  rw [m,n]

lemma Trail.insert (h : Trail l r (L ++ M) x x) (g : Trail l r N y y)
    (pre : Thread L x y) (post : Thread M y x)
    (k : Splice (L.map Mark.key) (N.map Mark.key) (M.map Mark.key)) :
    Trail l r (L ++ N ++ M) x x := by
  refine ⟨(pre.add g.spells).add post,?_,?_⟩
  · intro i m
    rcases List.mem_append.mp m with a|a
    · rcases List.mem_append.mp a with b|b
      · exact h.step _ (List.mem_append_left _ b)
      exact g.step _ b
    exact h.step _ (List.mem_append_right _ a)
  have old := h.unique
  rw [List.map_append,List.nodup_append] at old
  rw [List.map_append,List.map_append,List.nodup_append,List.nodup_append]
  refine ⟨⟨old.1,g.unique,?_⟩,old.2.1,?_⟩
  · rintro i hi j hj rfl
    exact k.fresh i hj (List.mem_append_left _ hi)
  intro i hi j hj
  rcases List.mem_append.mp hi with a|a
  · exact old.2.2 _ a _ hj
  exact fun eq ↦ k.fresh _ a (List.mem_append_right _ (eq.symm ▸ hj))

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
