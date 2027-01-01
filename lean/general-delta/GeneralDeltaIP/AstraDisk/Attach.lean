import GeneralDeltaIP.AstraDisk.Cluster

/-! # Splicing a new vertex into the contour across a tree edge -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {E V F : Type} {a b : E → V} {c d : E → F}
    {P : Set V} {x : F} {s t : Record E F} {i j : Port E}
    {L M N : List (Record E F)} {A B C : List (Port E)}

lemma joinedSpan
    (h : Cluster a b c d P L x) (inP : owner a b i ∈ P)
    (pair : Close Prod.fst A i.1)
    (old : ∀ e, a e ∈ P → b e ∈ P → Close Prod.fst (names L) e → Close Prod.fst A e) :
    ∀ f : Bits V, (∀ e, a e ∈ insert (owner a b (twin i)) P → b e ∈ insert (owner a b (twin i)) P →
      Close Prod.fst A e → f (a e) = f (b e)) →
    ∀ u ∈ insert (owner a b (twin i)) P, ∀ v ∈ insert (owner a b (twin i)) P, f u = f v := by
  intro f flat
  have eq : f (owner a b (twin i)) = f (owner a b i) := by
    rcases owner_pair (a := a) (b := b) i with ⟨u,v⟩|⟨u,v⟩
    · rw [u,v]
      exact (flat _ (.inr (u ▸ inP)) (.inl v.symm) pair).symm
    rw [u,v]
    exact flat _ (.inl v.symm) (.inr (u ▸ inP)) pair
  have same := h.span f (fun e a b k ↦ flat e (.inr a) (.inr b) (old e a b k))
  have each (v) (m : v ∈ insert (owner a b (twin i)) P) : f v = f (owner a b i) := by
    rcases m with rfl|m
    · exact eq
    exact same _ m _ inP
  exact fun u m v n ↦ (each u m).trans (each v n).symm

lemma outsideKey {e} (l : a e ∈ P) (r : b e ∈ P) (m : owner a b i ∉ P) : i.1 ≠ e := by
  intro eq
  apply m
  unfold owner
  rw [eq]
  split <;> assumption

lemma Cluster.splice
    (h : Cluster a b c d P (L ++ s::M) x) (out : owner a b (twin s.key) ∉ P)
    (k : Trail (c ∘ Prod.fst) (d ∘ Prod.fst) (t::N) s.dst s.dst)
    (eq : t.key = twin s.key)
    (keys : ∀ j, j ∈ names (t::N) ↔ owner a b j = owner a b (twin s.key)) :
    Cluster a b c d (insert (owner a b (twin s.key)) P) (L ++ [s] ++ (t::N) ++ M) x := by
  let X := L ++ [s]
  have orig : Cluster a b c d P (X ++ M) x := by simpa [X] using h
  have old (i) : i ∈ names X ++ names M ↔ owner a b i ∈ P := by
    simpa only [names,List.map_append] using orig.keys i
  have fresh (i) (m : i ∈ names (t::N)) : owner a b i ∉ P := (keys _ |>.mp m).symm ▸ out
  have sp : Splice (names X) (names (t::N)) (names M) :=
    ⟨fun i m k ↦ fresh i m ((old _).mp k)⟩
  obtain ⟨y,pre,post⟩ := Thread.append.mp h.trail.spells
  obtain ⟨rfl,post⟩ := post
  have start : Thread X x s.dst := pre.add ⟨rfl,rfl⟩
  have no : s.key ∉ names L := by
    have d := h.trail.unique
    rw [List.map_append,List.nodup_append] at d
    exact fun m ↦ d.2.2 _ m _ (by simp) rfl
  have inP : owner a b s.key ∈ P := (h.keys _).mp (by simp [names])
  refine ⟨orig.trail.insert k start post sp,?_,?_,joinedSpan h inP ?_ ?_⟩
  · intro j
    change j ∈ names (X ++ (t::N) ++ M) ↔ _
    rw [show names (X ++ (t::N) ++ M) = names X ++ names (t::N) ++ names M
      by simp only [names,List.map_append],mem_insert_iff,← keys,← old]
    simp only [List.mem_append]
    tauto
  · simp only [names,List.map_append]
    simpa only [names,X,List.map_append] using sp.clear (by simpa only [names,List.map_append] using orig.clear)
      (fun i m ↦ (keys _).mp m) (fun i m e ↦ out (e ▸ (old i).mp m))
  · have n : twin s.key ∉ names L := by
      intro m
      exact out ((h.keys _).mp (by simp [names] at m ⊢; exact .inl m))
    simp only [names,List.map_append,List.map_cons,List.append_assoc,
      List.cons_append,List.nil_append,eq]
    exact closePair (twin_ne _) (fun _ ↦ both) no n
  intro e l r close
  have sp' : Splice (names L ++ [s.key]) (names (t::N)) (names M) := by
    simpa [names,X] using sp
  have kept := sp'.close (x := s.key) (k := Prod.fst) (w := e)
    (by simpa [names] using close)
    (outsideKey (i := twin s.key) l r out) no (fun i m ↦ outsideKey l r (fresh i m))
  simpa [names] using kept

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
