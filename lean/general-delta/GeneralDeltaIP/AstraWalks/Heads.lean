import GeneralDeltaIP.AstraWalks.Requests
import GeneralDeltaIP.TrimRequest.Results

/-! # Anchors at departures obtained by trimming -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

open private Trim.joins from GeneralDeltaIP.TrimRequest.Results

theorem head_union (Z Y : Fin n → DirPath (directed f)) (a : Load Z 2) (b : Load Y 2)
    (h : ∀ i, (Z i).start.1 ∈ A) (k : ∀ i, (Y i).start.1 ∈ A)
    (cover : ∀ x ∈ S, (∃ i, (Z i).finish = x) ∨ ∃ i, (Y i).finish = x) :
    Heads f A S := by
  let W := Sum.elim Z Y
  have w : Load W 4 := by
    intro v
    rw [Fintype.sum_sum_type]
    exact Nat.add_le_add (a v) (b v)
  have exists_index (x : S) : ∃ j, (W j).finish = x.val := by
    rcases cover _ x.property with ⟨i,m⟩|⟨i,m⟩
    · exact ⟨.inl i,m⟩
    exact ⟨.inr i,m⟩
  choose j eq using exists_index
  let e : S ↪ Fin n ⊕ Fin n := ⟨j,fun x y t ↦ Subtype.ext
    ((eq x).symm.trans (by rw [t,eq]))⟩
  refine ⟨W ∘ e,restrict w e (fun _ ↦ List.Subset.refl _),fun x ↦ ⟨?_,eq x⟩⟩
  rw [Function.comp_apply]
  cases e x
  · exact h _
  exact k _

theorem trim_head (P : Linkage (directed f) n) (Q : Linkage D n)
    (a : ∀ i, (P.paths i).start.1 ∈ A) (b : ∀ i, (P.paths i).finish.1 ∈ A)
    (sub : ∀ i, (Q.paths i).verts ⊆ (P.paths i).verts) :
    Heads f A (Q.starts ∪ Q.ends.image mate) := by
  choose Z z first l using fun i ↦ front (P.paths i) (sub i (List.head_mem (Q.paths i).nonempty))
  choose Y y r last using fun i ↦ rear (P.paths i) (sub i (List.getLast_mem (Q.paths i).nonempty))
  refine head_union Z (fun i ↦ reverse (Y i))
    (restrict (two P) (Function.Embedding.refl _) z)
    (load_reverse (restrict (two P) (Function.Embedding.refl _) y)) ?_ ?_ ?_
  · intro i
    rw [first]
    exact a _
  · intro i
    rw [reverse_start,last]
    exact b _
  intro x hx
  rcases mem_union.mp hx with v|v
  · obtain ⟨i,_,rfl⟩ := mem_image.mp v
    exact .inl ⟨_,l i⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp v
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact .inr ⟨i,by rw [reverse_finish,r]; rfl⟩

theorem trimmed (P : Linkage (directed f) n)
    {W T : Finset (State V)} (sheet : Sheet W) (incl : T ⊆ W)
    (starts : P.starts ⊆ T) (ends : P.ends ⊆ T.image mate) (marks : sites T ⊆ A) :
    ∃ Q : Linkage (exterior (directed f) W) n,
      (∀ i, (Q.paths i).verts ⊆ (P.paths i).verts) ∧
      (∀ i, (Q.paths i).start ∈ W ∧ mate (Q.paths i).finish ∈ W) ∧
      Heads f A (Q.starts ∪ Q.ends.image mate) ∧
      Joins (exterior (directed f) W) (Q.starts ∪ Q.ends.image mate)
        ((Q.starts ∪ Q.ends.image mate).image mate) n := by
  have first (i) : (P.paths i).start ∈ T := starts (mem_image_of_mem _ (mem_univ i))
  have last (i) : mate (P.paths i).finish ∈ T := by
    obtain ⟨x,hx,e⟩ := mem_image.mp (ends (mem_image_of_mem _ (mem_univ i)))
    rw [← e,mate_twice]
    exact hx
  choose q sub a b using fun i ↦ Trim.clip sheet (P.paths i) (incl (first i)) (incl (last i))
  let Q : Linkage (exterior (directed f) W) n :=
    ⟨q,fun i j ne _ hi hj ↦ P.disjoint ne (sub i hi) (sub j hj)⟩
  exact ⟨Q,sub,fun i ↦ ⟨a i,b i⟩,
    trim_head P Q (fun i ↦ marks (mem_image_of_mem _ (first i)))
      (fun i ↦ marks (mem_image_of_mem Prod.fst (last i) : (mate (P.paths i).finish).1 ∈ T.image Prod.fst)) sub,Trim.joins Q mate mate_twice⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
