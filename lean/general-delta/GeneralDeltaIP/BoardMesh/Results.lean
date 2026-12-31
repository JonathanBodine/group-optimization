import GeneralDeltaIP.BoardMesh.Sheet

/-! # Passing from anchored fence columns to a disjoint physical grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}

private theorem reverse_arc (a : (directed f).Adj x y) :
    (directed f).Adj (mate y) (mate x) := by
  obtain ⟨i,e⟩ := a
  refine ⟨i,?_⟩
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  exact Or.inl ⟨mate_twice _,mate_twice _⟩

private theorem go_back (sub : D ≤ inside f R) {B : Set (State V)}
    (h : FenceClosure.Route D B x y) (sheet : ∀ v ∈ B, v.1 = y.1 → v = y) :
    Transit f (insert x.1 ((Prod.fst '' B) \ {y.1})) (mate y) (mate x) := by
  let A := insert x.1 ((Prod.fst '' B) \ {y.1})
  have aux {z} (p : FenceClosure.Route D B x z) :
      Transit f A (mate y) (mate x) ∨ (z.1 ∈ A ∧ Transit f A (mate z) (mate x)) := by
    induction p with
    | refl => exact Or.inr ⟨Set.mem_insert _ _,.refl⟩
    | @tail v w _ e ih =>
      rcases ih with good|⟨mem,back⟩
      · exact Or.inl good
      have now : Transit f A (mate w) (mate x) :=
        back.head ⟨reverse_arc (sub e.1).2.2,mem⟩
      by_cases eq : w.1 = y.1
      · exact Or.inl (sheet w e.2 eq ▸ now)
      exact Or.inr ⟨Or.inr ⟨⟨_,e.2,rfl⟩,eq⟩,now⟩
  exact (aux h).elim id And.right

theorem boardMesh : BoardMesh := by
  rintro I V f R s b c hs ⟨D,sub,⟨A,sheet,edges⟩,F,anchor⟩
  obtain ⟨N,roots,cover⟩ := meshModel F
  let M : Mesh f (2*s) s := {
    cell := fun i ↦ Prod.fst '' N.bag i
    root := N.root
    mem := fun i ↦ ⟨_,N.mem i,rfl⟩
    separate := by
      rintro v i j ⟨x,hx,rfl⟩ ⟨y,hy,same⟩
      have ax := Mesh.on_sheet edges hs F x (cover i x hx)
      have ay := Mesh.on_sheet edges hs F y (cover j y hy)
      have eq := (mate_cases same).resolve_right (fun e ↦ sheet x ax (e ▸ ay))
      exact N.unique hx (eq ▸ hy)
    step := by
      intro i j e
      have lift {x y} (p : FenceClosure.Route D (N.bag j) x y) :
          Transit f (Prod.fst '' N.bag j) x y := by
        induction p with
        | refl => exact .refl
        | tail _ h ih => exact ih.tail ⟨(sub h.1).2.2,_,h.2,rfl⟩
      exact lift (N.route e)
    retreat := by
      intro i j e
      apply go_back sub (N.route e)
      intro v hv eq
      have ay := Mesh.on_sheet edges hs F _ (cover j _ (N.mem j))
      have ax := Mesh.on_sheet edges hs F _ (cover j _ hv)
      exact (mate_cases eq).resolve_right (fun h ↦ sheet _ ay (h ▸ ax)) }
  refine ⟨M,fun X size T center ↦ le_trans (card_le_card ?_) (anchor X size T center)⟩
  intro j hj
  obtain ⟨i,notin⟩ := (mem_filter.mp hj).2
  have h : N.root (i,j) ∈ (F.cols.paths j).verts := by
    rw [roots]
    exact (F.onCol i j).sublist.subset (List.getLast_mem _)
  exact mem_filter.mpr ⟨mem_univ _,_,h,notin⟩

end GroupOptimization.GeneralDeltaIP.Flow
