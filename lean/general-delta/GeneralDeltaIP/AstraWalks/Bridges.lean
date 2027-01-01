module

public import GeneralDeltaIP.AstraWalks.Dates
public import GroupOptimization.Statements.FenceTraversals
public import GroupOptimization.Statements.LinkageWall
import all GroupOptimization.EP.MinimalLinkageWall
import all GroupOptimization.Digraph.OrderedTraversalFence

/-! # Explicit terminal paths through the outer reserves of ordered traversals -/

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open DirectedPaths FenceClosure LinkageWall Elementary
open FenceTraversals (OrderedTraversals IsContactHullFamily at_arc arc_adj arcs_le pos pos_get lookup
  infix_offset unique_row ordered_pos start_pos finish_pos start_mem finish_mem Hits extremePositions
  slice_exact restrictL sortFn)
open OrderedReturns (IsClip RamseySize)
open scoped Classical

variable {V : Type} {D : Digraph V} {p r k w n z s : ℕ}

public theorem slice [DecidableEq V] (P : DirPath D) {x y : V}
    (hx : x ∈ P.verts) (hy : y ∈ P.verts) (order : P.verts.idxOf x ≤ P.verts.idxOf y) :
    ∃ T : DirPath D, T.IsSubpath P ∧ T.start = x ∧ T.finish = y := by
  obtain ⟨T,t,l,r,_⟩ := slice_exact P ⟨_,List.idxOf_lt_length_of_mem hx⟩
    ⟨_,List.idxOf_lt_length_of_mem hy⟩ order
  exact ⟨T,t,l.trans (lookup hx),r.trans (lookup hy)⟩

variable [DecidableEq V] {A : Set V} {Q : Linkage D r}

private theorem joined (L : Linkage D k) (e : Fin n ↪ Fin k)
    (v : ∀ x, L.UsesVertex x → x ∈ A) (a b : Fin n → V)
    (ha : ∀ i, a i ∈ (L.paths (e i)).verts) (hb : ∀ i, b i ∈ (L.paths (e i)).verts)
    (ord : ∀ i, pos (L.paths (e i)) (a i) ≤ pos (L.paths (e i)) (b i)) :
    ∃ U : Linkage D n, (∀ x, U.UsesVertex x → x ∈ A) ∧
      ∀ i, (U.paths i).start = a i ∧ (U.paths i).finish = b i := by
  choose path sub l r using fun i ↦ slice (L.paths (e i)) (ha i) (hb i) (ord i)
  refine ⟨ofPieces L e path sub,?_,fun i ↦ ⟨l i,r i⟩⟩
  rintro x ⟨i,m⟩
  exact v x ⟨_,(sub i).sublist.subset m⟩

private theorem access (T : Choice Q k (n+w+n) A)
    (H : Linkage D k) (hull : IsContactHullFamily T.L (restrictL T.C (center n w).toEmbedding) H)
    (be te : Fin n ↪ Fin k) :
    ∃ (f g : Fin n ↪ Fin r) (U W : Linkage D n),
      (∀ x, U.UsesVertex x ∨ W.UsesVertex x → x ∈ A) ∧
      ∀ i, (U.paths i).start = (H.paths (be i)).finish ∧
        (U.paths i).finish ∈ (Q.paths (f i)).verts ∧
        (W.paths i).finish = (H.paths (te i)).start ∧
        (W.paths i).start ∈ (Q.paths (g i)).verts := by
  have v : ∀ x, T.L.UsesVertex x → x ∈ A := fun x hx ↦ T.covered x (.inl hx)
  let B i := (H.paths (be i)).finish
  let A i := (H.paths (te i)).start
  have onB (i) : B i ∈ (T.L.paths (be i)).verts :=
    (hull (be i)).1.sublist.subset (finish_mem _)
  have onA (i) : A i ∈ (T.L.paths (te i)).verts :=
    (hull (te i)).1.sublist.subset (start_mem _)
  rcases T.carriers with ⟨e,actual⟩ | ⟨e,sub⟩
  · have BQ (i) : B i ∈ (Q.paths (e (be i))).verts := actual _ ▸ onB i
    have AQ (i) : A i ∈ (Q.paths (e (te i))).verts := actual _ ▸ onA i

    obtain ⟨U,p,u⟩ := joined T.L be v B B onB onB (fun _ ↦ le_rfl)
    obtain ⟨W,q,y⟩ := joined T.L te v A A onA onA (fun _ ↦ le_rfl)
    refine ⟨be.trans e,te.trans e,U,W,fun x hx ↦ hx.elim (p x) (q x),?_⟩
    intro i
    exact ⟨(u i).1,(u i).2.symm ▸ BQ i,(y i).2,(y i).1.symm ▸ AQ i⟩
  · choose u ul uc using fun i ↦ T.ordered.1 (be i) (late n w i)
    choose v vl vc using fun i ↦ T.ordered.1 (te i) (early n w i)
    have ub (i) : pos (T.L.paths (be i)) (B i) ≤ pos (T.L.paths (be i)) (u i) := by
      have hit := (hull (be i)).2 _ |>.mp (finish_mem _)
      obtain ⟨x,hx,⟨j,hj⟩,le⟩ := (hull_iff.mp hit).2.2
      have before : center n w j < late n w i := by
        change n+j.val < n+w+i.val
        omega
      exact le.trans (ordered_pos (T.ordered.2 (be i) _ _ before) hx (ul i) hj (uc i)).le
    have va (i) : pos (T.L.paths (te i)) (v i) ≤ pos (T.L.paths (te i)) (A i) := by
      have hit := (hull (te i)).2 _ |>.mp (start_mem _)
      obtain ⟨x,hx,⟨j,hj⟩,le⟩ := (hull_iff.mp hit).2.1
      have before : early n w i < center n w j := by
        change i.val < n+j.val
        omega
      exact (ordered_pos (T.ordered.2 (te i) _ _ before) (vl i) hx (vc i) hj).le.trans le
    let f := (late n w).trans e
    let g := (early n w).trans e
    have uQ (i) : u i ∈ (Q.paths (f i)).verts := (sub _).sublist.subset (uc i)
    have vQ (i) : v i ∈ (Q.paths (g i)).verts := (sub _).sublist.subset (vc i)

    obtain ⟨U,p,t⟩ := joined T.L be (fun x hx ↦ T.covered x (.inl hx)) B u onB ul ub
    obtain ⟨W,q,y⟩ := joined T.L te (fun x hx ↦ T.covered x (.inl hx)) v A vl onA va
    refine ⟨f,g,U,W,fun x hx ↦ hx.elim (p x) (q x),?_⟩
    intro i
    exact ⟨(t i).1,(t i).2.symm ▸ uQ i,(y i).2,(y i).1.symm ▸ vQ i⟩

public theorem bridges (T : Choice Q k (n+w+n) A)
    (fence : ∀ (L : Linkage D k) (C : Linkage D w), OrderedTraversals L C →
      ∃ H : Linkage D k, IsContactHullFamily L C H ∧
        ∃ F : AlternatingFence D (2*n) n,
          F.arcGraph ≤ H.arcGraph ⊔ C.arcGraph ∧
          (∀ x, F.UsesVertex x → H.UsesVertex x ∨ C.UsesVertex x) ∧
          F.cols.starts ⊆ H.starts ∧ F.cols.ends ⊆ H.ends) :
    ∃ (F : AlternatingFence D (2*n) n) (f g : Fin n ↪ Fin r) (U W : Linkage D n),
      (∀ x, F.UsesVertex x → x ∈ A) ∧
      (∀ x, U.UsesVertex x ∨ W.UsesVertex x → x ∈ A) ∧
      ∀ i, (U.paths i).start = (F.cols.paths i).finish ∧
        (U.paths i).finish ∈ (Q.paths (f i)).verts ∧
        (W.paths i).finish = (F.cols.paths i).start ∧
        (W.paths i).start ∈ (Q.paths (g i)).verts := by
  have ord : OrderedTraversals T.L (restrictL T.C (center n w).toEmbedding) :=
    ⟨fun j i ↦ T.ordered.1 j (center n w i),fun j i l h ↦
      T.ordered.2 j (center n w i) (center n w l) ((center n w).strictMono h)⟩
  obtain ⟨H,hull,F,_,inside,tops,bots⟩ := fence _ _ ord
  obtain ⟨be, hb⟩ := choose_indices (ends_inj F.cols) (g := fun i ↦ (H.paths i).finish)
    (fun i ↦ bots (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨te, ht⟩ := choose_indices (starts_inj F.cols) (g := fun i ↦ (H.paths i).start)
    (fun i ↦ tops (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨f,g,U,W,sub,ends⟩ := access T H hull be te
  refine ⟨F,f,g,U,W,?_,sub,?_⟩
  · intro x hx
    apply T.covered
    rcases inside x hx with ⟨i,m⟩|⟨i,m⟩
    · exact .inl ⟨i,(hull i).1.sublist.subset m⟩
    exact .inr ⟨center n w i,m⟩
  intro i
  rw [hb,ht]
  exact ends i

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
