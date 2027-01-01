import GeneralDeltaIP.AstraWalks.DenseFence
import GeneralDeltaIP.Simultaneous.Results

/-! # Lightest linkages and anchoring rounded paths at prescribed heads -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

def promote (le : D ≤ H) (P : Linkage D n) : Linkage H n :=
  ⟨fun i ↦ widen le (P.paths i),P.disjoint⟩

theorem enlarge {c t : ℕ} (h : Rungs f A D r b c) (le : D ≤ H) (ct : c ≤ t) :
    Rungs f A H r b t := by
  obtain ⟨F,sheet,K,T,a,l,h⟩ := h
  let F' : AlternatingFence H (2*r) b :=
    { rows := promote le F.rows
      cols := promote le F.cols
      contact := fun i j ↦ widen le (F.contact i j)
      onRow := F.onRow
      onCol := F.onCol
      allCommon := F.allCommon
      colOrder := F.colOrder
      rowOrder := F.rowOrder
      disjointEnds := F.disjointEnds }
  exact ⟨F',sheet,K,T,fun v ↦ (a v).trans ct,fun v ↦ (l v).trans ct,h⟩

theorem linkage {L : Fin r → List (State V)} (h : PhysicalPaths D L) :
    ∃ Q : Linkage D r, ∀ i, (Q.paths i).verts = L i := by
  let Q : Fin r → DirPath D := fun i ↦ ⟨⟨L i,(h.1 i).1,(h.1 i).2.1⟩,(h.1 i).2.2.of_map _⟩
  refine ⟨⟨Q,?_⟩,fun _ ↦ rfl⟩
  intro i j ne x hx hy
  exact disjoint_left.mp (h.2 ne)
    (List.mem_toFinset.mpr (List.mem_map_of_mem hx))
    (List.mem_toFinset.mpr (List.mem_map_of_mem hy))

theorem startInj (Q : Linkage D r) : Function.Injective (fun i ↦ (Q.paths i).start) := by
  intro i j eq
  dsimp only at eq
  by_contra ne
  have m (i) : (Q.paths i).start ∈ (Q.paths i).verts := List.head_mem _
  exact Q.disjoint ne (m i) (eq.symm ▸ m j)

theorem endInj (Q : Linkage D r) : Function.Injective (fun i ↦ (Q.paths i).finish) := by
  intro i j eq
  dsimp only at eq
  by_contra ne
  have m (i) : (Q.paths i).finish ∈ (Q.paths i).verts := List.getLast_mem _
  exact Q.disjoint ne (m i) (eq.symm ▸ m j)

theorem rounded {L : Fin r → List (State V)}
    (paths : ∀ i, RegularPath D S (L i))
    (dis : Pairwise fun i j ↦ Disjoint (used (L i)) (used (L j))) (heads : Heads f A S) :
    ∃ Q : Linkage D r, References f A Q ∧ ∀ i, (Q.paths i).verts = L i := by
  have physical : PhysicalPaths D L :=
    ⟨fun i ↦ ⟨(paths i).2.2.choose,(paths i).1,(paths i).2.1⟩,dis⟩
  obtain ⟨Q,eq⟩ := linkage physical
  have ends (i) : (Q.paths i).start ∈ S ∧ mate (Q.paths i).finish ∈ S := by
    obtain ⟨_,_,ne,l,r⟩ := paths i
    simpa [DirPath.start,DirPath.finish,DirWalk.start,DirWalk.finish,eq] using And.intro l r
  let e : Fin r ↪ S := ⟨fun i ↦ ⟨_,(ends i).1⟩,fun _ _ h ↦ startInj Q (congrArg Subtype.val h)⟩
  let g : Fin r ↪ S := ⟨fun i ↦ ⟨_,(ends i).2⟩,
    fun _ _ h ↦ endInj Q (mate_inj (congrArg Subtype.val h))⟩
  obtain ⟨Z,load,ok⟩ := heads
  refine ⟨Q,⟨by rwa [funext eq],Z ∘ e,(fun i ↦ reverse (Z (g i))),
    restrict load e (fun _ ↦ List.Subset.refl _),
    load_reverse (restrict (B := Z ∘ g) load g (fun _ ↦ List.Subset.refl _)),?_⟩,eq⟩
  intro i
  rw [reverse_start,reverse_finish,(ok (g i)).2]
  exact ⟨(ok _).1,(ok _).2,mate_twice _,(ok (g i)).1⟩

variable [Fintype V]

theorem lightest (H : Digraph (State V)) (h : Joins D S (S.image mate) n) :
    ∃ P : Linkage D n, Lightest S H P := by
  let R := fun k : ℕ ↦ ∃ L : Linkage D n, L.starts ⊆ S ∧ L.ends ⊆ S.image mate ∧
    (weight H L).toNat = k
  have ex : ∃ k, R k := by
    obtain ⟨P,a,b⟩ := h
    refine ⟨_,P,?_,?_,rfl⟩
    · simpa only [Linkage.starts,image_subset_iff] using a
    simpa only [Linkage.ends,image_subset_iff] using b
  obtain ⟨P,a,b,e⟩ := Nat.find_spec ex
  refine ⟨P,a,b,?_⟩
  intro L l r
  have z : 0 ≤ weight H L := sum_nonneg (by intros; split <;> decide)
  have le := e.trans_le (Nat.find_min' ex (show R (weight H L).toNat from ⟨L,l,r,rfl⟩))
  omega

theorem sparse {r₀ b₀ : ℕ} (par : Adequate r₀ b₀ k w)
    (no : ¬ Rungs f A (directed f) r₀ b₀ 10) (d : Displays f D)
    (ref : References f A Q) (s : Sheet S) (joins : Joins D S (S.image mate) n)
    {η : ℝ} (pos : 0 < η) (lt : η ≤ 1) (bound : 8*(rows r₀ b₀ k w : ℝ) ≤ η*n) :
    ∃ P : Linkage D n, P.starts ⊆ S ∧ P.ends ⊆ S.image mate ∧
      (dense P Q η).card ≤ limit r₀ b₀ k w n η := by
  obtain ⟨P,p⟩ := lightest (refs Q) joins
  refine ⟨P,p.1,p.2.1,le_of_not_gt fun large ↦ no ?_⟩
  exact enlarge (denseFence.2 _ _ _ _ par _ _ _ d _ ref _ s _ p η pos lt bound large) d.1 (by decide)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
