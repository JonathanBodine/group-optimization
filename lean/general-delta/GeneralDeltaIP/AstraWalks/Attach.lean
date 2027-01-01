import GeneralDeltaIP.AstraWalks.Load
import GeneralDeltaIP.AstraWalks.Threshold
import GeneralDeltaIP.Tracks.Select

/-! # Terminal paths from clipped, consistently oriented references -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

def widen (le : D ≤ H) (p : DirPath D) : DirPath H :=
  ⟨⟨p.verts,p.nonempty,p.chain.imp fun _ _ e ↦ le e⟩,p.nodup⟩

theorem front (p : DirPath D) (m : x ∈ p.verts) :
    ∃ t : DirPath D, t.verts ⊆ p.verts ∧ t.start = p.start ∧ t.finish = x := by
  have ord : p.verts.idxOf p.start ≤ p.verts.idxOf x := by
    have e := List.get_idxOf p.nodup (⟨0,List.length_pos_iff.mpr p.nonempty⟩ : Fin p.verts.length)
    have eq : p.verts.get ⟨0,List.length_pos_iff.mpr p.nonempty⟩ = p.start := List.getElem_zero _
    rw [eq] at e
    rw [e]
    exact Nat.zero_le _
  obtain ⟨t,s,l,r⟩ := slice p (List.head_mem _) m ord
  exact ⟨t,s.sublist.subset,l,r⟩

theorem rear (p : DirPath D) (m : x ∈ p.verts) :
    ∃ t : DirPath D, t.verts ⊆ p.verts ∧ t.start = x ∧ t.finish = p.finish := by
  have ord : p.verts.idxOf x ≤ p.verts.idxOf p.finish := by
    have pos := List.length_pos_iff.mpr p.nonempty
    have e := List.get_idxOf p.nodup (⟨p.verts.length-1,by omega⟩ : Fin p.verts.length)
    have eq : p.verts.get ⟨p.verts.length-1,by omega⟩ = p.finish :=
      (List.getLast_eq_getElem p.nonempty).symm
    rw [eq] at e
    rw [e]
    exact Nat.le_pred_of_lt (List.idxOf_lt_length_of_mem m)
  obtain ⟨t,s,l,r⟩ := slice p m (List.getLast_mem _) ord
  exact ⟨t,s.sublist.subset,l,r⟩

theorem attach (le : D ≤ directed f) (h : References f A Q)
    (F : AlternatingFence D k s) (g e : Fin s ↪ Fin r) (U W : Linkage D s)
    (lu : Load U.paths 1) (lw : Load W.paths 1)
    (ends : ∀ i, (U.paths i).start = (F.cols.paths i).finish ∧
        (U.paths i).finish ∈ (Q.paths (g i)).verts ∧
        (W.paths i).finish = (F.cols.paths i).start ∧
        (W.paths i).start ∈ (Q.paths (e i)).verts) : Anchor f A F.cols 6 := by
  obtain ⟨Z,B,z,a,p⟩ := h.2
  choose T sub l y using fun i ↦ front (Q.paths (e i)) (ends i).2.2.2
  choose R sub' v j using fun i ↦ rear (Q.paths (g i)) (ends i).2.1
  have one := spread h.1
  obtain ⟨K,k,u⟩ := merge (restrict (B := Z ∘ e) z e (fun _ ↦ List.Subset.refl _))
    (restrict (B := fun i ↦ widen le (T i)) one e sub)
    (fun i ↦ (p (e i)).2.1.trans (l i).symm)
  obtain ⟨K',k',u'⟩ := merge (restrict (B := fun i ↦ widen le (R i)) one g sub')
    (restrict (B := B ∘ g) a g (fun _ ↦ List.Subset.refl _))
    (fun i ↦ (j i).trans (p (g i)).2.2.1.symm)
  obtain ⟨L,c,d⟩ := merge k (B := widen le ∘ W.paths) lw (fun i ↦ (u i).2.trans (y i))
  obtain ⟨M,c',d'⟩ := merge (A := widen le ∘ U.paths) lu k' (fun i ↦
    (v i).symm.trans (u' i).1.symm)
  refine ⟨L,M,c,c',?_⟩
  intro i
  refine ⟨?_,(d i).2.trans (ends i).2.2.1,(d' i).1.trans (ends i).1,?_⟩
  · rw [(d i).1,(u i).1]
    exact (p _).1
  rw [(d' i).2,(u' i).2]
  exact (p _).2.2.2

def crop (F : AlternatingFence D (2*s) s) (rr : r ≤ s) (bb : b ≤ s) :
    AlternatingFence D (2*r) b :=
  let e := Fin.castLEEmb (Nat.mul_le_mul_left 2 rr)
  let g := Fin.castLEEmb bb
  { rows := Tracks.pick F.rows e
    cols := Tracks.pick F.cols g
    contact := fun i j ↦ F.contact (e i) (g j)
    onRow := fun _ _ ↦ F.onRow _ _
    onCol := fun _ _ ↦ F.onCol _ _
    allCommon := fun _ _ ↦ F.allCommon _ _
    colOrder := fun j i k h ↦ F.colOrder (g j) (e i) (e k) h
    rowOrder := fun i j k h ↦ F.rowOrder (e i) (g j) (g k) h
    disjointEnds := fun _ _ ↦ F.disjointEnds _ _ }

theorem shrink {c : ℕ} (rr : r ≤ s) (bb : b ≤ s) (h : Rungs f A D s s c) :
    Rungs f A D r b c := by
  obtain ⟨F,one,H,T,a,t,l⟩ := h
  let g := Fin.castLEEmb bb
  have sub (x) (hx : (crop F rr bb).UsesVertex x) : F.UsesVertex x := by
    rcases hx with ⟨i,h⟩|⟨i,h⟩
    · exact .inl ⟨Fin.castLE (Nat.mul_le_mul_left 2 rr) i,h⟩
    exact .inr ⟨g i,h⟩
  exact ⟨crop F rr bb,fun x hx k ↦ one x (sub _ hx) (sub _ k),H ∘ g,T ∘ g,
    restrict a g (fun _ ↦ List.Subset.refl _),restrict t g (fun _ ↦ List.Subset.refl _),
    fun i ↦ l (g i)⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
