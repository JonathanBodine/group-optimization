import GeneralDeltaIP.AstraWalks.Sides
import GeneralDeltaIP.AstraWalks.Timed
import GeneralDeltaIP.BothReadings.Results

/-! # Both readings of the references, with one orientation for the anchors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

open Readings
variable {B : Linkage D m} {e : (Fin r × Bool) ≃ Fin m}

def Reads (Q : Linkage D r) (B : Linkage D m) (e : (Fin r × Bool) ≃ Fin m) :=
  ∀ i d, (B.paths (e (i,d))).verts = readPath (Q.paths i).verts d

theorem graph (d : Displays f D) (h : Reads Q B e) : B.arcGraph = refs Q := by
  have le : Q.arcGraph ≤ B.arcGraph := by
    rintro x y ⟨i,t⟩
    refine ⟨e (i,false),?_⟩
    unfold DirWalk.HasArc
    rw [h]
    exact t
  have sym := Readings.symmetric (L := fun i ↦ (Q.paths i).verts) d h
  apply le_antisymm
  · rintro x y ⟨i,t⟩
    obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective i
    have ch := Clip.self_chain Q j
    cases b
    · left
      apply Clip.chain_iff.mp ch
      unfold DirWalk.HasArc at t
      rw [h] at t
      exact t
    right
    have k : (B.paths (e (j,true))).verts.IsChain (fun u v ↦ Q.arcGraph.Adj (mate v) (mate u)) := by
      rw [h,readPath,List.isChain_map,List.isChain_reverse]
      exact ch.imp fun _ _ a ↦ by simpa only [mate_twice] using a
    exact Clip.chain_iff.mp k x y t
  intro x y a
  rcases a with g|g
  · exact le g
  simpa only [mate_twice] using sym.2 (le g)

def orient (e : (Fin r × Bool) ≃ Fin m) (b : Bool) : Fin r ↪ Fin m :=
  ⟨fun i ↦ e (i,b),fun _ _ h ↦ congrArg Prod.fst (e.injective h)⟩

theorem oriented (h : Reads Q B e) (ref : References f A Q) (d : Bool) :
    References f A (Tracks.pick B (orient e d)) := by
  let R := Tracks.pick B (orient e d)
  have eq (i) : (R.paths i).verts = readPath (Q.paths i).verts d := h i d
  have same (i) : used (R.paths i).verts = used (Q.paths i).verts := by
    rw [eq]
    cases d <;> simp [used,readPath,List.map_map,Function.comp_def,mate]
  obtain ⟨H,T,a,b,c⟩ := ref.2
  refine ⟨⟨?_,fun i j ne ↦ by
    change Disjoint (used (R.paths i).verts) (used (R.paths j).verts)
    rw [same,same]; exact ref.1.2 ne⟩,?_⟩
  · intro i
    refine ⟨(R.paths i).nonempty,(R.paths i).chain,?_⟩
    change ((R.paths i).verts.map Prod.fst).Nodup
    rw [eq]
    cases d <;> simpa [readPath,List.map_map,Function.comp_def,mate] using (ref.1.1 i).2.2
  cases d
  · refine ⟨H,T,a,b,?_⟩
    intro i
    obtain ⟨ha,he,te,ta⟩ := c i
    refine ⟨ha,he.trans ?_,te.trans ?_,ta⟩
    · change _ = (R.paths i).start
      simp [DirPath.start,DirWalk.start,eq,readPath]
    change _ = (R.paths i).finish
    simp [DirPath.finish,DirWalk.finish,eq,readPath]
  refine ⟨fun i ↦ reverse (T i),fun i ↦ reverse (H i),load_reverse b,load_reverse a,?_⟩
  intro i
  obtain ⟨ha,he,te,ta⟩ := c i
  change _ ∧ _ = (R.paths i).start ∧ _ = (R.paths i).finish ∧ _
  rw [reverse_start,reverse_finish,reverse_start,reverse_finish,he,te]
  refine ⟨ta,?_,?_,ha⟩ <;>
    simp [DirPath.start,DirWalk.start,DirPath.finish,DirWalk.finish,eq,readPath]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
