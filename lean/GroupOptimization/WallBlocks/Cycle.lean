module

public import GroupOptimization.WallBlocks.Window
import all GroupOptimization.Digraph.OrderedTraversalFence
import all GroupOptimization.EP.QuotientWallBridge

/-!
# Closing a subchain using a linkage in its exterior

Restrict the existing width-W connectors to w members. Restrict each
cluster's terminals to the actual ends of its two incident linkages.
Only the last linkage may have any internal vertices, and they lie
outside all the retained clusters.
-/

namespace GroupOptimization.WallBridge.Blocks.Window

open DirectedPaths FenceTraversals Finset

variable {V : Type*} [DecidableEq V] {D H : Digraph V} {W p l w : ℕ}
    {P : Chain D W p} (J : Window p l)

public theorem inj : Function.Injective J.idx :=
  fun i j e ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val e : J.start+i.val = J.start+j.val))

private def prev (i : Fin l) : Fin l :=
  ⟨if i.val = 0 then l-1 else i.val-1,by split <;> omega⟩

private theorem turn (i : Fin l) : after (prev i) = i := by
  apply Fin.ext
  change ((if i.val = 0 then l-1 else i.val-1)+1)%l = i.val
  split
  · rw [Nat.sub_add_cancel (by omega),Nat.mod_self]
    omega
  rw [Nat.sub_add_cancel (by omega),Nat.mod_eq_of_lt i.isLt]

private theorem back (i : Fin l) : prev (after i) = i := by
  have h : Function.Injective (@after l) :=
    Finite.injective_iff_surjective.mpr fun i ↦ ⟨prev i,turn i⟩
  exact h (turn _)

private theorem disj {x : V} {i j : Fin p}
    (ha : x ∈ (P.cluster i).inputs) (hb : x ∈ (P.cluster j).outputs) : False := by
  obtain rfl := same P ((P.cluster _).incoming _ ha) ((P.cluster _).outgoing _ hb)
  exact disjoint_left.mp (P.cluster i).apart ha hb

private theorem interior (Q : DirPath (J.exterior P H)) {v : V}
    (hv : v ∈ Q.verts.tail.dropLast) : v ∉ J.area P := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
  have len := hi
  simp only [List.length_dropLast,List.length_tail] at len
  have in' := List.isChain_iff_getElem.mp Q.chain i (by omega)
  have out := List.isChain_iff_getElem.mp Q.chain (i+1) (by omega)
  rw [List.getElem_dropLast,List.getElem_tail]
  intro hm
  exact disj (in'.2.2 hm) (out.2.1 hm)

private theorem links (N : Normal P) (hw : w ≤ W) (sub : P.graph ≤ H)
    (E : Linkage (J.exterior P H) w)
    (hs : E.starts ⊆ (P.cluster J.last).outputs) (ht : E.ends ⊆ (P.cluster J.first).inputs)
    (i : Fin l) :
    ∃ L : Linkage H w, L.starts ⊆ (P.cluster (J.idx i)).outputs ∧
      L.ends ⊆ (P.cluster (J.idx (after i))).inputs ∧
      ∀ a v, v ∈ (L.paths a).verts.tail.dropLast → v ∉ J.area P ∧ i.val+1 = l := by
  by_cases hi : i.val+1 < l
  · let g : false = true ∨ (J.idx i).val+1 < p := Or.inr (J.succ i hi)
    let A := P.link (J.idx i) g
    have inc : A.arcGraph ≤ H := fun _ _ h ↦ sub (.inr ⟨_,_,h⟩)
    let L := restrictL (castLink A inc) (Fin.castLEEmb hw)
    refine ⟨L,?_,?_,?_⟩
    · intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact output (P := P) (J.idx i) g ((Fin.castLEEmb hw) a)
    · intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      rw [← J.advance i hi]
      exact input (P := P) _ g ((Fin.castLEEmb hw) a)
    intro a v hv
    change v ∈ (A.paths ((Fin.castLEEmb hw) a)).verts.tail.dropLast at hv
    simp [A,N.direct] at hv
  have le : E.arcGraph ≤ H := (arcs E).trans (fun _ _ he ↦ he.1)
  have he := J.wrap i hi
  rw [he.1,he.2]
  exact ⟨castLink E le,hs,ht,fun _ _ hv ↦ ⟨J.interior _ hv,by omega⟩⟩

private def trim (C : VertexCluster D W) (inc : C.graph ≤ H) (I O : Finset V)
    (hi : I ⊆ C.inputs) (ho : O ⊆ C.outputs) (ci : I.card = w) (co : O.card = w) :
    VertexCluster H w where
  nodes := C.nodes
  graph := C.graph
  sub _ _ h := ⟨(C.sub h).1,(C.sub h).2.1,inc h⟩
  inputs := I
  outputs := O
  incoming x hx := C.incoming x (hi hx)
  outgoing x hx := C.outgoing x (ho hx)
  apart := C.apart.mono hi ho
  left := ci
  right := co
  linked _ _ h₁ h₂ := C.linked _ _ (Subset.trans h₁ hi) (Subset.trans h₂ ho)

/-- A width-w linkage across the exterior provides the actual closing
link, even if all the original terminal sets were larger. -/
public theorem cycle (N : Normal P) (hw : w ≤ W) (sub : P.graph ≤ H)
    (E : Linkage (J.exterior P H) w)
    (hs : E.starts ⊆ (P.cluster J.last).outputs) (ht : E.ends ⊆ (P.cluster J.first).inputs) :
    Nonempty (VertexCycle H w l) := by
  choose L h₁ h₂ hm using J.links N hw sub E hs ht
  have he (i : Fin l) : (L (prev i)).ends ⊆ (P.cluster (J.idx i)).inputs := by
    simpa only [turn] using h₂ (prev i)
  let C i := trim (P.cluster (J.idx i)) (H := H) (fun _ _ e ↦ sub (.inl ⟨_,e⟩))
    _ _ (he i) (h₁ i) (Linkage.card_ends _) (Linkage.card_starts _)
  have status i v (hv : (L i).UsesVertex v) :
      v ∈ (P.cluster (J.idx i)).outputs ∨ v ∈ (P.cluster (J.idx (after i))).inputs ∨
        v ∉ J.area P ∧ i.val+1 = l := by
    obtain ⟨a,ha⟩ := hv
    have hstart := h₁ i (mem_image_of_mem _ (mem_univ a))
    have hend := h₂ i (mem_image_of_mem _ (mem_univ a))
    have len := length_of_distinct _ (start_mem ((L i).paths a)) (finish_mem _) (by
      intro hh
      exact disj hend (hh ▸ hstart))
    rw [RootedWall.path_frame _ len] at ha
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|h|rfl
    · exact .inl hstart
    · exact .inr (.inr (hm i a v h))
    exact .inr (.inl hend)
  refine ⟨⟨C,fun _ _ h ↦ P.distinct (J.inj.ne h),fun i _ ↦ L i,fun _ _ ↦ rfl,
    fun i _ ↦ congrArg (fun k ↦ (L k).ends) (back i).symm,
    fun i _ a j v h hv ↦ (hm i a v h).1 ⟨j,hv⟩,?_⟩⟩
  intro i _ j _ h v hv hw'
  rcases status i v hv with hi|hi|hi <;> rcases status j v hw' with hj|hj|hj
  · exact h (J.inj (same P ((P.cluster _).outgoing _ hi) ((P.cluster _).outgoing _ hj)))
  · exact disj hj hi
  · exact hj.1 ⟨_,(P.cluster _).outgoing _ hi⟩
  · exact disj hi hj
  · have he' := J.inj (same P ((P.cluster _).incoming _ hi) ((P.cluster _).incoming _ hj))
    exact h ((back i).symm.trans ((congrArg prev he').trans (back j)))
  · exact hj.1 ⟨_,(P.cluster _).incoming _ hi⟩
  · exact hi.1 ⟨_,(P.cluster _).outgoing _ hj⟩
  · exact hi.1 ⟨_,(P.cluster _).incoming _ hj⟩
  exact h (Fin.ext (Nat.succ.inj (hi.2.trans hj.2.symm)))

end GroupOptimization.WallBridge.Blocks.Window
