import GeneralDeltaIP.AstraTree.Graph
import GeneralDeltaIP.AstraTree.Plan

/-! # Every join partitions its part into at most three disjoint inputs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Tree

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Finset

variable {n : ℕ} {A : Tree n} {v w o : A.Vertex} {i j : A.Edge}
  {p q r : Option A.Edge} {D g k W B c : ℕ} {L : Space n}


@[simp] theorem none_input : none ∈ A.inputs v p ↔ A.leaf v := by
  unfold inputs
  split <;> simp_all

@[simp] theorem edge_input : some i ∈ A.inputs v p ↔ i ∈ A.incident v ∧ some i ≠ p := by
  unfold inputs
  split <;> simp_all

theorem degree (h : A.promise L D k) : (A.inputs v p).card ≤ 3 := by
  let S := univ.filter fun i ↦ i ∈ A.incident v ∧ some i ≠ p
  have u : S ⊆ A.incident v := fun _ h ↦ (mem_filter.mp h).2.1
  have w : (S.image some).card ≤ (A.incident v).card :=
    card_image_le.trans (card_le_card u)
  unfold inputs
  split
  · rename_i z
    apply (card_union_le ..).trans
    rw [card_singleton]
    exact (Nat.add_le_add_right (w.trans z) 1).trans (by decide)
  simpa only [union_empty] using w.trans (h.1 v)

@[simp] theorem mem_on {U : Finset A.Vertex} {a : Fin n} :
    a ∈ A.onNodes U ↔ A.home a ∈ U := by simp [onNodes]

@[simp] theorem self_nodes : v ∈ A.nodes v p := by
  cases p with
  | none => simp [nodes]
  | some i => rw [nodes]; split <;> simp

theorem child_nodes (h : i ∈ A.incident v) :
    A.nodes (A.other v i) (some i) = A.away v i := by simp [nodes,other_inc h,flip h]

theorem nesting (h : some i ∈ A.inputs v p) : A.away v i ⊂ A.nodes v p := by
  refine ⟨?_,fun e ↦ self_away (e self_nodes)⟩
  cases p with
  | none => simp [nodes]
  | some j =>
    rw [nodes]
    split
    · rename_i hj
      exact fun w hw ↦ mem_compl.mpr fun h' ↦
        (edge_input.mp h).2 (congrArg some (opposite (edge_input.mp h).1 hj hw h'))
    exact subset_univ _

theorem edge_mask (h : i ∈ A.incident v) :
    A.mask (A.child v (some i)) = A.side v i := by
  simp [mask,child,child_nodes h,side]

theorem parts (h : A.promise L D k) (a : Fin n) :
    a ∈ A.onNodes (A.nodes v p) ↔
    ∃ r ∈ A.inputs v p, a ∈ A.mask (A.child v r) := by
  rw [mem_on]
  constructor
  · intro ha
    rcases A.unique v (A.home a) with e|⟨i,⟨hi,u⟩,_⟩
    · exact ⟨none,none_input.mpr (e ▸ h.2.1 a),by simp [child,mask,part,e]⟩
    refine ⟨some i,edge_input.mpr ⟨hi,?_⟩,by simpa [edge_mask hi,side] using u⟩
    rintro rfl
    simp [nodes,hi,u] at ha
  rintro ⟨_|i,hi,ha⟩
  · have : A.home a = v := by simpa [mask,child,part] using ha
    rw [this]; exact self_nodes
  apply (nesting hi).1
  simpa [edge_mask (edge_input.mp hi).1,side] using ha

theorem separated (h : q ∈ A.inputs v p) (t : r ∈ A.inputs v p) (e : q ≠ r) :
    Disjoint (A.mask (A.child v q)) (A.mask (A.child v r)) := by
  apply disjoint_left.mpr
  intro a ha hb
  cases q <;> cases r
  · exact e rfl
  · simp [child,mask,part] at ha
    simp [edge_mask (edge_input.mp t).1,side,ha] at hb
  · simp [child,mask,part] at hb
    simp [edge_mask (edge_input.mp h).1,side,hb] at ha
  rw [edge_mask (edge_input.mp h).1] at ha
  rw [edge_mask (edge_input.mp t).1] at hb
  exact e (congrArg some (opposite (edge_input.mp h).1 (edge_input.mp t).1
    (mem_on.mp ha) (mem_on.mp hb)))

theorem take_input {d : ℕ} {a : Fin n} (h : a ∈ A.mask (A.port d (.inr (v,p)))) :
    ∃ r ∈ A.inputs v p, a ∈ A.mask (A.child v r) := by
  simp only [port] at h
  split at h
  · rename_i u
    exact ⟨_,(Finset.equivFin (A.inputs v p) |>.symm ⟨d,u⟩).property,h⟩
  simp [mask] at h

theorem ports_disjoint (d f : ℕ) (e : d ≠ f) :
    Disjoint (A.mask (A.port d (.inr (v,p)))) (A.mask (A.port f (.inr (v,p)))) := by
  simp only [port]
  split <;> split <;> simp [mask]
  rename_i h t
  apply separated ((A.inputs v p).equivFin.symm ⟨d,h⟩).property
    ((A.inputs v p).equivFin.symm ⟨f,t⟩).property
  intro z
  exact e (congrArg Fin.val ((A.inputs v p).equivFin.symm.injective (Subtype.ext z)))

theorem join (h : A.promise L D k) :
    Partition (A.mask (.inr (v,p))) (A.mask (A.port 0 (.inr (v,p))))
      (A.mask (A.port 1 (.inr (v,p)))) (A.mask (A.port 2 (.inr (v,p)))) := by
  refine ⟨?_,ports_disjoint _ _ (by decide),ports_disjoint _ _ (by decide),
    ports_disjoint _ _ (by decide)⟩
  ext a
  simp only [mem_union]
  rw [show A.mask (.inr (v,p)) = A.onNodes (A.nodes v p) from rfl,parts h]
  constructor
  · rintro ⟨r,hr,ha⟩
    let I := A.inputs v p
    let d := I.equivFin ⟨r,hr⟩
    have hit : a ∈ A.mask (A.port d.val (.inr (v,p))) := by
      simp only [port]
      rw [dite_eq_left (show d.val < (A.inputs v p).card from d.isLt)]
      change a ∈ A.mask (A.child v (I.equivFin.symm d))
      rw [show I.equivFin.symm d = ⟨r,hr⟩ from I.equivFin.symm_apply_apply _]
      exact ha
    have z := d.isLt.trans_le (degree h)
    rcases (show d.val = 0 ∨ d.val = 1 ∨ d.val = 2 by omega) with e|e|e <;>
      rw [e] at hit <;> tauto
  rintro ((hg|hg)|hg) <;> exact take_input hg

def plan (h : A.promise L D k) : Box.Plan n where
  t := A.slots
  set := A.region
  tip := A.tips
  a := A.dep 0
  b := A.dep 1
  c := A.dep 2
  valid := by
    intro x hx
    simp only [region,dep,Equiv.symm_apply_apply]
    cases e : A.number.symm x with
    | inl _ => simp [tips,e] at hx
    | inr y => exact join h

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Tree
