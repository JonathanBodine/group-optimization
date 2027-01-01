import GeneralDeltaIP.AstraWalks.ReturnPaths

/-! # Paths in the group cover with incompatible final labels -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GainGraphs Finset Graphic.Grid GroupConstrainedIP disjointPathsForBatch_aux_CycleLift
open disjointPathsForBatch_aux_Routing
open scoped Classical
open private disjointPathsForBatch_aux_rebase_simple disjointPathsForBatch_aux_rebase_projects
  disjointPathsForBatch_aux_forget RootedAt.disjointPathsForBatch_aux_perm
  from GroupOptimization.GroupConstrainedIP.Lemmas.FlowAlgorithm

variable {G : Type} [AddCommGroup G] {n e t q : ℕ}
  {D : GainMultidigraph (Fin n) (Fin e) G} {C : Fin t → SimpleCycle D}
  {w : Fin t → ℝ} {d : Fin e → ℝ} {a : ℝ} {U : Finset (Fin t)}
  (H : Contacts C U)

private theorem labels {g : Fin q ≃ G} {u v : Node n q} {l : List (Edge e q)}
    (h : Follows (graph g D) u l v) :
    g (col v) = g (col u) + ((l.map row).map D.gain).sum := by
  induction l generalizing u with
  | nil => obtain rfl : u = v := h; simp
  | cons j l ih =>
    obtain ⟨rfl,h⟩ := h
    simpa [graph,flat,atNode,add_assoc] using ih h

theorem detours (h : Supply C w d a) {c k : ℕ} (g : Fin q ≃ G) (big : c*q < k)
    {S : Finset (Fin n)} (hs : (k : ℝ) ≤ ∑ i ∈ H.charged S, w i) :
    Bundle D d c (k*a) (fun W ↦ W.start ∈ S ∧ W.finish ∈ S ∧
      W.gain ≠ refGain H.R W.finish - refGain H.R W.start) := by
  let A := univ.filter fun v : Node n q ↦ row v ∈ S ∧ g (col v) = refGain H.R (row v)
  let B := univ.filter fun v : Node n q ↦ row v ∈ S ∧ g (col v) ≠ refGain H.R (row v)
  have dis : Disjoint A B := disjoint_left.mpr fun _ ha hb ↦
    (mem_filter.mp hb).2.2 (mem_filter.mp ha).2.2
  let I := H.charged S
  let rt (i : I) := rootAt _ (H.touch i (mem_filter.mp i.property).1)
  let P (i : I) : ArcPath (graph g D) :=
    ⟨rebase g (C i) (rt i) (refGain H.R (H.x i)),
      disjointPathsForBatch_aux_rebase_simple _ _ _ _ (h.gain i)⟩
  let cost (j : Edge e q) := d (row j)
  have mem (i : I) : H.x i ∈ S := (mem_filter.mp i.property).2
  have left (i : I) : (P i).start ∈ A := by simp [P,A,rebase,atNode,mem i]
  have right (i : I) : (P i).finish ∈ B := by simp [P,B,rebase,atNode,mem i,h.gain i]
  have load (v : Node n q) : (∑ i : I with v ∈ (P i).toWalk.verts, w i.val) ≤ 1 := by
    have le (i : I) (hi : v ∈ (P i).toWalk.verts) : row v ∈ (C i).verts :=
      disjointPathsForBatch_aux_rebase_projects g _ (rt i) _ hi
    rw [sum_filter]
    let f (i : Fin t) := if row v ∈ (C i).verts then w i else 0
    have l : ∑ i ∈ I, f i ≤ 1 := by
      have b := h.load (row v)
      rw [sum_filter] at b
      exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ I)
        (fun i _ _ ↦ by unfold f; split; exact (h.mass _).le; exact le_rfl)) b
    rw [← sum_attach] at l
    refine le_trans (sum_le_sum fun i _ ↦ ?_) l
    unfold f
    split
    · exact (ite_eq_left (le i (by assumption))).symm.le
    split
    · exact (h.mass _).le
    exact le_rfl
  have cheap (i : I) : ((P i).arcs.map cost).sum < a := by
    change (((indexed g D (rt i).turn (refGain H.R (H.x i))).map (d ∘ row))).sum < a
    rw [← List.map_map,disjointPathsForBatch_aux_forget,
      ((RootedAt.disjointPathsForBatch_aux_perm (rt i)).map d).sum_eq]
    exact h.cheap _
  obtain ⟨L,first,last,price⟩ := pathRounding (graph g D) A B cost P (fun i ↦ w i.val) k a
    (fun _ ↦ h.non _) dis (by omega) left right (fun i ↦ h.mass _) (by rwa [← sum_attach] at hs)
    load cheap
  refine bundle (fun i ↦ project (L.path i).toWalk) h.non ?_ ?_ ?_
  · simpa only [project,List.map_map,Function.comp_def,cost] using price.le
  · intro i
    obtain ⟨sa,eq⟩ := (mem_filter.mp (first (starts_mem L i))).2
    obtain ⟨sb,ne⟩ := (mem_filter.mp (last (ends_mem L i))).2
    refine ⟨sa,sb,fun bad ↦ ne ?_⟩
    have b := labels (L.path i).follows
    rw [eq] at b
    exact b.trans (add_eq_of_eq_sub' bad)
  intro X hx
  let Y := (X ×ˢ (univ : Finset (Fin q))).image (fun p ↦ pack p.1 p.2)
  have bound : Y.card < k := card_image_le.trans_lt (by
    rw [card_product,card_univ,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hx).trans_lt big)
  obtain ⟨i,fresh⟩ := intact L Y bound
  refine ⟨i,fun j hj bad ↦ ?_⟩
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
  apply fresh _ (tail_mem_verts _ hb)
  exact mem_image.mpr ⟨(D.tail (row b),col b),mem_product.mpr ⟨bad,mem_univ _⟩,rfl⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
