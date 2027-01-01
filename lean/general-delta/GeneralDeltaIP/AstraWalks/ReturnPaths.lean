import GeneralDeltaIP.AstraWalks.Windows
import GeneralDeltaIP.AstraWalks.Bundle
import GeneralDeltaIP.AstraWalks.Splice

/-! # Cheap return paths between separated contact sets -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
open GainGraphs Finset Graphic.Grid GroupConstrainedIP disjointPathsForBatch_aux_Routing
open scoped Classical

variable {G : Type} [AddCommGroup G] {n e t : ℕ}
  {D : GainMultidigraph (Fin n) (Fin e) G} {C : Fin t → SimpleCycle D}
  {w : Fin t → ℝ} {d : Fin e → ℝ} {a : ℝ} {U : Finset (Fin t)}
  (H : Contacts C U)

theorem returns (h : Supply C w d a) {c k : ℕ} (ck : c < k) {p : ℝ} (link : Linked C w U p)
    {A B : Finset (Fin n)} (sep : Disjoint A B)
    (ha : p+k ≤ ∑ i ∈ H.charged A, w i) (hb : p+k ≤ ∑ i ∈ H.charged B, w i) :
    Bundle D d c (2*k*a) (fun W ↦ W.start ∈ A ∧ W.finish ∈ B) := by
  have sub (T) : H.charged T ⊆ U := (filter_subset _ _).trans H.sub
  obtain ⟨M,z,vol,valid,load⟩ := Pairing.coupling h link (sub A) (sub B)
    (disjoint_left.mpr fun _ u v ↦ disjoint_left.mp sep (mem_filter.mp u).2 (mem_filter.mp v).2)
    ha hb
  have pair (i : M) := valid i i.property
  choose P start stop price proj using fun i : M ↦ splice h.non (C (row i.val)) (C (col i.val))
    (H.touch _ (mem_filter.mp (pair i).2.1).1) (H.touch _ (mem_filter.mp (pair i).2.2.1).1)
    (pair i).2.2.2
  have cap (v) : (∑ i : M with v ∈ (P i).toWalk.verts, z i.val) ≤ 1 := by
    have l := load v
    rw [← sum_attach] at l
    rw [sum_filter]
    refine le_trans (sum_le_sum fun i _ ↦ ?_) l
    split
    · exact (ite_eq_left (proj i v (by assumption))).symm.le
    split
    · exact (pair i).1.le
    exact le_rfl
  obtain ⟨L,s,t,b⟩ := pathRounding D A B d P (fun i ↦ z i.val) k (a+a) h.non sep
    (by omega) (fun i ↦ (start i).symm ▸ (mem_filter.mp (pair i).2.1).2)
    (fun i ↦ (stop i).symm ▸ (mem_filter.mp (pair i).2.2.1).2)
    (fun i ↦ (pair i).1) (by rwa [← sum_attach] at vol) cap
    (fun i ↦ (price i).trans_lt (add_lt_add (h.cheap _) (h.cheap _)))
  refine bundle (fun i ↦ (L.path i).toWalk) h.non (b.le.trans (by apply le_of_eq; ring))
    (fun i ↦ ⟨s (starts_mem L i),t (ends_mem L i)⟩) ?_
  intro X hx
  obtain ⟨i,u⟩ := intact L X (hx.trans_lt ck)
  exact ⟨i,fun j hj ↦ u _ (tail_mem_verts _ hj)⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
