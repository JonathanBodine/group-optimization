import GeneralDeltaIP.Paper2.TUBalance
import GeneralDeltaIP.Paper2.TUKernels

/-! # The signed laminar decomposition and its stacked TU systems

Use the stronger direct counting lemma for *every* proper tree. For total
unimodularity choose a Ghouila–Houri signing in each bag, determine a relative
sign on each link, and realize all relative signs simultaneously. This also
handles arbitrary subcollections of the bags by restricting the stack.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

open Polyhedra StarRefinement LaminarTrees
open scoped Classical

namespace Assembly

open Binary.Glue
open private label_at_end from GroupOptimization.TU.StarRefinement

variable {n : ℕ} {o : Output}

private theorem Valid.bag_inj (h : Valid o n) : Function.Injective (bag o) := by
  intro i j eq
  exact List.nodup_iff_injective_getElem.mp (List.Nodup.of_map Bag.id h.proper.1.2.1) eq

private theorem Valid.id_inj (h : Valid o n) {i j : Index o} (e : (bag o i).id = (bag o j).id) :
    i = j :=
  h.bag_inj (List.inj_on_of_nodup_map h.proper.1.2.1 (bag_mem _ _) (bag_mem _ _) e)

private theorem Valid.ends (h : Valid o n) {l : Link} (hl : l ∈ o.tree.links) :
    ∃ i j : Index o, (bag o i).id = l.left ∧ (bag o j).id = l.right ∧ i ≠ j := by
  obtain ⟨left,right,ne⟩ := h.proper.1.2.2.2.1 l hl
  obtain ⟨b,hb,eb⟩ := List.mem_map.mp left
  obtain ⟨c,hc,ec⟩ := List.mem_map.mp right
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
  refine ⟨i,j,eb,ec,?_⟩
  rintro rfl
  apply ne
  rw [← eb,← ec]
  exact Relation.EqvGen.refl _

variable (u : ∀ i : Index o, Fin (data o i).rows → ℤ)
    (good : ∀ i k, Ternary (activity (data o i).matrix (u i) k))

include good in
private theorem Valid.link_sign (h : Valid o n) (l : Link) :
    ∃ s, UnitSign s ∧ (l ∈ o.tree.links → ∀ i j : Index o,
      (bag o i).id = l.left → (bag o j).id = l.right →
      ∀ a ∈ l.keys, Ternary (response o i (u i) a + response o j (u j) a * s)) := by
  by_cases hl : l ∈ o.tree.links
  · obtain ⟨i,j,hi,hj,_⟩ := h.ends hl
    let x := axis o i l
    have off : ∀ a ∉ l.keys, x a = 0 := fun _ ha ↦ ite_eq_right ha
    have nd := (List.nodup_flatMap.mp h.proper.2.1.2.2.1).1 l hl
    obtain ⟨s,hs,align⟩ := pair_signs _ nd (h.arity i hl (.inl hi))
      (response o i (u i)) (response o j (u j)) x
      (h.response_ternary i _ (good i)) (h.response_ternary j _ (good j))
      (fun _ ha ↦ h.axis_unit i hl (.inl hi) ha)
      (fun len ↦ ⟨response_orthogonal i _ _ x off (h.annihilate hl hi hj len).1,
        response_orthogonal j _ _ x off (h.annihilate hl hi hj len).2⟩)
    refine ⟨s,hs,?_⟩
    intro _ p q hp hq
    rw [h.id_inj (hp.trans hi.symm),h.id_inj (hq.trans hj.symm)]
    exact align
  · exact ⟨1,.inl rfl,fun e ↦ (hl e).elim⟩

include good in
private theorem Valid.aligned (h : Valid o n) :
    ∃ f : ℕ → ℤ, (∀ i, UnitSign (f i)) ∧ ∀ a : ℕ, Ternary
      (∑ i : Index o, response o i (u i) a * f (bag o i).id) := by
  choose ρ hρ hit using h.link_sign u good
  obtain ⟨f,unit,pair⟩ := synchronize h.proper.1 ρ (fun l _ ↦ hρ l)
  refine ⟨f,unit,fun a ↦ ?_⟩
  by_cases physical : a < n
  · obtain ⟨b,⟨hb,ha⟩,unique⟩ := h.proper.2.1.2.1 ⟨a,physical⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    rw [Finset.sum_eq_single i]
    · exact ternary_scale (h.response_ternary i _ (good i) a) (unit _)
    · intro j _ ne
      have off : a ∉ (bag o j).labels := fun e ↦ ne (h.bag_inj (unique _ ⟨bag_mem o j,e⟩))
      rw [response_zero _ _ _ off,zero_mul]
    · simp
  by_cases virtual : ∃ l ∈ o.tree.links, a ∈ l.keys
  · obtain ⟨l,hl,ha⟩ := virtual
    obtain ⟨i,j,hi,hj,ne⟩ := h.ends hl
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Index o))) ?_]
    · rw [Finset.sum_pair ne,hi,hj,pair l hl]
      have bound := ternary_scale (hit l hl i j hi hj a ha) (unit l.left)
      simpa only [add_mul,mul_assoc] using bound
    · intro k _ hk
      have off : a ∉ (bag o k).labels := by
        intro hk'
        have inc := label_at_end h.proper.2.1 (bag_mem _ _) hl ha hk'
        apply hk
        simp only [Finset.mem_insert,Finset.mem_singleton]
        exact inc.imp (fun e ↦ h.id_inj (e.trans hi.symm)) (fun e ↦ h.id_inj (e.trans hj.symm))
      rw [response_zero _ _ _ off,zero_mul]
  · left
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have off : a ∉ (bag o i).labels := by
      intro hi
      obtain ⟨l,hl,_,ha⟩ := (h.proper.2.1.2.2.2.2 _ (bag_mem o i) a (by omega)).mp hi
      exact virtual ⟨l,hl,ha⟩
    rw [response_zero _ _ _ off,zero_mul]

private def whole (o : Output) {J : Type} (key : J → ℕ) :
    Matrix (Σ i : Index o, Fin (data o i).rows) J ℤ :=
  Matrix.of fun r j ↦ entry o r.1 r.2 (key j)

private theorem Valid.whole_tu (h : Valid o n) {J : Type} [Fintype J] (key : J → ℕ) :
    (whole o key).IsTotallyUnimodular := by
  rw [tu_iff_rows]
  intro x
  choose v bits ok using fun i : Index o ↦
    (tu_iff_rows _).mp (h.tu i) (fun a ↦ x ⟨i,a⟩)
  obtain ⟨f,unit,bound⟩ := h.aligned v ok
  refine ⟨fun r ↦ v r.1 r.2 * f (bag o r.1).id,fun r ↦
    matches_scale (bits _ _) (unit _),fun j ↦ ?_⟩
  simp only [activity,whole,Matrix.of_apply,Fintype.sum_sigma,← mul_assoc,← Finset.sum_mul]
  exact bound (key j)

theorem Valid.allKernels (h : Valid o n) : AllKernels o := by
  intro s
  refine ⟨?_,coupled o s ℤ,coupled o s ℝ⟩
  exact (h.whole_tu (Subtype.val : ↥(labels o s) → ℕ)).submatrix
    (fun r : Rows o s ↦ ⟨r.1.val,r.2⟩) id

end Assembly

theorem signedLaminarTrees : SignedLaminarTrees := by
  obtain ⟨_,p,_,C,d,_,_,_,_,_,run⟩ := LaminarTrees.main
  refine ⟨p,C,d,?_⟩
  intro r n A hn tu
  have tern (i j) : Ternary (A i j) := by
    have h := abs_le.mp ((sign_iff_abs_le _).mp (tu.apply i j))
    unfold Ternary
    omega
  obtain ⟨o,_,_,correct,_,_,_,_,binary⟩ := run r n A hn tern tu
  obtain ⟨M,hm,tree⟩ := correct.2.2.1
  have valid : Assembly.Valid o n := ⟨tree.1,correct.2.2.2⟩
  obtain ⟨bags,occ⟩ := LaminarTrees.proper_size hn tree.1
  exact ⟨o,binary,⟨by omega,by omega,⟨M,hm,tree⟩,valid.spec,separatedCenters tree.1.2.1,
    valid.opposition,valid.exact tree⟩,valid.allKernels⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2
