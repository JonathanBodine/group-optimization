import TrimodularIP.Sites.TightSlacks

/-! # Claim 5.C. Six hit sets through a hit site suffice -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

theorem pick_hits (h : LocalData D F γ I) (hp : p ∈ I)
    (hv : InQ3 D F v) (he : Over D I v (halfSite p))
    (m : ℕ) (hq : 0 ≤ q) (ho : realVec q ∈ orth (freeSpace D F I))
    (hs : reading D F q v = beta q) (hb : beta q = (m:ℝ)/3) :
    ∃ Z : Finset (Index ι κ → ℤ), Z.card ≤ m ∧
      (∀ t ∈ Z, Cancellation D F I t ∧ beta t = 1/3 ∧ p ∈ hitSet h t) ∧
      ∀ i ∈ I, (∀ t ∈ Z, i ∉ hitSet h t) → normal h q i ≤ -(m:ℝ)/3 := by
  induction m generalizing q with
  | zero =>
    refine ⟨∅,by simp,by simp,fun i hi _ ↦ ?_⟩
    rw [normal_in h q hi]
    norm_num at hb ⊢
    exact lower_only F hq hb (unit_eval h ⟨i,hi⟩).1.nonneg
  | succ m ih =>
    have hp' : 0 < beta q := by rw [hb]; positivity
    obtain ⟨t,ht,hle,htp⟩ := summand h hq ho (-rhs) (by
      rw [dotProduct_neg];exact neg_neg_of_pos hp')
    rw [dotProduct_neg,neg_lt_zero] at htp
    have hsub := sub_nonneg.mpr hle
    have hs' := read_add D F (q-t) t v
    have hb' := beta_add (q-t) t
    rw [sub_add_cancel] at hs' hb'
    have ht1 := slack_nn ht.2 hv
    have ht2 := slack_nn hsub hv
    unfold slack at ht1 ht2
    have hte : reading D F t v = beta t := by linarith
    have htt : normal h t ⬝ᵥ halfSite p = beta t := by
      rw [← over_dot h he,normal_read h ht,hte]
    obtain ⟨hb1,hp1⟩ := half_tight h hp ht htp htt
    have ho' : realVec (q-t) ∈ orth (freeSpace D F I) := by
      have he' := realVecAdd (q-t) t
      rw [sub_add_cancel] at he'
      rw [show realVec (q-t) = realVec q - realVec t by rw [he',add_sub_cancel_right]]
      exact Submodule.sub_mem _ ho ht.1.elementary.mem
    obtain ⟨Z,hZ,hZ',hf⟩ := ih hsub ho' (by linarith) (by push_cast at hb;linarith)
    refine ⟨insert t Z, (card_insert_le _ _).trans (by omega),?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨ht,hb1,hp1⟩
      exact hZ' a ha
    intro i hi hn
    have hg := hf i hi (fun s hs ↦ hn s (mem_insert_of_mem hs))
    have hti := (normal_hit h ht hb1 hi).resolve_left fun e ↦
      hn t (mem_insert_self _ _) (mem_filter.mpr ⟨hi,e⟩)
    have hr := read_add D F (q-t) t (realVec (lift h ⟨i,hi⟩))
    rw [sub_add_cancel] at hr
    rw [normal_in h _ hi,coeff] at hg hti ⊢
    push_cast
    linarith


theorem six (h : LocalData D F γ I) (hp : p ∈ I) (hit : Hit h {p}) :
    ∃ Z : Finset (Index ι κ → ℤ), Z.card ≤ 6 ∧
      (∀ q ∈ Z, Cancellation D F I q ∧ beta q = 1/3 ∧ p ∈ hitSet h q) ∧
      ∀ i ∈ I, i ≠ p → Hit h {p,i} → ∃ q ∈ Z, i ∈ hitSet h q := by
  let J := (I.erase p).filter fun i ↦ Hit h {p,i}
  have hs : J ⊆ I.erase p := filter_subset _ _
  obtain ⟨v,hc,he⟩ := half_chart h hp hit
  obtain ⟨q,hq,hb,hr⟩ := tangent_slacks hc
    (fun _ hd ↦ six_integral hc he hs hd)
    (fun _ hd ↦ six_bound h hp hit hc he hs (fun i hi ↦ (mem_filter.mp hi).2) hd)
  have h0 (S) (hS : S ⊆ I.erase p) : wt D S v = 0 := by
    rw [wt_eval]
    refine sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hne,hI⟩ := mem_erase.mp (hS hi)
    exact (he i hI).trans (half_away hne)
  have hv : reading D F q v = beta q := (hr _).trans hb.symm
  rw [six_eval,h0 _ hs,h0 _ Subset.rfl,he p hp,half_here] at hb
  have ho : realVec q ∈ orth (freeSpace D F I) := by
    rintro _ ⟨d,hd,rfl⟩
    change reading D F q d = 0
    have hz (S) (hS : S ⊆ I.erase p) : wt D S d = 0 := by
      rw [wt_eval]
      exact sum_eq_zero fun i hi ↦ mem_kernel.mp hd _ (mem_erase.mp (hS hi)).2
    rw [hr,six_eval,hz _ hs,hz _ Subset.rfl,mem_kernel.mp hd p hp]
    norm_num
  obtain ⟨Z,hZ,hZ',hf⟩ := pick_hits h hp hc.feasible he 6 hq ho hv (by rw [hb];norm_num)
  refine ⟨Z,hZ,hZ',fun i hi hn hh ↦ ?_⟩
  by_contra! hm
  have hu := hf i hi hm
  let r := realVec (lift h ⟨i,hi⟩)
  have hw (S) (hS : S ⊆ I.erase p) (hi' : i ∈ S) : wt D S r = 1 := by
    rw [wt_eval,sum_congr rfl (fun k hk ↦ (unit_eval h ⟨i,hi⟩).2 k (mem_erase.mp (hS hk)).2)]
    simp [hi']
  have hi' := mem_erase.mpr ⟨hn,hi⟩
  rw [normal_in h q hi,coeff,hr,six_eval,hw _ hs (mem_filter.mpr ⟨hi',hh⟩),
    hw _ Subset.rfl hi',(unit_eval h ⟨i,hi⟩).2 p hp,ite_eq_right (Ne.symm hn)] at hu
  norm_num at hu


end Projection
end GroupOptimization.TrimodularIP.Sites
