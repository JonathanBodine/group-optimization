import GeneralDeltaIP.FlowRestrict.Cut

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}

variable (e : Fin g ≃ G) (D : ℕ) (C : Rule J) (i : Fin J.s) (pos : 0 < C.T)
  {a b j l : Fin (J.T i).size}

omit [AddCommGroup G] in
theorem interior {d : ℕ} {v : Fin d → Triple} {S : Finset (Fin d)}
    (ha : a ∈ box D C i) (hb : b ∈ box D C i)
    (sum : ∑ k, v k = (J.T i).q b - (J.T i).q a)
    (ok : ∀ k, Polyhedra.ConformalTo (v k) ((J.T i).q b - (J.T i).q a))
    (eq : (J.T i).q j = (J.T i).q a + ∑ k ∈ S, v k) :
    j ∈ box D C i := by
  obtain ⟨x,p⟩ := (mem_filter.mp ha).2
  obtain ⟨y,q⟩ := (mem_filter.mp hb).2
  have bet (t) : (J.move i a t ≤ J.move i j t ∧ J.move i j t ≤ J.move i b t) ∨
      (J.move i b t ≤ J.move i j t ∧ J.move i j t ≤ J.move i a t) := by
    have h := congrFun sum t
    simp only [Instance.move,Pi.sub_apply,eq,Pi.add_apply,Finset.sum_apply] at h ⊢
    rcases same_sign ok t with g|g
    · have u := sum_nonneg (s := S) (f := fun k ↦ v k t) fun k _ ↦ g k
      have m := sum_le_sum_of_subset_of_nonneg (subset_univ S) (f := fun k ↦ v k t)
        fun k _ _ ↦ g k
      omega
    have u := sum_nonpos (s := S) (f := fun k ↦ v k t) fun k _ ↦ g k
    have m := sum_le_sum_of_subset_of_nonpos (subset_univ S) (f := fun k ↦ v k t)
      fun k _ _ ↦ g k
    omega
  refine mem_filter.mpr ⟨mem_univ _,fun t ↦ ?_,fun t ht ↦ ?_⟩
  · have := bet t; have := abs_le.mp (x t); have := abs_le.mp (y t); rw [abs_le];omega
  have := bet t; have := p t ht; have := q t ht; omega

theorem bound_weight (ok : J.Ready r)
    (sum : (J.T i).q j + (J.T i).q l = (J.T i).q a + (J.T i).q b)
    (cost : (J.T i).c j + (J.T i).c l ≤ (J.T i).c a + (J.T i).c b) :
    J.weight i j ≤ J.weight i a + J.weight i b := by
  have q : J.contrib i j + J.contrib i l = J.contrib i a + J.contrib i b := by
    simp only [Instance.contrib,Instance.move,← Instance.emit_add]
    congr 1
    rw [sub_add_sub_comm,sum,sub_add_sub_comm]
  have eq := congrArg (fun z ↦ J.q.price ⬝ᵥ z) q
  simp only [dotProduct_add] at eq
  have nn := Instance.weight_nonneg ok i l
  have c := mul_le_mul_of_nonneg_left cost ok.quoted.pos.le
  unfold Instance.weight at nn ⊢
  linarith

theorem closed (ok : J.Ready r) (ha : a ∈ kept e D C i pos) (hb : b ∈ kept e D C i pos) :
    ∃ (d : ℕ) (v : Fin d → Triple) (t : Fin d → G) (w : Fin d → ℤ),
      (∑ k, v k) = (J.T i).q b - (J.T i).q a ∧
      (∑ k, t k) = (J.T i).h b - (J.T i).h a ∧
      (∑ k, w k) = (J.T i).c b - (J.T i).c a ∧
      (∀ k, v k ∈ UnitTransferOrZero ∧ Polyhedra.ConformalTo (v k) ((J.T i).q b - (J.T i).q a)) ∧
      ∀ S : Finset (Fin d), ∃ j ∈ kept e D C i pos,
        (J.T i).q j = (J.T i).q a + ∑ k ∈ S, v k ∧
        (J.T i).h j = (J.T i).h a + ∑ k ∈ S, t k ∧
        (J.T i).c j ≤ (J.T i).c a + ∑ k ∈ S, w k := by
  by_cases live : i ∈ C.F ∧ (J.weight i (J.x i) : ℚ) ≤ cut e D C i pos
  swap
  · have eq {x} (hx : x ∈ kept e D C i pos) : x = J.x i :=
      (mem_filter.mp hx).2.resolve_right fun h ↦ live ⟨h.1,h.2.1⟩
    rw [eq ha,eq hb]
    refine ⟨0,0,0,0,by simp,by simp,by simp,fun k ↦ Fin.elim0 k,fun _ ↦ ?_⟩
    exact ⟨J.x i,base e D C i pos,by simp⟩
  have low {x} (hx : x ∈ kept e D C i pos) : (J.weight i x : ℚ) ≤ cut e D C i pos := by
    rcases (mem_filter.mp hx).2 with eq | p
    · exact eq.symm ▸ live.2
    exact p.2.2.2
  obtain ⟨d,v,t,w,hv,ht,hw,unit,offers⟩ := ok.valid.exchange i a b
  refine ⟨d,v,t,w,hv,ht,hw,unit,fun S ↦ ?_⟩
  obtain ⟨_,⟨j,q,h,rfl⟩,c⟩ := offers S
  obtain ⟨_,⟨l,p,_,rfl⟩,u⟩ := offers Sᶜ
  have boxj := interior D C i (inside e D C i pos ha) (inside e D C i pos hb)
    hv (fun k ↦ (unit k).2) q
  refine ⟨j,mem_filter.mpr ⟨mem_univ _,.inr ⟨live.1,live.2,boxj,?_⟩⟩,q,h,c⟩
  have keys : (J.T i).q j + (J.T i).q l = (J.T i).q a + (J.T i).q b := by
    rw [q,p,add_add_add_comm,sum_add_sum_compl,hv];abel
  have cost : (J.T i).c j + (J.T i).c l ≤ (J.T i).c a + (J.T i).c b := by
    apply (add_le_add c u).trans
    rw [add_add_add_comm,sum_add_sum_compl,hw];omega
  have bd : (J.weight i j : ℚ) ≤ (J.weight i a : ℚ) + J.weight i b := by
    exact_mod_cast bound_weight i ok keys cost
  apply pick_spec (gap (box D C i) (fun j ↦ (J.weight i j : ℚ)) C.T pos (count e D C i)) j boxj
  change _ ≤ 2*cut e D C i pos
  linarith [low ha,low hb]

end Limit

end GroupOptimization.GeneralDeltaIP.Flow.Tables
