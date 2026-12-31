import GeneralDeltaIP.TrioPath.Middle

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Stable.Clause Gain.Reading
open scoped Classical

variable {n t : ℕ} {B : Trio t}

namespace PathProof

open PortLinks

private theorem edges {p : Path t}
    (a : pin (p 0) - pin (p 1) = B 0)
    (b : pin (p 1) - pin (p 2) = B 1)
    (c : pin (p 0) - pin (p 2) = B 2)
    (i j : Fin 3) (ne : i ≠ j) :
    ∃ k, pin (p i) - pin (p j) = B k ∨ pin (p i) - pin (p j) = -B k := by
  fin_cases i <;> fin_cases j
  · exact False.elim (ne rfl)
  · exact ⟨0,.inl a⟩
  · exact ⟨2,.inl c⟩
  · exact ⟨0,.inr ((neg_sub _ _).symm.trans (congrArg Neg.neg a))⟩
  · exact False.elim (ne rfl)
  · exact ⟨1,.inl b⟩
  · exact ⟨2,.inr ((neg_sub _ _).symm.trans (congrArg Neg.neg c))⟩
  · exact ⟨1,.inr ((neg_sub _ _).symm.trans (congrArg Neg.neg b))⟩
  exact False.elim (ne rfl)

private theorem occurrence (p : Path t) (i) (v) (h : pin (p i) v ≠ 0) :
    ∃ j a, p j = some (v,a) := by
  cases e : p i with
  | none => simp [e,pin] at h
  | some l =>
    have eq : v = l.1 := by
      by_contra ne
      simp [e,pin,unit,ne] at h
    exact ⟨i,l.2,by rw [e,eq]⟩

theorem place (h : Legal B) : ∃ p, Placed B p ∧ pathMatrix p = positions B := by
  choose p eq using endpoint h
  have a : pin (p 0) - pin (p 1) = B 0 := by
    rw [eq,eq]
    exact add_sub_cancel_right _ _
  have b : pin (p 1) - pin (p 2) = B 1 := by
    rw [eq,eq]
    exact sub_sub_cancel _ _
  have c : pin (p 0) - pin (p 2) = B 2 := by rw [h.2,← a,← b,sub_add_sub_cancel]
  refine ⟨p,⟨a,b,c,?_,?_,edges a b c⟩,Matrix.ext fun i j ↦ congrFun (eq i) j⟩
  · intro i j v d e x y
    by_cases ij : i = j
    · subst j
      exact congrArg Prod.snd (Option.some.inj (x.symm.trans y))
    obtain ⟨k,hk⟩ := edges a b c i j ij
    have sm : |(pin (p i) - pin (p j)) v| ≤ 1 := by
      rcases hk with hk|hk <;> simpa only [hk,Pi.neg_apply,abs_neg] using (ternary (h.1 k)).2 v
    cases d <;> cases e <;> first | rfl | norm_num [x,y,pin,unit,Stable.Box.act] at sm
  intro v
  constructor
  · intro hv
    obtain ⟨k,hk⟩ := (mem_filter.mp hv).2
    by_contra no
    have zero i : pin (p i) v = 0 := by_contra fun ne ↦ no (occurrence p i v ne)
    fin_cases k
    · exact hk (by erw [← a,Pi.sub_apply,zero,zero,sub_zero])
    · exact hk (by erw [← b,Pi.sub_apply,zero,zero,sub_zero])
    exact hk (by erw [← c,Pi.sub_apply,zero,zero,sub_zero])
  rintro ⟨i,d,hi⟩
  by_contra no
  have z (k) : B k v = 0 := by_contra fun hv ↦ no (mem_filter.mpr ⟨mem_univ v,k,hv⟩)
  have mid : middle B v = 0 := by simp [middle,z]
  have zero : positions B i v = 0 := by fin_cases i <;> simp [positions,z,mid]
  rw [← eq,hi] at zero
  cases d <;> simp [pin,unit,Stable.Box.act] at zero

end PathProof

theorem placement : Placement := fun _ h ↦
  let ⟨p,ok,_⟩ := PathProof.place h
  ⟨p,ok⟩

end GroupOptimization.GeneralDeltaIP.Terminals
