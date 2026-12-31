import GeneralDeltaIP.FlowCone.Replace

/-! # Transport of balances and cut loads to a contracted shore -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

variable {w : V} (hw : w ∉ S)

omit [Fintype I] in
theorem vanish {i : I} (sub : within (slice f S z) x) (h : ¬active S (f i)) : x i = 0 :=
  sub i (by simp [slice,h])

theorem in_flux {v : V} (hv : v ∈ S) (e : I) (f : I → Dart V) (z : I → ℤ) :
    flux (replace f e S w hw) (slice f S z) v = flux f z v := by
  rw [flux_apply,flux_apply]
  apply sum_congr rfl
  intro i _
  rw [end_in hw hv]
  by_cases u : active S (f i)
  · simp [slice,u]
  have ne (t) (ht : t ∉ S) : v ≠ t := fun h ↦ ht (h ▸ hv)
  have a : (f i).tail.1 ∉ S := fun x ↦ u (.inl x)
  have b : (f i).head.1 ∉ S := fun x ↦ u (.inr x)
  simp [Values,Dart.val,atom,ne _ a,ne _ b]

theorem out_flux {v : V} (hv : v ∉ S) (sub : within (slice f S z) x)
    (hit : crosses S (f e)) :
    flux (replace f e S w hw) x v = if v = w then 2 * x e - load f x S else 0 := by
  rw [flux_apply]
  by_cases g : v = w
  · rw [ite_eq_left g]
    have two : 2 * x e = ∑ i, if i = e then 2 * x i else 0 := by simp
    rw [two,load,← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases a : active S (f i)
    · rw [end_out hw hv a]
      by_cases b : i = e
      · subst i
        simp [g,hit]
        ring
      simp [g,b]
      split <;> ring
    simp [vanish sub a]
  rw [ite_eq_right g]
  apply sum_eq_zero
  intro i _
  by_cases h : active S (f i)
  · simp [end_out hw hv h,g]
  simp [vanish sub h]

omit [Fintype I] in
theorem cross_replaced {i : I} {P : Finset V} (hp : w ∉ P) (a : active S (f i)) :
    crosses P (replace f e S w hw i) ↔ crosses (S ∩ P) (f i) := by
  by_cases t : (f i).tail.1 ∈ S
  · by_cases b : (f i).head.1 ∈ S <;> simp [crosses, replace,t,b,hp]
  have b := a.resolve_left t
  simp [crosses,replace,t,b,hp]

theorem load_slice {P : Finset V} (hp : w ∉ P) (e : I) (f : I → Dart V) (z : I → ℤ) :
    load (replace f e S w hw) (slice f S z) P = load f z (S ∩ P) := by
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases a : active S (f i)
  · simp [cross_replaced hw hp a,slice,a]
  have t : (f i).tail.1 ∉ S := fun x ↦ a (.inl x)
  have b : (f i).head.1 ∉ S := fun x ↦ a (.inr x)
  simp [slice,a,crosses,t,b]

variable [Fintype V]

theorem feasible_slice (ok : Feasible f z) (hit : crosses S (f e))
    (tight : 2 * z e = load f z S) :
    Feasible (replace f e S w hw) (slice f S z) := by
  have nn (i) : 0 ≤ slice f S z i := by unfold slice; split; exact ok.nonneg _; exact le_rfl
  have cut (P : Finset V) (i) (hp : w ∉ P) (hc : crosses P (replace f e S w hw i)) :
      2 * slice f S z i ≤ load (replace f e S w hw) (slice f S z) P := by
    rw [load_slice hw hp]
    by_cases h : active S (f i)
    · rw [slice,ite_eq_left h]
      exact ok.cut _ _ ((cross_replaced hw hp h).mp hc)
    simpa [slice,h] using load_nonneg ok.nonneg f (S ∩ P)
  refine ⟨nn,?_,?_⟩
  · funext v
    by_cases u : v ∈ S
    · rw [in_flux hw u,ok.flow]
    have eq : load f (slice f S z) S = load f z S := by
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases c : crosses S (f i)
      · rw [slice_cross c]
      simp [c]
    have sub : within (slice f S z) (slice f S z) := fun i h ↦ h
    rw [out_flux hw u sub hit,eq,slice_cross hit,tight,sub_self]
    simp
  intro P i hc
  by_cases a : w ∉ P
  · exact cut _ _ a hc
  rw [← load_compl]
  exact cut _ _ (by simpa using a) ((crosses_compl _ _).mpr hc)

omit [Fintype I] [Fintype V] in
theorem confined_slice (hz : confined X f z) (e : I) :
    confined (insert w (X ∩ S)) (replace f e S w hw) (slice f S z) := by
  intro i hi
  obtain ⟨a,p⟩ := slice_nonzero hi
  obtain ⟨l,r⟩ := hz _ p
  unfold active at a
  unfold inside replace
  split_ifs <;> simp_all

end GroupOptimization.GeneralDeltaIP.Flow.Cone
