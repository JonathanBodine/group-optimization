import GeneralDeltaIP.FlowCone.Linear

/-! # Removing a positive edge leaves an integral return on its support -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

def reaches (f : I → Dart V) (z : I → ℤ) (e : I) (u : State V) :=
  ∃ t, within z t ∧ t e = 0 ∧ flux f t = atom (f e).tail - atom u

private theorem transport {u v : State V} (t : I → ℤ) (ht : within z t)
    (he : t e = 0) (h : flux f t = atom u - atom v) :
    reaches f z e u ↔ reaches f z e v := by
  constructor
  · rintro ⟨w, hw, ew, h'⟩
    refine ⟨w+t,fun i hi ↦ by simp [hw i hi,ht i hi],by simp [ew,he],?_⟩
    rw [flux_add, h', h]
    abel
  rintro ⟨w,hw,ew,h'⟩
  refine ⟨w-t,hw.sub ht,by simp [ew,he],?_⟩
  rw [flux_sub, h', h]
  abel

private theorem travel {i : I} (hi : 0 < z i) (ne : i ≠ e) :
    (reaches f z e (f i).tail ↔ reaches f z e (f i).head) ∧
    (reaches f z e (mate (f i).tail) ↔ reaches f z e (mate (f i).head)) := by
  refine ⟨transport _ (within_single hi) (by simp [ne.symm]) (on_single f i),?_⟩
  refine (transport _ (within_single hi) (by simp [ne.symm]) ?_).symm
  rw [on_single, same_mate, same_mate]
  unfold Values Dart.val
  abel

private def supports (R : State V → Prop) (v : V) := R (v,true) ∨ R (v,false)

private def dual (R : State V → Prop) (v : V) : ℤ :=
  (if R (v,true) then 1 else 0) - (if R (v,false) then 1 else 0)

private theorem supports_iff (R : State V → Prop) (u : State V) :
    supports R u.1 ↔ R u ∨ R (mate u) := by
  obtain ⟨v,b⟩ := u
  cases b <;> simp [supports,mate,or_comm]

variable [Fintype V]

private theorem dual_eval (R : State V → Prop) (u : State V) :
    dual R ⬝ᵥ atom u = (if R u then 1 else 0) - (if R (mate u) then 1 else 0) := by
  obtain ⟨v,b⟩ := u
  rw [dot_atom]
  cases b <;> simp [dual,mate,sgn]

private theorem dual_edge (ok : Feasible f z) (p : 0 < z e) :
    dual (reaches f z e) ⬝ᵥ Values f e = 0 := by
  let η := dual (reaches f z e)
  have eq := dot_flux f z η
  rw [ok.flow,dotProduct_zero,sum_eq_single e] at eq
  · exact (mul_eq_zero.mp eq.symm).resolve_left p.ne'
  · intro i _ ne
    rcases (ok.nonneg i).eq_or_lt with h | h
    · rw [← h,zero_mul]
    obtain ⟨u,v⟩ := travel (f := f) h ne
    simp [η, Values,Dart.val,dotProduct_sub,dual_eval,u,v]
  · simp

private theorem support_edge (ok : Feasible f z) (p : 0 < z e) :
    supports (reaches f z e) (f e).tail.1 ↔ supports (reaches f z e) (f e).head.1 := by
  let S := univ.filter (supports (reaches f z e))
  by_contra bad
  have cross : crosses S (f e) := by simpa [crosses,S] using bad
  have cut := ok.cut S e cross
  unfold load at cut
  rw [sum_eq_single e] at cut
  · simp [cross] at cut
    omega
  · intro i _ ne
    rcases (ok.nonneg i).eq_or_lt with h|h
    · simp [← h]
    obtain ⟨u,v⟩ := travel (f := f) h ne
    simp [crosses, S, supports_iff _ (f i).tail, supports_iff _ (f i).head,u,v]
  · simp

theorem integralReturn : IntegralReturn := by
  intro V I _ _ f z ok e p
  have h := support_edge ok p
  have g := dual_edge ok p
  have start : reaches f z e (f e).tail := by
    exact ⟨0,fun _ _ ↦ rfl,rfl,by simp [flux]⟩
  rw [supports_iff _ (f e).tail, supports_iff _ (f e).head] at h
  have goal : reaches f z e (f e).head := by
    by_contra bad
    have back := (h.mp (Or.inl start)).resolve_left bad
    simp [Values,Dart.val,dotProduct_sub,dual_eval,start,bad,back] at g
    split at g <;> omega
  obtain ⟨t,sub,zero,eq⟩ := goal
  refine ⟨_,(within_single p).sub sub,?_,?_⟩
  · rw [flux_sub,on_single,eq]
    exact sub_self _
  · simp [zero]

end GroupOptimization.GeneralDeltaIP.Flow.Cone
