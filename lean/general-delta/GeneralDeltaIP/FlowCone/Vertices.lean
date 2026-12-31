import GeneralDeltaIP.FlowCone.Return
import GeneralDeltaChallenges.FlowConeFace

/-! # Singleton cuts follow directly from vertex balance -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

omit [Fintype I] in
theorem at_vertex (d : Dart V) (v : V) :
    |d.val v| = if crosses {v} d then 1 else 0 := by
  have hd := d.diff
  by_cases a : v = d.tail.1
  · subst v
    simp [Dart.val,atom,crosses,hd,Ne.symm hd,sgn_abs]
  by_cases b : v = d.head.1
  · subst v
    simp [Dart.val,atom,crosses,hd,Ne.symm hd,sgn_abs]
  simp [Dart.val,atom,crosses,a,b,Ne.symm a,Ne.symm b]

theorem load_nonneg (h : ∀ i, 0 ≤ z i) (f : I → Dart V) (S : Finset V) :
    0 ≤ load f z S := sum_nonneg fun i _ ↦ by split; exact h _; exact le_rfl

theorem single_bound (h : ∀ i, 0 ≤ z i) (fl : flux f z = 0)
    {v : V} (hit : crosses {v} (f e)) : 2 * z e ≤ load f z {v} := by
  let w i := z i * Values f i v
  have ez : ∑ i, w i = 0 := by rw [← flux_apply,fl]; rfl
  have eq (i) : |w i| = if crosses {v} (f i) then z i else 0 := by
    simp [w,Values,abs_mul,abs_of_nonneg (h i),at_vertex,mul_ite]
  have sum : load f z {v} = ∑ i, |w i| := sum_congr rfl fun i _ ↦ (eq i).symm
  rw [sum, ← add_sum_erase _ _ (mem_univ e)]
  rw [← add_sum_erase _ _ (mem_univ e)] at ez
  have w0 : ∑ i ∈ univ.erase e, w i = -w e := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact ez)
  have bound := abs_sum_le_sum_abs w (univ.erase e)
  rw [w0,abs_neg] at bound
  have ee := eq e
  rw [ite_eq_left hit] at ee
  omega

omit [Fintype I] in
theorem confined.restrict (hz : confined X f z) (h : within z x) : confined X f x :=
  fun i hi ↦ hz i fun he ↦ hi (h i he)

theorem small_side (hz : confined X f z) (h : ∀ i, 0 ≤ z i)
    (fl : flux f z = 0) (p : 0 < z e) (hit : crosses S (f e))
    (small : (X ∩ S).card ≤ 1) : 2 * z e ≤ load f z S := by
  obtain ⟨a,b⟩ := hz e p.ne'
  have meet : (X ∩ S).Nonempty := by
    by_cases u : (f e).tail.1 ∈ S
    · exact ⟨_,mem_inter.mpr ⟨a,u⟩⟩
    exact ⟨_, mem_inter.mpr ⟨b,by unfold crosses at hit; tauto⟩⟩
  obtain ⟨v,hv⟩ := meet
  have same (w) (hw : w ∈ X) : w ∈ S ↔ w ∈ ({v} : Finset V) := by
    rw [mem_singleton]
    exact ⟨fun h ↦ card_le_one.mp small w (mem_inter.mpr ⟨hw,h⟩) v hv,fun eq ↦ eq.symm ▸ (mem_inter.mp hv).2⟩
  have eq (i) (pos : z i ≠ 0) : crosses S (f i) ↔ crosses {v} (f i) := by
    obtain ⟨l,r⟩ := hz i pos
    rw [crosses,crosses,same _ l,same _ r]
  have sums : load f z S = load f z {v} := by
    apply sum_congr rfl
    intro i _
    by_cases t : z i = 0
    · simp [t]
    simp [eq i t]
  rw [sums]
  exact single_bound h fl ((eq e p.ne').mp hit)

variable [Fintype V]

theorem crosses_compl (S : Finset V) (d : Dart V) : crosses Sᶜ d ↔ crosses S d := by
  simp [crosses]
  tauto

theorem load_compl (S : Finset V) (f : I → Dart V) (z : I → ℤ) :
    load f z Sᶜ = load f z S := by simp [load,crosses_compl]

theorem of_wide (hz : confined X f z) (h : ∀ i, 0 ≤ z i) (fl : flux f z = 0)
    (big : ∀ S e, wide X S → crosses S (f e) → 0 < z e → 2 * z e ≤ load f z S) :
    Feasible f z := by
  refine ⟨h,fl,fun S e hit ↦ ?_⟩
  rcases (h e).eq_or_lt with p|p
  · simpa [← p] using load_nonneg h f S
  by_cases a : (X ∩ S).card ≤ 1
  · exact small_side hz h fl p hit a
  by_cases b : (X ∩ Sᶜ).card ≤ 1
  · rw [← load_compl]
    exact small_side hz h fl p ((crosses_compl _ _).mpr hit) b
  exact big S e ⟨by omega,by omega⟩ hit p

end GroupOptimization.GeneralDeltaIP.Flow.Cone
