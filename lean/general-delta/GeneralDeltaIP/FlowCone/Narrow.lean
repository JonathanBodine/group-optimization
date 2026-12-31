import GeneralDeltaIP.FlowCone.Boundary

/-! # A minimum-support obstruction forces a tight cut -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

theorem choose_direction [Fintype V] (ok : Feasible f z) (loc : localPrice f z c)
    (neg : c ⬝ᵥ z < 0) :
    ∃ x, within z x ∧ flux f x = 0 ∧ c ⬝ᵥ x = 0 ∧ ∃ i, 0 < x i := by
  have nonzero : ∃ j, 0 < z j := by
    by_contra! no
    have hz : z = 0 := funext fun i ↦ le_antisymm (no i) (ok.nonneg i)
    simp [hz] at neg
  obtain ⟨j,hj⟩ := nonzero
  obtain ⟨e,_,top⟩ := univ.exists_max_image z ⟨j,mem_univ j⟩
  have p : 0 < z e := hj.trans_le (top j (mem_univ j))
  have diff : ∃ i, 0 < z i ∧ z i < z e := by
    by_contra! same
    let u := fun i ↦ if z i = 0 then (0:ℤ) else 1
    have eq : z = z e • u := by
      funext i
      rcases (ok.nonneg i).eq_or_lt with a|a
      · simp [u,← a]
      simp [u,(top i (mem_univ _)).antisymm (same i a),p.ne']
    have flow : flux f u = 0 := by
      have zero := ok.flow
      nth_rw 1 [eq] at zero
      rw [flux_smul] at zero
      funext i
      have hv := congrFun zero i
      simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hv
      exact (mul_eq_zero.mp hv).resolve_left p.ne'
    have hu := loc u (fun i hi ↦ by simp [u,hi]) (fun i ↦ by unfold u; split <;> simp) flow
    nth_rw 1 [eq] at neg
    rw [dotProduct_smul,smul_eq_mul] at neg
    exact neg.not_ge (mul_nonneg p.le hu)
  obtain ⟨i,hi,low⟩ := diff
  obtain ⟨t,sub,bal,te⟩ := integralReturn f z ok e p
  let x := (c ⬝ᵥ t) • z - (c ⬝ᵥ z) • t
  have support := (within.smul (z := z) (x := z) (fun _ h ↦ h) (c ⬝ᵥ t)).sub (sub.smul (c ⬝ᵥ z))
  have flow : flux f x = 0 := by
    unfold x
    rw [flux_sub,flux_smul,flux_smul,ok.flow,bal,smul_zero,smul_zero,sub_zero]
  have free : c ⬝ᵥ x = 0 := by
    unfold x
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  have nz : ∃ j, x j ≠ 0 := by
    by_contra! bad
    have a := bad e
    have b := bad i
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, te, mul_one, sub_eq_zero] at a b
    have ne : c ⬝ᵥ t ≠ 0 := by intro h; rw [h,zero_mul] at a; omega
    rw [← a,mul_assoc] at b
    have h := mul_left_cancel₀ ne b
    rcases le_or_gt (t i) 0 with u|u
    · exact hi.not_ge (h.le.trans (mul_nonpos_of_nonneg_of_nonpos p.le u))
    exact low.not_ge ((le_mul_of_one_le_right p.le (show 1 ≤ t i by omega)).trans h.ge)
  obtain ⟨k,hk⟩ := nz
  rcases hk.lt_or_gt with q|q
  · refine ⟨(-1:ℤ) • x,support.smul _,?_,?_,k,?_⟩
    · rw [flux_smul,flow,smul_zero]
    · rw [dotProduct_smul,free,smul_zero]
    · simp [q]
  exact ⟨x,support,flow,free,k,q⟩

theorem localPrice.restrict (h : localPrice f z c) (sub : within z x) : localPrice f x c :=
  fun t ht ↦ h t (sub.trans ht)

def live (z : I → ℤ) := univ.filter (fun i ↦ z i ≠ 0)

theorem narrowPrice : NarrowPrice := by
  intro V I _ _ X f z c
  induction z using WellFounded.induction
      (measure (fun z : I → ℤ ↦ (live z).card)).wf with
  | h z ih =>
    intro hz ok loc bound
    by_contra! neg
    have thin : ∀ S i, wide X S → crosses S (f i) → 0 < z i → 2*z i < load f z S := by
      intro S i wide hit p
      exact lt_of_le_of_ne (ok.cut _ _ hit) (fun eq ↦ neg.not_ge
        (bound z (fun _ h ↦ h) ok S i wide hit p eq))
    obtain ⟨x,hw,flow,free,ex⟩ := choose_direction ok loc neg
    obtain ⟨y,sub,hy,cost,hit⟩ := push hz ok thin neg hw flow free ex
    apply cost.not_ge
    rcases hit with ⟨i,hz,hi⟩|⟨S,i,wide,cross,p,eq⟩
    · have lt : live y ⊂ live z := by
        simp only [live,Finset.ssubset_def]
        refine ⟨fun j hj ↦ mem_filter.mpr ⟨mem_univ _,fun he ↦
          (mem_filter.mp hj).2 (sub j he)⟩,fun h ↦ ?_⟩
        exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i,hz.ne'⟩))).2 hi
      exact ih y (card_lt_card lt) (confined.restrict ‹confined X f z› sub) hy (loc.restrict sub)
        (fun x hw ↦ bound x (sub.trans hw))
    exact bound y sub hy S i wide cross p eq

end GroupOptimization.GeneralDeltaIP.Flow.Cone
