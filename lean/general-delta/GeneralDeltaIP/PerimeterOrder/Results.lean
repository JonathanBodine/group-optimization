import GeneralDeltaChallenges.PerimeterOrder

/-! # Ordering marked vertices and pairing consecutive positions -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Switch Tracks
open scoped Classical

theorem wellSeparated : WellSeparated := by
  rintro J N u sched ⟨i,b⟩ ⟨j,c⟩ ne
  have hi := sched.1 i
  have hj := sched.1 j
  unfold Gap
  by_cases eq : i = j
  · subst j
    cases b <;> cases c <;> first | exact (ne rfl).elim | omega
  have sep := sched.2 i j eq
  cases b <;> cases c <;> omega

theorem ordered : Ordered := by
  intro V _ t N n S size bounds spaced
  have inj : Set.InjOn t S := by
    intro v hv w hw eq
    by_contra ne
    have gap := spaced v hv w hw ne
    unfold Gap at gap
    omega
  let T := (t '' S).toFinset
  have card : T.card = S.ncard := by
    unfold T
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,inj.ncard_image]
  let seq := T.orderEmbOfFin card
  let idx (i : PairIndex (Fin n)) : Fin S.ncard :=
    ⟨2*i.1.val + if i.2 then 1 else 0, by have := i.1.isLt; split <;> omega⟩
  have lift (i) : seq (idx i) ∈ t '' S :=
    Set.mem_toFinset.mp (T.orderEmbOfFin_mem card (idx i))
  choose x sub val using lift
  have step (i j) (lt : idx i < idx j) : t (x i) + 12 ≤ t (x j) := by
    have strict : t (x i) < t (x j) := by rw [val,val]; exact seq.strictMono lt
    have gap := spaced _ (sub i) _ (sub j) (fun eq ↦ strict.ne (congrArg t eq))
    exact gap.resolve_right (by omega)
  have sched : Schedule N (t ∘ x) := by
    constructor
    · intro i
      refine ⟨(bounds _ (sub _)).1,step _ _ ?_,(bounds _ (sub _)).2⟩
      simp [idx,Fin.lt_def]
    intro i j ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · left
      apply step
      simp [idx,Fin.lt_def]
      omega
    right
    apply step
    simp [idx,Fin.lt_def]
    omega
  refine ⟨x,?_,Set.range_subset_iff.mpr sub,sched⟩
  intro i j eq
  by_contra ne
  have gap := wellSeparated _ _ sched i j ne
  simp only [Function.comp_apply,eq,Gap] at gap
  omega

end GroupOptimization.GeneralDeltaIP.Perimeter
