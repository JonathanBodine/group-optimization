import GeneralDeltaChallenges.SignalRoute

/-! # Executable slides and ordered packing -/

namespace GroupOptimization.GeneralDeltaIP.Signal

open Function Timed

theorem slide_of_copy (cpy : Copy) (ident : Identity) (comp' : Combine) : Slide := by
  intro C S T _ n P o path i j le
  obtain ⟨d,dist⟩ := Nat.exists_eq_add_of_le (show i.val ≤ j.val from le)
  induction d generalizing i with
  | zero =>
    have eq : i = j := Fin.ext dist.symm
    exact ⟨id,ident P o,eq,fun _ _ ↦ rfl⟩
  | succ d ih =>
    let a : Fin n := ⟨i.val+1,by omega⟩
    have ia : i < a := Nat.lt_succ_self _
    have aj : j.val = a.val + d := by change j.val = i.val+1+d; omega
    obtain ⟨f,exec,moved,off⟩ := ih a (by omega) aj
    have put := cpy P o i a ia.ne (path i a rfl)
    refine ⟨f ∘ overwrite i a,comp' P o _ _ exec put,?_,?_⟩
    · simp [overwrite,moved]
    intro u outside
    have ne : u ≠ i := by omega
    rw [comp_apply,overwrite,ite_eq_right ne]
    exact off u (outside.imp_left (fun lt ↦ lt.trans ia))

private theorem lower {n k : ℕ} {e : Fin k → Fin n} (mono : StrictMono e)
    (i : Fin k) : i.val ≤ (e i).val := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have step : (e i.castSucc).val < (e i.succ).val :=
        mono (show i.castSucc < i.succ from Nat.lt_succ_self _)
      exact Nat.succ_le_of_lt (ih.trans_lt step)

theorem pack_of_slide (slide' : Slide) (ident : Identity) (comp' : Combine) : Pack := by
  intro C S T _ n k P o h e path mono
  have pack (t : ℕ) (bound : t ≤ k) : ∃ f, executable P o f ∧
      (∀ i : Fin k, i.val < t → f (Fin.castLE h i) = e i) ∧
      (∀ i : Fin k, t ≤ i.val → f (e i) = e i) := by
    induction t with
    | zero => exact ⟨id,ident P o,fun i lt ↦ (Nat.not_lt_zero _ lt).elim,fun _ _ ↦ rfl⟩
    | succ t ih =>
      obtain ⟨f,exec,done,fresh⟩ := ih (by omega)
      let i : Fin k := ⟨t,bound⟩
      obtain ⟨g,run,hit,off⟩ := slide' P o path (Fin.castLE h i) (e i) (lower mono i)
      refine ⟨f ∘ g,comp' P o _ _ exec run,?_,?_⟩
      · intro j lt
        rw [comp_apply]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with prev | cur
        · rw [off _ (.inl (show Fin.castLE h j < Fin.castLE h i from prev))]
          exact done j prev
        have eq : j = i := Fin.ext cur
        rw [eq,hit]
        exact fresh i le_rfl
      intro j next
      rw [comp_apply,off _ (.inr (mono (show i < j from next)))]
      exact fresh j (by omega)
  obtain ⟨f,exec,done,_⟩ := pack k le_rfl
  exact ⟨f,exec,fun i ↦ done i i.isLt⟩

end GroupOptimization.GeneralDeltaIP.Signal
