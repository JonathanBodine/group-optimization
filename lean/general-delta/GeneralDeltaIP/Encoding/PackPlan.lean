import GeneralDeltaChallenges.Pricing
import GeneralDeltaIP.Program.Basic
import TrimodularIP.SingleCall.Branch

/-! # A short pricing query and its continuation

The access relation and branching construction come from
`TrimodularIP.SingleCall`. For pricing, the single time bound covers
both the entire equation instance and its register width.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine TrimodularIP.Program
open TrimodularIP.SingleCall (Access)

def cost : Option Center.Data → ℕ
  | none => 0
  | some J => J.size + J.input.width

/-- Pick the query before receiving a reply. The continuation can replay
the original computation on any family of inputs with correct replies. -/
def Once (Δ a : ℕ) {Ω : Type} (E : Env Ω) (P : Ω → Value → Prop) : Prop :=
  ∃ q : Ω → Option Center.Data,
    Act E (fun i ↦ message (q i)) ∧
    (∀ i, fits Δ Δ a (cost (q i)) (q i)) ∧
    Time E.N (fun i ↦ cost (q i)) ∧
    ∀ {Ξ : Type} (D : Env Ξ) (π : Ξ → Ω), Access D E π →
      ∀ {v : Ξ → Value}, Act D v → (∀ j, reply (q (π j)) (v j)) →
        Computes D (fun j ↦ P (π j))

variable {Δ a : ℕ} {Ω : Type} {E : Env Ω} {P : Ω → Value → Prop}

theorem Once.pure {n : Ω → ℕ} (hn : Act E (fun i ↦ .idx (n i)))
    (h : Computes E P) : Once Δ a E P := by
  refine ⟨fun _ ↦ none,(hn.bool false).pair (hn.bool false),fun _ ↦ trivial,.const 0,?_⟩
  intro Ξ D π access v _ _
  obtain ⟨y,hy,hP⟩ := h
  exact ⟨_,access.act hy,fun i ↦ hP (π i)⟩

theorem Once.active {J : Ω → Center.Data}
    (arg : Act E (fun i ↦ (J i).input))
    (ok : ∀ i, Eligible Δ Δ a (J i))
    (time : Time E.N (fun i ↦ (J i).size + (J i).input.width))
    (post : ∀ {Ξ : Type} (D : Env Ξ) (π : Ξ → Ω), Access D E π →
      ∀ {v : Ξ → Value}, Act D v → (∀ j, reply (some (J (π j))) (v j)) →
        Computes D (fun j ↦ P (π j))) :
    Once Δ a E P := by
  refine ⟨fun i ↦ some (J i),?_,fun i ↦ ⟨ok i,le_rfl⟩,time,post⟩
  exact (arg.snd.fst.len.bool true).pair arg

/-- Both stages use the same charged test. Its two branches may have
different query size bounds, so take the larger exponent. -/
theorem Once.branch {C : Ω → Prop} [DecidablePred C]
    (h : Act E (fun i ↦ .bit (decide (C i))))
    (yes : Once Δ a (E.on C) (fun i ↦ P i.val))
    (no : Once Δ a (E.on fun i ↦ ¬ C i) (fun i ↦ P i.val)) :
    Once Δ a E P := by
  obtain ⟨y,hy,fy,⟨d,hd⟩,ky⟩ := yes
  obtain ⟨z,hz,fz,⟨e,he⟩,kz⟩ := no
  let q := fun i ↦ if t : C i then y ⟨i,t⟩ else z ⟨i,t⟩
  have qy (i : {i // C i}) : q i.val = y i := by simp [q,i.2]
  have qz (i : {i // ¬ C i}) : q i.val = z i := by simp [q,i.2]
  refine ⟨q,?_,?_,⟨max d e,?_⟩,?_⟩
  · obtain ⟨_,test⟩ := h
    exact Seed.Integral.split (E := E) (C := C) test
      (actCongr hy fun i ↦ congrArg message (qy i).symm)
      (actCongr hz fun i ↦ congrArg message (qz i).symm)
  · intro i
    by_cases t : C i
    · rw [show q i = _ from qy ⟨i,t⟩]
      exact fy _
    rw [show q i = _ from qz ⟨i,t⟩]
    exact fz _
  · intro i B _
    change cost (q i) ≤ _
    by_cases t : C i
    · rw [show q i = _ from qy ⟨i,t⟩]
      exact (hd ⟨i,t⟩ B trivial).trans
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    rw [show q i = _ from qz ⟨i,t⟩]
    exact (he ⟨i,t⟩ B trivial).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  intro Ξ D π l v hv ok
  refine branchAct (C := fun j ↦ C (π j)) (l.act h) ?_ ?_
  · refine ky _ _ (l.on C) (actOn hv _) (fun j ↦ ?_)
    rw [← qy]
    exact ok j.val
  refine kz _ _ (l.on (fun i ↦ ¬ C i)) (actOn hv _) (fun j ↦ ?_)
  rw [← qz]
  exact ok j.val

end GroupOptimization.GeneralDeltaIP.Pricing
