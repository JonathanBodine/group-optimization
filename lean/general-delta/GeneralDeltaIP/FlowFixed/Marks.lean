import GeneralDeltaIP.FlowFixed.Step

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin Certificates

namespace Marks

variable {G : Type} [AddCommGroup G] {g : ℕ} {e : Fin g ≃ G}
  {Ω : Type} {E : Env Ω} {s n k : Ω → ℕ} {T : ∀ i, Fin (s i) → Menu G}
  {M : ∀ i, Limits (T i)} {x y : ∀ i, Bid (T i)}
  {j : ∀ i, Fin (s i)} {U : ∀ i, G → Bid (T i)}

omit [AddCommGroup G] in
theorem stateWords {s : ℕ} {T : Fin s → Menu G} (e : Fin g ≃ G) (U : G → Bid T) :
    (state e U).words ≤ g*((menus T e).words + 2) + g + 1 := by
  unfold state
  rw [Value.words]
  gcongr
  apply le_trans (b := ∑ _ : Fin g, ((menus T e).words + 2))
  · apply sum_le_sum
    intro a _
    have le : (∑ j, (((U (e a)).x j).val + 1)) ≤ ∑ j, ((T j).input e).words := by
      refine sum_le_sum fun j _ ↦ le_trans (Nat.succ_le_of_lt ((U (e a)).x j).isLt) ?_
      rw [Menu.input,Value.words]
      omega
    simp only [Bid.data,output,menus,Value.words]
    omega
  simp

theorem scanCode (ne : ∀ i j, 0 < (T i j).size)
    (menu : SP E (fun i ↦ menus (T i) e)) (mask : SP E (fun i ↦ masks (T i) (M i))) :
    SP E (fun i ↦ state e (scan (M i) (ne i) (s i))) := by
  have store : Storage E s (fun i k ↦ state e (scan (M i) (ne i) k)) (fun _ _ _ ↦ True) := by
    constructor
    · have time : Time E.N (fun i ↦ g*((menus (T i) e).words + 2) + g + 1) :=
        (((Small.const g).mul (menu.words.add (.const 2))).add (.const g)).add (.const 1)
      exact (time.pull Sigma.fst).mono fun _ ↦ stateWords _ _
    refine (Small.const 0).mono fun i ↦ ?_
    simp [state,Bid.data,output,Value.width]
  have init : SP E (fun i ↦ state e (scan (M i) (ne i) 0)) := by
    refine Run.fixedVector fun a ↦ ?_
    have zero := menu.len.vec (x := fun _ _ ↦ .idx 0) fun D _ _ ↦ Run.zero D
    have bit : SP E (fun _ ↦ .bit (decide ((0 : G) = e a))) := by
      cases decide ((0 : G) = e a)
      · exact Run.no E
      exact Run.yes E
    exact (bit.both zero).congr fun i ↦ by
      simp only [Bid.data,scan,output]
      congr 2
  refine menu.len.fold init store fun D l j curr ↦ ?_
  have step := advanceCode (T := fun i : Steps s ↦ T i.1) (U := fun i ↦ scan (M i.1) (ne i.1) i.2.val)
    (j := fun i ↦ i.2) (M := fun i ↦ M i.1) (fun i ↦ ne i.1) (menu.pull l) (mask.pull l) j curr
  exact step.congr fun i ↦ by rw [scan,dite_eq_left i.2.isLt]

end Marks

theorem markPrice : MarkPrice := by
  intro G _ g e Ω src s target T M seed rhs menu mask ne
  let z (i : Ω) := Marks.scan (M i) (ne i) (s i) (target i)
  refine ⟨fun i ↦ (z i).yes,fun i ↦ (z i).x,bitData_iff.mpr ?_,
    fun i ↦ Marks.result (M i) (ne i) (target i)⟩
  refine Binary.map (bitData_iff.mp seed) ((bitData_iff.mp rhs).pair
    ((bitData_iff.mp menu).pair (bitData_iff.mp mask))) fun _ arg ↦ ?_
  exact Marks.lookup (Marks.scanCode ne arg.snd.fst arg.snd.snd) arg.fst

end GroupOptimization.GeneralDeltaIP.Flow.Tables
