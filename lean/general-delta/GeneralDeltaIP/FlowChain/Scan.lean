import GeneralDeltaChallenges.FlowChain
import GeneralDeltaIP.BitPrograms.Results
import GroupOptimization.Minimization.Selection
import GroupOptimization.Minimization.Masks
import GroupOptimization.Tape.Tables
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Register

/-! # The minimum-price suffix recurrence -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

namespace Chain

open GroupConstrainedIP TrimodularIP.Margin Certificates

variable {m : ℕ} {V : Type} (D : Chain m V) {x z : V} {L : List (Fin m)}

theorem Path.nodup (h : D.Ranked) (path : D.Path x L z) : L.Nodup := by
  obtain ⟨ρ,rank⟩ := h
  suffices L.Nodup ∧ ∀ j ∈ L, ρ x ≤ ρ (D.src j) from this.1
  induction L generalizing x with
  | nil => simp
  | cons i l ih =>
    obtain ⟨ok,rfl,tail⟩ := path
    obtain ⟨nd,le⟩ := ih tail
    refine ⟨List.nodup_cons.mpr ⟨fun hi ↦ (rank i ok).not_ge (le i hi),nd⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact le_rfl
    exact le_trans (rank i ok).le (le j mem)

theorem short (h : D.Ranked) (path : D.Path x L z) : L.length ≤ m := by
  rw [← List.toFinset_card_of_nodup (Path.nodup D h path)]
  simpa using card_le_univ L.toFinset

structure Bid (m : ℕ) where
  yes : Prop
  word : List (Fin m)

def Bid.data (z : Bid m) := output z.yes z.word

def wins (x y : Bid m) := y.yes → x.yes ∧
  (x.word.map D.price).sum ≤ (y.word.map D.price).sum

theorem winner (v : Fin (m+1) → Bid m) : ∃ j, ∀ k, D.wins (v j) (v k) := by
  let S := univ.filter fun j ↦ (v j).yes
  by_cases h : S.Nonempty
  · obtain ⟨j,hj,best⟩ := exists_min_image _ (fun j ↦ ((v j).word.map D.price).sum) h
    exact ⟨j,fun k hk ↦ ⟨(mem_filter.mp hj).2,best _ (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩⟩
  exact ⟨0,fun k hk ↦ (h ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩).elim⟩

def choices (U : V → Bid m) (x : V) : Fin (m+1) → Bid m :=
  Fin.cons ⟨x = D.last,[]⟩ (fun i ↦
    ⟨D.ok i ∧ D.src i = x ∧ (U (D.dst i)).yes, i :: (U (D.dst i)).word⟩)

def scan : ℕ → V → Bid m
  | 0 => fun x ↦ ⟨x = D.last,[]⟩
  | k+1 => fun x ↦
    let v := D.choices (scan k) x
    v (Machine.pick (D.winner v))

theorem scan_bound (k : ℕ) (x : V) : (D.scan k x).word.length ≤ k := by
  induction k generalizing x with
  | zero => simp [scan]
  | succ k ih =>
    suffices ∀ i, (D.choices (D.scan k) x i).word.length ≤ k+1 from this _
    intro i
    cases i using Fin.cases with
    | zero => simp [choices]
    | succ j => simpa [choices] using ih (D.dst j)

theorem scan_ok (k : ℕ) (x : V) :
    ((D.scan k x).yes → D.Path x (D.scan k x).word D.last) ∧
    ∀ W, W.length ≤ k → D.Path x W D.last →
      (D.scan k x).yes ∧ ((D.scan k x).word.map D.price).sum ≤ (W.map D.price).sum := by
  induction k generalizing x with
  | zero =>
    constructor
    · exact fun h ↦ h
    intro W len path
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    exact ⟨path,le_rfl⟩
  | succ k ih =>
    let v := D.choices (D.scan k) x
    let j := Machine.pick (D.winner v)
    have best (i) : D.wins (v j) (v i) := pick_spec (D.winner v) i
    constructor
    · suffices ∀ i, (v i).yes → D.Path x (v i).word D.last from this j
      intro i
      cases i using Fin.cases with
      | zero => simp [v,choices,Path]
      | succ l =>
        simp only [v,choices,Fin.cons_succ,Path]
        exact fun h ↦ ⟨h.1,h.2.1,(ih _).1 h.2.2⟩
    intro W len path
    cases W with
    | nil =>
      have yes : (v 0).yes := by simpa [v,choices] using (show x = D.last from path)
      have win := best 0 yes
      exact ⟨win.1,win.2.trans (by simp [v,choices])⟩
    | cons l L =>
      obtain ⟨ok,e,walk⟩ := path
      obtain ⟨su,le⟩ := (ih _).2 L (by simpa using len) walk
      have yes : (v l.succ).yes := by simpa [v,choices] using And.intro ok (And.intro e su)
      obtain ⟨yes',b⟩ := best l.succ yes
      exact ⟨yes',b.trans (by simpa [v,choices] using add_le_add_right le (D.price l))⟩

end Chain
end GroupOptimization.GeneralDeltaIP.Flow.Tables
