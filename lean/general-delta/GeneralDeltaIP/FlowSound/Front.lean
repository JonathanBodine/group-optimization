import GeneralDeltaChallenges.FlowJourney
import GeneralDeltaIP.FlowRepair.Basic
import GeneralDeltaIP.FlowPartition.Cover

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix GainGraphs GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Sound

variable {G : Type} [AddCommGroup G] {g n r D P M B N : ℕ} {J : Instance G}

open GroupOptimization.GeneralDeltaIP.Flow.Tables.Partition

variable {X Y : J.Level} {i : Fin J.s} {j : Fin (J.T i).size}
  {k : Fin 3} {v : Fin J.n} {a : Bool} {z : J.Word}

theorem moved (h : Valid J.A J.T r) (eq : J.A i k = some (v,a))
    (ne : (J.T i).q j k ≠ (J.T i).q (J.x i) k) : J.contrib i j v ≠ 0 := by
  rw [contrib,emit,Finset.sum_apply,sum_eq_single k]
  · have m : J.move i j k ≠ 0 := sub_ne_zero.mpr ne
    rw [eq]
    cases a <;> simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act,m]
  · intro l _ diff
    cases hl : J.A i l with
    | none => simp [Terminals.pin]
    | some w =>
      have out : v ≠ w.1 := by
        intro hv
        obtain ⟨u,b⟩ := w
        change v = u at hv
        subst u
        exact diff (h.separate i l k v b a hl eq)
      simp [Terminals.pin,Gain.Reading.unit,out]
  simp

theorem many (ok : Valid J.A J.T r)
    (h : J.contrib i (z i) v ≠ 0) {S : Finset (Fin J.n)}
    (no : ∀ u ∉ S, J.contrib i (z i) u = 0) : 2 ≤ (slots (J.A i) S).card := by
  have ne : (J.T i).q (z i) ≠ (J.T i).q (J.x i) :=
    fun eq ↦ h (by simp [contrib,move,eq,emit_zero])
  apply (little _ _ ((J.T i).valid _) ((J.T i).valid _) ne).trans
  apply card_le_card
  apply confined (z := z) ok
  rintro ⟨k,u,a,eq,hu,ne⟩
  exact moved ok eq ne (no _ (mem_compl.mp hu))

theorem paid_iff (ok : Valid J.A J.T r)
    (no : ¬ J.straddles X i (z i)) (nz : J.contrib i (z i) v ≠ 0) :
    J.paid X i ↔ v ∈ past X := by
  constructor
  · intro many'
    by_contra out
    apply (few (J.A i) (past X) many').not_ge
    apply many ok nz
    intro u hu
    by_contra bad
    exact no ⟨⟨u,not_not.mp (mt mem_compl.mpr hu),bad⟩,⟨v,out,nz⟩⟩
  intro inside
  apply many ok nz (S := past X)
  intro u hu
  by_contra bad
  exact no ⟨⟨v,inside,nz⟩,⟨u,hu,bad⟩⟩

def delta (J : Instance G) (X : J.Level) (p : J.Word) (v : Fin J.n) :=
  ∑ i, ((if J.paid X i then J.contrib i (p i) v else 0) -
    (if v ∈ past X then J.contrib i (p i) v else 0))

theorem delta_front (ok : Valid J.A J.T r) (X : J.Level) (p : J.Word) (v : Fin J.n) :
    delta J X (J.front X p) v = delta J X p v := by
  refine sum_congr rfl fun i _ ↦ ?_
  unfold front
  by_cases no : J.straddles X i (p i)
  · rw [ite_eq_left no]
  rw [ite_eq_right no]
  by_cases zero : J.contrib i (p i) v = 0
  · simp [zero]
  simp [paid_iff (z := p) ok no zero]

omit [AddCommGroup G] in
theorem pending_of (le : Y ⊆ X) {v : Fin J.n} (h : pending Y v) : pending X v :=
  fun a ↦ le (h a)

omit [AddCommGroup G] in
theorem paid_of (le : Y ⊆ X) (h : J.paid X i) : J.paid Y i := by
  apply le_trans h
  apply card_le_card
  intro k hk
  obtain ⟨hk,u,hu,ne⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hk,u,mem_filter.mpr ⟨mem_univ _,fun h ↦
    (mem_filter.mp hu).2 (pending_of (J := J) le h)⟩,ne⟩

end Sound

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
