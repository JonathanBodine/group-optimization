import GeneralDeltaIP.Paper2.TUPivotRank

/-! # Searching for a vanishing off-diagonal block by exchanges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.PivotSearch

open Finset
open scoped Classical

variable {r n : ℕ} {K : Type} [Field K] {P U : Chart K r n}
    {a : Pivot r n} {X : Set (Fin n)}

private theorem growth (P : Chart K r n) (a : Pivot r n) (X : Set (Fin n)) :
    (positions (update P a).val X).card ≤ (positions P X).card + 1 := by
  apply le_trans _ (Finset.card_insert_le a.1 (positions P X))
  apply Finset.card_le_card
  intro i hi
  simp only [mem_positions,update_base] at hi
  split at hi
  · exact Finset.mem_insert.mpr (.inl ‹_›)
  · exact Finset.mem_insert_of_mem (mem_positions.mpr hi)

private theorem increase (out : P.base a.1 ∉ X) (inside : a.2 ∈ X) :
    (positions (update P a).val X).card = (positions P X).card + 1 := by
  have eq : positions (update P a).val X = insert a.1 (positions P X) := by
    ext i
    by_cases hi : i = a.1 <;> simp [update_base,hi,inside]
  rw [eq,Finset.card_insert_of_notMem (by simpa)]

variable [DecidableEq K] {p : List (Pivot r n)}

@[simp] theorem run_nil (P : Chart K r n) : (run P []).val = some P := rfl

theorem run_cons (P : Chart K r n) (a : Pivot r n) (p : List (Pivot r n)) :
    (run P (a::p)).val =
      if P.table a.1 a.2 ≠ 0 then (run (update P a).val p).val else none := by
  simp only [run,Counted.nz,decide_eq_true_eq]
  split <;> rfl

theorem Standard.success (h : Standard P) (ok : (run P p).val = some U) :
    Standard U ∧ (∀ X, shoreRank U X = shoreRank P X) ∧
      (∀ X, (positions U X).card ≤ (positions P X).card + p.length) ∧
      (TULift P → TULift U) := by
  induction p generalizing P with
  | nil =>
    obtain rfl := Option.some.inj ok
    exact ⟨h,fun _ ↦ rfl,fun _ ↦ le_rfl,id⟩
  | cons a p ih =>
    rw [run_cons] at ok
    split at ok
    · rename_i ha
      obtain ⟨std,rk,cnt,tu⟩ := ih (h.step ha) ok
      refine ⟨std,fun X ↦ (rk X).trans (h.preserve ha X),?_,fun q ↦ tu (h.preserve_tu ha q)⟩
      intro X
      have := cnt X
      have := growth P a X
      rw [List.length_cons]
      omega
    contradiction

/-- Every pivot exchanges an original basis element outside X for an
element in X. A row already moved into X cannot be exchanged again. -/
def Across (P : Chart K r n) (X : Set (Fin n)) (p : List (Pivot r n)) :=
  ∀ a ∈ p, P.base a.1 ∉ X ∧ a.2 ∈ X

theorem eliminate (P : Chart K r n) (X : Set (Fin n)) (std : Standard P) :
    ∃ (p : List (Pivot r n)) (U : Chart K r n), Across P X p ∧ (run P p).val = some U ∧ Closed U X ∧
      p.length + (positions P X).card ≤ shoreRank P X := by
  by_cases done : Closed P X
  · exact ⟨[],P,by simp [Across],rfl,done,by simpa using std.lower X⟩
  unfold Closed at done
  push Not at done
  obtain ⟨i,j,hj,nz,hi⟩ := done
  let a : Pivot r n := (i,j)
  have nz' : P.table a.1 a.2 ≠ 0 := nz
  have cnt := increase (P := P) (a := a) hi hj
  have rk := std.preserve nz' X
  obtain ⟨p,U,cross,ok,closed,bound⟩ := eliminate (update P a).val X (std.step nz')
  refine ⟨a::p,U,?_,?_,closed,?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨hi,hj⟩
    obtain ⟨off,on⟩ := cross b hb
    rw [update_base] at off
    split at off
    · exact (off hj).elim
    · exact ⟨off,on⟩
  · rw [run_cons,ite_eq_left nz',ok]
  rw [List.length_cons]
  omega
termination_by shoreRank P X - (positions P X).card
decreasing_by
  have le := (std.step nz').lower X
  rw [rk,cnt] at le
  change shoreRank (update P a).val X - (positions (update P a).val X).card < _
  rw [rk,cnt]
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S2.PivotSearch
