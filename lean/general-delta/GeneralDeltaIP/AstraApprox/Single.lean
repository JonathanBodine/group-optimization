import GeneralDeltaIP.AstraApprox.Center
import GeneralDeltaIP.AstraApprox.Exact

/-! # Theorem B. The cap-one leaf has zero error, zero packing and no vertices. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication PortMinor PortMap
open PortChart (Bin)
open Terminals
open private pivotCode pivot_iff pivot ternary ternaryCode from GeneralDeltaIP.DisplayUnit.Results
open private independent sameRows from GeneralDeltaIP.RegularFromCap.Saturated


variable {n r m b k g : ℕ} {L : Rational n} {V W : Space n} {S T : Shore.Family n}

def single (T : Matrix (Fin r) (Fin n) ℤ) : Frame n :=
  ⟨r,0,T,0,fun i ↦ if i.val = 0 then univ else ∅,fun _ ↦ ∅,fun _ ↦ ∅⟩

theorem singleSpace (T : Matrix (Fin r) (Fin n) ℤ) :
    (single T).space = Cap.rowSpace T := by
  have eq : Cap.rowSpace (0 : Matrix (Fin 0) (Fin n) ℤ) = ⊥ := by
    rw [Cap.rowSpace,Set.range_eq_empty,Submodule.span_empty]
  change Cap.rowSpace T ⊔ Cap.rowSpace (0 : Matrix (Fin 0) (Fin n) ℤ) = _
  rw [eq,sup_bot_eq]

theorem singleValid (T : Matrix (Fin r) (Fin n) ℤ) (pos : 0 < n)
    (tu : T.IsTotallyUnimodular) (li : LinearIndependent ℚ (overQ T).row) :
    (single T).Valid 0 := by
  let i : Fin n := ⟨0,pos⟩
  refine ⟨?_,?_,tu,?_,?_,?_,?_,?_⟩
  · intro j
    refine ⟨i,by simp [single,i],fun t h ↦ ?_⟩
    apply Fin.ext
    change t.val = 0
    by_contra e
    simp [single,e] at h
  · exact fun _ ↦ ⟨i,fun _ h ↦ (h (by simp [single,i])).elim⟩
  · let e : Fin 0 ⊕ Fin r ≃ Fin r := Equiv.emptySum (Fin 0) (Fin r)
    change LinearIndependent ℚ ((overQ (0 : Matrix (Fin 0) (Fin n) ℤ)).fromRows (overQ T)).row
    convert li.comp e e.injective using 1
    funext j
    cases j with
    | inl j => exact Fin.elim0 j
    | inr j => rfl
  · simp [single]
  · intro j
    unfold localRank
    apply (Submodule.finrank_le _).trans
    change finrank ℚ (Fin 0 → ℚ) ≤ 2
    rw [Module.finrank_pi,Fintype.card_fin]
    decide
  · intro j z _ _
    exact ⟨0,Set.mem_insert ..,0,Set.mem_insert ..,funext fun k ↦ Fin.elim0 k⟩
  intro m V _ bad
  by_contra! h
  exact bad ⟨0,h⟩ ⟨0,fun v ↦ Fin.elim0 v,fun _ v ↦ Fin.elim0 v⟩

theorem exactFrame (H : Matrix (Fin r) (Fin n) ℤ) (pos : 0 < n)
    (one : Cap.rho (Cap.rowSpace H) = 1) :
    nearFrame (Cap.rowSpace H) 0 (single ((pivot H).map ternary)) := by
  obtain ⟨eq,tu⟩ := (pivot_iff H).mp one
  let T := (pivot H).map ternary
  have span : Cap.rowSpace T = Cap.rowSpace H := by
    change Submodule.span ℚ (Set.range (overQ T).row) = _
    rw [eq,← (sameRows H).2]
    have h := Gain.chart_span (overQ (independent H))
      ((overQ (independent H)).submatrix id (Normal.cols (sameRows H).1))
      (Normal.unit (sameRows H).1).ne_zero one_ne_zero
    rw [one_smul] at h
    exact h
  have li : LinearIndependent ℚ (overQ T).row := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,Fintype.card_fin]
    change (overQ H).rank = finrank ℚ (Cap.rowSpace T)
    rw [span]
    exact rank_eq_finrank_span_row (overQ H)
  refine ⟨singleValid T pos tu li,?_⟩
  rw [singleSpace,span,one,distance_self]
  refine ⟨le_rfl,?_,le_rfl⟩
  intro d hd
  exact ⟨0,Nat.le_antisymm (Cap.atMost_iff_spectrum.mp (Cap.rho_le_iff.mp one.le) d hd)
    (Cap.pos_of_mem_spectrum hd)⟩

theorem singleCode {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {T : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (dim : SP E (fun i ↦ .idx (n i))) (arg : SP E (fun i ↦ .integerMatrix (T i))) :
    SP E (fun i ↦ (single (T i)).encode) := by
  have sets : SP E (fun i ↦ masks (single (T i)).S) := by
    refine dim.vec fun _ l j ↦ (dim.pull l).mask fun _ h _ ↦ ?_
    refine ((j.eq (Run.zero _)).pull h).iff fun i ↦ ?_
    simp only [single]
    split <;> simp [*]
  have nil : SP E (fun _ ↦ Value.mask (∅ : Finset (Fin 0))) :=
    (Run.zero E).mask fun F _ _ ↦ (Run.no F).congr fun i ↦ Fin.elim0 i.2
  have empty : SP E (fun i ↦ .integerMatrix (single (T i)).P) :=
    (Run.zero E).vec fun F _ _ ↦ (Run.no F).congr fun i ↦ Fin.elim0 i.2
  exact sets.both ((dim.vec fun _ l _ ↦ (nil.both nil).pull l).both (arg.both empty))

open TrimodularIP.Program TrimodularIP.Margin

theorem noCost {Ω : Type} {src : Ω → Value} {n r g : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (arg : Binary src (fun i ↦ RecoverRegular.capSource (H i))) (pos : ∀ i, 0 < n i)
    (one : ∀ i, Cap.rho (Cap.rowSpace (H i)) = 1) :
    Procedure src (fun i ↦ finalFrame (Cap.rowSpace (H i)) (g i)) := by
  have fr : Binary src (fun i ↦
      .pair (.bit false) (single ((pivot (H i)).map ternary)).encode) :=
    Binary.map arg.fst arg.snd fun D v ↦ (Run.no D).both
      (singleCode v.fst (ternaryCode (pivotCode (H := H) v)))
  exact fr.result fun i ↦ ⟨false,_,0,rfl,Nat.zero_le _,exactFrame _ (pos i) (one i)⟩

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub
