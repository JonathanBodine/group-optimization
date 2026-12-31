import GeneralDeltaIP.BitPrograms.Results
import GeneralDeltaIP.RegularMin.Transfer
import GeneralDeltaIP.RegularCuts.Results
import GeneralDeltaIP.CoreFind.Active
import GroupOptimization.Minimization.Selection

/-! # Finding a least small cut from the three lists of bounded-order closures -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode
open TrimodularIP.Margin
open scoped Classical

private def largeSides {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :=
  2^k ≤ S.card ∧ 2^k ≤ Sᶜ.card

private theorem hit {n d k : ℕ} {U : Space n} {L : Fin d → Finset (Fin n)}
    (list : lists U k (2^k) L) (S : Finset (Fin n)) (ok : small U S)
    (eq : order U S = k) : ∃ j, largeSides k (L j) := by
  obtain ⟨_,left,right⟩ := ok
  rw [eq] at left right
  obtain ⟨X,sub,size⟩ := exists_subset_card_eq left
  have pos : 0 < 2^k := by positivity
  obtain ⟨j,inside,inc⟩ := list.2 S (card_pos.mp (pos.trans_le right)) eq.le X sub
    (card_pos.mp (pos.trans_eq size.symm)) size.le
  exact ⟨j,size.symm.trans_le (card_le_card inside),
    right.trans (card_le_card (compl_le_compl inc))⟩

private theorem small_of_largeSides {n d k : ℕ} {U : Space n} {L : Fin d → Finset (Fin n)}
    (list : lists U k (2^k) L) (few : k ≤ 2) {j : Fin d} (ok : largeSides k (L j)) :
    small U (L j) := by
  have bound := list.1 j
  have short : 2 ^ order U (L j) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) bound
  exact ⟨bound.trans few,short.trans ok.1,short.trans ok.2⟩

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {A : ∀ i, Mat (n i)}

private theorem largeCode (k : ℕ) {S : ∀ i, Finset (Fin (n i))}
    (data : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .bit (decide (largeSides k (S i)))) := by
  have rest : SP E (fun i ↦ .mask (S i)ᶜ) := by
    refine data.len.mask fun _ l j ↦ ?_
    exact ((data.pull l).mem j).neg.iff fun _ ↦ mem_compl.symm
  have num := Run.const E (2^k)
  exact ((num.le data.card).conj (num.le rest.card)).iff fun _ ↦ Iff.rfl

private theorem tryAt (k : ℕ) (few : k ≤ 2)
    (arg : SP E (fun i ↦ SignTable.source (A i))) :
    ∃ (C : Ω → Prop) (v : Ω → Value),
      SP E (fun i ↦ .bit (decide (C i))) ∧ SP E v ∧
      (∀ i, C i → ∃ S, small (space (A i)) S ∧ order (space (A i)) S ≤ k ∧
        v i = withResult (.mask S)) ∧
      ∀ i, ∀ S, small (space (A i)) S → order (space (A i)) S = k → C i := by
  obtain ⟨d,L,list,data⟩ := cutList k (2^k) (A := A) arg
  let R := fun i j ↦ largeSides k (L i j)
  let C := fun i ↦ ∃ j, R i j
  let v := fun i ↦ if h : C i then withResult (.mask (L i (Machine.pick h))) else noResult
  have check : SP E (fun i ↦ .bit (decide (C i))) := by
    refine (data.len.any (R := R) ?_).iff fun _ ↦ Iff.rfl
    intro _ l j
    exact largeCode k ((data.pull l).get (i := fun i ↦ i.2) j)
  refine ⟨C,v,check.congr (fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)),
    ?_,?_,fun i ↦ hit (list i)⟩
  · refine check.branchOn ?_ ?_
    · intro F l
      have masks := data.pull l
      have idx := masks.len.selectIndex
        (R := fun (i : {i // C i}) j ↦ R i.val j) (fun i ↦ i.property)
        (fun _ t j ↦ largeCode k ((masks.pull t).get (i := fun i ↦ i.2) j))
      have selected := masks.get (i := fun i ↦ Machine.pick i.property) idx
      refine ((Run.yes F).both selected).congr fun i ↦ ?_
      rw [show v i.val = _ from dite_eq_left i.property]
      rfl
    intro F _
    exact ((Run.no F).both (Run.no F)).congr fun i ↦ by
      simp only [v,dite_eq_right i.property]; rfl
  intro i h
  exact ⟨L i (Machine.pick h),small_of_largeSides (list i) few (pick_spec h),
    (list i).1 _,dite_eq_left h⟩

theorem minCut : MinCut := by
  intro Ω src n A input
  have arg := bitData_iff.mp input
  apply Procedure.iff_binary.mpr
  refine Gain.Reading.Core.chooseAct (P := fun i y ↦
    ((¬ ∃ S, small (space (A i)) S) ∧ y = noResult) ∨
      ∃ S, least (space (A i)) S ∧ y = withResult (.mask S))
    arg.fst arg fun E data ↦ ?_
  obtain ⟨C₀,y₀,b₀,c₀,ok₀,hit₀⟩ := tryAt 0 (by decide) (A := A) data
  obtain ⟨C₁,y₁,b₁,c₁,ok₁,hit₁⟩ := tryAt 1 (by decide) (A := A) data
  obtain ⟨C₂,y₂,b₂,c₂,ok₂,hit₂⟩ := tryAt 2 (by decide) (A := A) data
  have no : SP E (fun _ ↦ noResult) := (Run.no E).both (Run.no E)
  refine ⟨_,b₀.ite c₀ (b₁.ite c₁ (b₂.ite c₂ no)),fun i ↦ ?_⟩
  by_cases h₀ : C₀ i
  · obtain ⟨S,ok,le,eq⟩ := ok₀ i h₀
    exact .inr ⟨S,⟨ok,fun _ _ ↦ le.trans (Nat.zero_le _)⟩,by simp [h₀,eq]⟩
  have nz (T) (ht : small (space (A i)) T) := mt (hit₀ i T ht) h₀
  by_cases h₁ : C₁ i
  · obtain ⟨S,ok,le,eq⟩ := ok₁ i h₁
    exact .inr ⟨S,⟨ok,fun T ht ↦ le.trans (Nat.one_le_iff_ne_zero.mpr (nz T ht))⟩,
      by simp [h₀,h₁,eq]⟩
  have two (T) (ht : small (space (A i)) T) : order (space (A i)) T = 2 := by
    have := nz T ht
    have := mt (hit₁ i T ht) h₁
    have := ht.1
    omega
  by_cases h₂ : C₂ i
  · obtain ⟨S,ok,le,eq⟩ := ok₂ i h₂
    exact .inr ⟨S,⟨ok,fun T ht ↦ le.trans_eq (two T ht).symm⟩,by simp [h₀,h₁,h₂,eq]⟩
  exact .inl ⟨fun ⟨T,ht⟩ ↦ h₂ (hit₂ i T ht (two T ht)),by simp [h₀,h₁,h₂]⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular
