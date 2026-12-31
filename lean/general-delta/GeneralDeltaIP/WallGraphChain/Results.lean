import GeneralDeltaChallenges.WallGraphArray
import GeneralDeltaIP.WallGraphContacts.Results

/-! # Long connected rows and columns yield a clique minor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem chain : Chain := by
  intro M V a b p R connected touch w step
  have within (i : Fin p) : ∀ x ∈ R i, ∀ y ∈ R i, w x = w y :=
    connected i w (fun x hx y hy ↦ step x (Set.mem_iUnion.mpr ⟨i,hx⟩)
      y (Set.mem_iUnion.mpr ⟨i,hy⟩))
  have earlier (i j : Fin p) (le : i ≤ j) :
      ∀ x ∈ R i, ∀ y ∈ R j, w x = w y := by
    have go (k : ℕ) : ∀ m : Fin p, m.val = k → i ≤ m →
        ∀ x ∈ R i, ∀ y ∈ R m, w x = w y := by
      induction k with
      | zero =>
        intro m eq le
        rw [show m = i by omega]
        exact within i
      | succ k ih =>
        intro m eq le
        by_cases same : i = m
        · rw [← same]
          exact within i
        let a : Fin p := ⟨k,by omega⟩
        have less : i ≤ a := by change i.val ≤ k; omega
        obtain ⟨z,hl,hr⟩ := touch a m eq.symm
        intro x hx y hy
        exact (ih a rfl less x hx z hl).trans (within _ z hr y hy)
    exact go _ j rfl le
  intro x hx y hy
  obtain ⟨i,xi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j,yj⟩ := Set.mem_iUnion.mp hy
  rcases le_total i j with le | le
  · exact earlier i j le x xi y yj
  exact (earlier j i le y yj x xi).symm

theorem crissCross : CrissCross := by
  intro M V a b p R C F rowT colT rows cols sep boxes connects rowMiss colMiss
  let U (i) := (F (i,i) ∪ R i) ∪ C i
  have held (i) : Tied a b Set.univ (U i) := by
    obtain ⟨t,hr,z,hz,hc⟩ := connects (i,i)
    exact (t.merge (rowT i) hr).merge (colT i) ⟨z,.inl hz,hc⟩
  apply joinClique a b p U F held
  · intro i j diff
    have ne : (i,i) ≠ (j,j) := fun e ↦ diff (congrArg Prod.fst e)
    simp only [U,Set.disjoint_union_left,Set.disjoint_union_right]
    exact ⟨⟨⟨⟨boxes ne,(rowMiss (j,j) _ diff.symm).symm⟩,(colMiss (j,j) _ diff.symm).symm⟩,
      ⟨⟨rowMiss (i,i) _ diff,rows diff⟩,(sep j i).symm⟩⟩,
      ⟨⟨colMiss (i,i) _ diff,sep i j⟩,cols diff⟩⟩
  · intro i
    obtain ⟨t,⟨x,hx,hr⟩,y,hy,hc⟩ := connects i
    exact ⟨t,⟨x,hx,.inl (.inr hr)⟩,y,hy,.inr hc⟩
  · exact boxes
  intro i j dr dc
  have ne : i ≠ (j,j) := fun e ↦ dr (congrArg Prod.fst e)
  exact Set.disjoint_union_right.mpr
    ⟨Set.disjoint_union_right.mpr ⟨boxes ne,rowMiss i j dr⟩,colMiss i j dc⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
