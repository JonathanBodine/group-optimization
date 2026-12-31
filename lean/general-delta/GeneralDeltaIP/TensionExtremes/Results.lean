import GeneralDeltaIP.Extremes.Results
import Mathlib.Data.Fintype.EquivFin

/-!
# Extreme classes of a finite comparison graph

The complements of the downsets of distinct minimal classes give
edge-disjoint cuts. The dual argument applies to maximal classes.
The slack of one also covers the case of a single class.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

variable {V E : Type} [Preorder V] [DecidableEq V] {k : ℕ} {tail head : E → V}

private theorem minimal_bound (rises : ∀ i, tail i ≤ head i)
    (lim : CutLimit (fun i ↦ ({tail i,head i} : Finset V)) k)
    (A : Finset V) (minimal : ∀ x ∈ A, ∀ y, y ≤ x → x ≤ y)
    (anti : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) :
    A.card ≤ k+1 := by
  by_cases small : A.card ≤ 1
  · omega
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let U (x : V) : Set V := {y | ¬ y ≤ x}
  have proper (x : V) (hx : x ∈ A) : UpCut (U x) := by
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (by omega : 1 < A.card)
    refine ⟨fun _ _ h he lt ↦ he (h.trans lt),?_,x,fun e ↦ e le_rfl⟩
    by_cases eq : u = x
    · exact ⟨v,fun le ↦ ne (eq.trans (anti v hv x hx le).symm)⟩
    exact ⟨u,fun le ↦ eq (anti u hu x hx le)⟩
  have step (e : E) (x : V) (h : Straddles {tail e,head e} (U x)) : tail e ≤ x := by
    obtain ⟨y,hy,no⟩ := h.2
    have yx : y ≤ x := not_not.mp no
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact yx
    exact (rises e).trans yx
  refine (lim A.card (fun i ↦ U (f i)) (fun i ↦ proper _ (f i).property) ?_).trans
    (Nat.le_succ _)
  intro e i j hi hj
  apply f.injective
  apply Subtype.ext
  exact anti _ (f i).property _ (f j).property
    ((minimal _ (f i).property _ (step _ _ hi)).trans (step _ _ hj))

theorem edge_extremes [Fintype V] (rises : ∀ i, tail i ≤ head i)
    (lim : CutLimit (fun i ↦ ({tail i,head i} : Finset V)) k) : Extremes V (k+1) := by
  apply extremes_of_antichains (minimal_bound rises lim)
  have dual : CutLimit (V := Vᵒᵈ)
      (fun i ↦ ({head i,tail i} : Finset Vᵒᵈ)) k := by
    intro n U up split
    let C (i) : Set V := {x | x ∉ U i}
    have cut (i) : UpCut (C i) :=
      ⟨fun _ _ h g v ↦ g ((up i).1 h v),(up i).2.2,by
        obtain ⟨x,hx⟩ := (up i).2.1
        exact ⟨x,fun h ↦ h hx⟩⟩
    have flip (e i) (h : Straddles {tail e, head e} (C i)) :
        Straddles ({head e, tail e} : Finset Vᵒᵈ) (U i) := by
      obtain ⟨⟨x,hx,n⟩,y,hy,v⟩ := h
      change Straddles ({head e, tail e} : Finset V) (U i)
      rw [pair_comm]
      exact ⟨⟨y,hy,not_not.mp v⟩,x,hx,n⟩
    exact lim n C cut (fun e i j x y ↦ split e i j (flip e i x) (flip e j y))
  intro A hi anti
  exact minimal_bound (V := Vᵒᵈ) (tail := head) (head := tail) rises dual A hi
    (fun x hx y hy h ↦ (anti y hy x hx h).symm)

end GroupOptimization.GeneralDeltaIP.Packing
