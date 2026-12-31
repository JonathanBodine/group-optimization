import GeneralDeltaChallenges.CarveHide
import GeneralDeltaIP.CarveAttach.Results
import GeneralDeltaIP.CarveFinish.Results

/-! # Transfer the strict interior of a disk to a different multigraph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Carve

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Angular PairRepair Faces

variable {E V F I J : Type} {m n k h : ℕ} {a b : E → V} {H L : Set E}
  {c d : E → F} {p : Fin m → V} {q : Fin m → F} {y : Fin (n+1) → V}
  {e : Fin (n+1) → E} {t : Bits F} {u : ZMod 2}

theorem restrict_of (change : Relabel) (project : Hide) : Restrict := by
  intro E V F I _ _ _ _ m n a b H p c d q y e t A U wit row col sep reg sub G dis same
  let K := side c d H t 1
  have disk : Faces.Disk a b K y := ⟨F,inferInstance,inferInstance,c,d,_,(cut wit row col sep).1⟩
  obtain ⟨enter,ends,_⟩ := attach row col reg
  have edge (i) (hi : i ∈ fringe G.a G.b G.graph A) :
      G.a i = G.b i ∨ Adj a b K (G.a i) (G.b i) := by
    by_cases eq : G.a i = G.b i
    · exact Or.inl eq
    have old : Adj a b H (G.a i) (G.b i) := by
      rcases hi.2 with hx|hy
      · exact (same _ (sub hx) _ eq).mp ⟨i,hi.1,Or.inl ⟨rfl,rfl⟩⟩
      obtain ⟨j,hj,h⟩ := (same _ (sub hy) _ (Ne.symm eq)).mp ⟨i,hi.1,Or.inr ⟨rfl,rfl⟩⟩
      exact ⟨j,hj,h.symm⟩
    obtain ⟨j,hj,h⟩ := old
    refine Or.inr ⟨j,enter ⟨hj,?_⟩,h⟩
    rcases h with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]
      exact hi.2
    rw [l,r]
    exact hi.2.symm
  have stay : fringe G.a G.b G.graph A ⊆ complete G.a G.b G.graph (A ∪ Set.range y) := by
    intro i hi
    refine ⟨hi.1,?_⟩
    rcases edge i hi with eq | ⟨j,hj,h⟩
    · have hv : G.a i ∈ A := hi.2.elim id (fun h ↦ eq.symm ▸ h)
      rw [← eq]
      exact ⟨Or.inl hv,Or.inl hv⟩
    have hh := (ends hj).2
    rcases h with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at hh
    · exact hh
    exact hh.symm
  obtain ⟨M,tot,rim',l,r,hg⟩ := project G A (Set.range y) (dis.mono_left sub) reg.dis
    (Set.range_nonempty y) stay
  refine ⟨M,tot,rim',l,r,hg,?_⟩
  rw [l,r,hg]
  exact change disk edge

end GroupOptimization.GeneralDeltaIP.Carve
