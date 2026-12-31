import GeneralDeltaIP.PureOrder.Normalize
import GroupOptimization.Combinatorics.PairRamsey

/-! # A common relative order for all pairs on one line

If no two pairs are separated, every lower endpoint precedes every
upper endpoint. The upper endpoints are then increasing for crossings
and decreasing for nestings.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.PureOrder

open Finset DirectedPaths

variable {m w n : ℕ} {M : Ports m w} {d : Bool}

def Line.Uniform (L : Line M d n) : Prop :=
  (∀ i j, i < j → L.hi i < L.lo j) ∨
  (∀ i j, L.lo i < L.hi j) ∧ (StrictMono L.hi ∨ StrictAnti L.hi)

private def color (L : Line M d n) (i j : Fin n) : Fin 3 :=
  if L.hi i < L.lo j then 0 else if L.hi i < L.hi j then 1 else 2

private theorem uniform (L : Line M d n) (c : Fin 3)
    (same : ∀ i j, i < j → color L i j = c) : L.Uniform := by
  by_cases sep : c = 0
  · left
    intro i j lt
    have h := (same i j lt).trans sep
    unfold color at h
    split_ifs at h <;> omega
  have cross (i j) (lt : i < j) : L.lo j < L.hi i := by
    have h := same i j lt
    have ne := L.ne i j
    unfold color at h
    split_ifs at h <;> omega
  right
  constructor
  · intro i j
    rcases le_or_gt i j with le | gt
    · exact (L.ordered.monotone le).trans_lt (L.lt _)
    exact cross j i gt
  by_cases inc : c = 1
  · left
    intro i j lt
    have h := (same i j lt).trans inc
    unfold color at h
    split_ifs at h <;> omega
  right
  intro i j lt
  have h := same i j lt
  have ne := L.inj.ne lt.ne
  unfold color at h
  split_ifs at h <;> omega

theorem homogeneous (t : ℕ) : ∃ u : ℕ, ∀ {m w n : ℕ} {M : Ports m w} {d : Bool},
    u ≤ n → Line M d n → ∃ L : Line M d t, L.Uniform := by
  obtain ⟨u, large⟩ := pairRamsey 3 t (by decide)
  refine ⟨u, ?_⟩
  intro m w n M d size P
  obtain ⟨S, card, c, same⟩ := large n size (fun i j _ ↦ color P i j)
  let f := S.orderEmbOfFin card
  let L : Line M d t := ⟨P.lo ∘ f, P.hi ∘ f, P.ordered.comp f.strictMono,
    fun i ↦ P.lt _, fun i ↦ P.paired _⟩
  refine ⟨L, uniform L c ?_⟩
  exact fun i j lt ↦ same _ (S.orderEmbOfFin_mem card i) _
    (S.orderEmbOfFin_mem card j) (f.strictMono lt)

end GroupOptimization.GeneralDeltaIP.Flow.PureOrder
