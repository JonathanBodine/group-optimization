import GeneralDeltaChallenges.FarmJoin
import GeneralDeltaIP.SortedScore.Profit

/-! # Transporting gains and prices between ordinary and doubled heights -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm

open Finset Matrix

variable {n s m g : ℕ} {H : Type} [AddCommGroup H]
  {F : Farm n s} {select : Site.Selector} {γ : ∀ i, Fin (F.N i) → H} {a : H}

private theorem layers (A : Placement n) (h : Fin n → ℤ) (k : Fin 2) :
    layer 2 (place A (fun i ↦ 2 * h i)) k = place A h := by
  funext j
  rcases e : A j with _ | ⟨i, b⟩
  · simp [layer, place, e]
    omega
  cases b <;> simp [layer, place, e, Stable.Box.act] <;> omega

private theorem legal_double {h : Fin n → ℤ} {x : F.Word} (ok : F.accepts h x) :
    F.Legal (fun i ↦ 2 * h i) := by
  intro j
  rw [Site.doubled, layers, layers]
  exact ⟨⟨_, ok j⟩, ⟨_, ok j⟩⟩

private theorem baseline_optimal (good : SelGood select) (valid : F.Valid) (h : Fin n → ℤ)
    (legal : F.Legal (fun i ↦ 2 * h i)) :
    F.accepts h (F.baseline select h) ∧
    F.score (fun i ↦ 2 * h i) = 2 * F.price (F.baseline select h) := by
  have opt (j) := good (F.site j) (place (F.path j) h) (valid j)
  have feasible j : (F.site j).feasible (place (F.path j) h) := by
    have low := (legal j).1
    rwa [layers] at low
  have ok : F.accepts h (F.baseline select h) := by
    intro j
    obtain ⟨x, hx⟩ := feasible j
    exact (opt j).accepts ((opt j).iff_exists.mpr ⟨x, hx, trivial⟩)
  refine ⟨ok, ?_⟩
  rw [score, price, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  obtain ⟨x, hx, attained⟩ := Site.attained (feasible j)
  have eq := (Site.accepts.le_score (ok j)).antisymm
    (attained.symm.trans_le ((opt j).best x hx trivial))
  rw [Site.doubleScore, layers, layers, eq, two_mul]

private theorem baseline_mark (select : Site.Selector) (γ : ∀ i, Fin (F.N i) → H)
    (h : Fin n → ℤ) :
    mark F.path (fun j u ↦ Gain.label (γ j) (select (F.site j) u).x) (fun i ↦ 2 * h i) =
      F.gain γ (F.baseline select h) := by
  simp only [mark, gain, baseline, lower, layers]

def BaselineAnswer (F : Farm n s) (select : Site.Selector) (γ : ∀ i, Fin (F.N i) → H)
    (a : H) (r : F.Bid) : Prop :=
  F.ValidBid γ a r ∧ ∀ h, F.Starts select γ a h → F.beats r (F.baseline select h)

theorem cover_baseline [Fintype H] (good : SelGood select) (valid : F.Valid)
    (small : Fintype.card H ≤ g) {y : Fin m → Fin n → ℤ} (cover : F.Covers g y)
    {r : Fin m → F.Bid} (answers : ∀ j, F.RoundAnswer select (y j) γ a (r j))
    (h : Fin n → ℤ) (start : F.Starts select γ a h) :
    ∃ j, F.beats (r j) (F.baseline select h) := by
  let l := fun j u ↦ Gain.label (γ j) (select (F.site j) u).x
  have live := legal_double start.1
  obtain ⟨j, ok, b, next, same, le⟩ := cover H small l _ live (fun i ↦ by omega)
  have old := (baseline_optimal good valid h live).2
  obtain ⟨accepts, price⟩ := baseline_optimal good valid _ next
  have eq := (baseline_mark (F := F) select γ (roundAt (y j) b)).symm.trans
    (same.trans ((baseline_mark (F := F) select γ h).trans start.2))
  obtain ⟨yes, bound⟩ := (answers j).2 ok b ⟨accepts, eq⟩
  have better : F.price (F.baseline select h) ≤ F.price (F.baseline select (roundAt (y j) b)) :=
    by omega
  exact ⟨j, yes, better.trans bound⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm
