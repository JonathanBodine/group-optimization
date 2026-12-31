import GeneralDeltaIP.MeshTravel.Results
import GeneralDeltaIP.PanelEdges.Results
import GeneralDeltaIP.CleanLines.Results

/-! # Moving between clean columns outside a protected panel -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Panel

open Finset
open scoped Classical

variable {I V : Type} {f : I → Dart V} {h w m n : ℕ}

private theorem crossBuffer (P : Panel h w m n) (M : Mesh f h w)
    {l : ℕ} {Y : Finset V} (bound : Y.card ≤ l)
    (o : ℕ) (endok : o + 2*(l+1) ≤ h)
    (outside : ∀ i : Fin h, o ≤ i.val → i.val < o + 2*(l+1) →
      i.val < P.top ∨ P.top + m ≤ i.val) (x y : Fin w) :
    ∃ i : Fin h, o ≤ i.val ∧ i.val < o + 2*(l+1) ∧
      Connect f (openSites (P.room M) Y) (M.root (i,x)) (M.root (i,y)) := by
  obtain ⟨i, lo, hi, parity, row⟩ :=
    M.clearRow bound o endok (if x ≤ y then 0 else 1) (by split <;> omega)
  have ok (t : Fin w) : M.cell (i,t) ⊆ openSites (P.room M) Y :=
    fun _ hz ↦ ⟨Set.disjoint_left.mp (P.beyond M (outside i lo hi) t) hz,
      Set.disjoint_left.mp row ⟨t,hz⟩⟩
  refine ⟨i, lo, hi, ok x (M.mem _), M.across ?_ ok⟩
  split at parity <;> omega

private theorem openColumn (P : Panel h w m n) (M : Mesh f h w)
    {Y : Finset V} {v : Fin w} (clean : Disjoint (M.line v) (Y : Set V))
    {i : Fin h} (outside : i.val < P.top ∨ P.top + m ≤ i.val) :
    M.cell (i,v) ⊆ openSites (P.room M) Y :=
  fun _ hz ↦ ⟨Set.disjoint_left.mp (P.beyond M outside v) hz,
    Set.disjoint_left.mp clean ⟨i,hz⟩⟩

theorem leaveDown (P : Panel h w m n) (M : Mesh f h w) (pos : 2 ≤ h)
    {l : ℕ} (pad : P.Padded l) {Y : Finset V} (bound : Y.card ≤ l)
    {v : Fin w} (clean : Disjoint (M.line v) (Y : Set V)) {r : Fin h} {u : Fin w}
    (below : r.val + 1 = P.top + m) (safe : Disjoint (M.line u) (Y : Set V)) :
    Transit f (openSites (P.room M) Y) (M.root (r,u)) (M.foot pos v true) := by
  obtain ⟨i, lo, _, bridge⟩ :=
    P.crossBuffer M bound (P.top + m) pad.2.1 (fun _ hi _ ↦ .inr hi) u v
  unfold Mesh.foot
  refine .trans (M.down (by omega) ?_) (.trans bridge.2 (M.down ?_ ?_))
  · intro j hj _
    exact P.openColumn M safe (by omega)
  · simp only [Fin.le_def]
    omega
  · intro j hj _
    exact P.openColumn M clean (by omega)

theorem leaveUp (P : Panel h w m n) (M : Mesh f h w) (pos : 2 ≤ h)
    {l : ℕ} (pad : P.Padded l) {Y : Finset V} (bound : Y.card ≤ l)
    {v : Fin w} (clean : Disjoint (M.line v) (Y : Set V)) {r : Fin h} {u : Fin w}
    (above : r.val = P.top) (safe : Disjoint (M.line u) (Y : Set V))
    (enter : Disjoint (M.cell (r,u) \ {(M.root (r,u)).1}) (P.room M)) :
    Transit f (openSites (P.room M) Y) (mate (M.root (r,u))) (M.foot pos v false) := by
  have len := pad.1
  have tall := P.vertical
  obtain ⟨i, _, hi, bridge⟩ :=
    P.crossBuffer M bound 0 (by omega) (by intros; omega) v u
  unfold Mesh.foot
  refine .trans (M.up (by omega) ?_ ?_) (.trans bridge.flip.2 (M.up ?_ ?_ ?_))
  · intro j _ hj
    exact P.openColumn M safe (by omega)
  · exact fun _ hz ↦ ⟨Set.disjoint_left.mp enter hz, Set.disjoint_left.mp safe ⟨r,hz.1⟩⟩
  · exact Nat.zero_le i.val
  · intro j _ hj
    exact P.openColumn M clean (by omega)
  · exact fun _ hz ↦ P.openColumn M clean (by omega) hz.1

end GroupOptimization.GeneralDeltaIP.Flow.Panel
