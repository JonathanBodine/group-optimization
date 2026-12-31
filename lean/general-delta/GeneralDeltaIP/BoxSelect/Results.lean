import GeneralDeltaIP.BoxRotate.Results
import GeneralDeltaIP.BoxBands.Results
import GeneralDeltaIP.BoxTiles.Results
import GeneralDeltaIP.BoxRail.Results
import GeneralDeltaIP.BoxSkip.Results
import GeneralDeltaIP.BoxCrossing.Results
import GeneralDeltaIP.PruneSample.Results

/-! # Dense jumps force a clique

Choose in each offending tile an orientation and a relative row that
is jumped over. A monochromatic subarray has a single orientation
and row offset. Each selected column band connects through its jumps
while avoiding all selected horizontal rows.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

theorem railConnected : RailConnected := railConnected_of_skip skip

theorem crossing : Crossing := crossing_of_rails railConnected cliqueMinor

theorem avoid_jumps {p k : ℕ} {a z : E → Vertex (size d k)} (ord : Ordinary a z)
    (omitH : ¬ HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient p))
    (b : Bool) (t : Fin (d+1)) (r c : Fin (p+1) ↪o Fin (k+1))
    (many : ∀ i j, JumpAt (turn b ∘ a) (turn b ∘ z) d (r i) (c j) t) : False := by
  obtain ⟨R,C,h,stop,edges⟩ := bandsOfJumps _ _ t r c many
  obtain ⟨ordinary,same⟩ := rotation a z b ord
  have sub := crossing _ _ _ _ _ ordinary stop edges
  rw [same] at sub
  exact omitH sub

theorem safeSquare : SafeSquare := by
  intro p d
  obtain ⟨k,collect⟩ := Prune.sample (Bool × Fin (d+1)) p
  refine ⟨size d k,?_⟩
  intro E a z ord ex
  by_contra! none
  choose b t step using fun i j ↦ identify a z i j (none _)
  obtain ⟨r,c,⟨o,l⟩,same⟩ := collect (fun v ↦ (b v.1 v.2,t v.1 v.2))
  have at_pair (i j) := step (r i) (c j)
  have aligned (i j) :
      JumpAt (turn o ∘ a) (turn o ∘ z) d (turn o (r i,c j)).1 (turn o (r i,c j)).2 l := by
    obtain ⟨hb,ht⟩ := Prod.mk.inj (same i j)
    rw [← hb,← ht]
    exact at_pair i j
  cases o
  · exact avoid_jumps ord ex false l r c aligned
  exact avoid_jumps ord ex true l c r (fun i j ↦ aligned j i)

theorem localSquare : LocalSquare := by
  intro p d m
  obtain ⟨n,find⟩ := safeSquare p (size d m)
  refine ⟨n,?_⟩
  intro E a z ord ex
  obtain ⟨B,safe⟩ := find a z ord ex
  rcases tiles a z B ord safe with ⟨i,clean⟩|cone
  · exact .inl ⟨_,clean⟩
  exact .inr cone

end GroupOptimization.GeneralDeltaIP.BoxGrid
