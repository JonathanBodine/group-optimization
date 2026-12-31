import GeneralDeltaIP.MeshArrangement.Strip
import GeneralDeltaIP.PanelTravel.Results
import GeneralDeltaIP.RobustMarks.Remove

/-! # Leaving a second, undeleted rectangle in either reading -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}
variable {P Q : Panel h w m n} {a t q : ℕ} {i j : Fin h} {u v : Fin w}

namespace Panel

theorem turn (P Q : Panel h w m n) (M : Mesh f h w) (pos : 2 ≤ h)
    {l : ℕ} (pad : P.Padded l) {Y : Finset V} (bound : Y.card ≤ l)
    (clean : Disjoint (M.line v) (Y : Set V))
    (aligned : Q.top = P.top) (apart : Disjoint (Q.strip M) (P.strip M))
    (free : Disjoint (Q.strip M) (Y : Set V)) (hx : x.1 ∈ Q.room M) :
    ∃ e, Connect f (openSites (P.room M) Y) x (M.foot pos v e) := by
  have away := apart.mono_right (P.within M)
  have useStrip : Q.strip M ⊆ openSites (P.room M) Y :=
    fun _ hz ↦ ⟨Set.disjoint_left.mp away hz,Set.disjoint_left.mp free hz⟩
  obtain ⟨a,b,z,eq,lead,trail⟩ := hx
  rcases mate_cases eq.symm with rfl | rfl
  · have reach := ((trail.mono (Q.in_strip M)).trans (Q.toLower M b)).mono useStrip
    have low : (Q.atRow Q.lower).val + 1 = P.top + m := by
      have := Q.tall
      simp only [atRow,lower]
      omega
    exact ⟨true,reach.1,reach.2.trans (P.leaveDown M pos pad bound clean low
      (free.mono_left (Q.channel M b.2)))⟩
  have reach := (((Q.fromUpper M a).trans (lead.mono (Q.in_strip M))).mono useStrip).flip
  have high : (Q.atRow Q.upper).val = P.top := by simp [atRow,upper,aligned]
  refine ⟨false,reach.1,reach.2.trans (P.leaveUp M pos pad bound clean high
    (free.mono_left (Q.channel M a.2)) ?_)⟩
  apply away.mono_left
  intro t ht
  exact ⟨Q.atRow Q.upper,a.2,ht.1⟩

end Panel

end GroupOptimization.GeneralDeltaIP.Flow
