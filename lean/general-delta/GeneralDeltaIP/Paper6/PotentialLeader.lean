import GeneralDeltaIP.Paper6.PotentialCluster

/-! # Unlabelled defaults for components and the final output list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Component

variable (J : Component) (X : List J.Point)

def leads (j : Fin X.length) := ∀ k, J.gain (X.get k) ≤ J.gain (X.get j)

theorem leader_exists (h : 0 < X.length) : ∃ j, J.leads X j := by
  obtain ⟨j,_,a⟩ := univ.exists_max_image (fun i ↦ J.gain (X.get i)) ⟨⟨0,h⟩,mem_univ _⟩
  exact ⟨j,fun k ↦ a _ (mem_univ k)⟩

def leader (h : 0 < X.length) := pick (J.leader_exists X h)

theorem leader_spec (h : 0 < X.length) : J.leads X (J.leader X h) :=
  pick_spec (J.leader_exists X h)

end Component

namespace Cluster

variable (P : Cluster) (X : P.Stock)

def widths (i : Fin P.q) := (X i).length
def ready := ∀ i, 0 < P.widths X i
def stock := Value.vec P.q fun i ↦ .list (P.part i).code (X i)

def first (h : P.ready X) (i : Fin P.q) := (P.part i).leader (X i) (h i)

def choose (h : P.ready X) (v : Sparse.Choice (P.widths X)) : P.Point :=
  fun i ↦ (X i).get (Sparse.index (v i) (P.first X h i))

def output (h : P.ready X) (t : ℕ) := (Sparse.guesses (P.widths X) t).map (P.choose X h)

def defaultPt (h : P.ready X) : P.Point := fun i ↦ (X i).get (P.first X h i)

theorem assemble {g d t : ℕ} (ok : ∀ i, (P.part i).Covers g d (X i)) (h : P.ready X)
    (hit : ∀ H : Type, ∀ [AddCommGroup H] [Fintype H], Fintype.card H ≤ g → PolyHit.HitAt H (d+1) t) :
    P.Hits g d (P.output X h t) := by
  constructor
  · intro y hy i
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact (ok i).1 _ (List.get_mem _ _)
  intro H a fin f size lab x hx
  obtain ⟨y,m,e,z⟩ := P.replace lab size ok x hx
  choose v hv using fun i ↦ List.mem_iff_get.mp (m i)
  obtain ⟨S,k,p⟩ := P.switchParts (P.defaultPt X h) y lab (hit H size)
  refine ⟨vary (P.defaultPt X h) y S,?_,p.trans e,z.trans ?_⟩
  · refine List.mem_map.mpr ⟨_,Sparse.covers (P.widths X) v t S k,?_⟩
    funext i
    unfold choose Sparse.spec vary
    split_ifs
    · exact (congrArg (X i).get (Sparse.index_row (v i) _)).trans (hv i)
    exact congrArg (X i).get (Sparse.index_last _)
  refine sum_le_sum fun i _ ↦ ?_
  simp only [vary]
  split
  · exact le_rfl
  rw [← hv i]
  exact (P.part i).leader_spec (X i) (h i) _

theorem missing {g d : ℕ} (ok : ∀ i, (P.part i).Covers g d (X i)) (h : ¬ P.ready X) :
    P.Hits g d [] := by
  refine ⟨by simp,?_⟩
  intro H a fin f size lab x hx
  obtain ⟨y,m,_⟩ := P.replace lab size ok x hx
  exact (h fun i ↦ List.length_pos_of_mem (m i)).elim

end Cluster

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
