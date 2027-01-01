import GeneralDeltaChallenges.AstraWalksPaths
import GroupOptimization.GroupConstrainedIP.Lemmas.FlowAlgorithm
import GeneralDeltaIP.Paper6.ShoreSteps

/-! # Integral assignment at the split network, using Paper II's routing construction -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open GainGraphs Finset Matrix GroupConstrainedIP Polyhedra IP Certificates
open disjointPathsForBatch_aux_Routing disjointPathsForBatch_aux_Routing.Port
open disjointPathsForBatch_aux_LP disjointPathsForBatch_aux_LP.Network
open scoped Classical
open private disjointPathsForBatch_aux_small disjointPathsForBatch_aux_solve
  disjointPathsForBatch_aux_assigned disjointPathsForBatch_aux_cap_le
  disjointPathsForBatch_aux_filled disjointPathsForBatch_aux_filled_cost
  Assignment.disjointPathsForBatch_aux_paths disjointPathsForBatch_aux_visits_mem
    from GroupOptimization.GroupConstrainedIP.Lemmas.FlowAlgorithm

private theorem optimize {r s : ℕ} (F : disjointPathsForBatch_aux_Routing.Flow r s)
    (c : Fin s → ℚ) {x : Fin s → ℚ} (hx : F.Relaxed x) :
    ∃ z, F.Relaxed z ∧ (∃ u : Fin s → ℤ, intVec ℚ u = z) ∧ c ⬝ᵥ z ≤ c ⬝ᵥ x := by
  let q : Fractions s := ⟨fun i ↦ (c i).num, fun i ↦ (c i).den, fun i ↦ (c i).den_pos⟩
  have eq : q.val = c := by ext i; simp [q,Fractions.val,Rat.num_div_den]
  obtain ⟨_,_,_,h⟩ := linearProgramming
  obtain ⟨_,_,_,_,_,_,reply⟩ := h _ _ 1 (M F) (whole (b F)) (opposite q)
    (disjointPathsForBatch_aux_small F)
  obtain ⟨z,_,_,ok,integ,le⟩ := disjointPathsForBatch_aux_solve F hx reply
  rw [eq] at le
  exact ⟨z.val,ok,integ,le⟩

variable {n e k : ℕ} {G I : Type} [Fintype I] {D : GainMultidigraph (Fin n) (Fin e) G}
  {S T : Finset (Fin n)}

private theorem endpoint {V : Type} {B : Finset V} (p : Fin k → V) (h : ∀ i, p i ∈ B) :
    univ.image p ⊆ B := image_subset_iff.mpr (fun i _ ↦ h i)

theorem pathsQ (c : Fin e → ℚ) (P : I → ArcPath D) (w : I → ℚ)
    (hc : ∀ a, 0 ≤ c a) (start : ∀ i, (P i).start ∈ S) (stop : ∀ i, (P i).finish ∈ T)
    (hw : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = k)
    (cap : ∀ v, (∑ i with v ∈ (P i).toWalk.verts, w i) ≤ 1) :
    ∃ L : ArcLinkage D k, L.starts ⊆ S ∧ L.ends ⊆ T ∧
      (∑ i, ((L.path i).arcs.map c).sum) ≤ ∑ i, w i * ((P i).arcs.map c).sum := by
  let W i := (P i).toWalk
  have h : Fractional S T c k (∑ i, w i * ((P i).arcs.map c).sum) W w := by
    refine ⟨hw,start,stop,sum,fun v ↦ ?_,le_rfl⟩
    simpa [W,disjointPathsForBatch_aux_visits_mem (P _).simple,mul_ite,sum_filter] using cap v
  have a := disjointPathsForBatch_aux_filled h
  have b := disjointPathsForBatch_aux_filled_cost h
  obtain ⟨z,ok,⟨u,hu⟩,le⟩ := optimize (job D S T k) (fee c) (disjointPathsForBatch_aux_assigned.mpr a)
  have hz := disjointPathsForBatch_aux_assigned.mp ok
  have bin : disjointPathsForBatch_aux_Routing.Binary z := by
    intro j
    have lo := hz.pos j
    have hi := (hz.fits j).trans (Int.cast_le.mpr (disjointPathsForBatch_aux_cap_le j))
    rw [← hu] at lo hi ⊢
    have lo' : 0 ≤ u j := by exact_mod_cast (show 0 ≤ (u j : ℚ) from lo)
    have hi' : u j ≤ 1 := by exact_mod_cast (show (u j : ℚ) ≤ ((1:ℤ):ℚ) from hi)
    rcases (show u j = 0 ∨ u j = 1 by omega) with e|e <;> simp [intVec,e]
  obtain ⟨Q,_,paths,cost⟩ := Assignment.disjointPathsForBatch_aux_paths hz bin hc
  refine ⟨⟨fun i ↦ ⟨Q i,paths.simple i⟩,paths.separate⟩,?_,?_,cost.trans (le.trans b)⟩
  · exact endpoint (fun i ↦ (Q i).start) paths.first
  · exact endpoint (fun i ↦ (Q i).finish) paths.last

end GroupOptimization.GeneralDeltaIP.AstraWalks
