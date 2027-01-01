import GeneralDeltaChallenges.Paper3Uniform
import GeneralDeltaIP.Paper3.Clique
import GeneralDeltaIP.Paper3.Cells
import GeneralDeltaIP.CliqueUndo.Restore
import GeneralDeltaIP.CellOrder.Results
import GeneralDeltaIP.Minimum.Family

/-!
# Singleton cells, pin induction and the controlled-shore consequence of Theorem 3.14
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Kp

open Matrix

theorem singleton_start : SingletonStart := by
  intro E _ U k n q h total
  obtain ⟨⟨A,form,_,W,hr,hw⟩,_⟩ := spanningClique U k n q h total
  choose u mem x eq small using hw
  let B : Mat (Fin n) E := Matrix.of fun i e ↦ x e i
  have col (e : E) : B.col e = x e := rfl
  have cover (v : Bits E) : A.mulVecLin v + B.mulVecLin v ∈ W := by
    rw [← basis_sum v,map_sum,map_sum,← Finset.sum_add_distrib]
    apply W.sum_mem
    intro i _
    rw [map_smul,map_smul,← smul_add,mulVecLin_apply,mulVecLin_apply,mulVec_single_one,
      mulVec_single_one,col,eq,add_assoc,twice,add_zero]
    exact W.smul_mem _ (mem i)
  have h1 := nullity_estimate _ _ _ cover
  have h2 := nullity_estimate B.mulVecLin A.mulVecLin W
    (fun v ↦ by rw [add_comm]; exact cover v)
  rw [inf_comm] at h2
  refine ⟨dual (LinearMap.ker B.mulVecLin),?_,?_⟩
  · refine ⟨Fin n,inferInstance,⊤,B.mulVecLin,⟨fun _ _ _ ↦ Submodule.mem_top,?_,?_⟩,
      by rw [top_inf_eq,dual_dual]⟩
    · intro v _
      rw [mulVecLin_apply]
      have parity (i) : ∑ j, B.col i j = 0 := by
        rw [Pair.sum_eq_support_card,Nat.card_coe_set_eq,col]
        rcases small i with h|h <;> unfold wt at h <;> rw [h] <;> decide
      simp only [mulVec,dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_mul]
      change (∑ j, B.col i j) * _ = _
      rw [parity,zero_mul]
    intro i
    refine ⟨support (x i),?_,?_⟩
    · rw [Nat.card_coe_set_eq]
      change wt (x i) ≤ 3
      rcases small i with h|h <;> omega
    intro v _ sub
    have veq : v = v i • Pi.single i (1 : ZMod 2) := by
      ext e
      by_cases same : e = i
      · simp [same]
      have hv : v e = 0 := not_ne_iff.mp fun h ↦ same (sub h)
      simp [hv,same]
    rw [veq,map_smul,mulVecLin_apply,mulVec_single_one,col]
    intro j hj
    by_contra off
    exact hj (by rw [Pi.smul_apply,not_ne_iff.mp off,smul_zero])
  rw [← distance_dual,dual_dual,dual_eq_kernel form.1]
  unfold distance
  rw [Nat.sub_le_iff_le_add,add_comm]
  exact max_le (h1.trans (Nat.add_le_add_left hr _)) (h2.trans (Nat.add_le_add_left hr _))

theorem pin_near {E : Type} [Fintype E] (U : Space E) (e : E) :
    distance U (center U {e}) ≤ 1 := by
  have small : center U {e} ≤ U := inf_le_left
  rw [distance_comm,distance_of_le small,center,
    ← finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) {e}),Nat.add_sub_cancel]
  apply (Submodule.finrank_le _).trans
  simp

theorem bootstrap {k : ℕ} (step : Tighten k) : FlagApprox k := by
  obtain ⟨b,l,N,lo,one,four,improve⟩ := step
  refine ⟨b,l,N,one,four,?_⟩
  intro E _ U n q P large h spec
  obtain ⟨H,inc,valid,total⟩ := completePins U n q P spec
  clear spec inc P
  induction H, Set.toFinite H using Set.Finite.induction_on generalizing U with
  | empty =>
    have same : center U ∅ = U := by ext; simp [mem_center_iff]
    obtain ⟨inj,_,image⟩ := valid
    rw [same] at image total
    obtain ⟨R,tri,cost⟩ := singleton_start U k n q h ⟨inj,image,total⟩
    refine ⟨E,inferInstance,id,R,tri,cost.trans lo,?_⟩
    intro i
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (show Set.range q ∩ id ⁻¹' {i} ⊆ {i} from
      Set.inter_subset_right)).trans ((Set.ncard_singleton _).trans_le one)
  | @insert e H _ _ ih =>
    have same : center (center U {e}) H = center U (insert e H) := by
      ext x
      simp only [mem_center_iff,Set.forall_mem_singleton,Set.forall_mem_insert,and_assoc]
    have next : Specified (center U {e}) q H :=
      ⟨valid.1,valid.2.1.mono_right (Set.subset_insert _ _),by rw [same,valid.2.2]⟩
    obtain ⟨C,ic,t,R,tri,cost,marks⟩ :=
      ih _ ((center_flag U {e}).trans h) next (by rw [same]; exact total)
    refine improve U n q _ large h valid ⟨C,ic,t,R,tri,?_,marks⟩
    exact (distance_triangle U (center U {e}) R).trans ((Nat.add_le_add
      (pin_near U e) cost).trans_eq (Nat.add_comm _ _))

theorem consequence (k : ℕ) (h : FlagApprox k) : FlagExclusion k := by
  intro g mono
  obtain ⟨b,l,N,_,_,cover⟩ := h
  let m := g (2 + 2*b)
  obtain ⟨a,bound⟩ := internalCells k (max b m)
  refine ⟨a,N+l+m+2,?_⟩
  intro E _ U flag controlled far n big
  have any (V : Space E) (ok : nonregularity V ≤ k) (small : Minimum.Controlled V g)
      (high : a < regularDistance V) : ¬ HasMinor V (gradient n) := by
    intro minor
    obtain ⟨q,P,spec⟩ := locate V n minor
    obtain ⟨C,ic,t,R,tri,cost,marks⟩ := cover V n q P (by omega) ok spec
    have many : l + g (2 + 2*b) < Nat.card (Set.range q) := by
      rw [Nat.card_coe_set_eq,Set.ncard_range_of_injective spec.1]
      cases n with
      | zero => omega
      | succ n => exact lt_of_lt_of_le (by omega) (edge_count n)
    apply high.not_ge
    refine bound V ok (.inr ⟨C,ic,t,R,tri,cost.trans (le_max_left _ _),?_⟩)
    intro c
    have size := Pair.controlled_cell_size small mono
      (Pair.cutOrder_le_of_dual_distance cost _ (tri.order c)) (marks c) many
    left
    refine (regularDistance_le_corank _).trans ((Nat.sub_le _ _).trans ?_)
    rw [← Nat.card_eq_fintype_card]
    exact size.trans (le_max_right _ _)
  exact ⟨any U flag controlled far,any (dual U) ((dual_eq U).trans_le flag) controlled.dual
    (by rwa [regularDistance_dual])⟩

end Kp

theorem uniformReduction : UniformReduction := by
  refine ⟨Kp.singleton_start,Kp.consequence,?_,?_⟩
  · intro all k
    obtain ⟨b,l,N,one,four,h⟩ := (all k).1
    refine ⟨max b (cliqueBound k),l,N,le_max_right _ _,one,four,?_⟩
    intro E _ U n q P large flag spec _
    obtain ⟨C,ic,t,R,tri,cost,marks⟩ := h U n q P large flag spec
    exact ⟨C,ic,t,R,tri,cost.trans (le_max_left _ _),marks⟩
  intro step k
  have approx := Kp.bootstrap (step k)
  exact ⟨approx,Kp.consequence k approx⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
