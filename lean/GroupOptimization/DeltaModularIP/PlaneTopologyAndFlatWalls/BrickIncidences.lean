import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.BrickArrayHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.BrickIncidencesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

private theorem brickIncidences_aux_end {V E : Type} {G : PlaneWall.Graph V E} (H : Wall G)
    {b : Brick H.h} {v : V} (hv : v ∈ ends G (H.brick b)) :
    (∃ u ∈ brickSites b, H.vertex u = v) ∨
    ∃ l ∈ brickLinks b, ∃ i, l ∈ links H.h \ H.omitted ∧ 0 < i ∧ i < H.length l ∧
      H.atStep l i = v := by
  simp only [ends, Wall.brick, Set.mem_iUnion] at hv
  obtain ⟨e,⟨l,hl,he⟩,hv⟩ := hv
  obtain ⟨i,hi,eq⟩ := brickIncidences_aux_step H he hv
  rcases eq_or_ne i 0 with rfl | hn
  · exact .inl ⟨_,hl.2.1,(H.start _ he.1).symm.trans eq⟩
  rcases hi.eq_or_lt with rfl | hs
  · exact .inl ⟨_,hl.2.2,(H.finish _ he.1).symm.trans eq⟩
  exact .inr ⟨_,hl,i,he.1,Nat.pos_of_ne_zero hn,hs,eq⟩

private theorem brickIncidences_aux_meet {V E : Type} {G : PlaneWall.Graph V E} (H : Wall G)
    {a b : Brick H.h} (hm : (ends G (H.brick a) ∩ ends G (H.brick b)).Nonempty) :
    (brickSites a ∩ brickSites b).Nonempty := by
  obtain ⟨v,ha,hb⟩ := hm
  rcases brickIncidences_aux_end H ha with ⟨u,hu,rfl⟩ | ⟨l,hl,i,hli,hi,hi',rfl⟩ <;>
    rcases brickIncidences_aux_end H hb with ⟨w,hw,eq⟩ | ⟨m,hm,j,hmj,hj,hj',eq⟩
  · have := H.distinct (brickArray_aux_sites b hw) (brickArray_aux_sites a hu) eq
    exact ⟨u,hu,this ▸ hw⟩
  · exact (H.fresh m hmj j hj hj' ⟨u,brickArray_aux_sites a hu,eq.symm⟩).elim
  · exact (H.fresh l hli i hi hi' ⟨w,brickArray_aux_sites b hw,eq⟩).elim
  · have he : (m,j) = (l,i) :=
      H.privateVertices (x₁ := (m,j)) (x₂ := (l,i)) ⟨hmj,hj,hj'⟩ ⟨hli,hi,hi'⟩ eq
    cases he
    exact ⟨_, hl.2.1,hm.2.1⟩

/-- Appendix D.7 (W2), Incidences of bricks. Every subedge lies in a brick,
each wall vertex in at most three. Each brick meets at most twelve others
and is within distance two of each of its wall vertices. -/
theorem brickIncidences {V E : Type} [Fintype V] [Fintype E] {G : PlaneWall.Graph V E}
    (H : Wall G) (full : H.omitted = ∅) :
    (∀ e ∈ H.edges, ∃ b, e ∈ H.brick b) ∧
    (∀ u ∈ sites H.h, {b : Brick H.h | u ∈ brickSites b}.ncard ≤ 3) ∧
    ∀ b : Brick H.h,
      {a | a ≠ b ∧ (ends G (H.brick a) ∩ ends G (H.brick b)).Nonempty}.ncard ≤ 12 ∧
      ∀ u ∈ brickSites b, ∀ v ∈ brickSites b, ‖coord u - coord v‖ ≤ 2 := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨l,hl,he⟩ := Set.mem_iUnion₂.mp he
    obtain ⟨a,ha⟩ := brickIncidences_aux_cover H.order hl
    exact ⟨a,Set.mem_iUnion₂.mpr ⟨l,ha,he⟩⟩
  · intro u _
    let g (a : Brick H.h) := u.1 - (2*a.2.val + 2 - a.1.val % 2)
    have bound : {a : Brick H.h | u ∈ brickSites a}.ncard ≤ (Set.Iic 2 : Set ℕ).ncard := by
      apply Set.ncard_le_ncard_of_injOn g
      · intro a ha
        simp only [Set.mem_ofPred_eq, brickSites, Set.mem_prod, Set.mem_Icc, Set.mem_Iic, g] at *
        omega
      · intro a ha b hb he
        simp only [Set.mem_ofPred_eq, brickSites, Set.mem_prod, Set.mem_Icc, g] at ha hb he
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    exact bound.trans (by simp)
  intro b
  constructor
  · let g (a : Brick H.h) := (a.1.val % 3, a.2.val % 3)
    let S := {a | a ≠ b ∧ (ends G (H.brick a) ∩ ends G (H.brick b)).Nonempty}
    have near (a : Brick H.h) (ha : a ∈ S) :
        a.1.val ≤ b.1.val+1 ∧ b.1.val ≤ a.1.val+1 ∧
        a.2.val ≤ b.2.val+1 ∧ b.2.val ≤ a.2.val+1 := by
      obtain ⟨u,hu,hu'⟩ := brickIncidences_aux_meet H ha.2
      simp only [brickSites, Set.mem_prod, Set.mem_Icc] at hu hu'
      omega
    have bound : S.ncard ≤ (Set.Iic 2 ×ˢ Set.Iic 2 : Set (ℕ × ℕ)).ncard := by
      apply Set.ncard_le_ncard_of_injOn g
      · intro a _
        exact ⟨show a.1.val % 3 ≤ 2 by omega,show a.2.val % 3 ≤ 2 by omega⟩
      · intro a ha c hc he
        have := near a ha
        have := near c hc
        simp only [g, Prod.mk.injEq] at he
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    exact bound.trans (by rw [Set.ncard_prod]; simp)
  · intro u hu v hv
    simp only [brickSites, Set.mem_prod, Set.mem_Icc] at hu hv
    simp only [coord, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff,
      abs_le]
    rw [neg_le_sub_iff_le_add, sub_le_iff_le_add, neg_le_sub_iff_le_add, sub_le_iff_le_add]
    norm_cast
    omega

end GroupOptimization.DeltaModularIP
end
