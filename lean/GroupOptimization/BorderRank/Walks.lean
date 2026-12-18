import GroupOptimization.EP.CharacterCut
import Batteries.Tactic.OpenPrivate

/-!
# Walking between arbitrary terminals

Paper II, §7.1. The rank argument needs no assumptions on arcs at
the terminals. The projections already give the opposite endpoint
equalities. Cancel the vertex factors backwards along the walk,
without choosing a global scale or a generic null vector.
-/

noncomputable section

namespace GroupOptimization.Wall.BorderRank

open GainGraphs
open scoped Classical

open private rank_factor projection_matrix projected_derivative_zero projected_outer_eq
  projected_minors cut_of_vanishing fieldCharacter constantHom from GroupOptimization.EP.CharacterCut

variable {G V E : Type*} [AddCommGroup G] {D : GainMultidigraph V E G}

private theorem cancel {I J F : Type*} [Field F] (χ : AddChar G F)
    (p p' : V → I → F) (s s' : V → J → F) (W : Walk D)
    (vertex : ∀ v i j, p v i * s v j = p' v i * s' v j)
    (arc : ∀ e i j, p (D.src e) i * s (D.dst e) j =
      χ (D.gain e) * (p' (D.src e) i * s' (D.dst e) j))
    (live : ∀ v ∈ W.verts, p v ≠ 0 ∧ s v ≠ 0)
    (first : s W.start = s' W.start) (last : p W.finish = p' W.finish) :
    χ W.gain = 1 := by
  have pass {v} (hv : v ∈ W.verts) {c : F} (h : ∀ i, p v i = c * p' v i) (j) :
      s' v j = c * s v j := by
    obtain ⟨i,hi⟩ : ∃ i, p v i ≠ 0 := Function.ne_iff.mp (live v hv).1
    apply mul_left_cancel₀ (show p' v i ≠ 0 from fun e ↦ hi (by rw [h,e,mul_zero]))
    rw [← vertex,h]
    ring
  have chain {u : V} {l : List E} (hw : Follows D u l W.finish) (sub : l ⊆ W.arcs) (i) :
      p u i = χ (l.map D.gain).sum * p' u i := by
    induction l generalizing u i with
    | nil => obtain rfl : u = W.finish := hw; simp [last]
    | cons e l ih =>
      obtain ⟨rfl,hw⟩ := hw
      have hv := head_mem_verts W (sub List.mem_cons_self)
      obtain ⟨j,hj⟩ : ∃ j, s (D.dst e) j ≠ 0 := Function.ne_iff.mp (live _ hv).2
      apply mul_right_cancel₀ hj
      rw [arc, pass hv (ih hw (fun _ h ↦ sub (List.mem_cons_of_mem _ h))),
        List.map_cons, List.sum_cons, AddChar.map_add_eq_mul]
      ring
  obtain ⟨j,hj⟩ : ∃ j, s W.start j ≠ 0 := Function.ne_iff.mp (live _ (start_mem_verts W)).2
  apply mul_right_cancel₀ hj
  rw [one_mul, Walk.gain, ← pass (start_mem_verts W) (chain W.follows (List.Subset.refl _)), first]

private theorem equal_columns {F I J : Type*} [Field F] [Fintype I]
    {P : Matrix I I F} {X Y : Matrix I J F} (h : P * (X - Y) = 0) (j : J) :
    P.mulVec (fun i ↦ X i j) = P.mulVec (fun i ↦ Y i j) := by
  rw [Matrix.mul_sub,sub_eq_zero] at h
  exact funext fun i ↦ congrFun (congrFun h i) j

variable [Fintype V] [Fintype E]

/-- The difference rank bounds a cut for all walks, for arbitrary
possibly overlapping sets of starting and ending vertices. -/
theorem walks (D : GainMultidigraph V E G) (K : AddSubgroup G) (χ : Character K)
    (A B : Finset V) :
    ∃ X : Finset V, X.card ≤ 2 * (rankDifference D K χ A B).rank ∧
      ∀ W : Walk D, W.start ∈ A → W.finish ∈ B → W.Avoids X →
        W.gain ∈ characterKernel K χ := by
  let Z := rankDifference D K χ A B
  obtain ⟨U,N,hZ⟩ := rank_factor Z
  obtain ⟨P,hP,hU⟩ := projection_matrix U
  obtain ⟨Q,hQ,hN⟩ := projection_matrix N.transpose
  obtain ⟨left,right⟩ := projected_minors D K U N P Q hP hQ
  obtain ⟨X,hX,hx⟩ := cut_of_vanishing D K (pathEvaluation D K) left
  obtain ⟨Y,hY,hy⟩ := cut_of_vanishing D K (pathEvaluation D K) right
  refine ⟨X ∪ Y,(Finset.card_union_le X Y).trans ?_,?_⟩
  · change X.card + Y.card ≤ 2 * Z.rank
    omega
  obtain ⟨δ,hd⟩ := exists_liftsPDeriv V E
  have edge (e : E ⊕ V) :=
    projected_outer_eq D K (χ := χ) hd P Q e (by
      change P * Z.map (δ e) * Q.transpose = 0
      rw [hZ]
      exact projected_derivative_zero hU (by simpa using congrArg Matrix.transpose hN) _)
  let p := fun η ↦ projectedColumn P (transfer D K η)
  let s := fun η ↦ projectedRow Q (transfer D K η)
  intro W ha hb avoid
  have first : s 1 W.start = s χ W.start := by
    have h : Q * Z.transpose = 0 := by rw [hZ,Matrix.transpose_mul,← Matrix.mul_assoc,hN,Matrix.zero_mul]
    change Q * (portMatrix D K 1 A B - portMatrix D K χ A B).transpose = 0 at h
    rw [Matrix.transpose_sub] at h
    exact equal_columns h ⟨_,ha⟩
  have last : p 1 W.finish = p χ W.finish := by
    have h : P * Z = 0 := by rw [hZ,← Matrix.mul_assoc,hU,Matrix.zero_mul]
    exact equal_columns h ⟨_,hb⟩
  change charValue K χ W.gain = 1
  apply (constantHom V E).injective
  rw [map_one]
  refine cancel (fieldCharacter K χ) (p 1) (p χ) (s 1) (s χ) W ?_ ?_ ?_ first last
  · intro v i j
    simpa [withLoops,charValue,fieldConst,p,s,Matrix.vecMulVec] using congrFun (congrFun (edge (.inr v)) i) j
  · exact fun e i j ↦ congrFun (congrFun (edge (.inl e)) i) j
  · intro v hv
    obtain ⟨L,R,l₁,l₂,r₁,r₂,hl,hr⟩ := W.split_avoiding avoid hv
    exact ⟨fun h ↦ hx L (l₁ ▸ ha) (l₂ ▸ h) (fun u hu hu' ↦ hl _ hu (Finset.mem_union_left _ hu')),
      fun h ↦ hy R (r₁ ▸ h) (r₂ ▸ hb) (fun u hu hu' ↦ hr _ hu (Finset.mem_union_right _ hu'))⟩

end GroupOptimization.Wall.BorderRank
