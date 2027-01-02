import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.IntegralPathsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

open SignedFlows
open Filter Topology Finset
open Shared.Flow
open VertexLengths

section

open disjointPathsForBatch_aux_Routing disjointPathsForBatch_aux_Routing.Port
open GroupConstrainedIP.disjointPathsForBatch_aux_LP.Network
open private disjointPathsForBatch_aux_visits_mem disjointPathsForBatch_aux_filled
  disjointPathsForBatch_aux_filled_cost disjointPathsForBatch_aux_cap_le
  disjointPathsForBatch_aux_assigned disjointPathsForBatch_aux_feasible
  disjointPathsForBatch_aux_integral Assignment.disjointPathsForBatch_aux_paths
  from GroupOptimization.GroupConstrainedIP.Lemmas.FlowAlgorithm

open Polyhedra

/-- Vertex splitting as in Claim F.A of Paper II. Its network integrality lemma
supplies the instance of Schrijver, Theorem 19.1, needed for rounding. -/
private theorem integralPaths_aux_round {k r : ℕ} {D : GainMultidigraph (Fin n) (Fin m) Unit}
    {A B : Finset (Fin n)} {c : Fin m → ℚ} (hc : ∀ a, 0 ≤ c a) {R : ℚ}
    {Q : Fin r → Walk D} {θ : Fin r → ℚ} (h : Fractional A B c k R Q θ) :
    ∃ P : Fin k → Walk D, Paths A B P ∧ cost P c ≤ R := by
  let F := job D A B k
  let U := feasible (overQ (M F)) (intVec ℚ (b F))
  have iff (x) : x ∈ U ↔ Assignment D A B k x :=
    (disjointPathsForBatch_aux_feasible F).trans disjointPathsForBatch_aux_assigned
  have bd (x) (hx : x ∈ U) (i) : x i ≤ 1 :=
    ((iff x).mp hx).fits i |>.trans (by exact_mod_cast
      (disjointPathsForBatch_aux_cap_le (S := A) (T := B) i))
  obtain ⟨_,hull⟩ := bounded_hull (overQ (M F)) (intVec ℚ (b F))
    ⟨1, fun x hx i ↦ by rw [abs_of_nonneg (((iff x).mp hx).pos i)]; exact bd x hx i⟩
  have cheap : ∃ x ∈ U.extremePoints ℚ, fee c ⬝ᵥ x ≤ R := by
    by_contra! no
    have cv : Convex ℚ {x : E n m → ℚ | R < fee c ⬝ᵥ x} :=
      convex_halfSpace_gt ⟨fun _ _ ↦ dotProduct_add _ _ _, fun _ _ ↦ dotProduct_smul _ _ _⟩ _
    have hm : fill Q θ ∈ U := (iff _).mpr (disjointPathsForBatch_aux_filled h)
    have hu : U = convexHull ℚ (U.extremePoints ℚ) := hull
    rw [hu] at hm
    exact (not_lt_of_ge (disjointPathsForBatch_aux_filled_cost h))
      (convexHull_min (fun x hx ↦ no x hx) cv hm)
  obtain ⟨x,hx,hc'⟩ := cheap
  have vert := extreme_iff_tangent.mp hx
  obtain ⟨z,hz⟩ := disjointPathsForBatch_aux_integral F
    (x := x) ⟨vert.1,fun d hd ↦ by
      have hmem : d ∈ tangent (overQ (M F)) (tight (overQ (M F)) (intVec ℚ (b F)) x) :=
        mem_tangent.mpr fun i hi ↦ hd i (mem_tight.mp hi)
      rw [vert.2] at hmem
      exact hmem⟩
  have ha := (iff x).mp vert.1
  have bin : disjointPathsForBatch_aux_Routing.Binary x := by
    intro i
    have hi := bd x vert.1 i
    have lo := ha.pos i
    have he : (z i : ℚ) = x i := congrFun hz i
    rw [← he] at hi lo ⊢
    have : z i ≤ 1 := by exact_mod_cast hi
    have : 0 ≤ z i := by exact_mod_cast lo
    exact_mod_cast (by omega : z i = 0 ∨ z i = 1)
  obtain ⟨p,_,hp,hle⟩ := Assignment.disjointPathsForBatch_aux_paths ha bin hc
  exact ⟨p,hp,hle.trans hc'⟩

private theorem integralPaths_aux_masses {r k : ℕ} {V : Type} [Fintype V]
    (θ : Fin r → ℝ) (S : V → Finset (Fin r)) (hk : 1 ≤ k)
    (hθ : ∀ i, 0 < θ i) (hm : (k : ℝ) ≤ ∑ i, θ i) (hl : ∀ v, ∑ i ∈ S v, θ i ≤ 1) :
    ∃ u : Fin r → ℚ, (∀ i, 0 < u i) ∧ ∑ i, u i = k ∧ ∀ v, ∑ i ∈ S v, u i ≤ 1 := by
  obtain ⟨T,hT⟩ := coneOfChanges_aux_approx
  have nn {x : ℝ} (h : 0 ≤ x) : ∀ᶠ l in atTop, 0 ≤ T l x := by
    rcases h.eq_or_lt with h|h
    · simp [← h]
    simpa using (hT x).eventually_const_le h
  have pos {x : ℝ} (h : 0 < x) : ∀ᶠ l in atTop, 0 < T l x := by
    simpa using (hT x).eventually (lt_mem_nhds h)
  have ps := eventually_all.mpr fun i ↦ pos (hθ i)
  have loads := eventually_all.mpr fun v ↦ nn (sub_nonneg.mpr (hl v))
  obtain ⟨l,⟨⟨p,q⟩,s⟩,t⟩ := (((ps.and loads).and (pos (show (0 : ℝ) < 1 by norm_num))).and
    (nn (sub_nonneg.mpr hm))).exists
  let d := ∑ i, T l (θ i)
  have kd : (k : ℚ) * T l 1 ≤ d := by
    have e : T l (k : ℝ) = (k : ℚ) * T l 1 := by simpa using map_nsmul (T l) k (1 : ℝ)
    simpa only [map_sub,map_sum,sub_nonneg,e] using t
  have kp : (0 : ℚ) < k := by exact_mod_cast hk
  have dp := (mul_pos kp s).trans_le kd
  refine ⟨fun i ↦ (k:ℚ) * T l (θ i) / d,fun i ↦ div_pos (mul_pos kp (p i)) dp,?_,fun v ↦ ?_⟩
  · rw [← sum_div,← mul_sum,mul_div_cancel_right₀ _ dp.ne']
  · rw [← sum_div,← mul_sum,div_le_iff₀ dp,one_mul]
    have h : ∑ i ∈ S v, T l (θ i) ≤ T l 1 := by simpa only [map_sub,map_sum,sub_nonneg] using q v
    exact le_trans (mul_le_mul_of_nonneg_left h kp.le) kd

private theorem integralPaths_aux_costs {r : ℕ} {E : Type} (w : E → ℝ) (ω : ℝ)
    (L : Fin r → List E) (h : ∀ i, ((L i).map w).sum < ω) :
    ∃ c : E → ℚ, (∀ i, w i ≤ (c i : ℝ)) ∧ ∀ i, ((((L i).map c).sum : ℚ) : ℝ) < ω := by
  choose q _ hq hlim using fun i ↦
    Rat.denseRange_cast.exists_seq_strictAnti_tendsto Rat.cast_mono (w i)
  have lim (l : List E) :
      Tendsto (fun k ↦ (((l.map (fun i ↦ q i k)).sum : ℚ) : ℝ)) atTop (𝓝 (l.map w).sum) := by
    induction l with
    | nil => simp
    | cons i l ih => simpa [Function.comp_def] using (hlim i).add ih
  obtain ⟨j,hj⟩ := (eventually_all.mpr fun i ↦ (lim (L i)).eventually (gt_mem_nhds (h i))).exists
  exact ⟨fun i ↦ q i j,fun i ↦ (hq i j).le,hj⟩

private theorem integralPaths_aux_fin (D : GainMultidigraph (Fin n) (Fin m) Unit)
    (w : Fin m → ℝ) (hw : 0 ≤ w) (A B : Finset (Fin n))
    (k : ℕ) (hk : 1 ≤ k) (ω : ℝ) {r : ℕ} (Q : Fin r → Walk D) (θ : Fin r → ℝ)
    (simple : ∀ i, (Q i).verts.Nodup)
    (hQ : ∀ i, (Q i).start ∈ A ∧ (Q i).finish ∈ B)
    (hθ : ∀ i, 0 < θ i) (hmass : (k : ℝ) ≤ ∑ i, θ i)
    (hload : ∀ v, (∑ i with v ∈ (Q i).verts, θ i) ≤ 1)
    (hweight : ∀ i, ((Q i).arcs.map w).sum < ω) :
    ∃ P : Fin k → Walk D, disjointPathsForBatch_aux_Routing.Paths A B P ∧
      (∑ i, ((P i).arcs.map w).sum) < k * ω := by
  obtain ⟨c,hc,hω⟩ := integralPaths_aux_costs w ω (fun i ↦ (Q i).arcs) hweight
  obtain ⟨u,hu,sumu,lu⟩ := integralPaths_aux_masses θ
    (fun v ↦ univ.filter fun i ↦ v ∈ (Q i).verts) hk hθ hmass hload
  let R := ∑ i, u i * ((Q i).arcs.map c).sum
  have hR : (R : ℝ) < k * ω := by
    have hn : (univ : Finset (Fin r)).Nonempty := by
      by_contra! h
      rw [h,sum_empty] at hmass
      have : (0:ℝ) < k := by exact_mod_cast hk
      exact this.not_ge hmass
    calc
      _ = ∑ i, (u i : ℝ) * (((Q i).arcs.map c).sum : ℝ) := by simp only [R,Rat.cast_sum,Rat.cast_mul]
      _ < ∑ i, (u i : ℝ) * ω := sum_lt_sum_of_nonempty hn fun i _ ↦
        mul_lt_mul_of_pos_left (hω i) (by exact_mod_cast hu i)
      _ = _ := by rw [← sum_mul,← Rat.cast_sum,sumu,Rat.cast_natCast]
  have hf : disjointPathsForBatch_aux_Routing.Fractional A B c k R Q u := by
    refine ⟨fun i ↦ (hu i).le,fun i ↦ (hQ i).1,fun i ↦ (hQ i).2,sumu,fun v ↦ ?_,le_rfl⟩
    simpa only [disjointPathsForBatch_aux_visits_mem (simple _),mul_ite,mul_one,mul_zero,
      sum_filter] using lu v
  obtain ⟨P,hP,hl⟩ := integralPaths_aux_round (fun e ↦ by exact_mod_cast (show (0 : ℝ) ≤ c e from (hw e).trans (hc e))) hf
  refine ⟨P,hP,lt_of_le_of_lt ?_ hR⟩
  refine le_trans ?_ (Rat.cast_le (K := ℝ) |>.mpr hl)
  rw [disjointPathsForBatch_aux_Routing.cost,Rat.cast_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Rat.cast_list_sum,List.map_map]
  exact List.sum_le_sum fun i _ ↦ hc i

end

/-- Lemma M.6 (Integral paths). Given A–B paths of positive masses totaling at
least k, vertex loads at most one and individual weights below ω, there are k
vertex-disjoint A–B paths of total weight below kω. Unit labels express a plain
digraph. The linkage includes both endpoints in its disjointness test. -/
theorem integralPaths {V E : Type} [Fintype V] [Fintype E] (Γ : GainMultidigraph V E Unit)
    (w : E → ℝ) (hw : 0 ≤ w) (A B : Finset V) (hAB : Disjoint A B)
    (k : ℕ) (hk : 1 ≤ k) (ω : ℝ) {r : ℕ} (Q : Fin r → ArcPath Γ) (θ : Fin r → ℝ)
    (hQ : ∀ i, FromTo A B (Q i)) (hθ : ∀ i, 0 < θ i) (hmass : (k : ℝ) ≤ ∑ i, θ i)
    (hload : ∀ v, (∑ i with v ∈ (Q i).toWalk.verts, θ i) ≤ 1)
    (hweight : ∀ i, ((Q i).arcs.map w).sum < ω) :
    ∃ paths : ArcLinkage Γ k, (∀ i, FromTo A B (paths.path i)) ∧
      (∑ i, ((paths.path i).arcs.map w).sum) < k * ω := by
  clear hAB
  let v := Fintype.equivFin V
  let e := Fintype.equivFin E
  let D : GainMultidigraph (Fin (Fintype.card V)) (Fin (Fintype.card E)) Unit :=
    ⟨⟨fun i ↦ v (Γ.tail (e.symm i)),fun i ↦ v (Γ.head (e.symm i))⟩,fun _ ↦ ()⟩
  let Q' : Fin r → Walk D := fun i ↦
    ⟨v (Q i).start,v (Q i).finish,(Q i).arcs.map e,integralPaths_aux_follows v e
      (fun j ↦ by simp [D]) (fun j ↦ by simp [D]) (Q i).follows⟩
  have verts (i) : (Q' i).verts = (Q i).toWalk.verts.map v := by
    simp [Walk.verts,Q',D,Function.comp_def]
  have hQ' (i) : (Q' i).start ∈ A.image v ∧ (Q' i).finish ∈ B.image v :=
    ⟨mem_image_of_mem _ (hQ i).1,mem_image_of_mem _ (hQ i).2⟩
  have load (x) : (∑ i with x ∈ (Q' i).verts,θ i) ≤ 1 := by
    obtain ⟨u,rfl⟩ := v.surjective x
    simpa [verts,v.injective.eq_iff] using hload u
  obtain ⟨p,hp,low⟩ := integralPaths_aux_fin D (w ∘ e.symm) (fun i ↦ hw _) _ _ k hk ω Q' θ
    (fun i ↦ by rw [verts]; exact (Q i).simple.map v.injective)
    hQ' hθ hmass load (fun i ↦ by simpa [Q',Function.comp_def] using hweight i)
  let W : Fin k → Walk Γ := fun i ↦
    ⟨v.symm (p i).start,v.symm (p i).finish,(p i).arcs.map e.symm,
      integralPaths_aux_follows v.symm e.symm (fun j ↦ by simp [D]) (fun j ↦ by simp [D])
        (p i).follows⟩
  have vert (i) : (W i).verts = (p i).verts.map v.symm := by
    simp [W,Walk.verts,D,Function.comp_def]
  let P : Fin k → ArcPath Γ := fun i ↦ ⟨W i,by rw [vert]; exact (hp.simple i).map v.symm.injective⟩
  have dis : Pairwise fun i j ↦ (W i).verts.Disjoint (W j).verts := by
    intro i j h x hx hy
    rw [vert,List.mem_map] at hx hy
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,eq⟩ := hy
    exact hp.separate h ha (v.symm.injective eq ▸ hb)
  refine ⟨⟨P,dis⟩,fun i ↦ ?_,?_⟩
  · obtain ⟨a,ha,eq⟩ := mem_image.mp (hp.first i)
    obtain ⟨b,hb,eq'⟩ := mem_image.mp (hp.last i)
    change v.symm (p i).start ∈ A ∧ v.symm (p i).finish ∈ B
    simpa [← eq,← eq'] using And.intro ha hb
  · simpa only [P,W,List.map_map] using low

end GroupOptimization.DeltaModularIP
end
