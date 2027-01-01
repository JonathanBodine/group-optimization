import GeneralDeltaChallenges.AstraRegularCut
import GeneralDeltaIP.AstraRegular.Adapt
import GeneralDeltaIP.GroupExposure.Extend

/-! # Isolating the terminals of a minimum cut -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Expose

open Binary Relations PairRepair Block Module Mark Wing
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {L R P H : Set E} {m : ℕ}

theorem maximal_sees (full : sees U Lᶜ) (valid : H ⊆ (L ∪ R)ᶜ)
    (link : Holds U Rᶜ L H m)
    (largest : ∀ Q ⊆ (L ∪ R)ᶜ, Holds U Rᶜ L Q m → Q.ncard ≤ H.ncard) :
    sees (center U H) R := by
  intro x hx zero
  obtain ⟨mem,pins⟩ := mem_center_iff.mp hx
  apply full _ mem
  intro i hi
  by_contra ne
  have off : i ∈ (L ∪ R)ᶜ := fun hin ↦ hin.elim hi (fun h ↦ ne (zero i h))
  have next := Exposing.extend link (Exposing.increase (S := (Rᶜ)ᶜ ∪ H) (by
    rw [compl_compl]
    exact mem_center_iff.mpr ⟨mem,fun e he ↦ he.elim (zero e) (pins e)⟩) ne)
  have le := largest _ (Set.insert_subset off valid) next
  rw [Set.ncard_insert_of_notMem (show i ∉ H from fun h ↦ ne (pins i h))] at le
  omega

theorem chosen (left : sees U Rᶜ) (right : sees U Lᶜ) (lr : L ⊆ Rᶜ)
    (order : ∀ Q, L ⊆ Q → Q ⊆ Rᶜ → m ≤ cutOrder U Q) :
    ∃ H ⊆ (L ∪ R)ᶜ, sees (center U H) L ∧ sees (center U H) R ∧
      m ≤ finrank (ZMod 2) (center U H) := by
  obtain ⟨Q,sub,h⟩ := Mark.link U Rᶜ L m lr order
  have init : {H | H ⊆ (L ∪ R)ᶜ ∧ Holds U Rᶜ L H m}.Nonempty :=
    ⟨Q,fun i hi h ↦ h.elim (sub hi).2 (sub hi).1,h⟩
  obtain ⟨H,⟨valid,link⟩,largest⟩ := Set.exists_max_image _ Set.ncard (Set.toFinite _) init
  have swap (H) : Holds U Rᶜ L H m ↔ Holds U Lᶜ R H m := by
    simp only [Holds,compl_compl,Set.union_comm R L,add_comm]
  refine ⟨H,valid,?_,maximal_sees right valid link (fun Q s d ↦ largest Q ⟨s,d⟩),?_⟩
  · rw [Set.union_comm] at valid
    apply maximal_sees left valid ((swap H).mp link)
    intro J j b
    rw [Set.union_comm] at j
    exact largest _ ⟨j,(swap J).mpr b⟩
  have mono : rk U ((Rᶜ)ᶜ ∪ H) ≤ rk U (L ∪ (Rᶜ)ᶜ ∪ H) :=
    Mark.Linking.mono _ (Set.union_subset_union_left _ Set.subset_union_right)
  have pin := Outside.pin_rank U H L
  have le : rk (center U H) L ≤ finrank (ZMod 2) (center U H) := finrank_project_le _ _
  unfold Holds at link
  omega

omit [Fintype E] in
theorem chart_side {J : Set E} (pins : sees (center U H) L) (other : L ⊆ Pᶜ)
    (cover : H ∩ P ⊆ J) (x : Bits E) (hx : x ∈ center U Pᶜ) (zero : zeroOn J x) : x = 0 := by
  obtain ⟨mem,off⟩ := mem_center_iff.mp hx
  apply pins _ (mem_center_iff.mpr ⟨mem,?_⟩) (fun i hi ↦ off _ (other hi))
  intro i hi
  by_cases side : i ∈ P
  · exact zero _ (cover ⟨hi,side⟩)
  exact off _ side

private theorem dimensions {a b c d e f g h i j : ℕ}
    (ea : a + d = f + g) (eb : g + b = d) (ec : f + c = d)
    (e1 : j + 0 = b + c) (e2 : i + 0 = j + e)
    (e3 : i ≤ d) (e4 : h ≤ e) (e5 : a ≤ h) : h = e ∧ e = a ∧ i = d := by omega

theorem isolate (left : sees U Rᶜ) (right : sees U Lᶜ) (lp : L ⊆ P) (pr : P ⊆ Rᶜ)
    (order : ∀ Q, L ⊆ Q → Q ⊆ Rᶜ → cutOrder U P ≤ cutOrder U Q) :
    let Y := center U Pᶜ
    let Z := center U P
    ∃ J ⊆ P \ L, ∃ K ⊆ Pᶜ \ R,
      let H := center U (J ∪ K)
      chart Y J ∧ chart Z K ∧ finrank (ZMod 2) H = cutOrder U P ∧
      sees H L ∧ sees H R ∧ Disjoint Y Z ∧ Disjoint (Y ⊔ Z) H ∧ Y ⊔ Z ⊔ H = U := by
  intro Y Z
  obtain ⟨D,sub,p,q,dim⟩ := chosen left right (lp.trans pr) order
  have y : sees Y (D ∩ P) :=
    chart_side q (fun i hi h ↦ pr h hi) (Set.Subset.refl _)
  have z : sees Z (D ∩ Pᶜ) := by
    have h := chart_side (P := Pᶜ) p (show L ⊆ (Pᶜ)ᶜ by rwa [compl_compl])
      (Set.Subset.refl _)
    rwa [compl_compl] at h
  obtain ⟨J,sj,cj,_⟩ := chartOn _ _ y
  obtain ⟨K,sk,ck,_⟩ := chartOn _ _ z
  let H := center U (J ∪ K)
  have yz : Disjoint Y Z := by
    refine Submodule.disjoint_def.mpr ?_
    intro x hx hx'
    funext i
    by_cases hi : i ∈ P
    · exact (mem_center_iff.mp hx').2 _ hi
    exact (mem_center_iff.mp hx).2 _ hi
  have other : Disjoint (Y ⊔ Z) H := by
    refine Submodule.disjoint_def.mpr ?_
    intro x hx hx'
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    have zero := (mem_center_iff.mp hx').2
    have a : u = 0 := by
      apply cj.1 _ hu
      intro i hi
      have e := zero i (.inl hi)
      rwa [Pi.add_apply,(mem_center_iff.mp hv).2 _ (sj hi).2,add_zero] at e
    have b : v = 0 := by
      apply ck.1 _ hv
      intro i hi
      have e := zero i (.inr hi)
      rwa [a,zero_add] at e
    rw [a,b,zero_add]
  have inside (D) : center U D ≤ U := fun _ hx ↦ (mem_center_iff.mp hx).1
  have inc : Y ⊔ Z ⊔ H ≤ U := sup_le (sup_le (inside _) (inside _)) (inside _)
  have upper := Submodule.finrank_mono inc
  have eq1 := Submodule.finrank_sup_add_finrank_inf_eq Y Z
  have eq2 := Submodule.finrank_sup_add_finrank_inf_eq (Y ⊔ Z) H
  rw [yz.eq_bot,finrank_bot] at eq1
  rw [other.eq_bot,finrank_bot] at eq2
  have lower : center U D ≤ H := by
    intro x hx
    obtain ⟨hx,off⟩ := mem_center_iff.mp hx
    exact mem_center_iff.mpr ⟨hx,fun i hi ↦ off _ (hi.elim (fun h ↦ (sj h).1) (fun h ↦ (sk h).1))⟩
  have low := Submodule.finrank_mono lower
  have cut := cutOrder_add_finrank U P
  have ydim : finrank (ZMod 2) (project U Pᶜ) + finrank (ZMod 2) Y = finrank (ZMod 2) U :=
    (rankRules U Pᶜ).2.2
  have zdim : finrank (ZMod 2) (project U P) + finrank (ZMod 2) Z = finrank (ZMod 2) U :=
    (rankRules U P).2.2
  obtain ⟨eqH,measure,all⟩ := dimensions cut ydim zdim eq1 eq2 upper low dim
  have eq : center U D = H := Submodule.eq_of_le_of_finrank_eq lower eqH
  rw [eq] at p q
  exact ⟨J,fun i hi ↦ ⟨(sj hi).2,fun h ↦ sub (sj hi).1 (.inl h)⟩,
    K,fun i hi ↦ ⟨(sk hi).2,fun h ↦ sub (sk hi).1 (.inr h)⟩,cj,ck,
    measure,p,q,yz,other,
    Submodule.eq_of_le_of_finrank_eq inc all⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Expose
