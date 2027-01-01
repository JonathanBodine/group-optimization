import GeneralDeltaIP.Paper3.StrandsGrid

/-!
# Bounded height of spanning ladders
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical

variable {q : ℕ}

def LayerGrowth (q : ℕ) : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Rank E) (P Q : Set E),
    Avoids n q U.rk → Layer U P Q → (n+1)^2 ≤ rk U Q →
    ∃ e ∈ Q \ P, pts U P < pts (center U {e}) Q

def LayerBound (q : ℕ) : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Rank E) (F : ℕ → Set E) (t : ℕ),
    Avoids n q U.rk → Ladder U F t → (n+1)^2 ≤ rk U (F 0) → t ≤ (q+2) ^ ((n+1)^2)

def GoodLimit (q : ℕ) : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Rank E) (P : Set E),
    Avoids n q U.rk → Good U P → rk U P ≤ (n+1)^2 + (q+2) ^ ((n+1)^2)

namespace Growth

variable {E : Type} [Fintype E] {U : Rank E} {J : Set E} {i j : E}

theorem live_pair (ind : rk U J = J.ncard) (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j) :
    j ∉ hull (center U {i}) ∅ := by
  rw [hull_center,Set.empty_union]
  have rk2 := Rank.independent ind (Set.insert_subset hj (Set.singleton_subset_iff.mpr hi))
  rw [Set.ncard_insert_of_notMem (show j ∉ ({i} : Set E) from ne.symm),Set.ncard_singleton] at rk2
  have rk1 := Rank.independent ind (Set.singleton_subset_iff.mpr hi)
  rw [Set.ncard_singleton] at rk1
  change rk U (insert j {i}) ≠ rk U {i}
  omega

end Growth

theorem layerGrowth : LayerGrowth q := by
  intro E _ n U P Q excluded layer big
  obtain ⟨J,sub,same,add⟩ := U.basis ∅ (Q \ P)
  rw [Set.empty_union,Set.empty_union,layer.span] at same
  rw [Set.empty_union,rank_empty,zero_add] at add
  by_contra! small
  apply excluded.now.2
  have enough : Nonempty (Grid.Vertex n ↪ J) := by
    apply Embedding.nonempty_of_card_le
    have size := big.trans (same.symm.trans add).le
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at size
    simpa [Grid.Vertex,pow_two] using size
  obtain ⟨v⟩ := enough
  let u (i : Grid.Vertex n) : E := (v i).1
  have inj : Injective u := fun _ _ eq ↦ v.injective (Subtype.ext eq)
  have inside (i) : u i ∈ J \ P := ⟨(v i).2,(sub (v i).2).2⟩
  suffices pairs : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∃ e ∈ P, Triangle U i j e by
    choose f mem tri using fun e : Grid.Edge n ↦ pairs _ (inside (first e)).1 _
      (inside (last e)).1 (inj.ne (first_last e))
    exact ⟨f,grid_realization layer.low add inside inj mem tri⟩
  intro i hi j hj ne
  let V := center U {i}
  have old := Growth.all_old layer.low layer.sub (sub hi).2 (small i (sub hi))
  have hit := singleton_point (sub_hull V Q (sub hj).1) (Growth.live_pair add hi hj ne)
  rw [old] at hit
  obtain ⟨R,point,eq⟩ := hit
  obtain ⟨e,he,live,_⟩ := point_generator point
  have inside : R ⊆ P := point.2.2.trans (show hull U P = P from layer.low).subset
  have ht : e ∉ hull V ∅ := fun h ↦ live
    ((layer.low.mem_project (sub hi).2 (Set.empty_subset P) (inside he)).mp h)
  have image : hull V {e} = hull V {j} :=
    point_eq_hull (singleton_point (sub_hull V Q (sub hj).1) (Growth.live_pair add hi hj ne))
      (eq ▸ sub_hull V R he) ht
  exact ⟨e,inside he,triangle_of_pair layer.low (sub hj).2 (inside he) image⟩

namespace Height

variable {E : Type} [Fintype E] {U : Rank E} {F : ℕ → Set E}
    {P Q D : Set E} {t i : ℕ}

theorem pinned_rank (U : Rank E) (sub : D ⊆ P) :
    rk (center U D) P + rk U D = rk U P := by
  rw [pin_rank,Set.union_eq_self_of_subset_right sub]

theorem pinned_flat (flat : Flat U P) (sub : D ⊆ P) : Flat (center U D) P := by
  rw [Flat,hull_center,Set.union_eq_self_of_subset_right sub]
  exact flat

theorem pinned_layer (step : Layer U P Q) (sub : D ⊆ P) : Layer (center U D) P Q := by
  have total := pinned_rank U (sub.trans step.sub)
  refine ⟨pinned_flat step.low sub,pinned_flat step.high (sub.trans step.sub),step.sub,?_,?_⟩
  · have := pinned_rank U sub
    have := step.rise
    omega
  have inc : Q \ P ⊆ (Q \ P) ∪ D := Set.subset_union_left
  have high := Rank.mono U (Set.union_subset (show Q \ P ⊆ Q from Set.sdiff_subset)
    (sub.trans step.sub))
  have low := Rank.mono U inc
  rw [step.span] at low
  have := pin_rank U D (Q \ P)
  omega

omit [Fintype E] in
theorem at_index (lad : Ladder U F t) (le : i ≤ t) :
    F 0 ⊆ F i ∧ Flat U (F i) ∧ rk U (F i) = rk U (F 0) + i := by
  induction i with
  | zero => exact ⟨Set.Subset.rfl,lad.start,rfl⟩
  | succ i ih =>
    obtain ⟨sub,_,dim⟩ := ih (by omega)
    have layer := lad.step i le
    exact ⟨sub.trans layer.sub,layer.high,by rw [layer.rise,dim]; omega⟩

theorem pinned (lad : Ladder U F t) (sub : D ⊆ F 0) : Ladder (center U D) F t :=
  ⟨pinned_flat lad.start sub,fun i lt ↦
    pinned_layer (lad.step i lt) (sub.trans (at_index lad lt.le).1)⟩

omit [Fintype E] in
theorem tail (lad : Ladder U F t) (le : i ≤ t) :
    Ladder U (fun j ↦ F (i+j)) (t-i) :=
  ⟨(at_index lad le).2.1,fun j lt ↦ lad.step (i+j) (by omega)⟩

theorem normalize {b : ℕ} (U : Rank E) (P : Set E) (low : b ≤ rk U P) :
    ∃ D ⊆ P, rk (center U D) P = b := by
  obtain ⟨A,sub,span,ind⟩ := U.basis ∅ P
  rw [Set.empty_union,Set.empty_union] at span
  rw [Set.empty_union,rank_empty,zero_add] at ind
  obtain ⟨D,ds,num⟩ := Set.exists_subset_card_eq (show rk U P - b ≤ A.ncard by omega)
  have dim := Rank.independent ind ds
  have eq := pinned_rank U (ds.trans sub)
  exact ⟨D,ds.trans sub,by omega⟩

theorem count (growth : LayerGrowth q) {E : Type} [Fintype E] {n t : ℕ}
    {U : Rank E} {F : ℕ → Set E} (excluded : Avoids n q U.rk) (lad : Ladder U F t)
    (dim : rk U (F 0) = (n+1)^2) : pts U (F 0) + t ≤ (q+2) ^ ((n+1)^2) := by
  induction t generalizing U F with
  | zero =>
    rw [add_zero,← dim]
    exact pts_le_pow U _ excluded
  | succ t ih =>
    have layer := lad.step 0 (Nat.succ_pos _)
    have rise : rk U (F 1) = (n+1)^2 + 1 := layer.rise.trans (by rw [dim])
    obtain ⟨e,he,more⟩ := growth n U (F 0) (F 1) excluded layer (by omega)
    have live : rk U {e} = 1 := rank_one_iff.mpr fun loop ↦
      he.2 (layer.low.contains_hull (Set.empty_subset _) loop)
    have hit : {e} ⊆ F 1 := Set.singleton_subset_iff.mpr he.1
    have rank := pinned_rank U hit
    have next : Ladder U (fun j ↦ F (1+j)) t := tail (i := 1) lad (by omega)
    have total := ih (excluded.pin {e}) (pinned next hit)
      (show rk (center U {e}) (F 1) = (n+1)^2 by omega)
    change pts (center U {e}) (F 1) + t ≤ _ at total
    omega

end Height

theorem layerBound_of_growth (h : LayerGrowth q) : LayerBound q := by
  intro E _ n U F t excluded lad low
  obtain ⟨D,sub,rank⟩ := Height.normalize U (F 0) low
  exact (Nat.le_add_left ..).trans (Height.count h (excluded.pin D)
    (Height.pinned lad sub) rank)

theorem goodLimit_of_bound (h : LayerBound q) : GoodLimit q := by
  rintro E _ n U P excluded ⟨F,t,lad,start,rfl⟩
  have dim := (Height.at_index lad le_rfl).2.2
  let b := (n+1)^2
  by_cases le : b-1 ≤ t
  · have low := (Height.at_index lad le).2.2
    have limit := h n U _ _ excluded (Height.tail lad le)
      (show b ≤ rk U (F (b-1)) by omega)
    have pos : 0 < (n+1)^2 := by positivity
    unfold b at limit le
    omega
  unfold b at le
  rw [dim, start]
  exact (show 1 + t ≤ (n+1)^2 by omega).trans (Nat.le_add_right ..)

theorem layerBound : LayerBound q := layerBound_of_growth layerGrowth

theorem goodLimit : GoodLimit q := goodLimit_of_bound layerBound

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3
