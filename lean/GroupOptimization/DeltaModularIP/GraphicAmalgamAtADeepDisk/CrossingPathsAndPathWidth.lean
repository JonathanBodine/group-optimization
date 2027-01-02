import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.ThickeningArcsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

variable {Γ : Multigraph V E}

variable {k : ℕ}

open UniqueMinor renaming pathWidth → pw

/-! ## Statements in Appendix D.24 -/

open Shared

private theorem crossingPathsAndPathWidth_aux_step (P : Γ.Path) (x : Bits V)
    (h : ∀ i : Fin P.length, x (P.vertex i.castSucc) = x (P.vertex i.succ)) (i : Fin (P.length + 1)) :
    x P.first = x (P.vertex i) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact ih.trans (h i)

private theorem crossingPathsAndPathWidth_aux_tied {Y : Set V} (h : Γ.ConnectedOn Y) :
    Traversal.whole Γ.left Γ.right Y := by
  intro x adj u hu v hv
  obtain ⟨P, rfl, rfl, sub⟩ := h.2 u hu v hv
  exact crossingPathsAndPathWidth_aux_step P x (fun i ↦
    adj _ (sub (Set.mem_range_self _)) _ (sub (Set.mem_range_self _))
      ⟨P.edge i, trivial, P.follows i⟩) (Fin.last _)

private theorem crossingPathsAndPathWidth_aux_rest {X : Set E} {x : Bits V}
    (hx : x ∈ Traversal.resting Γ.left Γ.right X) (P : Γ.Path)
    (i : Fin P.length) (hi : P.edge i ∈ X) :
    x (P.vertex i.castSucc) = x (P.vertex i.succ) := by
  rcases P.follows i with ⟨a, b⟩ | ⟨a, b⟩
  · rw [← a, ← b, hx _ hi]
  rw [← a, ← b, hx _ hi]

private theorem crossingPathsAndPathWidth_aux_along {X : Set E} {x : Bits V}
    (hx : x ∈ Traversal.resting Γ.left Γ.right X) (P : Γ.Path)
    (h : ∀ i, P.edge i ∈ X) (i : Fin (P.length + 1)) :
    x P.first = x (P.vertex i) :=
  crossingPathsAndPathWidth_aux_step P x
    (fun j ↦ crossingPathsAndPathWidth_aux_rest hx P j (h j)) i

private theorem crossingPathsAndPathWidth_aux_opposite [Fintype V] [Fintype E]
    {X : Set E} {w m : ℕ} (hx : Traversal.orderCut Γ.left Γ.right X ≤ w)
    (hm : w + 2 ≤ m) (Y : Fin m → Set V) (apart : Pairwise fun i j ↦ Disjoint (Y i) (Y j))
    (hc : ∀ i, Γ.ConnectedOn (Y i)) (P Q : Γ.Path) (red : ∀ i, P.edge i ∈ X)
    (blue : ∀ i, Q.edge i ∈ Xᶜ) (hp : ∀ i, (range P.vertex ∩ Y i).Nonempty)
    (hq : ∀ i, (range Q.vertex ∩ Y i).Nonempty) : False := by
  obtain ⟨D, small, solve⟩ := Traversal.oneCut Γ.left Γ.right X w hx
  have carrier (Z : Set E) (R : Γ.Path) (color : ∀ i, R.edge i ∈ Z)
      (hit : ∀ i, (range R.vertex ∩ Y i).Nonempty) :
      Traversal.carrier Γ.left Γ.right Z (range Y) D := by
    refine ⟨R.first, ?_⟩
    rintro _ ⟨i, rfl⟩ _
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hit i
    exact ⟨_, hj, fun x h ↦ crossingPathsAndPathWidth_aux_along h R color j⟩
  refine Traversal.opposite Γ.left Γ.right (range Y) X Xᶜ D ?_ ?_ (Set.union_compl_self _)
    solve ?_ (carrier X P red hp) (carrier Xᶜ Q blue hq)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
    exact apart (ne_of_apply_ne Y ne)
  · rintro _ ⟨i, rfl⟩
    exact crossingPathsAndPathWidth_aux_tied (hc i)
  have inj : Injective Y := by
    intro i j h
    by_contra ne
    obtain ⟨u, hu⟩ := (hc i).1
    exact Set.disjoint_left.mp (apart ne) hu (h ▸ hu)
  rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- A step function along a path has just one nonzero edge difference. -/
private def crossingPathsAndPathWidth_aux_jump {n : ℕ} (e : Fin n) (i : Fin (n+1))
    (t : ZMod 2) : ZMod 2 := if e.val < i.val then t else 0

private theorem crossingPathsAndPathWidth_aux_mixed (P : Γ.Path) {X : Set E}
    {x y : Bits V} (hx : x ∈ Traversal.resting Γ.left Γ.right X)
    (hy : y ∈ Traversal.resting Γ.left Γ.right Xᶜ)
    (a b : Fin P.length) (ha : P.edge a ∈ X) (hb : P.edge b ∉ X)
    (t : ZMod 2) (eq : ∀ i, x (P.vertex i) + y (P.vertex i) =
      crossingPathsAndPathWidth_aux_jump a i t + crossingPathsAndPathWidth_aux_jump b i t)
    (same : x P.first = x P.last) : t = 0 := by
  let J := fun e i ↦ crossingPathsAndPathWidth_aux_jump (n := P.length) e i t
  have steady (i e : Fin P.length) (ne : i ≠ e) : J e i.castSucc = J e i.succ := by
    have he : e.val < i.val ↔ e.val < i.val+1 := by omega
    simp only [J, crossingPathsAndPathWidth_aux_jump, Fin.val_castSucc, Fin.val_succ, he]
  have walk (i : Fin (P.length+1)) : x (P.vertex i) = x P.first + J b i := by
    induction i using Fin.induction with
    | zero => simp [J, crossingPathsAndPathWidth_aux_jump, Multigraph.Path.first]
    | succ i ih =>
      by_cases hi : P.edge i ∈ X
      · rw [← crossingPathsAndPathWidth_aux_rest hx P i hi, ih, steady i b
          (fun h ↦ hb (h ▸ hi))]
      have h1 := eq i.castSucc
      change _ = J a i.castSucc + J b i.castSucc at h1
      have h2 := eq i.succ
      change _ = J a i.succ + J b i.succ at h2
      rw [ih, steady i a (fun h ↦ hi (h.symm ▸ ha)),
        crossingPathsAndPathWidth_aux_rest hy P i hi] at h1
      apply add_right_cancel (b := y (P.vertex i.succ))
      rw [h2]
      calc
        _ = (x P.first + J b i.castSucc + y (P.vertex i.succ)) -
            J b i.castSucc + J b i.succ := by rw [h1, add_sub_cancel_right]
        _ = _ := by abel
  have h := walk (Fin.last _)
  change x P.last = _ at h
  rw [← same] at h
  simpa [J, crossingPathsAndPathWidth_aux_jump, b.isLt] using h.symm

/-- Mixed paths contribute independent classes modulo sums of potentials
constant on red edges and potentials constant on blue edges. -/
private theorem crossingPathsAndPathWidth_aux_rank [Fintype V] [Fintype E] [Fintype J]
    {X : Set E} {A B : Set V} (ca : Γ.ConnectedOn A) (cb : Γ.ConnectedOn B)
    (R : Γ.Path) (hr : R.Between A B) (red : ∀ i, R.edge i ∈ X)
    (P : J → Γ.Path) (hp : ∀ j, (P j).Between A B)
    (apart : Pairwise fun i j ↦ Disjoint (range (P i).vertex) (range (P j).vertex))
    (a b : ∀ j, Fin (P j).length) (ha : ∀ j, (P j).edge (a j) ∈ X)
    (hb : ∀ j, (P j).edge (b j) ∉ X) :
    Fintype.card J ≤ Traversal.orderCut Γ.left Γ.right X := by
  let U := Traversal.sumSpace Γ.left Γ.right X Xᶜ
  let f : (Σ j, Fin ((P j).length+1)) → V := fun u ↦ (P u.1).vertex u.2
  have inj : Injective f := by
    rintro ⟨j, i⟩ ⟨k, l⟩ h
    have he : j = k := by
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) (Set.mem_range_self i) ⟨l, h.symm⟩
    subst k
    exact congrArg (Sigma.mk j) ((P j).vertex.injective h)
  let step (j : J) (e : Fin (P j).length) (i : Fin ((P j).length+1)) :
      Bits J →ₗ[ZMod 2] ZMod 2 := if e.val < i.val then LinearMap.proj j else 0
  let g := fun u : (Σ j, Fin ((P j).length+1)) ↦
    step u.1 (a u.1) u.2 + step u.1 (b u.1) u.2
  let L : Bits J →ₗ[ZMod 2] Bits V := LinearMap.pi (Function.extend f g 0)
  have value (t : Bits J) (j : J) (i : Fin ((P j).length+1)) :
      L t ((P j).vertex i) = crossingPathsAndPathWidth_aux_jump (a j) i (t j) +
        crossingPathsAndPathWidth_aux_jump (b j) i (t j) := by
    change Function.extend f g 0 (f ⟨j, i⟩) t = _
    rw [inj.extend_apply]
    simp [g, step, crossingPathsAndPathWidth_aux_jump]
    split_ifs <;> rfl
  have lin : Injective (U.mkQ.comp L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    have hu : L t ∈ U := by
      rw [← Submodule.ker_mkQ U, LinearMap.mem_ker]
      exact ht
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hu
    have rx := (Traversal.fixed_mem ..).mp hx
    have ry := (Traversal.fixed_mem ..).mp hy
    have zero (v : V) (hv : v ∈ A ∪ B) : L t v = 0 := by
      by_cases hit : ∃ u, f u = v
      · obtain ⟨⟨j, i⟩, rfl⟩ := hit
        have ends : f ⟨j, i⟩ = (P j).first ∨ f ⟨j, i⟩ = (P j).last := by
          rcases hv with h | h
          · exact Or.inl (Set.mem_singleton_iff.mp ((hp j).1 ▸
              (show f ⟨j, i⟩ ∈ range (P j).vertex ∩ A from ⟨Set.mem_range_self i, h⟩)))
          exact Or.inr (Set.mem_singleton_iff.mp ((hp j).2 ▸
            (show f ⟨j, i⟩ ∈ range (P j).vertex ∩ B from ⟨Set.mem_range_self i, h⟩)))
        rcases ends with h | h
        · rw [h, Multigraph.Path.first, value]
          simp [crossingPathsAndPathWidth_aux_jump]
        rw [h, Multigraph.Path.last, value]
        simp [crossingPathsAndPathWidth_aux_jump, (a j).isLt, (b j).isLt,
          CharTwo.add_self_eq_zero]
      change Function.extend f g 0 v t = 0
      rw [Function.extend_apply' _ _ _ hit]
      rfl
    have const (D : Set V) (hc : Γ.ConnectedOn D) (hs : D ⊆ A ∪ B) :
        ∀ u ∈ D, ∀ v ∈ D, x u = x v := by
      apply crossingPathsAndPathWidth_aux_tied hc x
      rintro u hu v hv ⟨e, _, he⟩
      have ex (w) (hw : w ∈ D) : x w = -y w :=
        eq_neg_of_add_eq_zero_left ((congrFun hxy w).trans (zero w (hs hw)))
      by_cases h : e ∈ X
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [rx e h]
      rw [ex u hu, ex v hv]
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [ry e h]
    have ends (Q : Γ.Path) (hq : Q.Between A B) : Q.first ∈ A ∧ Q.last ∈ B :=
      ⟨(show Q.first ∈ range Q.vertex ∩ A by rw [hq.1]; exact rfl).2,
        (show Q.last ∈ range Q.vertex ∩ B by rw [hq.2]; exact rfl).2⟩
    funext j
    apply crossingPathsAndPathWidth_aux_mixed (P j) rx ry (a j) (b j) (ha j) (hb j) (t j)
      (fun i ↦ (congrFun hxy _).trans (value t j i))
    exact (const A ca Set.subset_union_left _ (ends _ (hp j)).1 _ (ends R hr).1).trans
      ((crossingPathsAndPathWidth_aux_along rx R red (Fin.last _)).trans
        (const B cb Set.subset_union_right _ (ends R hr).2 _ (ends _ (hp j)).2))
  have bound := LinearMap.finrank_le_finrank_of_injective lin
  have dim := U.finrank_quotient_add_finrank
  have rank := Traversal.resolveRank Γ.left Γ.right X
  change Module.finrank (ZMod 2) U + _ = _ at rank
  rw [Module.finrank_pi] at dim bound
  omega

private theorem crossingPathsAndPathWidth_aux_family [Fintype V] [Fintype E]
    {cpw m r : ℕ} (hm : cpw ≤ m) (Γ : Multigraph V E)
    (hw : Binary.linearWidth (cut Γ) ≤ cpw) (Y : Fin (m + 2) → Set V)
    (hdisjoint : Pairwise fun i j ↦ Disjoint (Y i) (Y j))
    (hconnected : ∀ i, Γ.ConnectedOn (Y i)) (P : Fin r → Γ.Path)
    (between : ∀ j, (P j).Between (Y 0) (Y (Fin.last (m + 1))))
    (apart : Pairwise fun i j ↦ Disjoint (range (P i).vertex) (range (P j).vertex))
    (hcross : ∀ j i, (range (P j).vertex ∩ Y i).Nonempty) : r ≤ cpw + 1 := by
  by_contra! many
  let last := Fin.last (m+1)
  have nonempty (j) : 0 < (P j).length := by
    by_contra! h
    have eq : (P j).first = (P j).last := congrArg (P j).vertex (Fin.ext (by simp; omega))
    have ha : (P j).first ∈ range (P j).vertex ∩ Y 0 := by rw [(between j).1]; exact rfl
    have hb : (P j).last ∈ range (P j).vertex ∩ Y last := by rw [(between j).2]; exact rfl
    exact Set.disjoint_left.mp (hdisjoint (show 0 ≠ last by simp [last])) ha.2
      (eq.symm ▸ hb.2)
  obtain ⟨ord, low⟩ := (Binary.linearWidthProperties (cut Γ)).1
  let prefixSet := fun k : ℕ ↦ {e | (ord e).val < k}
  let done := fun k ↦ ∃ j, ∀ i, (P j).edge i ∈ prefixSet k
  have full : ∃ k, done k := ⟨Fintype.card E, ⟨0, by omega⟩, fun i ↦ (ord _).isLt⟩
  let k := Nat.find full
  obtain ⟨j, red⟩ : done k := Nat.find_spec full
  have hx : Traversal.orderCut Γ.left Γ.right (prefixSet k) ≤ cpw := (low k).trans hw
  have late (u) (hu : ∀ i, (P u).edge i ∈ prefixSet k) :
      ∃ i, (ord ((P u).edge i)).val + 1 = k := by
    have hk : 0 < k := Nat.zero_lt_of_lt (hu ⟨0, nonempty u⟩)
    by_contra! h
    apply Nat.find_min full (show k-1 < k by omega)
    refine ⟨u, fun i ↦ ?_⟩
    have h1 : (ord ((P u).edge i)).val < k := hu i
    have h2 := h i
    change (ord ((P u).edge i)).val < k-1
    omega
  let J := {u : Fin r // u ≠ j}
  have blueEdge (u : J) : ∃ i, (P u).edge i ∉ prefixSet k := by
    by_contra! h
    obtain ⟨i, hi⟩ := late u h
    obtain ⟨l, hl⟩ := late j red
    have he : (P u).edge i = (P j).edge l := ord.injective (Fin.ext (by omega))
    have hit (Q : Γ.Path) (a : Fin Q.length) : Γ.left (Q.edge a) ∈ range Q.vertex :=
      (thickeningArcs_aux_pathEnds Q a).1
    exact Set.disjoint_left.mp (apart u.property) (hit (P u) i) (he.symm ▸ hit (P j) l)
  have redEdge (u : J) : ∃ i, (P u).edge i ∈ prefixSet k := by
    by_contra! h
    exact crossingPathsAndPathWidth_aux_opposite hx (by omega : cpw+2 ≤ m+2)
      Y hdisjoint hconnected (P j) (P u) red h
      (hcross j) (hcross u)
  choose a ha using redEdge
  choose b hb using blueEdge
  have bound := (crossingPathsAndPathWidth_aux_rank (hconnected 0) (hconnected last)
    (P j) (between j) red (fun u : J ↦ P u) (fun u ↦ between u)
    (fun _ _ ne ↦ apart (Subtype.val_injective.ne ne)) a b ha hb).trans hx
  have size : Fintype.card J = r - 1 := by
    rw [show Fintype.card J = _ from Fintype.card_subtype_compl (fun i ↦ i = j),
      Fintype.card_fin, Fintype.card_subtype_eq]
  omega

private def crossingPathsAndPathWidth_aux_restrict (A : Set E) (P : Γ.Path)
    (h : ∀ i, P.edge i ∈ A) : (Γ.onEdges A).Path :=
  ⟨P.length, P.vertex, ⟨fun i ↦ ⟨P.edge i,h i⟩,
    fun _ _ e ↦ P.edge.injective (congrArg Subtype.val e)⟩, P.follows⟩

/-- Lemma D.57 (Crossing paths and path-width). With m ≥ cpw + 2 intermediate
sets, every family of vertex-disjoint paths between the two end sets has size
at most cpw + 1. The last index of the m + 2 sets is m + 1. -/
theorem crossingPathsAndPathWidth [Fintype V] [Fintype E] (cpw m : ℕ) (hm : cpw + 2 ≤ m)
    (Γ : Multigraph V E) (hwidth : pw (cut Γ) ≤ cpw) (Y : Fin (m + 2) → Set V)
    (hdisjoint : Pairwise fun i j ↦ Disjoint (Y i) (Y j))
    (hconnected : ∀ i, Γ.ConnectedOn (Y i))
    (hcross : ∀ P : Γ.Path, P.Between (Y 0) (Y (Fin.last (m + 1))) →
      ∀ i, (range P.vertex ∩ Y i).Nonempty) :
    ∀ (r : ℕ) (P : Fin r → Γ.Path),
      (∀ j, (P j).Between (Y 0) (Y (Fin.last (m + 1)))) →
      (Pairwise fun i j ↦ Disjoint (range (P i).vertex) (range (P j).vertex)) → r ≤ cpw + 1 := by
  intro r P between apart
  -- Delete all edges except the paths and the edges internal to a level.
  let A : Set E := {e | (∃ j, e ∈ range (P j).edge) ∨
    ∃ i, Γ.left e ∈ Y i ∧ Γ.right e ∈ Y i}
  let Q (j) := crossingPathsAndPathWidth_aux_restrict A (P j)
    (fun k ↦ Or.inl ⟨j,Set.mem_range_self k⟩)
  have connected (i) : (Γ.onEdges A).ConnectedOn (Y i) := by
    refine ⟨(hconnected i).1,?_⟩
    intro u hu v hv
    obtain ⟨R,l,r,sub⟩ := (hconnected i).2 u hu v hv
    have keep (k) : R.edge k ∈ A := by
      refine Or.inr ⟨i,?_⟩
      obtain ⟨hl,hr⟩ := thickeningArcs_aux_pathEnds R k
      exact ⟨sub hl,sub hr⟩
    exact ⟨crossingPathsAndPathWidth_aux_restrict A R keep,l,r,sub⟩
  have eq : cut (Γ.onEdges A) = Binary.project (cut Γ) A := by
    rw [cut,cut,Binary.project,← LinearMap.range_comp]
    rfl
  have hw : Binary.linearWidth (cut Γ) ≤ cpw := by
    unfold pw at hwidth
    simp_rw [conn_eq] at hwidth
    exact hwidth
  have low : Binary.linearWidth (cut (Γ.onEdges A)) ≤ cpw := by
    rw [eq]
    exact (Binary.linearWidth_le_of_cuts Subtype.val Subtype.val_injective
      (fun X ↦ Binary.cutOrder_project_le (cut Γ) A X)).trans hw
  exact crossingPathsAndPathWidth_aux_family (by omega : cpw ≤ m) (Γ.onEdges A) low
    Y hdisjoint connected Q between apart (fun j ↦ hcross _ (between j))

end GroupOptimization.DeltaModularIP.DiskAmalgam
end
