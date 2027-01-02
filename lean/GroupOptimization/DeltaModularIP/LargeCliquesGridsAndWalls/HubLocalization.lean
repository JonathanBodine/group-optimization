import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.HubLocalization.Allowed

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Shared.Terminal

variable {E X Y Z : Type} [Fintype E] [AddCommGroup X] [Module 𝔽₂ X]
  [AddCommGroup Y] [Module 𝔽₂ Y] [AddCommGroup Z] [Module 𝔽₂ Z]

-- Vanishing on contracted positions is sufficient for a form to descend.
private def hubLocalization_aux_descends (x : E → X) (T : X →ₗ[𝔽₂] Y) :=
  ∀ α : X →ₗ[𝔽₂] 𝔽₂, (∀ e, T (x e) = 0 → α (x e) = 0) →
    ∃ β : Y →ₗ[𝔽₂] 𝔽₂, ∀ z ∈ LinearMap.range (combination x), β (T z) = α z

private theorem hubLocalization_aux_post (x : E → X) (T : X →ₗ[𝔽₂] Y)
    (z) (hz : z ∈ LinearMap.range (combination x)) :
    T z ∈ LinearMap.range (combination (T ∘ x)) := by
  obtain ⟨w,rfl⟩ := hz
  exact ⟨w,by rw [largeCliquesForceGraphicFrame_aux_value,largeCliquesForceGraphicFrame_aux_value,map_sum]; rfl⟩

private theorem hubLocalization_aux_chain (x : E → X) (T : X →ₗ[𝔽₂] Y) (U : Y →ₗ[𝔽₂] Z)
    (a : hubLocalization_aux_descends x T) (b : hubLocalization_aux_descends (T ∘ x) U) : hubLocalization_aux_descends x (U.comp T) := by
  intro α pin
  obtain ⟨β,agree⟩ := a α (fun e h ↦ pin e (by rw [LinearMap.comp_apply,h,map_zero]))
  have eq (e) : β (T (x e)) = α (x e) := agree _ ⟨_,combination_single _ _⟩
  obtain ⟨γ,read⟩ := b β (fun e h ↦ (eq e).trans (pin e h))
  exact ⟨γ,fun z hz ↦ (read _ (hubLocalization_aux_post x T z hz)).trans (agree z hz)⟩

end

section

open Shared.Terminal

variable {E : Type} [Fintype E] (H : Hub E)

private theorem hubLocalization_aux_reduction {V : BinarySpace E} {d : ℕ} (std : hubLocalization_aux_standard H V d)
    {C : ∀ _ : H.C, hubLocalization_aux_correction H} (ok : ∀ j, hubLocalization_aux_ok H j (C j)) :
    hubLocalization_aux_descends H.column (hubLocalization_aux_contractMap H C) := by
  intro α pin
  apply gainBalancingAtLargeCliqueModel_aux_factor
  intro z hz zero
  have vanish (j : H.C) : hubLocalization_aux_center H (C j (hubLocalization_aux_isolate H j z.2)) = 0 := by
    rw [hubLocalization_aux_center,LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro b _
    change (C j (hubLocalization_aux_isolate H j z.2)).1 (.inr b) = 0
    by_contra nz
    have hit : Sum.inr b ∈ hubLocalization_aux_area H j := ((ok j).1 _ (hubLocalization_aux_insidePart H std.1 z hz j)).1 nz
    rcases hit with ⟨_,_,e⟩|⟨a,ha,e⟩
    · exact Sum.inl_ne_inr e
    obtain rfl := Sum.inr.inj e
    have h := hubLocalization_aux_centerAt H std ok z hz j a ha
    rw [zero,Prod.fst_zero,Pi.zero_apply,eq_comm,sub_eq_zero] at h
    exact nz h.symm
  choose x loc priv pub killed using fun j ↦ (ok j).2.1 _ (hubLocalization_aux_insidePart H std.1 z hz j) (vanish j)
  have eq : z = ∑ j, combination H.column (x j) := by
    rw [hubLocalization_aux_formula,sub_eq_zero] at zero
    have eq : hubLocalization_aux_public H z = hubLocalization_aux_public H (∑ j, combination H.column (x j)) := by
      rw [zero,map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (pub j).symm
    apply Prod.ext
    · exact Prod.ext (funext fun i ↦ congrFun (congrArg Prod.fst eq) (Sum.inl i))
        (by have e := congrArg Prod.snd eq; exact e)
    rw [Prod.snd_sum]
    funext i
    simp only [hubLocalization_aux_privateSum,priv,Finset.sum_apply]
    simp [hubLocalization_aux_isolate]
  rw [eq,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [largeCliquesForceGraphicFrame_aux_value,map_sum]
  apply Finset.sum_eq_zero
  intro e he
  have mem : e ∈ support (x j) := (Finset.mem_filter.mp he).2
  exact pin e (by rw [hubLocalization_aux_reduced H std.1 C e j (loc j mem),killed j e mem,sub_self])

private theorem hubLocalization_aux_readWires {V : BinarySpace E} {d : ℕ} (std : hubLocalization_aux_standard H V d)
    {C : ∀ _ : H.C, hubLocalization_aux_correction H} (ok : ∀ j, hubLocalization_aux_ok H j (C j))
    (u v) (adj : H.adjacency.Adj u v) :
    ∃ e, hubLocalization_aux_contractMap H C (H.column e) = hubLocalization_aux_wire H u v := by
  have read (b : H.B) (x) (hx : x ∈ hubLocalization_aux_edges H b) : ∃ e, hubLocalization_aux_contractMap H C (H.column e) = x := by
    obtain ⟨j,tag⟩ := std.2.2.2.2 b
    obtain ⟨e,he,eq⟩ := (ok j).2.2 _ ⟨b,(tag j).mpr rfl,hx⟩
    exact ⟨e,(hubLocalization_aux_reduced H std.1 C e j he).trans eq⟩
  rcases u with u|b <;> rcases v with v|a
  · have ne : u ≠ v := fun h ↦ adj.ne (congrArg Sum.inl h)
    have pair : ∃ b, H.T b = {u,v} := by
      rcases adj.2 with ⟨b,h⟩|⟨b,h⟩
      · exact ⟨b,h⟩
      exact ⟨b,h.trans (Set.pair_comm ..)⟩
    obtain ⟨b,h⟩ := pair
    refine read b _ ?_
    rw [hubLocalization_aux_edges,dite_eq_right (by rw [h,Set.ncard_pair ne]; decide)]
    exact ⟨u,v,ne,h,rfl⟩
  · refine read a.val _ ?_
    rw [hubLocalization_aux_edges,dite_eq_left a.property]
    exact ⟨u,adj.2.resolve_left id,rfl⟩
  · refine read b.val _ ?_
    rw [hubLocalization_aux_edges,dite_eq_left b.property]
    exact ⟨v,adj.2.resolve_right id,Prod.ext (add_comm ..) rfl⟩
  exact (adj.2.elim id id).elim

end

section

open Shared.Terminal

variable {E : Type} [Fintype E] (H : Hub E)

omit [Fintype E] in
private theorem hubLocalization_aux_areaSize (groups : H.Groups) (j : H.C) : (hubLocalization_aux_area H j).ncard ≤ 4 := by
  have card : (H.contact j).ncard ≤ 3 := by
    cases tag : H.group j with
    | none => simp [(groups.1 j).mp tag]
    | some b => exact (Set.ncard_le_ncard (show H.contact j ⊆ H.T b from
        fun _ h ↦ ⟨j,tag,h⟩)).trans (hubLocalization_aux_three H groups b)
  have sub : Set.Subsingleton {b : hubLocalization_aux_starType H | H.group j = some b.val} :=
    fun _ hi _ hk ↦ Subtype.ext (Option.some.inj (hi.symm.trans hk))
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
    (le_trans Set.ncard_image_le card) (le_trans Set.ncard_image_le (Set.ncard_le_one_iff_subsingleton.mpr sub)))

-- Eliminate a basis of the remaining hub coordinates. Its columns involve
-- at most four graph vertices each and all graph pairs are preserved.
private theorem hubLocalization_aux_dropHub (x : E → hubLocalization_aux_base H) (groups : H.Groups)
    (loc : ∀ e, x e ∈ hubLocalization_aux_allowed H (hubLocalization_aux_area H (H.component e))) :
    ∃ (U : hubLocalization_aux_base H →ₗ[𝔽₂] (hubLocalization_aux_nodes H → 𝔽₂)) (D : Set (hubLocalization_aux_nodes H)),
      hubLocalization_aux_descends x U ∧ D.ncard ≤ 4 * H.a ∧
      (∀ u v, U (hubLocalization_aux_wire H u v) = Cliques.pair u v) ∧
      (∀ z i, i ∉ D → U z i = z.1 i) ∧
      ∀ z ∈ LinearMap.range (combination x), U z ∈ ev (hubLocalization_aux_nodes H) := by
  let h : E → Cliques.Bits H.a := fun e ↦ (x e).2
  obtain ⟨B,p,q,_,inv,unit,rep⟩ := hubLocalization_aux_basis h ∅ (linearIndepOn_empty 𝔽₂ h)
  let r := combination (fun b : B ↦ x b.val)
  let y (z : hubLocalization_aux_base H) := r (q z.2)
  let U := LinearMap.fst 𝔽₂ (hubLocalization_aux_nodes H → 𝔽₂) (Cliques.Bits H.a) -
    (LinearMap.fst 𝔽₂ _ _).comp (r.comp (q.comp (LinearMap.snd _ _ _)))
  have val (z) : U z = z.1 - (y z).1 := rfl
  have snd (w) : (r w).2 = p w := by
    have sum : ∑ b, w b • hubLocalization_aux_unit b = w := by
      funext i
      simp [hubLocalization_aux_unit,Pi.single_apply,Finset.sum_apply]
    conv_rhs => rw [← sum]
    simp only [map_sum,map_smul,unit,r,combination,LinearMap.sum_apply,
      LinearMap.smulRight_apply,LinearMap.proj_apply,Prod.snd_sum,h]
    rfl
  have fix (z) (hz : z ∈ LinearMap.range (combination x)) : (y z).2 = z.2 := by
    obtain ⟨w,rfl⟩ := hz
    unfold y
    rw [snd,largeCliquesForceGraphicFrame_aux_value,Prod.snd_sum,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ rep i
  have vanish (b : B) : U (x b.val) = 0 := by
    rw [val]
    have eq : q (h b.val) = hubLocalization_aux_unit b := by rw [← unit,inv _]
    change _ - (r (q (h b.val))).1 = 0
    rw [eq]
    exact sub_eq_zero.mpr (congrArg Prod.fst (combination_single (fun i : B ↦ x i.val) b)).symm
  let D := ⋃ b : B, hubLocalization_aux_area H (H.component b.val)
  refine ⟨U,D,?_,?_,?_,?_,?_⟩
  · intro α pin
    apply gainBalancingAtLargeCliqueModel_aux_factor
    intro z hz zero
    have eq : z = y z := Prod.ext (sub_eq_zero.mp zero) (fix z hz).symm
    rw [eq]
    unfold y r
    rw [largeCliquesForceGraphicFrame_aux_value,map_sum]
    exact Finset.sum_eq_zero fun b _ ↦ pin b.val (vanish b)
  · have size : Fintype.card B ≤ H.a := by
      have le := LinearMap.finrank_le_finrank_of_injective inv.injective
      simpa [Cliques.Bits,finrank_pi] using le
    refine (Set.ncard_iUnion_le_of_fintype (fun b : B ↦ hubLocalization_aux_area H (H.component b.val))).trans ?_
    calc
      _ ≤ ∑ _ : B, 4 := Finset.sum_le_sum fun b _ ↦ hubLocalization_aux_areaSize H groups _
      _ = 4 * Fintype.card B := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ size
  · intro u v
    simp [val,y,hubLocalization_aux_wire]
  · intro z i out
    rw [val,Pi.sub_apply,sub_eq_self]
    unfold y r
    rw [largeCliquesForceGraphicFrame_aux_value,Prod.fst_sum,Finset.sum_apply]
    exact Finset.sum_eq_zero fun b _ ↦ notMem_support.mp (fun h ↦
      out (Set.mem_iUnion.mpr ⟨b,(loc b.val).1 h⟩))
  intro z hz
  have all (z) (hz : z ∈ LinearMap.range (combination x)) : z ∈ hubLocalization_aux_allowed H Set.univ := by
    obtain ⟨w,rfl⟩ := hz
    rw [largeCliquesForceGraphicFrame_aux_value]
    exact Submodule.sum_mem _ fun i _ ↦ ⟨Set.subset_univ _,(loc i).2⟩
  have hy : y z ∈ LinearMap.range (combination x) := by
    unfold y r
    rw [largeCliquesForceGraphicFrame_aux_value]
    exact Submodule.sum_mem _ fun b _ ↦ ⟨_,combination_single x b.val⟩
  have even := (Submodule.sub_mem _ (all z hz) (all _ hy)).2
  rw [Prod.snd_sub,fix z hz,sub_self,map_zero,add_zero] at even
  apply LinearMap.mem_ker.mpr
  rw [LinearMap.sum_apply]
  exact even

end

section

open Shared.Terminal

variable {U A E : Type} [Fintype U] [Fintype A] [Fintype E]

private def hubLocalization_aux_territories (G : SimpleGraph U) (θ : U → A) : Prop :=
  (∀ i, (G.induce (θ ⁻¹' {i})).Connected) ∧
  ∀ i j, i ≠ j → Adjacent G (θ ⁻¹' {i}) (θ ⁻¹' {j})

private theorem hubLocalization_aux_linearUnits {X : Type} [AddCommGroup X] [Module 𝔽₂ X]
    {f g : (U → 𝔽₂) →ₗ[𝔽₂] X} (eq : ∀ u, f (hubLocalization_aux_unit u) = g (hubLocalization_aux_unit u)) : f = g := by
  rw [← hubLocalization_aux_columnMap f,← hubLocalization_aux_columnMap g,funext eq]

private theorem hubLocalization_aux_collapseEven (θ : U → A) (z : U → 𝔽₂) (hz : z ∈ ev U) :
    Relations.collapse θ z ∈ ev A := by
  have eq : ((∑ i : A, LinearMap.proj i : (A → 𝔽₂) →ₗ[𝔽₂] 𝔽₂).comp
      (Relations.collapse θ)) = ∑ u, LinearMap.proj u := by
    apply hubLocalization_aux_linearUnits
    intro u
    simp [hubLocalization_aux_unit,Relations.collapse_single,LinearMap.sum_apply]
  exact LinearMap.mem_ker.mpr ((DFunLike.congr_fun eq z).trans (LinearMap.mem_ker.mp hz))

omit [Fintype A] in
private theorem hubLocalization_aux_collapsePair (θ : U → A) (u v) :
    Relations.collapse θ (Cliques.pair u v) = Cliques.pair (θ u) (θ v) :=
  Relations.collapse_pair _ _ _

private theorem hubLocalization_aux_trees {G : SimpleGraph U} {θ : U → A} (part : hubLocalization_aux_territories G θ)
    (x : E → U → 𝔽₂) (edge : ∀ u v, G.Adj u v → ∃ e, x e = Cliques.pair u v) :
    hubLocalization_aux_descends x (Relations.collapse θ) ∧
    ∀ i j, i ≠ j → ∃ e, Relations.collapse θ (x e) = Cliques.pair i j := by
  constructor
  · intro α pin
    have reach (i : A) {u v : θ ⁻¹' {i}} (w : (G.induce (θ ⁻¹' {i})).Walk u v) :
        α (hubLocalization_aux_unit u.val) = α (hubLocalization_aux_unit v.val) := by
      induction w with
      | nil => rfl
      | cons adj _ ih =>
        rename_i a b c _
        obtain ⟨e,eq⟩ := edge a.val b.val adj
        have same : θ a.val = θ b.val := (show θ a.val = i from a.property).trans
          (show θ b.val = i from b.property).symm
        have h := pin e (by rw [eq,hubLocalization_aux_collapsePair,same]
                            ext; simp [Cliques.pair,CharTwo.add_self_eq_zero])
        rw [eq,Cliques.pair,map_add,← CharTwo.sub_eq_add,sub_eq_zero] at h
        exact h.trans ih
    let r (i : A) := (part.1 i).nonempty.some
    let β := combination fun i ↦ α (hubLocalization_aux_unit (r i).val)
    have eq : β.comp (Relations.collapse θ) = α := by
      apply hubLocalization_aux_linearUnits
      intro u
      unfold β
      rw [LinearMap.comp_apply,hubLocalization_aux_unit,Relations.collapse_single,combination_single]
      exact reach (θ u) ((part.1 (θ u)) (r _) ⟨u,rfl⟩).some
    exact ⟨β,fun z _ ↦ DFunLike.congr_fun eq z⟩
  intro i j ne
  obtain ⟨u,hu,v,hv,adj⟩ := part.2 i j ne
  obtain ⟨e,eq⟩ := edge u v adj
  change θ u = i at hu
  change θ v = j at hv
  exact ⟨e,by rw [eq,hubLocalization_aux_collapsePair,hu,hv]⟩

end

section

open Shared.Terminal

variable {E A : Type} [Fintype E] [Fintype A] (H : Hub E)

private theorem hubLocalization_aux_testLayers {V : BinarySpace E} {d : ℕ} (std : hubLocalization_aux_standard H V d)
    (T : hubLocalization_aux_ambient H →ₗ[𝔽₂] (A → 𝔽₂)) (desc : hubLocalization_aux_descends H.column T)
    (edge : ∀ i j, i ≠ j → ∃ e, T (H.column e) = Cliques.pair i j)
    (large : 2 ≤ Fintype.card A) :
    let R := H.K₀.map T
    layers (hubLocalization_aux_pairs (fun i ↦ R.mkQ (hubLocalization_aux_unit i))) ≤ layers V := by
  intro R
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp large
  obtain ⟨a,b,ne⟩ := exists_pair_ne A
  obtain ⟨e₀,_⟩ := edge a b ne
  have cross (i : A × A) : ∃ e, i.1 ≠ i.2 → T (H.column e) = Cliques.pair i.1 i.2 := by
    by_cases h : i.1 ≠ i.2
    · obtain ⟨e,eq⟩ := edge _ _ h
      exact ⟨e,fun _ ↦ eq⟩
    exact ⟨e₀,fun h' ↦ (h h').elim⟩
  choose f read using cross
  let P := {e | T (H.column e) = 0}
  let X := {i : A × A | i.1 ≠ i.2}
  have val (i : A × A) : (if i ∈ X then T (H.column (f i)) else 0) =
      hubLocalization_aux_unit i.1 + hubLocalization_aux_unit i.2 := by
    split_ifs with h
    · exact read i h
    have eq : i.1 = i.2 := not_ne_iff.mp h
    rw [eq,CharTwo.add_self_eq_zero]
  suffices hubLocalization_aux_pairs (fun i ↦ R.mkQ (hubLocalization_aux_unit i)) =
      (Replication.copies (Block.center V P) f).map (Device.keep X) by
    rw [this]
    exact (largeCliquesForceGraphicFrame_aux_mask _ X).trans (Readout.copyFlags _ _ _)
  ext z
  rw [hubLocalization_aux_pairs,gainBalancingAtLargeCliqueModel_aux_mem]
  constructor
  · rintro ⟨α,h⟩
    let β := (α.comp R.mkQ).comp T
    have kill : H.K₀ ≤ LinearMap.ker β := by
      intro y hy
      have hit : R.mkQ (T y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,hy,rfl⟩
      unfold β
      rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.comp_apply,hit,map_zero]
    have mem : β ∘ H.column ∈ Block.center V P := by
      refine Wing.mem_center_iff.mpr ⟨(std.1.2.2.1 _).mpr ⟨β,kill,fun _ ↦ rfl⟩,?_⟩
      intro e he
      unfold β
      rw [Function.comp_apply,LinearMap.comp_apply,show T (H.column e) = 0 from he,map_zero]
    refine ⟨_,Replication.mem_copies.mpr ⟨_,mem,rfl⟩,?_⟩
    funext i
    rw [h,← map_add,← val]
    by_cases hi : i ∈ X <;> simp [Device.keep,hi,β]
  rintro ⟨w,hw,rfl⟩
  obtain ⟨y,hy,rfl⟩ := Replication.mem_copies.mp hw
  obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hy
  obtain ⟨α,kill,h⟩ := (std.1.2.2.1 _).mp mem
  obtain ⟨β,agree⟩ := desc α (fun e he ↦ (h e).symm.trans (pin e he))
  have van : R ≤ LinearMap.ker β := by
    rintro _ ⟨v,hv,rfl⟩
    exact LinearMap.mem_ker.mpr ((agree _ (std.2.2.2.1 hv)).trans (LinearMap.mem_ker.mp (kill hv)))
  refine ⟨R.liftQ β van,?_⟩
  intro i
  rw [← map_add,← val]
  change X.indicator (y ∘ f) i = β _
  rw [Set.indicator]
  split_ifs
  · exact (h _).trans (agree _ ⟨_,combination_single _ _⟩).symm
  exact (map_zero _).symm

end

section

open GraphicFrames Shared.Terminal

-- A uniform form of the free-location and territory arguments.
private def hubLocalization_aux_placement (k d : ℕ) : Prop :=
  ∃ L n : ℕ, ∀ {U Z : Type} [Fintype U] [Fintype Z] [Nonempty Z] {m : ℕ} {G : SimpleGraph U}
    (M : CliqueModel G m) (charge : Z → U → 𝔽₂),
    n ≤ m → TwoConnected G Set.univ → Fintype.card Z ≤ 2 ^ d →
    ∃ (t : ℕ) (θ : U → Fin t), 4 * 2 ^ f k + d + 2 ≤ t ∧ hubLocalization_aux_territories G θ ∧
      ∀ z, (support (Relations.collapse θ (charge z))).ncard ≤ 2 * d →
        RhoLe M (support (charge z)) L

private def hubLocalization_aux_controls (d L : ℕ) : Prop :=
  ∃ D n : ℕ, d ≤ D ∧ ∀ {E : Type} [Fintype E] {m : ℕ}
    (W : BinarySpace E) (H : Hub E) (M : CliqueModel H.adjacency m),
    n ≤ m → hubLocalization_aux_standard H W d →
    ∃ (C : ∀ _ : H.C, hubLocalization_aux_correction H) (I : Set (hubLocalization_aux_nodes H)),
      (∀ j, hubLocalization_aux_ok H j (C j)) ∧ H.Enclosure M D I ∧ ∀ z ∈ H.K₀,
        RhoLe M (support (hubLocalization_aux_contractMap H C z).1) (L + 4*d) → hubLocalization_aux_flag H z ⊆ I

variable {U : Type} [Fintype U] {G : SimpleGraph U} {m : ℕ} (M : CliqueModel G m)

omit [Fintype U] in
private theorem hubLocalization_aux_rhoMono {A B : Set U} {a b : ℕ} (r : RhoLe M B b)
    (sub : A ⊆ B) (le : b ≤ a) : RhoLe M A a := by
  obtain ⟨I,J,⟨cut,inc,miss⟩,cost⟩ := r
  exact ⟨I,J,⟨cut,sub.trans inc,miss⟩,cost.trans le⟩

private theorem hubLocalization_aux_rhoSize {A : Set U} {a : ℕ} (cost : A.ncard ≤ a) (large : a < m) :
    RhoLe M A a := by
  obtain ⟨i,hi⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard (t := (Set.univ : Set (Fin m)))
    ((Signed.touched M.branch M.disjoint A).trans_lt (by simpa using cost.trans_lt large))
  exact ⟨A,Set.univ,⟨⟨fun _ ↦ .inr trivial,fun _ _ _ _ h ↦ (h trivial).elim⟩,
    Set.Subset.refl _,i,by_contra fun h ↦ hi.2 h⟩,by simpa using cost⟩

private theorem hubLocalization_aux_rhoJoin {A B S : Set U} {a b c : ℕ}
    (r : RhoLe M A a) (s : RhoLe M B b) (sub : S ⊆ A ∪ B) (cost : a+b ≤ c)
    (large : c < m) : RhoLe M S c :=
  hubLocalization_aux_rhoMono M ((enclosures G M).2.2.1 _ _ _ _ r s (cost.trans_lt large)) sub cost

private theorem hubLocalization_aux_testingOf (k d : ℕ) (positions : hubLocalization_aux_placement k d)
    (choices : ∀ L, hubLocalization_aux_controls d L) : hubLocalization_aux_testing k d := by
  obtain ⟨L,n,places⟩ := positions
  obtain ⟨D,N,size,control⟩ := choices L
  refine ⟨D,n+N+L+4*d+1,size,?_⟩
  intro E _ m W H M large std
  obtain ⟨C,I,ok,encl,near⟩ := control W H M (by omega) std
  let T := hubLocalization_aux_contractMap H C
  obtain ⟨U,S,desc,small,pairs,off,evens⟩ := hubLocalization_aux_dropHub H (T ∘ H.column) std.2.1
    (hubLocalization_aux_localValue H std.1 ok)
  let F := U.comp T
  have edge (u v) (adj : H.adjacency.Adj u v) : ∃ e, F (H.column e) = Cliques.pair u v := by
    obtain ⟨e,eq⟩ := hubLocalization_aux_readWires H std ok u v adj
    exact ⟨e,by unfold F T; rw [LinearMap.comp_apply,eq,pairs]⟩
  have rank := std.1.2.1
  have card : Fintype.card H.K₀ ≤ 2 ^ d := by
    rw [Module.card_eq_pow_finrank (K := 𝔽₂),ZMod.card]
    exact Nat.pow_le_pow_right (by decide) rank
  obtain ⟨t,θ,big,trees,detect⟩ := places M (fun z : H.K₀ ↦ F z.val) (by omega) std.2.2.1 card
  obtain ⟨q,clique⟩ := hubLocalization_aux_trees trees (F ∘ H.column) edge
  let R := (Relations.collapse θ).comp F
  have lift : hubLocalization_aux_descends H.column R :=
    hubLocalization_aux_chain _ F _ (hubLocalization_aux_chain _ T _ (hubLocalization_aux_reduction H std ok) desc) q
  refine ⟨Fin t,inferInstance,R,I,?_,by rw [Fintype.card_fin]; omega,
    hubLocalization_aux_testLayers H std R lift clique (by rw [Fintype.card_fin]; omega),encl,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hubLocalization_aux_collapseEven _ _ (evens _ (hubLocalization_aux_post H.column T _ (std.2.2.2.1 hz)))
  intro z hz few
  apply near z hz
  have cost := small.trans (Nat.mul_le_mul_left 4 std.1.1)
  refine hubLocalization_aux_rhoJoin M (detect ⟨z,hz⟩ (few.trans (Nat.mul_le_mul_left 2 rank)))
    (hubLocalization_aux_rhoSize M cost (by omega)) ?_ le_rfl (by omega)
  intro i hi
  by_cases h : i ∈ S
  · exact .inr h
  exact .inl fun e ↦ hi ((off _ i h).symm.trans e)

end

section

variable {U J : Type} [Fintype U] [Fintype J]

-- Count conflicting choices by recording the two requests and the position
-- of the second location in the affected set of the first request.
private theorem hubLocalization_aux_thin {n : ℕ} (big : Fintype.card J * Fintype.card J * 4 < n)
    (v : J × Fin n → U) (inj : Injective v) (A : J × Fin n → Set U)
    (small : ∀ i, (A i).ncard ≤ 4) :
    ∃ f : J → Fin n, ∀ i j, i ≠ j → v (j,f j) ∉ A (i,f i) := by
  let F := J → Fin n
  let _ : NeZero n := ⟨by omega⟩
  let slot (x) : A x ↪ Fin 4 := (Embedding.nonempty_of_card_le
    (show Fintype.card (A x) ≤ Fintype.card (Fin 4) by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact small x)).some
  by_contra! bad
  choose i j ne hit using bad
  let k (f : F) := slot (i f,f (i f)) ⟨v (j f,f (j f)),hit f⟩
  let code (x : F × Fin n) := (((i x.1,j x.1),k x.1),update x.1 (j x.1) x.2)
  have one : Injective code := by
    rintro ⟨f,a⟩ ⟨g,b⟩ eq
    have h : (((i f,j f),k f),update f (j f) a) =
        (((i g,j g),k g),update g (j g) b) := eq
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨⟨hi,hj⟩,hk⟩,hu⟩ := h
    have same (x) (hx : x ≠ j g) : f x = g x := by
      rw [hj] at hu
      simpa [hx] using congrFun hu x
    have si : (i f,f (i f)) = (i g,g (i g)) := by rw [hi,same _ (ne g)]
    have decode (u w : J × Fin n) (e : u = w) (x : A u) (y : A w)
        (h : slot u x = slot w y) : x.val = y.val := by
      subst w
      exact congrArg Subtype.val ((slot u).injective h)
    have last : (j f,f (j f)) = (j g,g (j g)) :=
      inj (decode _ _ si ⟨_,hit f⟩ ⟨_,hit g⟩ hk)
    rw [hj] at hu last
    refine Prod.ext (funext fun x ↦ ?_) ?_
    · by_cases h : x = j g
      · subst x; exact congrArg Prod.snd last
      exact same x h
    simpa using congrFun hu (j g)
  have h := Fintype.card_le_of_injective code one
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  rw [Nat.mul_comm (Fintype.card F)] at h
  exact (Nat.mul_lt_mul_of_pos_right big (Fintype.card_pos (α := F))).not_ge h

end

section

open GraphicFrames

variable {U J : Type} [Fintype U] [Fintype J] {G : SimpleGraph U} {m : ℕ} (M : CliqueModel G m)

private theorem hubLocalization_aux_rhoMany (X : J → Set U) {a : ℕ} (small : ∀ j, RhoLe M (X j) a)
    (large : Fintype.card J * a < m) : RhoLe M (⋃ j, X j) (Fintype.card J * a) := by
  have step (S : Set J) : RhoLe M (⋃ j ∈ S, X j) (S.ncard * a) := by
    induction S, S.toFinite using Set.Finite.induction_on with
    | empty =>
      simp only [Set.biUnion_empty,Set.ncard_empty,zero_mul]
      exact hubLocalization_aux_rhoSize M (by simp) (by omega)
    | @insert j S out _ ih =>
      have le : (insert j S).ncard ≤ Fintype.card J :=
        (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by
          rw [Set.ncard_univ,Nat.card_eq_fintype_card])
      refine hubLocalization_aux_rhoJoin M (small j) ih ?_ ?_ ((Nat.mul_le_mul_right _ le).trans_lt large)
      · simp
      rw [Set.ncard_insert_of_notMem out,Nat.add_mul,one_mul,Nat.add_comm]
  simpa [Set.ncard_univ,Nat.card_eq_fintype_card] using step Set.univ

private theorem hubLocalization_aux_subFree {S T : Set U} (h : Free M T) (sub : S ⊆ T) (big : T.ncard < m) :
    Free M S := by
  have le := Set.ncard_le_ncard sub
  refine ⟨hubLocalization_aux_rhoSize M le_rfl (le.trans_lt big),?_⟩
  intro I B enc
  by_contra! lt
  have sum := Set.ncard_sdiff_add_ncard_of_subset sub
  have r : RhoLe M T ((I ∩ B).ncard + (T \ S).ncard) :=
    hubLocalization_aux_rhoJoin M ⟨I,B,enc,le_rfl⟩ (hubLocalization_aux_rhoSize M le_rfl (by omega))
      (fun x hx ↦ by by_cases h : x ∈ S; exact .inl h; exact .inr ⟨hx,h⟩) le_rfl (by omega)
  obtain ⟨I',B',e,cost⟩ := r
  have := h.2 _ _ e
  omega

private theorem hubLocalization_aux_freeRequests (X : J → Set U) {n : ℕ} (size : Fintype.card J ≤ n)
    (room : 2*n+1 < m) (high : ∀ j, ¬ RhoLe M (X j) n) :
    ∃ v : J → U, Injective v ∧ Free M (Set.range v) ∧ ∀ j, v j ∈ X j := by
  have step (S : Set J) : ∃ v : J → U, Set.InjOn v S ∧ Free M (v '' S) ∧ ∀ j ∈ S, v j ∈ X j := by
    induction S, S.toFinite using Set.Finite.induction_on with
    | empty =>
      obtain ⟨u,_⟩ := Set.nonempty_coe_sort.mp (M.connected ⟨0,by omega⟩).nonempty
      refine ⟨fun _ ↦ u,Set.injOn_empty _,?_,by simp⟩
      rw [Set.image_empty,GraphicFrames.Free,Set.ncard_empty]
      exact ⟨hubLocalization_aux_rhoSize M (by simp) (by omega),fun _ _ _ ↦ Nat.zero_le _⟩
    | @insert j S out _ ih =>
      obtain ⟨v,inj,free,mem⟩ := ih
      have bound : (v '' S).ncard ≤ n := le_trans Set.ncard_image_le
        ((Set.ncard_le_ncard (Set.subset_univ _)).trans (by
          rw [Set.ncard_univ,Nat.card_eq_fintype_card]; exact size))
      obtain ⟨I,B,opt⟩ := (enclosures _ M).2.2.2.1 _ _ free.1 (by omega)
      have ex : ¬ X j ⊆ I := by
        intro h
        obtain ⟨L,R,enc,small⟩ := free.1
        exact high j ⟨I,B,⟨opt.1.1.1,h,opt.1.1.2.2⟩,
          (opt.1.2 _ _ enc).trans (small.trans bound)⟩
      obtain ⟨x,hx,no⟩ := Set.not_subset.mp ex
      have avoid (i) (hi : i ∈ S) : v i ≠ x :=
        fun h ↦ no (opt.1.1.2.1 ⟨i,hi,h⟩)
      have stay (i) (hi : i ∈ S) : update v j x i = v i :=
        update_of_ne (fun e : i = j ↦ out (e ▸ hi)) _ _
      refine ⟨update v j x,?_,?_,?_⟩
      · rintro i (rfl|hi) k (rfl|hk) h
        · rfl
        · rw [update_self,stay _ hk] at h
          exact (avoid _ hk h.symm).elim
        · rw [update_self,stay _ hi] at h
          exact (avoid _ hi h).elim
        rw [stay _ hi,stay _ hk] at h
        exact inj hi hk h
      · rw [Set.image_insert_eq,update_self,Set.EqOn.image_eq (show Set.EqOn (update v j x) v S from
          fun _ hi ↦ stay _ hi)]
        exact (enclosures _ M).2.2.2.2 _ _ _ _ free (by omega) opt no
      rintro i (rfl|hi)
      · rwa [update_self]
      rw [stay _ hi]
      exact mem _ hi
  obtain ⟨v,inj,free,mem⟩ := step Set.univ
  rw [Set.image_univ] at free
  exact ⟨v,Set.injOn_univ.mp inj,free,fun j ↦ mem j trivial⟩

end

section

open GraphicFrames Shared.Terminal

variable {E : Type} [Fintype E] (H : Hub E)

private def hubLocalization_aux_liveSites (z : hubLocalization_aux_ambient H) :=
  {v | ∃ j, z.2 j ≠ 0 ∧ v ∈ hubLocalization_aux_site H j}

private def hubLocalization_aux_liveArea (z : hubLocalization_aux_ambient H) :=
  {v | ∃ j, z.2 j ≠ 0 ∧ v ∈ hubLocalization_aux_area H j}

omit [Fintype E] in
private theorem hubLocalization_aux_siteSub (j) : hubLocalization_aux_site H j ⊆ hubLocalization_aux_area H j := by
  unfold hubLocalization_aux_site
  split <;> [exact Set.subset_union_right; exact Set.subset_union_left]

private theorem hubLocalization_aux_areaOrder {V : BinarySpace E} {d : ℕ} (std : hubLocalization_aux_standard H V d)
    {m n : ℕ} (M : CliqueModel H.adjacency m) (z) (small : RhoLe M (hubLocalization_aux_liveSites H z) n)
    (large : 4*n < m) : RhoLe M (hubLocalization_aux_liveArea H z) (4*n) := by
  obtain ⟨I,B,enc,cost⟩ := small
  let S := largeCliquesForceGraphicFrame_aux_stars H (I ∩ B)
  let L (a : S) : Set (hubLocalization_aux_nodes H) := Sum.inl '' H.T a.val.val
  have card : Fintype.card S ≤ n := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard_of_injOn Sum.inr (show Set.MapsTo Sum.inr S (I ∩ B) from
      fun _ h ↦ h) Sum.inr_injective.injOn).trans cost
  have leaves : (⋃ a, L a).ncard ≤ 3*n := by
    refine (Set.ncard_iUnion_le_of_fintype L).trans ?_
    calc
      _ ≤ ∑ _ : S, 3 := Finset.sum_le_sum fun a _ ↦
        (Set.ncard_image_le (H.T a.val.val).toFinite).trans_eq a.val.property
      _ = 3*Fintype.card S := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 3 card
  have inside : RhoLe M I n := ⟨I,B,⟨enc.1,Set.Subset.refl _,enc.2.2⟩,cost⟩
  refine hubLocalization_aux_rhoJoin M inside (hubLocalization_aux_rhoSize M leaves (by omega)) ?_ (by omega) large
  rintro v ⟨j,nz,h⟩
  by_cases star : ∃ b : hubLocalization_aux_starType H, H.group j = some b.val
  · obtain ⟨b,tag⟩ := star
    have center : Sum.inr b ∈ I := enc.2.1 ⟨j,nz,by
      rw [hubLocalization_aux_site,ite_eq_left (show ∃ a : hubLocalization_aux_starType H, H.group j = some a.val from ⟨b,tag⟩)]
      exact ⟨b,tag,rfl⟩⟩
    rcases h with ⟨u,hu,rfl⟩|⟨a,ha,rfl⟩
    · rw [hubLocalization_aux_siteEq H std tag] at hu
      by_cases hb : Sum.inr b ∈ B
      · exact .inr (Set.mem_iUnion.mpr ⟨⟨b,center,hb⟩,u,hu,rfl⟩)
      exact .inl (enc.1.2 ⟨Sum.inr_ne_inl,.inl hu⟩ center hb)
    have eq : a = b := Subtype.ext (Option.some.inj (ha.symm.trans tag))
    exact .inl (eq.symm ▸ center)
  rcases h with h|⟨b,hb,_⟩
  · exact .inl (enc.2.1 ⟨j,nz,by rwa [hubLocalization_aux_site,ite_eq_right star]⟩)
  exact (star ⟨b,hb⟩).elim

private theorem hubLocalization_aux_flagSub {V : BinarySpace E} {d : ℕ} (std : hubLocalization_aux_standard H V d)
    {C : ∀ _ : H.C, hubLocalization_aux_correction H} (ok : ∀ j, hubLocalization_aux_ok H j (C j))
    (z) (hz : z ∈ H.K₀) :
    hubLocalization_aux_flag H z ⊆ hubLocalization_aux_liveArea H z ∪ support (hubLocalization_aux_contractMap H C z).1 := by
  rintro v (⟨u,hu,rfl⟩|⟨j,b,h,nz,w⟩)
  · by_cases live : Sum.inl u ∈ hubLocalization_aux_liveArea H z
    · exact .inl live
    right
    rw [mem_support,hubLocalization_aux_formula,Prod.fst_sub,Prod.fst_sum,Pi.sub_apply,Finset.sum_apply,
      Finset.sum_eq_zero,sub_zero]
    · exact hu
    intro j _
    by_contra h
    have mem := hubLocalization_aux_insidePart H std.1 z (std.2.2.2.1 hz) j
    have ne : z.2 j ≠ 0 := fun e ↦ h (by rw [(hubLocalization_aux_isolated H _ _).mpr e,map_zero]; rfl)
    exact live ⟨j,ne,((ok j).1 _ mem).1 h⟩
  left
  rw [← hubLocalization_aux_siteEq H std h] at w
  exact ⟨j,nz,.inl w⟩

end

section

open GraphicFrames Shared.Terminal

variable {E J : Type} [Fintype E] [Fintype J] (H : Hub E)

omit [Fintype J] in
private theorem hubLocalization_aux_applyRequests {V : BinarySpace E} {d : ℕ} (std : hubLocalization_aux_standard H V d)
    (z : J → H.K₀) (j : J → H.C) (v : J → hubLocalization_aux_nodes H)
    (active : ∀ i, (z i).val.2 (j i) ≠ 0) (site : ∀ i, v i ∈ hubLocalization_aux_site H (j i))
    (clear : ∀ i l, i ≠ l → v l ∉ hubLocalization_aux_area H (j i)) :
    ∃ C : ∀ _ : H.C, hubLocalization_aux_correction H, (∀ j, hubLocalization_aux_ok H j (C j)) ∧
      ∀ i, v i ∈ support (hubLocalization_aux_contractMap H C (z i).val).1 := by
  choose D ok using hubLocalization_aux_initialC H std
  have inj : Injective j := by
    intro i l e
    exact by_contra fun ne ↦ clear i l ne (e.symm ▸ hubLocalization_aux_siteSub H _ (site l))
  let y (i : J) (a : H.C) := hubLocalization_aux_isolate H a (z i).val.2
  have mem (i a) : y i a ∈ hubLocalization_aux_part H a :=
    hubLocalization_aux_insidePart H std.1 _ (std.2.2.2.1 (z i).property) a
  let t i := (D (j i) (y i (j i))).1 (v i) + (hubLocalization_aux_contractMap H D (z i).val).1 (v i) - 1
  have odd (i b) (eq : v i = Sum.inr b) : t i = 1 := by
    have hit := hubLocalization_aux_siteSub H _ (site i)
    rw [eq] at hit
    rcases hit with ⟨_,_,e⟩|⟨a,tag,e⟩
    · exact (Sum.inl_ne_inr e).elim
    obtain rfl := Sum.inr.inj e
    unfold t y
    rw [eq,hubLocalization_aux_centerAt H std ok _ (std.2.2.2.1 (z i).property) _ a tag,zero_sub,add_neg_cancel]
    decide
  choose c good setBit using fun i ↦ hubLocalization_aux_force H std (j i) (y i (j i)) (mem i _)
    (mt (hubLocalization_aux_isolated H _ _).mp (active i)) (v i) (site i) (t i) (odd i)
  let C := Function.extend j c D
  have same (i) : C (j i) = c i := inj.extend_apply c D i
  have rest (a) (ha : ¬∃ i, j i = a) : C a = D a := Function.extend_apply' _ _ _ ha
  have valid (a) : hubLocalization_aux_ok H a (C a) := by
    by_cases h : ∃ i, j i = a
    · obtain ⟨i,rfl⟩ := h
      rw [same]
      exact good i
    rw [rest _ h]
    exact ok a
  refine ⟨C,valid,?_⟩
  intro i
  have off (a) (_ : a ∈ Finset.univ) (ne : a ≠ j i) :
      (C a (y i a)).1 (v i) - (D a (y i a)).1 (v i) = 0 := by
    by_cases h : ∃ l, j l = a
    · obtain ⟨l,rfl⟩ := h
      have out := clear l i (fun e ↦ ne (congrArg j e))
      exact sub_eq_zero.mpr ((notMem_support.mp (fun h ↦ out (((valid _).1 _ (mem i _)).1 h))).trans
        (notMem_support.mp (fun h ↦ out (((ok _).1 _ (mem i _)).1 h))).symm)
    rw [rest _ h,sub_self]
  have diff := Finset.sum_eq_single_of_mem (j i) (Finset.mem_univ _) off
  rw [Finset.sum_sub_distrib,same,setBit] at diff
  have eq : (hubLocalization_aux_contractMap H C (z i).val).1 (v i) = 1 := by
    unfold t at diff
    simp only [hubLocalization_aux_formula,Prod.fst_sub,Prod.fst_sum,Pi.sub_apply,Finset.sum_apply,y] at diff ⊢
    linear_combination -diff
  exact mem_support.mpr (eq.trans_ne one_ne_zero)

private def hubLocalization_aux_batch (n : ℕ) := n*n*4+1

private theorem hubLocalization_aux_chargeFree {V : BinarySpace E} {d : ℕ} (std : hubLocalization_aux_standard H V d)
    {m n : ℕ} (M : CliqueModel H.adjacency m) (z : J → H.K₀)
    (size : Fintype.card J ≤ n) (large : 2*(n * hubLocalization_aux_batch n)+1 < m)
    (high : ∀ i, ¬ RhoLe M (hubLocalization_aux_liveSites H (z i).val) (n * hubLocalization_aux_batch n)) :
    ∃ (C : ∀ _ : H.C, hubLocalization_aux_correction H) (v : J → hubLocalization_aux_nodes H),
      (∀ j, hubLocalization_aux_ok H j (C j)) ∧ Injective v ∧ Free M (Set.range v) ∧
      ∀ i, v i ∈ support (hubLocalization_aux_contractMap H C (z i).val).1 := by
  let X (i : J × Fin (hubLocalization_aux_batch n)) := hubLocalization_aux_liveSites H (z i.1).val
  have card : Fintype.card (J × Fin (hubLocalization_aux_batch n)) ≤ n * hubLocalization_aux_batch n := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ size
  obtain ⟨w,inj,free,hit⟩ := hubLocalization_aux_freeRequests M X card large (fun i ↦ high i.1)
  choose j act site using fun i ↦ (show ∃ a, (z i.1).val.2 a ≠ 0 ∧ w i ∈ hubLocalization_aux_site H a from hit i)
  have many : Fintype.card J * Fintype.card J * 4 < hubLocalization_aux_batch n :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_right 4 (Nat.mul_le_mul size size))
  obtain ⟨f,clear⟩ := hubLocalization_aux_thin many w inj (fun i ↦ hubLocalization_aux_area H (j i))
    (fun _ ↦ hubLocalization_aux_areaSize H std.2.1 _)
  let r (i) := (i,f i)
  obtain ⟨C,ok,live⟩ := hubLocalization_aux_applyRequests H std z (j ∘ r) (w ∘ r) (fun i ↦ act (r i))
    (fun i ↦ site (r i)) clear
  refine ⟨C,w ∘ r,ok,inj.comp (fun i l e ↦ congrArg Prod.fst e),
    hubLocalization_aux_subFree M free (Set.range_comp_subset_range _ _) ?_,live⟩
  rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
  omega

end

section

open GraphicFrames

private theorem hubLocalization_aux_hiddenCard {E : Type} (H : Hub E) {V : BinarySpace E} {d : ℕ}
    (pres : H.Presentation V d) : Fintype.card H.K₀ ≤ 2 ^ d := by
  rw [Module.card_eq_pow_finrank (K := 𝔽₂),ZMod.card]
  exact Nat.pow_le_pow_right (by decide) pres.2.1

private theorem hubLocalization_aux_controlAll (d L : ℕ) : hubLocalization_aux_controls d L := by
  let a := L + 4*d
  let n := 2^d * (a+1)
  let b := n * hubLocalization_aux_batch n
  let c := 4*b + a
  refine ⟨d + 2^d*c,2^d*c + 4*b + a + 2,by omega,?_⟩
  intro E _ m W H M large std
  let Z := {z : H.K₀ | ¬ RhoLe M (hubLocalization_aux_liveSites H z.val) b}
  let J := Z × Fin (a+1)
  have card : Fintype.card J ≤ n := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le (fun z ↦ z ∈ Z)).trans (hubLocalization_aux_hiddenCard H std.1))
  have room : 2*b+1 < m := by omega
  obtain ⟨C,v,ok,inj,free,hit⟩ := hubLocalization_aux_chargeFree H std M (fun i : J ↦ i.1.val) card room
    (fun i ↦ i.1.property)
  let Y := {z : H.K₀ | RhoLe M (support (hubLocalization_aux_contractMap H C z.val).1) a}
  have live (z : Y) : RhoLe M (hubLocalization_aux_liveSites H z.val.val) b := by
    by_contra h
    let i (l : Fin (a+1)) : J := (⟨z.val,h⟩,l)
    have one : Injective (v ∘ i) := inj.comp fun _ _ eq ↦ congrArg Prod.snd eq
    have r := hubLocalization_aux_subFree M free (Set.range_comp_subset_range i v) (by
      rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
      have le : n ≤ b := Nat.le_mul_of_pos_right n (Nat.succ_pos _)
      omega)
    obtain ⟨I,B,⟨cut,sub,miss⟩,cost⟩ := z.property
    have le := r.2 I B ⟨cut,by rintro _ ⟨l,rfl⟩; exact sub (hit (i l)),miss⟩
    rw [Set.ncard_range_of_injective one,Nat.card_fin] at le
    omega
  have flag (z : Y) : RhoLe M (hubLocalization_aux_flag H z.val.val) c :=
    hubLocalization_aux_rhoJoin M (hubLocalization_aux_areaOrder H std M _ (live z) (by omega)) z.property
      (hubLocalization_aux_flagSub H std ok _ z.val.property) le_rfl (by unfold c; omega)
  have le : Fintype.card Y * c ≤ 2^d*c := Nat.mul_le_mul_right c ((Fintype.card_subtype_le (fun z ↦ z ∈ Y)).trans
    (hubLocalization_aux_hiddenCard H std.1))
  obtain ⟨I,B,⟨cut,sub,j,miss⟩,cost⟩ :=
    hubLocalization_aux_rhoMany M _ flag (le.trans_lt (by omega))
  exact ⟨C,I,ok,⟨B,(largeCliquesForceGraphicFrame_aux_cutIff _ _ _).mp cut,by omega,j,miss.symm⟩,
    fun z hz small ↦ (Set.subset_iUnion (fun y : Y ↦ hubLocalization_aux_flag H y.val.val)
      ⟨⟨z,hz⟩,small⟩).trans sub⟩

end

section

open Shared.Signed DirectedPaths

variable {U : Type} {G : SimpleGraph U}

private abbrev hubLocalization_aux_joined (G : SimpleGraph U) := Signed.Joined (geelenGerards_aux_plain G)

private abbrev hubLocalization_aux_conn (G : SimpleGraph U) := Signed.Connected (geelenGerards_aux_plain G)

private theorem hubLocalization_aux_attach {S : Set U} (conn : hubLocalization_aux_conn G S) {v u : U}
    (hu : u ∈ S) (adj : G.Adj u v) : hubLocalization_aux_conn G (insert v S) := by
  have all (w) (hw : w ∈ insert v S) : hubLocalization_aux_joined G (insert v S) w v := by
    rcases hw with rfl|h
    · exact Signed.Joined.refl (Set.mem_insert ..)
    exact ((conn w h u hu).mono (Set.subset_insert ..)).extend (b := 0) adj (Set.mem_insert ..)
  exact fun x hx y hy ↦ (all x hx).trans (all y hy).symm

private theorem hubLocalization_aux_propagate {S : Set U} (conn : hubLocalization_aux_conn G S) {r : U}
    (root : r ∈ S) (P : U → Prop) (atRoot : P r)
    (next : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → P u → P v) :
    ∀ u ∈ S, P u := by
  have go (u) (path : Reaches (geelenGerards_aux_plain G) S r u) : u ∈ S ∧ P u := by
    induction path with
    | refl => exact ⟨root,atRoot⟩
    | tail _ e ih => exact ⟨e.2,next _ ih.1 _ e.2 e.1.choose_spec ih.2⟩
  exact fun u hu ↦ (go u (conn r root u hu).reaches).2

private def hubLocalization_aux_arm (G : SimpleGraph U) (D : Set U) (r w : U) (A : Set U) :=
  A ⊆ D \ {r} ∧ hubLocalization_aux_conn G (insert w A) ∧ ∃ u ∈ insert w A, G.Adj r u

private def hubLocalization_aux_step (G : SimpleGraph U) (D P : Set U) (r u : U) : U ⊕ Bool → Prop
  | .inl v => v ∈ D \ {r} ∧ G.Adj u v
  | .inr b => ∃ w ∉ D, G.Adj u w ∧ (w ∈ P ↔ b = true)

private def hubLocalization_aux_network (G : SimpleGraph U) (D P : Set U) (r : U) : Digraph (U ⊕ Bool) where
  Adj x y := match x with
    | .inl u => hubLocalization_aux_step G D P r u y
    | .inr _ => False

-- Prepend an edge to a walk avoiding a prescribed deletion.
private theorem hubLocalization_aux_prepend {V : Type} {N : Digraph V} {X : Finset V} {u v w : V}
    (a : N.Adj u v) (out : u ∉ X) (path : WalkAvoiding N v w X) :
    WalkAvoiding N u w X := by
  obtain ⟨p,rfl,rfl,free⟩ := path
  refine ⟨⟨u :: p.verts,by simp,List.IsChain.cons_of_ne_nil p.nonempty p.chain a⟩,rfl,?_,?_⟩
  · exact List.getLast_cons p.nonempty
  intro i hi
  rcases List.mem_cons.mp hi with rfl|h
  · exact out
  exact free _ h

private theorem hubLocalization_aux_follow {D P : Set U} {r : U} {b : Bool}
    (W : DirWalk (hubLocalization_aux_network G D P r)) (beginning : hubLocalization_aux_step G D P r r W.start)
    (ends : W.finish = .inr b) :
    ∃ w ∉ D, (w ∈ P ↔ b = true) ∧ ∃ A, hubLocalization_aux_arm G D r w A ∧ ∀ u ∈ A, Sum.inl u ∈ W.verts := by
  have go (l : List (U ⊕ Bool)) (ne : l ≠ []) (chain : l.IsChain (hubLocalization_aux_network G D P r).Adj)
      (last : l.getLast ne = .inr b) (x : U) (first : hubLocalization_aux_step G D P r x (l.head ne)) :
      ∃ w ∉ D, (w ∈ P ↔ b = true) ∧ ∃ A, A ⊆ D \ {r} ∧ hubLocalization_aux_conn G (insert w A) ∧
        (∃ u ∈ insert w A, G.Adj x u) ∧ ∀ u ∈ A, Sum.inl u ∈ l := by
    induction l generalizing x with
    | nil => contradiction
    | cons a l ih =>
      by_cases h : l = []
      · subst l
        change a = .inr b at last
        subst a
        obtain ⟨w,hw,e,p⟩ := first
        refine ⟨w,hw,p,∅,Set.empty_subset _,?_,⟨w,.inl rfl,e⟩,by simp⟩
        rw [show insert w (∅ : Set U) = {w} by ext; simp]
        rintro u rfl v rfl
        exact Signed.Joined.refl rfl
      have tail := (List.isChain_cons.mp chain).2
      have adj : (hubLocalization_aux_network G D P r).Adj a (l.head h) :=
        (List.isChain_cons.mp chain).1 _ (List.head?_eq_some_head h)
      cases a with
      | inr a => exact False.elim adj
      | inl u =>
        obtain ⟨hu,e⟩ := first
        obtain ⟨w,hw,p,A,sub,conn,⟨v,hv,uv⟩,inc⟩ := ih h tail
          ((List.getLast_cons h).symm.trans last) u adj
        refine ⟨w,hw,p,insert u A,Set.insert_subset hu sub,?_,⟨u,.inr (.inl rfl),e⟩,?_⟩
        · rw [Set.insert_comm]
          exact hubLocalization_aux_attach conn hv uv.symm
        rintro z (rfl|hz)
        · simp
        exact List.mem_cons_of_mem _ (inc _ hz)
  obtain ⟨w,hw,p,A,sub,conn,edge,inc⟩ := go _ W.nonempty W.chain ends r beginning
  exact ⟨w,hw,p,A,⟨sub,conn,edge⟩,inc⟩

end

section

open Shared.Signed DirectedPaths

variable {U : Type} [Fintype U] {G : SimpleGraph U}

-- Appendix C.7, territories. Deleting one interior vertex still permits
-- an exit by two-connectivity. Deleting a target leaves the other accessible.
private theorem hubLocalization_aux_twoExits (whole : TwoConnected G Set.univ)
    (D P : Set U) (r : U) (root : r ∈ D) (conn : hubLocalization_aux_conn G D)
    (toP : Adjacent G D P) (off : Disjoint D P) (other : Adjacent G D (D ∪ P)ᶜ) :
    ∃ w ∈ P, ∃ y ∉ D ∪ P, ∃ A B,
      hubLocalization_aux_arm G D r w A ∧ hubLocalization_aux_arm G D r y B ∧ Disjoint A B := by
  let N := hubLocalization_aux_network G D P r
  let S := {x | hubLocalization_aux_step G D P r r x}.toFinset
  let T : Finset (U ⊕ Bool) := {.inr true,.inr false}
  have paths : ∃ L : Linkage N 2, L.starts ⊆ S ∧ L.ends ⊆ T := by
    apply (setMenger N S T 2).mpr
    intro X few
    have uniq {u v} (hu : u ∈ X) (hv : v ∈ X) := Finset.card_le_one.mp (show X.card ≤ 1 by omega) u hu v hv
    let can (u) := ∃ s, hubLocalization_aux_step G D P r u s ∧ ∃ t ∈ T, WalkAvoiding N s t X
    suffices can r by
      obtain ⟨s,hs,rest⟩ := this
      exact ⟨s,Set.mem_toFinset.mpr hs,rest⟩
    by_contra fail
    have step (u v) (hv : v ∈ D) (e : G.Adj u v) (no : ¬can u) :
        Sum.inl v ∉ X → ¬can v := by
      intro out
      by_cases eq : v = r
      · rwa [eq]
      rintro ⟨s,hs,t,ht,p⟩
      exact no ⟨.inl v,⟨⟨hv,eq⟩,e⟩,t,ht,hubLocalization_aux_prepend hs out p⟩
    have forbid (u w : U) (no : ¬can u) (e : G.Adj u w) (out : w ∉ D)
        (b : Bool) (p : w ∈ P ↔ b = true) : Sum.inr b ∈ X := by
      by_contra h
      exact no ⟨.inr b,⟨w,out,e,p⟩,.inr b,by cases b <;> simp [T],
        ⟨[.inr b],by simp,.singleton _⟩,rfl,rfl,by simpa [DirWalk.Avoids]⟩
    obtain ⟨a,ha,x,hx,ax⟩ := toP
    have nx := Set.disjoint_right.mp off hx
    by_cases cut : ∃ v ∈ D, Sum.inl v ∈ X
    · obtain ⟨v,hv,mem⟩ := cut
      by_cases eq : v = r
      · have reach := hubLocalization_aux_propagate conn root (fun u ↦ ¬can u) fail (by
          intro u _ w hw e no
          by_cases h : w = r
          · rwa [h]
          exact step u w hw e no (fun he ↦ h ((Sum.inl.inj (uniq he mem)).trans eq)))
        exact Sum.inl_ne_inr (uniq mem (forbid a x (reach a ha) ax nx true (by simp [hx])))
      have live := (geelenGerards_aux_conn G).mp (whole.2.2 v trivial)
      have reach := hubLocalization_aux_propagate live.2 (show r ∈ Set.univ \ {v} from ⟨trivial,Ne.symm eq⟩)
        (fun u ↦ u ∈ D ∧ ¬can u) ⟨root,fail⟩ (by
          intro u _ w hw e h
          by_cases inside : w ∈ D
          · exact ⟨inside,step u w inside e h.2 (fun he ↦ hw.2 (Sum.inl.inj (uniq he mem)))⟩
          exact (Sum.inl_ne_inr (uniq mem (forbid u w h.2 e inside (decide (w ∈ P)) (by simp)))).elim)
      exact nx (reach x ⟨trivial,fun h ↦ nx ((show x = v from h).symm ▸ hv)⟩).1
    have reach := hubLocalization_aux_propagate conn root (fun u ↦ ¬can u) fail
      (fun u _ w hw e no ↦ step u w hw e no (fun he ↦ cut ⟨w,hw,he⟩))
    obtain ⟨c,hc,y,hy,cy⟩ := other
    have h₁ := forbid a x (reach a ha) ax nx true (by simp [hx])
    have h₂ := forbid c y (reach c hc) cy (fun h ↦ hy (.inl h)) false
      (by simp [show y ∉ P from fun h ↦ hy (.inr h)])
    exact (by decide : true ≠ false) (Sum.inr.inj (uniq h₁ h₂))
  obtain ⟨L,start,fin⟩ := paths
  have eq : L.ends = T := Finset.eq_of_subset_of_card_le fin (by simp [T])
  have follow (i : Fin 2) (b) (h : (L.paths i).finish = .inr b) :=
    hubLocalization_aux_follow (G := G) (D := D) (P := P) (r := r) (L.paths i).toDirWalk
      (Set.mem_toFinset.mp (start (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (show Sum.inr true ∈ L.ends by rw [eq]; simp [T])
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (show Sum.inr false ∈ L.ends by rw [eq]; simp [T])
  obtain ⟨x,_,hx,A,arm,sa⟩ := follow i true hi
  obtain ⟨y,out,hy,B,arm',sb⟩ := follow j false hj
  have ne : i ≠ j := by
    intro same
    subst j
    exact (by decide : true ≠ false) (Sum.inr.inj (hi.symm.trans hj))
  exact ⟨x,hx.mpr rfl,y,fun h ↦ (by decide : false ≠ true) (hy.mp (h.resolve_left out)),A,B,arm,arm',
    Set.disjoint_left.mpr fun u ha hb ↦ L.disjoint ne (sa u ha) (sb u hb)⟩

end

section

open Shared.Signed

variable {U I J : Type} [Fintype U] [Fintype I] {G : SimpleGraph U}

private def hubLocalization_aux_patch (G : SimpleGraph U) (X : I → Set U) :=
  (∀ i, (X i).Nonempty ∧ hubLocalization_aux_conn G (X i)) ∧
    ∀ i j u, u ∈ X i → u ∈ X j → i = j

private def hubLocalization_aux_covers (X : I → Set U) := {u | ∃ i, u ∈ X i}

private def hubLocalization_aux_complete (G : SimpleGraph U) (X : I → Set U) :=
  ∀ i j, i ≠ j → Adjacent G (X i) (X j)

omit [Fintype U] [Fintype I] in
private theorem hubLocalization_aux_linkedUnion {A B : Set U} (ha : hubLocalization_aux_conn G A) (hb : hubLocalization_aux_conn G B)
    (edge : Adjacent G A B) : hubLocalization_aux_conn G (A ∪ B) := by
  obtain ⟨a,ma,b,mb,e⟩ := edge
  have path (x) (hx : x ∈ A ∪ B) : hubLocalization_aux_joined G (A ∪ B) x b := by
    rcases hx with h|h
    · exact ((ha x h a ma).mono Set.subset_union_left).extend (b := 0) e (.inr mb)
    exact (hb x h b mb).mono Set.subset_union_right
  exact fun x hx y hy ↦ (path x hx).trans (path y hy).symm

omit [Fintype U] [Fintype I] in
private theorem hubLocalization_aux_growComplete {X Y : I → Set U} (h : hubLocalization_aux_complete G X) (inc : ∀ i, X i ⊆ Y i) :
    hubLocalization_aux_complete G Y := by
  intro i j ne
  obtain ⟨u,hu,v,hv,e⟩ := h i j ne
  exact ⟨u,inc _ hu,v,inc _ hv,e⟩

private def hubLocalization_aux_glue (X : I → Set U) (a : J → I) (Q : J → Set U) (i : I) :=
  X i ∪ {v | ∃ j, a j = i ∧ v ∈ Q j}

omit [Fintype U] [Fintype I] in
private theorem hubLocalization_aux_glued {X : I → Set U} (h : hubLocalization_aux_patch G X) (a : J → I) (Q : J → Set U)
    (sep : ∀ i j u, u ∈ Q i → u ∈ Q j → i = j)
    (out : ∀ j u, u ∈ Q j → u ∉ hubLocalization_aux_covers X)
    (conn : ∀ j, hubLocalization_aux_conn G (X (a j) ∪ Q j)) : hubLocalization_aux_patch G (hubLocalization_aux_glue X a Q) := by
  constructor
  · intro i
    obtain ⟨u,hu⟩ := (h.1 i).1
    have path (x) (hx : x ∈ hubLocalization_aux_glue X a Q i) : hubLocalization_aux_joined G (hubLocalization_aux_glue X a Q i) x u := by
      rcases hx with hx|⟨j,rfl,hx⟩
      · exact ((h.1 _).2 x hx u hu).mono Set.subset_union_left
      exact (conn j x (.inr hx) u (.inl hu)).mono (Set.union_subset_union_right _
        (fun _ hz ↦ ⟨j,rfl,hz⟩))
    exact ⟨⟨u,.inl hu⟩,fun x hx y hy ↦ (path _ hx).trans (path _ hy).symm⟩
  rintro i j u (hi|⟨k,rfl,hk⟩) (hj|⟨l,rfl,hl⟩)
  · exact h.2 _ _ u hi hj
  · exact (out l u hl ⟨_,hi⟩).elim
  · exact (out k u hk ⟨_,hj⟩).elim
  exact congrArg a (sep _ _ u hk hl)

-- Grow the connected sets until the remaining vertices can only see
-- one another or the prescribed roots.
private theorem hubLocalization_aux_grow {X : I → Set U} (h : hubLocalization_aux_patch G X) (R : Set U)
    (out : Disjoint R (hubLocalization_aux_covers X)) :
    ∃ Y, hubLocalization_aux_patch G Y ∧ (∀ i, X i ⊆ Y i) ∧ Disjoint R (hubLocalization_aux_covers Y) ∧
      ∀ u ∈ hubLocalization_aux_covers Y, ∀ v, G.Adj u v → v ∉ R → v ∈ hubLocalization_aux_covers Y := by
  let good := {Y : I → Set U | hubLocalization_aux_patch G Y ∧ (∀ i, X i ⊆ Y i) ∧ Disjoint R (hubLocalization_aux_covers Y)}
  obtain ⟨Y,⟨ok,sub,miss⟩,maximal⟩ := Set.exists_max_image good
    (fun Y ↦ (hubLocalization_aux_covers Y).ncard) good.toFinite ⟨X,h,fun _ ↦ Set.Subset.rfl,out⟩
  refine ⟨Y,ok,sub,miss,?_⟩
  rintro u ⟨i,hi⟩ v e off
  by_contra no
  let Z (j) := Y j ∪ {w | j = i ∧ w = v}
  have cover : hubLocalization_aux_covers Z = insert v (hubLocalization_aux_covers Y) := by
    ext w
    simp [hubLocalization_aux_covers,Z,exists_or,or_comm]
  have mem : Z ∈ good := by
    refine ⟨⟨?_,?_⟩,fun j ↦ (sub j).trans Set.subset_union_left,?_⟩
    · intro j
      refine ⟨(ok.1 j).1.mono Set.subset_union_left,?_⟩
      by_cases eq : j = i
      · subst j
        rw [show Z i = insert v (Y i) by ext; simp [Z]]
        exact hubLocalization_aux_attach (ok.1 i).2 hi e
      simpa [Z,eq] using (ok.1 j).2
    · rintro k l w (hk|⟨hk,hw⟩) (hl|⟨hl,hv⟩)
      · exact ok.2 _ _ _ hk hl
      · exact (no ⟨_,hv ▸ hk⟩).elim
      · exact (no ⟨_,hw ▸ hl⟩).elim
      exact hk.trans hl.symm
    rw [cover]
    exact Set.disjoint_insert_right.mpr ⟨off,miss⟩
  have le := maximal Z mem
  change (hubLocalization_aux_covers Z).ncard ≤ (hubLocalization_aux_covers Y).ncard at le
  rw [cover,Set.ncard_insert_of_notMem no] at le
  omega

end

section

open GraphicFrames

variable {U J : Type} [Fintype U] [Fintype J] {G : SimpleGraph U} {t : ℕ}

private structure hubLocalization_aux_Donors (G : SimpleGraph U) (r : J → U) (t : ℕ) where
  D : J → Set U
  P : Fin t → Set U
  donor : hubLocalization_aux_patch G D
  spare : hubLocalization_aux_patch G P
  complete : hubLocalization_aux_complete G P
  touch : ∀ i j, Adjacent G (P i) (D j)
  distinct : ∀ i j, Disjoint (D i) (P j)
  cover : ∀ u, u ∈ hubLocalization_aux_covers D ∨ u ∈ hubLocalization_aux_covers P
  root : ∀ i, r i ∈ D i

private theorem hubLocalization_aux_donors {m : ℕ} (M : CliqueModel G m)
    (whole : TwoConnected G Set.univ) (r : J → U) (inj : Injective r)
    (free : Free M (Set.range r)) (pos : 0 < Fintype.card J) (many : 0 < t)
    (large : 3 * Fintype.card J / 2 + t ≤ m) : Nonempty (hubLocalization_aux_Donors G r t) := by
  let S := Set.range r
  have card : S.ncard = Fintype.card J := by
    rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
  obtain ⟨Y,dis,conn,own,edge⟩ := rootedSetsWithAdjacentSpares _ t m pos many large G M S card
    (fun A B sep few sub i miss ↦ by
      have lo := free.2 A B ⟨(largeCliquesForceGraphicFrame_aux_cutIff _ _ _).mpr sep,sub,i,miss.symm⟩
      exact few.not_ge (card.ge.trans lo))
  have h : hubLocalization_aux_patch G Y := ⟨fun i ↦ (geelenGerards_aux_conn _).mp (conn i),
    fun i j _ a b ↦ by_contra fun e ↦ Set.disjoint_left.mp (dis e) a b⟩
  obtain ⟨Z,ok,inc,_,closed⟩ := hubLocalization_aux_grow h ∅ (by simp)
  let e : J ≃ S := Equiv.ofInjective r inj
  let D (j) := Z (.inl (e j))
  let P (i) := Z (.inr i)
  have adj (i j) (ne : j ≠ Sum.inr i) : Adjacent G (P i) (Z j) := by
    obtain ⟨u,hu,v,hv,a⟩ := (edge i).2 j ne
    exact ⟨u,inc _ hu,v,inc _ hv,a⟩
  refine ⟨D,P,⟨fun _ ↦ ok.1 _,fun i j u a b ↦ e.injective (Sum.inl.inj (ok.2 _ _ u a b))⟩,
    ⟨fun _ ↦ ok.1 _,fun i j u a b ↦ Sum.inr.inj (ok.2 _ _ u a b)⟩,
    fun i j ne ↦ adj _ _ (fun h ↦ ne (Sum.inr.inj h.symm)),fun i j ↦ adj _ _ Sum.inl_ne_inr,
    fun i j ↦ Set.disjoint_left.mpr (fun u a b ↦ Sum.inl_ne_inr (ok.2 _ _ u a b)),?_,?_⟩
  · obtain ⟨u,hu⟩ := (ok.1 (.inr ⟨0,many⟩)).1
    have all := hubLocalization_aux_propagate ((geelenGerards_aux_conn _).mp whole.2.1).2
      (show u ∈ Set.univ from trivial) (fun w ↦ w ∈ hubLocalization_aux_covers Z) ⟨_,hu⟩
      (fun _ _ _ _ a h ↦ closed _ h _ a (by simp))
    intro w
    obtain ⟨i|i,hi⟩ := all w trivial
    · obtain ⟨j,rfl⟩ := e.surjective i
      exact .inl ⟨j,hi⟩
    exact .inr ⟨i,hi⟩
  intro j
  have hit : (e j).val ∈ Y (.inl (e j)) ∩ S := by rw [own]; rfl
  exact inc _ hit.1

private def hubLocalization_aux_seeds (G : SimpleGraph U) (r : J → U) (s : J → Fin t) (X : Fin t → Set U) :=
  Injective r ∧ Injective s ∧ hubLocalization_aux_patch G X ∧ hubLocalization_aux_complete G X ∧ Disjoint (Set.range r) (hubLocalization_aux_covers X) ∧
    ∀ i, (∃ x ∈ X (s i), G.Adj (r i) x) ∧
      ∃ k ∉ Set.range s, ∃ x ∈ X k, G.Adj (r i) x

end

section

open Shared.Signed

variable {U J I : Type} [Fintype U] [Fintype J] {G : SimpleGraph U} {t : ℕ}
    {r : J → U} (Y : hubLocalization_aux_Donors G r t) (p : J → Fin t) (k : Fin t)

omit [Fintype U] [Fintype J] in
private theorem hubLocalization_aux_reserve (a : I → J) :
    ∃ X, hubLocalization_aux_patch G X ∧ (∀ i, Y.P i ⊆ X i) ∧
      (∀ j, j ∉ Set.range a → Y.D j ⊆ X k) ∧
      ∀ i u, u ∈ Y.D (a i) → u ∉ hubLocalization_aux_covers X := by
  let Q j := {u ∈ Y.D j | j ∉ Set.range a}
  let X := hubLocalization_aux_glue Y.P (fun _ ↦ k) Q
  refine ⟨X,hubLocalization_aux_glued Y.spare _ Q (fun i j u h h' ↦ Y.donor.2 _ _ u h.1 h'.1) ?_ ?_,
    fun _ ↦ Set.subset_union_left,fun j hj u hu ↦ .inr ⟨j,rfl,hu,hj⟩,?_⟩
  · rintro j u h ⟨l,h'⟩
    exact Set.disjoint_left.mp (Y.distinct _ _) h.1 h'
  · intro j
    by_cases h : j ∈ Set.range a
    · rw [show Q j = ∅ by ext; simp only [Q,Set.mem_ofPred_eq,h,not_true_eq_false,and_false,Set.notMem_empty],Set.union_empty]
      exact (Y.spare.1 _).2
    rw [show Q j = Y.D j by ext; simp only [Q,Set.mem_ofPred_eq,h,not_false_eq_true,and_true]]
    exact hubLocalization_aux_linkedUnion (Y.spare.1 _).2 (Y.donor.1 _).2 (Y.touch k j)
  rintro i u hu ⟨j,h|⟨l,_,hl,no⟩⟩
  · exact Set.disjoint_left.mp (Y.distinct _ _) hu h
  exact no ⟨i,Y.donor.2 _ _ u hu hl⟩

omit [Fintype U] [Fintype J] in
private theorem hubLocalization_aux_seeding (a : I → J) (ainj : Injective a) (pinj : Injective p)
    (reserved : k ∉ Set.range p)
    (w y : J → U) (A B : J → Set U)
    (primary : ∀ j, w j ∈ Y.P (p j)) (exit : ∀ j, y j ∉ Y.D j ∪ Y.P (p j))
    (first : ∀ j, hubLocalization_aux_arm G (Y.D j) (r j) (w j) (A j))
    (last : ∀ j, hubLocalization_aux_arm G (Y.D j) (r j) (y j) (B j)) (apart : ∀ j, Disjoint (A j) (B j))
    (avoid : ∀ i l, i ≠ l → y (a i) ∉ Y.D (a l) ∪ Y.P (p (a l))) :
    ∃ Z, hubLocalization_aux_seeds G (r ∘ a) (p ∘ a) Z := by
  obtain ⟨X,h,sub,park,clear⟩ := hubLocalization_aux_reserve Y k a
  have split (i l) : y (a i) ∉ Y.D (a l) ∪ Y.P (p (a l)) := by
    by_cases e : i = l
    · subst l; exact exit _
    exact avoid i l e
  have ex (i) : ∃ j ∉ Set.range (p ∘ a), y (a i) ∈ X j := by
    rcases Y.cover (y (a i)) with ⟨j,hj⟩|⟨j,hj⟩
    · refine ⟨k,fun h ↦ reserved (Set.range_comp_subset_range _ _ h),park _ ?_ hj⟩
      rintro ⟨l,rfl⟩
      exact split i l (.inl hj)
    refine ⟨j,?_,sub _ hj⟩
    rintro ⟨l,rfl⟩
    exact split i l (.inr hj)
  choose q out mem using ex
  let b : I ⊕ I → I := Sum.elim id id
  let f := Sum.elim (p ∘ a) q
  let Q := Sum.elim (A ∘ a) (B ∘ a)
  have inc (x : I ⊕ I) : Q x ⊆ Y.D (a (b x)) \ {r (a (b x))} := by
    cases x with
    | inl i => exact (first _).1
    | inr i => exact (last _).1
  have dis (x z : I ⊕ I) (u) (hx : u ∈ Q x) (hz : u ∈ Q z) : x = z := by
    have eq : b x = b z := ainj (Y.donor.2 _ _ u (inc _ hx).1 (inc _ hz).1)
    cases x <;> cases z <;> simp only [b,Sum.elim_inl,Sum.elim_inr,id_eq] at eq <;> subst_vars
    · rfl
    · exact (Set.disjoint_left.mp (apart _) hx hz).elim
    · exact (Set.disjoint_left.mp (apart _) hz hx).elim
    rfl
  have conn (x) : hubLocalization_aux_conn G (X (f x) ∪ Q x) := by
    cases x with
    | inl i =>
      have live := sub _ (primary (a i))
      have c := ((h.1 _).2).union (first (a i)).2.1 ⟨_,live,.inl rfl⟩
      rw [Set.union_insert,Set.insert_eq_of_mem (Set.mem_union_left _ live)] at c
      exact c
    | inr i =>
      have c := ((h.1 _).2).union (last (a i)).2.1 ⟨_,mem i,.inl rfl⟩
      rw [Set.union_insert,Set.insert_eq_of_mem (Set.mem_union_left _ (mem i))] at c
      exact c
  let Z := hubLocalization_aux_glue X f Q
  have part : hubLocalization_aux_patch G Z := hubLocalization_aux_glued h f Q dis (fun x _ hx ↦ clear _ _ (inc _ hx).1) conn
  have ri : Injective r := fun i j e ↦ Y.donor.2 _ _ _ (Y.root i) (e.symm ▸ Y.root j)
  refine ⟨Z,ri.comp ainj,pinj.comp ainj,part,
    hubLocalization_aux_growComplete Y.complete (fun _ ↦ (sub _).trans Set.subset_union_left),?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,hj|⟨x,_,hx⟩⟩
    · exact clear i _ (Y.root _) ⟨j,hj⟩
    have eq := Y.donor.2 _ _ _ (Y.root (a i)) (inc _ hx).1
    exact (inc _ hx).2 (congrArg r eq)
  intro i
  obtain ⟨u,hu,e⟩ := (first (a i)).2.2
  obtain ⟨v,hv,g⟩ := (last (a i)).2.2
  refine ⟨⟨u,?_,e⟩,q i,out i,v,?_,g⟩
  · rcases hu with rfl|hu
    · exact .inl (sub _ (primary _))
    exact .inr ⟨.inl i,rfl,hu⟩
  rcases hv with rfl|hv
  · exact .inl (mem _)
  exact .inr ⟨.inr i,rfl,hv⟩

end

section

variable {U I : Type} [Fintype U] [Fintype I] {G : SimpleGraph U} {t n : ℕ}

private theorem hubLocalization_aux_makeSeeds (whole : TwoConnected G Set.univ)
    (r : I × Fin n → U) (Y : hubLocalization_aux_Donors G r t)
    (size : Fintype.card (I × Fin n) < t) (many : Fintype.card I * Fintype.card I * 4 < n) :
    ∃ (a : I → Fin n) (s : I → Fin t) (Z : Fin t → Set U),
      hubLocalization_aux_seeds G (fun i ↦ r (i,a i)) s Z := by
  let J := I × Fin n
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option J) ≤ Fintype.card (Fin t) by
      rw [Fintype.card_option,Fintype.card_fin]; exact size)
  let p := fun j ↦ e (some j)
  let k := e none
  have inj : Injective p := e.injective.comp (Option.some_injective _)
  have reserved : k ∉ Set.range p := by
    rintro ⟨j,h⟩
    exact Option.some_ne_none j (e.injective h)
  have exits (j) : ∃ w ∈ Y.P (p j), ∃ y ∉ Y.D j ∪ Y.P (p j), ∃ A B,
      hubLocalization_aux_arm G (Y.D j) (r j) w A ∧ hubLocalization_aux_arm G (Y.D j) (r j) y B ∧ Disjoint A B := by
    refine hubLocalization_aux_twoExits whole _ _ _ (Y.root j) (Y.donor.1 j).2 ?_ (Y.distinct _ _) ?_
    · obtain ⟨u,hu,v,hv,h⟩ := Y.touch (p j) j
      exact ⟨v,hv,u,hu,h.symm⟩
    obtain ⟨u,hu,v,hv,h⟩ := Y.touch k j
    refine ⟨v,hv,u,?_,h.symm⟩
    rintro (hit|hit)
    · exact Set.disjoint_left.mp (Y.distinct j k) hit hu
    exact reserved ⟨j,Y.spare.2 _ _ u hit hu⟩
  choose w primary y exit A B first last apart using exits
  let conflicts (i : J) := {j | y i ∈ Y.D j} ∪ {j | y i ∈ Y.P (p j)}
  have small (i) : (conflicts i).ncard ≤ 4 := by
    have h₁ : Set.Subsingleton {j | y i ∈ Y.D j} := fun _ a _ b ↦ Y.donor.2 _ _ _ a b
    have h₂ : Set.Subsingleton {j | y i ∈ Y.P (p j)} :=
      fun _ a _ b ↦ inj (Y.spare.2 _ _ _ a b)
    exact (Set.ncard_union_le _ _).trans ((Nat.add_le_add
      (Set.ncard_le_one_iff_subsingleton.mpr h₁) (Set.ncard_le_one_iff_subsingleton.mpr h₂)).trans
        (by decide))
  obtain ⟨a,clear⟩ := hubLocalization_aux_thin many id injective_id conflicts small
  let f (i) := (i,a i)
  obtain ⟨Z,h⟩ := hubLocalization_aux_seeding Y p k f (fun _ _ eq ↦ congrArg Prod.fst eq) inj reserved
    w y A B primary exit first last apart clear
  exact ⟨a,p ∘ f,Z,h⟩

end

section

open Shared.Signed

variable {U J : Type} {G : SimpleGraph U}

-- The components left over after growing the territories meet the
-- connected part only through roots, and meet at least two such roots.
private def hubLocalization_aux_island (G : SimpleGraph U) (W : Set U) (x : U) :=
  {u | hubLocalization_aux_joined G W x u}

private theorem hubLocalization_aux_sameIsland {W : Set U} {x y : U} (h : y ∈ hubLocalization_aux_island G W x) :
    hubLocalization_aux_island G W y = hubLocalization_aux_island G W x := by
  change hubLocalization_aux_joined G W x y at h
  exact Set.Subset.antisymm (fun _ h' ↦ h.trans h') (fun _ h' ↦ h.symm.trans h')

private def hubLocalization_aux_front (G : SimpleGraph U) (r : J → U) (S : Set U) (i : J) :=
  ∃ v ∈ S, G.Adj (r i) v

private def hubLocalization_aux_twoRoots (G : SimpleGraph U) (r : J → U) (W : Set U) :=
  ∀ x ∈ W, ∀ i, ∃ j, j ≠ i ∧ hubLocalization_aux_front G r (hubLocalization_aux_island G W x) j

private theorem hubLocalization_aux_leftover (whole : TwoConnected G Set.univ) {r : J → U}
    (D : Set U) (ne : D.Nonempty) (miss : Disjoint (Set.range r) D)
    (closed : ∀ u ∈ D, ∀ v, G.Adj u v → v ∉ Set.range r → v ∈ D) :
    hubLocalization_aux_twoRoots G r (D ∪ Set.range r)ᶜ := by
  let W := (D ∪ Set.range r)ᶜ
  intro x hx i
  change x ∈ W at hx
  by_contra! no
  obtain ⟨y,hy⟩ := ne
  have conn := ((geelenGerards_aux_conn _).mp (whole.2.2 (r i) trivial)).2
  have start : x ∈ Set.univ \ {r i} := ⟨trivial,fun e ↦ hx (.inr ⟨i,Eq.symm e⟩)⟩
  have reach := hubLocalization_aux_propagate conn start (fun u ↦ hubLocalization_aux_joined G W x u) (Signed.Joined.refl hx)
    (by
      intro u _ v hv edge path
      have free : v ∉ Set.range r := by
        rintro ⟨j,rfl⟩
        exact no j (fun e ↦ hv.2 (congrArg r e)) ⟨u,path,edge.symm⟩
      exact path.extend (b := 0) edge (fun h ↦ path.right
        (.inl (closed v (h.resolve_right free) u edge.symm (fun e ↦ path.right (.inr e))))))
  have live : y ∈ Set.univ \ {r i} :=
    ⟨trivial,fun e ↦ Set.disjoint_right.mp miss hy ⟨i,Eq.symm e⟩⟩
  exact (reach y live).right (.inl hy)

private def hubLocalization_aux_parcel (G : SimpleGraph U) (W : Set U) (a : Set U → J) (i : J) :=
  {u ∈ W | a (hubLocalization_aux_island G W u) = i}

private theorem hubLocalization_aux_parcelConn (r : J → U) (W : Set U) (a : Set U → J)
    (meet : ∀ u ∈ W, hubLocalization_aux_front G r (hubLocalization_aux_island G W u) (a (hubLocalization_aux_island G W u))) (i : J) :
    hubLocalization_aux_conn G (insert (r i) (hubLocalization_aux_parcel G W a i)) := by
  let S := insert (r i) (hubLocalization_aux_parcel G W a i)
  have path (u) (hu : u ∈ S) : hubLocalization_aux_joined G S u (r i) := by
    rcases hu with rfl|⟨mem,owner⟩
    · exact Signed.Joined.refl (.inl rfl)
    obtain ⟨v,hv,e⟩ := meet u mem
    rw [owner] at e
    have reach (x) (p : Reaches (geelenGerards_aux_plain G) W u x) :
        hubLocalization_aux_joined G W u x ∧ hubLocalization_aux_joined G S u x := by
      induction p with
      | refl => exact ⟨Signed.Joined.refl mem,Signed.Joined.refl (.inr ⟨mem,owner⟩)⟩
      | tail _ adj ih =>
        have h := ih.1.extend adj.1.choose_spec adj.2
        exact ⟨h,ih.2.extend adj.1.choose_spec (.inr ⟨adj.2,by rw [hubLocalization_aux_sameIsland h,owner]⟩)⟩
    exact (reach v (Signed.Joined.reaches hv)).2.extend (b := 0) e.symm (.inl rfl)
  exact fun u hu v hv ↦ (path u hu).trans (path v hv).symm

end

section

variable {U J : Type} [Fintype U] {G : SimpleGraph U}

private def hubLocalization_aux_weight (z : U → 𝔽₂) (A : Set U) := ∑ u ∈ A.toFinset, z u

private theorem hubLocalization_aux_unionWeight (z : U → 𝔽₂) {A B : Set U} (dis : Disjoint A B) :
    hubLocalization_aux_weight z (A ∪ B) = hubLocalization_aux_weight z A + hubLocalization_aux_weight z B := by
  rw [hubLocalization_aux_weight,Set.toFinset_union,Finset.sum_union]
  · rfl
  exact Finset.disjoint_left.mpr fun _ h h' ↦
    Set.disjoint_left.mp dis (Set.mem_toFinset.mp h) (Set.mem_toFinset.mp h')

private theorem hubLocalization_aux_componentChoice (W : Set U) (a : Set U → J) (i : J)
    (z : U → 𝔽₂) (nz : hubLocalization_aux_weight z (hubLocalization_aux_parcel G W a i) ≠ 0) :
    ∃ x ∈ W, a (hubLocalization_aux_island G W x) = i ∧ hubLocalization_aux_weight z (hubLocalization_aux_island G W x) ≠ 0 := by
  let P := hubLocalization_aux_parcel G W a i
  have ex : ∃ S : Set U, (∑ u ∈ P.toFinset with hubLocalization_aux_island G W u = S, z u) ≠ 0 := by
    by_contra! none
    apply nz
    rw [hubLocalization_aux_weight,← Finset.sum_fiberwise _ (hubLocalization_aux_island G W)]
    exact Finset.sum_eq_zero fun S _ ↦ none S
  obtain ⟨S,h⟩ := ex
  obtain ⟨x,hx,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
  subst S
  obtain ⟨live,owner⟩ := (show x ∈ hubLocalization_aux_parcel G W a i from Set.mem_toFinset.mp h₁)
  refine ⟨x,live,owner,?_⟩
  have eq : (P.toFinset.filter (fun u ↦ hubLocalization_aux_island G W u = hubLocalization_aux_island G W x)) =
      (hubLocalization_aux_island G W x).toFinset := by
    ext u
    rw [Finset.mem_filter,Set.mem_toFinset,Set.mem_toFinset]
    constructor
    · rintro ⟨hu,e⟩
      rw [← e]
      exact Signed.Joined.refl hu.1
    intro h
    have path : hubLocalization_aux_joined G W x u := h
    have same := hubLocalization_aux_sameIsland path
    exact ⟨⟨path.right,same ▸ owner⟩,same⟩
  rwa [eq] at h

end

section

variable {U I J : Type} [Fintype U] {G : SimpleGraph U}

private theorem hubLocalization_aux_options (r : J → U) (W : Set U) (two : hubLocalization_aux_twoRoots G r W)
    (a : Set U → J) (z : J → U → 𝔽₂) (i : J) :
    ∃ (S : Set U) (j : J),
      (∀ x ∈ W, x ∈ S ↔ hubLocalization_aux_island G W x = S) ∧
      (∀ x ∈ S, x ∈ hubLocalization_aux_parcel G W a i ∧ j ≠ i ∧ hubLocalization_aux_front G r S j) ∧
      hubLocalization_aux_weight (z i) (hubLocalization_aux_parcel G W a i \ S) = 0 := by
  by_cases h : hubLocalization_aux_weight (z i) (hubLocalization_aux_parcel G W a i) = 0
  · refine ⟨∅,i,?_,by simp,by simpa using h⟩
    intro x hx
    exact iff_of_false (by simp) (fun e ↦ Set.notMem_empty x
      (e ▸ (show x ∈ hubLocalization_aux_island G W x from Signed.Joined.refl hx)))
  obtain ⟨x,hx,owner,odd⟩ := hubLocalization_aux_componentChoice W a i _ h
  obtain ⟨j,ne,hit⟩ := two x hx i
  let S := hubLocalization_aux_island G W x
  have sub : S ⊆ hubLocalization_aux_parcel G W a i := by
    intro y hy
    have path : hubLocalization_aux_joined G W x y := hy
    exact ⟨path.right,by rw [hubLocalization_aux_sameIsland hy,owner]⟩
  refine ⟨S,j,?_,fun _ hy ↦ ⟨sub hy,ne,hit⟩,?_⟩
  · intro u hu
    exact ⟨fun h ↦ hubLocalization_aux_sameIsland h,fun e ↦ e ▸ (show u ∈ hubLocalization_aux_island G W u from Signed.Joined.refl hu)⟩
  have eq := hubLocalization_aux_unionWeight (z i) (show Disjoint (hubLocalization_aux_parcel G W a i \ S) S from
    Set.disjoint_left.mpr fun _ h ↦ h.2)
  rw [Set.sdiff_union_of_subset sub,Relations.nz_one h,
    show hubLocalization_aux_weight (z i) S = 1 from Relations.nz_one odd] at eq
  exact add_right_cancel (eq.symm.trans (zero_add _).symm)

-- Move an odd component to its second root, freezing each destination.
private theorem hubLocalization_aux_evenParcels [Fintype I] [Nonempty I] {n : ℕ}
    (r : I × Fin n → U) (W : Set U) (two : hubLocalization_aux_twoRoots G r W)
    (z : I → U → 𝔽₂) (many : Fintype.card I * Fintype.card I * 4 < n) :
    ∃ (a : Set U → I × Fin n) (f : I → Fin n),
      (∀ u ∈ W, hubLocalization_aux_front G r (hubLocalization_aux_island G W u) (a (hubLocalization_aux_island G W u))) ∧
      ∀ i, hubLocalization_aux_weight (z i) (hubLocalization_aux_parcel G W a (i,f i)) = 0 := by
  let J := I × Fin n
  let _ : NeZero n := ⟨by omega⟩
  let i₀ : J := Classical.arbitrary J
  have start (S : Set U) : ∃ j, (∃ u ∈ W, hubLocalization_aux_island G W u = S) → hubLocalization_aux_front G r S j := by
    by_cases h : ∃ u ∈ W, hubLocalization_aux_island G W u = S
    · obtain ⟨u,hu,rfl⟩ := h
      obtain ⟨j,_,live⟩ := two _ hu i₀
      exact ⟨j,fun _ ↦ live⟩
    exact ⟨i₀,fun e ↦ (h e).elim⟩
  choose a meet using start
  choose S b same move even using hubLocalization_aux_options r W two a (fun j ↦ z j.1)
  obtain ⟨f,avoid⟩ := hubLocalization_aux_thin many id injective_id (fun i ↦ {b i}) (by simp)
  let pick (i) := (i,f i)
  let change (D : Set U) := a D ∈ Set.range pick ∧ D = S (a D)
  let a' (D) := if change D then b (a D) else a D
  refine ⟨a',f,?_,?_⟩
  · intro u hu
    unfold a'
    split_ifs with h
    · have hit := (same _ u hu).mpr h.2
      have front := (move _ u hit).2.2
      rw [← h.2] at front
      exact front
    exact meet _ ⟨u,hu,rfl⟩
  intro i
  have eq : hubLocalization_aux_parcel G W a' (pick i) = hubLocalization_aux_parcel G W a (pick i) \ S (pick i) := by
    ext u
    constructor
    · rintro ⟨hu,h⟩
      unfold a' at h
      split_ifs at h with c
      · obtain ⟨l,hl⟩ := c.1
        rw [← hl] at h
        by_cases ne : l = i
        · subst l
          have e := c.2
          rw [← hl] at e
          exact ((move _ _ ((same _ u hu).mpr e)).2.1 h).elim
        exact (avoid l i ne h.symm).elim
      exact ⟨⟨hu,h⟩,fun hit ↦ c ⟨⟨i,h.symm⟩,by rw [h]; exact (same _ u hu).mp hit⟩⟩
    rintro ⟨⟨hu,h⟩,no⟩
    have c : ¬ change (hubLocalization_aux_island G W u) := by
      intro he
      have eq := he.2
      rw [h] at eq
      exact no ((same _ u hu).mpr eq)
    exact ⟨hu,(ite_eq_right c).trans h⟩
  change hubLocalization_aux_weight (z i) (hubLocalization_aux_parcel G W a' (pick i)) = 0
  rw [eq]
  exact even _

end

section

variable {U I J : Type} [Fintype U] {G : SimpleGraph U} {t : ℕ}

-- Assign a connected parcel at every root to its primary or secondary
-- territory. Only the owner can send its parcel to a primary.
private theorem hubLocalization_aux_assign {X : Fin t → Set U} (part : hubLocalization_aux_patch G X)
    (full : hubLocalization_aux_complete G X) (s : J → Fin t) (inj : Injective s)
    (Q : J → Set U) (pieces : hubLocalization_aux_patch G Q) (out : Disjoint (hubLocalization_aux_covers X) (hubLocalization_aux_covers Q))
    (cover : ∀ u, u ∈ hubLocalization_aux_covers X ∨ u ∈ hubLocalization_aux_covers Q)
    (reach : ∀ i, Adjacent G (X (s i)) (Q i) ∧
      ∃ k ∉ Set.range s, Adjacent G (X k) (Q i))
    (f : I → J) (fi : Injective f) (z : I → U → 𝔽₂)
    (odd : ∀ i, hubLocalization_aux_weight (z i) (Q (f i)) ≠ 0) :
    ∃ θ : U → Fin t, hubLocalization_aux_territories G θ ∧
      ∀ i, s (f i) ∈ support (Relations.collapse θ (z i)) := by
  choose b clear second using fun j ↦ (reach j).2
  let live (j) := ∃ i, f i = j ∧ hubLocalization_aux_weight (z i) (X (s j)) = 0
  let a (j) := if live j then s j else b j
  let Y := hubLocalization_aux_glue X a Q
  have patch : hubLocalization_aux_patch G Y := by
    refine hubLocalization_aux_glued part a Q pieces.2 (fun j u hu ↦ Set.disjoint_right.mp out ⟨j,hu⟩) ?_
    intro j
    refine hubLocalization_aux_linkedUnion (part.1 _).2 (pieces.1 _).2 ?_
    unfold a
    split
    · exact (reach j).1
    exact second _
  have complete := hubLocalization_aux_growComplete full (show ∀ i, X i ⊆ Y i from fun _ ↦ Set.subset_union_left)
  have all (u) : ∃ j, u ∈ Y j := by
    rcases cover u with ⟨j,h⟩|⟨j,h⟩
    · exact ⟨j,.inl h⟩
    exact ⟨a j,.inr ⟨j,rfl,h⟩⟩
  choose θ mem using all
  have fiber (j) : θ ⁻¹' {j} = Y j := Set.ext fun u ↦
    ⟨fun h ↦ (show θ u = j from h) ▸ mem u, fun h ↦ patch.2 _ _ _ (mem u) h⟩
  refine ⟨θ,⟨fun i ↦ by rw [fiber]; exact (geelenGerards_aux_conn _).mpr (patch.1 i),
    fun i j ne ↦ by rw [fiber,fiber]; exact complete i j ne⟩,?_⟩
  have unique {j l} (eq : a j = s l) : j = l ∧ live j := by
    unfold a at eq
    split_ifs at eq with h
    · exact ⟨inj eq,h⟩
    exact (clear _ ⟨l,eq.symm⟩).elim
  intro i
  change hubLocalization_aux_weight (z i) (θ ⁻¹' {s (f i)}) ≠ 0
  rw [fiber]
  by_cases h : hubLocalization_aux_weight (z i) (X (s (f i))) = 0
  · have eq : Y (s (f i)) = X (s (f i)) ∪ Q (f i) := by
      apply Set.Subset.antisymm
      · rintro u (hu|⟨j,e,hj⟩)
        · exact .inl hu
        exact .inr ((unique e).1 ▸ hj)
      exact Set.union_subset_union_right _ (fun _ h' ↦
        ⟨f i,ite_eq_left (show live (f i) from ⟨i,rfl,h⟩),h'⟩)
    have dis : Disjoint (X (s (f i))) (Q (f i)) :=
      Set.disjoint_left.mpr fun u hx hq ↦ Set.disjoint_left.mp out ⟨_,hx⟩ ⟨_,hq⟩
    rw [eq,hubLocalization_aux_unionWeight _ dis,h,zero_add]
    exact odd _
  have eq : Y (s (f i)) = X (s (f i)) := by
    refine Set.Subset.antisymm ?_ Set.subset_union_left
    rintro u (hu|⟨j,e,_⟩)
    · exact hu
    obtain ⟨rfl,i',hi',zero⟩ := unique e
    obtain rfl := fi hi'
    exact (h zero).elim
  rwa [eq]

private theorem hubLocalization_aux_withParcels {X : Fin t → Set U} (part : hubLocalization_aux_patch G X)
    (full : hubLocalization_aux_complete G X) {r : J → U} {s : J → Fin t}
    (ri : Injective r) (si : Injective s) (off : Disjoint (Set.range r) (hubLocalization_aux_covers X))
    (reach : ∀ i, (∃ x ∈ X (s i), G.Adj (r i) x) ∧
      ∃ k ∉ Set.range s, ∃ x ∈ X k, G.Adj (r i) x)
    (a : Set U → J) (f : I → J) (fi : Injective f) (z : I → U → 𝔽₂)
    (hit : ∀ i, z i (r (f i)) ≠ 0) :
    let W := (hubLocalization_aux_covers X ∪ Set.range r)ᶜ
    (∀ u ∈ W, hubLocalization_aux_front G r (hubLocalization_aux_island G W u) (a (hubLocalization_aux_island G W u))) →
    (∀ i, hubLocalization_aux_weight (z i) (hubLocalization_aux_parcel G W a (f i)) = 0) →
    ∃ θ : U → Fin t, hubLocalization_aux_territories G θ ∧
      ∀ i, s (f i) ∈ support (Relations.collapse θ (z i)) := by
  intro W meet even
  let Q j := insert (r j) (hubLocalization_aux_parcel G W a j)
  have pieces : hubLocalization_aux_patch G Q := by
    refine ⟨fun i ↦ ⟨⟨r i,.inl rfl⟩,hubLocalization_aux_parcelConn r W a meet i⟩,?_⟩
    rintro i j u (h|h) (e|e)
    · exact ri (h.symm.trans e)
    · exact (e.1 (.inr ⟨i,h.symm⟩)).elim
    · exact (h.1 (.inr ⟨j,e.symm⟩)).elim
    exact h.2.symm.trans e.2
  refine hubLocalization_aux_assign part full s si Q pieces ?_ ?_ ?_ f fi z ?_
  · apply Set.disjoint_left.mpr
    rintro u hu ⟨i,h|h⟩
    · exact Set.disjoint_right.mp off hu ⟨i,h.symm⟩
    exact h.1 (.inl hu)
  · intro u
    by_cases h : u ∈ hubLocalization_aux_covers X
    · exact .inl h
    right
    by_cases e : u ∈ Set.range r
    · obtain ⟨j,rfl⟩ := e
      exact ⟨j,.inl rfl⟩
    exact ⟨a (hubLocalization_aux_island G W u),.inr ⟨fun t ↦ t.elim h e,rfl⟩⟩
  · intro i
    obtain ⟨⟨u,hu,e⟩,k,hk,v,hv,e'⟩ := reach i
    exact ⟨⟨u,hu,r i,.inl rfl,e.symm⟩,k,hk,v,hv,r i,.inl rfl,e'.symm⟩
  intro i
  have dis : Disjoint {r (f i)} (hubLocalization_aux_parcel G W a (f i)) :=
    Set.disjoint_singleton_left.mpr fun h ↦ h.1 (.inr ⟨_,rfl⟩)
  have eq : Q (f i) = {r (f i)} ∪ hubLocalization_aux_parcel G W a (f i) := by ext; simp [Q]
  rw [eq,hubLocalization_aux_unionWeight _ dis,even,add_zero]
  simpa [hubLocalization_aux_weight] using hit i

end

section

open GraphicFrames

variable {U I : Type} [Fintype U] [Fintype I] [Nonempty I] {G : SimpleGraph U}
  {t n m : ℕ}

private theorem hubLocalization_aux_fromSeeds (whole : TwoConnected G Set.univ)
    {r : I × Fin n → U} {s : I × Fin n → Fin t} {X : Fin t → Set U}
    (seeds : hubLocalization_aux_seeds G r s X) (many : Fintype.card I * Fintype.card I * 4 < n)
    (z : I → U → 𝔽₂) (hit : ∀ i, z i.1 (r i) ≠ 0) :
    ∃ (θ : U → Fin t) (p : I → Fin t), hubLocalization_aux_territories G θ ∧
      Injective p ∧ ∀ i, p i ∈ support (Relations.collapse θ (z i)) := by
  obtain ⟨ri,si,patch,full,out,touch⟩ := seeds
  obtain ⟨Y,part,inc,off,closed⟩ := hubLocalization_aux_grow patch (Set.range r) out
  let _ : NeZero n := ⟨by omega⟩
  let i₀ : I × Fin n := Classical.arbitrary _
  obtain ⟨u,hu⟩ := (part.1 (s i₀)).1
  have two := hubLocalization_aux_leftover whole (hubLocalization_aux_covers Y) ⟨u,_,hu⟩ off closed
  obtain ⟨a,f,meet,even⟩ := hubLocalization_aux_evenParcels r _ two z many
  let g (i) := (i,f i)
  have gi : Injective g := fun _ _ eq ↦ congrArg Prod.fst eq
  have reach (i) : (∃ x ∈ Y (s i), G.Adj (r i) x) ∧
      ∃ k ∉ Set.range s, ∃ x ∈ Y k, G.Adj (r i) x := by
    obtain ⟨⟨x,hx,h⟩,k,hk,y,hy,e⟩ := touch i
    exact ⟨⟨x,inc _ hx,h⟩,k,hk,y,inc _ hy,e⟩
  obtain ⟨θ,h,live⟩ := hubLocalization_aux_withParcels part (hubLocalization_aux_growComplete full inc) ri si off reach a g gi z
    (fun i ↦ hit (g i)) meet even
  exact ⟨θ,s ∘ g,h,si.comp gi,live⟩

private theorem hubLocalization_aux_routeCharges (M : CliqueModel G m) (whole : TwoConnected G Set.univ)
    (z : I → U → 𝔽₂) (size : Fintype.card I ≤ n)
    (large : let l := n * hubLocalization_aux_batch n
             let b := l * hubLocalization_aux_batch l
             3*b + t + 2 ≤ m ∧ b < t)
    (high : ∀ i, ¬RhoLe M (support (z i)) (n * hubLocalization_aux_batch n * hubLocalization_aux_batch (n * hubLocalization_aux_batch n))) :
    ∃ (θ : U → Fin t) (p : I → Fin t), hubLocalization_aux_territories G θ ∧
      Injective p ∧ ∀ i, p i ∈ support (Relations.collapse θ (z i)) := by
  let l := n * hubLocalization_aux_batch n
  let b := l * hubLocalization_aux_batch l
  let J := I × Fin (hubLocalization_aux_batch n)
  let K := J × Fin (hubLocalization_aux_batch l)
  have cj : Fintype.card J ≤ l := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ size
  have ck : Fintype.card K ≤ b := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ cj
  have pos : 0 < Fintype.card K := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_pos (Nat.mul_pos (Fintype.card_pos (α := I)) (Nat.succ_pos _)) (Nat.succ_pos _)
  change 3*b + t + 2 ≤ m ∧ b < t at large
  obtain ⟨r,ri,free,hit⟩ := hubLocalization_aux_freeRequests M (fun j : K ↦ support (z j.1.1)) ck (by omega)
    (fun j ↦ high j.1.1)
  obtain ⟨Y⟩ := hubLocalization_aux_donors (t := t) M whole r ri free pos (by omega) (by omega)
  obtain ⟨a,s,X,seeds⟩ := hubLocalization_aux_makeSeeds whole r Y (ck.trans_lt large.2)
    (Nat.lt_succ_of_le (Nat.mul_le_mul_right 4 (Nat.mul_le_mul cj cj)))
  exact hubLocalization_aux_fromSeeds whole seeds (Nat.lt_succ_of_le (Nat.mul_le_mul_right 4
    (Nat.mul_le_mul size size))) z (fun i ↦ hit (i,a i))

end
open GraphicFrames in
-- Give one primary to each requested odd coordinate. A vector with small
-- support order can use all vertices as dummy locations in this argument.
private theorem hubLocalization_aux_placeAll (k d : ℕ) : hubLocalization_aux_placement k d := by
  let n := 2^d * (2*d+1)
  let l := n * hubLocalization_aux_batch n
  let b := l * hubLocalization_aux_batch l
  let t := b + 4 * 2 ^ f k + d + 2
  refine ⟨b,3*b + t + 2,?_⟩
  intro U Z _ _ _ m G M charge large whole small
  let I := Z × Fin (2*d+1)
  let χ (i : I) : U → 𝔽₂ :=
    if RhoLe M (support (charge i.1)) b then 1 else charge i.1
  have high (i) : ¬ RhoLe M (support (χ i)) b := by
    unfold χ
    split_ifs with h
    · rintro ⟨A,B,⟨_,sub,j,miss⟩,_⟩
      obtain ⟨u,hu⟩ := Set.nonempty_coe_sort.mp (M.connected j).nonempty
      exact Set.disjoint_left.mp miss hu (sub (show u ∈ support (1 : U → 𝔽₂) from one_ne_zero))
    exact h
  have size : Fintype.card I ≤ n := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ small
  obtain ⟨θ,p,part,inj,odd⟩ := hubLocalization_aux_routeCharges (t := t) M whole χ size
    ⟨large,show b < t by unfold t; omega⟩ high
  refine ⟨t,θ,by unfold t; omega,part,?_⟩
  intro z limited
  by_contra h
  let q (j : Fin (2*d+1)) := p (z,j)
  have one : Injective q := fun _ _ e ↦ congrArg Prod.snd (inj e)
  have inc : Set.range q ⊆ support (Relations.collapse θ (charge z)) := by
    rintro _ ⟨j,rfl⟩
    have hit := odd (z,j)
    rw [show χ (z,j) = charge z from ite_eq_right h] at hit
    exact hit
  have le := (Set.ncard_le_ncard inc).trans limited
  rw [Set.ncard_range_of_injective one,Nat.card_fin] at le
  omega

/-- Proposition 7.9 (Hub localization). With zero traversal gains on the
blocks and diverging pinned models, pass to a nearby presentation on a
subsequence. Its links and stars retain diverging numbers of clique elements
outside each bounded-order enclosure, and its hidden space is local. -/
theorem hubLocalization (K : ℕ) {E Θ : ℕ → Type} [∀ i, Fintype (E i)]
    [∀ i, Fintype (Θ i)] (V : ∀ i, BinarySpace (E i)) (F : ∀ i, Frame (E i) (Θ i))
    (P Q : ∀ i, Set (E i)) (hl : ∀ i, layers (V i) ≤ K) (d : ℕ) (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (hG : ∀ i, (F i).ZeroGains (V i) (P i) (Q i) d (m i)) :
    let b := f K
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Localized (fun i ↦ V (σ i)) (fun i ↦ Q (σ i)) (Θ ∘ σ) (b + f (K + 2 * b)) := by
  intro b
  suffices ∃ (σ : ℕ → ℕ) (W : ∀ i, BinarySpace (E (σ i))) (H : ∀ i, Hub (E (σ i)))
      (D : ℕ) (n : ℕ → ℕ) (M : ∀ i, CliqueModel (H i).adjacency (n i)),
      StrictMono σ ∧ Tendsto n atTop atTop ∧
      (∀ i, dist (V (σ i)) (W i) ≤ b ∧ Nonempty ((H i).O ↪ Θ (σ i)) ∧
        (H i).Presentation (W i) D ∧ (H i).Groups) ∧
      (∀ ω N : ℕ, ∀ᶠ i in atTop, ∀ I, (H i).Enclosure (M i) ω I →
        N ≤ (H i).survivors (Q (σ i)) I) ∧
      (∀ i, hubLocalization_aux_test (H i) (M i) (W i) (K + 2*b) D) by
    obtain ⟨σ,W,H,D,n,M,mono,large,frame,many,test⟩ := this
    have low (i) : layers (W i) ≤ K + 2*b := by
      have h := hl (σ i)
      have close := (frame i).1
      obtain ⟨le,ge⟩ := layerNumberLipschitz (V (σ i)) (W i)
      omega
    choose L inc dim localize using fun i ↦ hubLocalization_aux_local (H i) (M i) (W i) (low i) (test i)
    choose U close present using fun i ↦ hubLocalization_aux_finish (V (σ i)) (W i) (H i) (L i)
      b (f (K + 2*b)) D (frame i).1 (frame i).2.2.1 (inc i) (dim i)
    exact ⟨σ,mono,U,fun i ↦ hubLocalization_aux_restrict (H i) (L i),D,n,M,
      fun i ↦ ⟨close i,(frame i).2.1,present i,(frame i).2.2.2⟩,large,many,localize⟩
  suffices ∃ D : ℕ, ∀ s : ℕ, ∃ N : ℕ,
      ∀ {E Θ : Type} [Fintype E] [Fintype Θ] (V : BinarySpace E) (F : Frame E Θ)
        (P Q : Set E) (m : ℕ), layers V ≤ K → N ≤ m → F.ZeroGains V P Q d m →
        ∃ (W : BinarySpace E) (H : Hub E) (n : ℕ) (M : CliqueModel H.adjacency n),
          s ≤ n ∧ dist V W ≤ b ∧ Nonempty (H.O ↪ Θ) ∧ H.Presentation W D ∧ H.Groups ∧
          hubLocalization_aux_rich H M Q ∧ hubLocalization_aux_test H M W (K+2*b) D by
    obtain ⟨D,bound⟩ := this
    have late (s : ℕ) : ∀ᶠ i in atTop,
        ∃ (W : BinarySpace (E i)) (H : Hub (E i)) (n : ℕ) (M : CliqueModel H.adjacency n),
          s ≤ n ∧ dist (V i) W ≤ b ∧ Nonempty (H.O ↪ Θ i) ∧ H.Presentation W D ∧ H.Groups ∧
          hubLocalization_aux_rich H M (Q i) ∧ hubLocalization_aux_test H M W (K+2*b) D := by
      obtain ⟨N,next⟩ := bound s
      filter_upwards [hm.eventually (eventually_ge_atTop N)] with i hi
      exact next (V i) (F i) (P i) (Q i) _ (hl i) hi (hG i)
    obtain ⟨σ,mono,terms⟩ := extraction_forall_of_eventually late
    choose W H n M size close emb pres groups rich test using terms
    have large : Tendsto n atTop atTop := tendsto_atTop_mono size tendsto_id
    refine ⟨σ,W,H,D,n,M,mono,large,fun i ↦ ⟨close i,emb i,pres i,groups i⟩,?_,test⟩
    intro ω r
    filter_upwards [large.eventually (eventually_ge_atTop (2*r+ω))] with i hi
    exact fun _ enc ↦ hubLocalization_aux_survival (H i) (M i) (groups i) (rich i) enc hi
  obtain ⟨d',prepare⟩ := hubLocalization_aux_prepare K d
  suffices hubLocalization_aux_testing (K+2*b) d' by
    obtain ⟨D,n,le,tests⟩ := this
    refine ⟨D,?_⟩
    intro s
    obtain ⟨N,terms⟩ := prepare (n+s+5) (by omega)
    refine ⟨N,?_⟩
    intro E Θ _ _ V F P Q m low big gain
    obtain ⟨W,H,M,near,emb,standard,rich⟩ := terms V F P Q m low big gain
    exact ⟨W,H,n+s+5,M,by omega,near,emb,hubLocalization_aux_larger H standard.1 le,standard.2.1,
      rich,tests W H M (by omega) standard⟩
  exact hubLocalization_aux_testingOf _ _ (hubLocalization_aux_placeAll _ _) (hubLocalization_aux_controlAll _)

end GroupOptimization.DeltaModularIP
end
