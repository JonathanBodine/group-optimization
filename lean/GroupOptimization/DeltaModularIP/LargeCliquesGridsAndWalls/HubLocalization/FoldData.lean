import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.HubLocalizationHelpers.Layout
import GroupOptimization.DeltaModularIP.Shared.Clique.External

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

variable {E W : Type} [AddCommGroup W] [Module 𝔽₂ W]

private def hubLocalization_aux_evaluate (x : E → W) :=
  LinearMap.pi (fun e ↦ Module.Dual.eval 𝔽₂ W (x e))

private theorem hubLocalization_aux_annihilator (x : E → W) (L : Submodule 𝔽₂ W) :
    RepresentsMod x L (L.dualAnnihilator.map (hubLocalization_aux_evaluate x)) := by
  intro y
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨a,fun z hz ↦ (L.mem_dualAnnihilator a).mp h z hz,fun _ ↦ rfl⟩
  rintro ⟨a,h,eq⟩
  exact ⟨a,(L.mem_dualAnnihilator a).mpr fun z hz ↦ h hz,(funext eq).symm⟩

private theorem hubLocalization_aux_release [Fintype E] [FiniteDimensional 𝔽₂ W]
    (x : E → W) (V : BinarySpace E) {K L : Submodule 𝔽₂ W} (incl : L ≤ K)
    (rep : RepresentsMod x K V) :
    ∃ U : BinarySpace E, RepresentsMod x L U ∧ V ≤ U ∧
      dist V U ≤ finrank 𝔽₂ K - finrank 𝔽₂ L := by
  have eq : V = K.dualAnnihilator.map (hubLocalization_aux_evaluate x) := by
    ext y
    rw [rep,hubLocalization_aux_annihilator]
  rw [eq]
  have le := Submodule.dualAnnihilator_anti incl
  refine ⟨_,hubLocalization_aux_annihilator x L, Submodule.map_mono le,
    (Binary.distance_map_le _ _ _).trans ?_⟩
  rw [Binary.distance_of_le le]
  have dk := Subspace.finrank_add_finrank_dualAnnihilator_eq K
  have dl := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  omega

def hubLocalization_aux_restrict (H : Hub E) (L : Submodule 𝔽₂ (hubLocalization_aux_ambient H)) : Hub E :=
  { H with K₀ := L }

theorem hubLocalization_aux_finish [Fintype E] (V W : BinarySpace E) (H : Hub E)
    (L : Submodule 𝔽₂ (hubLocalization_aux_ambient H)) (b r d : ℕ) (close : dist V W ≤ b)
    (present : H.Presentation W d) (incl : L ≤ H.K₀)
    (dim : finrank 𝔽₂ H.K₀ - finrank 𝔽₂ L ≤ r) :
    ∃ U, dist V U ≤ b+r ∧ (hubLocalization_aux_restrict H L).Presentation U d := by
  obtain ⟨size,hidden,rep,others⟩ := present
  obtain ⟨U,hU,_,loss⟩ := hubLocalization_aux_release H.column W incl rep
  exact ⟨U,(Binary.distance_triangle _ W _).trans (Nat.add_le_add close (loss.trans dim)),
    size,(Submodule.finrank_mono incl).trans hidden,hU,others⟩

section

open Shared.Terminal

variable {A : Type} [Fintype A]

private theorem hubLocalization_aux_short {B : Set A} (τ : A → B) (fix : ∀ j : B, τ j.val = j)
    (z : A → 𝔽₂) (zero : ∑ i, z i • hubLocalization_aux_unit (τ i) = 0) :
    (support z).ncard ≤ 2 * Bᶜ.ncard := by
  let _ : DecidableEq B := Classical.typeDecidableEq _
  unfold hubLocalization_aux_unit at zero
  let r (i : A) := (τ i).val
  have sub : support z ⊆ Bᶜ ∪ r '' Bᶜ := by
    intro i hi
    by_cases h : i ∈ B
    · right
      by_contra out
      have no (j : A) (ne : j ≠ i) : (⟨i,h⟩ : B) ≠ τ j := by
        intro eq
        by_cases hj : j ∈ B
        · exact ne (congrArg Subtype.val (eq.trans (fix ⟨j,hj⟩)).symm)
        exact out ⟨j,hj,congrArg Subtype.val eq.symm⟩
      have val := congrFun zero ⟨i,h⟩
      rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at val
      · have hit : τ i = ⟨i,h⟩ := fix ⟨i,h⟩
        simp [hit,mem_support.mp hi] at val
      intro j _ ne
      simp [no j ne]
    exact .inl h
  rw [two_mul]
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add le_rfl (Set.ncard_image_le)))

private theorem hubLocalization_aux_onto {B : Set A} (R : BinarySpace A)
    (p : (B → 𝔽₂) →ₗ[𝔽₂] ((A → 𝔽₂) ⧸ R))
    (q : ((A → 𝔽₂) ⧸ R) →ₗ[𝔽₂] (B → 𝔽₂))
    (rep : ∀ i, p (q (R.mkQ (Pi.single i 1))) = R.mkQ (Pi.single i 1)) :
    Bᶜ.ncard ≤ finrank 𝔽₂ R := by
  have surj : Surjective p := by
    intro z
    obtain ⟨y,rfl⟩ := R.mkQ_surjective z
    refine ⟨q (R.mkQ y),?_⟩
    have eq : ∑ j, y j • (Pi.single j 1 : A → 𝔽₂) = y := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [← eq]
    simp only [map_sum,map_smul,rep]
    have h := congrArg R.mkQ eq
    simpa only [map_sum,map_smul] using h
  have h := LinearMap.finrank_range_le p
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_pi,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at h
  have rank := R.finrank_quotient_add_finrank
  rw [finrank_pi,← Nat.card_eq_fintype_card,← Set.ncard_compl_add_ncard B] at rank
  omega

end

section

open Shared.Terminal

variable {A : Type} [Fintype A]

-- Appendix C.7. In the territory clique, cancelling the terminal
-- corrections leaves at most two charged territories per omitted point.
private theorem hubLocalization_aux_charges (R : BinarySpace A) (even : R ≤ ev A)
    {k l : ℕ} (dim : finrank 𝔽₂ R ≤ l)
    (large : 4 * 2 ^ f k + l < Fintype.card A)
    (low : layers (hubLocalization_aux_pairs (fun i ↦ R.mkQ (hubLocalization_aux_unit i))) ≤ k) :
    ∃ L ≤ R, finrank 𝔽₂ R - finrank 𝔽₂ L ≤ f k ∧
      ∀ z ∈ L, (support z).ncard ≤ 2*l := by
  let x (i : A) := R.mkQ (hubLocalization_aux_unit i)
  let par := ∑ i, (LinearMap.proj i : (A → 𝔽₂) →ₗ[𝔽₂] 𝔽₂)
  let h := R.liftQ par even
  have one (i) : h (x i) = 1 := by
    change par (Pi.single i 1) = 1
    simp [par,LinearMap.sum_apply]
  obtain ⟨B,p,q,_,inv,unit,rep⟩ := hubLocalization_aux_basis x ∅ (linearIndepOn_empty 𝔽₂ x)
  have omitted : Bᶜ.ncard ≤ l := (hubLocalization_aux_onto R p q rep).trans dim
  have enough : 4 * 2 ^ f k < Fintype.card B := by
    have eq := Set.ncard_compl_add_ncard B
    rw [Nat.card_eq_fintype_card] at eq
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    omega
  obtain ⟨Y,τ,size,_,fix,correct⟩ := hubLocalization_aux_affine x p q h one inv unit rep low enough
  let C := combination (fun i ↦ q (x i) + hubLocalization_aux_unit (τ i))
  have sub : R.map C ≤ Y := by
    rintro _ ⟨z,_,rfl⟩
    unfold C
    rw [combination,LinearMap.sum_apply]
    exact Y.sum_mem fun i _ ↦ Y.smul_mem _ (correct i)
  refine ⟨R ⊓ LinearMap.ker C,inf_le_left,?_,?_⟩
  · have bound := (Submodule.finrank_mono sub).trans size
    have rank := Binary.finrank_map_add_finrank_inf_ker R C
    omega
  intro z hz
  have cancel : ∑ i, z i • q (x i) = 0 := by
    have h : ∑ i, z i • hubLocalization_aux_unit i = z := by
      funext j
      simp [hubLocalization_aux_unit,Finset.sum_apply,Pi.single_apply]
    have eq : R.mkQ z = 0 := by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; exact hz.1
    have val := congrArg (q.comp R.mkQ) h
    rw [map_sum,LinearMap.comp_apply,eq,map_zero] at val
    simpa only [map_smul,LinearMap.comp_apply,x] using val
  have zero := LinearMap.mem_ker.mp hz.2
  simp only [C,combination,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    smul_add,Finset.sum_add_distrib,cancel,zero_add] at zero
  exact (hubLocalization_aux_short τ fix z zero).trans (Nat.mul_le_mul_left _ omitted)

end

-- The map T sums the vertex charges on each connected territory.
def hubLocalization_aux_test [Fintype E] (H : Hub E) {m : ℕ} (M : CliqueModel H.adjacency m)
    (W : BinarySpace E) (k D : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (T : hubLocalization_aux_ambient H →ₗ[𝔽₂] (A → 𝔽₂)) (I : Set (Nodes H.T)),
    let R := H.K₀.map T
    R ≤ ev A ∧ 4 * 2 ^ f k + finrank 𝔽₂ H.K₀ < Fintype.card A ∧
      layers (hubLocalization_aux_pairs (fun i ↦ R.mkQ (hubLocalization_aux_unit i))) ≤ layers W ∧ H.Enclosure M D I ∧
      ∀ z ∈ H.K₀, (support (T z)).ncard ≤ 2 * finrank 𝔽₂ H.K₀ → hubLocalization_aux_flag H z ⊆ I

theorem hubLocalization_aux_local [Fintype E] (H : Hub E) {m : ℕ} (M : CliqueModel H.adjacency m)
    (W : BinarySpace E) {k D : ℕ} (low : layers W ≤ k) (test : hubLocalization_aux_test H M W k D) :
    ∃ L ≤ H.K₀, finrank 𝔽₂ H.K₀ - finrank 𝔽₂ L ≤ f k ∧ (hubLocalization_aux_restrict H L).Local M D := by
  obtain ⟨A,inst,T,I,even,large,minor,enc,bound⟩ := test
  obtain ⟨L,sub,size,short⟩ := hubLocalization_aux_charges (H.K₀.map T) even
    (Submodule.finrank_map_le _ _) large (minor.trans low)
  let U := H.K₀ ⊓ L.comap T
  have onto : U.map T = L := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z,hz,rfl⟩
      exact hz.2
    intro y hy
    obtain ⟨z,hz,rfl⟩ := sub hy
    exact ⟨z,⟨hz,hy⟩,rfl⟩
  have ker : U ⊓ LinearMap.ker T = H.K₀ ⊓ LinearMap.ker T := by
    refine le_antisymm (inf_le_inf inf_le_left le_rfl) ?_
    intro z hz
    exact ⟨⟨hz.1,Submodule.mem_comap.mpr (by rw [LinearMap.mem_ker.mp hz.2]; exact L.zero_mem)⟩,hz.2⟩
  refine ⟨U,inf_le_left,?_,I,enc,?_⟩
  · have rk := Binary.finrank_map_add_finrank_inf_ker H.K₀ T
    have ru := Binary.finrank_map_add_finrank_inf_ker U T
    rw [onto,ker] at ru
    omega
  intro z hz
  have inside := bound z hz.1 (short _ hz.2)
  exact ⟨fun _ h ↦ inside (.inl h),fun j b hj live _ h ↦ inside (.inr ⟨j,b,hj,live,h⟩)⟩

end

section

open GraphicFrames

variable {E Θ : Type} [Fintype E] [Fintype Θ] (H : Hub E)
    {m : ℕ} (M : CliqueModel H.adjacency m)

-- The ordinary vertices of a branch are enlarged to contain all members
-- of its pin class in the retained block.
def hubLocalization_aux_rich (Q : Set E) :=
  ∀ i j, i ≠ j → ∃ b, (∃ u ∈ H.T b, Sum.inl u ∈ M.branch i) ∧
    (∃ v ∈ H.T b, Sum.inl v ∈ M.branch j) ∧ ∃ e ∈ Q, H.group (H.component e) = some b

omit [Fintype E] in
theorem hubLocalization_aux_three (groups : H.Groups) (b : H.B) : (H.T b).ncard ≤ 3 := by
  rcases groups.2.1 b with one|⟨x,y,ne,eq,_⟩|⟨ht,_⟩
  · omega
  · rw [eq,Set.ncard_pair ne]; decide
  exact ht.le

omit [Fintype E] in
theorem hubLocalization_aux_survival {Q : Set E} (groups : H.Groups) (rich : hubLocalization_aux_rich H M Q)
    {ω N : ℕ} {I} (enc : H.Enclosure M ω I) (large : 2*N + ω ≤ m) :
    N ≤ H.survivors Q I := by
  obtain ⟨B,sep,ord,j,miss⟩ := enc
  have old : Encloses M ∅ I B :=
    ⟨(largeCliquesForceGraphicFrame_aux_cutIff _ _ _).mpr sep,Set.empty_subset _,j,miss.symm⟩
  let D := {i | ¬ Disjoint (M.branch i) I}
  have small : D.ncard ≤ ω := ((enclosures _ M).1 I B old).trans ord
  have sum := Set.ncard_add_ncard_compl D
  rw [Nat.card_fin] at sum
  obtain ⟨s⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N ⊕ Fin N) ≤ Fintype.card ↥(Dᶜ : Set (Fin m)) by
      rw [Fintype.card_sum,Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      omega)
  let r := fun i ↦ (s i).val
  have inj : Injective r := Subtype.val_injective.comp s.injective
  have clean (i) : Disjoint (M.branch (r i)) I := by_contra (s i).property
  have get (i : Fin N) : ∃ b u, u ∈ H.T b ∧ Sum.inl u ∈ M.branch (r (.inl i)) ∧
      ∃ v ∈ H.T b, Sum.inl v ∈ M.branch (r (.inr i)) ∧ ∃ e ∈ Q, H.group (H.component e) = some b := by
    obtain ⟨b,⟨u,hu,left⟩,⟨v,hv,right⟩,marked⟩ :=
      rich (r (.inl i)) (r (.inr i)) (inj.ne (by simp))
    exact ⟨b,u,hu,left,v,hv,right,marked⟩
  choose b u hu left v hv right marked using get
  let hit (a) := {j | ¬ Disjoint (M.branch j) (Sum.inl '' H.T a)}
  have count (a) : (hit a).ncard ≤ 3 := (Signed.touched M.branch M.disjoint _).trans
    ((Set.ncard_image_le (H.T a).toFinite).trans (hubLocalization_aux_three H groups a))
  have first (i) : r (.inl i) ∈ hit (b i) :=
    Set.not_disjoint_iff.mpr ⟨_,left i,u i,hu i,rfl⟩
  have second (i) : r (.inr i) ∈ hit (b i) :=
    Set.not_disjoint_iff.mpr ⟨_,right i,v i,hv i,rfl⟩
  have uniq : Injective b := by
    intro i j eq
    by_contra ne
    have sub : r '' {Sum.inl i,Sum.inr i,Sum.inl j,Sum.inr j} ⊆ hit (b i) := by
      rintro _ ⟨x,hx,rfl⟩
      rcases hx with rfl|rfl|rfl|rfl
      · exact first i
      · exact second i
      · rw [eq]; exact first j
      · rw [eq]; exact second j
    have bound := (Set.ncard_le_ncard sub).trans (count _)
    rw [Set.ncard_image_of_injective _ inj,Set.ncard_insert_of_notMem (by simp [ne]),
      Set.ncard_insert_of_notMem (by simp [ne]),Set.ncard_pair (by simp)] at bound
    contradiction
  have h := Set.ncard_range_of_injective uniq
  rw [Nat.card_fin] at h
  rw [← h,Hub.survivors]
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨i,rfl⟩
  have ne : u i ≠ v i := fun e ↦ Set.disjoint_left.mp
    (M.disjoint (inj.ne (show Sum.inl i ≠ Sum.inr i by simp))) (left i) (e.symm ▸ right i)
  refine ⟨?_,marked i⟩
  rw [← Set.ncard_pair ne]
  exact Set.ncard_le_ncard (Set.insert_subset ⟨hu i,Set.disjoint_left.mp (clean _) (left i)⟩
    (Set.singleton_subset_iff.mpr ⟨hv i,Set.disjoint_left.mp (clean _) (right i)⟩))

end

section

open Shared.Terminal

variable {E C O : Type} [Fintype E] [Fintype C] [Fintype O]
    {X : BinarySpace E} {p : E → C}

-- Shear each private summand separately. The public part of a column is
-- then the reading of a private dependency in its own component.
def hubLocalization_aux_block (p : E → C) (j : C) := Device.keep (p ⁻¹' {j})

omit [Fintype E] [Fintype C] in
theorem hubLocalization_aux_blockEntry (p : E → C) (j : C) (x : E → 𝔽₂) (e) :
    hubLocalization_aux_block p j x e = if p e = j then x e else 0 := by
  by_cases h : p e = j <;> simp [hubLocalization_aux_block,Device.keep,h]

omit [Fintype E] in
theorem hubLocalization_aux_assemble (p : E → C) (x : E → 𝔽₂) : ∑ j, hubLocalization_aux_block p j x = x := by
  funext e
  simp [Finset.sum_apply,hubLocalization_aux_blockEntry]

omit [Fintype E] in
private theorem hubLocalization_aux_shear (split : Clique.Independent X p) :
    ∃ q : (E → 𝔽₂) →ₗ[𝔽₂] (E → 𝔽₂),
      (∀ x, q x ∈ X) ∧ (∀ x ∈ X, q x = x) ∧
      ∀ e, support (q (hubLocalization_aux_unit e)) ⊆ p ⁻¹' {p e} := by
  obtain ⟨f,hf⟩ := (LinearMap.id : X →ₗ[𝔽₂] X).exists_extend
  let P := X.subtype.comp f
  have fix (x) (hx : x ∈ X) : P x = x :=
    congrArg Subtype.val (DFunLike.congr_fun hf (⟨x,hx⟩ : X))
  let q := ∑ j, (hubLocalization_aux_block p j).comp (P.comp (hubLocalization_aux_block p j))
  refine ⟨q,?_,?_,?_⟩
  · intro x
    unfold q
    rw [LinearMap.sum_apply]
    exact X.sum_mem fun i _ ↦ split {i} _ (f _).property
  · intro x hx
    have id (j) : hubLocalization_aux_block p j (P (hubLocalization_aux_block p j x)) = hubLocalization_aux_block p j x := by
      rw [fix (hubLocalization_aux_block p j x) (split {j} x hx)]
      ext e
      by_cases h : p e = j <;> simp [hubLocalization_aux_blockEntry,h]
    simp only [q,LinearMap.sum_apply,LinearMap.comp_apply,id,hubLocalization_aux_assemble]
  intro e
  have eq : q (hubLocalization_aux_unit e) = hubLocalization_aux_block p (p e) (P (hubLocalization_aux_block p (p e) (hubLocalization_aux_unit e))) := by
    unfold q
    rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem (p e) (Finset.mem_univ _)]
    · rfl
    intro i _ ne
    have zero : hubLocalization_aux_block p i (hubLocalization_aux_unit e) = 0 := by
      ext a
      by_cases h : a = e
      · simp [hubLocalization_aux_blockEntry,h,ne.symm]
      simp [hubLocalization_aux_blockEntry,hubLocalization_aux_unit,Pi.single_eq_of_ne h]
    rw [LinearMap.comp_apply,LinearMap.comp_apply,zero,map_zero,map_zero]
  rw [eq]
  exact Set.support_indicator_subset

private abbrev hubLocalization_aux_code (X : BinarySpace E) :=
  (Module.finBasis 𝔽₂ ((E → 𝔽₂) ⧸ X)).equivFun

def hubLocalization_aux_privateMap (X : BinarySpace E) (p : E → C) :=
  LinearMap.pi (fun j ↦ (hubLocalization_aux_code X).toLinearMap.comp (X.mkQ.comp (hubLocalization_aux_block p j)))

theorem hubLocalization_aux_privateKer (split : Clique.Independent X p) :
    LinearMap.ker (hubLocalization_aux_privateMap X p) = X := by
  ext x
  rw [LinearMap.mem_ker]
  have eq (i) : hubLocalization_aux_privateMap X p x i = 0 ↔ hubLocalization_aux_block p i x ∈ X := by
    change hubLocalization_aux_code X (X.mkQ (hubLocalization_aux_block p i x)) = 0 ↔ _
    rw [map_eq_zero_iff _ (hubLocalization_aux_code X).injective,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · intro h
    rw [← hubLocalization_aux_assemble p x]
    exact X.sum_mem fun i _ ↦ (eq i).mp (congrFun h i)
  intro hx
  exact funext fun i ↦ (eq i).mpr (split {i} x hx)

omit [Fintype C] in
theorem hubLocalization_aux_privateCell (X : BinarySpace E) (p : E → C) (e : E) (i : C) (ne : p e ≠ i) :
    hubLocalization_aux_privateMap X p (hubLocalization_aux_unit e) i = 0 := by
  have zero : hubLocalization_aux_block p i (hubLocalization_aux_unit e) = 0 := by
    ext a
    by_cases h : a = e
    · simp [hubLocalization_aux_blockEntry,h,ne]
    simp [hubLocalization_aux_blockEntry,hubLocalization_aux_unit,Pi.single_eq_of_ne h]
  change hubLocalization_aux_code X (X.mkQ (hubLocalization_aux_block p i (hubLocalization_aux_unit e))) = 0
  rw [zero,map_zero,map_zero]

end

section

open Shared.Terminal

variable {E C W : Type} [Fintype E] [AddCommGroup W] [Module 𝔽₂ W]

theorem hubLocalization_aux_columnMap (m : (E → 𝔽₂) →ₗ[𝔽₂] W) :
    combination (fun e ↦ m (hubLocalization_aux_unit e)) = m := by
  apply LinearMap.ext
  intro x
  simp only [combination,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    ← map_smul,← map_sum]
  have eq : ∑ e, x e • hubLocalization_aux_unit e = x := by ext; simp [hubLocalization_aux_unit,Finset.sum_apply,Pi.single_apply]
  rw [eq]

theorem hubLocalization_aux_connectedParts (p : E → C) (m : (E → 𝔽₂) →ₗ[𝔽₂] W)
    (part : ∀ j, Clique.Component (LinearMap.ker m) (p ⁻¹' {j})) :
    ConnectedParts p (fun e ↦ m (hubLocalization_aux_unit e)) := by
  intro j A ha hb
  obtain ⟨a,ha,e⟩ := ha
  obtain ⟨b,hb,f⟩ := hb
  by_contra! no
  let R := (p ⁻¹' {j}) ∩ A
  have value (x : E → 𝔽₂) : m x = ∑ i with x i ≠ 0, m (hubLocalization_aux_unit i) :=
    (DFunLike.congr_fun (hubLocalization_aux_columnMap m).symm x).trans (largeCliquesForceGraphicFrame_aux_value _ _)
  have split : Clique.ClosedOn (LinearMap.ker m) R := by
    intro x hx
    have vanish := LinearMap.mem_ker.mp ((part j).2.1 x hx)
    let T := Finset.univ.filter (fun i ↦ (p ⁻¹' {j}).indicator x i ≠ 0)
    have dep : Dependency p (fun i ↦ m (hubLocalization_aux_unit i)) j T :=
      ⟨fun _ h ↦ Set.support_indicator_subset (Finset.mem_filter.mp h).2,(value _).symm.trans vanish⟩
    have id : Finset.univ.filter (fun i ↦ R.indicator x i ≠ 0) = T.filter (· ∈ A) := by
      ext i
      by_cases h : i ∈ A <;> simp [T,R,h,Set.indicator]
    rw [LinearMap.mem_ker,value,id]
    exact no T dep
  have all := (part j).2.2 R Set.inter_subset_left ⟨a,e,ha⟩ split
  exact hb (show b ∈ R from all.symm ▸ (show b ∈ p ⁻¹' {j} from f)).2

theorem hubLocalization_aux_sumWord (m : (E → 𝔽₂) →ₗ[𝔽₂] W) (S : Finset E) :
    ∑ e ∈ S, m (hubLocalization_aux_unit e) = m ((S : Set E).indicator 1) := by
  let z := (S : Set E).indicator (1 : E → 𝔽₂)
  have eq : Finset.univ.filter (fun e ↦ z e ≠ 0) = S := by ext; simp [z]
  exact (congrArg (fun T ↦ ∑ e ∈ T, m (hubLocalization_aux_unit e)) eq.symm).trans
    ((largeCliquesForceGraphicFrame_aux_value _ z).symm.trans (DFunLike.congr_fun (hubLocalization_aux_columnMap m) z))

end

section

open Shared.Terminal

variable {E C O : Type} [Fintype E] [Fintype C] [Fintype O] {a : ℕ}

-- Folded private equations and the two readings on their solution space.
private structure hubLocalization_aux_Data (E C O : Type) [Fintype E] [Fintype O] (a : ℕ) where
  X : BinarySpace E
  p : E → C
  onto : Surjective p
  split : Clique.Independent X p
  part : ∀ j, Clique.Component X (p ⁻¹' {j})
  f : (E → 𝔽₂) →ₗ[𝔽₂] (O → 𝔽₂)
  g : (E → 𝔽₂) →ₗ[𝔽₂] Cliques.Bits a
  parity : Cliques.Bits a →ₗ[𝔽₂] 𝔽₂
  even : ∀ x ∈ X, (∑ i, f x i) + parity (g x) = 0

variable (D : hubLocalization_aux_Data E C O a)

private abbrev hubLocalization_aux_cell (j : C) := Pair.onSet D.X (D.p ⁻¹' {j})

private def hubLocalization_aux_contacts (j : C) := Clique.contacts (hubLocalization_aux_cell D j) D.f

private abbrev hubLocalization_aux_visible := {j : C // (hubLocalization_aux_contacts D j).Nonempty}

private def hubLocalization_aux_group (j : C) : Option (hubLocalization_aux_visible D) :=
  if h : (hubLocalization_aux_contacts D j).Nonempty then some ⟨j,h⟩ else none

omit [Fintype C] in
private theorem hubLocalization_aux_tag (j : C) (b : hubLocalization_aux_visible D) : hubLocalization_aux_group D j = some b ↔ j = b.val := by
  constructor
  · intro h
    unfold hubLocalization_aux_group at h
    split at h
    · exact congrArg Subtype.val (Option.some.inj h)
    contradiction
  rintro rfl
  exact dite_eq_left b.property

private abbrev hubLocalization_aux_room :=
  ((O → 𝔽₂) × Cliques.Bits a) × (C → Cliques.Bits (finrank 𝔽₂ ((E → 𝔽₂) ⧸ D.X)))

private def hubLocalization_aux_lift (q : (E → 𝔽₂) →ₗ[𝔽₂] (E → 𝔽₂)) : (E → 𝔽₂) →ₗ[𝔽₂] hubLocalization_aux_room D :=
  ((D.f.prod D.g).comp q).prod (hubLocalization_aux_privateMap D.X D.p)

private abbrev hubLocalization_aux_make (q : (E → 𝔽₂) →ₗ[𝔽₂] (E → 𝔽₂)) (V : BinarySpace E) : Hub E where
  O := O
  a := a
  parity := D.parity
  C := C
  component := D.p
  onto := D.onto
  dim := fun _ ↦ finrank 𝔽₂ ((E → 𝔽₂) ⧸ D.X)
  column := fun e ↦ hubLocalization_aux_lift D q (hubLocalization_aux_unit e)
  K₀ := (Binary.dual V).map (hubLocalization_aux_lift D q)
  B := hubLocalization_aux_visible D
  group := hubLocalization_aux_group D

private def hubLocalization_aux_sheared (q : (E → 𝔽₂) →ₗ[𝔽₂] (E → 𝔽₂)) :=
  (∀ x, q x ∈ D.X) ∧ (∀ x ∈ D.X, q x = x) ∧
    ∀ e, support (q (hubLocalization_aux_unit e)) ⊆ D.p ⁻¹' {D.p e}

variable (q : (E → 𝔽₂) →ₗ[𝔽₂] (E → 𝔽₂)) (V : BinarySpace E)

private theorem hubLocalization_aux_onCell (sh : hubLocalization_aux_sheared D q) (j : C) (x) (hx : x ∈ hubLocalization_aux_cell D j) :
    hubLocalization_aux_lift D q x = ((D.f x,D.g x),0) := by
  have mem := (Pair.mem_onSet.mp hx).1
  have priv : hubLocalization_aux_privateMap D.X D.p x = 0 :=
    LinearMap.mem_ker.mp (by rw [hubLocalization_aux_privateKer D.split]; exact mem)
  exact Prod.ext (congrArg (D.f.prod D.g) (sh.2.1 x mem)) priv

private theorem hubLocalization_aux_system :
    largeCliquesForceGraphicFrame_aux_private (hubLocalization_aux_make D q V) = D.X ∧ largeCliquesForceGraphicFrame_aux_public (hubLocalization_aux_make D q V) = D.f.comp q := by
  constructor
  · change LinearMap.ker (combination (fun e ↦ hubLocalization_aux_privateMap D.X D.p (hubLocalization_aux_unit e))) = D.X
    rw [hubLocalization_aux_columnMap,hubLocalization_aux_privateKer D.split]
  change (LinearMap.fst 𝔽₂ _ _).comp ((LinearMap.fst 𝔽₂ _ _).comp (combination
    (fun e ↦ hubLocalization_aux_lift D q (hubLocalization_aux_unit e)))) = _
  rw [hubLocalization_aux_columnMap]
  rfl

private theorem hubLocalization_aux_contactEq (sh : hubLocalization_aux_sheared D q) (j : C) :
    (hubLocalization_aux_make D q V).contact j = hubLocalization_aux_contacts D j := by
  refine (largeCliquesForceGraphicFrame_aux_contact (hubLocalization_aux_make D q V) j).symm.trans ?_
  change Clique.contacts (Pair.onSet (largeCliquesForceGraphicFrame_aux_private (hubLocalization_aux_make D q V)) (D.p ⁻¹' {j}))
    (largeCliquesForceGraphicFrame_aux_public (hubLocalization_aux_make D q V)) = _
  rw [(hubLocalization_aux_system D q V).1,(hubLocalization_aux_system D q V).2]
  have eq : (hubLocalization_aux_cell D j).map (D.f.comp q) = (hubLocalization_aux_cell D j).map D.f := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,congrArg D.f (sh.2.1 x (Pair.mem_onSet.mp hx).1).symm⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,congrArg D.f (sh.2.1 x (Pair.mem_onSet.mp hx).1)⟩
  exact congrArg Relations.live eq

end

section

open Shared.Terminal

variable {E C O : Type} [Fintype E] [Fintype C] [Fintype O] {a : ℕ}
    (D : hubLocalization_aux_Data E C O a) (q : (E → 𝔽₂) →ₗ[𝔽₂] (E → 𝔽₂)) (V : BinarySpace E)

private def hubLocalization_aux_equations := D.X ⊓ LinearMap.ker D.f ⊓ LinearMap.ker D.g

private theorem hubLocalization_aux_kernel (sh : hubLocalization_aux_sheared D q) :
    LinearMap.ker (hubLocalization_aux_lift D q) = hubLocalization_aux_equations D := by
  ext x
  have priv : hubLocalization_aux_privateMap D.X D.p x = 0 ↔ x ∈ D.X := by
    rw [← LinearMap.mem_ker,hubLocalization_aux_privateKer D.split]
  constructor
  · intro hx
    have eq : ((D.f (q x),D.g (q x)),hubLocalization_aux_privateMap D.X D.p x) = 0 := LinearMap.mem_ker.mp hx
    have mem := priv.mp (congrArg Prod.snd eq)
    rw [sh.2.1 _ mem] at eq
    exact ⟨⟨mem,LinearMap.mem_ker.mpr (congrArg (fun t ↦ t.1.1) eq)⟩,
      LinearMap.mem_ker.mpr (congrArg (fun t ↦ t.1.2) eq)⟩
  rintro ⟨⟨hx,hf⟩,hg⟩
  apply LinearMap.mem_ker.mpr
  change ((D.f (q x),D.g (q x)),hubLocalization_aux_privateMap D.X D.p x) = 0
  rw [sh.2.1 _ hx,LinearMap.mem_ker.mp hf,LinearMap.mem_ker.mp hg,priv.mpr hx]
  rfl

private theorem hubLocalization_aux_presentation {d : ℕ} (sh : hubLocalization_aux_sheared D q) (ha : a ≤ d)
    (le : hubLocalization_aux_equations D ≤ Binary.dual V)
    (rank : finrank 𝔽₂ (Binary.dual V) ≤ finrank 𝔽₂ (hubLocalization_aux_equations D) + d) :
    (hubLocalization_aux_make D q V).Presentation V d := by
  have ker := hubLocalization_aux_kernel D q sh
  have combined : combination (hubLocalization_aux_make D q V).column = hubLocalization_aux_lift D q := hubLocalization_aux_columnMap _
  have dual : Binary.dual (gainBalancingAtLargeCliqueModel_aux_rows (hubLocalization_aux_make D q V).column) ≤ Binary.dual V := by
    rw [gainBalancingAtLargeCliqueModel_aux_dual,combined]
    exact ker.le.trans le
  have sub : V ≤ gainBalancingAtLargeCliqueModel_aux_rows (hubLocalization_aux_make D q V).column := by
    have rev := Binary.dual_antitone dual
    rwa [Binary.dual_dual,Binary.dual_dual] at rev
  refine ⟨ha,?_,?_,?_,hubLocalization_aux_privateCell D.X D.p,?_,?_⟩
  · change finrank 𝔽₂ ((Binary.dual V).map (hubLocalization_aux_lift D q)) ≤ d
    have r := Binary.finrank_map_add_finrank_inf_ker (Binary.dual V) (hubLocalization_aux_lift D q)
    rw [ker,inf_eq_right.mpr le] at r
    omega
  · have rep := gainBalancingAtLargeCliqueModel_aux_mod _ _ sub
    rw [combined] at rep
    exact rep
  · exact hubLocalization_aux_connectedParts D.p (hubLocalization_aux_privateMap D.X D.p)
      (fun i ↦ by rw [hubLocalization_aux_privateKer D.split]; exact D.part i)
  · intro e
    refine Set.Subset.trans ?_ (hubLocalization_aux_contactEq D q V sh (D.p e)).ge
    intro u live
    exact ⟨_,⟨q (hubLocalization_aux_unit e),Pair.mem_onSet.mpr ⟨sh.1 _,sh.2.2 _⟩,rfl⟩,live⟩
  intro e
  exact D.even _ (sh.1 (hubLocalization_aux_unit e))

private theorem hubLocalization_aux_groupContacts (sh : hubLocalization_aux_sheared D q) (b : hubLocalization_aux_visible D) :
    (hubLocalization_aux_make D q V).T b = hubLocalization_aux_contacts D b.val := by
  ext u
  constructor
  · rintro ⟨j,h,hu⟩
    have eq := (hubLocalization_aux_tag D j b).mp h
    exact ((hubLocalization_aux_contactEq D q V sh j).trans (congrArg (hubLocalization_aux_contacts D) eq)).le hu
  intro hu
  exact ⟨b.val,(hubLocalization_aux_tag D _ _).mpr rfl,(hubLocalization_aux_contactEq D q V sh b.val).ge hu⟩

end

section

open Shared.Terminal

variable {E C O : Type} [Fintype E] [Fintype C] [Fintype O] {a : ℕ}
    (D : hubLocalization_aux_Data E C O a) (q : (E → 𝔽₂) →ₗ[𝔽₂] (E → 𝔽₂)) (V : BinarySpace E)

private theorem hubLocalization_aux_fromWord (sh : hubLocalization_aux_sheared D q) (b : hubLocalization_aux_visible D) (x)
    (elem : Pair.Elementary (hubLocalization_aux_cell D b.val) x) :
    (hubLocalization_aux_make D q V).Reads b (D.f x,D.g x) := by
  let H := hubLocalization_aux_make D q V
  have mem : Pair.Elementary (largeCliquesForceGraphicFrame_aux_on H b.val) x := by
    change Pair.Elementary (Pair.onSet (largeCliquesForceGraphicFrame_aux_private (hubLocalization_aux_make D q V)) (D.p ⁻¹' {b.val})) x
    rw [(hubLocalization_aux_system D q V).1]
    exact elem
  have read := (largeCliquesForceGraphicFrame_aux_read H b.val b ((hubLocalization_aux_tag D _ _).mpr rfl) x mem).1
  have eq : combination H.column x = ((D.f x,D.g x),0) :=
    (DFunLike.congr_fun (hubLocalization_aux_columnMap (hubLocalization_aux_lift D q)) x).trans (hubLocalization_aux_onCell D q sh _ x elem.1)
  rw [eq] at read
  exact read

private theorem hubLocalization_aux_toWord (j : C) (S : Finset E) :
    Dependency D.p (hubLocalization_aux_make D q V).priv j S ↔
      (S : Set E).indicator (1 : E → 𝔽₂) ∈ hubLocalization_aux_cell D j := by
  let x := (S : Set E).indicator (1 : E → 𝔽₂)
  have eq : ∑ e ∈ S, (hubLocalization_aux_make D q V).priv e = hubLocalization_aux_privateMap D.X D.p x :=
    hubLocalization_aux_sumWord _ _
  rw [hubLocalization_aux_cell,Pair.mem_onSet,Dependency,eq,← LinearMap.mem_ker,hubLocalization_aux_privateKer D.split]
  have supp : support x = (S : Set E) := by ext; simp [x]
  exact and_comm.trans (and_congr_right fun _ ↦ by
    change (∀ e ∈ S, D.p e = j) ↔ support x ⊆ D.p ⁻¹' {j}
    rw [supp]; rfl)

private theorem hubLocalization_aux_readWord (sh : hubLocalization_aux_sheared D q) (j : C) (S : Finset E)
    (dep : Dependency D.p (hubLocalization_aux_make D q V).priv j S) :
    (hubLocalization_aux_make D q V).reading S =
      (D.f ((S : Set E).indicator 1),D.g ((S : Set E).indicator 1)) :=
  congrArg Prod.fst ((hubLocalization_aux_sumWord (hubLocalization_aux_lift D q) S).trans
    (hubLocalization_aux_onCell D q sh j _ ((hubLocalization_aux_toWord D q V j S).mp dep)))

private theorem hubLocalization_aux_element (sh : hubLocalization_aux_sheared D q) (b : hubLocalization_aux_visible D)
    (u : O → 𝔽₂) (h : Cliques.Bits a) (read : (hubLocalization_aux_make D q V).Reads b (u,h)) :
    ∃ x, Pair.Elementary (hubLocalization_aux_cell D b.val) x ∧ D.f x = u ∧ D.g x = h := by
  obtain ⟨j,S,tag,⟨dep,ne,min⟩,eq⟩ := read
  have id : (j : C) = b.val := (hubLocalization_aux_tag D _ _).mp tag
  let x := (S : Set E).indicator (1 : E → 𝔽₂)
  have small : support x = (S : Set E) := by ext; simp [x]
  have val : (D.f x,D.g x) = (u,h) := (hubLocalization_aux_readWord D q V sh j S dep).symm.trans eq
  refine ⟨x,?_,Prod.mk.inj val⟩
  rw [← id]
  obtain ⟨e,he⟩ := ne
  refine ⟨(hubLocalization_aux_toWord D q V j S).mp dep,fun zero ↦ ?_,?_⟩
  · simpa [x,he,Set.indicator] using congrFun zero e
  intro y hy ny incl
  let T := Finset.univ.filter (fun i ↦ y i ≠ 0)
  have iff (i) : i ∈ T ↔ i ∈ support y := by simp [T]
  have word : (T : Set E).indicator (1 : E → 𝔽₂) = y := by
    ext i
    by_cases hi : y i = 0
    · simp [T,hi]
    simp [T,Relations.nz_one hi]
  have dep' : Dependency D.p (hubLocalization_aux_make D q V).priv j T :=
    (hubLocalization_aux_toWord D q V j T).mpr (word.symm ▸ hy)
  obtain ⟨a,ha⟩ := Function.ne_iff.mp ny
  rw [small] at incl ⊢
  exact fun i hi ↦ (iff i).mp (by_contra fun no ↦ min T
    ⟨fun j hj ↦ incl ((iff j).mp hj),fun s ↦ no (s hi)⟩ ⟨a,(iff a).mpr ha⟩ dep')

end

section

open Shared.Terminal

variable {E C O : Type} [Fintype E] [Fintype C] [Fintype O] {a : ℕ}
    (D : hubLocalization_aux_Data E C O a) (q : (E → 𝔽₂) →ₗ[𝔽₂] (E → 𝔽₂)) (V : BinarySpace E)

private def hubLocalization_aux_readings :=
  (∀ j, (hubLocalization_aux_contacts D j).ncard ≤ 3) ∧
  (∀ j, ∀ x, Pair.Elementary (hubLocalization_aux_cell D j) x → D.f x = 0 ∨
    (∃ u v, u ≠ v ∧ D.f x = Cliques.pair u v ∧ D.g x = 0) ∨
    (∃ v, D.f x = hubLocalization_aux_unit v ∧ D.parity (D.g x) = 1)) ∧
  (∀ j, ∀ u ∈ hubLocalization_aux_contacts D j, ∀ v ∈ hubLocalization_aux_contacts D j, u ≠ v →
    ∃ x, Pair.Elementary (hubLocalization_aux_cell D j) x ∧ D.f x = Cliques.pair u v ∧ D.g x = 0) ∧
  (∀ j, ∀ x, Pair.Elementary (hubLocalization_aux_cell D j) x → ∀ u, D.f x = hubLocalization_aux_unit u →
    ∀ v ∈ hubLocalization_aux_contacts D j, ∃ y, Pair.Elementary (hubLocalization_aux_cell D j) y ∧ D.f y = hubLocalization_aux_unit v ∧ D.g y = D.g x) ∧
  ∀ j, (hubLocalization_aux_contacts D j).ncard = 3 → ∀ y h,
    (∃ x ∈ hubLocalization_aux_cell D j, D.f x = y ∧ D.g x = h) ↔ y ∈ ev O ∧ support y ⊆ hubLocalization_aux_contacts D j ∧ h = 0

private theorem hubLocalization_aux_star (sh : hubLocalization_aux_sheared D q) (ok : hubLocalization_aux_readings D)
    (b : hubLocalization_aux_visible D) (size : (hubLocalization_aux_contacts D b.val).ncard = 3) : (hubLocalization_aux_make D q V).Star b := by
  refine ⟨b.val,fun j ↦ hubLocalization_aux_tag D j b,?_⟩
  intro y h
  rw [hubLocalization_aux_groupContacts D q V sh b,← ok.2.2.2.2 b.val size]
  constructor
  · rintro ⟨S,dep,val⟩
    exact ⟨_,(hubLocalization_aux_toWord D q V _ S).mp dep,Prod.mk.inj ((hubLocalization_aux_readWord D q V sh _ S dep).symm.trans val)⟩
  rintro ⟨x,hx,rfl,rfl⟩
  let S := Finset.univ.filter (fun e ↦ x e ≠ 0)
  have eq : (S : Set E).indicator (1 : E → 𝔽₂) = x := by
    ext e
    by_cases ne : x e = 0
    · simp [S,ne]
    simp [S,Relations.nz_one ne]
  have dep := (hubLocalization_aux_toWord D q V b.val S).mpr (eq.symm ▸ hx)
  exact ⟨S,dep,by rw [hubLocalization_aux_readWord D q V sh b.val S dep,eq]⟩

private theorem hubLocalization_aux_groups (sh : hubLocalization_aux_sheared D q) (ok : hubLocalization_aux_readings D) :
    (hubLocalization_aux_make D q V).Groups := by
  refine ⟨?_,?_,?_⟩
  · intro j
    change hubLocalization_aux_group D j = none ↔ _
    rw [hubLocalization_aux_contactEq D q V sh j]
    by_cases h : (hubLocalization_aux_contacts D j).Nonempty
    · simp [hubLocalization_aux_group,h,h.ne_empty]
    simp [hubLocalization_aux_group,Set.not_nonempty_iff_eq_empty.mp h]
  · intro b
    have eq := hubLocalization_aux_groupContacts D q V sh b
    have lo := (Set.ncard_pos (Set.toFinite _)).mpr b.property
    have hi := ok.1 b.val
    rw [eq]
    by_cases one : (hubLocalization_aux_contacts D b.val).ncard = 1
    · exact .inl one
    by_cases three : (hubLocalization_aux_contacts D b.val).ncard = 3
    · exact .inr (.inr ⟨three,hubLocalization_aux_star D q V sh ok b three⟩)
    obtain ⟨u,v,ne,uv⟩ := Set.ncard_eq_two.mp (show (hubLocalization_aux_contacts D b.val).ncard = 2 by omega)
    have hu : u ∈ hubLocalization_aux_contacts D b.val := by rw [uv]; simp
    have hv : v ∈ hubLocalization_aux_contacts D b.val := by rw [uv]; simp
    obtain ⟨x,hx,pair,zero⟩ := ok.2.2.1 _ u hu v hv ne
    have through := hubLocalization_aux_fromWord D q V sh b x hx
    rw [pair,zero] at through
    refine .inr (.inl ⟨u,v,ne,eq.trans uv,through,?_⟩)
    intro h _
    have move (l r : O) (hr : r ∈ hubLocalization_aux_contacts D b.val)
        (read : (hubLocalization_aux_make D q V).Reads b (hubLocalization_aux_unit l,h)) : (hubLocalization_aux_make D q V).Reads b (hubLocalization_aux_unit r,h) := by
      obtain ⟨w,hw,one,val⟩ := hubLocalization_aux_element D q V sh b _ _ read
      obtain ⟨z,hz,other,same⟩ := ok.2.2.2.1 _ w hw l one r hr
      have e := hubLocalization_aux_fromWord D q V sh b z hz
      rwa [other,same,val] at e
    exact ⟨move u v hv,move v u hu⟩
  intro b y h read
  obtain ⟨x,hx,rfl,rfl⟩ := hubLocalization_aux_element D q V sh b _ _ read
  exact ok.2.1 b.val x hx

end

section

open Shared.Terminal

variable {E Θ : Type} [Fintype E] [Fintype Θ] {k : ℕ}
    {X : BinarySpace E} {t : E → E} {r : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)}
    {g : (E → 𝔽₂) →ₗ[𝔽₂] Cliques.Bits k} {R Y : Set Θ}
    (vis : Clique.Visible X t r g R Y)

private abbrev hubLocalization_aux_iso (Y : Set Θ) (k : ℕ) := (Module.finBasis 𝔽₂ (Clique.Hub Y k)).equivFun

private def hubLocalization_aux_parity (Y : Set Θ) (k : ℕ) : Cliques.Bits (finrank 𝔽₂ (Clique.Hub Y k)) →ₗ[𝔽₂] 𝔽₂ :=
  (∑ y, (LinearMap.proj y : (Y → 𝔽₂) →ₗ[𝔽₂] 𝔽₂)).comp
    ((LinearMap.fst 𝔽₂ _ _).comp (hubLocalization_aux_iso Y k).symm.toLinearMap)

private theorem hubLocalization_aux_sumSplit (z : Θ → 𝔽₂) (dis : Disjoint R Y) (sub : support z ⊆ R ∪ Y) :
    (∑ v : R, z v.val) + (∑ v : Y, z v.val) = ∑ v, z v := by
  have sum (U : Set Θ) : ∑ v : U, z v.val = ∑ v ∈ U.toFinset, z v := by
    exact Finset.sum_bij' (fun v _ ↦ v.val) (fun v h ↦ ⟨v,Set.mem_toFinset.mp h⟩)
      (fun v _ ↦ Set.mem_toFinset.mpr v.property) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [sum,sum,← Finset.sum_union (show Disjoint R.toFinset Y.toFinset from
    Finset.disjoint_left.mpr fun _ h k ↦ Set.disjoint_left.mp dis
      (Set.mem_toFinset.mp h) (Set.mem_toFinset.mp k))]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  exact fun i _ out ↦ by_contra fun nz ↦ out (Finset.mem_union.mpr
    ((sub nz).imp Set.mem_toFinset.mpr Set.mem_toFinset.mpr))

def hubLocalization_aux_foldData (v : Clique.Visible X t r g R Y) :
    hubLocalization_aux_Data E (Set.range t) R (finrank 𝔽₂ (Clique.Hub Y k)) where
  X := X
  p := Set.rangeFactorization t
  onto := Set.rangeFactorization_surjective
  split := by
    intro A x hx
    have eq : Set.rangeFactorization t ⁻¹' A = t ⁻¹' (Subtype.val '' A) := by
      ext e
      exact ⟨fun h ↦ ⟨_,h,rfl⟩,fun ⟨j,hj,h⟩ ↦ show Set.rangeFactorization t e ∈ A from
        (show j = Set.rangeFactorization t e from Subtype.ext h) ▸ hj⟩
    rw [eq]
    exact v.pieces.1 _ x hx
  part := by
    rintro ⟨_,e,rfl⟩
    rw [show Set.rangeFactorization t ⁻¹' {⟨t e,e,rfl⟩} = t ⁻¹' {t e} by
      ext i; exact Subtype.ext_iff]
    exact v.pieces.2 e
  f := (Binary.restrictCoords 𝔽₂ R).comp r
  g := (hubLocalization_aux_iso Y k).toLinearMap.comp (((Binary.restrictCoords 𝔽₂ Y).comp r).prod g)
  parity := hubLocalization_aux_parity Y k
  even := by
    intro x hx
    change (∑ i : R, r x i.val) + hubLocalization_aux_parity Y k (hubLocalization_aux_iso Y k (Clique.hub Y r g x)) = 0
    simpa only [hubLocalization_aux_parity,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,LinearMap.fst_apply,LinearMap.sum_apply,LinearMap.proj_apply,
      Clique.hub] using (hubLocalization_aux_sumSplit (r x) v.apart (v.live x hx)).trans (v.even x hx)

include vis in
private theorem hubLocalization_aux_foldCell (j : Set.range t) :
    hubLocalization_aux_cell (hubLocalization_aux_foldData vis) j = Clique.privateSpace X t j.val := by
  have eq : Set.rangeFactorization t ⁻¹' {j} = t ⁻¹' {j.val} := by
    ext i; exact Subtype.ext_iff
  change Pair.onSet X (Set.rangeFactorization t ⁻¹' {j}) = _
  rw [eq]
  rfl

include vis in
private theorem hubLocalization_aux_foldContact (j : Set.range t) (u : R) :
    u ∈ hubLocalization_aux_contacts (hubLocalization_aux_foldData vis) j ↔ u.val ∈ Clique.sees X t r R j.val := by
  rw [hubLocalization_aux_contacts,hubLocalization_aux_foldCell]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,live⟩
    exact ⟨⟨_,⟨x,hx,rfl⟩,live⟩,u.property⟩
  rintro ⟨⟨_,⟨x,hx,rfl⟩,live⟩,_⟩
  exact ⟨_,⟨x,hx,rfl⟩,live⟩

end

section

open Shared.Terminal

variable {E Θ : Type} [Fintype E] [Fintype Θ] {k : ℕ}
    {X : BinarySpace E} {t : E → E} {r : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)}
    {g : (E → 𝔽₂) →ₗ[𝔽₂] Cliques.Bits k} {R Y : Set Θ}
    (vis : Clique.Visible X t r g R Y)

include vis

private theorem hubLocalization_aux_contactSize (j : Set.range t) :
    (hubLocalization_aux_contacts (hubLocalization_aux_foldData vis) j).ncard ≤ (Clique.sees X t r R j.val).ncard :=
  Set.ncard_le_ncard_of_injOn Subtype.val
    (fun u hu ↦ (hubLocalization_aux_foldContact vis j u).mp hu) Subtype.val_injective.injOn

private theorem hubLocalization_aux_pairRead (x) (u v : R) (eq : r x = Relations.pair u.val v.val) (zero : g x = 0) :
    (hubLocalization_aux_foldData vis).f x = Cliques.pair u v ∧ (hubLocalization_aux_foldData vis).g x = 0 := by
  constructor
  · ext i
    change r x i.val = _
    rw [eq]
    simp [Relations.pair,Cliques.pair,Pi.single_apply,Subtype.ext_iff]
  have none : Clique.hub Y r g x = 0 := by
    refine Prod.ext ?_ zero
    funext y
    change r x y.val = 0
    have ne (w : R) : y.val ≠ w.val := fun e ↦
      Set.disjoint_left.mp vis.apart w.property (e ▸ y.property)
    rw [eq]
    simp [Relations.pair,Pi.single_eq_of_ne (ne u),Pi.single_eq_of_ne (ne v)]
  change hubLocalization_aux_iso Y k (Clique.hub Y r g x) = 0
  rw [none,map_zero]

private theorem hubLocalization_aux_oneRead (x) (u : R) :
    (hubLocalization_aux_foldData vis).f x = hubLocalization_aux_unit u ↔ Clique.Single R u.val (r x) := by
  constructor
  · intro eq
    refine ⟨u.property,?_⟩
    ext i
    by_cases hi : i ∈ R
    · rw [Set.indicator_of_mem hi]
      have h := congrFun eq ⟨i,hi⟩
      change r x i = _ at h
      simpa [hubLocalization_aux_unit,Pi.single_apply,Subtype.ext_iff] using h
    rw [Set.indicator_of_notMem hi,Pi.single_eq_of_ne (show i ≠ u.val from fun h ↦
      hi (h.symm ▸ u.property))]
  intro one
  ext i
  have h := congrFun one.2 i.val
  rw [Set.indicator_of_mem i.property] at h
  change r x i.val = _
  simpa [hubLocalization_aux_unit,Pi.single_apply,Subtype.ext_iff] using h

private theorem hubLocalization_aux_pairWords (j : Set.range t) (u) (hu : u ∈ hubLocalization_aux_contacts (hubLocalization_aux_foldData vis) j)
    (v) (hv : v ∈ hubLocalization_aux_contacts (hubLocalization_aux_foldData vis) j) (ne : u ≠ v) :
    ∃ x, Pair.Elementary (hubLocalization_aux_cell (hubLocalization_aux_foldData vis) j) x ∧
      (hubLocalization_aux_foldData vis).f x = Cliques.pair u v ∧ (hubLocalization_aux_foldData vis).g x = 0 := by
  rw [hubLocalization_aux_foldCell]
  obtain ⟨x,elem,eq,zero⟩ := Clique.allTraversals _ _ _ _ _ _ vis j.val u.val
    ((hubLocalization_aux_foldContact vis _ _).mp hu) v.val ((hubLocalization_aux_foldContact vis _ _).mp hv)
    (fun e ↦ ne (Subtype.ext e))
  exact ⟨x,elem,hubLocalization_aux_pairRead vis x u v eq zero⟩

private theorem hubLocalization_aux_spokeWords (j : Set.range t) (x)
    (elem : Pair.Elementary (hubLocalization_aux_cell (hubLocalization_aux_foldData vis) j) x) (u)
    (one : (hubLocalization_aux_foldData vis).f x = hubLocalization_aux_unit u) (v) (hv : v ∈ hubLocalization_aux_contacts (hubLocalization_aux_foldData vis) j) :
    ∃ y, Pair.Elementary (hubLocalization_aux_cell (hubLocalization_aux_foldData vis) j) y ∧
      (hubLocalization_aux_foldData vis).f y = hubLocalization_aux_unit v ∧ (hubLocalization_aux_foldData vis).g y = (hubLocalization_aux_foldData vis).g x := by
  rw [hubLocalization_aux_foldCell] at elem ⊢
  obtain ⟨y,hy,eq,atV⟩ := (Clique.moveSpoke _ _ _ _ _ _ vis j.val (Clique.hub Y r g x)
    ⟨x,elem,rfl,u.val,(hubLocalization_aux_oneRead vis _ _).mp one⟩).2.2 v.val ((hubLocalization_aux_foldContact vis _ _).mp hv)
  exact ⟨y,hy,(hubLocalization_aux_oneRead vis _ _).mpr atV,congrArg (hubLocalization_aux_iso Y k) eq⟩

end

section

open Shared.Terminal

variable {E Θ : Type} [Fintype E] [Fintype Θ] {k : ℕ}
    {X : BinarySpace E} {t : E → E} {r : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)}
    {g : (E → 𝔽₂) →ₗ[𝔽₂] Cliques.Bits k} {R Y : Set Θ}
    (vis : Clique.Visible X t r g R Y)

include vis

private theorem hubLocalization_aux_fullStar (j : Set.range t)
    (size : (hubLocalization_aux_contacts (hubLocalization_aux_foldData vis) j).ncard = 3) (y : R → 𝔽₂)
    (h : Cliques.Bits (finrank 𝔽₂ (Clique.Hub Y k))) :
    (∃ x ∈ hubLocalization_aux_cell (hubLocalization_aux_foldData vis) j, (hubLocalization_aux_foldData vis).f x = y ∧ (hubLocalization_aux_foldData vis).g x = h) ↔
      y ∈ ev R ∧ support y ⊆ hubLocalization_aux_contacts (hubLocalization_aux_foldData vis) j ∧ h = 0 := by
  let D := hubLocalization_aux_foldData vis
  constructor
  · rintro ⟨x,hx,rfl,rfl⟩
    have old := hx
    rw [hubLocalization_aux_foldCell] at old
    obtain ⟨sub,zero⟩ := vis.three j.val (size.ge.trans (hubLocalization_aux_contactSize vis j)) x old
    have hz : D.g x = 0 := by
      have none : Clique.hub Y r g x = 0 := by
        refine Prod.ext ?_ zero
        funext y
        exact by_contra fun nz ↦ Set.disjoint_left.mp vis.apart (sub nz) y.property
      change hubLocalization_aux_iso Y k (Clique.hub Y r g x) = 0
      rw [none,map_zero]
    have even := D.even x (Pair.mem_onSet.mp hx).1
    rw [hz,map_zero,add_zero] at even
    refine ⟨?_,fun _ live ↦ ⟨_,⟨x,hx,rfl⟩,live⟩,hz⟩
    rw [ev,evenSpace,LinearMap.mem_ker]
    simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using even
  rintro ⟨even,sub,rfl⟩
  by_cases zero : y = 0
  · exact ⟨0,Submodule.zero_mem _,(map_zero _).trans zero.symm,map_zero _⟩
  have bound := (Set.ncard_le_ncard sub).trans_eq size
  have even' := LinearMap.mem_ker.mp even
  simp only [LinearMap.sum_apply,LinearMap.proj_apply,Pair.sum_eq_support_card,
    Nat.card_coe_set_eq,ZMod.natCast_eq_zero_iff_even] at even'
  obtain ⟨u,hu⟩ := Function.ne_iff.mp zero
  have pos := (Set.ncard_pos (support y).toFinite).mpr ⟨u,hu⟩
  obtain ⟨a,ha⟩ := even'
  obtain ⟨v,w,ne,vw⟩ := Set.ncard_eq_two.mp (show (support y).ncard = 2 by omega)
  rw [vw] at sub
  obtain ⟨x,hx,eq,z⟩ := hubLocalization_aux_pairWords vis j v (sub (.inl rfl)) w (sub (.inr rfl)) ne
  exact ⟨x,hx.1,eq.trans (Relations.bits_equal ((Relations.support_pair ne).trans vw.symm)),z⟩

private theorem hubLocalization_aux_foldReadings : hubLocalization_aux_readings (hubLocalization_aux_foldData vis) := by
  let D := hubLocalization_aux_foldData vis
  refine ⟨fun j ↦ (hubLocalization_aux_contactSize vis j).trans (vis.small _),?_,hubLocalization_aux_pairWords vis,
    hubLocalization_aux_spokeWords vis,hubLocalization_aux_fullStar vis⟩
  intro j x hx
  have even := D.even x (Pair.mem_onSet.mp hx.1).1
  rw [hubLocalization_aux_foldCell] at hx
  by_cases zero : D.f x = 0
  · exact .inl zero
  right
  obtain ⟨u,hu⟩ := Function.ne_iff.mp zero
  rcases (support (D.f x)).subsingleton_or_nontrivial with small|⟨v,hv,w,hw,ne⟩
  · have eq : D.f x = hubLocalization_aux_unit u :=
      Relations.bits_equal (by
        rw [show support (hubLocalization_aux_unit u) = {u} by simp [hubLocalization_aux_unit]]
        exact Set.Subset.antisymm (fun _ h ↦ small h hu) (Set.singleton_subset_iff.mpr hu))
    refine .inr ⟨u,eq,?_⟩
    rw [eq] at even
    have h : 1 + D.parity (D.g x) = 0 := by simpa [hubLocalization_aux_unit] using even
    rw [add_comm,← CharTwo.sub_eq_add,sub_eq_zero] at h
    exact h
  obtain ⟨eq,h⟩ := vis.pair j.val x hx v.val v.property w.val w.property
    (fun e ↦ ne (Subtype.ext e)) hv hw
  exact .inl ⟨v,w,ne,hubLocalization_aux_pairRead vis x v w eq h⟩

end

section

variable {E Θ : Type} [Fintype E] [Fintype Θ] {k : ℕ}
    {X : BinarySpace E} {t : E → E} {r : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)}
    {g : (E → 𝔽₂) →ₗ[𝔽₂] Cliques.Bits k} {R Y : Set Θ}
    (vis : Clique.Visible X t r g R Y)

include vis

private theorem hubLocalization_aux_foldEq : hubLocalization_aux_equations (hubLocalization_aux_foldData vis) =
    X ⊓ LinearMap.ker r ⊓ LinearMap.ker g := by
  ext x
  have eq : x ∈ LinearMap.ker (hubLocalization_aux_foldData vis).g ↔ Clique.hub Y r g x = 0 := by
    rw [LinearMap.mem_ker]
    exact map_eq_zero_iff _ (hubLocalization_aux_iso Y k).injective
  rw [hubLocalization_aux_equations,Submodule.mem_inf,eq]
  constructor
  · rintro ⟨⟨mem,ord⟩,hub⟩
    refine ⟨⟨mem,LinearMap.mem_ker.mpr ?_⟩,LinearMap.mem_ker.mpr (congrArg Prod.snd hub)⟩
    funext u
    by_contra nz
    rcases vis.live x mem nz with hr|hy
    · exact nz (congrFun (LinearMap.mem_ker.mp ord) ⟨u,hr⟩)
    exact nz (congrFun (congrArg Prod.fst hub) ⟨u,hy⟩)
  rintro ⟨⟨mem,hr⟩,hg⟩
  have zero := LinearMap.mem_ker.mp hr
  refine ⟨⟨mem,LinearMap.mem_ker.mpr ?_⟩,Prod.ext ?_ (LinearMap.mem_ker.mp hg)⟩
  · exact funext fun u ↦ congrFun zero u.val
  exact funext fun u ↦ congrFun zero u.val

end

section

open Shared.Signed Shared.Relations

theorem hubLocalization_aux_pull {U V A : Type} {G : Net U} {H : Net V} {L : A → Set V} (e : U ↪ V)
    (full : Full H L) (sub : ∀ i, L i ⊆ Set.range e)
    (step : ∀ x y b, H.adj (e x) (e y) b → G.adj x y b) :
    Full G (fun i ↦ e ⁻¹' L i) := by
  refine ⟨?_,fun i j h ↦ (full.2.1 h).preimage e,?_,?_⟩
  · intro i
    obtain ⟨x,hx⟩ := full.1 i
    obtain ⟨u,rfl⟩ := sub i hx
    exact ⟨u,hx⟩
  · intro i x hx y hy
    have go {v} (path : Reaches H (L i) (e x) v) :
        ∃ z, e z = v ∧ Joined G (e ⁻¹' L i) x z := by
      induction path with
      | refl => exact ⟨x,rfl,Signed.Joined.refl hx⟩
      | @tail u v _ info ih =>
        obtain ⟨⟨b,edge⟩,hv⟩ := info
        obtain ⟨z,rfl,path⟩ := ih
        obtain ⟨w,rfl⟩ := sub i hv
        exact ⟨w,rfl,path.trans (Signed.Joined.single (step _ _ b edge) path.right hv)⟩
    obtain ⟨z,eq,walk⟩ := go (full.2.2.1 i _ hx _ hy).reaches
    exact e.injective eq ▸ walk
  intro i j ne
  obtain ⟨b,x,hx,y,hy,edge⟩ := full.2.2.2 i j ne
  obtain ⟨u,rfl⟩ := sub i hx
  obtain ⟨v,rfl⟩ := sub j hy
  exact ⟨b,u,hx,v,hy,step _ _ b edge⟩

variable {E Θ : Type} [Fintype E] [Fintype Θ] {k m : ℕ}
    {X U : BinarySpace E} {t : E → E} {r : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)}
    {g : (E → 𝔽₂) →ₗ[𝔽₂] Cliques.Bits k} {R Y : Set Θ}
    {P : Set E} {q : Clique.Edge m → E} {p : Θ → Θ} {a : Fin m → Θ}
    {L : Fin m → Set (Θ ⊕ E)}
    (model : Clique.Folded U X t r g R Y P q p a L)

include model

private theorem hubLocalization_aux_second (e : Clique.Edge m) :
    ∃ v ∈ Clique.sees X t r R (t (q e)), Sum.inl v ∈ L e.val.2 := by
  obtain ⟨x,hx,supp,eq⟩ := model.labels.pair e
  let D := t ⁻¹' {t (q e)}
  let y := D.indicator x
  have hy : y ∈ X := model.visible.pieces.1 {t (q e)} x hx
  have sub : support (x-y) ⊆ P := by
    intro j hj
    have out : j ∉ D := fun h ↦ hj (sub_eq_zero.mpr (Set.indicator_of_mem h x).symm)
    have nz : x j ≠ 0 := fun h ↦ hj (sub_eq_zero.mpr (h.trans (Set.indicator_of_notMem out x).symm))
    exact (supp nz).resolve_left (fun h ↦ out (h.symm ▸ (show q e ∈ D from rfl)))
  have pins := model.labels.pins _ (X.sub_mem hx hy) sub
  rw [map_sub,map_sub,sub_eq_zero] at pins
  have hit : collapse p (r y) (p (a e.val.2)) ≠ 0 := by
    rw [← pins,eq,collapse_pair]
    exact mem_pair.mpr (.inr ⟨rfl,model.labels.distinct.ne e.property.ne⟩)
  rw [collapse_apply] at hit
  obtain ⟨v,hv,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hit
  have pv : p v = p (a e.val.2) := Set.mem_toFinset.mp hv
  have vr := (model.visible.live y hy nz).resolve_right (model.away _ _ pv)
  have loc : y ∈ Clique.privateSpace X t (t (q e)) := Pair.mem_onSet.mpr ⟨hy,Set.support_indicator_subset⟩
  exact ⟨v,⟨⟨_,⟨_,loc,rfl⟩,nz⟩,vr⟩,(model.ordinary _ _).mpr ⟨vr,pv⟩⟩

private theorem hubLocalization_aux_owner (i : Fin m) (j : E) (hj : Sum.inr j ∈ L i) :
    ∃ u ∈ Clique.sees X t r R j, Sum.inl u ∈ L i := by
  have root : Sum.inl (a i) ∈ L i := (model.ordinary _ _).mpr ⟨model.reps i,rfl⟩
  have path := (model.full.2.2.1 i _ root _ hj).reaches
  have last {v} (walk : Reaches (Clique.stars (Clique.sees X t r R)) (L i)
      (Sum.inl (a i)) v) : v ∈ L i ∧ (v = .inr j → ∃ u ∈ Clique.sees X t r R j, Sum.inl u ∈ L i) := by
    induction walk with
    | refl => exact ⟨root,by simp⟩
    | @tail u v _ info ih =>
      obtain ⟨⟨_,edge⟩,hv⟩ := info
      refine ⟨hv,?_⟩
      rintro rfl
      cases u with
      | inr e => exact False.elim edge
      | inl x => exact ⟨x,edge.1,ih.1⟩
  exact (last path).2 rfl

end

section

open Shared.Signed

variable {E Θ : Type} [Fintype E] [Fintype Θ] {k m : ℕ}
    {X U : BinarySpace E} {t : E → E} {r : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)}
    {g : (E → 𝔽₂) →ₗ[𝔽₂] Cliques.Bits k} {R Y : Set Θ}
    {P : Set E} {q : Clique.Edge m → E} {p : Θ → Θ} {a : Fin m → Θ}
    {L : Fin m → Set (Θ ⊕ E)}
    (model : Clique.Folded U X t r g R Y P q p a L)

omit [Fintype E] [Fintype Θ] in
private theorem hubLocalization_aux_inRange {j} (hit : (Clique.sees X t r R j).Nonempty) : j ∈ Set.range t := by
  obtain ⟨u,⟨_,⟨x,hx,rfl⟩,nz⟩,_⟩ := hit
  have ne : x ≠ 0 := fun e ↦ nz (by rw [e,map_zero]; rfl)
  obtain ⟨e,he⟩ := Function.ne_iff.mp ne
  exact ⟨e,(Pair.mem_onSet.mp hx).2 he⟩

include model

private theorem hubLocalization_aux_branches (V : BinarySpace E) (π : (E → 𝔽₂) →ₗ[𝔽₂] (E → 𝔽₂))
    (sh : hubLocalization_aux_sheared (hubLocalization_aux_foldData model.visible) π) (pos : 1 ≤ m) :
    let H := hubLocalization_aux_make (hubLocalization_aux_foldData model.visible) π V
    ∃ M : CliqueModel H.adjacency m,
      ∀ i u, Sum.inl u ∈ M.branch i ↔ Sum.inl u.val ∈ L i := by
  let D := hubLocalization_aux_foldData model.visible
  intro H
  let f : R ⊕ (hubLocalization_aux_visible D) ↪ Θ ⊕ E :=
    (Embedding.subtype (· ∈ R)).sumMap ⟨fun j ↦ j.val.val,
      fun _ _ e ↦ Subtype.ext (Subtype.ext e)⟩
  let T := Clique.sees X t r R
  have membership (b : hubLocalization_aux_visible D) (u : R) : u ∈ H.T b ↔ u.val ∈ T b.val.val := by
    rw [hubLocalization_aux_groupContacts D π V sh b]
    exact hubLocalization_aux_foldContact model.visible _ _
  have cover (i) : L i ⊆ Set.range f := by
    rintro (u|j) h
    · exact ⟨.inl ⟨u,((model.ordinary _ _).mp h).1⟩,rfl⟩
    obtain ⟨u,hu,_⟩ := hubLocalization_aux_owner model i j h
    let b : Set.range t := ⟨j,hubLocalization_aux_inRange ⟨u,hu⟩⟩
    have inB : (hubLocalization_aux_contacts D b).Nonempty :=
      ⟨⟨u,hu.2⟩,(hubLocalization_aux_foldContact model.visible b _).mpr hu⟩
    exact ⟨.inr ⟨b,inB⟩,rfl⟩
  let S := fun i ↦ f ⁻¹' L i
  have full : Full (Clique.stars H.T) S := by
    refine hubLocalization_aux_pull f model.full cover ?_
    rintro (u|u) (v|v) b edge
    · exact False.elim edge
    · exact ⟨(membership v u).mpr edge.1,trivial⟩
    · exact ⟨(membership u v).mpr edge.1,trivial⟩
    exact False.elim edge
  have owner (i b) (h : Sum.inr b ∈ S i) : ∃ u ∈ H.T b, Sum.inl u ∈ S i := by
    obtain ⟨v,hv,mem⟩ := hubLocalization_aux_owner model i b.val.val h
    exact ⟨⟨v,hv.2⟩,(membership _ _).mpr hv,mem⟩
  let _ : Nonempty H.O := ⟨⟨_,model.reps ⟨0,pos⟩⟩⟩
  obtain ⟨M,align⟩ := gainBalancingAtLargeCliqueModel_aux_suppress H.T (hubLocalization_aux_three H (hubLocalization_aux_groups D π V sh
    (hubLocalization_aux_foldReadings model.visible))) S full owner
  exact ⟨M,align⟩

end

section

open Shared.Signed

variable {E Θ : Type} [Fintype E] [Fintype Θ] {k m : ℕ}
    {X U : BinarySpace E} {t : E → E} {r : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)}
    {g : (E → 𝔽₂) →ₗ[𝔽₂] Cliques.Bits k} {R Y : Set Θ}
    {P : Set E} {q : Clique.Edge m → E} {p : Θ → Θ} {a : Fin m → Θ}
    {L : Fin m → Set (Θ ⊕ E)}
    (model : Clique.Folded U X t r g R Y P q p a L)

include model

private theorem hubLocalization_aux_marked (V : BinarySpace E) (π : (E → 𝔽₂) →ₗ[𝔽₂] (E → 𝔽₂))
    (sh : hubLocalization_aux_sheared (hubLocalization_aux_foldData model.visible) π) {Q : Set E} (marks : Set.range q ⊆ Q)
    (M : CliqueModel (hubLocalization_aux_make (hubLocalization_aux_foldData model.visible) π V).adjacency m)
    (align : ∀ i u, Sum.inl u ∈ M.branch i ↔ Sum.inl u.val ∈ L i) :
    hubLocalization_aux_rich (hubLocalization_aux_make (hubLocalization_aux_foldData model.visible) π V) M Q := by
  let D := hubLocalization_aux_foldData model.visible
  let H := hubLocalization_aux_make D π V
  have ends (e : Clique.Edge m) : ∃ b, (∃ u ∈ H.T b, Sum.inl u ∈ M.branch e.val.1) ∧
      (∃ v ∈ H.T b, Sum.inl v ∈ M.branch e.val.2) ∧ ∃ w ∈ Q, H.group (H.component w) = some b := by
    obtain ⟨u,hu,lu⟩ := model.first_contact e
    obtain ⟨v,hv,lv⟩ := hubLocalization_aux_second model e
    let j := Set.rangeFactorization t (q e)
    have left : (⟨u,hu.2⟩ : R) ∈ hubLocalization_aux_contacts D j := (hubLocalization_aux_foldContact model.visible j _).mpr hu
    have right : (⟨v,hv.2⟩ : R) ∈ hubLocalization_aux_contacts D j := (hubLocalization_aux_foldContact model.visible j _).mpr hv
    let b : hubLocalization_aux_visible D := ⟨j,_,left⟩
    have eq := hubLocalization_aux_groupContacts D π V sh b
    exact ⟨b,⟨_,eq.ge left,(align _ _).mpr lu⟩,⟨_,eq.ge right,(align _ _).mpr lv⟩,
      q e,marks ⟨e,rfl⟩,(hubLocalization_aux_tag D j b).mpr rfl⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact ends ⟨(i,j),h⟩
  obtain ⟨b,l,r,mark⟩ := ends ⟨(j,i),h⟩
  exact ⟨b,r,l,mark⟩

private theorem hubLocalization_aux_foldResult (V : BinarySpace E) {d : ℕ}
    (bound : Y.ncard + k ≤ d) (le : Binary.dual U ≤ Binary.dual V)
    (rank : finrank 𝔽₂ (Binary.dual V) ≤ finrank 𝔽₂ (Binary.dual U) + d)
    {Q : Set E} (marks : Set.range q ⊆ Q) (pos : 1 ≤ m) :
    ∃ (π : (E → 𝔽₂) →ₗ[𝔽₂] (E → 𝔽₂)), hubLocalization_aux_sheared (hubLocalization_aux_foldData model.visible) π ∧
      let H := hubLocalization_aux_make (hubLocalization_aux_foldData model.visible) π V
      H.Presentation V d ∧ H.Groups ∧ ∃ M : CliqueModel H.adjacency m, hubLocalization_aux_rich H M Q := by
  let D := hubLocalization_aux_foldData model.visible
  obtain ⟨π,sub,inv,cell⟩ := hubLocalization_aux_shear D.split
  have sh : hubLocalization_aux_sheared D π := ⟨sub,inv,cell⟩
  have eq : hubLocalization_aux_equations D = Binary.dual U := (hubLocalization_aux_foldEq model.visible).trans model.duality.symm
  have size : finrank 𝔽₂ (Clique.Hub Y k) ≤ d := by
    change finrank 𝔽₂ ((Y → 𝔽₂) × (Fin k → 𝔽₂)) ≤ d
    rw [Module.finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,
      ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact bound
  obtain ⟨M,align⟩ := hubLocalization_aux_branches model V π sh pos
  exact ⟨π,sh,hubLocalization_aux_presentation D π V sh size (eq.le.trans le) (by rw [eq]; exact rank),
    hubLocalization_aux_groups D π V sh (hubLocalization_aux_foldReadings model.visible),M,hubLocalization_aux_marked model V π sh marks M align⟩

end

section

open Shared.Signed

variable {E Θ C : Type}

-- Connectivity on the ordinary vertices with one ordinary vertex or center removed.
def hubLocalization_aux_robust (T : E → Set Θ) (R : Set Θ) :=
  ∀ (Z : Set Θ) (D : Set E), Z.Subsingleton → D.Subsingleton → (Z.Nonempty → D = ∅) →
    ∀ P : R → Prop,
      (∀ i, i ∉ D → ∀ u v : R, u.val ∉ Z → v.val ∉ Z → u.val ∈ T i → v.val ∈ T i →
        P u → P v) →
      ∀ u v : R, u.val ∉ Z → v.val ∉ Z → P u → P v

theorem hubLocalization_aux_incidence (T : E → Set Θ) (B : Set (Θ ⊕ E))
    (conn : ∀ Z : Set (Θ ⊕ E), Z.Subsingleton → Signed.Connected (Clique.stars T) (B \ Z)) :
    hubLocalization_aux_robust T (Clique.publicPart B) := by
  intro Z D one few dis P step u v hu hv init
  let S : Set (Θ ⊕ E) := Sum.inl '' Z ∪ Sum.inr '' D
  have sub : S.Subsingleton := by
    by_cases h : Z.Nonempty
    · simpa [S,dis h] using one.image (Sum.inl : Θ → Θ ⊕ E)
    simpa [S,Set.not_nonempty_iff_eq_empty.mp h] using few.image (Sum.inr : E → Θ ⊕ E)
  let Q : Θ ⊕ E → Prop := Sum.elim
    (fun x ↦ ∃ hx : x ∈ Clique.publicPart B, x ∉ Z ∧ P ⟨x,hx⟩)
    (fun i ↦ i ∉ D ∧ ∃ x : Clique.publicPart B, x.val ∉ Z ∧ x.val ∈ T i ∧ P x)
  have path := conn S sub _ ⟨u.property,by simp [S,hu]⟩ _ ⟨v.property,by simp [S,hv]⟩
  have go {x} (p : Reaches (Clique.stars T) (B \ S) (.inl u.val) x) : Q x := by
    induction p with
    | refl => exact ⟨u.property,hu,init⟩
    | @tail x y _ h ih =>
      obtain ⟨⟨b,adj⟩,hb,hs⟩ := h
      rcases x with x|i <;> rcases y with y|j
      · exact False.elim adj
      · obtain ⟨hx,ox,h⟩ := ih
        exact ⟨fun h ↦ hs (.inr ⟨_,h,rfl⟩),⟨x,hx⟩,ox,adj.1,h⟩
      · obtain ⟨oi,w,ow,mem,h⟩ := ih
        have oy : y ∉ Z := fun h ↦ hs (.inl ⟨_,h,rfl⟩)
        exact ⟨hb,oy,step i oi w ⟨y,hb⟩ ow oy mem adj.1 h⟩
      exact False.elim adj
  obtain ⟨_,_,ok⟩ := go path.reaches
  exact ok

theorem hubLocalization_aux_carry {T T' : E → Set Θ} {R : Set Θ} (old : hubLocalization_aux_robust T R)
    (rep : Clique.Represents (Clique.inners T R) T') : hubLocalization_aux_robust T' R := by
  obtain ⟨φ,inj,sub⟩ := rep
  intro Z D one few dis P step
  let S := {i | (Clique.inners T R i).Nonempty ∧ φ i ∈ D}
  have ss : S.Subsingleton := fun _ hi _ hj ↦ inj hi.1 hj.1 (few hi.2 hj.2)
  refine old Z S one ss (fun h ↦ by simp [S,dis h]) P ?_
  intro i hi u v ou ov tu tv pos
  by_cases e : u = v
  · exact e ▸ pos
  have many : (T i ∩ R).Nontrivial :=
    ⟨_,⟨tu,u.property⟩,_,⟨tv,v.property⟩,fun h ↦ e (Subtype.ext h)⟩
  have inc : T i ∩ R ⊆ Clique.inners T R i := by simp [Clique.inners,many]
  have hit : (Clique.inners T R i).Nonempty := ⟨_,inc ⟨tu,u.property⟩⟩
  exact step _ (fun h ↦ hi ⟨hit,h⟩) u v ou ov
    (sub i hit (inc ⟨tu,u.property⟩)) (sub i hit (inc ⟨tv,v.property⟩)) pos

private theorem hubLocalization_aux_skeleton [Fintype Θ] [Fintype C] {R : Set Θ} (T : E → Set Θ)
    (U : C → Set R) (old : hubLocalization_aux_robust T R) (card : 3 ≤ R.ncard)
    (φ : C ↪ E) (cover : ∀ i, (T i).Nonempty → i ∈ Set.range φ)
    (agree : ∀ c u, u ∈ U c ↔ u.val ∈ T (φ c)) (size : ∀ c, (U c).ncard ≤ 3) :
    TwoConnected (frameAdjacency U) Set.univ := by
  let G := geelenGerards_aux_plain (frameAdjacency U)
  have big : 3 ≤ (Set.univ : Set (Nodes U)).ncard := by
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_sum,← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
    omega
  have conn (A : Set (Nodes U)) (one : A.ncard ≤ 1) :
      ((frameAdjacency U).induce (Set.univ \ A)).Connected := by
    let L := Set.univ \ A
    let Z := Subtype.val '' (Sum.inl ⁻¹' A : Set R)
    let D := (fun c : {i // (U i).ncard = 3} ↦ φ c.val) '' (Sum.inr ⁻¹' A)
    have ss := Set.ncard_le_one_iff_subsingleton.mp one
    have left : Z.Subsingleton := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact congrArg Subtype.val (Sum.inl.inj (ss hx hy))
    have right : D.Subsingleton := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [Sum.inr.inj (ss hx hy)]
    have dis : Z.Nonempty → D = ∅ := by
      rintro ⟨_,x,hx,rfl⟩
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨y,hy,rfl⟩
      exact Sum.inl_ne_inr (ss hx hy)
    have away (x : R) : x.val ∉ Z ↔ Sum.inl x ∈ L := by
      simp [Z,L]
    have ordinary (x y : R) (hx : Sum.inl x ∈ L) (hy : Sum.inl y ∈ L) :
        Joined G L (.inl x) (.inl y) := by
      refine old Z D left right dis (fun v ↦ Joined G L (.inl x) (.inl v)) ?_
        x y ((away x).mpr hx) ((away y).mpr hy) (Signed.Joined.refl hx)
      intro i oi u v ou ov tu tv walk
      obtain ⟨c,rfl⟩ := cover i ⟨_,tu⟩
      have l := (agree c u).mpr tu
      have r := (agree c v).mpr tv
      by_cases star : (U c).ncard = 3
      · let b : {i // (U i).ncard = 3} := ⟨c,star⟩
        have live : Sum.inr b ∈ L := ⟨trivial,fun h ↦ oi ⟨b,h,rfl⟩⟩
        have a : (frameAdjacency U).Adj (.inl u) (.inr b) := ⟨by simp,.inr l⟩
        have b' : (frameAdjacency U).Adj (.inr b) (.inl v) := ⟨by simp,.inl r⟩
        exact (walk.extend (b := 0) a live).extend (b := 0) b' ((away v).mp ov)
      by_cases e : u = v
      · exact e ▸ walk
      have sub : ({u,v} : Set R) ⊆ U c :=
        Set.insert_subset l (Set.singleton_subset_iff.mpr r)
      have eq := Set.eq_of_subset_of_ncard_le sub (by
        rw [Set.ncard_pair e]; have := size c; omega)
      have edge : (frameAdjacency U).Adj (.inl u) (.inl v) := ⟨by simp [e],.inl ⟨c,eq.symm⟩⟩
      exact walk.extend (b := 0) edge ((away v).mp ov)
    have leaf (x : Nodes U) (hx : x ∈ L) : ∃ u : R, Joined G L x (.inl u) := by
      rcases x with u|c
      · exact ⟨u,Signed.Joined.refl hx⟩
      have ne : ¬ U c.val ⊆ Sum.inl ⁻¹' A := by
        intro sub
        have few : (Sum.inl ⁻¹' A : Set R).Subsingleton :=
          fun _ h _ h' ↦ Sum.inl.inj (ss h h')
        have := Set.ncard_le_one_iff_subsingleton.mpr (show (U c.val).Subsingleton from
          fun _ h _ h' ↦ few (sub h) (sub h'))
        rw [c.property] at this
        omega
      obtain ⟨v,hv,out⟩ := Set.not_subset.mp ne
      have edge : (frameAdjacency U).Adj (.inr c) (.inl v) := ⟨by simp,.inl hv⟩
      exact ⟨v,Signed.Joined.single (b := 0) edge hx ⟨trivial,out⟩⟩
    refine (geelenGerards_aux_conn _).mpr
      ⟨Set.sdiff_nonempty_of_ncard_lt_ncard (by omega),?_⟩
    intro x hx y hy
    obtain ⟨u,p⟩ := leaf x hx
    obtain ⟨v,q⟩ := leaf y hy
    exact p.trans ((ordinary u v p.right q.right).trans q.symm)
  have whole := conn ∅ (by simp)
  rw [Set.sdiff_empty] at whole
  exact ⟨big,whole,fun x _ ↦ conn _ (by simp)⟩

end

section

open Shared.Terminal

variable {E Θ : Type} [Fintype E] [Fintype Θ]

def hubLocalization_aux_standard (H : Hub E) (V : BinarySpace E) (d : ℕ) :=
  H.Presentation V d ∧ H.Groups ∧ TwoConnected H.adjacency Set.univ ∧
    H.K₀ ≤ LinearMap.range (combination H.column) ∧
    ∀ b, ∃ j, ∀ i, H.group i = some b ↔ i = j

def hubLocalization_aux_prepared (V : BinarySpace E) (Θ : Type) (Q : Set E) (b d m : ℕ) :=
  ∃ (W : BinarySpace E) (H : Hub E) (M : CliqueModel H.adjacency m),
    dist V W ≤ b ∧ Nonempty (H.O ↪ Θ) ∧ hubLocalization_aux_standard H W d ∧ hubLocalization_aux_rich H M Q

private theorem hubLocalization_aux_folded {k m d b : ℕ} {X U : BinarySpace E} {t : E → E}
    {r : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)} {g : (E → 𝔽₂) →ₗ[𝔽₂] Cliques.Bits k}
    {R Y : Set Θ} {P : Set E} {q : Clique.Edge m → E} {p : Θ → Θ} {a : Fin m → Θ}
    {L : Fin m → Set (Θ ⊕ E)}
    (model : Clique.Folded U X t r g R Y P q p a L)
    (strong : hubLocalization_aux_robust (Clique.sees X t r R) R)
    (V W : BinarySpace E) (close : dist V W ≤ b)
    (bound : Y.ncard + k ≤ d) (le : Binary.dual U ≤ Binary.dual W)
    (rank : finrank 𝔽₂ (Binary.dual W) ≤ finrank 𝔽₂ (Binary.dual U) + d)
    {Q : Set E} (marks : Set.range q ⊆ Q) (big : 3 ≤ m) : hubLocalization_aux_prepared V Θ Q b d m := by
  let D := hubLocalization_aux_foldData model.visible
  obtain ⟨π,sh,pres,groups,M,rich⟩ := hubLocalization_aux_foldResult model W bound le rank marks (by omega)
  let H := hubLocalization_aux_make D π W
  have many : 3 ≤ R.ncard := by
    have inj : Injective a := fun _ _ h ↦ model.labels.distinct (congrArg p h)
    have size := Set.ncard_le_ncard (Set.range_subset_iff.mpr model.reps)
    rw [Set.ncard_range_of_injective inj,Nat.card_fin] at size
    exact big.trans size
  let φ : hubLocalization_aux_visible D ↪ E := ⟨fun c ↦ c.val.val,fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
  refine ⟨W,H,M,close,⟨Embedding.subtype (· ∈ R)⟩,⟨pres,groups,?_,?_,?_⟩,rich⟩
  · refine hubLocalization_aux_skeleton (Clique.sees X t r R) H.T strong many φ ?_ ?_ (hubLocalization_aux_three H groups)
    · intro i hit
      let j : Set.range t := ⟨i,hubLocalization_aux_inRange hit⟩
      obtain ⟨u,hu⟩ := hit
      exact ⟨⟨j,⟨u,hu.2⟩,(hubLocalization_aux_foldContact model.visible j _).mpr hu⟩,rfl⟩
    intro c u
    rw [hubLocalization_aux_groupContacts D π W sh c]
    exact hubLocalization_aux_foldContact model.visible _ _
  · have eq : combination H.column = hubLocalization_aux_lift D π := hubLocalization_aux_columnMap _
    rw [eq]
    exact fun _ ⟨z,_,e⟩ ↦ ⟨z,e⟩
  exact fun b ↦ ⟨b.val,fun i ↦ hubLocalization_aux_tag D i b⟩

end

section

open Shared.Clique

variable {E Θ : Type} [Fintype E] [Fintype Θ]

private theorem hubLocalization_aux_fold {k m d b l : ℕ} {U A W : BinarySpace E} {tag : E → E}
    {f : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)} {g : (E → 𝔽₂) →ₗ[𝔽₂] Cliques.Bits k}
    {B : Set (Θ ⊕ E)} {Y : Set Θ} {P : Set E} {q : Clique.Edge m → E} {p : Θ → Θ}
    {r : Fin m → Θ} {Q₀ : Set E}
    (region : Region A P tag f q p r Y B)
    (disp : SplitDisplay U Q₀ l tag A W f g)
    (clear : Cleared A tag f g (publicPart B))
    (through : NoThroughGain A tag f g (publicPart B) Y)
    (strong : hubLocalization_aux_robust (boundary A tag f) (publicPart B))
    (V W' : BinarySpace E) (close : dist V W' ≤ b)
    (bound : Y.ncard + k ≤ d) (le : Binary.dual U ≤ Binary.dual W')
    (rank : finrank 𝔽₂ (Binary.dual W') ≤ finrank 𝔽₂ (Binary.dual U) + d)
    {Q : Set E} (marks : Set.range q ⊆ Q) (big : 3 ≤ m) : hubLocalization_aux_prepared V Θ Q b d m := by
  let R := publicPart B
  let O := (R ∪ Y)ᶜ
  let X := fold A f O
  let T := boundary A tag f
  obtain ⟨t,pieces⟩ : ∃ t, Pieces X t := splitComponents X
  have focus := foldFocus A tag t f Y B disp.cells.1 pieces region.inside region.closed
  have dis : Disjoint R Y :=
    Set.disjoint_left.mpr fun x hx hy ↦ region.inside hx ⟨x,hy,rfl⟩
  have vis := visibleComponents U A W _ tag t f g R Y disp dis clear through pieces focus
  have off : Disjoint R O := Set.disjoint_left.mpr fun _ hx out ↦ out (.inl hx)
  have rep := oldCenters U A W _ tag t f g R O disp off pieces focus
  obtain ⟨L,full,sub,align⟩ := region.model
  let K := fun i ↦ L i ∩ trimPart T B
  have roots (i) : Sum.inl (r i) ∈ L i := (align _ _).mpr ⟨region.reps i,rfl⟩
  have inner := innerModel T Y B L region.inside region.closed full sub
    (fun i ↦ ⟨_,roots i⟩)
  obtain ⟨J,model,ordinary⟩ := transferBranches _ _ K rep inner
    (fun i ↦ ⟨r i,roots i,region.reps i,trivial⟩)
  have duality : Binary.dual U = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g := by
    rw [show X = fold A f O from rfl,FoldList.kernels,← disp.visible]
    exact disp.extra
  have labels := foldWitness A P tag f _ p r O region.classes
    (fun i ↦ Set.disjoint_left.mp off (region.reps i))
  have result : Folded U X t f g R Y P q p r J := by
    refine ⟨duality,vis,labels,region.away,region.reps,model,?_⟩
    intro i x
    rw [ordinary]
    exact ⟨fun hit ↦ (align i x).mp hit.1,fun pair ↦ ⟨(align i x).mpr pair,pair.1,trivial⟩⟩
  exact hubLocalization_aux_folded result (hubLocalization_aux_carry strong rep) V W' close bound le rank marks big

end

section

open Shared.Terminal

variable {E Θ : Type} [Fintype E] [Fintype Θ] (F : Frame E Θ)

def hubLocalization_aux_index : F.C ↪ E :=
  ⟨fun c ↦ (F.F.onto c).choose,fun i j e ↦
    (F.F.onto i).choose_spec.symm.trans ((congrArg F.F.cell e).trans (F.F.onto j).choose_spec)⟩

abbrev hubLocalization_aux_name := hubLocalization_aux_index F ∘ F.F.cell

abbrev hubLocalization_aux_T := Clique.boundary (gainBalancingAtLargeCliqueModel_aux_domain F) (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F)

omit [Fintype E] in
theorem hubLocalization_aux_fiber (c) :
    hubLocalization_aux_name F ⁻¹' {hubLocalization_aux_index F c} = F.F.cell ⁻¹' {c} := by
  ext x
  exact (hubLocalization_aux_index F).injective.eq_iff

theorem hubLocalization_aux_atCell (c) : hubLocalization_aux_T F (hubLocalization_aux_index F c) = F.T c := by
  rw [← gainBalancingAtLargeCliqueModel_aux_boundary F]
  unfold hubLocalization_aux_T Clique.boundary Clique.privateSpace
  rw [hubLocalization_aux_fiber]

theorem hubLocalization_aux_origin {i} (hit : (hubLocalization_aux_T F i).Nonempty) : i ∈ Set.range (hubLocalization_aux_index F) := by
  obtain ⟨_,_,⟨x,hx,rfl⟩,nz⟩ := hit
  have ne : x ≠ 0 := fun e ↦ nz (by rw [e,map_zero]; rfl)
  obtain ⟨e,he⟩ := Function.ne_iff.mp ne
  exact ⟨F.F.cell e,(Pair.mem_onSet.mp hx).2 he⟩

theorem hubLocalization_aux_frame :
    Binary.dual (gainBalancingAtLargeCliqueModel_aux_rows F.F.column) = gainBalancingAtLargeCliqueModel_aux_domain F ⊓ LinearMap.ker (gainBalancingAtLargeCliqueModel_aux_public F) ∧
    Pair.Cells (gainBalancingAtLargeCliqueModel_aux_domain F) (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) := by
  obtain ⟨eq,cells⟩ := gainBalancingAtLargeCliqueModel_aux_cells (gainBalancingAtLargeCliqueModel_aux_rows F.F.column) F (gainBalancingAtLargeCliqueModel_aux_mem F.F.column)
  refine ⟨eq,fun S ↦ cells.1 (hubLocalization_aux_index F ⁻¹' S),cells.2.1,?_⟩
  intro i
  obtain ⟨T,small,ok⟩ := cells.2.2 (F.F.cell i)
  refine ⟨T,small,fun x hx sub ↦ ok x hx ?_⟩
  intro j hj
  have e : hubLocalization_aux_index F (F.F.cell j) = i := sub hj
  exact ((congrArg F.F.cell e).symm.trans (F.F.onto (F.F.cell j)).choose_spec).symm

theorem hubLocalization_aux_connected (con : F.Connected) (c : F.C) :
    Clique.Component (gainBalancingAtLargeCliqueModel_aux_domain F) (F.F.cell ⁻¹' {c}) := by
  have val (x : E → 𝔽₂) :
      (combination F.F.column x).2 = ∑ e with x e ≠ 0, F.priv e := by
    rw [largeCliquesForceGraphicFrame_aux_value,Prod.snd_sum]; rfl
  obtain ⟨e,he⟩ := F.F.onto c
  refine ⟨⟨e,he⟩,?_,?_⟩
  · rw [← hubLocalization_aux_fiber F c]
    exact (hubLocalization_aux_frame F).2.1 _
  intro R sub ne split
  apply Set.Subset.antisymm sub
  intro a ha
  by_contra no
  obtain ⟨b,hb⟩ := ne
  obtain ⟨S,⟨_,zero⟩,bad⟩ := con c R ⟨b,hb,sub hb⟩ ⟨a,no,ha⟩
  let z := (S : Set E).indicator (1 : E → 𝔽₂)
  have mem : z ∈ gainBalancingAtLargeCliqueModel_aux_domain F := by
    change (combination F.F.column z).2 = 0
    rw [val]
    simpa [z,Set.indicator] using zero
  have sum : (combination F.F.column (R.indicator z)).2 = 0 := split z mem
  rw [val] at sum
  have eq : Finset.univ.filter (fun i ↦ R.indicator z i ≠ 0) = S.filter (· ∈ R) := by
    ext i
    by_cases h : i ∈ R <;> simp [Set.indicator,h,z]
  exact bad (eq ▸ sum)

abbrev hubLocalization_aux_raw {k : ℕ} (η : E → Cliques.Bits k) :=
  gainBalancingAtLargeCliqueModel_aux_rows (fun e ↦ (F.F.column e,η e))

theorem hubLocalization_aux_display {k : ℕ} (η : E → Cliques.Bits k) (con : F.Connected) :
    Clique.SplitDisplay (hubLocalization_aux_raw F η) ∅ (Nat.card E) (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_domain F)
      (gainBalancingAtLargeCliqueModel_aux_rows F.F.column) (gainBalancingAtLargeCliqueModel_aux_public F) (combination η) := by
  have extra : Binary.dual (hubLocalization_aux_raw F η) = Binary.dual (gainBalancingAtLargeCliqueModel_aux_rows F.F.column) ⊓
      LinearMap.ker (combination η) := by
    rw [hubLocalization_aux_raw,gainBalancingAtLargeCliqueModel_aux_dual,gainBalancingAtLargeCliqueModel_aux_dual]
    ext x
    simp only [Submodule.mem_inf,LinearMap.mem_ker,largeCliquesForceGraphicFrame_aux_value,Prod.ext_iff,
      Prod.fst_sum,Prod.snd_sum,Prod.fst_zero,Prod.snd_zero]
  have le : Binary.dual (hubLocalization_aux_raw F η) ≤ Binary.dual (gainBalancingAtLargeCliqueModel_aux_rows F.F.column) :=
    extra.le.trans inf_le_left
  refine ⟨(Binary.dual_le_dual_iff _ _).mp le,?_,(hubLocalization_aux_frame F).1,extra,(hubLocalization_aux_frame F).2,?_,?_⟩
  · rw [← Binary.distance_dual,Binary.distance_of_le le,extra]
    have dim := Binary.finrank_map_add_finrank_inf_ker
      (Binary.dual (gainBalancingAtLargeCliqueModel_aux_rows F.F.column)) (combination η)
    have size := ((Binary.dual (gainBalancingAtLargeCliqueModel_aux_rows F.F.column)).map (combination η)).finrank_le
    rw [finrank_pi,Fintype.card_fin] at size
    omega
  · intro i
    rw [show hubLocalization_aux_name F i = hubLocalization_aux_index F (F.F.cell i) from rfl,hubLocalization_aux_fiber]
    exact hubLocalization_aux_connected F con _
  intro i
  simp

end

section

open Shared.Terminal

variable {E Θ : Type} [Fintype E] [Fintype Θ] {k : ℕ} (F : Frame E Θ)

theorem hubLocalization_aux_codim {D I : Type} [Fintype I] [AddCommGroup D] [Module 𝔽₂ D]
    [FiniteDimensional 𝔽₂ D] (x : I → D) (W : BinarySpace I) (K : Submodule 𝔽₂ D)
    (rep : RepresentsMod x K W) :
    Binary.dual (gainBalancingAtLargeCliqueModel_aux_rows x) ≤ Binary.dual W ∧
    finrank 𝔽₂ (Binary.dual W) ≤
      finrank 𝔽₂ (Binary.dual (gainBalancingAtLargeCliqueModel_aux_rows x)) + finrank 𝔽₂ K := by
  obtain ⟨U,hU,le,hi⟩ := hubLocalization_aux_release _ _ (bot_le : ⊥ ≤ K) rep
  have eq : U = gainBalancingAtLargeCliqueModel_aux_rows x := by
    ext y
    rw [hU,gainBalancingAtLargeCliqueModel_aux_mem]
    simp only [bot_le,true_and]
  rw [← eq]
  refine ⟨Binary.dual_antitone le,?_⟩
  change Binary.distance W U ≤ _ at hi
  rw [Binary.distance_of_le le,finrank_bot] at hi
  have := Binary.finrank_add_finrank_dual W
  have := Binary.finrank_add_finrank_dual U
  omega

-- Quotient by the through gains before folding. The old hidden space maps
-- onto the remaining hidden space, independently of the choice of complement.
private theorem hubLocalization_aux_quotient (con : F.Connected) (η : E → Cliques.Bits k) (V : BinarySpace E) {d : ℕ}
    (rep : F.Gained V η d) (B : BinarySpace (Fin k))
    (π : Cliques.Bits k →ₗ[𝔽₂] Cliques.Bits k) (ker : LinearMap.ker π = B) :
    ∃ W : BinarySpace E, dist V W ≤ finrank 𝔽₂ B ∧
      Binary.dual (hubLocalization_aux_raw F (π ∘ η)) ≤ Binary.dual W ∧
      finrank 𝔽₂ (Binary.dual W) ≤ finrank 𝔽₂ (Binary.dual (hubLocalization_aux_raw F (π ∘ η))) + d := by
  obtain ⟨K,size,_,_,present⟩ := rep
  let U := hubLocalization_aux_raw F η
  let L := hubLocalization_aux_raw F (π ∘ η)
  have h := hubLocalization_aux_codim _ _ _ present
  have sub : V ≤ U := (Binary.dual_le_dual_iff _ _).mp h.1
  have cost : Binary.distance U L ≤ finrank 𝔽₂ B := by
    have eq := (hubLocalization_aux_display F η con).extra
    have eq' := (hubLocalization_aux_display F (π ∘ η) con).extra
    have val (z) : combination (π ∘ η) z = π (combination η z) := by
      rw [largeCliquesForceGraphicFrame_aux_value,largeCliquesForceGraphicFrame_aux_value,map_sum]; rfl
    have le : Binary.dual U ≤ Binary.dual L := by
      intro z hz
      have y := eq.le hz
      exact eq'.ge ⟨y.1,LinearMap.mem_ker.mpr (by rw [val,LinearMap.mem_ker.mp y.2,map_zero])⟩
    have bound : (Binary.dual L).map (combination η) ≤ B := by
      rintro _ ⟨z,hz,rfl⟩
      rw [← ker,LinearMap.mem_ker,← val]
      exact (eq'.le hz).2
    have meet : Binary.dual L ⊓ LinearMap.ker (combination η) = Binary.dual U := by
      exact le_antisymm (fun _ hz ↦ eq.ge ⟨(eq'.le hz.1).1,hz.2⟩)
        (fun _ hz ↦ ⟨le hz,(eq.le hz).2⟩)
    have dim := Binary.finrank_map_add_finrank_inf_ker (Binary.dual L) (combination η)
    rw [meet] at dim
    rw [← Binary.distance_dual,Binary.distance_of_le le]
    exact (Nat.sub_le_iff_le_add.mpr dim.ge).trans (Submodule.finrank_mono bound)
  have small : Binary.distance U V ≤ d := by
    rw [← Binary.distance_dual,Binary.distance_of_le (Binary.dual_antitone sub)]
    exact (Nat.sub_le_iff_le_add.mpr (by rw [add_comm]; exact h.2)).trans size
  have close := Binary.distance_inf_le U L V
  rw [inf_eq_right.mpr sub] at close
  refine ⟨L ⊓ V,close.trans cost,Binary.dual_antitone inf_le_left,?_⟩
  have near := (Binary.distance_inf_le U V L).trans small
  have inc : L ≤ U := (Binary.dual_le_dual_iff _ _).mp (by
    unfold U L
    rw [(hubLocalization_aux_display F η con).extra,(hubLocalization_aux_display F (π ∘ η) con).extra]
    exact inf_le_inf_left _ fun z h ↦ LinearMap.mem_ker.mpr (by
      rw [largeCliquesForceGraphicFrame_aux_value,show (∑ e with z e ≠ 0, (π ∘ η) e) = π (combination η z) by
        rw [largeCliquesForceGraphicFrame_aux_value,map_sum]; rfl,LinearMap.mem_ker.mp h,map_zero]))
  rw [inf_eq_right.mpr inc,inf_comm V,← Binary.distance_dual,
    Binary.distance_of_le (Binary.dual_antitone inf_le_left)] at near
  exact Nat.sub_le_iff_le_add.mp near |>.trans_eq (add_comm _ _)

theorem hubLocalization_aux_reduce {m b d z : ℕ} {B : Set (Θ ⊕ E)} {Y : Set Θ} {P : Set E}
    {q : Clique.Edge m → E} {p : Θ → Θ} {r : Fin m → Θ}
    (V : BinarySpace E) (η : E → Cliques.Bits k) (con : F.Connected)
    (rep : F.Gained V η d) (bd : Y.ncard + k ≤ z) (dz : d ≤ z)
    (reg : Clique.Region (gainBalancingAtLargeCliqueModel_aux_domain F) P (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) q p r Y B)
    (strong : hubLocalization_aux_robust (hubLocalization_aux_T F) (Clique.publicPart B))
    {R Y₀ : Set Θ} (shrink : Clique.publicPart B ⊆ R) (grow : Y₀ ⊆ Y)
    (clear : Clique.Cleared (gainBalancingAtLargeCliqueModel_aux_domain F) (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) (combination η) R)
    (G : BinarySpace (Fin k)) (small : finrank 𝔽₂ G ≤ b)
    (through : ∀ i, ∀ u ∈ Clique.publicPart B, ∀ v ∈ Clique.publicPart B, u ≠ v → ∀ x,
      Pair.Elementary (Clique.privateSpace (Clique.fold (gainBalancingAtLargeCliqueModel_aux_domain F) (gainBalancingAtLargeCliqueModel_aux_public F)
        (R ∪ Y₀)ᶜ) (hubLocalization_aux_name F) i) x →
      gainBalancingAtLargeCliqueModel_aux_public F x = Relations.pair u v → combination η x ∈ G)
    {Q : Set E} (marks : Set.range q ⊆ Q) (big : 3 ≤ m) :
    hubLocalization_aux_prepared V Θ Q b z m := by
  obtain ⟨T,compl⟩ := G.exists_isCompl
  let π := T.projection G compl.symm
  have ker : LinearMap.ker π = G := by
    ext x
    rw [LinearMap.mem_ker]
    exact Submodule.projection_apply_eq_zero_iff compl.symm
  obtain ⟨W,close,le,rank⟩ := hubLocalization_aux_quotient F con η V rep G π ker
  have comp (x) : combination (π ∘ η) x = π (combination η x) := by
    rw [largeCliquesForceGraphicFrame_aux_value,largeCliquesForceGraphicFrame_aux_value,map_sum]; rfl
  have cleared : Clique.Cleared (gainBalancingAtLargeCliqueModel_aux_domain F) (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F)
      (combination (π ∘ η)) R := by
    constructor
    · intro i u hu v hv ne x elem e
      rw [comp,clear.through i u hu v hv ne x elem e,map_zero]
    intro i hit sub x hx
    rw [comp,clear.whole i hit sub x hx,map_zero]
  refine hubLocalization_aux_fold reg (hubLocalization_aux_display F (π ∘ η) con) (cleared.mono shrink) ?_ strong V W (close.trans small) bd le
    (rank.trans (Nat.add_le_add_left dz _)) marks big
  refine Clique.stableThrough _ _ _ _ _ _ _ _ (hubLocalization_aux_display F η con).boundary_small cleared shrink grow ?_
  intro i u hu v hv ne x elem e
  rw [comp,← LinearMap.mem_ker,ker]
  exact through i u hu v hv ne x elem e

end

section

open Shared.Terminal Shared.Relations

variable {E Θ : Type} [Fintype E] [Fintype Θ] (F : Frame E Θ)

private theorem hubLocalization_aux_pinWord {P : Set E} {p : Θ → Θ}
    (cls : Clique.Classes (gainBalancingAtLargeCliqueModel_aux_domain F) P (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) p)
    (u v : Θ) (ne : p u ≠ p v) (e : E)
    (mark : (Cliques.pair u v,0) - F.F.column e ∈ Submodule.span 𝔽₂ (F.F.column '' P)) :
    ∃ w a b, Clique.LocalWord (gainBalancingAtLargeCliqueModel_aux_domain F) P (hubLocalization_aux_name F) e w ∧
      gainBalancingAtLargeCliqueModel_aux_public F w = Relations.pair a b ∧ p a = p u ∧ p b = p v := by
  let S := Submodule.span 𝔽₂ (F.F.column '' P)
  have out : e ∉ P := by
    intro he
    have mem := S.add_mem mark (Submodule.subset_span (Set.mem_image_of_mem _ he))
    rw [sub_add_cancel] at mem
    exact ne ((cls.same u v).mpr ((gainBalancingAtLargeCliqueModel_aux_pinTrace F P _).mpr mem))
  have span := lin_columns (combination F.F.column) P
  simp only [combination_single,lin] at span
  rw [span] at mark
  obtain ⟨z,hz,eq⟩ := mark
  let x := z + Pi.single e (1 : 𝔽₂)
  have read : combination F.F.column x = (Cliques.pair u v,0) := by
    unfold x
    rw [map_add,combination_single,eq,sub_add_cancel]
  have sub := mem_only.mp hz
  have xe : x e = 1 := by
    have ze : z e = 0 := by_contra fun he ↦ out (sub he)
    simp [x,ze]
  have supp : support x ⊆ insert e P := by
    intro j hj
    by_cases h : j = e
    · exact .inl h
    exact .inr (sub (by simpa [x,h,mem_support] using hj))
  have hx : x ∈ gainBalancingAtLargeCliqueModel_aux_domain F := LinearMap.mem_ker.mpr (congrArg Prod.snd read)
  let D := hubLocalization_aux_name F ⁻¹' {hubLocalization_aux_name F e}
  let w := D.indicator x
  have hw : w ∈ gainBalancingAtLargeCliqueModel_aux_domain F := (hubLocalization_aux_frame F).2.1 {hubLocalization_aux_name F e} x hx
  have word : Clique.LocalWord (gainBalancingAtLargeCliqueModel_aux_domain F) P (hubLocalization_aux_name F) e w := by
    refine ⟨hw,(Set.indicator_of_mem (show e ∈ D from rfl) x).trans xe,?_⟩
    intro j hj
    have mem : j ∈ D := Set.support_indicator_subset hj
    exact ⟨supp (by rwa [mem_support,show w = D.indicator x from rfl,Set.indicator_of_mem mem] at hj),mem⟩
  have pin : gainBalancingAtLargeCliqueModel_aux_public F (x-w) ∈ Clique.pinTrace (gainBalancingAtLargeCliqueModel_aux_domain F) P (gainBalancingAtLargeCliqueModel_aux_public F) := by
    refine ⟨_,Pair.mem_onSet.mpr ⟨Submodule.sub_mem _ hx hw,?_⟩,rfl⟩
    intro j hj
    have no : j ∉ D := fun h ↦ hj (sub_eq_zero.mpr (Set.indicator_of_mem h x).symm)
    have nz : x j ≠ 0 := fun h ↦ hj (sub_eq_zero.mpr (h.trans (Set.indicator_of_notMem no x).symm))
    exact (supp nz).resolve_left (fun h ↦ no (h.symm ▸ (show e ∈ D from rfl)))
  have val : gainBalancingAtLargeCliqueModel_aux_public F x = Relations.pair u v := congrArg Prod.fst read
  rw [← cls.ker,LinearMap.mem_ker,map_sub,map_sub,sub_eq_zero,val,collapse_pair] at pin
  have nz : gainBalancingAtLargeCliqueModel_aux_public F w ≠ 0 := by
    intro h
    rw [h,map_zero] at pin
    exact (mem_pair.mpr (.inl ⟨rfl,ne⟩) : p u ∈ support (Relations.pair (p u) (p v)))
      (congrFun pin _)
  obtain ⟨a,b,_,r⟩ := Clique.Pins.local_pair (hubLocalization_aux_frame F).2 hw
    (word.2.2.trans Set.inter_subset_right) nz
  rw [r,collapse_pair] at pin
  rcases Clique.orient_pair ne pin.symm with ⟨l,h⟩|⟨l,h⟩
  · exact ⟨w,a,b,word,r,l,h⟩
  exact ⟨w,b,a,word,r.trans (add_comm ..),h,l⟩

end

section

variable {E Θ : Type} [Fintype E] [Fintype Θ] (F : Frame E Θ)

theorem hubLocalization_aux_small (i) : (hubLocalization_aux_T F i).ncard ≤ 3 := by
  by_cases h : (hubLocalization_aux_T F i).Nonempty
  · obtain ⟨c,rfl⟩ := hubLocalization_aux_origin F h
    rw [hubLocalization_aux_atCell]
    exact gainBalancingAtLargeCliqueModel_aux_small F c
  simp [Set.not_nonempty_iff_eq_empty.mp h]

omit [Fintype E] [Fintype Θ] in
theorem hubLocalization_aux_classes (s : ℕ) : ∃ N : ℕ, ∀ {E Θ : Type} [Fintype E] [Fintype Θ]
    (F : Frame E Θ) {m : ℕ} {P Q : Set E} {Y : Set Θ}
    (M : CliqueModel F.adjacency m), N ≤ m → F.Pinned P Q Y M →
      ∃ (q : Clique.Edge s → E) (p : Θ → Θ) (r : Fin s → Θ) (a : Fin s ↪o Fin m),
        Set.range q ⊆ Q ∧ Clique.ClassModel (gainBalancingAtLargeCliqueModel_aux_domain F) P (hubLocalization_aux_name F) (gainBalancingAtLargeCliqueModel_aux_public F) q p r ∧
        (∀ i, Sum.inl (r i) ∈ M.branch (a i)) ∧
        ∀ i x, p x = p (r i) → x ∉ Y := by
  obtain ⟨N,get⟩ := Clique.rainbow s 9
  refine ⟨N,?_⟩
  rintro E Θ _ _ F m P Q Y M large ⟨pick,same,avoid,lab,read⟩
  choose r hr using pick
  obtain ⟨p,cls⟩ := Clique.pinClasses _ P _ _ (hubLocalization_aux_frame F).2
  have iffPin (x y) : p x = p y ↔ F.SamePin P x y := (cls.same _ _).trans (gainBalancingAtLargeCliqueModel_aux_pinTrace F P _)
  have inj : Injective (p ∘ r) :=
    fun i j h ↦ (same i j _ _ (hr i) (hr j)).mp ((iffPin _ _).mp h)
  let q : Clique.Edge m → E := fun e ↦ (lab e).val
  have localPair (e : Clique.Edge m) := hubLocalization_aux_pinWord F cls _ _ (inj.ne e.property.ne)
    (q e) (read e _ _ (hr _) (hr _))
  have bound (i) : ((hubLocalization_aux_name F ∘ q) ⁻¹' {i}).ncard ≤ 9 := by
    let D := p '' hubLocalization_aux_T F i
    let h (e : Clique.Edge m) := (p (r e.val.1),p (r e.val.2))
    have unique : Injective h := fun _ _ e ↦
      Subtype.ext (Prod.ext (inj (congrArg Prod.fst e)) (inj (congrArg Prod.snd e)))
    have sub : h '' ((hubLocalization_aux_name F ∘ q) ⁻¹' {i}) ⊆ D ×ˢ D := by
      rintro _ ⟨e,eq,rfl⟩
      obtain ⟨w,a,b,word,fw,left,right⟩ := localPair e
      have ne : a ≠ b := fun h ↦ inj.ne e.property.ne
        (left.symm.trans ((congrArg p h).trans right))
      have member : support w ⊆ hubLocalization_aux_name F ⁻¹' {i} := by
        rw [← show hubLocalization_aux_name F (q e) = i from eq]
        exact word.2.2.trans Set.inter_subset_right
      obtain ⟨l,r⟩ := Clique.Branches.contact_pair word.1 member fw ne
      exact ⟨⟨a,l,left⟩,b,r,right⟩
    have card : D.ncard ≤ 3 := (Set.ncard_image_le (f := p) (Set.toFinite _)).trans (hubLocalization_aux_small F i)
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_image_of_injective _ unique,Set.ncard_prod] at le
    exact le.trans (Nat.mul_le_mul card card)
  obtain ⟨a,rainbow⟩ := get m large _ bound
  refine ⟨q ∘ Clique.onEdges a,p,r ∘ a,a,?_,⟨cls,inj.comp a.injective,rainbow,
    fun e ↦ localPair _⟩,fun i ↦ hr _,?_⟩
  · rintro _ ⟨e,rfl⟩
    exact (lab (Clique.onEdges a e)).property
  exact fun i x eq hx ↦ avoid _ _ (hr (a i)) x hx ((iffPin _ _).mp eq.symm)

end

section

open Shared.Signed

variable {E Θ : Type} {n : ℕ} (T : E → Set Θ)

def hubLocalization_aux_bipartite : SimpleGraph (Θ ⊕ E) where
  Adj x y := (Clique.stars T).adj x y 0
  symm := ⟨fun _ _ h ↦ (Clique.stars T).symm h⟩
  loopless := ⟨fun _ h ↦ (Clique.stars T).ne h rfl⟩

theorem hubLocalization_aux_starEq : geelenGerards_aux_plain (hubLocalization_aux_bipartite T) = Clique.stars T := by
  have ext (A B : Net (Θ ⊕ E)) (h : A.adj = B.adj) : A = B := by
    cases A; cases B; cases h; rfl
  apply ext
  funext x y b
  cases x <;> cases y <;> rfl

theorem hubLocalization_aux_full (L : Fin n → Set (Θ ⊕ E)) :
    Full (Clique.stars T) L ↔ ∃ M : CliqueModel (hubLocalization_aux_bipartite T) n, M.branch = L := by
  rw [← hubLocalization_aux_starEq]
  constructor
  · rintro ⟨ne,dis,conn,edge⟩
    exact ⟨⟨L,dis,fun i ↦ (geelenGerards_aux_conn _).mpr ⟨ne i,conn i⟩,
      fun i j h ↦ (edge i j h).choose_spec⟩,rfl⟩
  rintro ⟨M,rfl⟩
  have con i := (geelenGerards_aux_conn _).mp (M.connected i)
  exact ⟨fun i ↦ (con i).1,M.disjoint,fun i ↦ (con i).2,
    fun i j h ↦ ⟨0,M.adjacent h⟩⟩

end
end GroupOptimization.DeltaModularIP
end
