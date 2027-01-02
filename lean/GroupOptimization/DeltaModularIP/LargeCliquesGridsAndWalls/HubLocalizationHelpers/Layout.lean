import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.HubLocalizationHelpers.Ambient
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.RootedSetsWithAdjacentSpares

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Shared.Terminal

variable {E Θ W Z : Type} [Fintype E] [Fintype Θ] [AddCommGroup W] [Module 𝔽₂ W]
  [AddCommGroup Z] [Module 𝔽₂ Z]

open Matrix Shared.Block

section

variable (H : Hub E) (I : Set (Nodes H.T))

private def largeCliquesForceGraphicFrame_aux_ordinary (u : H.O) : hubLocalization_aux_ambient H := ((hubLocalization_aux_unit u,0),0)

private def largeCliquesForceGraphicFrame_aux_hub (h : Cliques.Bits H.a) : hubLocalization_aux_ambient H := ((0,h),0)

private def largeCliquesForceGraphicFrame_aux_offers (b : H.B) (h : Cliques.Bits H.a) :=
  ∃ u, H.Reads b (hubLocalization_aux_unit u,h)

private def largeCliquesForceGraphicFrame_aux_offered (h : Cliques.Bits H.a) :=
  ∃ b, largeCliquesForceGraphicFrame_aux_ext H I b ∧ largeCliquesForceGraphicFrame_aux_offers H b h

private theorem largeCliquesForceGraphicFrame_aux_zeroPrivate (z) (h : z ∈ largeCliquesForceGraphicFrame_aux_private H) :
    (combination H.column z).2 = 0 := by
  rw [largeCliquesForceGraphicFrame_aux_value,Prod.snd_sum]
  exact (largeCliquesForceGraphicFrame_aux_value H.priv z).symm.trans (LinearMap.mem_ker.mp h)

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_unitNe (i : H.O) : hubLocalization_aux_unit i ≠ 0 := by
  intro eq
  simpa [hubLocalization_aux_unit] using congrFun eq i

private theorem largeCliquesForceGraphicFrame_aux_noOrdinary {V : BinarySpace E} {d : ℕ}
    (pres : H.Presentation V d) (groups : H.Groups)
    (j : H.C) (b : H.B) (tag : H.group j = some b)
    (z) (hz : Pair.Elementary (largeCliquesForceGraphicFrame_aux_on H j) z) (zero : (combination H.column z).1.1 = 0) :
    combination H.column z = 0 ∨ ∃ h h', largeCliquesForceGraphicFrame_aux_offers H b h ∧ largeCliquesForceGraphicFrame_aux_offers H b h' ∧
      combination H.column z = largeCliquesForceGraphicFrame_aux_hub H h + largeCliquesForceGraphicFrame_aux_hub H h' := by
  have ne : H.contact j ≠ ∅ := fun h ↦ by
    have eq := (groups.1 j).mpr h
    rw [tag] at eq
    contradiction
  obtain ⟨u,hu⟩ := Set.nonempty_iff_ne_empty.mpr ne
  obtain ⟨y,hy,hs,live⟩ := largeCliquesForceGraphicFrame_aux_splitWord H pres j u hu z hz zero
  let a := (combination H.column y).1
  let c := (combination H.column (z+y)).1
  have ya : H.Reads b (a.1,a.2) := (largeCliquesForceGraphicFrame_aux_read H j b tag y hy).1
  have sc : H.Reads b (c.1,c.2) := (largeCliquesForceGraphicFrame_aux_read H j b tag _ hs).1
  have eq : c.1 = a.1 := by
    simp [c,a,map_add,zero]
  have nz : a.1 ≠ 0 := fun e ↦ live (congrFun e u)
  have pr := largeCliquesForceGraphicFrame_aux_zeroPrivate H z (Pair.mem_onSet.mp hz.1).1
  have hub : (combination H.column z).1.2 = a.2 + c.2 := by
    change _ = (combination H.column y).1.2 + (combination H.column (z+y)).1.2
    rw [map_add,Prod.fst_add,Prod.snd_add,add_left_comm,hubLocalization_aux_twice,add_zero]
  have both : combination H.column z = largeCliquesForceGraphicFrame_aux_hub H a.2 + largeCliquesForceGraphicFrame_aux_hub H c.2 := by
    exact Prod.ext (Prod.ext (zero.trans (add_zero _).symm) hub) (pr.trans (add_zero _).symm)
  have one := (groups.2.2 b _ _ ya).resolve_left nz
  have two := (groups.2.2 b _ _ sc).resolve_left (eq ▸ nz)
  rcases one with ⟨i,l,il,p,ea⟩|⟨i,p,_⟩
  · rcases two with ⟨_,_,_,_,ec⟩|⟨v,s,_⟩
    · left
      rw [both,ea,ec]
      simp [largeCliquesForceGraphicFrame_aux_hub]
    have diff := (congrArg support ((eq.trans p).symm.trans s))
    change support (Relations.pair i l) = _ at diff
    rw [Relations.support_pair il] at diff
    have count := congrArg Set.ncard diff
    simp [Set.ncard_pair il] at count
  right
  exact ⟨a.2,c.2,⟨i,by rwa [p] at ya⟩,⟨i,by rwa [eq.trans p] at sc⟩,both⟩

end

section

variable (H : Hub E) (I : Set (Nodes H.T))

private def largeCliquesForceGraphicFrame_aux_ends : Set H.O := {u | ∃ b, largeCliquesForceGraphicFrame_aux_ext H I b ∧ u ∈ H.T b}

private def largeCliquesForceGraphicFrame_aux_alphabet : Set (hubLocalization_aux_ambient H) :=
  largeCliquesForceGraphicFrame_aux_ordinary H '' largeCliquesForceGraphicFrame_aux_ends H I ∪ largeCliquesForceGraphicFrame_aux_hub H '' {h | largeCliquesForceGraphicFrame_aux_offered H I h}

private theorem largeCliquesForceGraphicFrame_aux_letters {V : BinarySpace E} {d : ℕ} (pres : H.Presentation V d)
    (groups : H.Groups) (w) (hw : Elementary (largeCliquesForceGraphicFrame_aux_exteriorSpace H I) w) :
    ∃ a ∈ largeCliquesForceGraphicFrame_aux_alphabet H I, ∃ c ∈ largeCliquesForceGraphicFrame_aux_alphabet H I, combination H.column w = a+c := by
  have e := Pair.elementary_of_onSet (show Pair.Elementary (largeCliquesForceGraphicFrame_aux_exteriorSpace H I) w from hw)
  obtain ⟨j,sub⟩ := e.one_cell (largeCliquesForceGraphicFrame_aux_splitPrivate H pres)
  have ew : Pair.Elementary (largeCliquesForceGraphicFrame_aux_on H j) w :=
    ⟨Pair.mem_onSet.mpr ⟨e.1,sub⟩,e.2.1,fun y hy ↦ e.2.2 y (Pair.mem_onSet.mp hy).1⟩
  obtain ⟨a,ha⟩ := Function.ne_iff.mp e.2.1
  have eq : H.component a = j := sub ha
  obtain ⟨b,hb,out⟩ := largeCliquesForceGraphicFrame_aux_exteriorTag H I a ((Pair.mem_onSet.mp hw.1).2 ha)
  rw [eq] at hb
  obtain ⟨r,s⟩ := largeCliquesForceGraphicFrame_aux_read H j b hb w ew
  have ord (u) (h : u ∈ H.T b) : largeCliquesForceGraphicFrame_aux_ordinary H u ∈ largeCliquesForceGraphicFrame_aux_alphabet H I :=
    Or.inl ⟨u,⟨b,out,h⟩,rfl⟩
  have hub (h) (p : largeCliquesForceGraphicFrame_aux_offers H b h) : largeCliquesForceGraphicFrame_aux_hub H h ∈ largeCliquesForceGraphicFrame_aux_alphabet H I :=
    Or.inr ⟨h,⟨b,out,p⟩,rfl⟩
  have priv := largeCliquesForceGraphicFrame_aux_zeroPrivate H w e.1
  rcases groups.2.2 b _ _ r with zero|⟨u,v,ne,hu,hv⟩|⟨u,hu,_⟩
  · rcases largeCliquesForceGraphicFrame_aux_noOrdinary H pres groups j b hb w ew zero with h|⟨x,y,p,q,h⟩
    · obtain ⟨u,hu,_⟩ := out
      exact ⟨_,ord u hu,_,ord u hu,by rw [h]; simp [largeCliquesForceGraphicFrame_aux_ordinary,hubLocalization_aux_twice]; rfl⟩
    exact ⟨_,hub x p,_,hub y q,h⟩
  · change _ = Relations.pair u v at hu
    rw [hu,Relations.support_pair ne] at s
    exact ⟨_,ord u (s (by simp)),_,ord v (s (by simp)),
      Prod.ext (Prod.ext hu (hv.trans (add_zero _).symm)) (priv.trans (add_zero _).symm)⟩
  · have read : largeCliquesForceGraphicFrame_aux_offers H b (combination H.column w).1.2 := ⟨u,by
      have m : H.Reads b ((combination H.column w).1.1,(combination H.column w).1.2) := r
      rwa [hu] at m⟩
    rw [hu] at s
    exact ⟨_,ord u (s (by simp)),_,hub _ read,
      Prod.ext (Prod.ext (hu.trans (add_zero _).symm) (zero_add _).symm)
        (priv.trans (add_zero _).symm)⟩

end

section

variable (H : Hub E) (I : Set (Nodes H.T)) (N : Set H.O)

private abbrev largeCliquesForceGraphicFrame_aux_space := (hubLocalization_aux_ambient H ⧸ H.K₀) × 𝔽₂

private def largeCliquesForceGraphicFrame_aux_vertex (y : hubLocalization_aux_ambient H) : largeCliquesForceGraphicFrame_aux_space H := (H.K₀.mkQ y,1)

private def largeCliquesForceGraphicFrame_aux_inner (e : E) : largeCliquesForceGraphicFrame_aux_space H :=
  if e ∈ largeCliquesForceGraphicFrame_aux_interior H I then (H.K₀.mkQ (H.column e),0) else 0

private def largeCliquesForceGraphicFrame_aux_coords : hubLocalization_aux_ambient H →ₗ[𝔽₂] (N → 𝔽₂) where
  toFun y i := y.1.1 i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def largeCliquesForceGraphicFrame_aux_encode : hubLocalization_aux_ambient H →ₗ[𝔽₂] largeCliquesForceGraphicFrame_aux_space H × (N → 𝔽₂) :=
  let r := largeCliquesForceGraphicFrame_aux_coords H N
  let u := combination (fun v : N ↦ largeCliquesForceGraphicFrame_aux_ordinary H v.val)
  ((H.K₀.mkQ.comp (LinearMap.id - u.comp r)).prod
    ((∑ i, LinearMap.proj i : (N → 𝔽₂) →ₗ[𝔽₂] 𝔽₂).comp r)).prod r

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_encodeZero (y : hubLocalization_aux_ambient H) (hy : largeCliquesForceGraphicFrame_aux_coords H N y = 0) :
    largeCliquesForceGraphicFrame_aux_encode H N y = ((H.K₀.mkQ y,0),0) := by
  simp [largeCliquesForceGraphicFrame_aux_encode,hy]

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_coordinate (v : N) : largeCliquesForceGraphicFrame_aux_coords H N (largeCliquesForceGraphicFrame_aux_ordinary H v.val) = hubLocalization_aux_unit v := by
  ext i
  by_cases h : i = v
  · subst i; simp [largeCliquesForceGraphicFrame_aux_coords,largeCliquesForceGraphicFrame_aux_ordinary,hubLocalization_aux_unit]
  have n : i.val ≠ v.val := fun e ↦ h (Subtype.ext e)
  simp [largeCliquesForceGraphicFrame_aux_coords,largeCliquesForceGraphicFrame_aux_ordinary,hubLocalization_aux_unit,Pi.single_eq_of_ne n]
  simp [h]

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_encodeUnit (v : N) :
    largeCliquesForceGraphicFrame_aux_encode H N (largeCliquesForceGraphicFrame_aux_ordinary H v.val) = ((0,1),hubLocalization_aux_unit v) := by
  simp [largeCliquesForceGraphicFrame_aux_encode,largeCliquesForceGraphicFrame_aux_coordinate,hubLocalization_aux_unit,combination_single]

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_hidden (cover : ∀ z ∈ H.K₀, hubLocalization_aux_flag H z ⊆ I)
    (outside : ∀ u ∈ N, Sum.inl u ∉ I) (y : hubLocalization_aux_ambient H) :
    largeCliquesForceGraphicFrame_aux_encode H N y = 0 ↔ y ∈ H.K₀ := by
  constructor
  · intro h
    have he : largeCliquesForceGraphicFrame_aux_coords H N y = 0 := congrArg Prod.snd h
    rw [largeCliquesForceGraphicFrame_aux_encodeZero H N _ he] at h
    exact (Submodule.Quotient.mk_eq_zero H.K₀).mp (congrArg (fun t ↦ t.1.1) h)
  intro hy
  have he : largeCliquesForceGraphicFrame_aux_coords H N y = 0 := by
    ext i
    exact by_contra fun hn ↦ outside _ i.property (cover y hy (.inl ⟨_,hn,rfl⟩))
  rw [largeCliquesForceGraphicFrame_aux_encodeZero H N _ he]
  exact Prod.ext (Prod.ext ((Submodule.Quotient.mk_eq_zero H.K₀).mpr hy) rfl) rfl

end

section

variable (H : Hub E) (I : Set (Nodes H.T)) (N : Set H.O)

private theorem largeCliquesForceGraphicFrame_aux_relation {V : BinarySpace E} {d : ℕ} (pres : H.Presentation V d) (z) :
    z ∈ Binary.dual V ↔ combination H.column z ∈ H.K₀ := by
  have rep := pres.2.2.1
  have eq : V = gainBalancingAtLargeCliqueModel_aux_rows (H.K₀.mkQ ∘ H.column) := by
    ext v
    rw [rep,gainBalancingAtLargeCliqueModel_aux_mem]
    constructor
    · rintro ⟨a,ha,reads⟩
      exact ⟨H.K₀.liftQ a ha,reads⟩
    rintro ⟨a,reads⟩
    refine ⟨a.comp H.K₀.mkQ,?_,reads⟩
    intro y hy
    rw [LinearMap.mem_ker,LinearMap.comp_apply,
      show H.K₀.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hy,map_zero]
  rw [eq,gainBalancingAtLargeCliqueModel_aux_dual,LinearMap.mem_ker,largeCliquesForceGraphicFrame_aux_value,largeCliquesForceGraphicFrame_aux_value,← Submodule.Quotient.mk_eq_zero H.K₀,
    ← Submodule.mkQ_apply,map_sum]
  rfl

private theorem largeCliquesForceGraphicFrame_aux_separate {V : BinarySpace E} {d : ℕ}
    (pres : H.Presentation V d) (cover : ∀ z ∈ H.K₀, hubLocalization_aux_flag H z ⊆ I)
    (z) (hz : combination H.column z ∈ H.K₀) :
    Device.keep (largeCliquesForceGraphicFrame_aux_interior H I)ᶜ z ∈ largeCliquesForceGraphicFrame_aux_exteriorSpace H I := by
  refine Pair.mem_onSet.mpr ⟨LinearMap.mem_ker.mpr ?_,Set.support_indicator_subset⟩
  let C := largeCliquesForceGraphicFrame_aux_tag H I ⁻¹' ({none} : Set (Option H.B))ᶜ
  change combination H.priv ((H.component ⁻¹' C).indicator z) = 0
  funext j
  rw [largeCliquesForceGraphicFrame_aux_blockSum H pres]
  split_ifs with hj
  · cases h : largeCliquesForceGraphicFrame_aux_tag H I j with
    | none => exact (hj h).elim
    | some b =>
      obtain ⟨tag,u,hu,out⟩ := (largeCliquesForceGraphicFrame_aux_tagged H I j b).mp h
      have eq : combination H.priv z = (combination H.column z).2 := by
        rw [largeCliquesForceGraphicFrame_aux_value,largeCliquesForceGraphicFrame_aux_value,Prod.snd_sum]; rfl
      rw [eq]
      exact by_contra fun nz ↦ out (cover _ hz (.inr ⟨j,b,tag,nz,u,hu,rfl⟩))
  · rfl

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_insideCoords {V : BinarySpace E} {d : ℕ}
    (pres : H.Presentation V d) (groups : H.Groups)
    (outside : ∀ u ∈ N, Sum.inl u ∉ I) (e) (he : e ∈ largeCliquesForceGraphicFrame_aux_interior H I) :
    largeCliquesForceGraphicFrame_aux_coords H N (H.column e) = 0 := by
  funext u
  by_contra hn
  have hit : u.val ∈ H.contact (H.component e) := pres.2.2.2.2.2.1 e hn
  cases h : H.group (H.component e) with
  | none => rw [(groups.1 _).mp h] at hit; exact hit
  | some b =>
    have eq := (largeCliquesForceGraphicFrame_aux_tagged H I _ b).mpr ⟨h,_,⟨_,h,hit⟩,outside _ u.property⟩
    have bad := (show largeCliquesForceGraphicFrame_aux_tag H I _ = none from he).symm.trans eq
    contradiction

end

section

variable (H : Hub E) (I : Set (Nodes H.T)) (N : Set H.O)

private def largeCliquesForceGraphicFrame_aux_project := (largeCliquesForceGraphicFrame_aux_encode H N).comp (combination H.column)

private theorem largeCliquesForceGraphicFrame_aux_decode {V : BinarySpace E} {d : ℕ}
    (pres : H.Presentation V d) (groups : H.Groups)
    (cover : ∀ z ∈ H.K₀, hubLocalization_aux_flag H z ⊆ I)
    (outside : ∀ u ∈ N, Sum.inl u ∉ I) (z) :
    let X := largeCliquesForceGraphicFrame_aux_interior H I
    z ∈ Binary.dual V ↔ Device.keep Xᶜ z ∈ largeCliquesForceGraphicFrame_aux_exteriorSpace H I ∧
      (combination (largeCliquesForceGraphicFrame_aux_inner H I) (Device.keep X z),0) + largeCliquesForceGraphicFrame_aux_project H N (Device.keep Xᶜ z) = 0 := by
  intro X
  have sum : Device.keep X z + Device.keep Xᶜ z = z := by
    funext e
    by_cases h : e ∈ X <;> simp [Device.keep,h]
  have eq : (combination (largeCliquesForceGraphicFrame_aux_inner H I) (Device.keep X z), (0 : N → 𝔽₂)) =
      largeCliquesForceGraphicFrame_aux_project H N (Device.keep X z) := by
    rw [largeCliquesForceGraphicFrame_aux_project,LinearMap.comp_apply,largeCliquesForceGraphicFrame_aux_value,largeCliquesForceGraphicFrame_aux_value,map_sum]
    have sub : support (Device.keep X z) ⊆ X := Set.support_indicator_subset
    change (LinearMap.inl 𝔽₂ (largeCliquesForceGraphicFrame_aux_space H) (N → 𝔽₂))
      (∑ e with Device.keep X z e ≠ 0, largeCliquesForceGraphicFrame_aux_inner H I e) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e he
    have h := sub (Finset.mem_filter.mp he).2
    rw [largeCliquesForceGraphicFrame_aux_encodeZero H N _ (largeCliquesForceGraphicFrame_aux_insideCoords H I N pres groups outside e h),largeCliquesForceGraphicFrame_aux_inner,ite_eq_left h]
    rfl
  rw [largeCliquesForceGraphicFrame_aux_relation H pres,eq,← map_add,sum,largeCliquesForceGraphicFrame_aux_project,LinearMap.comp_apply,largeCliquesForceGraphicFrame_aux_hidden H I N cover outside]
  exact ⟨fun h ↦ ⟨largeCliquesForceGraphicFrame_aux_separate H I pres cover z h,h⟩,And.right⟩

variable {A : Type} (a : A → hubLocalization_aux_ambient H)

private theorem largeCliquesForceGraphicFrame_aux_readLetters {V : BinarySpace E} {d : ℕ}
    (pres : H.Presentation V d) (groups : H.Groups)
    (words : largeCliquesForceGraphicFrame_aux_alphabet H I ⊆ Set.range a ∪ largeCliquesForceGraphicFrame_aux_ordinary H '' N)
    (dis : ∀ i, largeCliquesForceGraphicFrame_aux_coords H N (a i) = 0)
    (w) (hw : Elementary (largeCliquesForceGraphicFrame_aux_exteriorSpace H I) w) :
    ∃ i j, largeCliquesForceGraphicFrame_aux_project H N w =
      largeCliquesForceGraphicFrame_aux_point N (largeCliquesForceGraphicFrame_aux_vertex H ∘ a) i + largeCliquesForceGraphicFrame_aux_point N (largeCliquesForceGraphicFrame_aux_vertex H ∘ a) j := by
  let δ : largeCliquesForceGraphicFrame_aux_space H × (N → 𝔽₂) := ((0,1),0)
  have shift (y) (hy : y ∈ largeCliquesForceGraphicFrame_aux_alphabet H I) :
      ∃ i, largeCliquesForceGraphicFrame_aux_encode H N y = largeCliquesForceGraphicFrame_aux_point N (largeCliquesForceGraphicFrame_aux_vertex H ∘ a) i + δ := by
    rcases words hy with ⟨i,rfl⟩|⟨u,hu,rfl⟩
    · refine ⟨Sum.inl i,?_⟩
      rw [largeCliquesForceGraphicFrame_aux_encodeZero H N _ (dis i)]
      simp [largeCliquesForceGraphicFrame_aux_point,largeCliquesForceGraphicFrame_aux_vertex,δ,CharTwo.add_self_eq_zero]
    refine ⟨Sum.inr ⟨u,hu⟩,?_⟩
    rw [largeCliquesForceGraphicFrame_aux_encodeUnit H N ⟨u,hu⟩]
    simp [largeCliquesForceGraphicFrame_aux_point,δ]
  obtain ⟨u,hu,v,hv,eq⟩ := largeCliquesForceGraphicFrame_aux_letters H I pres groups w hw
  obtain ⟨i,hi⟩ := shift _ hu
  obtain ⟨j,hj⟩ := shift _ hv
  have zero : δ + δ = 0 := by simp [δ,CharTwo.add_self_eq_zero]
  exact ⟨i,j,by rw [largeCliquesForceGraphicFrame_aux_project,LinearMap.comp_apply,eq,map_add,hi,hj,add_add_add_comm,
    zero,add_zero]⟩

end

section

variable (H : Hub E) (I : Set (Nodes H.T)) (N : Set H.O)
    {A : Type} [Fintype A] (a : A → hubLocalization_aux_ambient H)

def largeCliquesForceGraphicFrame_aux_display :=
  gainBalancingAtLargeCliqueModel_aux_rows (Sum.elim (largeCliquesForceGraphicFrame_aux_inner H I) (fun e : A × A ↦ largeCliquesForceGraphicFrame_aux_vertex H (a e.1) + largeCliquesForceGraphicFrame_aux_vertex H (a e.2)))

private theorem largeCliquesForceGraphicFrame_aux_junction {V : BinarySpace E} {d k : ℕ}
    (pres : H.Presentation V d) (groups : H.Groups)
    (cover : ∀ z ∈ H.K₀, hubLocalization_aux_flag H z ⊆ I) (outside : ∀ u ∈ N, Sum.inl u ∉ I)
    (words : largeCliquesForceGraphicFrame_aux_alphabet H I ⊆ Set.range a ∪ largeCliquesForceGraphicFrame_aux_ordinary H '' N)
    (dis : ∀ i, largeCliquesForceGraphicFrame_aux_coords H N (a i) = 0) (S : Set A)
    (ind : LinearIndepOn 𝔽₂ (largeCliquesForceGraphicFrame_aux_vertex H ∘ a) S) (size : 4 * 2 ^ f k < S.ncard)
    (minor : layers (largeCliquesForceGraphicFrame_aux_display H I a) ≤ k) : largeCliquesForceGraphicFrame_aux_Junction H I V k := by
  refine ⟨largeCliquesForceGraphicFrame_aux_index H I,A,N,largeCliquesForceGraphicFrame_aux_space H,inferInstance,inferInstance,inferInstance,inferInstance,
    largeCliquesForceGraphicFrame_aux_vertex H ∘ a,largeCliquesForceGraphicFrame_aux_inner H I,LinearMap.snd _ _ _,S,largeCliquesForceGraphicFrame_aux_exteriorSpace H I,largeCliquesForceGraphicFrame_aux_project H N,
    largeCliquesForceGraphicFrame_aux_visibleTag H I,fun _ ↦ rfl,?_,ind,size,minor,Pair.supported_onSet _ _,largeCliquesForceGraphicFrame_aux_piecesInd H I pres,
    largeCliquesForceGraphicFrame_aux_readLetters H I N a pres groups words dis,largeCliquesForceGraphicFrame_aux_decode H I N pres groups cover outside⟩
  intro i
  simp [largeCliquesForceGraphicFrame_aux_inner]; split <;> rfl

end

section

open GraphicFrames

def largeCliquesForceGraphicFrame_aux_cut {U : Type} (G : SimpleGraph U) (I B : Set U) :=
  (∀ v, v ∈ I ∨ v ∈ B) ∧ ∀ ⦃u v⦄, G.Adj u v → u ∈ I → u ∉ B → v ∈ I

theorem largeCliquesForceGraphicFrame_aux_cutIff {U : Type} (G : SimpleGraph U) (I B : Set U) :
    largeCliquesForceGraphicFrame_aux_cut G I B ↔ Separation G I B := by
  constructor
  · rintro ⟨cover,closed⟩
    refine ⟨Set.eq_univ_of_forall cover,?_⟩
    rintro ⟨x,hx,y,hy,edge⟩
    exact hy.2 (closed edge hx.1 hx.2)
  rintro ⟨cover,sep⟩
  have all (x) : x ∈ I ∨ x ∈ B := show x ∈ I ∪ B by rw [cover]; trivial
  refine ⟨all,?_⟩
  intro x y edge hx nx
  by_contra ny
  exact sep ⟨x,⟨hx,nx⟩,y,⟨(all _).resolve_left ny,ny⟩,edge⟩

private theorem largeCliquesForceGraphicFrame_aux_reverse {U : Type} {G : SimpleGraph U} {I B : Set U} (cut : largeCliquesForceGraphicFrame_aux_cut G I B) :
    largeCliquesForceGraphicFrame_aux_cut G B I := by
  refine ⟨fun x ↦ (cut.1 x).symm,?_⟩
  intro u v e _ no
  by_contra h
  exact no (cut.2 e.symm ((cut.1 v).resolve_right h) h)

private theorem largeCliquesForceGraphicFrame_aux_miss {U : Type} [Fintype U] {p : ℕ} {G : SimpleGraph U}
    (M : CliqueModel G p) {I B : Set U} (old : Encloses M ∅ I B) (D : Set U)
    (big : (I ∩ B).ncard + D.ncard < p) : ∃ i, Disjoint (M.branch i) (I ∪ D) := by
  have bound := (enclosures G M).1 I B old
  have le := (Set.ncard_union_le {i | ¬ Disjoint (M.branch i) I}
    {i | ¬ Disjoint (M.branch i) D}).trans
      (Nat.add_le_add bound (Signed.touched M.branch M.disjoint D))
  obtain ⟨i,hi⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard
    (t := (Set.univ : Set (Fin p))) (le.trans_lt (by simpa using big))
  exact ⟨i,Set.disjoint_union_right.mpr ⟨by_contra fun h ↦ hi.2 (.inl h),
    by_contra fun h ↦ hi.2 (.inr h)⟩⟩

variable (H : Hub E) {m : ℕ} (M : CliqueModel H.adjacency m)

def largeCliquesForceGraphicFrame_aux_types (I : Set (Nodes H.T)) : Set (Cliques.Bits H.a) :=
  {h | largeCliquesForceGraphicFrame_aux_offered H I h}

def largeCliquesForceGraphicFrame_aux_stars (I : Set (Nodes H.T)) : Set {b // (H.T b).ncard = 3} :=
  Sum.inr ⁻¹' I

def largeCliquesForceGraphicFrame_aux_score (c : ℕ) (I B : Set (Nodes H.T)) :=
  (I ∩ B).ncard + c * (largeCliquesForceGraphicFrame_aux_types H I).ncard

def largeCliquesForceGraphicFrame_aux_secondary (I B : Set (Nodes H.T)) :=
  (largeCliquesForceGraphicFrame_aux_stars H (I ∩ B)).ncard + (largeCliquesForceGraphicFrame_aux_stars H B).ncard

def largeCliquesForceGraphicFrame_aux_best (c : ℕ) (L I B : Set (Nodes H.T)) :=
  Encloses M L I B ∧
  ∀ X Y, Encloses M L X Y → largeCliquesForceGraphicFrame_aux_score H c I B ≤ largeCliquesForceGraphicFrame_aux_score H c X Y ∧
    (largeCliquesForceGraphicFrame_aux_score H c X Y ≤ largeCliquesForceGraphicFrame_aux_score H c I B → largeCliquesForceGraphicFrame_aux_secondary H I B ≤ largeCliquesForceGraphicFrame_aux_secondary H X Y)

omit [Fintype E] in
theorem largeCliquesForceGraphicFrame_aux_choose (c : ℕ) (L I B : Set (Nodes H.T)) (start : Encloses M L I B) :
    ∃ X Y, largeCliquesForceGraphicFrame_aux_best H M c L X Y ∧ largeCliquesForceGraphicFrame_aux_score H c X Y ≤ largeCliquesForceGraphicFrame_aux_score H c I B := by
  let F : Set (Set (Nodes H.T) × Set (Nodes H.T)) := {p | Encloses M L p.1 p.2}
  let f := Function.uncurry (largeCliquesForceGraphicFrame_aux_score H c)
  obtain ⟨p,hp,min⟩ := Set.exists_min_image F f F.toFinite ⟨(I,B),start⟩
  let F' := {q ∈ F | f q ≤ f p}
  obtain ⟨q,⟨hq,le⟩,minimal⟩ := Set.exists_min_image F' (Function.uncurry (largeCliquesForceGraphicFrame_aux_secondary H))
    F'.toFinite ⟨p,hp,le_rfl⟩
  exact ⟨q.1,q.2,⟨hq,fun X Y h ↦ ⟨le.trans (min (X,Y) h),fun hh ↦
    minimal (X,Y) ⟨h,hh.trans le⟩⟩⟩,le.trans (min (I,B) start)⟩

end

section

open GraphicFrames

variable (H : Hub E)

private def largeCliquesForceGraphicFrame_aux_extra (I : Set (Nodes H.T)) (b : {b // (H.T b).ncard = 3}) :=
  (Sum.inl '' H.T b.val : Set (Nodes H.T)) \ I

private def largeCliquesForceGraphicFrame_aux_augment (I : Set (Nodes H.T)) (b : {b // (H.T b).ncard = 3}) :=
  insert (Sum.inr b) (I ∪ largeCliquesForceGraphicFrame_aux_extra H I b)

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_move {I B : Set (Nodes H.T)} (cut : largeCliquesForceGraphicFrame_aux_cut H.adjacency I B) (b : {b // (H.T b).ncard = 3}) :
    largeCliquesForceGraphicFrame_aux_cut H.adjacency (largeCliquesForceGraphicFrame_aux_augment H I b) (B \ {Sum.inr b}) ∧
    (largeCliquesForceGraphicFrame_aux_augment H I b ∩ (B \ {Sum.inr b})).ncard ≤
      ((I ∩ B) \ {Sum.inr b}).ncard + (largeCliquesForceGraphicFrame_aux_extra H I b).ncard ∧
    largeCliquesForceGraphicFrame_aux_stars H (largeCliquesForceGraphicFrame_aux_augment H I b ∩ (B \ {Sum.inr b})) ⊆ largeCliquesForceGraphicFrame_aux_stars H (I ∩ B) \ {b} ∧
    (Sum.inr b ∈ I → largeCliquesForceGraphicFrame_aux_stars H (largeCliquesForceGraphicFrame_aux_augment H I b) ⊆ largeCliquesForceGraphicFrame_aux_stars H I) := by
  have keep (i) (h : Sum.inr i ∈ largeCliquesForceGraphicFrame_aux_augment H I b) : i = b ∨ Sum.inr i ∈ I := by
    rcases h with eq | h | ⟨⟨_,_,eq⟩,_⟩
    · exact .inl (Sum.inr.inj eq)
    · exact .inr h
    · contradiction
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro x
    by_cases e : x = Sum.inr b
    · exact .inl (.inl e)
    exact (cut.1 x).imp (fun h ↦ .inr (.inl h)) fun h ↦ ⟨h,e⟩
  · intro u v edge hu nu
    by_cases eq : u = Sum.inr b
    · subst u
      by_cases hv : v ∈ I
      · exact .inr (.inl hv)
      refine .inr (.inr ⟨?_,hv⟩)
      cases v with
      | inl w => exact ⟨w,edge.2.resolve_right id,rfl⟩
      | inr i => exact (edge.2.elim id id).elim
    have no : u ∉ B := fun h ↦ nu ⟨h,eq⟩
    exact .inr (.inl (cut.2 edge ((cut.1 u).resolve_right no) no))
  · apply le_trans _ (Set.ncard_union_le _ _)
    refine Set.ncard_le_ncard ?_
    rintro x ⟨hx,hb,hne⟩
    rcases hx with e|h|h
    · exact (hne e).elim
    · exact .inl ⟨⟨h,hb⟩,hne⟩
    · exact .inr h
  · rintro i ⟨hi,hb,hne⟩
    have ne : i ≠ b := fun e ↦ hne (congrArg Sum.inr e)
    exact ⟨⟨(keep i hi).resolve_left ne,hb⟩,ne⟩
  intro inI i hi
  exact (keep i hi).elim (fun e ↦ e.symm ▸ inI) id

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_typesAnti {I J : Set (Nodes H.T)}
    (sub : ∀ u : H.O, Sum.inl u ∈ I → Sum.inl u ∈ J) :
    largeCliquesForceGraphicFrame_aux_types H J ⊆ largeCliquesForceGraphicFrame_aux_types H I := by
  rintro h ⟨b,⟨u,hu,out⟩,read⟩
  exact ⟨b,⟨u,hu,fun hit ↦ out (sub _ hit)⟩,read⟩

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_few {I B : Set (Nodes H.T)} (cut : largeCliquesForceGraphicFrame_aux_cut H.adjacency I B) (b : {b // (H.T b).ncard = 3}) :
    (largeCliquesForceGraphicFrame_aux_extra H I b).ncard + (largeCliquesForceGraphicFrame_aux_extra H B b).ncard ≤ 3 := by
  have dis : Disjoint (largeCliquesForceGraphicFrame_aux_extra H I b) (largeCliquesForceGraphicFrame_aux_extra H B b) :=
    Set.disjoint_left.mpr fun i h k ↦ (cut.1 i).elim h.2 k.2
  rw [← Set.ncard_union_eq dis]
  exact (Set.ncard_le_ncard (Set.union_subset Set.sdiff_subset Set.sdiff_subset)).trans
    ((Set.ncard_image_le (H.T b.val).toFinite).trans_eq b.property)

end

section

open GraphicFrames

variable (H : Hub E) {m c : ℕ} (M : CliqueModel H.adjacency m)
    {L I B : Set (Nodes H.T)}

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_push (opt : largeCliquesForceGraphicFrame_aux_best H M c L I B)
    (big : (I ∩ B).ncard + 2 < m) (b : {b // (H.T b).ncard = 3}) (hb : Sum.inr b ∈ B)
    (small : (largeCliquesForceGraphicFrame_aux_extra H I b).ncard ≤ 1)
    (cost : ((I ∩ B) \ {Sum.inr b}).ncard + (largeCliquesForceGraphicFrame_aux_extra H I b).ncard ≤ (I ∩ B).ncard) :
    False := by
  obtain ⟨cut,le,sub,_⟩ := largeCliquesForceGraphicFrame_aux_move H opt.1.1 b
  have inc : I ⊆ largeCliquesForceGraphicFrame_aux_augment H I b := fun _ h ↦ .inr (.inl h)
  have D := Set.ncard_insert_le (Sum.inr b) (largeCliquesForceGraphicFrame_aux_extra H I b)
  obtain ⟨i,miss⟩ := largeCliquesForceGraphicFrame_aux_miss M ⟨opt.1.1,Set.empty_subset _,opt.1.2.2⟩
    (insert (Sum.inr b) (largeCliquesForceGraphicFrame_aux_extra H I b)) (by omega)
  have enc : Encloses M L (largeCliquesForceGraphicFrame_aux_augment H I b) (B \ {Sum.inr b}) := by
    refine ⟨cut,opt.1.2.1.trans inc,i,miss.mono_right ?_⟩
    rintro x (e|h|h)
    · exact .inr (.inl e)
    · exact .inl h
    · exact .inr (.inr h)
  have h := (opt.2 _ _ enc).2 (Nat.add_le_add (le.trans cost)
    (Nat.mul_le_mul_left c (Set.ncard_le_ncard (largeCliquesForceGraphicFrame_aux_typesAnti H (fun _ h ↦ inc h)))))
  have less : largeCliquesForceGraphicFrame_aux_stars H (B \ {Sum.inr b}) ⊂ largeCliquesForceGraphicFrame_aux_stars H B :=
    ⟨fun _ hx ↦ hx.1,fun e ↦ (e (show b ∈ largeCliquesForceGraphicFrame_aux_stars H B from hb)).2 rfl⟩
  exact (Nat.add_lt_add_of_le_of_lt (Set.ncard_le_ncard (sub.trans Set.sdiff_subset))
    (Set.ncard_lt_ncard less)).not_ge h

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_normalize (opt : largeCliquesForceGraphicFrame_aux_best H M c L I B)
    (big : (I ∩ B).ncard + 2 < m) (ordinary : ∀ b, Sum.inr b ∉ L)
    (b : {b // (H.T b).ncard = 3}) : Sum.inr b ∉ I ∩ B := by
  rintro ⟨hi,hb⟩
  have n := Set.ncard_sdiff_singleton_add_one (show Sum.inr b ∈ I ∩ B from ⟨hi,hb⟩)
  have sum := largeCliquesForceGraphicFrame_aux_few H opt.1.1 b
  by_cases sm : (largeCliquesForceGraphicFrame_aux_extra H I b).ncard ≤ 1
  · exact largeCliquesForceGraphicFrame_aux_push H M opt big b hb sm (by omega)
  obtain ⟨cut,le,sub,keep⟩ := largeCliquesForceGraphicFrame_aux_move H (largeCliquesForceGraphicFrame_aux_reverse opt.1.1) b
  obtain ⟨i,miss⟩ := opt.1.2.2
  have enc : Encloses M L (I \ {Sum.inr b}) (largeCliquesForceGraphicFrame_aux_augment H B b) :=
    ⟨largeCliquesForceGraphicFrame_aux_reverse cut,fun x h ↦ ⟨opt.1.2.1 h,fun e ↦ ordinary b ((show x = Sum.inr b from e) ▸ h)⟩,
      i,miss.mono_right Set.sdiff_subset⟩
  rw [Set.inter_comm B I,Set.inter_comm (largeCliquesForceGraphicFrame_aux_augment H B b)] at le sub
  have h := (opt.2 _ _ enc).2 (Nat.add_le_add (le.trans (by omega))
    (Nat.mul_le_mul_left c (Set.ncard_le_ncard (largeCliquesForceGraphicFrame_aux_typesAnti H (fun _ h ↦ ⟨h,by simp⟩)))))
  have less := Set.ncard_sdiff_singleton_lt_of_mem (show b ∈ largeCliquesForceGraphicFrame_aux_stars H (I ∩ B) from ⟨hi,hb⟩)
  exact (Nat.add_lt_add_of_lt_of_le ((Set.ncard_le_ncard sub).trans_lt less)
    (Set.ncard_le_ncard (keep hb))).not_ge h

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_active (opt : largeCliquesForceGraphicFrame_aux_best H M c L I B)
    (big : (I ∩ B).ncard + 2 < m)
    (b : {b // (H.T b).ncard = 3}) (hb : Sum.inr b ∈ B) : largeCliquesForceGraphicFrame_aux_ext H I b.val := by
  by_contra no
  have empty : largeCliquesForceGraphicFrame_aux_extra H I b = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨⟨u,hu,rfl⟩,out⟩
    exact no ⟨u,hu,out⟩
  apply largeCliquesForceGraphicFrame_aux_push H M opt big b hb
  · simp [empty]
  simp [empty,Set.ncard_sdiff_singleton_le]

end

section

open GraphicFrames

variable (H : Hub E) {m p c : ℕ} (M : CliqueModel H.adjacency m)
    {L I B : Set (Nodes H.T)}

def largeCliquesForceGraphicFrame_aux_outer (X : Set (Nodes H.T)) : SimpleGraph (Nodes H.T) :=
  H.adjacency ⊓ SimpleGraph.fromRel (fun u _ ↦ u ∉ X)

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_survive (enc : Encloses M L I B) (size : p + (I ∩ B).ncard ≤ m) :
    ∃ C : CliqueModel (largeCliquesForceGraphicFrame_aux_outer H I) p, ∀ i, Disjoint (C.branch i) I ∧
      ∃ j, C.branch i = M.branch j := by
  let D := {i | ¬ Disjoint (M.branch i) I}
  have le : D.ncard ≤ (I ∩ B).ncard :=
    (enclosures H.adjacency M).1 I B ⟨enc.1,Set.empty_subset _,enc.2.2⟩
  have sum := Set.ncard_add_ncard_compl D
  rw [Nat.card_fin] at sum
  obtain ⟨a⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin p) ≤ Fintype.card ↥(Dᶜ : Set (Fin m)) by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; omega)
  let r := fun i ↦ (a i).val
  have inj : Injective r := Subtype.val_injective.comp a.injective
  have miss (i) : Disjoint (M.branch (r i)) I := by_contra (a i).property
  have edge (i x) (hx : x ∈ M.branch (r i)) (y) (h : H.adjacency.Adj x y) :
      (largeCliquesForceGraphicFrame_aux_outer H I).Adj x y := ⟨h,h.ne,Or.inl (Set.disjoint_left.mp (miss i) hx)⟩
  refine ⟨⟨M.branch ∘ r,fun i j ne ↦ M.disjoint (inj.ne ne),?_,?_⟩,fun i ↦ ⟨miss i,r i,rfl⟩⟩
  · intro i
    exact (M.connected (r i)).mono (fun x y h ↦ edge i x.val x.property y.val h)
  intro i j ne
  obtain ⟨x,hx,y,hy,h⟩ := M.adjacent (inj.ne ne)
  exact ⟨x,hx,y,hy,edge i x hx y h⟩

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_join (opt : largeCliquesForceGraphicFrame_aux_best H M c L I B) (C : CliqueModel (largeCliquesForceGraphicFrame_aux_outer H I) p)
    (surv : ∀ i, Disjoint (C.branch i) I ∧ ∃ j, C.branch i = M.branch j)
    {X Y S} (sep : Encloses C S X Y) (sub : I ∩ B ⊆ X) :
    largeCliquesForceGraphicFrame_aux_score H c I B ≤ (X ∩ Y).ncard + c * (largeCliquesForceGraphicFrame_aux_types H (I ∪ X)).ncard := by
  have enc : Encloses M L (I ∪ X) (B ∩ Y) := by
    refine ⟨⟨?_,?_⟩,opt.1.2.1.trans Set.subset_union_left,?_⟩
    · intro x
      by_cases hx : x ∈ I ∪ X
      · exact .inl hx
      exact .inr ⟨(opt.1.1.1 x).resolve_left (fun h ↦ hx (.inl h)),
        (sep.1.1 x).resolve_left (fun h ↦ hx (.inr h))⟩
    · intro u v edge hu no
      by_cases hb : u ∈ B
      · by_cases hv : v ∈ I
        · exact .inl hv
        have hx : u ∈ X := hu.elim (fun hi ↦ sub ⟨hi,hb⟩) id
        exact .inr (sep.1.2 ⟨edge,edge.ne,.inr hv⟩ hx (fun y ↦ no ⟨hb,y⟩))
      exact .inl (opt.1.1.2 edge ((opt.1.1.1 _).resolve_right hb) hb)
    obtain ⟨i,h⟩ := sep.2.2
    obtain ⟨d,j,eq⟩ := surv i
    exact ⟨j,eq ▸ Set.disjoint_union_right.mpr ⟨d,h⟩⟩
  refine (opt.2 _ _ enc).1.trans (Nat.add_le_add ?_ le_rfl)
  refine Set.ncard_le_ncard ?_
  exact fun _ h ↦ ⟨h.1.elim (fun hi ↦ sub ⟨hi,h.2.1⟩) id,h.2.2⟩

end

section

open GraphicFrames

variable (H : Hub E) {m p c n : ℕ} (M : CliqueModel H.adjacency m)
    {L I B : Set (Nodes H.T)} (C : CliqueModel (largeCliquesForceGraphicFrame_aux_outer H I) p)

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_free (opt : largeCliquesForceGraphicFrame_aux_best H M c L I B)
    (surv : ∀ i, Disjoint (C.branch i) I ∧ ∃ j, C.branch i = M.branch j)
    (pos : 0 < p) : GraphicFrames.Free C (I ∩ B) := by
  refine ⟨⟨I ∩ B,Set.univ,⟨⟨fun _ ↦ .inr trivial,fun _ _ _ _ h ↦ (h trivial).elim⟩,
    le_rfl,⟨0,pos⟩,(surv _).1.mono_right Set.inter_subset_left⟩,by simp⟩,?_⟩
  intro X Y enc
  have le := largeCliquesForceGraphicFrame_aux_join H M opt C surv enc enc.2.1
  have mono := Nat.mul_le_mul_left c (Set.ncard_le_ncard
    (largeCliquesForceGraphicFrame_aux_typesAnti H (I := I) (J := I ∪ X) (fun _ h ↦ .inl h)))
  unfold largeCliquesForceGraphicFrame_aux_score at le
  omega

-- Penalty for losing one exterior spoke type dominates the cost of all roots
-- added so far and the two ends of every previously chosen witness.
omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_fresh (opt : largeCliquesForceGraphicFrame_aux_best H M c L I B)
    (surv : ∀ i, Disjoint (C.branch i) I ∧ ∃ j, C.branch i = M.branch j)
    (pen : 3*n < c) (big : 2*((I ∩ B).ncard + 3*n + 1) < p)
    {S D : Set (Nodes H.T)} (free : GraphicFrames.Free C S)
    (sub : I ∩ B ⊆ S) (s : S.ncard ≤ (I ∩ B).ncard + n)
    (d : D.ncard ≤ 2*n) (h) (hh : h ∈ largeCliquesForceGraphicFrame_aux_types H I) :
    ∃ b u, largeCliquesForceGraphicFrame_aux_offers H b h ∧ u ∈ H.T b ∧ Sum.inl u ∉ I ∪ S ∪ D ∧
      GraphicFrames.Free C (insert (Sum.inl u) S) := by
  obtain ⟨X,Y,great⟩ := (enclosures _ C).2.2.2.1 S S.ncard free.1 (by omega)
  obtain ⟨U,W,enc,le⟩ := free.1
  have size := (great.1.2 U W enc).trans le
  have old := great.1.1
  obtain ⟨j,miss⟩ := largeCliquesForceGraphicFrame_aux_miss C ⟨old.1,Set.empty_subset _,old.2.2⟩ D (by omega)
  have more : Encloses C S (X ∪ D) (Y ∪ D) := by
    refine ⟨⟨fun x ↦ (old.1.1 x).imp Or.inl Or.inl,?_⟩,old.2.1.trans Set.subset_union_left,j,miss⟩
    intro u v e hu no
    exact .inl (old.1.2 e (hu.resolve_right (fun hd ↦ no (.inr hd))) (fun hy ↦ no (.inl hy)))
  have charge := largeCliquesForceGraphicFrame_aux_join H M opt C surv more (sub.trans more.2.1)
  have still : h ∈ largeCliquesForceGraphicFrame_aux_types H (I ∪ (X ∪ D)) := by
    by_contra gone
    have strict : largeCliquesForceGraphicFrame_aux_types H (I ∪ (X ∪ D)) ⊂ largeCliquesForceGraphicFrame_aux_types H I :=
      ⟨largeCliquesForceGraphicFrame_aux_typesAnti H (fun _ hx ↦ .inl hx),fun he ↦ gone (he hh)⟩
    have diff := Nat.mul_le_mul_left c (Set.ncard_lt_ncard strict)
    rw [Nat.mul_succ] at diff
    have bound : ((X ∪ D) ∩ (Y ∪ D)).ncard ≤ S.ncard + D.ncard := by
      rw [← Set.inter_union_distrib_right]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add size le_rfl)
    unfold largeCliquesForceGraphicFrame_aux_score at charge
    omega
  obtain ⟨b,⟨u,hu,out⟩,read⟩ := still
  have hx : Sum.inl u ∉ X := fun e ↦ out (.inr (.inl e))
  refine ⟨b,u,read,hu,?_,(enclosures _ C).2.2.2.2 S X Y _ free (by omega) great hx⟩
  rintro ((hi|hs)|hd)
  · exact out (.inl hi)
  · exact hx (old.2.1 hs)
  exact out (.inr (.inr hd))

end

section

variable (H : Hub E)

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_spokeMem (b : H.B) (u : H.O) (h : Cliques.Bits H.a)
    (read : H.Reads b (hubLocalization_aux_unit u,h)) : u ∈ H.T b := by
  obtain ⟨j,S,tag,dep,val⟩ := read
  refine ⟨j,tag,S,dep.1,?_⟩
  have eq : (H.reading S).1 = hubLocalization_aux_unit u := congrArg Prod.fst val
  rw [Hub.reading,Prod.fst_sum,Prod.fst_sum] at eq
  rw [eq]
  simp [hubLocalization_aux_unit]

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_spoke (groups : H.Groups) (b : H.B) (h) (off : largeCliquesForceGraphicFrame_aux_offers H b h) :
    (H.T b).ncard ≤ 2 ∧ ∀ u ∈ H.T b, H.Reads b (hubLocalization_aux_unit u,h) := by
  obtain ⟨v,read⟩ := off
  have hv := largeCliquesForceGraphicFrame_aux_spokeMem H b v h read
  have parity : H.parity h = 1 := by
    rcases groups.2.2 b _ _ read with zero|⟨i,j,diff,eq,_⟩|⟨_,_,p⟩
    · exact (largeCliquesForceGraphicFrame_aux_unitNe H v zero).elim
    · change hubLocalization_aux_unit v = Relations.pair i j at eq
      have size := congrArg Set.ncard ((congrArg support eq).trans (Relations.support_pair diff))
      simp [hubLocalization_aux_unit,Set.ncard_pair diff] at size
    exact p
  rcases groups.2.1 b with single|⟨x,y,ne,xy,_,switch⟩|⟨_,j,one,even⟩
  · refine ⟨by omega,?_⟩
    obtain ⟨w,eq⟩ := Set.ncard_eq_one.mp single
    rw [eq,Set.mem_singleton_iff] at hv
    rw [eq]
    rintro _ rfl
    exact hv ▸ read
  · rw [xy,Set.ncard_pair ne]
    rw [xy] at hv
    have get := switch h parity
    have left : H.Reads b (hubLocalization_aux_unit x,h) := by
      rcases hv with rfl|hv
      · exact read
      rw [Set.mem_singleton_iff] at hv
      exact get.mpr (hv ▸ read)
    refine ⟨le_rfl,?_⟩
    rintro _ (rfl|rfl)
    · exact left
    · exact get.mp left
  obtain ⟨i,S,tag,dep,eq⟩ := read
  obtain rfl := (one i).mp tag
  have z := ((even _ _).mp ⟨S,dep.1,eq⟩).2.2
  rw [z,map_zero] at parity
  contradiction

end

section

open GraphicFrames Function

variable (H : Hub E) {m p c n : ℕ} (M : CliqueModel H.adjacency m)
    {L I B : Set (Nodes H.T)} (C : CliqueModel (largeCliquesForceGraphicFrame_aux_outer H I) p)

private def largeCliquesForceGraphicFrame_aux_selected {B : Set (Nodes H.T)} (C : CliqueModel (largeCliquesForceGraphicFrame_aux_outer H I) p) (A : Set ↥(largeCliquesForceGraphicFrame_aux_types H I)) :=
  ∃ (S D : Set (Nodes H.T)) (r : ↥(largeCliquesForceGraphicFrame_aux_types H I) → H.O) (g : ↥(largeCliquesForceGraphicFrame_aux_types H I) → H.B),
    GraphicFrames.Free C S ∧ I ∩ B ⊆ S ∧ S.ncard ≤ (I ∩ B).ncard + A.ncard ∧
    D.ncard ≤ 2*A.ncard ∧ Set.InjOn r A ∧ Set.InjOn g A ∧
    (∀ i ∈ A, Sum.inl (r i) ∈ S \ I ∧ r i ∈ H.T (g i) ∧ largeCliquesForceGraphicFrame_aux_offers H (g i) i.val ∧
      Sum.inl '' H.T (g i) ⊆ D) ∧
    ∀ x ∈ S, x ∈ I ∩ B ∨ ∃ i ∈ A, x = Sum.inl (r i)

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_addRoot {A : Set ↥(largeCliquesForceGraphicFrame_aux_types H I)} (sel : largeCliquesForceGraphicFrame_aux_selected H (B := B) C A)
    (i : ↥(largeCliquesForceGraphicFrame_aux_types H I)) (hi : i ∉ A) (groups : H.Groups)
    (next : ∀ S D, GraphicFrames.Free C S → I ∩ B ⊆ S →
      S.ncard ≤ (I ∩ B).ncard + A.ncard → D.ncard ≤ 2*A.ncard →
      ∃ b u, largeCliquesForceGraphicFrame_aux_offers H b i.val ∧ u ∈ H.T b ∧ Sum.inl u ∉ I ∪ S ∪ D ∧
        GraphicFrames.Free C (insert (Sum.inl u) S)) :
    largeCliquesForceGraphicFrame_aux_selected H (B := B) C (insert i A) := by
  obtain ⟨S,D,r,g,fs,sub,size,num,ir,ig,old,all⟩ := sel
  obtain ⟨b,u,offers,contact,miss,free⟩ := next S D fs sub size num
  have ne (j) (hj : j ∈ A) : j ≠ i := fun e ↦ hi (e ▸ hj)
  have add {X : Type} (f : ↥(largeCliquesForceGraphicFrame_aux_types H I) → X) (y : X) (inj : Set.InjOn f A)
      (out : ∀ j ∈ A, f j ≠ y) : Set.InjOn (Function.update f i y) (insert i A) := by
    rintro j (rfl|hj) k (rfl|hk) eq
    · rfl
    · rw [update_self,update_of_ne (ne k hk)] at eq
      exact (out k hk eq.symm).elim
    · rw [update_self,update_of_ne (ne j hj)] at eq
      exact (out j hj eq).elim
    rw [update_of_ne (ne j hj),update_of_ne (ne k hk)] at eq
    exact inj hj hk eq
  refine ⟨insert (Sum.inl u) S,D ∪ Sum.inl '' H.T b,Function.update r i u,Function.update g i b,
    free,?_,?_,?_,add _ _ ir ?_,add _ _ ig ?_,?_,?_⟩
  · exact Set.Subset.trans ‹I ∩ B ⊆ S› (Set.subset_insert _ _)
  · rw [Set.ncard_insert_of_notMem hi]
    exact (Set.ncard_insert_le _ _).trans (by omega)
  · rw [Set.ncard_insert_of_notMem hi]
    have le : (Sum.inl '' H.T b : Set (Nodes H.T)).ncard ≤ 2 :=
      (Set.ncard_image_le (H.T b).toFinite).trans (largeCliquesForceGraphicFrame_aux_spoke H groups b _ offers).1
    exact (Set.ncard_union_le _ _).trans (by omega)
  · intro j hj e
    exact miss (.inl (.inr (e ▸ (old j hj).1.1)))
  · intro j hj e
    exact miss (.inr ((old j hj).2.2.2 ⟨u,by rwa [e],rfl⟩))
  · rintro j (rfl|hj)
    · rw [update_self,update_self]
      exact ⟨⟨Set.mem_insert _ _,fun h ↦ miss (.inl (.inl h))⟩,contact,offers,Set.subset_union_right⟩
    rw [update_of_ne (ne j hj),update_of_ne (ne j hj)]
    obtain ⟨⟨ins,out⟩,adj,sp,used⟩ := old j hj
    exact ⟨⟨.inr ins,out⟩,adj,sp,used.trans Set.subset_union_left⟩
  rintro x (rfl|hx)
  · exact .inr ⟨i,.inl rfl,by rw [update_self]⟩
  rcases all x hx with h|⟨j,hj,rfl⟩
  · exact .inl h
  exact .inr ⟨j,.inr hj,by rw [update_of_ne (ne j hj)]⟩

end

section

open GraphicFrames

variable (H : Hub E) {m p c n : ℕ} (M : CliqueModel H.adjacency m)
    {L I B : Set (Nodes H.T)} (C : CliqueModel (largeCliquesForceGraphicFrame_aux_outer H I) p)

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_select (opt : largeCliquesForceGraphicFrame_aux_best H M c L I B)
    (surv : ∀ i, Disjoint (C.branch i) I ∧ ∃ j, C.branch i = M.branch j)
    (groups : H.Groups) (number : (largeCliquesForceGraphicFrame_aux_types H I).ncard ≤ n)
    (pen : 3*n < c) (big : 2*((I ∩ B).ncard + 3*n + 1) < p)
    (A : Set ↥(largeCliquesForceGraphicFrame_aux_types H I)) : largeCliquesForceGraphicFrame_aux_selected H (B := B) C A := by
  induction A, A.toFinite using Set.Finite.induction_on with
  | empty =>
    have init (i : ↥(largeCliquesForceGraphicFrame_aux_types H I)) : ∃ b u, u ∈ H.T b := by
      obtain ⟨b,⟨u,hu,_⟩,_⟩ := i.property
      exact ⟨b,u,hu⟩
    choose g r _ using init
    exact ⟨I ∩ B,∅,r,g,largeCliquesForceGraphicFrame_aux_free H M C opt surv (by omega),le_rfl,by simp,by simp,
      Set.injOn_empty _,Set.injOn_empty _,by simp,fun _ hx ↦ .inl hx⟩
  | @insert i A out _ ih =>
    have bound : A.ncard ≤ n :=
      (Set.ncard_le_ncard (Set.subset_univ A)).trans (by
        rw [Set.ncard_univ,Nat.card_coe_set_eq]
        exact number)
    exact largeCliquesForceGraphicFrame_aux_addRoot H C ih i out groups fun S D free sub s d ↦
      largeCliquesForceGraphicFrame_aux_fresh H M C opt surv pen big free sub (by omega) (by omega) i.val i.property

end

section

open GraphicFrames

variable {U : Type} [Fintype U] {G : SimpleGraph U} {p t : ℕ}

-- Attach each root to a separate spare. Adjacencies between the resulting
-- branches can still be witnessed away from all roots.
private theorem largeCliquesForceGraphicFrame_aux_route (C : CliqueModel G p) (S : Set U) (free : GraphicFrames.Free C S)
    (large : 3*S.ncard/2+t ≤ p) (room : S.ncard ≤ t) (pos : 1 ≤ t) :
    ∃ (R : CliqueModel G t) (a : S ↪ Fin t), (∀ x : S, x.val ∈ R.branch (a x)) ∧
      ∃ U : Fin t → Set _, (∀ i, (G.induce (U i)).Connected ∧ U i ⊆ R.branch i \ S) ∧
        Pairwise fun i j ↦ Adjacent G (U i) (U j) := by
  obtain ⟨a⟩ := Embedding.nonempty_of_card_le (show Fintype.card S ≤ Fintype.card (Fin t) by
    rwa [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq])
  by_cases empty : S.ncard = 0
  · have nil := (Set.ncard_eq_zero S.toFinite).mp empty
    let e : Fin t ↪ Fin p := Fin.castLEEmb (by omega)
    refine ⟨⟨C.branch ∘ e,fun i j h ↦ C.disjoint (e.injective.ne h),fun i ↦ C.connected _,
      fun i j h ↦ C.adjacent (e.injective.ne h)⟩,a,
      fun x ↦ False.elim (by simpa [nil] using x.property),C.branch ∘ e,
      fun i ↦ ⟨C.connected _,?_⟩,fun i j h ↦ C.adjacent (e.injective.ne h)⟩
    intro x hx
    exact ⟨hx,by simp [nil]⟩
  obtain ⟨Y,dis,conn,own,adj⟩ := rootedSetsWithAdjacentSpares S.ncard t p (by omega)
    pos large G C S rfl (fun X Z sep small sub i miss ↦
      small.not_ge (free.2 X Z ⟨(largeCliquesForceGraphicFrame_aux_cutIff _ _ _).mpr sep,sub,i,miss.symm⟩))
  let f := Sum.elim (⇑a) id
  let R (i : Fin t) := {v | ∃ j, f j = i ∧ v ∈ Y j}
  have separate : Pairwise fun i j ↦ Disjoint (R i) (R j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro v ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    exact Set.disjoint_left.mp (dis (fun e ↦ ne (congrArg f e))) hx hy
  have base (i : Fin t) : Y (.inr i) ⊆ R i := fun _ h ↦ ⟨.inr i,rfl,h⟩
  have connected (i : Fin t) : (G.induce (R i)).Connected := by
    by_cases hit : ∃ x, a x = i
    · obtain ⟨x,rfl⟩ := hit
      have eq : R (a x) = Y (.inr (a x)) ∪ Y (.inl x) := by
        ext v
        constructor
        · rintro ⟨j,eq,h⟩
          cases j with
          | inl y => exact .inr (a.injective eq ▸ h)
          | inr k => exact .inl ((show k = a x from eq) ▸ h)
        exact fun h ↦ h.elim (fun e ↦ base _ e) fun e ↦ ⟨.inl x,rfl,e⟩
      rw [eq]
      obtain ⟨u,hu,v,hv,edge⟩ := (adj (a x)).2 (.inl x) (by simp)
      exact SimpleGraph.connected_induce_union (conn _).preconnected (conn _).preconnected hu hv edge
    have eq : R i = Y (.inr i) := by
      refine Set.Subset.antisymm ?_ (base _)
      rintro v ⟨j,eq,h⟩
      cases j with
      | inl y => exact (hit ⟨y,eq⟩).elim
      | inr k => exact (show k = i from eq) ▸ h
    rw [eq]
    exact conn _
  have apart : Pairwise fun i j ↦ Adjacent G (R i \ S) (R j \ S) := by
    intro i j ne
    obtain ⟨u,hu,v,hv,edge⟩ := (adj i).2 (.inr j) (fun e ↦ ne (Sum.inr.inj e.symm))
    exact ⟨u,⟨base i hu,Set.disjoint_left.mp (adj i).1 hu⟩,
      v,⟨base j hv,Set.disjoint_left.mp (adj j).1 hv⟩,edge⟩
  have across : Pairwise fun i j ↦ Adjacent G (R i) (R j) := by
    intro i j ne
    obtain ⟨u,hu,v,hv,edge⟩ := apart ne
    exact ⟨u,hu.1,v,hv.1,edge⟩
  refine ⟨⟨R,separate,connected,across⟩,a,?_,fun i ↦ Y (.inr i),
    fun i ↦ ⟨conn _,fun _ h ↦ ⟨base i h,Set.disjoint_left.mp (adj i).1 h⟩⟩,
    fun i j ne ↦ (adj i).2 (.inr j) (fun e ↦ ne (Sum.inr.inj e.symm))⟩
  intro x
  have h : x.val ∈ Y (.inl x) ∩ S := (own x).symm ▸ Set.mem_singleton _
  exact ⟨.inl x,rfl,h.1⟩

end

section

open GraphicFrames

variable (H : Hub E) {m p c n t : ℕ} (M : CliqueModel H.adjacency m)
    {L I B : Set (Nodes H.T)}

-- Ordinary roots on the boundary and one outside root per spoke type.
structure largeCliquesForceGraphicFrame_aux_Layout (X : Set (Nodes H.T)) (q : ℕ) where
  S : Set (Nodes H.T)
  R : CliqueModel (largeCliquesForceGraphicFrame_aux_outer H X) q
  a : S ↪ Fin q
  contains : ∀ x : S, x.val ∈ R.branch (a x)
  U : Fin q → Set (Nodes H.T)
  spare : ∀ i, ((largeCliquesForceGraphicFrame_aux_outer H X).induce (U i)).Connected ∧ U i ⊆ R.branch i \ S
  cross : Pairwise fun i j ↦ Adjacent (largeCliquesForceGraphicFrame_aux_outer H X) (U i) (U j)
  r : ↥(largeCliquesForceGraphicFrame_aux_types H X) → H.O
  g : ↥(largeCliquesForceGraphicFrame_aux_types H X) → H.B
  rinj : Injective r
  ginj : Injective g
  fresh : ∀ i, Sum.inl (r i) ∈ S \ X
  witness : ∀ i, r i ∈ H.T (g i) ∧ largeCliquesForceGraphicFrame_aux_offers H (g i) i.val
  roots : ∀ x ∈ S, (∃ u : H.O, x = Sum.inl u ∧ x ∈ X) ∨ ∃ i, x = Sum.inl (r i)
  boundary : ∀ u ∈ largeCliquesForceGraphicFrame_aux_ends H X, Sum.inl u ∈ X → Sum.inl u ∈ S
  touched : ∀ u v, (largeCliquesForceGraphicFrame_aux_outer H X).Adj u v → u ∈ X → u ∈ S
  arms : ∀ b u, (largeCliquesForceGraphicFrame_aux_outer H X).Adj (Sum.inr b) (Sum.inl u) → largeCliquesForceGraphicFrame_aux_ext H X b.val

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_boundary (opt : largeCliquesForceGraphicFrame_aux_best H M c L I B)
    (big : (I ∩ B).ncard + 2 < m) (ordinary : ∀ b, Sum.inr b ∉ L)
    (groups : H.Groups) (u) (hu : u ∈ largeCliquesForceGraphicFrame_aux_ends H I) (hi : Sum.inl u ∈ I) :
    Sum.inl u ∈ B := by
  obtain ⟨b,⟨v,hv,no⟩,hit⟩ := hu
  have ne : u ≠ v := fun e ↦ no (e ▸ hi)
  by_contra miss
  rcases groups.2.1 b with one|⟨x,y,_,eq,_⟩|⟨three,_⟩
  · obtain ⟨w,eq⟩ := Set.ncard_eq_one.mp one
    rw [eq,Set.mem_singleton_iff] at hit hv
    exact ne (hit.trans hv.symm)
  · apply no
    apply opt.1.1.2 _ hi miss
    refine ⟨fun e ↦ ne (Sum.inl.inj e),.inl ⟨b,?_⟩⟩
    symm
    refine Set.eq_of_subset_of_ncard_le (Set.insert_subset hit (Set.singleton_subset_iff.mpr hv)) ?_
    rw [eq,Set.ncard_pair ne]
    exact (Set.ncard_insert_le x {y}).trans (by simp)
  let i : {a // (H.T a).ncard = 3} := ⟨b,three⟩
  have inI : Sum.inr i ∈ I := opt.1.1.2 ⟨by simp,.inr hit⟩ hi miss
  exact no (opt.1.1.2 ⟨by simp,.inl hv⟩ inI
    (fun h ↦ largeCliquesForceGraphicFrame_aux_normalize H M opt big ordinary i ⟨inI,h⟩))

end

section

open GraphicFrames

variable (H : Hub E) {m p c n t : ℕ} (M : CliqueModel H.adjacency m)
    {L I B : Set (Nodes H.T)}

omit [Fintype E] in
theorem largeCliquesForceGraphicFrame_aux_layout (opt : largeCliquesForceGraphicFrame_aux_best H M c L I B)
    (groups : H.Groups) (ordinary : ∀ b, Sum.inr b ∉ L)
    (number : (largeCliquesForceGraphicFrame_aux_types H I).ncard ≤ n) (pen : 3*n < c)
    (big : 2*((I ∩ B).ncard + 3*n + 1) < p)
    (enough : p + (I ∩ B).ncard ≤ m)
    (room : (I ∩ B).ncard + n ≤ t) (pos : 1 ≤ t) (large : 3*t/2+t ≤ p) :
    ∃ D : largeCliquesForceGraphicFrame_aux_Layout H I t, D.S.ncard ≤ (I ∩ B).ncard + n := by
  obtain ⟨C,surv⟩ := largeCliquesForceGraphicFrame_aux_survive H M opt.1 enough
  obtain ⟨S,_,r,g,free,sub,size,_,ir,ig,roots,all⟩ := largeCliquesForceGraphicFrame_aux_select H M C opt surv groups
    number pen big Set.univ
  rw [Set.ncard_univ,Nat.card_coe_set_eq] at size
  obtain ⟨R,a,contains,U,spare,cross⟩ := largeCliquesForceGraphicFrame_aux_route C S free (by omega) (by omega) pos
  have small : (I ∩ B).ncard + 2 < m := by omega
  have touch (u v) (e : (largeCliquesForceGraphicFrame_aux_outer H I).Adj u v) (hu : u ∈ I) : u ∈ S := by
    have no : v ∉ I := e.2.2.resolve_left (not_not.mpr hu)
    exact sub ⟨hu,by_contra fun miss ↦ no (opt.1.1.2 e.1 hu miss)⟩
  refine ⟨⟨S,R,a,contains,U,spare,cross,r,g,Set.injOn_univ.mp ir,Set.injOn_univ.mp ig,
    fun i ↦ (roots i trivial).1,fun i ↦ ⟨(roots i trivial).2.1,(roots i trivial).2.2.1⟩,
    ?_,fun u hit hi ↦ sub ⟨hi,largeCliquesForceGraphicFrame_aux_boundary H M opt small ordinary groups u hit hi⟩,touch,?_⟩,
    size.trans (Nat.add_le_add le_rfl number)⟩
  · intro x hx
    rcases all x hx with h|⟨i,_,eq⟩
    · cases x with
      | inl u => exact .inl ⟨u,rfl,h.1⟩
      | inr b => exact (largeCliquesForceGraphicFrame_aux_normalize H M opt small ordinary b h).elim
    exact .inr ⟨i,eq⟩
  intro b u e
  apply largeCliquesForceGraphicFrame_aux_active H M opt small b
  by_contra no
  have hi := (opt.1.1.1 _).resolve_right no
  exact e.2.2.elim (fun h ↦ h hi) (fun h ↦ h (opt.1.1.2 e.1 hi no))

omit [Fintype E] in
theorem largeCliquesForceGraphicFrame_aux_number {d : ℕ} (ha : H.a ≤ d) (X : Set (Nodes H.T)) :
    (largeCliquesForceGraphicFrame_aux_types H X).ncard ≤ 2^d := by
  refine (Set.ncard_le_card _).trans ?_
  rw [Nat.card_eq_fintype_card]
  simp only [Cliques.Bits,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) ha

end

section

variable (H : Hub E) {t : ℕ} {I : Set (Nodes H.T)} (D : largeCliquesForceGraphicFrame_aux_Layout H I t)

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_branchOrdinary (large : 5 ≤ t) (i) :
    ∃ u, Sum.inl u ∈ D.R.branch i := by
  let R : CliqueModel (frameAdjacency H.T) t := {
    branch := D.R.branch
    disjoint := D.R.disjoint
    connected := fun j ↦ (D.R.connected j).mono (show
      ((largeCliquesForceGraphicFrame_aux_outer H I).induce (D.R.branch j)) ≤ (frameAdjacency H.T).induce (D.R.branch j)
      from fun _ _ e ↦ e.1)
    adjacent := by
      intro j k ne
      obtain ⟨u,hu,v,hv,e⟩ := D.R.adjacent ne
      exact ⟨u,hu,v,hv,e.1⟩ }
  exact gainBalancingAtLargeCliqueModel_aux_ordinary R large i

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_uniqueBranch {i j : Fin t} {x} (hi : x ∈ D.R.branch i)
    (hj : x ∈ D.R.branch j) : i = j :=
  by_contra fun ne ↦ Set.disjoint_left.mp (D.R.disjoint ne) hi hj

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_onlyRoot {i : Fin t} {x y} (sx : x ∈ D.S) (sy : y ∈ D.S)
    (hx : x ∈ D.R.branch i) (hy : y ∈ D.R.branch i) : x = y := by
  have a := largeCliquesForceGraphicFrame_aux_uniqueBranch H D (D.contains ⟨x,sx⟩) hx
  have b := largeCliquesForceGraphicFrame_aux_uniqueBranch H D (D.contains ⟨y,sy⟩) hy
  exact congrArg Subtype.val (D.a.injective (a.trans b.symm))

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_onBoundary (large : 5 ≤ t) {i : Fin t} {x} (hx : x ∈ D.R.branch i)
    (hi : x ∈ I) : x ∈ D.S := by
  obtain ⟨j,ne⟩ : ∃ j : Fin t, i ≠ j := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩,fun e ↦ by have := congrArg Fin.val e; simp [h] at this⟩
    exact ⟨⟨0,by omega⟩,fun e ↦ h (congrArg Fin.val e)⟩
  obtain ⟨u,h,v,_,edge⟩ := D.cross ne
  have hu := (D.spare i).2 h
  have diff : (⟨x,hx⟩ : ↥(D.R.branch i)) ≠ ⟨u,hu.1⟩ := by
    intro eq
    have e : x = u := congrArg Subtype.val eq
    exact hu.2 (D.touched u v edge (e ▸ hi))
  obtain ⟨y,hy⟩ := (D.R.connected i _ _).nonempty_neighborSet_left diff
  exact D.touched x y.val hy hi

def largeCliquesForceGraphicFrame_aux_seat (i : Fin t) (y : hubLocalization_aux_ambient H) :=
  (∀ u : H.O, Sum.inl u ∈ I → Sum.inl u ∈ D.R.branch i → y = largeCliquesForceGraphicFrame_aux_ordinary H u) ∧
  (∀ h, Sum.inl (D.r h) ∈ D.R.branch i → y = largeCliquesForceGraphicFrame_aux_hub H h.val) ∧
  ((∃ u, Sum.inl u ∈ D.R.branch i ∧ y = largeCliquesForceGraphicFrame_aux_ordinary H u) ∨
   ∃ h, Sum.inl (D.r h) ∈ D.R.branch i ∧ y = largeCliquesForceGraphicFrame_aux_hub H h.val)

omit [Fintype E] in
theorem largeCliquesForceGraphicFrame_aux_seats (large : 5 ≤ t) (i : Fin t) : ∃ y, largeCliquesForceGraphicFrame_aux_seat H D i y := by
  by_cases sp : ∃ h, Sum.inl (D.r h) ∈ D.R.branch i
  · obtain ⟨h,hit⟩ := sp
    have unique (x) (hx : x ∈ D.R.branch i) (s : x ∈ D.S) : x = Sum.inl (D.r h) :=
      largeCliquesForceGraphicFrame_aux_onlyRoot H D s (D.fresh h).1 hx hit
    refine ⟨largeCliquesForceGraphicFrame_aux_hub H h.val,?_,?_,.inr ⟨h,hit,rfl⟩⟩
    · intro u hu e
      exact ((D.fresh h).2 (unique _ e (largeCliquesForceGraphicFrame_aux_onBoundary H D large e hu) ▸ hu)).elim
    intro j hj
    rw [D.rinj (Sum.inl.inj (unique _ hj (D.fresh j).1))]
  obtain ⟨v,hv,sel⟩ : ∃ v, Sum.inl v ∈ D.R.branch i ∧
      ∀ u : H.O, Sum.inl u ∈ I → Sum.inl u ∈ D.R.branch i → v = u := by
    by_cases present : ∃ u : H.O, Sum.inl u ∈ I ∧ Sum.inl u ∈ D.R.branch i
    · obtain ⟨u,hu,e⟩ := present
      exact ⟨u,e,fun w hw m ↦ Sum.inl.inj (largeCliquesForceGraphicFrame_aux_onlyRoot H D (largeCliquesForceGraphicFrame_aux_onBoundary H D large e hu)
        (largeCliquesForceGraphicFrame_aux_onBoundary H D large m hw) e m)⟩
    obtain ⟨u,hu⟩ := largeCliquesForceGraphicFrame_aux_branchOrdinary H D large i
    exact ⟨u,hu,fun w hw m ↦ (present ⟨w,hw,m⟩).elim⟩
  exact ⟨largeCliquesForceGraphicFrame_aux_ordinary H v,fun u h e ↦ congrArg _ (sel u h e),fun h e ↦ (sp ⟨h,e⟩).elim,
    .inl ⟨v,hv,rfl⟩⟩

end

section

variable (H : Hub E) {t : ℕ} {I : Set (Nodes H.T)} (D : largeCliquesForceGraphicFrame_aux_Layout H I t)
    (a : Fin t → hubLocalization_aux_ambient H)

private def largeCliquesForceGraphicFrame_aux_spares : Set (Fin t) := (Set.range D.a)ᶜ

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_unattached (place : ∀ i, largeCliquesForceGraphicFrame_aux_seat H D i (a i))
    (large : 5 ≤ t) (i : ↥(largeCliquesForceGraphicFrame_aux_spares H D)) :
    ∃ u : H.O, Sum.inl u ∈ D.R.branch i.val ∧ Sum.inl u ∉ I ∧ a i.val = largeCliquesForceGraphicFrame_aux_ordinary H u := by
  have out {x} (h : x ∈ D.R.branch i.val) (hx : x ∈ D.S) : False :=
    i.property ⟨⟨x,hx⟩,largeCliquesForceGraphicFrame_aux_uniqueBranch H D (D.contains ⟨x,hx⟩) h⟩
  rcases (place i.val).2.2 with ⟨u,h,e⟩|⟨j,h,_⟩
  · exact ⟨u,h,fun hi ↦ out h (largeCliquesForceGraphicFrame_aux_onBoundary H D large h hi),e⟩
  exact (out h (D.fresh j).1).elim

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_independentSeats (place : ∀ i, largeCliquesForceGraphicFrame_aux_seat H D i (a i))
    (large : 5 ≤ t) (cover : ∀ z ∈ H.K₀, hubLocalization_aux_flag H z ⊆ I) :
    LinearIndepOn 𝔽₂ (largeCliquesForceGraphicFrame_aux_vertex H ∘ a) (largeCliquesForceGraphicFrame_aux_spares H D) := by
  choose u hit out ord using largeCliquesForceGraphicFrame_aux_unattached H D a place large
  have inj : Injective u := by
    intro i j e
    exact Subtype.ext (largeCliquesForceGraphicFrame_aux_uniqueBranch H D (hit i) (e.symm ▸ hit j))
  change LinearIndependent 𝔽₂ (fun i : ↥(largeCliquesForceGraphicFrame_aux_spares H D) ↦ largeCliquesForceGraphicFrame_aux_vertex H (a i.val))
  apply Fintype.linearIndependent_iff.mpr
  intro z hz i
  let l : hubLocalization_aux_ambient H →ₗ[𝔽₂] 𝔽₂ :=
    (LinearMap.proj (u i)).comp ((LinearMap.fst 𝔽₂ _ _).comp (LinearMap.fst _ _ _))
  have kill : H.K₀ ≤ LinearMap.ker l := by
    intro y hy
    exact LinearMap.mem_ker.mpr (by_contra fun h ↦ out i (cover _ hy (.inl ⟨_,h,rfl⟩)))
  let b := (H.K₀.liftQ l kill).comp (LinearMap.fst 𝔽₂ _ 𝔽₂)
  have eq (j : ↥(largeCliquesForceGraphicFrame_aux_spares H D)) : b (largeCliquesForceGraphicFrame_aux_vertex H (a j.val)) = hubLocalization_aux_unit (u j) (u i) := by
    rw [ord]
    rfl
  have h := congrArg b hz
  rw [map_sum,map_zero] at h
  simp only [map_smul,eq,smul_eq_mul] at h
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
  · simpa [hubLocalization_aux_unit] using h
  intro j _ ne
  simp [hubLocalization_aux_unit,Pi.single_eq_of_ne (inj.ne ne.symm)]

private def largeCliquesForceGraphicFrame_aux_unused (X : Set (Nodes H.T)) : Set H.O :=
  {u | Sum.inl u ∉ X ∧ ∀ i, a i ≠ largeCliquesForceGraphicFrame_aux_ordinary H u}

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_allLetters (place : ∀ i, largeCliquesForceGraphicFrame_aux_seat H D i (a i)) :
    largeCliquesForceGraphicFrame_aux_alphabet H I ⊆ Set.range a ∪ largeCliquesForceGraphicFrame_aux_ordinary H '' largeCliquesForceGraphicFrame_aux_unused H a I := by
  rintro _ (⟨u,hu,rfl⟩|⟨h,hh,rfl⟩)
  · by_cases used : ∃ i, a i = largeCliquesForceGraphicFrame_aux_ordinary H u
    · exact .inl used
    refine .inr ⟨u,⟨?_,fun i e ↦ used ⟨i,e⟩⟩,rfl⟩
    intro hi
    let x : D.S := ⟨.inl u,D.boundary u hu hi⟩
    exact used ⟨D.a x,(place _).1 u hi (D.contains x)⟩
  let j : ↥(largeCliquesForceGraphicFrame_aux_types H I) := ⟨h,hh⟩
  let x : D.S := ⟨.inl (D.r j),(D.fresh j).1⟩
  exact .inl ⟨D.a x,(place _).2.1 j (D.contains x)⟩

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_avoid (place : ∀ i, largeCliquesForceGraphicFrame_aux_seat H D i (a i)) (i) :
    largeCliquesForceGraphicFrame_aux_coords H (largeCliquesForceGraphicFrame_aux_unused H a I) (a i) = 0 := by
  ext u
  rcases (place i).2.2 with ⟨v,_,eq⟩|⟨h,_,eq⟩
  · have diff : u.val ≠ v := fun h ↦ u.property.2 i (by rw [eq,h])
    rw [eq]
    simp [largeCliquesForceGraphicFrame_aux_coords,largeCliquesForceGraphicFrame_aux_ordinary,hubLocalization_aux_unit,Pi.single_eq_of_ne diff]
  rw [eq]
  rfl

end

section

open Shared.Flag

theorem largeCliquesForceGraphicFrame_aux_mask (V : BinarySpace E) (X : Set E) :
    layers (V.map (Device.keep X)) ≤ layers V := by
  have eq (A B : Set E) : Device.padded (V.map (Device.keep X)) A B =
      Device.padded V (A ∩ X) (B ∩ X) := by
    have val (z : E → 𝔽₂) : Device.keep B (Device.keep X z) = Device.keep (B ∩ X) z := by
      ext i
      by_cases h : i ∈ X <;> by_cases m : i ∈ B <;> simp [Device.keep,h,m]
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨⟨z,hz,rfl⟩,pin⟩ := Wing.mem_center_iff.mp hu
      refine ⟨z,Wing.mem_center_iff.mpr ⟨hz,?_⟩,(val z).symm⟩
      intro e he
      exact (Set.indicator_of_mem he.2 z).symm.trans (pin e he.1)
    rintro ⟨z,hz,rfl⟩
    obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hz
    refine ⟨_,Wing.mem_center_iff.mpr ⟨⟨z,mem,rfl⟩,?_⟩,val z⟩
    intro e he
    by_cases h : e ∈ X
    · exact (Set.indicator_of_mem h z).trans (pin e ⟨he,h⟩)
    exact Set.indicator_of_notMem h _
  obtain ⟨k,F,_,mono,_,_,count⟩ := Flag.nonregularity_mem (V.map (Device.keep X))
  obtain ⟨G,mg,bad⟩ := Shared.Flag.chain_of_bad (V.map (Device.keep X)) mono k
  refine le_trans count.ge (Shared.Flag.chain_le V (fun i ↦ G i ∩ X) _
    (fun _ _ h ↦ Set.inter_subset_inter (mg h) le_rfl) ?_)
  intro i hi reg
  apply bad i hi
  rw [← Device.paddedGrade,eq,Device.paddedGrade]
  exact reg

end

section

variable (H : Hub E) {t : ℕ} {I : Set (Nodes H.T)} (D : largeCliquesForceGraphicFrame_aux_Layout H I t)
    (a : Fin t → hubLocalization_aux_ambient H)

theorem largeCliquesForceGraphicFrame_aux_complete {V : BinarySpace E} {d k : ℕ}
    (pres : H.Presentation V d) (groups : H.Groups)
    (cover : ∀ z ∈ H.K₀, hubLocalization_aux_flag H z ⊆ I) (large : 5 ≤ t)
    (place : ∀ i, largeCliquesForceGraphicFrame_aux_seat H D i (a i)) (size : D.S.ncard + 4*2^f k < t)
    (minor : layers (largeCliquesForceGraphicFrame_aux_display H I a) ≤ k) : largeCliquesForceGraphicFrame_aux_Junction H I V k := by
  refine largeCliquesForceGraphicFrame_aux_junction H I (largeCliquesForceGraphicFrame_aux_unused H a I) a pres groups cover (fun _ h ↦ h.1)
    (largeCliquesForceGraphicFrame_aux_allLetters H D a place) (largeCliquesForceGraphicFrame_aux_avoid H D a place) (largeCliquesForceGraphicFrame_aux_spares H D)
    (largeCliquesForceGraphicFrame_aux_independentSeats H D a place large cover) ?_ minor
  have card := Set.ncard_add_ncard_compl (Set.range D.a)
  rw [Nat.card_fin,Set.ncard_range_of_injective D.a.injective,Nat.card_coe_set_eq] at card
  unfold largeCliquesForceGraphicFrame_aux_spares
  omega

end

section

variable (H : Hub E)

private def largeCliquesForceGraphicFrame_aux_packet (b : H.B) (Y : Set (hubLocalization_aux_ambient H)) :=
  ∃ P : Set E, (∀ e ∈ P, H.group (H.component e) = some b) ∧
    (∀ z ∈ largeCliquesForceGraphicFrame_aux_private H, support z ⊆ P → z = 0) ∧
    ∀ y ∈ Y, ∃ (e : E) (z : E → 𝔽₂), support z ⊆ insert e P ∧ z e = (1 : 𝔽₂) ∧ combination H.column z = y

private theorem largeCliquesForceGraphicFrame_aux_emptyPacket (b : H.B) {Y : Set (hubLocalization_aux_ambient H)} (no : ∀ y ∈ Y, False) :
    largeCliquesForceGraphicFrame_aux_packet H b Y :=
  ⟨∅,by simp,fun z _ h ↦ funext fun _ ↦ by_contra fun e ↦ h e,
    fun y hy ↦ (no y hy).elim⟩

private theorem largeCliquesForceGraphicFrame_aux_fromRead (b : H.B) (x h) (read : H.Reads b (x,h)) :
    largeCliquesForceGraphicFrame_aux_packet H b {((x,h),0)} := by
  obtain ⟨j,S,tag,⟨dep,⟨e,he⟩,minimal⟩,eq⟩ := read
  let z := (S : Set E).indicator (1 : E → 𝔽₂)
  have val : combination H.column z = ((x,h),0) := by
    rw [largeCliquesForceGraphicFrame_aux_value,show Finset.univ.filter (fun i ↦ z i ≠ 0) = S by ext; simp [z]]
    exact Prod.ext eq (by rw [Prod.snd_sum]; exact dep.2)
  refine ⟨(S : Set E) \ {e},fun i hi ↦ (congrArg H.group (dep.1 i hi.1)).trans tag,
    ?_,?_⟩
  · intro w mem sub
    by_contra nz
    let T := Finset.univ.filter (fun i ↦ w i ≠ 0)
    have iff (i) : i ∈ T ↔ i ∈ support w := by simp [T]
    have small : T ⊆ S := fun i hi ↦ (sub ((iff i).mp hi)).1
    have strict : T ⊂ S := ⟨small,fun h ↦ (sub ((iff e).mp (h he))).2 rfl⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    exact minimal T strict ⟨i,(iff i).mpr hi⟩ ⟨fun a ha ↦ dep.1 a (small ha),
      (largeCliquesForceGraphicFrame_aux_value _ _).symm.trans (LinearMap.mem_ker.mp mem)⟩
  rintro y rfl
  refine ⟨e,z,?_,by simp [z,he],val⟩
  intro i hi
  by_cases hit : i = e
  · exact .inl hit
  exact .inr ⟨Set.support_indicator_subset hi,hit⟩

def largeCliquesForceGraphicFrame_aux_public := (LinearMap.fst 𝔽₂ _ _).comp
  ((LinearMap.fst 𝔽₂ _ _).comp (combination H.column))

theorem largeCliquesForceGraphicFrame_aux_contact (j : H.C) :
    Clique.contacts (largeCliquesForceGraphicFrame_aux_on H j) (largeCliquesForceGraphicFrame_aux_public H) = H.contact j := by
  ext u
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,live⟩
    obtain ⟨mem,sub⟩ := Pair.mem_onSet.mp hz
    refine ⟨Finset.univ.filter (fun i ↦ z i ≠ 0),
      ⟨fun i hi ↦ sub (Finset.mem_filter.mp hi).2,
        (largeCliquesForceGraphicFrame_aux_value H.priv z).symm.trans (LinearMap.mem_ker.mp mem)⟩,?_⟩
    change (combination H.column z).1.1 u ≠ 0 at live
    rwa [largeCliquesForceGraphicFrame_aux_value,Prod.fst_sum,Prod.fst_sum] at live
  rintro ⟨S,dep,live⟩
  let z := (S : Set E).indicator (1 : E → 𝔽₂)
  have val : Finset.univ.filter (fun i ↦ z i ≠ 0) = S := by ext; simp [z]
  have mem : z ∈ largeCliquesForceGraphicFrame_aux_on H j := by
    refine Pair.mem_onSet.mpr ⟨LinearMap.mem_ker.mpr ?_,fun i hi ↦ dep.1 i
      (Set.support_indicator_subset hi)⟩
    rw [largeCliquesForceGraphicFrame_aux_value,val]
    exact dep.2
  refine ⟨_,⟨z,mem,rfl⟩,?_⟩
  change (combination H.column z).1.1 u ≠ 0
  rwa [largeCliquesForceGraphicFrame_aux_value,val,Prod.fst_sum,Prod.fst_sum]

end

section

variable (H : Hub E)

-- Use the two-dimensional private section of the star plane, absorbing the
-- cell vertex into the chosen leaf r and retaining the other two slots.
private theorem largeCliquesForceGraphicFrame_aux_fromStar {V : BinarySpace E} {d : ℕ}
    (pres : H.Presentation V d) (b : H.B) (three : (H.T b).ncard = 3)
    (star : H.Star b) (r : H.O) (hr : r ∈ H.T b) :
    largeCliquesForceGraphicFrame_aux_packet H b {y | ∃ u ∈ H.T b, u ≠ r ∧ y = largeCliquesForceGraphicFrame_aux_ordinary H r + largeCliquesForceGraphicFrame_aux_ordinary H u} := by
  obtain ⟨j,one,reads⟩ := star
  let X := largeCliquesForceGraphicFrame_aux_on H j
  let f := largeCliquesForceGraphicFrame_aux_public H
  have tag := (one j).mpr rfl
  have same : Clique.contacts X f = H.T b := by
    rw [show Clique.contacts X f = H.contact j from largeCliquesForceGraphicFrame_aux_contact H j]
    exact Set.Subset.antisymm (fun _ h ↦ ⟨j,tag,h⟩) (by
      rintro _ ⟨i,hi,h⟩
      exact (one i).mp hi ▸ h)
  have value (z) (hz : z ∈ X) :
      f z ∈ ev H.O ∧ (combination H.column z).1.2 = 0 := by
    obtain ⟨mem,sub⟩ := Pair.mem_onSet.mp hz
    have h := (reads (f z) (combination H.column z).1.2).mp
      ⟨Finset.univ.filter (fun e ↦ z e ≠ 0),⟨fun _ he ↦ sub (Finset.mem_filter.mp he).2,
        (largeCliquesForceGraphicFrame_aux_value _ _).symm.trans (LinearMap.mem_ker.mp mem)⟩,
        congrArg Prod.fst (largeCliquesForceGraphicFrame_aux_value H.column z).symm⟩
    exact ⟨h.1,h.2.2⟩
  have even (z) (hz : z ∈ X) : ∑ i, f z i = 0 := by
    have h := LinearMap.mem_ker.mp (value z hz).1
    simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using h
  have small : (Clique.contacts X f).ncard ≤ 3 := (congrArg Set.ncard same).trans_le three.le
  have comp := largeCliquesForceGraphicFrame_aux_connected H pres j
  obtain ⟨rank,_,pairs⟩ := Clique.contactPairs _ _ comp f even small
  obtain ⟨u,hu,diff⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard
    (show ({r} : Set H.O).ncard < (H.T b).ncard by simp [three])
  have ur : u ≠ r := diff
  obtain ⟨w,elem,eq⟩ := pairs r (same.symm ▸ hr) u (same.symm ▸ hu) ur.symm
  have nz : f w ≠ 0 := fun h ↦ gainBalancingAtLargeCliqueModel_aux_pairLeaf ur.symm (congrFun (eq.symm.trans h) r)
  obtain ⟨P,sub,sec⟩ := Clique.findSection _ _ comp f rank w elem nz
  have gain : Clique.SectionGain X (H.component ⁻¹' {j}) P f
      (0 : (E → 𝔽₂) →ₗ[𝔽₂] Cliques.Bits 0) 0 :=
    ⟨sub,sec.equal,sec.faithful,sec.slot,fun _ _ ↦ rfl⟩
  have rule : Clique.LabelRule X f r := by
    refine ⟨fun _ ↦ same.symm ▸ hr,even,?_⟩
    intro v hv ne
    obtain ⟨z,hz,h⟩ := pairs r (same.symm ▸ hr) v hv ne.symm
    exact ⟨z,hz.1,h⟩
  let _ : Nonempty E := ⟨(H.onto j).choose⟩
  obtain ⟨J,slot,ok⟩ := Clique.release _ _ _ _ _ _ _ rule gain
  refine ⟨J,fun e he ↦ (congrArg H.group (show H.component e = j from ok.inside he)).trans tag,
    fun z mem s ↦ ok.indep z (Pair.mem_onSet.mpr ⟨mem,s.trans ok.inside⟩) s,?_⟩
  rintro _ ⟨v,hv,ne,rfl⟩
  obtain ⟨_,_,z,hz,s,unit,val,_⟩ := ok.link v (same.symm ▸ hv) ne
  exact ⟨slot v,z,s,unit,Prod.ext (Prod.ext val ((value z hz).2.trans (add_zero _).symm))
    ((largeCliquesForceGraphicFrame_aux_zeroPrivate H z (Pair.mem_onSet.mp hz).1).trans (add_zero _).symm)⟩

end

section

variable (H : Hub E) (I : Set (Nodes H.T))

def largeCliquesForceGraphicFrame_aux_pins (Y : Set (hubLocalization_aux_ambient H)) :=
  ∃ P : Set E, P ⊆ (largeCliquesForceGraphicFrame_aux_interior H I)ᶜ ∧ (∀ z ∈ largeCliquesForceGraphicFrame_aux_private H, support z ⊆ P → z = 0) ∧
    ∀ y ∈ Y, ∃ (e : E) (z : E → 𝔽₂), support z ⊆ insert e P ∧
      z e = 1 ∧ combination H.column z = y

private theorem largeCliquesForceGraphicFrame_aux_packets {V : BinarySpace E} {d : ℕ} (pres : H.Presentation V d)
    (Y : H.B → Set (hubLocalization_aux_ambient H)) (pack : ∀ b, largeCliquesForceGraphicFrame_aux_ext H I b → largeCliquesForceGraphicFrame_aux_packet H b (Y b)) :
    largeCliquesForceGraphicFrame_aux_pins H I {y | ∃ b, largeCliquesForceGraphicFrame_aux_ext H I b ∧ y ∈ Y b} := by
  have pick (b : H.B) : largeCliquesForceGraphicFrame_aux_packet H b {y | largeCliquesForceGraphicFrame_aux_ext H I b ∧ y ∈ Y b} := by
    by_cases h : largeCliquesForceGraphicFrame_aux_ext H I b
    · simpa [h] using pack b h
    exact largeCliquesForceGraphicFrame_aux_emptyPacket H _ fun _ hy ↦ h hy.1
  unfold largeCliquesForceGraphicFrame_aux_packet at pick
  choose P tag independent slots using pick
  let S := {e | ∃ b, largeCliquesForceGraphicFrame_aux_ext H I b ∧ e ∈ P b}
  refine ⟨S,?_,?_,?_⟩
  · rintro e ⟨b,out,h⟩ eq
    have hit := (largeCliquesForceGraphicFrame_aux_tagged H I _ b).mpr ⟨tag b e h,out⟩
    have bad := (show largeCliquesForceGraphicFrame_aux_tag H I _ = none from eq).symm.trans hit
    contradiction
  · intro z mem sub
    funext e
    by_contra ne
    obtain ⟨b,_,h⟩ := sub ne
    let T := H.group ⁻¹' {some b}
    have he : e ∈ H.component ⁻¹' T := tag b e h
    have zero : (H.component ⁻¹' T).indicator z = 0 := by
      refine independent b _ (largeCliquesForceGraphicFrame_aux_splitPrivate H pres T z mem) ?_
      intro i hi
      have hi' := Set.support_indicator_subset hi
      rw [mem_support,Set.indicator_of_mem hi'] at hi
      obtain ⟨a,_,ha⟩ := sub hi
      have eq : some a = some b := (tag a i ha).symm.trans hi'
      exact Option.some.inj eq ▸ ha
    exact ne ((Set.indicator_of_mem he _).symm.trans (congrFun zero e))
  rintro y ⟨b,out,h⟩
  obtain ⟨e,z,sub,one,val⟩ := slots b y ⟨out,h⟩
  exact ⟨e,z,sub.trans (Set.insert_subset_insert (fun _ hh ↦ ⟨b,out,hh⟩)),one,val⟩

private def largeCliquesForceGraphicFrame_aux_slice : hubLocalization_aux_ambient H →ₗ[𝔽₂] (∀ j, Cliques.Bits (H.dim j)) where
  toFun y j := if largeCliquesForceGraphicFrame_aux_tag H I j = none then 0 else y.2 j
  map_add' x y := by ext j i; by_cases h : largeCliquesForceGraphicFrame_aux_tag H I j = none <;> simp [h]
  map_smul' a y := by ext j i; by_cases h : largeCliquesForceGraphicFrame_aux_tag H I j = none <;> simp [h]

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_clear (cover : ∀ z ∈ H.K₀, hubLocalization_aux_flag H z ⊆ I) :
    H.K₀ ≤ LinearMap.ker (largeCliquesForceGraphicFrame_aux_slice H I) := by
  intro z hz
  apply LinearMap.mem_ker.mpr
  funext j
  cases h : largeCliquesForceGraphicFrame_aux_tag H I j with
  | none => simp [largeCliquesForceGraphicFrame_aux_slice,h]
  | some b =>
    obtain ⟨tag,u,hu,out⟩ := (largeCliquesForceGraphicFrame_aux_tagged H I _ _).mp h
    have zero : z.2 j = 0 := by_contra fun nz ↦ out (cover _ hz (.inr ⟨j,b,tag,nz,u,hu,rfl⟩))
    simp [largeCliquesForceGraphicFrame_aux_slice,h,zero]

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_sliceColumn {V : BinarySpace E} {d : ℕ} (pres : H.Presentation V d) (e) :
    largeCliquesForceGraphicFrame_aux_slice H I (H.column e) = if e ∈ largeCliquesForceGraphicFrame_aux_interior H I then 0 else H.priv e := by
  funext j
  change (if largeCliquesForceGraphicFrame_aux_tag H I j = none then 0 else H.priv e j) = _
  by_cases h : H.component e = j
  · subst j
    by_cases inside : e ∈ largeCliquesForceGraphicFrame_aux_interior H I
    · rw [ite_eq_left inside,ite_eq_left (show largeCliquesForceGraphicFrame_aux_tag H I (H.component e) = none from inside)]; rfl
    rw [ite_eq_right inside,ite_eq_right (show largeCliquesForceGraphicFrame_aux_tag H I (H.component e) ≠ none from inside)]
  split_ifs <;> simp [pres.2.2.2.2.1 e j h]

end

section

variable (H : Hub E) (I : Set (Nodes H.T))

private abbrev largeCliquesForceGraphicFrame_aux_dualSpace := hubLocalization_aux_ambient H →ₗ[𝔽₂] 𝔽₂

private def largeCliquesForceGraphicFrame_aux_vanish (α : largeCliquesForceGraphicFrame_aux_dualSpace H) (Y : Set (hubLocalization_aux_ambient H)) :=
  ∀ y ∈ Y, α y = 0

private def largeCliquesForceGraphicFrame_aux_fixed (α β : largeCliquesForceGraphicFrame_aux_dualSpace H) :=
  H.K₀ ≤ LinearMap.ker β ∧ ∀ e ∈ largeCliquesForceGraphicFrame_aux_interior H I, β (H.column e) = α (H.column e)

private theorem largeCliquesForceGraphicFrame_aux_adjust {V : BinarySpace E} {d : ℕ} (pres : H.Presentation V d)
    (cover : ∀ z ∈ H.K₀, hubLocalization_aux_flag H z ⊆ I)
    {P : Set E} (out : P ⊆ (largeCliquesForceGraphicFrame_aux_interior H I)ᶜ)
    (ind : ∀ z ∈ largeCliquesForceGraphicFrame_aux_private H, support z ⊆ P → z = 0)
    (α : largeCliquesForceGraphicFrame_aux_dualSpace H) (kill : H.K₀ ≤ LinearMap.ker α) :
    ∃ β : largeCliquesForceGraphicFrame_aux_dualSpace H, largeCliquesForceGraphicFrame_aux_fixed H I α β ∧ (∀ e ∈ P, β (H.column e) = 0) ∧
      ∀ y : hubLocalization_aux_ambient H, y.2 = 0 → β y = α y := by
  obtain ⟨l,agree⟩ := gainBalancingAtLargeCliqueModel_aux_factor (only P) (combination H.priv) (α.comp (combination H.column))
    (fun z hz h ↦ by rw [ind z (LinearMap.mem_ker.mpr h) (mem_only.mp hz),map_zero])
  refine ⟨α - l.comp (largeCliquesForceGraphicFrame_aux_slice H I),⟨?_,?_⟩,?_,?_⟩
  · intro y hy
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,
      LinearMap.mem_ker.mp (kill hy),LinearMap.mem_ker.mp (largeCliquesForceGraphicFrame_aux_clear H I cover hy),map_zero,sub_zero]
  · intro e he
    rw [LinearMap.sub_apply,LinearMap.comp_apply,largeCliquesForceGraphicFrame_aux_sliceColumn H I pres,
      ite_eq_left he,map_zero,sub_zero]
  · intro e he
    have h := agree (hubLocalization_aux_unit e) (mem_only.mpr (by simpa [hubLocalization_aux_unit] using he))
    simp only [hubLocalization_aux_unit,combination_single,LinearMap.comp_apply] at h
    rw [LinearMap.sub_apply,LinearMap.comp_apply,largeCliquesForceGraphicFrame_aux_sliceColumn H I pres,ite_eq_right (out he),h,
      sub_self]
  intro y hy
  have zero : largeCliquesForceGraphicFrame_aux_slice H I y = 0 := by funext j; simp [largeCliquesForceGraphicFrame_aux_slice,hy]
  rw [LinearMap.sub_apply,LinearMap.comp_apply,zero,map_zero,sub_zero]

private theorem largeCliquesForceGraphicFrame_aux_slotRead {P : Set E} (y : hubLocalization_aux_ambient H)
    (slot : ∃ (e : E) (z : E → 𝔽₂), support z ⊆ insert e P ∧
      z e = 1 ∧ combination H.column z = y) :
    ∃ e, ∀ β : largeCliquesForceGraphicFrame_aux_dualSpace H, (∀ j ∈ P, β (H.column j) = 0) → β (H.column e) = β y := by
  obtain ⟨e,z,hz,one,rfl⟩ := slot
  refine ⟨e,?_⟩
  intro β pin
  rw [gainBalancingAtLargeCliqueModel_aux_eval,dotProduct,Finset.sum_eq_single_of_mem e (Finset.mem_univ _),one,mul_one]
  intro i _ ne
  by_cases h : z i = 0
  · rw [h,mul_zero]
  rw [pin i ((hz h).resolve_left ne),zero_mul]

end

section

variable (H : Hub E) (I : Set (Nodes H.T)) {t : ℕ} (a : Fin t → hubLocalization_aux_ambient H)

def largeCliquesForceGraphicFrame_aux_trees (Y : Set (hubLocalization_aux_ambient H)) :=
  ∃ J ⊆ Y, (∀ i j, i ≠ j → ∃ y ∈ Y, ∀ β : largeCliquesForceGraphicFrame_aux_dualSpace H, largeCliquesForceGraphicFrame_aux_vanish H β J →
      β y = β (a i + a j)) ∧
    ∀ α : largeCliquesForceGraphicFrame_aux_dualSpace H, H.K₀ ≤ LinearMap.ker α → ∃ β : largeCliquesForceGraphicFrame_aux_dualSpace H, largeCliquesForceGraphicFrame_aux_fixed H I α β ∧
      largeCliquesForceGraphicFrame_aux_vanish H β J ∧ ∀ i, β (a i) = α (a i)

private def largeCliquesForceGraphicFrame_aux_liveSlots : Set (E ⊕ Fin t × Fin t) :=
  {e | Sum.elim (fun x ↦ x ∈ largeCliquesForceGraphicFrame_aux_interior H I) (fun x : Fin t × Fin t ↦ x.1 ≠ x.2) e}

private def largeCliquesForceGraphicFrame_aux_list : E ⊕ Fin t × Fin t → hubLocalization_aux_ambient H :=
  Sum.elim H.column (fun x ↦ a x.1 + a x.2)

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_displayRows (y) :
    y ∈ largeCliquesForceGraphicFrame_aux_display H I a ↔ ∃ α : largeCliquesForceGraphicFrame_aux_dualSpace H, H.K₀ ≤ LinearMap.ker α ∧
      y = Device.keep (largeCliquesForceGraphicFrame_aux_liveSlots H I (t := t)) (α ∘ largeCliquesForceGraphicFrame_aux_list H a) := by
  rw [largeCliquesForceGraphicFrame_aux_display,gainBalancingAtLargeCliqueModel_aux_mem]
  let q : hubLocalization_aux_ambient H →ₗ[𝔽₂] largeCliquesForceGraphicFrame_aux_space H := (LinearMap.inl _ _ _).comp H.K₀.mkQ
  have eq (l : largeCliquesForceGraphicFrame_aux_space H →ₗ[𝔽₂] 𝔽₂) (e : E ⊕ Fin t × Fin t) :
      l (Sum.elim (largeCliquesForceGraphicFrame_aux_inner H I) (fun e : Fin t × Fin t ↦ largeCliquesForceGraphicFrame_aux_vertex H (a e.1) +
        largeCliquesForceGraphicFrame_aux_vertex H (a e.2)) e) =
        Device.keep (largeCliquesForceGraphicFrame_aux_liveSlots H I) ((l.comp q) ∘ largeCliquesForceGraphicFrame_aux_list H a) e := by
    cases e with
    | inl v =>
      by_cases m : v ∈ largeCliquesForceGraphicFrame_aux_interior H I
      · rw [show Device.keep (largeCliquesForceGraphicFrame_aux_liveSlots H I) _ (Sum.inl v) = _ from
          Set.indicator_of_mem (show Sum.inl v ∈ largeCliquesForceGraphicFrame_aux_liveSlots H I (t := t) from m) _,Sum.elim_inl,
          largeCliquesForceGraphicFrame_aux_inner,ite_eq_left m]
        rfl
      rw [show Device.keep (largeCliquesForceGraphicFrame_aux_liveSlots H I) _ (Sum.inl v) = 0 from
        Set.indicator_of_notMem (show Sum.inl v ∉ largeCliquesForceGraphicFrame_aux_liveSlots H I (t := t) from m) _,Sum.elim_inl,
        largeCliquesForceGraphicFrame_aux_inner,ite_eq_right m,map_zero]
    | inr e =>
      have pair (i j : Fin t) : largeCliquesForceGraphicFrame_aux_vertex H (a i) + largeCliquesForceGraphicFrame_aux_vertex H (a j) = q (a i + a j) := by
        apply Prod.ext
        · exact (map_add H.K₀.mkQ _ _).symm
        exact CharTwo.add_self_eq_zero _
      rw [Sum.elim_inr,pair]
      by_cases h : e.1 = e.2
      · rw [show Device.keep (largeCliquesForceGraphicFrame_aux_liveSlots H I) _ (Sum.inr e) = 0 from
          Set.indicator_of_notMem (show Sum.inr e ∉ largeCliquesForceGraphicFrame_aux_liveSlots H I from not_not.mpr h) _,h,
          map_add,map_add,CharTwo.add_self_eq_zero]
      exact (Set.indicator_of_mem (show Sum.inr e ∈ largeCliquesForceGraphicFrame_aux_liveSlots H I from h)
        ((l.comp q) ∘ largeCliquesForceGraphicFrame_aux_list H a)).symm
  constructor
  · rintro ⟨l,val⟩
    refine ⟨l.comp q,?_,funext fun e ↦ (val e).trans (eq l e)⟩
    intro z hz
    rw [LinearMap.mem_ker,LinearMap.comp_apply]
    have h : q z = 0 := Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr hz) rfl
    rw [h,map_zero]
  rintro ⟨α,kill,rfl⟩
  let l := (H.K₀.liftQ α kill).comp (LinearMap.fst 𝔽₂ _ 𝔽₂)
  exact ⟨l,fun e ↦ (eq l e).symm⟩

end

section

variable (H : Hub E) (I : Set (Nodes H.T)) {t : ℕ} (a : Fin t → hubLocalization_aux_ambient H)

theorem largeCliquesForceGraphicFrame_aux_realize {V : BinarySpace E} {d : ℕ} (pres : H.Presentation V d)
    (cover : ∀ z ∈ H.K₀, hubLocalization_aux_flag H z ⊆ I) (large : 5 ≤ t)
    (Y : Set (hubLocalization_aux_ambient H)) (clean : ∀ y ∈ Y, y.2 = 0)
    (pins : largeCliquesForceGraphicFrame_aux_pins H I Y) (trees : largeCliquesForceGraphicFrame_aux_trees H I a Y) :
    layers (largeCliquesForceGraphicFrame_aux_display H I a) ≤ layers V := by
  obtain ⟨P,out,ind,slot⟩ := pins
  obtain ⟨J,sub,edge,extend⟩ := trees
  choose r read using fun y : Y ↦ largeCliquesForceGraphicFrame_aux_slotRead H y.val (slot y.val y.property)
  have someY : Y.Nonempty := by
    obtain ⟨y,hy,_⟩ := edge ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)
    exact ⟨y,hy⟩
  have cross (e : Fin t × Fin t) : ∃ y : Y, e.1 ≠ e.2 →
      ∀ l : largeCliquesForceGraphicFrame_aux_dualSpace H, largeCliquesForceGraphicFrame_aux_vanish H l J → l y.val = l (a e.1 + a e.2) := by
    by_cases h : e.1 ≠ e.2
    · obtain ⟨y,hy,eq⟩ := edge e.1 e.2 h
      exact ⟨⟨y,hy⟩,fun _ ↦ eq⟩
    exact ⟨⟨someY.choose,someY.choose_spec⟩,fun he ↦ (h he).elim⟩
  choose v value using cross
  let f : E ⊕ Fin t × Fin t → E := Sum.elim id (r ∘ v)
  let T := P ∪ r '' {y : Y | y.val ∈ J}
  let X := largeCliquesForceGraphicFrame_aux_liveSlots H I (t := t)
  have trace (β : largeCliquesForceGraphicFrame_aux_dualSpace H) (pin : ∀ e ∈ P, β (H.column e) = 0)
      (van : largeCliquesForceGraphicFrame_aux_vanish H β J) :
      Device.keep X ((β ∘ H.column) ∘ f) = Device.keep X (β ∘ largeCliquesForceGraphicFrame_aux_list H a) := by
    apply Set.indicator_congr
    rintro (e|e) he
    · rfl
    exact (read (v e) β pin).trans (value e he β van)
  suffices largeCliquesForceGraphicFrame_aux_display H I a = (Replication.copies (Block.center V T) f).map (Device.keep X) by
    rw [this]
    exact (largeCliquesForceGraphicFrame_aux_mask _ X).trans (Readout.copyFlags _ _ _)
  ext y
  rw [largeCliquesForceGraphicFrame_aux_displayRows]
  constructor
  · rintro ⟨α,kill,rfl⟩
    obtain ⟨γ,⟨kg,fix⟩,van,keep⟩ := extend α kill
    obtain ⟨β,⟨kb,fix'⟩,pin,agree⟩ := largeCliquesForceGraphicFrame_aux_adjust H I pres cover out ind γ kg
    have zero : largeCliquesForceGraphicFrame_aux_vanish H β J := fun y hy ↦ (agree _ (clean y (sub hy))).trans (van y hy)
    have mem : β ∘ H.column ∈ Block.center V T := by
      refine Wing.mem_center_iff.mpr ⟨(pres.2.2.1 _).mpr ⟨β,kb,fun _ ↦ rfl⟩,?_⟩
      rintro e (he|⟨u,hu,rfl⟩)
      · exact pin _ he
      exact (read u β pin).trans (zero _ hu)
    refine ⟨_,Replication.mem_copies.mpr ⟨_,mem,rfl⟩,(trace β pin zero).trans ?_⟩
    apply Set.indicator_congr
    rintro (e|e) he
    · exact (fix' e he).trans (fix e he)
    change β (a e.1 + a e.2) = α (a e.1 + a e.2)
    have h := value e he γ van
    rw [← value e he β zero,agree _ (clean _ (v e).property),h,map_add,keep,keep,map_add]
  rintro ⟨w,hw,rfl⟩
  obtain ⟨z,hz,rfl⟩ := Replication.mem_copies.mp hw
  obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hz
  obtain ⟨β,kill,val⟩ := (pres.2.2.1 _).mp mem
  have pin (e) (he : e ∈ P) : β (H.column e) = 0 :=
    (val e).symm.trans (off e (.inl he))
  have zero : largeCliquesForceGraphicFrame_aux_vanish H β J := by
    intro y hy
    let u : Y := ⟨y,sub hy⟩
    exact (read u β pin).symm.trans ((val _).symm.trans (off _ (.inr ⟨u,hy,rfl⟩)))
  have eq : z = β ∘ H.column := funext val
  rw [eq]
  exact ⟨β,kill,trace β pin zero⟩

end

section

variable (H : Hub E) {t : ℕ} {I : Set (Nodes H.T)} (D : largeCliquesForceGraphicFrame_aux_Layout H I t)

def largeCliquesForceGraphicFrame_aux_absorb (w : Nodes H.T → H.O) :=
  (∀ u, w (.inl u) = u) ∧ (∀ b, w (.inr b) ∈ H.T b.val) ∧
    ∀ i x, x ∈ D.R.branch i → Sum.inl (w x) ∈ D.R.branch i

omit [Fintype E] in
theorem largeCliquesForceGraphicFrame_aux_absorption (large : 5 ≤ t) : ∃ w, largeCliquesForceGraphicFrame_aux_absorb H D w := by
  have pick (b : {b // (H.T b).ncard = 3}) :
      ∃ u ∈ H.T b.val, ∀ i, Sum.inr b ∈ D.R.branch i → Sum.inl u ∈ D.R.branch i := by
    by_cases used : ∃ i, Sum.inr b ∈ D.R.branch i
    · obtain ⟨i,hi⟩ := used
      obtain ⟨u,hu⟩ := largeCliquesForceGraphicFrame_aux_branchOrdinary H D large i
      have ne : (⟨Sum.inr b,hi⟩ : ↥(D.R.branch i)) ≠ ⟨Sum.inl u,hu⟩ := by
        intro e
        have := congrArg Subtype.val e
        contradiction
      obtain ⟨⟨v,hv⟩,adj⟩ := (D.R.connected i _ _).nonempty_neighborSet_left ne
      have edge : H.adjacency.Adj (Sum.inr b) v := adj.1
      cases v with
      | inl x =>
        exact ⟨x,edge.2.resolve_right id,fun j h ↦ (largeCliquesForceGraphicFrame_aux_uniqueBranch H D hi h) ▸ hv⟩
      | inr a => exact (edge.2.elim id id).elim
    obtain ⟨u,hu⟩ := (Set.ncard_pos (H.T b.val).toFinite).mp ((by decide : 0 < 3).trans_eq b.property.symm)
    exact ⟨u,hu,fun i h ↦ (used ⟨i,h⟩).elim⟩
  choose w leaf stay using pick
  refine ⟨Sum.elim id w,fun _ ↦ rfl,leaf,?_⟩
  rintro i (u|b) hx
  · exact hx
  exact stay b i hx

private def largeCliquesForceGraphicFrame_aux_exception (x y : Nodes H.T) :=
  ∃ h, {x,y} = (Sum.inl '' H.T (D.g h) : Set (Nodes H.T))

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_rootHere {x y} (ex : largeCliquesForceGraphicFrame_aux_exception H D x y) :
    ∃ h, x ∈ Sum.inl '' H.T (D.g h) ∧ y ∈ Sum.inl '' H.T (D.g h) ∧
      (x = Sum.inl (D.r h) ∨ y = Sum.inl (D.r h)) := by
  obtain ⟨h,eq⟩ := ex
  have hit : Sum.inl (D.r h) ∈ ({x,y} : Set (Nodes H.T)) :=
    eq.symm ▸ (show Sum.inl (D.r h) ∈ (Sum.inl '' H.T (D.g h) : Set (Nodes H.T))
      from ⟨_,(D.witness h).1,rfl⟩)
  refine ⟨h,by rw [← eq]; simp,by rw [← eq]; simp,?_⟩
  exact hit.imp Eq.symm Eq.symm

def largeCliquesForceGraphicFrame_aux_treeIndex (h : ↥(largeCliquesForceGraphicFrame_aux_types H I)) := D.a ⟨Sum.inl (D.r h),(D.fresh h).1⟩

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_whereRoot (h) : Sum.inl (D.r h) ∈ D.R.branch (largeCliquesForceGraphicFrame_aux_treeIndex H D h) :=
  D.contains _

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_indexInj : Injective (largeCliquesForceGraphicFrame_aux_treeIndex H D) := by
  intro h j e
  exact D.rinj (Sum.inl.inj (congrArg Subtype.val (D.a.injective e)))

end

section

variable (H : Hub E) {t : ℕ} {I : Set (Nodes H.T)} (D : largeCliquesForceGraphicFrame_aux_Layout H I t)

private def largeCliquesForceGraphicFrame_aux_constant (i : Fin t) (p : Nodes H.T → 𝔽₂) :=
  ∀ x ∈ D.R.branch i, ∀ y ∈ D.R.branch i, (largeCliquesForceGraphicFrame_aux_outer H I).Adj x y →
    ¬ largeCliquesForceGraphicFrame_aux_exception H D x y → p x = p y

def largeCliquesForceGraphicFrame_aux_linked (i : Fin t) (x : Nodes H.T) :=
  ∀ p, largeCliquesForceGraphicFrame_aux_constant H D i p → ∀ u ∈ D.U i, p u = p x

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_regularCross {x y} (hx : x ∉ D.S) (hy : y ∉ D.S) :
    ¬ largeCliquesForceGraphicFrame_aux_exception H D x y := by
  intro ex
  obtain ⟨h,_,_,e|e⟩ := largeCliquesForceGraphicFrame_aux_rootHere H D ex
  · exact hx (e.symm ▸ (D.fresh h).1)
  exact hy (e.symm ▸ (D.fresh h).1)

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_allLinked (i : Fin t)
    (go : ∀ x ∈ D.R.branch i, ∀ y ∈ D.R.branch i, largeCliquesForceGraphicFrame_aux_linked H D i x →
      ¬ largeCliquesForceGraphicFrame_aux_exception H D x y) : ∀ x ∈ D.R.branch i, largeCliquesForceGraphicFrame_aux_linked H D i x := by
  obtain ⟨ne,conn⟩ := (geelenGerards_aux_conn _).mp (D.spare i).1
  obtain ⟨v,hv⟩ := ne
  have start : largeCliquesForceGraphicFrame_aux_linked H D i v := by
    intro p ok u hu
    obtain ⟨b,T,sub,path⟩ := conn v hv u hu
    apply geelenGerards_aux_Paths.follow path sub (L := {x | p x = p v}) rfl
    intro x y _ hx hy e h
    have a := (D.spare i).2 hx
    have b := (D.spare i).2 hy
    exact (ok x a.1 y b.1 e (largeCliquesForceGraphicFrame_aux_regularCross H D a.2 b.2)).symm.trans h
  intro x hx
  obtain ⟨b,T,sub,path⟩ := ((geelenGerards_aux_conn _).mp (D.R.connected i)).2
    v ((D.spare i).2 hv).1 x hx
  apply geelenGerards_aux_Paths.follow path sub (L := {x | largeCliquesForceGraphicFrame_aux_linked H D i x}) start
  intro u v _ hu hv edge h p ok y hy
  exact (h p ok y hy).trans (ok u hu v hv edge (go u hu v hv h))

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_internalEx {i : Fin t} {x y} (hx : x ∈ D.R.branch i) (hy : y ∈ D.R.branch i)
    (ex : largeCliquesForceGraphicFrame_aux_exception H D x y) :
    ∃ h, largeCliquesForceGraphicFrame_aux_treeIndex H D h = i ∧ x ∈ Sum.inl '' H.T (D.g h) := by
  obtain ⟨h,sub,_,e⟩ := largeCliquesForceGraphicFrame_aux_rootHere H D ex
  have hit := largeCliquesForceGraphicFrame_aux_whereRoot H D h
  exact ⟨h,largeCliquesForceGraphicFrame_aux_uniqueBranch H D hit (e.elim (fun he ↦ he ▸ hx) (fun he ↦ he ▸ hy)),sub⟩

-- Dropping a witness link leaves at least one of its ends connected to
-- the spare. The same spoke is available at that end.
omit [Fintype E] in
theorem largeCliquesForceGraphicFrame_aux_endpoint (h : ↥(largeCliquesForceGraphicFrame_aux_types H I)) :
    ∃ u ∈ H.T (D.g h), Sum.inl u ∈ D.R.branch (largeCliquesForceGraphicFrame_aux_treeIndex H D h) ∧
      largeCliquesForceGraphicFrame_aux_linked H D (largeCliquesForceGraphicFrame_aux_treeIndex H D h) (Sum.inl u) := by
  by_contra no
  suffices ∀ x ∈ D.R.branch (largeCliquesForceGraphicFrame_aux_treeIndex H D h), largeCliquesForceGraphicFrame_aux_linked H D (largeCliquesForceGraphicFrame_aux_treeIndex H D h) x from
    no ⟨_,(D.witness h).1,largeCliquesForceGraphicFrame_aux_whereRoot H D h,this _ (largeCliquesForceGraphicFrame_aux_whereRoot H D h)⟩
  apply largeCliquesForceGraphicFrame_aux_allLinked
  intro x hx y hy before ex
  obtain ⟨k,eq,u,hu,rfl⟩ := largeCliquesForceGraphicFrame_aux_internalEx H D hx hy ex
  obtain rfl := largeCliquesForceGraphicFrame_aux_indexInj H D eq
  exact no ⟨u,hu,hx,before⟩

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_plainBranch {i : Fin t} {u : H.O} (hu : Sum.inl u ∈ D.R.branch i)
    (separate : ∀ h, Sum.inl (D.r h) ∉ D.R.branch i) :
    largeCliquesForceGraphicFrame_aux_linked H D i (Sum.inl u) := by
  refine largeCliquesForceGraphicFrame_aux_allLinked H D i ?_ _ hu
  intro x hx y hy _ ex
  obtain ⟨h,e,_⟩ := largeCliquesForceGraphicFrame_aux_internalEx H D hx hy ex
  exact separate h (e ▸ largeCliquesForceGraphicFrame_aux_whereRoot H D h)

end

section

variable (H : Hub E) {t : ℕ} {I : Set (Nodes H.T)} (D : largeCliquesForceGraphicFrame_aux_Layout H I t)
    (w : Nodes H.T → H.O) (z : ↥(largeCliquesForceGraphicFrame_aux_types H I) → H.O)

private def largeCliquesForceGraphicFrame_aux_batch (b : H.B) : Set (hubLocalization_aux_ambient H) :=
  {y | (∃ h, D.g h = b ∧ y = largeCliquesForceGraphicFrame_aux_ordinary H (z h) + largeCliquesForceGraphicFrame_aux_hub H h.val) ∨
    (b ∉ Set.range D.g ∧ ∃ u v, u ≠ v ∧ H.T b = {u,v} ∧
      y = largeCliquesForceGraphicFrame_aux_ordinary H u + largeCliquesForceGraphicFrame_aux_ordinary H v) ∨
    ∃ ht : (H.T b).ncard = 3, ∃ v ∈ H.T b, v ≠ w (.inr ⟨b,ht⟩) ∧
      y = largeCliquesForceGraphicFrame_aux_ordinary H (w (.inr ⟨b,ht⟩)) + largeCliquesForceGraphicFrame_aux_ordinary H v}

def largeCliquesForceGraphicFrame_aux_edges : Set (hubLocalization_aux_ambient H) :=
  {y | ∃ b, largeCliquesForceGraphicFrame_aux_ext H I b ∧ y ∈ largeCliquesForceGraphicFrame_aux_batch H D w z b}

private theorem largeCliquesForceGraphicFrame_aux_shrinkPacket {b : H.B} {X Y : Set (hubLocalization_aux_ambient H)}
    (pack : largeCliquesForceGraphicFrame_aux_packet H b X) (sub : Y ⊆ X) : largeCliquesForceGraphicFrame_aux_packet H b Y := by
  obtain ⟨P,tag,ind,read⟩ := pack
  exact ⟨P,tag,ind,fun y h ↦ read y (sub h)⟩

theorem largeCliquesForceGraphicFrame_aux_batches {V : BinarySpace E} {d : ℕ}
    (pres : H.Presentation V d) (groups : H.Groups) (absorb : largeCliquesForceGraphicFrame_aux_absorb H D w)
    (endpt : ∀ h, z h ∈ H.T (D.g h)) : largeCliquesForceGraphicFrame_aux_pins H I (largeCliquesForceGraphicFrame_aux_edges H D w z) := by
  refine largeCliquesForceGraphicFrame_aux_packets H I pres (largeCliquesForceGraphicFrame_aux_batch H D w z) ?_
  intro b _
  by_cases used : b ∈ Set.range D.g
  · obtain ⟨i,rfl⟩ := used
    have s := largeCliquesForceGraphicFrame_aux_spoke H groups _ _ (D.witness i).2
    refine largeCliquesForceGraphicFrame_aux_shrinkPacket H (largeCliquesForceGraphicFrame_aux_fromRead H _ _ _ (s.2 _ (endpt i))) ?_
    rintro y (⟨h,e,rfl⟩|⟨miss,_⟩|⟨ht,_⟩)
    · rw [D.ginj e]
      simp [largeCliquesForceGraphicFrame_aux_ordinary,largeCliquesForceGraphicFrame_aux_hub]
    · exact (miss ⟨i,rfl⟩).elim
    exact ((show 2 < (H.T (D.g i)).ncard from (by decide : 2 < 3).trans_eq ht.symm).not_ge s.1).elim
  have ordinary (y) (hy : y ∈ largeCliquesForceGraphicFrame_aux_batch H D w z b) :=
    hy.resolve_left (fun h ↦ used ⟨h.choose,h.choose_spec.1⟩)
  rcases groups.2.1 b with one|⟨u,v,ne,eq,read,_⟩|⟨ht,star⟩
  · apply largeCliquesForceGraphicFrame_aux_emptyPacket
    intro y hy
    rcases ordinary y hy with ⟨_,u,v,ne,eq,_⟩|⟨ht,_⟩
    · rw [eq,Set.ncard_pair ne] at one
      contradiction
    omega
  · refine largeCliquesForceGraphicFrame_aux_shrinkPacket H (largeCliquesForceGraphicFrame_aux_fromRead H _ _ _ read) ?_
    intro y hy
    have two : (H.T b).ncard = 2 := by rw [eq,Set.ncard_pair ne]
    rcases ordinary y hy with ⟨_,x,y',_,he,rfl⟩|⟨ht,_⟩
    · have val := Relations.bits_equal (((Relations.support_pair ne).trans eq.symm).trans
        (he.trans (Relations.support_pair (show x ≠ y' from by
          intro e; simp [he,e] at two)).symm))
      change Cliques.pair u v = Cliques.pair x y' at val
      rw [val]
      simp [largeCliquesForceGraphicFrame_aux_ordinary,Cliques.pair,hubLocalization_aux_unit]
    omega
  refine largeCliquesForceGraphicFrame_aux_shrinkPacket H (largeCliquesForceGraphicFrame_aux_fromStar H pres b ht star _ (absorb.2.1 ⟨b,ht⟩)) ?_
  intro y hy
  rcases ordinary y hy with ⟨_,x,y',ne,eq,_⟩|⟨_,h⟩
  · rw [eq,Set.ncard_pair ne] at ht
    contradiction
  exact h

omit [Fintype E] in
theorem largeCliquesForceGraphicFrame_aux_pure (y) (hy : y ∈ largeCliquesForceGraphicFrame_aux_edges H D w z) : y.2 = 0 := by
  rcases hy with ⟨_,_,⟨_,_,rfl⟩|⟨_,_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩⟩ <;> simp [largeCliquesForceGraphicFrame_aux_ordinary,largeCliquesForceGraphicFrame_aux_hub]

end

section

variable (H : Hub E) {t : ℕ} {I : Set (Nodes H.T)} (D : largeCliquesForceGraphicFrame_aux_Layout H I t)
    (w : Nodes H.T → H.O) (z : ↥(largeCliquesForceGraphicFrame_aux_types H I) → H.O)

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_edgeRead (absorb : largeCliquesForceGraphicFrame_aux_absorb H D w) {x y}
    (edge : (largeCliquesForceGraphicFrame_aux_outer H I).Adj x y) (ok : ¬ largeCliquesForceGraphicFrame_aux_exception H D x y) (ne : w x ≠ w y) :
    largeCliquesForceGraphicFrame_aux_ordinary H (w x) + largeCliquesForceGraphicFrame_aux_ordinary H (w y) ∈ largeCliquesForceGraphicFrame_aux_edges H D w z := by
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      obtain ⟨b,eq⟩ : ∃ b, H.T b = {u,v} := by
        rcases edge.1.2 with h|⟨b,h⟩
        · exact h
        exact ⟨b,h.trans (Set.pair_comm _ _)⟩
      have out : largeCliquesForceGraphicFrame_aux_ext H I b := edge.2.2.elim (fun h ↦ ⟨u,by simp [eq],h⟩)
        (fun h ↦ ⟨v,by simp [eq],h⟩)
      have unused : b ∉ Set.range D.g := by
        rintro ⟨h,rfl⟩
        exact ok ⟨h,by rw [eq,Set.image_pair]⟩
      rw [absorb.1,absorb.1] at ne ⊢
      exact ⟨b,out,.inr (.inl ⟨unused,u,v,ne,eq,rfl⟩)⟩
    | inr b =>
      rw [absorb.1] at ne ⊢
      exact ⟨b.val,D.arms b u edge.symm,.inr (.inr ⟨b.property,u,
        edge.1.2.resolve_left id,ne,add_comm _ _⟩)⟩
  | inr b =>
    cases y with
    | inr d => exact (edge.1.2.elim id id).elim
    | inl v =>
      rw [absorb.1] at ne ⊢
      exact ⟨b.val,D.arms b v edge,.inr (.inr ⟨b.property,v,
        edge.1.2.resolve_right id,ne.symm,rfl⟩)⟩

end

section

variable (H : Hub E) {t : ℕ} {I : Set (Nodes H.T)} (D : largeCliquesForceGraphicFrame_aux_Layout H I t)
    (w : Nodes H.T → H.O) (z : ↥(largeCliquesForceGraphicFrame_aux_types H I) → H.O) (a : Fin t → hubLocalization_aux_ambient H)

private def largeCliquesForceGraphicFrame_aux_forest :=
  {y ∈ largeCliquesForceGraphicFrame_aux_edges H D w z |
    (∃ i u v, Sum.inl u ∈ D.R.branch i ∧ Sum.inl v ∈ D.R.branch i ∧
      y = largeCliquesForceGraphicFrame_aux_ordinary H u + largeCliquesForceGraphicFrame_aux_ordinary H v) ∨
    ∃ h, y = largeCliquesForceGraphicFrame_aux_ordinary H (z h) + largeCliquesForceGraphicFrame_aux_hub H h.val}

def largeCliquesForceGraphicFrame_aux_chosen :=
  ∀ h, z h ∈ H.T (D.g h) ∧ Sum.inl (z h) ∈ D.R.branch (largeCliquesForceGraphicFrame_aux_treeIndex H D h) ∧
    largeCliquesForceGraphicFrame_aux_linked H D (largeCliquesForceGraphicFrame_aux_treeIndex H D h) (Sum.inl (z h))

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_constantOnTrees (absorb : largeCliquesForceGraphicFrame_aux_absorb H D w)
    (β : largeCliquesForceGraphicFrame_aux_dualSpace H) (van : largeCliquesForceGraphicFrame_aux_vanish H β (largeCliquesForceGraphicFrame_aux_forest H D w z)) (i : Fin t) :
    largeCliquesForceGraphicFrame_aux_constant H D i (fun x ↦ β (largeCliquesForceGraphicFrame_aux_ordinary H (w x))) := by
  intro x hx y hy edge reg
  by_cases ne : w x = w y
  · simp [ne]
  have h := van _ ⟨largeCliquesForceGraphicFrame_aux_edgeRead H D w z absorb edge reg ne,.inl ⟨i,_,_,absorb.2.2 i x hx,
    absorb.2.2 i y hy,rfl⟩⟩
  rw [map_add,← CharTwo.sub_eq_add] at h
  exact sub_eq_zero.mp h

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_evaluate (absorb : largeCliquesForceGraphicFrame_aux_absorb H D w) (chosen : largeCliquesForceGraphicFrame_aux_chosen H D z)
    (place : ∀ i, largeCliquesForceGraphicFrame_aux_seat H D i (a i))
    (β : largeCliquesForceGraphicFrame_aux_dualSpace H) (van : largeCliquesForceGraphicFrame_aux_vanish H β (largeCliquesForceGraphicFrame_aux_forest H D w z)) (i : Fin t) (x) (hx : x ∈ D.U i) :
    β (largeCliquesForceGraphicFrame_aux_ordinary H (w x)) = β (a i) := by
  have ok := largeCliquesForceGraphicFrame_aux_constantOnTrees H D w z absorb β van i
  by_cases sp : ∃ h, Sum.inl (D.r h) ∈ D.R.branch i
  · obtain ⟨h,hh⟩ := sp
    have eq := largeCliquesForceGraphicFrame_aux_uniqueBranch H D (largeCliquesForceGraphicFrame_aux_whereRoot H D h) hh
    have present : largeCliquesForceGraphicFrame_aux_ordinary H (z h) + largeCliquesForceGraphicFrame_aux_hub H h.val ∈ largeCliquesForceGraphicFrame_aux_edges H D w z :=
      ⟨D.g h,⟨D.r h,(D.witness h).1,(D.fresh h).2⟩,.inl ⟨h,rfl,rfl⟩⟩
    have v := van _ ⟨present,.inr ⟨h,rfl⟩⟩
    rw [map_add,← CharTwo.sub_eq_add,sub_eq_zero] at v
    have reach : largeCliquesForceGraphicFrame_aux_linked H D i (Sum.inl (z h)) := eq ▸ (chosen h).2.2
    exact (reach _ ok x hx).trans (by rw [absorb.1,v,(place i).2.1 h hh])
  rcases (place i).2.2 with ⟨u,hu,eq⟩|⟨h,hh,_⟩
  · have reach := largeCliquesForceGraphicFrame_aux_plainBranch H D hu (fun h hh ↦ sp ⟨h,hh⟩)
    exact (reach _ ok x hx).trans (by rw [absorb.1,eq])
  exact (sp ⟨h,hh⟩).elim

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_adjacent (absorb : largeCliquesForceGraphicFrame_aux_absorb H D w) (chosen : largeCliquesForceGraphicFrame_aux_chosen H D z)
    (place : ∀ i, largeCliquesForceGraphicFrame_aux_seat H D i (a i)) (i j : Fin t) (ne : i ≠ j) :
    ∃ y ∈ largeCliquesForceGraphicFrame_aux_edges H D w z, ∀ β : largeCliquesForceGraphicFrame_aux_dualSpace H, largeCliquesForceGraphicFrame_aux_vanish H β (largeCliquesForceGraphicFrame_aux_forest H D w z) →
      β y = β (a i + a j) := by
  obtain ⟨x,hx,y,hy,edge⟩ := D.cross ne
  have sx := (D.spare i).2 hx
  have sy := (D.spare j).2 hy
  have diff : w x ≠ w y := fun e ↦ ne (largeCliquesForceGraphicFrame_aux_uniqueBranch H D
    (absorb.2.2 i x sx.1) (e.symm ▸ absorb.2.2 j y sy.1))
  refine ⟨_,largeCliquesForceGraphicFrame_aux_edgeRead H D w z absorb edge (largeCliquesForceGraphicFrame_aux_regularCross H D sx.2 sy.2) diff,?_⟩
  intro β van
  have eq := largeCliquesForceGraphicFrame_aux_evaluate H D w z a absorb chosen place β van
  rw [map_add,eq i x hx,eq j y hy,map_add]

end

section

variable (H : Hub E) {t : ℕ} {I : Set (Nodes H.T)} (D : largeCliquesForceGraphicFrame_aux_Layout H I t)
    (w : Nodes H.T → H.O) (z : ↥(largeCliquesForceGraphicFrame_aux_types H I) → H.O) (a : Fin t → hubLocalization_aux_ambient H)

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_override {V : BinarySpace E} {d : ℕ}
    (pres : H.Presentation V d) (groups : H.Groups)
    (cover : ∀ y ∈ H.K₀, hubLocalization_aux_flag H y ⊆ I) (place : ∀ i, largeCliquesForceGraphicFrame_aux_seat H D i (a i))
    (α : largeCliquesForceGraphicFrame_aux_dualSpace H) (kill : H.K₀ ≤ LinearMap.ker α) :
    ∃ β : largeCliquesForceGraphicFrame_aux_dualSpace H, largeCliquesForceGraphicFrame_aux_fixed H I α β ∧
      (∀ i u, Sum.inl u ∈ D.R.branch i → β (largeCliquesForceGraphicFrame_aux_ordinary H u) = α (a i)) ∧
      ∀ h, β (largeCliquesForceGraphicFrame_aux_hub H h) = α (largeCliquesForceGraphicFrame_aux_hub H h) := by
  let p (u : H.O) := if h : ∃ i, Sum.inl u ∈ D.R.branch i then
    α (a h.choose) - α (largeCliquesForceGraphicFrame_aux_ordinary H u) else 0
  let δ : largeCliquesForceGraphicFrame_aux_dualSpace H := (∑ u, (LinearMap.proj u).smulRight (p u) :
    (H.O → 𝔽₂) →ₗ[𝔽₂] 𝔽₂).comp ((LinearMap.fst 𝔽₂ _ _).comp (LinearMap.fst _ _ _))
  have atRoot (u) (i) (hu : Sum.inl u ∈ D.R.branch i) :
      p u = α (a i) - α (largeCliquesForceGraphicFrame_aux_ordinary H u) := by
    have h : ∃ i, Sum.inl u ∈ D.R.branch i := ⟨i,hu⟩
    rw [show p u = _ from dite_eq_left h,largeCliquesForceGraphicFrame_aux_uniqueBranch H D h.choose_spec hu]
  have same (y : hubLocalization_aux_ambient H) (hy : ∀ u ∈ support y.1.1, Sum.inl u ∈ I) :
      (α + δ) y = α y := by
    change α y + (∑ u, (LinearMap.proj u).smulRight (p u) :
      (H.O → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) y.1.1 = α y
    rw [LinearMap.sum_apply,add_eq_left]
    apply Finset.sum_eq_zero
    intro u _
    rw [LinearMap.smulRight_apply,LinearMap.proj_apply]
    by_cases live : y.1.1 u = 0
    · rw [live,zero_smul]
    have zero : p u = 0 := by
      by_cases h : ∃ i, Sum.inl u ∈ D.R.branch i
      · obtain ⟨i,hi⟩ := h
        rw [atRoot u i hi,(place i).1 u (hy u live) hi,sub_self]
      exact dite_eq_right h
    rw [zero,smul_zero]
  refine ⟨α+δ,⟨?_,?_⟩,?_,?_⟩
  · intro y hy
    rw [LinearMap.mem_ker,same y (fun _ h ↦ cover _ hy (.inl ⟨_,h,rfl⟩))]
    exact kill hy
  · intro e he
    apply same
    intro u h
    by_contra no
    have eq := largeCliquesForceGraphicFrame_aux_insideCoords H I {v | Sum.inl v ∉ I} pres groups (fun _ hv ↦ hv) e he
    exact h (congrFun eq ⟨u,no⟩)
  · intro i u hu
    have eq : δ (largeCliquesForceGraphicFrame_aux_ordinary H u) = p u := by
      simp [δ,largeCliquesForceGraphicFrame_aux_ordinary,hubLocalization_aux_unit,Pi.single_apply]
    rw [LinearMap.add_apply,eq,atRoot u i hu]
    abel
  exact fun h ↦ same _ (by simp [largeCliquesForceGraphicFrame_aux_hub])

omit [Fintype E] in
theorem largeCliquesForceGraphicFrame_aux_contract {V : BinarySpace E} {d : ℕ}
    (pres : H.Presentation V d) (groups : H.Groups)
    (cover : ∀ y ∈ H.K₀, hubLocalization_aux_flag H y ⊆ I)
    (absorb : largeCliquesForceGraphicFrame_aux_absorb H D w) (chosen : largeCliquesForceGraphicFrame_aux_chosen H D z) (place : ∀ i, largeCliquesForceGraphicFrame_aux_seat H D i (a i)) :
    largeCliquesForceGraphicFrame_aux_trees H I a (largeCliquesForceGraphicFrame_aux_edges H D w z) := by
  refine ⟨largeCliquesForceGraphicFrame_aux_forest H D w z,fun _ hy ↦ hy.1,largeCliquesForceGraphicFrame_aux_adjacent H D w z a absorb chosen place,?_⟩
  intro α kill
  obtain ⟨β,fix,ord,hub⟩ := largeCliquesForceGraphicFrame_aux_override H D a pres groups cover place α kill
  refine ⟨β,fix,?_,?_⟩
  · rintro _ ⟨_,⟨i,u,v,hu,hv,rfl⟩|⟨h,rfl⟩⟩
    · rw [map_add,ord i u hu,ord i v hv,CharTwo.add_self_eq_zero]
    rw [map_add,ord _ _ (chosen h).2.1,hub,
      (place _).2.1 h (largeCliquesForceGraphicFrame_aux_whereRoot H D h),CharTwo.add_self_eq_zero]
  intro i
  rcases (place i).2.2 with ⟨u,h,eq⟩|⟨j,_,eq⟩
  · exact (congrArg β eq).trans (ord i u h)
  rw [eq,hub]

end
end
end GroupOptimization.DeltaModularIP
end
