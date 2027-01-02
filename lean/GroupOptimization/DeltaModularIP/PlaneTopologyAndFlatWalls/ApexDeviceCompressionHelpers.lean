import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.DualProjectionRank
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ExposedLinearForms
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.IndependenceAcrossAnnulusHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

open Shared.Binary (restrictCoords mem_sectionSpace sectionSpace_le_project)
open Shared.QuotientDevice (block_iff)
open Shared.Pair (onSet mem_onSet)
open Shared.Relations.Splitting (keep)

private theorem apexDeviceCompression_aux_component {E : Type} (V : BinarySpace E)
    {S Y : Set E} (sub : Y ⊆ S) (hc : Component (sect V S) (Subtype.val ⁻¹' Y)) :
    PlaneWall.ConnectedSpace (sect V Y) := by
  obtain ⟨⟨i,hi⟩,closed,minimal⟩ := hc
  refine ⟨⟨⟨i.val,hi⟩,trivial⟩,fun x hx ↦ by simpa using hx,?_⟩
  intro T _ ht hT
  let R := Subtype.val '' T
  have hr : R ⊆ Y := Set.image_subset_range _ _ |>.trans (by simp)
  have ht' : (Subtype.val : Y → E) ⁻¹' R = T :=
    Set.preimage_image_eq _ Subtype.val_injective
  rw [← ht'] at hT
  have eq := minimal (Subtype.val ⁻¹' R) (Set.preimage_mono hr) (by
    obtain ⟨a,ha⟩ := ht
    exact ⟨⟨a.val,sub a.property⟩,a,ha,rfl⟩)
    ((independenceAcrossAnnulus_aux_closed V (hr.trans sub)).mpr fun x hx ↦
      (independenceAcrossAnnulus_aux_closed V hr).mp hT x
        ((independenceAcrossAnnulus_aux_closed V sub).mp closed x hx))
  rw [← ht']
  exact Set.eq_univ_of_forall fun a ↦ show (⟨a.val,sub a.property⟩ : S) ∈
    (Subtype.val ⁻¹' R) from eq.symm ▸ (show (⟨a.val,sub a.property⟩ : S) ∈
    (Subtype.val ⁻¹' Y) from a.property)

variable {p b α : ℕ} {A : Central p b α} (P : Pieces A)

theorem apexDeviceCompression_aux_group (i : Fin P.D.count) :
    ∃ S ∈ P.groups, deviceSet P.D i ⊆ S ∧
      Component (sect P.U S) (Subtype.val ⁻¹' deviceSet P.D i) := by
  obtain ⟨h,hs⟩ := P.devices.1 (Set.mem_univ i)
  rcases h with h | ⟨e,he,eq⟩
  · exact h
  exact False.elim (he (hs (eq.symm ▸ Set.mem_singleton e)))

theorem apexDeviceCompression_aux_piece {Y : Set A.R} (hy : Y ∈ P.family) :
    (∃ e, P.D.tag e = none ∧ Y = {e}) ∨ ∃ i, deviceSet P.D i = Y := by
  rcases show Y ∈ PiecesOf P.U P.groups from hy with ⟨S,hS,sub,_⟩ | ⟨e,he,rfl⟩
  · obtain ⟨i,_,hi⟩ := P.devices.2.2 (show Y ∈ {Y ∈ PiecesOf P.U P.groups |
        Y ⊆ ⋃₀ P.groups} from ⟨hy,sub.trans (Set.subset_sUnion_of_mem hS)⟩)
    exact .inr ⟨i,hi⟩
  exact .inl ⟨e,(P.free e).mpr he,rfl⟩

theorem apexDeviceCompression_aux_form (i : Fin P.D.count)
    (f : PieceClasses P.U (deviceSet P.D i) →ₗ[ZMod 2] ZMod 2) (hf : f ≠ 0) :
    let Y := deviceSet P.D i
    let V := proj P.U Y
    let W := sect P.U Y
    (∃ t, Elementary (dual W) t ∧ ∀ x : V, t ⬝ᵥ x.val = f (coset V W x)) ∧
      f.comp (P.π i) ∈ (P.D.device i).marks := by
  intro Y V W
  obtain ⟨S,_,sub,hc⟩ := apexDeviceCompression_aux_group P i
  have dim : finrank (ZMod 2) (Classes V W) ≤ 2 := by
    have h := LinearMap.finrank_le_finrank_of_surjective (P.relation i).1
    simpa using h
  obtain ⟨⟨t,ht⟩,pin⟩ := (exposedLinearForms V).2 W (sectionSpace_le_project _ _)
    (apexDeviceCompression_aux_component P.U sub hc) dim f hf
  refine ⟨⟨t,ht⟩,?_,support t,?_⟩
  · intro h
    apply hf
    apply LinearMap.ext
    intro c
    obtain ⟨z,rfl⟩ := (P.relation i).1 c
    exact DFunLike.congr_fun h z
  intro z
  change f (P.π i z) = 0 ↔ _
  rw [← LinearMap.mem_ker]
  change P.π i z ∈ (LinearMap.ker f : Set _) ↔ _
  rw [← pin t ht]
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨x.val,((P.relation i).2 z _).mpr ⟨x.property,he⟩,hx⟩
  rintro ⟨x,hx,he⟩
  obtain ⟨h,eq⟩ := ((P.relation i).2 z _).mp hx
  exact ⟨⟨x,h⟩,he,eq⟩

theorem apexDeviceCompression_aux_marks (i : Fin P.D.count)
    (j : (P.D.device i).marks) :
    ∃ f : PieceClasses P.U (deviceSet P.D i) →ₗ[ZMod 2] ZMod 2,
      f ≠ 0 ∧ f.comp (P.π i) = j.val := by
  obtain ⟨r,hr⟩ := (P.π i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (P.relation i).1)
  obtain ⟨pins,hp⟩ := j.property.2
  have eq : (j.val.comp r).comp (P.π i) = j.val := by
    apply LinearMap.ext
    intro z
    apply sub_eq_zero.mp
    change j.val (r (P.π i z)) - j.val z = 0
    rw [← map_sub]
    refine (hp _).mpr ⟨0,((P.relation i).2 _ _).mpr ⟨Submodule.zero_mem _,?_⟩,fun _ _ ↦ rfl⟩
    rw [map_sub,show P.π i (r (P.π i z)) = P.π i z from DFunLike.congr_fun hr _,sub_self]
    exact map_zero (coset _ _)
  exact ⟨_,fun h ↦ j.property.1 (by rw [← eq,h]; rfl),eq⟩

theorem apexDeviceCompression_aux_detect (i : Fin P.D.count) (z w : Fin 2 → ZMod 2)
    (h : ∀ j : (P.D.device i).marks, j.val z = j.val w) : P.π i z = P.π i w := by
  by_contra ne
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) (sub_ne_zero.mpr ne)
  have hn : f ≠ 0 := by rintro rfl; exact hf rfl
  exact hf ((map_sub f _ _).trans (sub_eq_zero.mpr
    (h ⟨_,(apexDeviceCompression_aux_form P i f hn).2⟩)))

theorem apexDeviceCompression_aux_single (e : A.R) :
    (∃ x ∈ P.U, x e ≠ 0) ∧
    ∀ x : A.R → ZMod 2, ({e} : Set A.R).indicator x ∈ P.U ↔ x e = 0 := by
  have proper : ({e} : Set A.R) ≠ Set.univ := by
    intro h
    have ho := A.Hc.order
    let j : Brick A.Hc.h := (⟨0,by omega⟩,⟨0,by omega⟩)
    let l := mixedBricks_aux_side j
    have hit (i : Fin 6) : A.Hc.edge (l i).val 0 = e.val := by
      have hm := mixedBricks_aux_valid A.Hc A.subwall.1 (l i)
      have he : A.Hc.edge (l i).val 0 ∈ A.R := .inl (Set.mem_iUnion₂.mpr
        ⟨_,hm.1,hm,0,A.Hc.positive _ hm,rfl⟩)
      exact congrArg Subtype.val (show (⟨_,he⟩ : A.R) ∈ ({e} : Set A.R) by rw [h]; trivial)
    have hm (i : Fin 6) := mixedBricks_aux_valid A.Hc A.subwall.1 (l i)
    have eq := A.Hc.privateEdges (x₁ := ((l 0).val,0)) (x₂ := ((l 1).val,0))
      ⟨hm 0,A.Hc.positive _ (hm 0)⟩ ⟨hm 1,A.Hc.positive _ (hm 1)⟩ ((hit 0).trans (hit 1).symm)
    exact (by decide : (0 : Fin 6) ≠ 1) ((mixedBricks_aux_hex _).edges j
      (Subtype.ext (congrArg Prod.fst eq)))
  have bad : ¬ ∀ x ∈ P.U, ({e} : Set A.R).indicator x ∈ P.U := fun h ↦
    proper (P.connected.2.2 _ (Set.subset_univ _) (Set.singleton_nonempty _) h)
  have zero (x : A.R → ZMod 2) (hx : x e = 0) : ({e} : Set A.R).indicator x ∈ P.U := by
    have eq : ({e} : Set A.R).indicator x = 0 := by
      funext i
      by_cases hi : i = e <;> simp [hi,hx]
    rw [eq]
    exact P.U.zero_mem
  refine ⟨?_,fun x ↦ ⟨?_,zero x⟩⟩
  · by_contra! h
    exact bad fun x hx ↦ zero _ (h x hx)
  intro hx
  by_contra ne
  apply bad
  intro y _
  have eq : ({e} : Set A.R).indicator y = y e • ({e} : Set A.R).indicator x := by
    funext i
    by_cases hi : i = e <;>
      simp [hi,Shared.Relations.Splitting.equal ne one_ne_zero]
  rw [eq]
  exact P.U.smul_mem _ hx

theorem apexDeviceCompression_aux_expose (x : A.R → ZMod 2) (hx : x ∈ P.U) :
    ∃ y, Exposes P.U P.D P.π x y := by
  have mem (i : Fin P.D.count) :
      (fun e : deviceSet P.D i ↦ x e.val) ∈ proj P.U (deviceSet P.D i) := ⟨x,hx,rfl⟩
  choose z hz using fun i ↦ (P.relation i).1 (coset _ _ ⟨_,mem i⟩)
  let y (j : P.J) := match P.D.coord.symm j with
    | .inl e => x e.val
    | .inr m => m.snd.val (z m.fst)
  exact ⟨y,fun e ↦ by simp [y],fun i ↦ ⟨mem i,z i,(hz i).symm,fun j ↦ by simp [y]⟩⟩

private abbrev apexDeviceCompression_aux_sum :=
  ⨆ S ∈ P.groups, onSet P.U S

private theorem apexDeviceCompression_aux_restrict (i : Fin P.D.count) :
    proj (apexDeviceCompression_aux_sum P) (deviceSet P.D i) =
    sect P.U (deviceSet P.D i) := by
  obtain ⟨S,hs,sub,hc⟩ := apexDeviceCompression_aux_group P i
  let Y := deviceSet P.D i
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    refine iSup_le fun T ↦ iSup_le fun ht ↦ ?_
    intro x hx
    obtain ⟨hu,hx'⟩ := mem_onSet.mp hx
    apply (block_iff P.U Y x).mpr
    by_cases eq : T = S
    · subst T
      exact (independenceAcrossAnnulus_aux_closed P.U sub).mp hc.2.1 x (by rw [keep hx']; exact hu)
    have zero : Y.indicator x = 0 := by
      funext e
      by_cases he : e ∈ Y
      · rw [Set.indicator_of_mem he]
        exact by_contra fun ne ↦ Set.disjoint_left.mp (P.separate ht hs eq) (hx' ne) (sub he)
      exact Set.indicator_of_notMem he _
    rw [zero]
    exact P.U.zero_mem
  apply Submodule.map_mono
  refine le_iSup_of_le S (le_iSup_of_le hs ?_)
  intro x hx
  have h := mem_onSet.mp (show x ∈ onSet P.U Y from hx)
  exact mem_onSet.mpr ⟨h.1,h.2.trans sub⟩

private theorem apexDeviceCompression_aux_extend {E : Type} [Fintype E] (V : BinarySpace E)
    (Y : Set E) (t : Y → ZMod 2) (ht : Elementary (dual (proj V Y)) t) :
    ∃ u, Elementary (dual V) u ∧ ∀ x, x ⬝ᵥ u = t ⬝ᵥ restrictCoords (ZMod 2) Y x := by
  rw [(dualProjectionRank V Y).1] at ht
  obtain ⟨u,hu,hz,rfl⟩ := mem_sectionSpace.mp ht.1
  refine ⟨u,⟨hu,fun h ↦ ht.2.1 (by rw [h,map_zero]),?_⟩,fun x ↦ ?_⟩
  · intro v hv hn hs
    have hvz : restrictCoords (ZMod 2) Yᶜ v = 0 :=
      funext fun i ↦ by_contra fun h ↦ hs (show i.val ∈ support v from h) (congrFun hz i)
    have hv' : restrictCoords (ZMod 2) Y v ≠ 0 := by
      intro he
      apply hn
      funext e
      by_cases h : e ∈ Y
      · exact congrFun he ⟨_,h⟩
      exact congrFun hvz ⟨_,h⟩
    have sub := ht.2.2 _ (mem_sectionSpace.mpr ⟨v,hv,hvz,rfl⟩) hv' (fun i hi ↦
      hs (show i.val ∈ support v from hi))
    intro i hi
    have hm : i ∈ Y := by_contra fun h ↦ hi (congrFun hz ⟨i,h⟩)
    exact @sub ⟨i,hm⟩ hi
  rw [Shared.Binary.dotProduct_restrictCoords Y x u hz,dotProduct_comm]

private theorem apexDeviceCompression_aux_unit (e : A.R) (he : P.D.tag e = none) :
    Pi.single e 1 ∈ tests P.U P.groups := by
  have vanish : apexDeviceCompression_aux_sum P ≤ LinearMap.ker (LinearMap.proj e) := by
    refine iSup_le fun S ↦ iSup_le fun hs ↦ ?_
    intro x hx
    exact LinearMap.mem_ker.mpr (by_contra fun h ↦ (P.free e).mp he
      ⟨S,hs,(mem_onSet.mp hx).2 (show e ∈ support x from h)⟩)
  refine ⟨?_,fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h e),?_⟩
  · intro x hx
    change x ⬝ᵥ Pi.single e (1 : ZMod 2) = 0
    rw [dotProduct_single,mul_one]
    exact LinearMap.mem_ker.mp (vanish hx)
  intro y _ hn sub a ha
  have same (i : A.R) (hi : i ∈ support (Pi.single e (1 : ZMod 2))) : i = e :=
    by_contra fun ne ↦ hi (Pi.single_eq_of_ne ne _)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  rw [same a ha,← same k (sub hk)]
  exact hk

theorem apexDeviceCompression_aux_test (j : P.J) :
    ∃ t : tests P.U P.groups, (∃ x ∈ P.U, x ⬝ᵥ t.val ≠ 0) ∧
      ∀ x ∈ P.U, ∀ y, Exposes P.U P.D P.π x y → y j = x ⬝ᵥ t.val := by
  obtain ⟨e | ⟨i,k⟩,rfl⟩ := P.D.coord.surjective j
  · obtain ⟨x,hx,hn⟩ := (apexDeviceCompression_aux_single P e.val).1
    refine ⟨⟨_,apexDeviceCompression_aux_unit P _ e.property⟩,⟨x,hx,?_⟩,fun u _ y h ↦ ?_⟩
    · simpa only [dotProduct_single,mul_one] using hn
    · rw [h.1]
      simp
  obtain ⟨f,hf,hk⟩ := apexDeviceCompression_aux_marks P i k
  obtain ⟨t,ht,rep⟩ := (apexDeviceCompression_aux_form P i f hf).1
  rw [← apexDeviceCompression_aux_restrict P i] at ht
  obtain ⟨u,hu,dot⟩ := apexDeviceCompression_aux_extend _ _ t ht
  refine ⟨⟨u,hu⟩,?_,?_⟩
  · obtain ⟨c,hc⟩ := LinearMap.surjective hf 1
    obtain ⟨v,rfl⟩ := (sect P.U (deviceSet P.D i) |>.comap
      (proj P.U (deviceSet P.D i)).subtype).mkQ_surjective c
    obtain ⟨x,hx,he⟩ := v.property
    refine ⟨x,hx,?_⟩
    change x ⬝ᵥ u ≠ 0
    rw [dot,show restrictCoords (ZMod 2) (deviceSet P.D i) x = v.val from he,rep v,coset,hc]
    exact one_ne_zero
  intro x _ y h
  obtain ⟨hx,z,eq,hy⟩ := h.2 i
  change y _ = x ⬝ᵥ u
  rw [hy k,dot,← hk]
  exact ((rep ⟨_,hx⟩).trans (congrArg f eq)).symm

theorem apexDeviceCompression_aux_map :
    ∃ χ : (A.R → ZMod 2) →ₗ[ZMod 2] (P.J → ZMod 2),
      P.bar = P.U.map χ ∧ ∀ x ∈ P.U, Exposes P.U P.D P.π x (χ x) := by
  choose t ht using apexDeviceCompression_aux_test P
  let χ := LinearMap.pi fun j ↦ dotProductBilin (ZMod 2) (ZMod 2) (t j).val
  have eq (x) (hx : x ∈ P.U) (y) (hy : Exposes P.U P.D P.π x y) : χ x = y :=
    funext fun j ↦ (dotProduct_comm _ _).trans ((ht j).2 x hx y hy).symm
  have h (x) (hx : x ∈ P.U) : Exposes P.U P.D P.π x (χ x) := by
    obtain ⟨y,hy⟩ := apexDeviceCompression_aux_expose P x hx
    rw [eq x hx y hy]
    exact hy
  refine ⟨χ,?_,h⟩
  ext y
  rw [P.image]
  exact ⟨fun ⟨x,hx,hy⟩ ↦ ⟨x,hx,eq x hx y hy⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x,hx,h x hx⟩⟩

end
end GroupOptimization.DeltaModularIP
end
