import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexRankTransfer
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexRegionSupportsHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ConnectivityOfMinors
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.MixedBricks
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.TreesOnTriangles

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

open Shared.Binary (Layout cutOrder cutOrder_le_card mem_sectionSpace)
open Shared.Replication (copies)
open Shared.Subdivision (Steps paths)

private theorem apexDiskWidth_aux_leaf {E : Type} [Fintype E] (U : BinarySpace E)
    (w : ℕ) (S : Set E) (bound : S.ncard ≤ w) : Shared.Binary.Layout U w S := by
  have small (T : Set E) (ht : T.ncard ≤ w) : cutOrder U T ≤ w := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at ht
    exact (cutOrder_le_card U T).trans ht
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => exact .leaf (by simp) (small _ bound)
  | @insert i S hi _ ih =>
    have le := (Set.ncard_le_ncard (Set.subset_insert i S)).trans bound
    have one := (Set.ncard_le_ncard (Set.singleton_subset_iff.mpr (Set.mem_insert i S))).trans bound
    rw [← Set.singleton_union] at bound ⊢
    exact .fork (Set.disjoint_singleton_left.mpr hi) (.leaf (by simp) (small _ one))
      (ih le) (small _ bound)

private theorem apexDiskWidth_aux_tree {J I E : Type} [Fintype J] [Fintype I] [Fintype E]
    (V : BinarySpace J) (U : BinarySpace E) (tag : J → I) (part : E → I)
    (onto : Surjective tag)
    (classes : ∀ i, let T := tag ⁻¹' {i}
                    T.ncard = 1 ∨ (T.ncard = 3 ∧ ∀ x ∈ V, ∑ e ∈ T.toFinset, x e = 0))
    (c : ℕ) (small : ∀ i, (part ⁻¹' {i}).ncard ≤ c)
    (transfer : ∀ S : Set I, conn U (part ⁻¹' S) ≤ conn V (tag ⁻¹' S)) :
    branchWidth U ≤ max (4 * branchWidth V) c := by
  let w := max (4 * branchWidth V) c
  rw [branchWidth_eq U]
  apply Shared.Binary.branchWidth_le_of_layout
  change Shared.Binary.Layout U w Set.univ
  by_cases many : 2 ≤ Nat.card I
  · have tree := treesOnTriangles V tag onto many classes (branchWidth V) le_rfl
    have bound {S} (hc : conn V (tag ⁻¹' S) ≤ 4 * branchWidth V) :
        cutOrder U (part ⁻¹' S) ≤ w := by
      rw [← conn_eq]
      exact (transfer S).trans (hc.trans (le_max_left _ _))
    suffices ∀ S, ClassTree V tag (4 * branchWidth V) S → Shared.Binary.Layout U w (part ⁻¹' S) from
      this Set.univ tree
    intro S h
    induction h with
    | leaf i _ => exact apexDiskWidth_aux_leaf _ _ _ ((small i).trans (le_max_right _ _))
    | @fork S T _ _ hd hc ih it =>
      have le := bound (S := S ∪ T) hc
      rw [Set.preimage_union] at le ⊢
      exact .fork (hd.preimage part) ih it le
  apply apexDiskWidth_aux_leaf
  have sub : (Set.univ : Set I).Subsingleton :=
    Set.ncard_le_one_iff_subsingleton.mp (by rw [Set.ncard_univ]; omega)
  rcases isEmpty_or_nonempty E with h|h
  · simp
  let e := Classical.choice h
  have le : Set.univ ⊆ part ⁻¹' {part e} := fun i _ ↦ sub (Set.mem_univ (part i)) (Set.mem_univ _)
  exact (Set.ncard_le_ncard le).trans ((small _).trans (le_max_right _ _))

private theorem apexDiskWidth_aux_restrict {I E : Type} [Fintype I] [Fintype E]
    (U : BinarySpace E) (f : I → E) (inj : Injective f) (Y : Set E) :
    conn (copies U f) (f ⁻¹' Y) ≤ conn U Y := by
  let e := Equiv.ofInjective f inj
  have eq : copies U f = copies (proj U (Set.range f)) e := by
    rw [copies,copies,proj,← Submodule.map_comp]
    rfl
  have minor : MinorOn U (Set.range f) (proj U (Set.range f)) := by
    refine ⟨Set.univ,Set.subset_univ _,?_⟩
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,mem_sectionSpace.mpr ⟨x,hx,funext fun i ↦ (i.property trivial).elim,rfl⟩,rfl⟩
    rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,_,rfl⟩ := mem_sectionSpace.mp hx
    exact ⟨y,hy,rfl⟩
  rw [eq,conn_eq]
  change cutOrder _ (e ⁻¹' (Subtype.val ⁻¹' Y)) ≤ _
  rw [Shared.Binary.cutOrder_equiv,← conn_eq]
  exact (connectivityOfMinors U Y).1 _ _ minor

private theorem apexDiskWidth_aux_contract {h : ℕ} (d : ↥(links h) → ℕ)
    (Y : Set (Steps d)) :
    conn (cut (elementaryWall h)) ((fun l ↦ (⟨l,0⟩ : Steps d)) ⁻¹' Y) ≤
      conn (paths (ZMod 2) mixedBricks_aux_lo mixedBricks_aux_hi d) Y := by
  let f : ↥(links h) → Steps d := fun l ↦ ⟨l,0⟩
  let V := paths (ZMod 2) mixedBricks_aux_lo mixedBricks_aux_hi d
  have eq : copies (dual V) f = dual (cut (elementaryWall h)) := by
    rw [mixedBricks_aux_elementary,dual_eq,dual_eq,
      show Shared.Binary.dual V = _ from Shared.Subdivision.pathDual _ _ d,
      copies,copies,← Submodule.map_comp]
    change Submodule.map (LinearMap.id (R := ZMod 2)) _ = _
    rw [Submodule.map_id]
  have le := apexDiskWidth_aux_restrict (dual V) f (fun _ _ e ↦ congrArg Sigma.fst e) Y
  rw [eq,conn_eq,conn_eq,dual_eq,dual_eq,Shared.Binary.cutOrder_dual,
    Shared.Binary.cutOrder_dual] at le
  rw [conn_eq,conn_eq]
  exact le

private theorem apexDiskWidth_aux_marks {I : Type} (B : Device I) :
    Nat.card ↥B.marks ≤ 3 := by
  let M := (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2
  let _ : Fintype M := Fintype.ofInjective (fun f : M ↦ (f : (Fin 2 → ZMod 2) → ZMod 2))
    DFunLike.coe_injective
  have card : Fintype.card M = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    simp [M]
  have zero : (0 : M) ∉ B.marks := fun h ↦ h.1 rfl
  have le := Set.ncard_le_ncard (Set.subset_univ (insert (0 : M) B.marks))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,card,Set.ncard_insert_of_notMem zero] at le
  rw [Nat.card_coe_set_eq]
  omega

variable {p b α p' : ℕ} {A : Central p b α} (P : Pieces A)

private def apexDiskWidth_aux_tag (Y : Set (Set A.R)) (e : P.exposed Y) : Y :=
  ⟨P.piece e.val,e.property⟩

private theorem apexDiskWidth_aux_onto {Y : Set (Set A.R)} (hy : Y ⊆ P.family) :
    Surjective (apexDiskWidth_aux_tag P Y) := by
  rintro ⟨S,hS⟩
  obtain ⟨j,rfl⟩ := apexRegionSupports_aux_nonempty P (hy hS)
  exact ⟨⟨j,hS⟩,rfl⟩

private theorem apexDiskWidth_aux_triangle {Y : Set (Set A.R)} (hy : Y ⊆ P.family) (S : Y) :
    let T := apexDiskWidth_aux_tag P Y ⁻¹' {S}
    T.ncard = 1 ∨ (T.ncard = 3 ∧ ∀ x ∈ proj P.bar (P.exposed Y), ∑ e ∈ T.toFinset, x e = 0) := by
  intro T
  obtain ⟨e,he⟩ := apexDiskWidth_aux_onto P hy S
  by_cases one : T.Subsingleton
  · exact .inl (Set.ncard_eq_one.mpr ⟨e,one.eq_singleton_of_mem he⟩)
  right
  obtain ⟨u,hu,v,hv,ne⟩ := Set.not_subsingleton_iff.mp one
  have eq {w} (h : w ∈ T) : P.piece w.val = S.val :=
    congrArg Subtype.val (show apexDiskWidth_aux_tag P Y w = S from h)
  rcases apexDeviceCompression_aux_piece P (hy S.property) with ⟨a,tag,ha⟩|⟨i,hi⟩
  · have uniq {w} (h : w ∈ T) : w.val = P.D.coord (.inl ⟨a,tag⟩) := by
      have hw := (eq h).trans ha
      obtain ⟨d | ⟨j,d⟩,hd⟩ := P.D.coord.surjective w.val
      rw [← hd] at hw ⊢
      simp only [Pieces.piece,Equiv.symm_apply_apply] at hw
      · rw [show d = ⟨a,tag⟩ from Subtype.ext (by simpa using hw)]
      rw [← hd] at hw
      simp only [Pieces.piece,Equiv.symm_apply_apply] at hw
      have mem : a ∈ deviceSet P.D j := hw.symm.subset rfl
      exact (Option.some_ne_none j ((show P.D.tag a = some j from mem).symm.trans tag)).elim
    exact (ne (Subtype.ext ((uniq hu).trans (uniq hv).symm))).elim
  let m : (P.D.device i).marks → P.exposed Y := fun j ↦
    ⟨P.D.coord (.inr ⟨i,j⟩),show P.piece _ ∈ Y by
      simp only [Pieces.piece,Equiv.symm_apply_apply]; exact hi.symm ▸ S.property⟩
  have inj : Injective m := by
    intro j k heq
    have h : (Sigma.mk i j : Σ i, ↥(P.D.device i).marks) = ⟨i,k⟩ :=
      Sum.inr.inj (P.D.coord.injective (congrArg Subtype.val heq))
    exact eq_of_heq (Sigma.mk.inj h).2
  have mem (j) : m j ∈ T := by
    apply Subtype.ext
    change P.piece (P.D.coord (.inr ⟨i,j⟩)) = S.val
    simpa [Pieces.piece] using hi
  have inc : T ⊆ Set.range m := by
    intro w hw
    have hw' := (eq hw).trans hi.symm
    obtain ⟨d | ⟨j,d⟩,hd⟩ := P.D.coord.surjective w.val
    · rw [← hd] at hw'
      simp only [Pieces.piece,Equiv.symm_apply_apply] at hw'
      have h : d.val ∈ deviceSet P.D i := hw'.subset rfl
      exact (Option.some_ne_none i ((show P.D.tag d.val = some i from h).symm.trans d.property)).elim
    rw [← hd] at hw'
    simp only [Pieces.piece,Equiv.symm_apply_apply] at hw'
    obtain rfl := P.devices.2.1 (Set.mem_univ j) (Set.mem_univ i) hw'
    exact ⟨d,Subtype.ext hd⟩
  have le : T.ncard ≤ 3 := (Set.ncard_le_ncard inc).trans
    ((Set.ncard_range_of_injective inj).le.trans (apexDiskWidth_aux_marks _))
  obtain ⟨j,rfl⟩ := inc hu
  obtain ⟨k,rfl⟩ := inc hv
  obtain ⟨f,_,hf⟩ := apexDeviceCompression_aux_marks P i j
  obtain ⟨g,_,hg⟩ := apexDeviceCompression_aux_marks P i k
  have nz : f - g ≠ 0 := fun h ↦ ne (congrArg m (Subtype.ext (by rw [← hf,← hg,sub_eq_zero.mp h])))
  let l : (P.D.device i).marks := ⟨_,(apexDeviceCompression_aux_form P i (f-g) nz).2⟩
  have diff : l.val = j.val - k.val := by rw [← hf,← hg]; rfl
  have lj : m l ≠ m j := by
    intro h
    exact k.property.1 (sub_eq_self.mp (diff.symm.trans (congrArg Subtype.val (inj h))))
  have lk : m l ≠ m k := by
    intro h
    have eq' := diff.symm.trans (congrArg Subtype.val (inj h))
    rw [sub_eq_iff_eq_add] at eq'
    apply j.property.1
    apply LinearMap.ext
    intro z
    rw [eq',LinearMap.add_apply,CharTwo.add_self_eq_zero]; rfl
  let R : Set ↥(P.exposed Y) := {m l,m j,m k}
  have card : R.ncard = 3 := by simp [R,Set.ncard_insert_of_notMem,lj,lk,ne]
  have same : T = R := (Set.eq_of_subset_of_ncard_le
    (show R ⊆ T by rintro _ (rfl|rfl|rfl) <;> exact mem _) (le.trans_eq card.symm)).symm
  rw [same,card]
  refine ⟨rfl,?_⟩
  rintro _ ⟨y,hy',rfl⟩
  obtain ⟨_,_,h⟩ := (P.image y).mp hy'
  obtain ⟨_,z,_,hz⟩ := h.2 i
  have eval (t) : read (ZMod 2) (Subtype.val : P.exposed Y → P.J) y (m t) = t.val z := hz t
  simp only [R,Set.toFinset_insert,Set.toFinset_singleton]
  rw [Finset.sum_insert (by simp [lj,lk]),Finset.sum_insert (by simp [ne]),Finset.sum_singleton,
    eval,eval,eval,diff,LinearMap.sub_apply,sub_eq_add_neg,CharTwo.neg_eq,CharTwo.add_self_eq_zero]

private theorem apexDiskWidth_aux_window (h m : ℕ) (hm : 2 ≤ m) (size : 2000*m ≤ h) :
    ∃ d : Point, Even d.1 ∧ Even d.2 ∧
      ∀ u ∈ sites m, d + u ∈ (diskB h).middle.points h := by
  let d : Point := (2*(h/2),2*(h/4))
  refine ⟨d,even_two_mul _,even_two_mul _,?_⟩
  intro u hu
  have sub : d + u ∈ sites h := by
    simp only [sites,d,Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,ne_eq] at hu ⊢
    split_ifs <;> simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add] <;> omega
  refine ⟨⟨sub,?_⟩,by simp [Region.middle,diskB]⟩
  have bx : h ≤ (d+u).1 ∧ (d+u).1 ≤ h + 2*m := by
    simp only [d,Prod.fst_add]; have := hu.1; have := hu.2.1; omega
  have by' : h ≤ 2*(d+u).2 + 1 ∧ 2*(d+u).2 ≤ h + 2*m := by
    simp only [d,Prod.snd_add]; have := hu.2.2.1; have := hu.2.2.2.1; omega
  have lo : 20*m ≤ h/100 := by omega
  have lo' : 20*(m:ℝ) ≤ ((h/100 : ℕ):ℝ) := by exact_mod_cast lo
  have pos : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have x1 : (h:ℝ) ≤ ((d+u).1:ℝ) := by exact_mod_cast bx.1
  have x2 : ((d+u).1:ℝ) ≤ h + 2*(m:ℝ) := by exact_mod_cast bx.2
  have y1 : (h:ℝ) ≤ 2*((d+u).2:ℝ) + 1 := by exact_mod_cast by'.1
  have y2 : 2*((d+u).2:ℝ) ≤ h + 2*(m:ℝ) := by exact_mod_cast by'.2
  simp only [Region.middle,diskB,coord,center,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    Real.norm_eq_abs,max_le_iff,abs_le]
  constructor <;> constructor <;> linarith

private theorem apexDiskWidth_aux_subwall (A : Central p b α) (m : ℕ)
    (hm : 2 ≤ m) (size : 2000*m ≤ A.Hc.h) :
    ∃ H : Wall A.G, H.h = m ∧ H.omitted = ∅ ∧
      ∃ f : Point × Point → Point × Point, Injective f ∧
        ∀ l ∈ links H.h, f l ∈ links A.Hc.h ∧ H.path l ⊆ A.Hc.path (f l) ∧
          (f l).1 ∈ (diskB A.Hc.h).middle.points A.Hc.h ∧
          (f l).2 ∈ (diskB A.Hc.h).middle.points A.Hc.h := by
  obtain ⟨d,dx,dy,inside⟩ := apexDiskWidth_aux_window A.Hc.h m hm size
  let f : Point × Point → Point × Point := fun l ↦ (d+l.1,d+l.2)
  have inj : Injective f := by
    intro i j h
    exact Prod.ext (add_left_cancel (congrArg Prod.fst h)) (add_left_cancel (congrArg Prod.snd h))
  have onWall {u} (hu : u ∈ sites m) : d + u ∈ sites A.Hc.h := (inside u hu).1.1
  have link {l} (hl : l ∈ links m) : f l ∈ links A.Hc.h \ A.Hc.omitted := by
    refine ⟨⟨onWall hl.1,onWall hl.2.1,?_⟩,by simp [A.subwall.1]⟩
    change d + l.2 = ((d+l.1).1+1,(d+l.1).2) ∨
      (d + l.2 = ((d+l.1).1,(d+l.1).2+1) ∧ Odd ((d+l.1).1+(d+l.1).2))
    rcases hl.2.2 with h | ⟨h,ho⟩
    · rw [h]; exact .inl (Prod.ext (Nat.add_assoc _ _ _).symm rfl)
    rw [h]
    refine .inr ⟨Prod.ext rfl (Nat.add_assoc _ _ _).symm,?_⟩
    obtain ⟨i,hi⟩ := dx
    obtain ⟨j,hj⟩ := dy
    simp only [Prod.fst_add,Prod.snd_add,Nat.odd_iff] at ho ⊢
    omega
  let lift := fun r : (Point × Point) × ℕ ↦ (f r.1,r.2)
  have inj' : Injective lift := by
    intro i j e
    exact Prod.ext (inj (congrArg Prod.fst e)) (show (lift i).2 = (lift j).2 from congrArg Prod.snd e)
  let H : Wall A.G := {
    h := m
    order := hm
    omitted := ∅
    valid := Set.empty_subset _
    vertex := fun u ↦ A.Hc.vertex (d+u)
    distinct := fun _ hu _ hv eq ↦ add_left_cancel (A.Hc.distinct (onWall hu) (onWall hv) eq)
    length := A.Hc.length ∘ f
    atStep := A.Hc.atStep ∘ f
    edge := A.Hc.edge ∘ f
    positive := fun _ hl ↦ A.Hc.positive _ (link hl.1)
    start := fun _ hl ↦ A.Hc.start _ (link hl.1)
    finish := fun _ hl ↦ A.Hc.finish _ (link hl.1)
    fresh := by
      rintro l hl i hi hi' ⟨u,hu,eq⟩
      exact A.Hc.fresh _ (link hl.1) i hi hi' ⟨_,onWall hu,eq⟩
    privateVertices := fun x hx y hy eq ↦ inj'
      (A.Hc.privateVertices (x₁ := lift x) (x₂ := lift y)
        ⟨link hx.1.1,hx.2⟩ ⟨link hy.1.1,hy.2⟩ eq)
    privateEdges := fun x hx y hy eq ↦ inj'
      (A.Hc.privateEdges (x₁ := lift x) (x₂ := lift y)
        ⟨link hx.1.1,hx.2⟩ ⟨link hy.1.1,hy.2⟩ eq)
    incident := fun _ hl ↦ A.Hc.incident _ (link hl.1) }
  exact ⟨H,rfl,rfl,f,inj,fun l hl ↦ ⟨(link hl).1,fun _ he ↦ ⟨link hl,he.2⟩,
    inside _ hl.1,inside _ hl.2.1⟩⟩

-- Restrict a potential to the ends being used. Its readings can be chosen
-- supported on the coordinates touching their owners.
private theorem apexDiskWidth_aux_local (A : Central p b α) (U : Region)
    {D : Set A.R} (keep : touching A U ⊆ D)
    (a : A.Vtx → ZMod 2) (sub : support a ⊆ connectivityOfRegion_aux_owned A (U.points A.Hc.h)) :
    ∃ x ∈ A.checkV, support x ⊆ D ∧
      ∀ e : A.R, e ∈ touching A U → e.val ∈ A.Hc.edges → x e = PlaneWall.gradient A.G a e.val := by
  obtain ⟨x,hx⟩ := independenceAcrossAnnulus_aux_solve A a
  let T := touching A U
  refine ⟨T.indicator x,?_,Set.support_indicator_subset.trans keep,fun e he he' ↦
    (Set.indicator_of_mem he _).trans (hx.1 e he')⟩
  apply independenceAcrossAnnulus_aux_paste A _ a
  intro e
  by_cases he : e ∈ T
  · refine ⟨x,a,hx,fun f hf ↦ Set.indicator_of_mem ?_ _,Set.eqOn_refl _ _⟩
    change (A.loc f ∩ U.points A.Hc.h).Nonempty
    rw [hf]
    exact he
  refine ⟨0,0,independenceAcrossAnnulus_aux_zero A,?_,?_⟩
  · intro f hf
    exact Set.indicator_of_notMem (show f ∉ T by unfold T touching; rw [Set.mem_ofPred_eq,hf]; exact he) _
  intro v hv
  obtain ⟨u,hu,hv⟩ := Set.mem_iUnion₂.mp hv
  by_contra h
  obtain ⟨w,hw,hw'⟩ := Set.mem_iUnion₂.mp (sub (show v ∈ support a from h))
  exact he ⟨u,hu,(independenceAcrossAnnulus_aux_owns _ hv hw').symm ▸ hw⟩

private theorem apexDiskWidth_aux_slice (P : Pieces A) {D : Set A.R} :
    ∃ V : BinarySpace D, (∀ S, conn V S = conn (proj P.U D) S) ∧
      (∀ x ∈ V, ∃ y ∈ A.checkV, ∀ i : D, x i = y i.val) ∧
      ∀ x ∈ A.checkV, support x ⊆ D → read (ZMod 2) (Subtype.val : D → A.R) x ∈ V := by
  rcases P.polarity with pol|pol
  · refine ⟨proj A.checkV D,by simp [pol],?_,fun x hx _ ↦ ⟨x,hx,rfl⟩⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,fun _ ↦ rfl⟩
  refine ⟨sect A.checkV D,?_,?_,?_⟩
  · intro S
    rw [pol,conn_eq,conn_eq,← Shared.Binary.cutOrder_dual (proj (dual A.checkV) D),
      ← dual_eq,(dualProjectionRank (dual A.checkV) D).1,dual_eq,dual_eq,Shared.Binary.dual_dual]
  · intro x hx
    obtain ⟨y,hy,_,rfl⟩ := mem_sectionSpace.mp hx
    exact ⟨y,hy,fun _ ↦ rfl⟩
  intro x hx hs
  refine mem_sectionSpace.mpr ⟨x,hx,funext fun i ↦ ?_,rfl⟩
  exact by_contra fun ne ↦ i.property (hs ne)

private theorem apexDiskWidth_aux_minor (P : Pieces A) (U : Region)
    {D : Set A.R} (keep : touching A U ⊆ D)
    (H : Wall A.G) (full : H.omitted = ∅)
    (valid : ∀ e ∈ H.edges, e ∈ A.Hc.edges ∧ A.Hc.location e ⊆ U.points A.Hc.h) :
    ∃ f : ↥(links H.h) → D,
      (∀ l, (f l).val.val = H.edge l.val 0) ∧
      ∀ S : Set D, conn (cut (elementaryWall H.h)) (f ⁻¹' S) ≤ conn (proj P.U D) S := by
  let d := mixedBricks_aux_d H
  let j := mixedBricks_aux_f H
  have mem (i : Steps d) : j i ∈ H.edges :=
    Set.mem_iUnion₂.mpr ⟨_,i.1.property,mixedBricks_aux_valid H full i.1,i.2.val,
      i.2.isLt.trans_eq (mixedBricks_aux_length H full i.1),rfl⟩
  have wall (i : Steps d) := (valid _ (mem i)).1
  let a : Steps d → A.R := fun i ↦ ⟨j i,.inl (wall i)⟩
  have loc (i : Steps d) : A.loc (a i) ⊆ U.points A.Hc.h := by
    rintro u (h|⟨_,Q,hq,h,_⟩)
    · exact (valid _ (mem i)).2 h
    exact (hq.1.1 h (apexCentralSpaces_aux_sub A (wall i))).elim
  have touch (i : Steps d) : a i ∈ touching A U := by
    obtain ⟨v,hv⟩ := (independenceAcrossAnnulus_aux_sites A (a i)).1
    exact ⟨v,hv,loc i hv⟩
  let g : Steps d → D := fun i ↦ ⟨a i,keep (touch i)⟩
  have inj : Injective g := fun _ _ eq ↦ mixedBricks_aux_injective H full
    (congrArg (fun e : D ↦ e.val.val) eq)
  obtain ⟨V,cutEq,lift,rest⟩ := apexDiskWidth_aux_slice (D := D) P
  have eq : copies V g = copies (cut A.G) j := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,hz,h⟩ := lift y hy
      obtain ⟨b,hb⟩ := (independenceAcrossAnnulus_aux_mem A z).mp hz
      exact ⟨_,⟨b,rfl⟩,funext fun i ↦ ((h (g i)).trans (hb.1 _ (wall i))).symm⟩
    rintro ⟨_,⟨b,rfl⟩,rfl⟩
    let T := connectivityOfRegion_aux_owned A (U.points A.Hc.h)
    obtain ⟨z,hz,sub,agree⟩ := apexDiskWidth_aux_local A U keep (T.indicator b) Set.support_indicator_subset
    refine ⟨_,rest z hz sub,funext fun i ↦ ?_⟩
    change z (a i) = PlaneWall.gradient A.G b (j i)
    rw [agree _ (touch i) (wall i)]
    have same (t : Bool) : T.indicator b (A.G (j i) t) = b (A.G (j i) t) := by
      apply Set.indicator_of_mem
      obtain ⟨u,hu,ho⟩ := Set.mem_iUnion₂.mp (((apexLocality A (a i)).1 (wall i)).1 ⟨t,rfl⟩)
      exact Set.mem_iUnion₂.mpr ⟨u,loc i hu,ho⟩
    exact congrArg₂ (· - ·) (same true) (same false)
  refine ⟨fun l ↦ g ⟨l,0⟩,fun _ ↦ rfl,fun S ↦ ?_⟩
  have le := apexDiskWidth_aux_restrict V g inj S
  unfold j at eq
  rw [eq,mixedBricks_aux_paths H full,cutEq] at le
  exact (apexDiskWidth_aux_contract d (g ⁻¹' S)).trans le

private theorem apexDiskWidth_aux_transfer {Y : Set (Set A.R)} (hy : Y ⊆ P.family)
    (S : Set Y) :
    conn (proj P.U (⋃₀ Y)) (Subtype.val ⁻¹' (⋃₀ (Subtype.val '' S))) =
      conn (proj P.bar (P.exposed Y)) (apexDiskWidth_aux_tag P Y ⁻¹' S) := by
  let B := Subtype.val '' S
  have sub : B ⊆ Y := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have eq := ((apexRankTransfer P).2 B (sub.trans hy) (Y \ B) (Set.sdiff_subset.trans hy)
    Set.disjoint_sdiff_right).2.2
  rw [Set.union_sdiff_cancel sub] at eq
  have tag : apexDiskWidth_aux_tag P Y ⁻¹' S =
      (Subtype.val : P.exposed Y → P.J) ⁻¹' P.exposed B := by
    ext e
    change apexDiskWidth_aux_tag P Y e ∈ S ↔ P.piece e.val ∈ B
    exact ⟨fun h ↦ ⟨_,h,rfl⟩,by
      rintro ⟨T,hT,ht⟩
      exact (show T = apexDiskWidth_aux_tag P Y e from Subtype.ext ht) ▸ hT⟩
  rw [tag]
  exact eq

private theorem apexDiskWidth_aux_bound {Y : Set (Set A.R)} (hy : Y ⊆ P.family)
    (H : Wall A.G) (full : H.omitted = ∅)
    (f : Point × Point → Point × Point) (inj : Injective f)
    (onWall : ∀ l ∈ links H.h, f l ∈ links A.Hc.h ∧ H.path l ⊆ A.Hc.path (f l))
    (g : ↥(links H.h) → ↥(⋃₀ Y)) (first : ∀ l, (g l).val.val = H.edge l.val 0)
    (bound : ∀ S, conn (cut (elementaryWall H.h)) (g ⁻¹' S) ≤ conn (proj P.U (⋃₀ Y)) S) :
    branchWidth (cut (elementaryWall H.h)) ≤ max (4 * branchWidth (proj P.bar (P.exposed Y))) (6*130^2) := by
  have choosePiece (l) : ∃ T : Y, (g l).val ∈ T.val := by
    obtain ⟨T,hT,h⟩ := (g l).property
    exact ⟨⟨T,hT⟩,h⟩
  choose part hp using choosePiece
  refine apexDiskWidth_aux_tree _ _ (apexDiskWidth_aux_tag P Y) part
    (apexDiskWidth_aux_onto P hy) (apexDiskWidth_aux_triangle P hy) _ ?_ ?_
  · intro T
    have inside {l} (hl : l ∈ part ⁻¹' {T}) : (g l).val ∈ T.val :=
      (show part l = T from hl) ▸ hp l
    rcases show T.val ∈ PiecesOf P.U P.groups from hy T.property with
      ⟨B,hB,sub,_⟩|⟨e,_,eq⟩
    · refine le_trans ?_ (P.small B hB).2.2
      refine Set.ncard_le_ncard_of_injOn (fun l ↦ f l.val) ?_
        ((inj.comp Subtype.val_injective).injOn)
      intro l hl
      have h := mixedBricks_aux_valid H full l
      refine ⟨(onWall _ l.property).1,_,(onWall _ l.property).2 ?_,(g l).val,sub (inside hl),rfl⟩
      exact ⟨h,0,H.positive _ h,(first l).symm⟩
    have small : (part ⁻¹' {T}).Subsingleton := by
      intro i hi j hj
      have eq' : (g i).val = (g j).val :=
        (show (g i).val = e from eq.subset (inside hi)).trans
          (show (g j).val = e from eq.subset (inside hj)).symm
      have edge := (first i).symm.trans ((congrArg Subtype.val eq').trans (first j))
      exact Subtype.ext (congrArg Prod.fst (H.privateEdges (x₁ := (i.val,0)) (x₂ := (j.val,0))
        ⟨mixedBricks_aux_valid H full _,H.positive _ (mixedBricks_aux_valid H full i)⟩
        ⟨mixedBricks_aux_valid H full _,H.positive _ (mixedBricks_aux_valid H full j)⟩ edge))
    exact (Set.ncard_le_one_iff_subsingleton.mpr small).trans (by decide)
  intro S
  rw [← apexDiskWidth_aux_transfer P hy S]
  have eq : part ⁻¹' S = g ⁻¹' (Subtype.val ⁻¹' (⋃₀ (Subtype.val '' S))) := by
    ext l
    refine ⟨fun h ↦ ⟨_,⟨part l,h,rfl⟩,hp l⟩,?_⟩
    rintro ⟨_,⟨T,ht,rfl⟩,he⟩
    have same : T = part l := Subtype.ext (apexRankTransfer_aux_unique P (hy T.property)
      (hy (part l).property) he (hp l))
    exact (show part l ∈ S from same ▸ ht)
  rw [eq]
  exact bound _

private theorem apexDiskWidth_aux_estimate {p' : ℕ} (S : Supports P p')
    (m : ℕ) (hm : 2 ≤ m) (size : 2000*m ≤ A.Hc.h) :
    m - 1 ≤ 32 * max (4 * P.diskWidth) (6 * 130^2) := by
  let B := diskB A.Hc.h
  let Y := P.regionPieces B
  have hy : Y ⊆ P.family := fun _ h ↦ h.1
  have retain : touching A B ⊆ P.regionLabels B := by
    intro e he
    obtain ⟨Y,hy,hey⟩ := apexRankTransfer_aux_cover P e
    exact ⟨Y,⟨hy,e,hey,he⟩,hey⟩
  obtain ⟨C,hc,sub⟩ := (connectivityOfRegion p b α).1 A B (S.fit B (Set.mem_insert _ _)).2
    _ retain _ P.polarity
  have keep : touching A B.middle ⊆ ⋃₀ Y := by
    intro e he
    obtain ⟨T,ht,het⟩ := apexRankTransfer_aux_cover P e
    exact ⟨T,⟨ht,C,hc,sub,e,het,sub he⟩,het⟩
  obtain ⟨H,order,full,f,inj,onWall⟩ := apexDiskWidth_aux_subwall A m hm size
  have valid : ∀ e ∈ H.edges, e ∈ A.Hc.edges ∧ A.Hc.location e ⊆ B.middle.points A.Hc.h := by
    intro e he
    obtain ⟨l,hl,hp⟩ := Set.mem_iUnion₂.mp he
    obtain ⟨hl',sub,lo,hi⟩ := onWall l hl
    have wall : e ∈ A.Hc.edges := Set.mem_iUnion₂.mpr ⟨_,hl',sub hp⟩
    let i : A.R := ⟨e,.inl wall⟩
    refine ⟨wall,fun u hu ↦ ?_⟩
    have pair : u ∈ A.loc i := .inl hu
    rw [independenceAcrossAnnulus_aux_link A (sub hp)] at pair
    rcases pair with rfl | h
    · exact lo
    exact (show u = (f l).2 from h).symm ▸ hi
  obtain ⟨g,first,le⟩ := apexDiskWidth_aux_minor P B.middle keep H full valid
  have upper := apexDiskWidth_aux_bound P hy H full f inj
    (fun l hl ↦ ⟨(onWall l hl).1,(onWall l hl).2.1⟩) g first le
  have cycles : ∀ y : A.E → ZMod 2, y ≠ 0 → support y ⊆ H.edges →
      (y ∈ dual (cut A.G) ↔ odd A.G y = 0) := by
    intro y _ _
    rw [dual_eq,Shared.Binary.mem_dual]
    constructor
    · intro h
      apply dotProduct_eq_zero
      intro a
      rw [dotProduct_comm,← apexCentralSpaces_aux_odd]
      exact h _ ⟨a,rfl⟩
    rintro h _ ⟨a,rfl⟩
    rw [apexCentralSpaces_aux_odd,h,dotProduct_zero]
  have lower := (mixedBricks H full _ cycles ∅ _ le_rfl).2.2.1
  rw [← order]
  exact lower.trans (Nat.mul_le_mul_left _ upper)

end

/-- Theorem 8.14, Claim 8 (Branch-width of the disk support). Under the
standing assumptions through Step 11 along the current subsequence, as the
central wall orders tend to infinity so do the branch-widths of the cut
spaces of Γ_B, the projections of V̄₀ to J(B). -/
theorem apexDiskWidth {p b α p' : ℕ} (A : ℕ → Central p b α) (P : ∀ i, Pieces (A i))
    (S : ∀ i, Supports (P i) p')
    (polarity : (∀ i, (P i).U = (A i).checkV) ∨ (∀ i, (P i).U = dual (A i).checkV))
    (grow : Filter.Tendsto (fun i ↦ (A i).Hc.h) Filter.atTop Filter.atTop) :
    (∀ i, cutOn (S i).Γ ((P i).supportEdges (diskB (A i).Hc.h)) =
      proj (P i).bar ((P i).supportEdges (diskB (A i).Hc.h))) ∧
    Filter.Tendsto (fun i ↦ (P i).diskWidth) Filter.atTop Filter.atTop := by
  constructor
  · intro i
    rw [(S i).represents,apexRegionSupports_aux_cut]
  rw [Filter.tendsto_atTop]
  intro k
  let m := 32 * max (4*k) (6*130^2) + 2
  filter_upwards [grow.eventually (Filter.eventually_ge_atTop (2000*m))] with i large
  have bound := apexDiskWidth_aux_estimate (P i) (S i) m (by unfold m; omega) large
  unfold m at bound
  omega

end GroupOptimization.DeltaModularIP
end
