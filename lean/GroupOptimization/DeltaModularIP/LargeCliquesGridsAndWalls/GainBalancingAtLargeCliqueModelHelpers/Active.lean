import GroupOptimization.DeltaModularIP.GraphicFramesAndWalls
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.GainBalancingAtLargeCliqueModelHelpers.Choices
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.SpanningCliques
import GroupOptimization.DeltaModularIP.Shared.Readout.Outer
import GroupOptimization.DeltaModularIP.Shared.Signed.Shared

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Shared.Terminal

variable {E Θ W : Type} [Fintype E] [Fintype Θ] [AddCommGroup W] [Module 𝔽₂ W]

open Shared.Block
open Shared.Signed

section

open GraphicFrames

variable (F : Frame E Θ) (c : F.C)

private def gainBalancingAtLargeCliqueModel_aux_word (S : Finset E) : Cell F.F c → 𝔽₂ :=
  fun e ↦ if e.val ∈ S then 1 else 0

private theorem gainBalancingAtLargeCliqueModel_aux_sumWord (f : E → W) {S : Finset E} (cell : ∀ e ∈ S, F.F.cell e = c) :
    columnSum (fun e : Cell F.F c ↦ f e.val) (gainBalancingAtLargeCliqueModel_aux_word F c S) = ∑ e ∈ S, f e := by
  simp only [columnSum,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply,gainBalancingAtLargeCliqueModel_aux_word,ite_smul,one_smul,zero_smul,← Finset.sum_filter]
  apply Finset.sum_bij (fun i _ ↦ i.val)
  · exact fun i h ↦ (Finset.mem_filter.mp h).2
  · exact fun _ _ _ _ h ↦ Subtype.ext h
  · intro i hi
    exact ⟨⟨i,cell i hi⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  exact fun _ _ ↦ rfl

private theorem gainBalancingAtLargeCliqueModel_aux_dep {S : Finset E} (cell : ∀ e ∈ S, F.F.cell e = c) :
    gainBalancingAtLargeCliqueModel_aux_word F c S ∈ privateDependencies F.F c ↔ (∑ e ∈ S, F.priv e) = 0 := by
  rw [privateDependencies,LinearMap.mem_ker,gainBalancingAtLargeCliqueModel_aux_sumWord F c (fun e ↦ (F.F.column e).2 c) cell]
  constructor
  · intro h
    funext j
    rw [Finset.sum_apply]
    by_cases eq : j = c
    · subst j; exact h
    exact Finset.sum_eq_zero fun e he ↦ F.F.privatePart _ _ (by rw [cell e he]; exact Ne.symm eq)
  exact fun h ↦ by simpa only [Finset.sum_apply,Pi.zero_apply,Frame.priv] using congrFun h c

private theorem gainBalancingAtLargeCliqueModel_aux_trace {S : Finset E} (cell : ∀ e ∈ S, F.F.cell e = c) :
    reading F.F c (gainBalancingAtLargeCliqueModel_aux_word F c S) = (∑ e ∈ S, F.F.column e).1 := by
  rw [Prod.fst_sum]
  exact gainBalancingAtLargeCliqueModel_aux_sumWord F c (fun e ↦ (F.F.column e).1) cell

private theorem gainBalancingAtLargeCliqueModel_aux_subsetWord (x : Cell F.F c → 𝔽₂) :
    ∃ S : Finset E, (∀ e ∈ S, F.F.cell e = c) ∧ gainBalancingAtLargeCliqueModel_aux_word F c S = x := by
  refine ⟨(support x).toFinset.image Subtype.val,?_,?_⟩
  · intro e he
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp he
    exact v.property
  funext e
  have h : e.val ∈ (support x).toFinset.image Subtype.val ↔ x e ≠ 0 := by
    simp only [Finset.mem_image,Set.mem_toFinset]
    exact ⟨fun ⟨i,hi,h⟩ ↦ (show i = e from Subtype.ext h) ▸ hi,fun h ↦ ⟨_,h,rfl⟩⟩
  simp only [gainBalancingAtLargeCliqueModel_aux_word,h]
  exact (by decide : ∀ a : 𝔽₂, (if a ≠ 0 then (1 : 𝔽₂) else 0) = a) _

private theorem gainBalancingAtLargeCliqueModel_aux_nosplit (connected : F.Connected) :
    NoSplitting (privateDependencies F.F c) := by
  intro S ne split
  apply Set.eq_univ_of_forall
  intro y
  by_contra miss
  obtain ⟨x,hx⟩ := ne
  let A := Subtype.val '' S
  have insideA (v : Cell F.F c) : v.val ∈ A ↔ v ∈ S :=
    ⟨fun ⟨i,hi,h⟩ ↦ (show i = v from Subtype.ext h) ▸ hi,fun h ↦ ⟨_,h,rfl⟩⟩
  obtain ⟨T,⟨cell,dep⟩,bad⟩ := connected c A ⟨x,⟨x,hx,rfl⟩,x.property⟩
    ⟨y,fun h ↦ miss ((insideA _).mp h),y.property⟩
  have inside (e) (h : e ∈ T.filter (· ∈ A)) := cell e (Finset.mem_filter.mp h).1
  apply bad
  apply (gainBalancingAtLargeCliqueModel_aux_dep F c inside).mp
  have eq : gainBalancingAtLargeCliqueModel_aux_word F c (T.filter (· ∈ A)) = S.indicator (gainBalancingAtLargeCliqueModel_aux_word F c T) := by
    funext v
    have iff : v.val ∈ A ↔ v ∈ S := insideA _
    by_cases hv : v ∈ S <;> simp [gainBalancingAtLargeCliqueModel_aux_word,iff,hv]
  rw [eq]
  exact split _ ((gainBalancingAtLargeCliqueModel_aux_dep F c cell).mpr dep)

private theorem gainBalancingAtLargeCliqueModel_aux_elementary {S : Finset E} (h : ElementaryDependency F.F.cell F.priv c S) :
    Elementary (privateDependencies F.F c) (gainBalancingAtLargeCliqueModel_aux_word F c S) := by
  obtain ⟨⟨cell,dep⟩,ne,least⟩ := h
  refine ⟨(gainBalancingAtLargeCliqueModel_aux_dep F c cell).mpr dep,?_,?_⟩
  · obtain ⟨e,h⟩ := ne
    exact fun z ↦ one_ne_zero (α := 𝔽₂) (by simpa [gainBalancingAtLargeCliqueModel_aux_word,h] using congrFun z ⟨e,cell e h⟩)
  intro y hy nz sub
  obtain ⟨T,inside,rfl⟩ := gainBalancingAtLargeCliqueModel_aux_subsetWord F c y
  have small : T ⊆ S := by
    intro e he
    have h : (⟨e,inside e he⟩ : Cell F.F c) ∈ support (gainBalancingAtLargeCliqueModel_aux_word F c T) := by simp [Function.support,gainBalancingAtLargeCliqueModel_aux_word,he]
    simpa [Function.support,gainBalancingAtLargeCliqueModel_aux_word] using sub h
  have nt : T.Nonempty := by
    by_contra! empty
    exact nz (by simp [empty,gainBalancingAtLargeCliqueModel_aux_word,funext_iff])
  by_cases eq : T = S
  · rw [eq]
  exact (least T (lt_of_le_of_ne small eq) nt
    ⟨inside,(gainBalancingAtLargeCliqueModel_aux_dep F c inside).mp hy⟩).elim

theorem gainBalancingAtLargeCliqueModel_aux_even {z : Θ → 𝔽₂} {T : Set Θ} :
    z ∈ evenOn T ↔ support z ⊆ T ∧ Even (support z).ncard := by
  rw [evenOn, Submodule.mem_inf, Cliques.ev, evenSpace, LinearMap.mem_ker, LinearMap.mem_ker]
  simp only [LinearMap.sum_apply,LinearMap.proj_apply,Pair.sum_eq_support_card,
    Nat.card_coe_set_eq,ZMod.natCast_eq_zero_iff_even]
  rw [and_comm]
  refine and_congr_left fun _ ↦ ⟨?_,?_⟩
  · intro h i hi
    by_contra no
    exact hi (congrFun h ⟨i,no⟩)
  intro sub
  exact funext fun i ↦ by_contra fun ne ↦ i.property (sub (show i.val ∈ support z from ne))

private theorem gainBalancingAtLargeCliqueModel_aux_readings (connected : F.Connected) :
    (privateDependencies F.F c).map (reading F.F c) = evenOn (F.T c) ∧
    ∀ u ∈ F.T c, ∀ v ∈ F.T c, u ≠ v → ∃ x,
      Elementary (privateDependencies F.F c) x ∧ reading F.F c x = Cliques.pair u v := by
  let A := privateDependencies F.F c
  let f := reading F.F c
  have same : Clique.contacts A f = F.T c := by
    ext v
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,nz⟩
      obtain ⟨S,cell,rfl⟩ := gainBalancingAtLargeCliqueModel_aux_subsetWord F c x
      refine ⟨S,⟨cell,(gainBalancingAtLargeCliqueModel_aux_dep F c cell).mp hx⟩,?_⟩
      rwa [← Prod.fst_sum,← gainBalancingAtLargeCliqueModel_aux_trace F c cell]
    rintro ⟨S,⟨cell,dep⟩,nz⟩
    refine ⟨_,⟨_,(gainBalancingAtLargeCliqueModel_aux_dep F c cell).mpr dep,rfl⟩,?_⟩
    change reading _ _ _ v ≠ 0
    rwa [gainBalancingAtLargeCliqueModel_aux_trace F c cell,Prod.fst_sum]
  have even (x) (_ : x ∈ A) : ∑ i, f x i = 0 := by
    simp only [f,reading,columnSum,LinearMap.sum_apply,LinearMap.smulRight_apply,
      LinearMap.proj_apply,Finset.sum_apply,Pi.smul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun e _ ↦ by rw [← Finset.smul_sum,F.F.even,smul_zero]
  obtain ⟨e,he⟩ := F.F.onto c
  have comp : Clique.Component A Set.univ :=
    ⟨⟨⟨e,he⟩,Set.mem_univ _⟩,fun z hz ↦ by simpa using hz,
      fun R _ ne h ↦ gainBalancingAtLargeCliqueModel_aux_nosplit F c connected R ne h⟩
  have full : Block.center A (Set.univ)ᶜ = A := by
    ext z
    rw [Clique.Section.mem]
    simp
  have pairs := Clique.contactPairs A _ comp f
  dsimp only at pairs
  rw [full,same] at pairs
  have hit := (pairs even (gainBalancingAtLargeCliqueModel_aux_small F c)).2.2
  refine ⟨le_antisymm ?_ ?_,hit⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [gainBalancingAtLargeCliqueModel_aux_even]
    refine ⟨fun i nz ↦ same ▸ (show i ∈ Clique.contacts A f from ⟨_,⟨_,hx,rfl⟩,nz⟩),?_⟩
    have h := even x hx
    rwa [Pair.sum_eq_support_card,Nat.card_coe_set_eq,ZMod.natCast_eq_zero_iff_even] at h
  intro z hz
  by_cases zero : z = 0
  · rw [zero]; exact Submodule.zero_mem _
  obtain ⟨sub,k,eq⟩ := gainBalancingAtLargeCliqueModel_aux_even.mp hz
  have small := (Set.ncard_le_ncard sub).trans (gainBalancingAtLargeCliqueModel_aux_small F c)
  have pos : 0 < (support z).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (Function.ne_iff.mp zero)
  obtain ⟨u,v,diff,uv⟩ := Set.ncard_eq_two.mp (show (support z).ncard = 2 by omega)
  rw [uv] at sub
  obtain ⟨x,hx,read⟩ := hit u (sub (.inl rfl)) v (sub (.inr rfl)) diff
  exact ⟨x,hx.1,read.trans (Relations.bits_equal ((Relations.support_pair diff).trans uv.symm))⟩

theorem gainBalancingAtLargeCliqueModel_aux_factor {X Y Z : Type} [AddCommGroup X] [Module 𝔽₂ X]
    [AddCommGroup Y] [Module 𝔽₂ Y] [AddCommGroup Z] [Module 𝔽₂ Z]
    (A : Submodule 𝔽₂ X) (f : X →ₗ[𝔽₂] Y) (g : X →ₗ[𝔽₂] Z)
    (kill : ∀ x ∈ A, f x = 0 → g x = 0) : ∃ h : Y →ₗ[𝔽₂] Z, ∀ x ∈ A, h (f x) = g x := by
  let r := f.comp A.subtype
  obtain ⟨p,hp⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q,hq⟩ := p.exists_extend
  refine ⟨g.comp (A.subtype.comp q),?_⟩
  intro x hx
  have comp : f (q (f x)) = f x := by
    let a : A := ⟨x,hx⟩
    change r (q (r a)) = r a
    rw [show q (r a) = p (r.rangeRestrict a) from DFunLike.congr_fun hq (r.rangeRestrict a)]
    exact congrArg Subtype.val (DFunLike.congr_fun hp (r.rangeRestrict a))
  have zero := kill _ (A.sub_mem (q (f x)).property hx) (by rw [map_sub,comp,sub_self])
  rw [map_sub,sub_eq_zero] at zero
  exact zero

variable {G : Type} [AddCommGroup G] [Module 𝔽₂ G] (η : E → G)

private abbrev gainBalancingAtLargeCliqueModel_aux_space (P : Set (Cell F.F c)) :=
  Block.center (privateDependencies F.F c) Pᶜ

/-- A section of the reading map supported on one elementary word or
one plane. Each nonzero leaf coordinate is recorded at a position of
the section. -/
private structure gainBalancingAtLargeCliqueModel_aux_Pick (F : Frame E Θ) (η : E → G) (c : F.C) where
  pool : Set (Cell F.F c)
  full : ∀ u ∈ F.T c, ∀ v ∈ F.T c, u ≠ v → ∃ x ∈ gainBalancingAtLargeCliqueModel_aux_space F c pool,
    reading F.F c x = Cliques.pair u v
  keep : ∀ u ∈ F.T c, ∃ i ∈ pool, ∀ x ∈ gainBalancingAtLargeCliqueModel_aux_space F c pool, x i = reading F.F c x u
  gain : (Θ → 𝔽₂) →ₗ[𝔽₂] G
  value : ∀ x ∈ gainBalancingAtLargeCliqueModel_aux_space F c pool, gain (reading F.F c x) =
    columnSum (fun e : Cell F.F c ↦ η e.val) x

private theorem gainBalancingAtLargeCliqueModel_aux_makePick (P : Set (Cell F.F c))
    (full : ∀ u ∈ F.T c, ∀ v ∈ F.T c, u ≠ v → ∃ x ∈ gainBalancingAtLargeCliqueModel_aux_space F c P,
      reading F.F c x = Cliques.pair u v)
    (keep : ∀ u ∈ F.T c, ∃ i ∈ P, ∀ x ∈ gainBalancingAtLargeCliqueModel_aux_space F c P, x i = reading F.F c x u)
    (inj : ∀ x ∈ gainBalancingAtLargeCliqueModel_aux_space F c P, reading F.F c x = 0 → x = 0)
    {z} (hz : z ∈ gainBalancingAtLargeCliqueModel_aux_space F c P) :
    ∃ w : gainBalancingAtLargeCliqueModel_aux_Pick F η c, w.gain (reading F.F c z) = columnSum (fun e : Cell F.F c ↦ η e.val) z := by
  obtain ⟨g,agree⟩ := gainBalancingAtLargeCliqueModel_aux_factor (gainBalancingAtLargeCliqueModel_aux_space F c P) (reading F.F c)
    (columnSum (fun e : Cell F.F c ↦ η e.val)) (fun x hx h ↦ by rw [inj x hx h,map_zero])
  exact ⟨⟨P,full,keep,g,agree⟩,agree z hz⟩

private theorem gainBalancingAtLargeCliqueModel_aux_type {I : Type} (x y : I → 𝔽₂) {a b d : I} (h : ThreeTypes x y a b d)
    (u v : 𝔽₂) (nz : u ≠ 0 ∨ v ≠ 0) :
    ∃ i ∈ support x ∪ support y, x i = u ∧ y i = v := by
  obtain ⟨ha,hb,hd⟩ := h
  have aux : ∃ i, (x i,y i) = (u,v) := by
    have bit : ∀ t : 𝔽₂, t = 0 ∨ t = 1 := by decide
    rcases bit u with rfl|rfl <;> rcases bit v with rfl|rfl
    · simp at nz
    · exact ⟨b,hb⟩
    · exact ⟨a,ha⟩
    exact ⟨d,hd⟩
  obtain ⟨i,hi⟩ := aux
  obtain ⟨ex,ey⟩ := Prod.mk.inj hi
  exact ⟨i,nz.imp (fun h z ↦ h (ex.symm.trans z)) (fun h z ↦ h (ey.symm.trans z)),ex,ey⟩

omit [Fintype Θ] in
theorem gainBalancingAtLargeCliqueModel_aux_pairLeaf {u v : Θ} (ne : u ≠ v) : Cliques.pair u v u ≠ 0 := by
  simp [Cliques.pair,ne]

private theorem gainBalancingAtLargeCliqueModel_aux_pick [Fintype G] (connected : F.Connected)
    (x : Cell F.F c → 𝔽₂) (hx : Elementary (privateDependencies F.F c) x)
    (size : (support (reading F.F c x)).ncard = 2) :
    ∃ w : gainBalancingAtLargeCliqueModel_aux_Pick F η c, w.gain (reading F.F c x) = columnSum (fun e : Cell F.F c ↦ η e.val) x := by
  let f := reading F.F c
  have image := (gainBalancingAtLargeCliqueModel_aux_readings F c connected).1
  have inside : f x ∈ evenOn (F.T c) := image ▸ Submodule.mem_map_of_mem hx.1
  have sub := (gainBalancingAtLargeCliqueModel_aux_even.mp inside).1
  have le := gainBalancingAtLargeCliqueModel_aux_small F c
  change (support (f x)).ncard = 2 at size
  by_cases star : (F.T c).ncard = 3
  case neg =>
    have same := Set.eq_of_subset_of_ncard_le sub (by omega)
    have only (z) (hz : z ∈ gainBalancingAtLargeCliqueModel_aux_space F c (support x)) : z = 0 ∨ z = x := by
      by_cases zero : z = 0
      · exact .inl zero
      obtain ⟨mem,small⟩ := Clique.Section.mem.mp hz
      exact .inr (Relations.bits_equal (Set.Subset.antisymm small (hx.2.2 _ mem zero small)))
    refine gainBalancingAtLargeCliqueModel_aux_makePick F c η (support x) ?_ ?_ ?_ (Clique.Section.mem.mpr ⟨hx.1,Set.Subset.rfl⟩)
    · intro u hu v hv ne
      have eq : ({u,v} : Set Θ) = F.T c := Set.eq_of_subset_of_ncard_le
        (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)) (by rw [Set.ncard_pair ne]; omega)
      refine ⟨x,Clique.Section.mem.mpr ⟨hx.1,Set.Subset.rfl⟩,?_⟩
      exact Relations.bits_equal (same.trans (eq.symm.trans (Relations.support_pair ne).symm))
    · intro u hu
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.2.1
      refine ⟨i,hi,?_⟩
      intro z hz
      rcases only z hz with rfl|h
      · simp
      subst z
      have live : u ∈ support (f x) := same.symm ▸ hu
      exact (Relations.nz_one hi).trans (Relations.nz_one live).symm
    intro z hz eq
    rcases only z hz with rfl|h
    · rfl
    subst z
    exact False.elim (by change f x = 0 at eq; simp [eq] at size)
  obtain ⟨y,hy,_,plane,_,pairs,⟨a,b,d,types⟩,_⟩ :=
    starPlanes F.F F.small η c (F.T c) star (gainBalancingAtLargeCliqueModel_aux_nosplit F c connected) image x hx size
  let P := support x ∪ support y
  have only (z) (hz : z ∈ gainBalancingAtLargeCliqueModel_aux_space F c P) : z = 0 ∨ z = x ∨ z = y ∨ z = x+y := by
    by_cases zero : z = 0
    · exact .inl zero
    obtain ⟨mem,small⟩ := Clique.Section.mem.mp hz
    right
    change z ∈ ({x,y,x+y} : Set (Cell F.F c → 𝔽₂))
    rw [← plane]
    exact ⟨mem,zero,small⟩
  have xm : x ∈ gainBalancingAtLargeCliqueModel_aux_space F c P := Clique.Section.mem.mpr ⟨hx.1,Set.subset_union_left⟩
  have ym : y ∈ gainBalancingAtLargeCliqueModel_aux_space F c P := Clique.Section.mem.mpr ⟨hy,Set.subset_union_right⟩
  have pair (u) (hu : u ∈ F.T c) (v) (hv : v ∈ F.T c) (ne : u ≠ v) :
      ∃ z ∈ gainBalancingAtLargeCliqueModel_aux_space F c P, reading F.F c z = Cliques.pair u v := by
    have hit : Relations.pair u v ∈ reading F.F c '' {x,y,x+y} := by
      rw [pairs]
      change support (Relations.pair u v) ⊆ F.T c ∧ (support (Relations.pair u v)).ncard = 2
      rw [Relations.support_pair ne,Set.ncard_pair ne]
      exact ⟨Set.insert_subset hu (Set.singleton_subset_iff.mpr hv),rfl⟩
    obtain ⟨z,hz,eq⟩ := hit
    refine ⟨z,?_,eq⟩
    rcases hz with rfl|rfl|rfl
    · exact xm
    · exact ym
    exact Submodule.add_mem _ xm ym
  refine gainBalancingAtLargeCliqueModel_aux_makePick F c η P pair ?_ ?_ xm
  · intro u hu
    obtain ⟨v,hv,hv'⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard
      (show ({u} : Set Θ).ncard < (F.T c).ncard by simp [star])
    have ne : u ≠ v := Ne.symm (show v ≠ u from hv')
    have live : f x u ≠ 0 ∨ f y u ≠ 0 := by
      by_contra! bad
      obtain ⟨z,hz,eq⟩ := pair u hu v hv ne
      have nz : f z u ≠ 0 := eq.symm ▸ gainBalancingAtLargeCliqueModel_aux_pairLeaf ne
      rcases only z hz with rfl|rfl|rfl|rfl <;> simp [bad.1,bad.2] at nz
    obtain ⟨i,hi,e,h⟩ := gainBalancingAtLargeCliqueModel_aux_type x y types _ _ live
    refine ⟨i,hi,?_⟩
    intro z hz
    change z i = f z u
    rcases only z hz with rfl|rfl|rfl|rfl <;> simp [e,h]
  intro z hz eq
  rcases only z hz with h|h
  · exact h
  have live : reading F.F c z ∈ reading F.F c '' {x,y,x+y} := ⟨z,h,rfl⟩
  rw [pairs,eq] at live
  have wrong := live.2
  simp at wrong

private abbrev gainBalancingAtLargeCliqueModel_aux_Active (F : Frame E Θ) := {i : F.C // (F.T i).Nonempty}

private theorem gainBalancingAtLargeCliqueModel_aux_start [Fintype G] (connected : F.Connected) (i : gainBalancingAtLargeCliqueModel_aux_Active F) :
    Nonempty (gainBalancingAtLargeCliqueModel_aux_Pick F η i.val) := by
  obtain ⟨u,hu⟩ := i.property
  obtain ⟨S,⟨cell,dep⟩,live⟩ := hu
  have h := (gainBalancingAtLargeCliqueModel_aux_dep F i.val cell).mpr dep
  have read := (gainBalancingAtLargeCliqueModel_aux_readings F i.val connected).1
  have inside := (gainBalancingAtLargeCliqueModel_aux_even.mp (read.le (Submodule.mem_map_of_mem h)))
  rw [gainBalancingAtLargeCliqueModel_aux_trace F i.val cell,Prod.fst_sum] at inside
  have pos := Set.ncard_pos (Set.toFinite _) |>.mpr
    (show (support (∑ e ∈ S, (F.F.column e).1)).Nonempty from ⟨u,live⟩)
  have two : (support (∑ e ∈ S, (F.F.column e).1)).ncard = 2 := by
    have small := (Set.ncard_le_ncard inside.1).trans (gainBalancingAtLargeCliqueModel_aux_small F i.val)
    obtain ⟨a,eq⟩ := inside.2
    omega
  obtain ⟨v,w,ne,vw⟩ := Set.ncard_eq_two.mp two
  have sub := vw ▸ inside.1
  obtain ⟨x,hx,eq⟩ := (gainBalancingAtLargeCliqueModel_aux_readings F i.val connected).2 v (sub (.inl rfl)) w (sub (.inr rfl)) ne
  obtain ⟨p,_⟩ := gainBalancingAtLargeCliqueModel_aux_pick F i.val η connected x hx (by
    rw [eq]
    change (support (Relations.pair v w)).ncard = 2
    rw [Relations.support_pair ne,Set.ncard_pair ne])
  exact ⟨p⟩

private def gainBalancingAtLargeCliqueModel_aux_src (F : Frame E Θ) (i : gainBalancingAtLargeCliqueModel_aux_Active F) : Nodes F.T :=
  if h : (F.T i.val).ncard = 3 then .inr ⟨i.val,h⟩ else .inl i.property.choose

private abbrev gainBalancingAtLargeCliqueModel_aux_Arm (F : Frame E Θ) :=
  {e : gainBalancingAtLargeCliqueModel_aux_Active F × Θ // e.2 ∈ F.T e.1.val ∧ gainBalancingAtLargeCliqueModel_aux_src F e.1 ≠ .inl e.2}

private def gainBalancingAtLargeCliqueModel_aux_arms [Fintype G] (connected : F.Connected) :
    gainBalancingAtLargeCliqueModel_aux_Choices G (Nodes F.T) (gainBalancingAtLargeCliqueModel_aux_Arm F) (fun i : gainBalancingAtLargeCliqueModel_aux_Active F ↦ gainBalancingAtLargeCliqueModel_aux_Pick F η i.val) where
  cell e := e.val.1
  source := gainBalancingAtLargeCliqueModel_aux_src F
  target e := .inl e.val.2
  different e := e.property.2
  gain e p := p.gain (if (F.T e.val.1.val).ncard = 3 then Pi.single e.val.2 1
    else Cliques.pair e.val.1.property.choose e.val.2)
  start i := Classical.choice (gainBalancingAtLargeCliqueModel_aux_start F η connected i)

omit [Fintype E] in
private theorem gainBalancingAtLargeCliqueModel_aux_armAdj (e : gainBalancingAtLargeCliqueModel_aux_Arm F) : F.adjacency.Adj (gainBalancingAtLargeCliqueModel_aux_src F e.val.1) (.inl e.val.2) := by
  obtain ⟨⟨i,u⟩,hu,ne⟩ := e
  change gainBalancingAtLargeCliqueModel_aux_src F i ≠ .inl u at ne
  by_cases star : (F.T i.val).ncard = 3
  · simp only [gainBalancingAtLargeCliqueModel_aux_src,dite_eq_left star] at ne ⊢
    exact ⟨ne,.inl hu⟩
  simp only [gainBalancingAtLargeCliqueModel_aux_src,dite_eq_right star] at ne ⊢
  have diff : i.property.choose ≠ u := fun eq ↦ ne (congrArg Sum.inl eq)
  have sub : ({i.property.choose,u} : Set Θ) ⊆ F.T i.val :=
    Set.insert_subset i.property.choose_spec (Set.singleton_subset_iff.mpr hu)
  have small := gainBalancingAtLargeCliqueModel_aux_small F i.val
  exact ⟨ne,.inl ⟨i.val,(Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_pair diff]; omega)).symm⟩⟩

private theorem gainBalancingAtLargeCliqueModel_aux_graph [Fintype G] (connected : F.Connected) :
    ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).net (gainBalancingAtLargeCliqueModel_aux_arms F η connected).start).graph Set.univ = F.adjacency := by
  apply le_antisymm
  · rintro u v ⟨_,⟨e,_,rfl,rfl⟩|⟨e,_,rfl,rfl⟩⟩
    · exact gainBalancingAtLargeCliqueModel_aux_armAdj F e
    exact (gainBalancingAtLargeCliqueModel_aux_armAdj F e).symm
  let H := ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).net (gainBalancingAtLargeCliqueModel_aux_arms F η connected).start).graph Set.univ
  have adj (i : gainBalancingAtLargeCliqueModel_aux_Active F) (u : Θ) (hu : u ∈ F.T i.val) (ne : gainBalancingAtLargeCliqueModel_aux_src F i ≠ .inl u) :
      H.Adj (gainBalancingAtLargeCliqueModel_aux_src F i) (.inl u) := ⟨ne,.inl ⟨⟨(i,u),hu,ne⟩,Set.mem_univ _,rfl,rfl⟩⟩
  have link (u v : Θ) (ne : u ≠ v) (h : ∃ c, F.T c = {u,v}) : H.Adj (.inl u) (.inl v) := by
    obtain ⟨c,hc⟩ := h
    let i : gainBalancingAtLargeCliqueModel_aux_Active F := ⟨c,u,hc.symm ▸ Set.mem_insert _ _⟩
    have src : gainBalancingAtLargeCliqueModel_aux_src F i = .inl i.property.choose := dite_eq_right
      (by change (F.T c).ncard ≠ 3; rw [hc,Set.ncard_pair ne]; decide)
    have mem : i.property.choose ∈ ({u,v} : Set Θ) := hc ▸ i.property.choose_spec
    rcases mem with eq|eq
    · rw [eq] at src
      have h := adj i v (by change v ∈ F.T c; simp [hc]) (by simp [src,ne])
      rwa [src] at h
    change i.property.choose = v at eq
    rw [eq] at src
    have h := adj i u (by change u ∈ F.T c; simp [hc]) (by simp [src,Ne.symm ne])
    rw [src] at h
    exact h.symm
  have arm (i : {c // (F.T c).ncard = 3}) (u) (hu : u ∈ F.T i.val) :
      H.Adj (.inr i) (.inl u) := by
    let j : gainBalancingAtLargeCliqueModel_aux_Active F := ⟨i.val,u,hu⟩
    have eq : gainBalancingAtLargeCliqueModel_aux_src F j = .inr i := dite_eq_left i.property
    rw [← eq]
    exact adj j u hu (by rw [eq]; simp)
  rintro (u|u) (v|v) ⟨ne,h⟩
  · rcases h with h|h
    · exact link u v (fun e ↦ ne (congrArg Sum.inl e)) h
    exact (link v u (fun e ↦ ne (congrArg Sum.inl e.symm)) h).symm
  · exact (arm v u (h.resolve_left id)).symm
  · exact arm u v (h.resolve_right id)
  exact (h.elim id id).elim

variable [Fintype G] (connected : F.Connected) (α : G →ₗ[𝔽₂] 𝔽₂)

private theorem gainBalancingAtLargeCliqueModel_aux_free (e : gainBalancingAtLargeCliqueModel_aux_Arm F) (w : gainBalancingAtLargeCliqueModel_aux_Pick F η e.val.1.val)
    (δ : 𝔽₂) (star : δ ≠ 0 → (F.T e.val.1.val).ncard = 3)
    (varies : ∀ d : gainBalancingAtLargeCliqueModel_aux_Arm F, d.val.1 = e.val.1 →
      let A := gainBalancingAtLargeCliqueModel_aux_arms F η connected
      A.scalar α (update A.start e.val.1 w) d - A.scalar α A.start d =
        (if d = e then 1 else 0) + δ) :
    (gainBalancingAtLargeCliqueModel_aux_arms F η connected).Free α e := by
  let A := gainBalancingAtLargeCliqueModel_aux_arms F η connected
  let p (z : Nodes F.T) : 𝔽₂ := if z = gainBalancingAtLargeCliqueModel_aux_src F e.val.1 then δ else 0
  have target (v : Θ) : p (.inl v) = 0 := by
    by_cases h : δ = 0
    · simp [p,h]
    simp [p,gainBalancingAtLargeCliqueModel_aux_src,star h]
  refine ⟨update A.start e.val.1 w,A.start,p,fun i ne ↦ update_of_ne ne _ _,?_⟩
  intro d
  by_cases eq : d.val.1 = e.val.1
  · have zero : A.diff p d = δ := by
      change p (gainBalancingAtLargeCliqueModel_aux_src F d.val.1) - p (.inl d.val.2) = δ
      rw [eq,target,sub_zero]
      exact ite_eq_left rfl
    change _ = A.scalar _ _ _ - A.scalar _ _ _ + A.diff _ _
    rw [varies d eq,zero,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    by_cases h : d = e <;> simp [h]
  have ne : d ≠ e := fun h ↦ eq (h ▸ rfl)
  have zero : A.diff p d = 0 := by
    change p (gainBalancingAtLargeCliqueModel_aux_src F d.val.1) - p (.inl d.val.2) = 0
    rw [target,sub_zero]
    by_cases h : δ = 0
    · simp [p,h]
    apply ite_eq_right
    unfold gainBalancingAtLargeCliqueModel_aux_src
    rw [dite_eq_left (star h)]
    split
    · exact fun same ↦ eq (Subtype.ext (congrArg (fun i : {c // (F.T c).ncard = 3} ↦ i.val) (Sum.inr.inj same)))
    simp
  have heq : A.scalar α (update A.start e.val.1 w) d = A.scalar α A.start d := by
    unfold gainBalancingAtLargeCliqueModel_aux_Choices.scalar
    rw [update_of_ne (show A.cell d ≠ e.val.1 from eq)]
  change _ = A.scalar _ _ _ - A.scalar _ _ _ + A.diff _ _
  rw [heq,sub_self,zero,ite_eq_right ne,zero_add]

private theorem gainBalancingAtLargeCliqueModel_aux_balancedArm (J : Set (Nodes F.T)) (p : Nodes F.T → 𝔽₂)
    (bal : ∀ e, ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).expanded α).tail e ∈ J →
      ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).expanded α).head e ∈ J →
      ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).expanded α).tail e ≠ ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).expanded α).head e →
        ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).expanded α).shift p e ∈ (⊥ : AddSubgroup 𝔽₂))
    (e : gainBalancingAtLargeCliqueModel_aux_Arm F) (hs : gainBalancingAtLargeCliqueModel_aux_src F e.val.1 ∈ J) (ht : Sum.inl e.val.2 ∈ J) :
    let A := gainBalancingAtLargeCliqueModel_aux_arms F η connected
    A.scalar α A.start e = p (gainBalancingAtLargeCliqueModel_aux_src F e.val.1) - p (.inl e.val.2) ∧ ¬ A.Free α e := by
  let A := gainBalancingAtLargeCliqueModel_aux_arms F η connected
  have eq (a) (ha : a = A.scalar α A.start e ∨ A.Free α e) :
      a = p (gainBalancingAtLargeCliqueModel_aux_src F e.val.1) - p (.inl e.val.2) := by
    have val := bal (⟨(e,a),ha⟩ : A.Edges α) hs ht e.property.2
    change a + p (.inl e.val.2) - p (gainBalancingAtLargeCliqueModel_aux_src F e.val.1) = 0 at val
    exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp val)
  exact ⟨eq _ (.inl rfl),fun h ↦ zero_ne_one ((eq 0 (.inr h)).trans (eq 1 (.inr h)).symm)⟩

omit [Fintype E] in
private theorem gainBalancingAtLargeCliqueModel_aux_isolated (T : Set Θ) (small : T.ncard ≤ 3) (g : Θ → 𝔽₂)
    (u v : Θ) (hu : u ∈ T) (hv : v ∈ T) (diff : g u ≠ g v) :
    ∃ i ∈ ({u,v} : Set Θ), ∃ a, ∀ y ∈ T, g y = (if y = i then 1 else 0) + a := by
  have ne : u ≠ v := fun eq ↦ diff (congrArg g eq)
  have sub : ({u,v} : Set Θ) ⊆ T := Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
  have one : (T \ {u,v}).Subsingleton := by
    apply Set.ncard_le_one_iff_subsingleton.mp
    rw [Set.ncard_sdiff sub,Set.ncard_pair ne]
    omega
  have unique : (∀ y ∈ T, y ≠ u → g y = g v) ∨ (∀ y ∈ T, y ≠ v → g y = g u) := by
    by_contra! bad
    obtain ⟨⟨a,ha,au,av⟩,b,hb,bv,bu⟩ := bad
    have eq := one (show a ∈ T \ {u,v} from ⟨ha,fun h ↦ h.elim au
      (fun e ↦ av (congrArg g e))⟩) (show b ∈ T \ {u,v} from ⟨hb,fun h ↦ h.elim
        (fun e ↦ bu (congrArg g e)) bv⟩)
    subst b
    exact (by decide : ∀ a b c : 𝔽₂, a ≠ b → c ≠ b → c ≠ a → False) _ _ _ diff av bu
  have bit : ∀ a b : 𝔽₂, a ≠ b → a = 1 + b := by decide
  rcases unique with h|h
  · refine ⟨u,.inl rfl,g v,?_⟩
    intro y hy
    by_cases e : y = u
    · rw [ite_eq_left e,e,bit _ _ diff]
    rw [ite_eq_right e,zero_add,h y hy e]
  refine ⟨v,.inr rfl,g u,?_⟩
  intro y hy
  by_cases e : y = v
  · rw [ite_eq_left e,e,bit _ _ diff.symm]
  rw [ite_eq_right e,zero_add,h y hy e]

private def gainBalancingAtLargeCliqueModel_aux_label (i : gainBalancingAtLargeCliqueModel_aux_Active F) (u : Θ) : Θ → 𝔽₂ :=
  if (F.T i.val).ncard = 3 then Pi.single u 1 else Cliques.pair i.property.choose u

private theorem gainBalancingAtLargeCliqueModel_aux_entry (i : gainBalancingAtLargeCliqueModel_aux_Active F) (w : gainBalancingAtLargeCliqueModel_aux_Pick F η i.val) (u : Θ)
    (mem : u ∈ F.T i.val ∧ gainBalancingAtLargeCliqueModel_aux_src F i ≠ .inl u) :
    let A := gainBalancingAtLargeCliqueModel_aux_arms F η connected
    A.scalar α (update A.start i w) ⟨(i,u),mem⟩ = α (w.gain (gainBalancingAtLargeCliqueModel_aux_label F i u)) := by
  change α (((update (gainBalancingAtLargeCliqueModel_aux_arms F η connected).start i w) i).gain (gainBalancingAtLargeCliqueModel_aux_label F i u)) = _
  rw [update_self]

private theorem gainBalancingAtLargeCliqueModel_aux_armValue (J : Set (Nodes F.T)) (p : Nodes F.T → 𝔽₂)
    (bal : ∀ e, ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).expanded α).tail e ∈ J →
      ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).expanded α).head e ∈ J →
      ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).expanded α).tail e ≠ ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).expanded α).head e →
        ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).expanded α).shift p e ∈ (⊥ : AddSubgroup 𝔽₂))
    (i : gainBalancingAtLargeCliqueModel_aux_Active F) (u v : Θ) (hu : u ∈ F.T i.val) (hv : v ∈ F.T i.val)
    (ne : u ≠ v) (ju : Sum.inl u ∈ J) (jv : Sum.inl v ∈ J)
    (center : ∀ h : (F.T i.val).ncard = 3, Sum.inr ⟨i.val,h⟩ ∈ J)
    (w : gainBalancingAtLargeCliqueModel_aux_Pick F η i.val) :
    α (w.gain (Cliques.pair u v)) = p (.inl u) + p (.inl v) := by
  let A := gainBalancingAtLargeCliqueModel_aux_arms F η connected
  let b := A.start i
  have sub : ({u,v} : Set Θ) ⊆ F.T i.val := Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
  have inJ (x) (hx : x ∈ ({u,v} : Set Θ)) : Sum.inl x ∈ J := by
    rcases hx with h|h
    · exact h.symm ▸ ju
    exact (show x = v from h).symm ▸ jv
  have value (x) (hx : x ∈ ({u,v} : Set Θ)) (src : gainBalancingAtLargeCliqueModel_aux_src F i ∈ J)
      (other : gainBalancingAtLargeCliqueModel_aux_src F i ≠ .inl x) :
      α (b.gain (gainBalancingAtLargeCliqueModel_aux_label F i x)) = p (gainBalancingAtLargeCliqueModel_aux_src F i) - p (.inl x) ∧
      ¬ A.Free α ⟨(i,x),sub hx,other⟩ :=
    gainBalancingAtLargeCliqueModel_aux_balancedArm F η connected α J p bal ⟨(i,x),sub hx,other⟩ src (inJ x hx)
  by_cases star : (F.T i.val).ncard = 3
  · have eq : gainBalancingAtLargeCliqueModel_aux_src F i = .inr ⟨i.val,star⟩ := dite_eq_left star
    have src : gainBalancingAtLargeCliqueModel_aux_src F i ∈ J := eq.symm ▸ center star
    have other (x : Θ) : gainBalancingAtLargeCliqueModel_aux_src F i ≠ .inl x := by rw [eq]; simp
    let g (x : Θ) := α (w.gain (Pi.single x 1)) - α (b.gain (Pi.single x 1))
    have agree : g u = g v := by
      by_contra bad
      obtain ⟨z,hz,δ,diff⟩ := gainBalancingAtLargeCliqueModel_aux_isolated (F.T i.val) (gainBalancingAtLargeCliqueModel_aux_small F i.val) g u v hu hv bad
      apply (value z hz src (other _)).2
      refine gainBalancingAtLargeCliqueModel_aux_free F η connected α _ w δ (fun _ ↦ star) ?_
      rintro ⟨⟨j,y⟩,hy⟩ h
      change j = i at h
      subst j
      dsimp only
      rw [gainBalancingAtLargeCliqueModel_aux_entry]
      change α (w.gain (gainBalancingAtLargeCliqueModel_aux_label F i y)) - α (b.gain (gainBalancingAtLargeCliqueModel_aux_label F i y)) = _
      have iff : (⟨(i,y),hy⟩ : gainBalancingAtLargeCliqueModel_aux_Arm F) = ⟨(i,z),sub hz,other _⟩ ↔ y = z := by simp
      simp only [gainBalancingAtLargeCliqueModel_aux_label,ite_eq_left star,iff]
      exact diff _ hy.1
    have l := (value u (.inl rfl) src (other _)).1
    have r := (value v (.inr rfl) src (other _)).1
    simp only [gainBalancingAtLargeCliqueModel_aux_label,ite_eq_left star] at l r
    unfold g at agree
    rw [l,r] at agree
    rw [Cliques.pair,map_add,map_add]
    exact (by decide : ∀ a b c d e : 𝔽₂, a - (c-d) = b - (c-e) → a+b = d+e) _ _ _ _ _ agree
  have same := Set.eq_of_subset_of_ncard_le sub
    (show (F.T i.val).ncard ≤ ({u,v} : Set Θ).ncard by
      have := gainBalancingAtLargeCliqueModel_aux_small F i.val
      rw [Set.ncard_pair ne]
      omega)
  let r := i.property.choose
  have hr : r ∈ ({u,v} : Set Θ) := same.symm ▸ i.property.choose_spec
  have eq : gainBalancingAtLargeCliqueModel_aux_src F i = .inl r := dite_eq_right star
  have one (x : Θ) (hx : x ∈ ({u,v} : Set Θ)) (rx : r ≠ x)
      (cover : ({u,v} : Set Θ) = {r,x}) :
      α (w.gain (Cliques.pair r x)) = p (.inl r) + p (.inl x) := by
    have other : gainBalancingAtLargeCliqueModel_aux_src F i ≠ .inl x := by rw [eq]; simp [rx]
    obtain ⟨label,no⟩ := value x hx (eq.symm ▸ inJ r hr) other
    have agree : α (w.gain (gainBalancingAtLargeCliqueModel_aux_label F i x)) = α (b.gain (gainBalancingAtLargeCliqueModel_aux_label F i x)) := by
      by_contra bad
      apply no
      refine gainBalancingAtLargeCliqueModel_aux_free F η connected α _ w 0 (fun h ↦ (h rfl).elim) ?_
      intro d hd
      have dx : d = ⟨(i,x),sub hx,other⟩ := by
        apply Subtype.ext
        refine Prod.ext hd ?_
        have hy := d.property.1
        rw [show d.val.1 = i from hd,← same,cover] at hy
        exact hy.resolve_left fun h ↦ d.property.2 (by rw [hd,eq,h])
      subst d
      dsimp only
      rw [gainBalancingAtLargeCliqueModel_aux_entry,ite_eq_left rfl,add_zero]
      exact (by decide : ∀ a b : 𝔽₂, a ≠ b → a-b = 1) _ _ bad
    rw [label,eq,CharTwo.sub_eq_add] at agree
    simpa only [gainBalancingAtLargeCliqueModel_aux_label,ite_eq_right star] using agree
  rcases hr with h|h
  · exact (show r = u from h) ▸ one v (.inr rfl) (by rwa [h]) (by rw [h])
  have h : r = v := h
  have rev := one u (.inl rfl) (by rw [h]; exact ne.symm) (by rw [h,Set.pair_comm])
  rw [h,Cliques.pair,add_comm,add_comm (p _)] at rev
  exact rev

private theorem gainBalancingAtLargeCliqueModel_aux_traverse (J : Set (Nodes F.T))
    (bal : ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).expanded α).BalancedOn ⊥ J) :
    ∃ p : Θ → 𝔽₂, ∀ S, F.Traverses J S →
      α (∑ e ∈ S, η e) = ∑ v, (∑ e ∈ S, F.F.column e).1 v * p v := by
  obtain ⟨p,hp⟩ := bal
  refine ⟨p ∘ Sum.inl,?_⟩
  rintro S ⟨i,u,v,elem,ne,eq,hu,hv,center⟩
  have cell := elem.1.1
  have read := (gainBalancingAtLargeCliqueModel_aux_trace F i cell).trans eq
  have size : (support (reading F.F i (gainBalancingAtLargeCliqueModel_aux_word F i S))).ncard = 2 := by
    rw [read]
    change (support (Relations.pair u v)).ncard = 2
    rw [Relations.support_pair ne,Set.ncard_pair ne]
  obtain ⟨w,agree⟩ := gainBalancingAtLargeCliqueModel_aux_pick F i η connected _ (gainBalancingAtLargeCliqueModel_aux_elementary F i elem) size
  rw [read,gainBalancingAtLargeCliqueModel_aux_sumWord F i η cell] at agree
  have sub : ({u,v} : Set Θ) ⊆ F.T i := by
    have mem := (gainBalancingAtLargeCliqueModel_aux_readings F i connected).1.le
      (Submodule.mem_map_of_mem (gainBalancingAtLargeCliqueModel_aux_elementary F i elem).1)
    rw [read] at mem
    rw [← Relations.support_pair ne]
    exact (gainBalancingAtLargeCliqueModel_aux_even.mp mem).1
  let j : gainBalancingAtLargeCliqueModel_aux_Active F := ⟨i,u,sub (.inl rfl)⟩
  have val := gainBalancingAtLargeCliqueModel_aux_armValue F η connected α J p hp j u v (sub (.inl rfl)) (sub (.inr rfl))
    ne hu hv center w
  rw [← agree,val,eq]
  change _ = Cliques.pair u v ⬝ᵥ (p ∘ Sum.inl)
  rw [Cliques.pair,add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]
  rfl

omit [Fintype E] in
private theorem gainBalancingAtLargeCliqueModel_aux_ordinaryDeletion {s : ℕ} (M : CliqueModel F.adjacency s)
    (Y : Set (Nodes F.T)) (room : 4 * Y.ncard + 3 ≤ s) :
    ∃ X : Set Θ, X.ncard ≤ 3 * Y.ncard ∧
      geelenGerards_aux_core M (Sum.inl '' X) ⊆ geelenGerards_aux_core M Y := by
  let around (a : Nodes F.T) : Set Θ := match a with
    | .inl u => {u}
    | .inr i => F.T i.val
  let X := ⋃ a : Y, around a.val
  let Z : Set (Nodes F.T) := Sum.inl '' X
  have cost : X.ncard ≤ 3 * Y.ncard := by
    have bound := Signed.union_cost (fun a : Y ↦ around a.val) 3 (by
      rintro ⟨v|i,_⟩
      · simp [around]
      exact i.property.le)
    rwa [Nat.card_eq_fintype_card.symm,Nat.card_coe_set_eq,mul_comm] at bound
  have someZ (a) (ha : a ∈ Y) (u) (hu : u ∈ around a) : Sum.inl u ∈ Z :=
    ⟨u,Set.mem_iUnion.mpr ⟨⟨a,ha⟩,hu⟩,rfl⟩
  have zbound : Z.ncard ≤ 3 * Y.ncard :=
    (Set.ncard_image_le (f := Sum.inl) X.toFinite).trans cost
  have block := (geelenGerards_aux_trim M (X := Z) (m := 3) le_rfl (by omega)).1
  have out : Disjoint (geelenGerards_aux_core M Z) Y := by
    apply Set.disjoint_left.mpr
    rintro (u|i) h hy
    · exact Set.disjoint_left.mp block.1 h (someZ _ hy u rfl)
    have small : geelenGerards_aux_core M Z ⊆ {Sum.inr i} := by
      intro v hv
      obtain ⟨b,T,sub,path⟩ := ((geelenGerards_aux_conn _).mp block.2.1.2.1).2 _ h v hv
      apply geelenGerards_aux_Paths.follow path sub (L := {Sum.inr i}) rfl
      rintro x y b _ hmem e (rfl : x = Sum.inr i)
      cases y with
      | inl u =>
        exact (Set.disjoint_left.mp block.1 hmem
          (someZ _ hy u (e.2.resolve_right (fun h ↦ h)))).elim
      | inr => exact (e.2.elim id id).elim
    exact (by simpa using (block.2.1.1.trans (Set.ncard_le_ncard small)) : False)
  have joint := Set.ncard_union_le Z Y
  have both := (geelenGerards_aux_trim M (X := Z ∪ Y) (m := 3) le_rfl (by omega)).1.2.1.1
  obtain ⟨u,hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (lt_of_lt_of_le (by decide : 0 < 3) both)
  obtain ⟨v,hv,ne⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard
    ((show ({u} : Set (Nodes F.T)).ncard < 3 by simp).trans_le both)
  have sub : geelenGerards_aux_core M (Z ∪ Y) ⊆ geelenGerards_aux_core M Z ∩ geelenGerards_aux_core M Y :=
    Set.subset_inter (geelenGerards_aux_nested M Set.subset_union_left) (geelenGerards_aux_nested M Set.subset_union_right)
  exact ⟨X,cost,geelenGerards_aux_contained M out block.2.1 (sub hv) (sub hu) ne⟩

private theorem gainBalancingAtLargeCliqueModel_aux_combine {g t s m : ℕ} (η : E → Cliques.Bits g) (M : CliqueModel F.adjacency s)
    (connected : F.Connected) (B : BinarySpace (Fin g)) (small : finrank 𝔽₂ B ≤ f t)
    (room : 4*(g*m)+3 ≤ s)
    (each : ∀ α : Cliques.Bits g →ₗ[𝔽₂] 𝔽₂, B ≤ LinearMap.ker α →
      ∃ Y : Set (Nodes F.T), Y.ncard ≤ m ∧
        ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).expanded α).BalancedOn ⊥ (geelenGerards_aux_core M Y)) :
    ∃ X : Set Θ, X.ncard ≤ 3*(g*m) ∧ F.Balanced η (geelenGerards_aux_core M (Sum.inl '' X)) (f t) := by
  let R := Cliques.Bits g ⧸ B
  let r := finrank 𝔽₂ R
  have rg : r ≤ g := by
    have h := B.finrank_quotient_le
    simpa [Cliques.Bits,Module.finrank_pi,R,r] using h
  let iso : R ≃ₗ[𝔽₂] Cliques.Bits r := (Module.finBasis 𝔽₂ R).equivFun
  let π := iso.toLinearMap.comp B.mkQ
  have ker (x) : π x = 0 ↔ x ∈ B := by
    change iso (B.mkQ x) = 0 ↔ _
    rw [map_eq_zero_iff _ iso.injective,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  let a (i : Fin r) := (LinearMap.proj i).comp π
  have van (i) : B ≤ LinearMap.ker (a i) := fun x hx ↦
    LinearMap.mem_ker.mpr (congrFun ((ker x).mpr hx) i)
  choose Y size bal using fun i ↦ each (a i) (van i)
  choose p eq using fun i ↦ gainBalancingAtLargeCliqueModel_aux_traverse F η connected (a i) _ (bal i)
  have bound : (⋃ i, Y i).ncard ≤ g*m :=
    (Signed.union_cost Y m size).trans (Nat.mul_le_mul_right m
      ((Fintype.card_fin _).le.trans rg))
  obtain ⟨X,cost,sub⟩ := gainBalancingAtLargeCliqueModel_aux_ordinaryDeletion F M (⋃ i, Y i) (by omega)
  have ex (u : Θ) : ∃ w, π w = fun i ↦ p i u := by
    obtain ⟨w,h⟩ := B.mkQ_surjective (iso.symm (fun i ↦ p i u))
    exact ⟨w,(congrArg iso h).trans (iso.apply_symm_apply _)⟩
  choose φ val using ex
  refine ⟨X,by omega,B,φ,small,?_⟩
  intro S h
  apply (ker _).mp
  funext i
  have inside := sub.trans (geelenGerards_aux_nested M (Set.subset_iUnion Y i))
  have ok : F.Traverses (geelenGerards_aux_core M (Y i)) S := by
    obtain ⟨c,u,v,t,n,e,hu,hv,star⟩ := h
    exact ⟨c,u,v,t,n,e,inside hu,inside hv,fun b ↦ inside (star b)⟩
  change a i _ = 0
  rw [Finset.sum_add_distrib,map_add,eq i S ok,Prod.fst_sum]
  simp only [Finset.sum_apply,map_sum,map_smul,smul_eq_mul,
    show ∀ u, a i (φ u) = p i u from fun u ↦ congrFun (val u) i,Finset.sum_mul]
  rw [Finset.sum_comm,CharTwo.add_self_eq_zero]

def gainBalancingAtLargeCliqueModel_aux_dimension (k t b : ℕ) : Prop :=
  ∀ {E Θ : Type} [Fintype E] [Fintype Θ] {g : ℕ} (F : Frame E Θ) (V : BinarySpace E)
    (η : E → Cliques.Bits g) (connected : F.Connected)
    (x : ∀ i : gainBalancingAtLargeCliqueModel_aux_Active F, gainBalancingAtLargeCliqueModel_aux_Pick F η i.val) (B : BinarySpace (Fin g)) (R : Set (gainBalancingAtLargeCliqueModel_aux_Arm F)),
    F.Gained V η t → layers V ≤ k → g ≤ t →
    ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).net x).LabeledMinor B.toAddSubgroup b R → finrank 𝔽₂ B ≤ f k

theorem gainBalancingAtLargeCliqueModel_aux_fromDimension {k t b : ℕ} (hb : 1 ≤ b)
    (bound : gainBalancingAtLargeCliqueModel_aux_dimension k t b) : ∃ d, gainBalancingAtLargeCliqueModel_aux_bound k t d := by
  have each (g : Fin (t+1)) := gainBalancingAtLargeCliqueModel_aux_Choices.uniform (Cliques.Bits g.val) b hb
  choose m N run using each
  let d := ∑ i, (N i + 4 * (i.val * m i))
  refine ⟨d,?_⟩
  intro E Θ _ _ g s F V η M connected gained low gt large
  let i : Fin (t+1) := ⟨g,by omega⟩
  have le : N i + 4*(g*m i) ≤ d :=
    Finset.single_le_sum (f := fun j : Fin (t+1) ↦ N j + 4 * (j.val*m j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  let A := gainBalancingAtLargeCliqueModel_aux_arms F η connected
  have label (J : SimpleGraph (Nodes F.T)) (eq : (A.net A.start).graph Set.univ = J)
      (P : CliqueModel J s) :
      ∃ (x : ∀ i : gainBalancingAtLargeCliqueModel_aux_Active F, gainBalancingAtLargeCliqueModel_aux_Pick F η i.val) (B : BinarySpace (Fin g)) (R : Set (gainBalancingAtLargeCliqueModel_aux_Arm F)),
        (A.net x).LabeledMinor B.toAddSubgroup b R ∧
        ∀ α : Cliques.Bits g →ₗ[𝔽₂] 𝔽₂, B ≤ LinearMap.ker α →
          ∃ Y : Set (Nodes F.T), Y.ncard ≤ m i ∧ (A.expanded α).BalancedOn ⊥ (geelenGerards_aux_core P Y) := by
    subst J
    exact run i A P (by omega)
  obtain ⟨x,B,R,minor,bal⟩ := label _ (gainBalancingAtLargeCliqueModel_aux_graph F η connected) M
  have small := bound F V η connected x B R gained low gt minor
  obtain ⟨X,cost,ok⟩ := gainBalancingAtLargeCliqueModel_aux_combine F η M connected B small (m := m i) (by omega) bal
  exact ⟨X,by omega,ok⟩

end

omit [Fintype Θ] in
theorem gainBalancingAtLargeCliqueModel_aux_union {x y : Θ → 𝔽₂} (h : Disjoint (support x) (support y)) :
    support (x+y) = support x ∪ support y := by
  refine Set.Subset.antisymm (support_add _ _) ?_
  rintro v (hv | hv)
  · have hy := notMem_support.mp (Set.disjoint_left.mp h hv)
    simpa only [mem_support,Pi.add_apply,hy,add_zero] using (mem_support.mp hv)
  have hx := notMem_support.mp (Set.disjoint_left.mp h.symm hv)
  simpa only [mem_support,Pi.add_apply,hx,zero_add] using (mem_support.mp hv)

-- Appendix C.6, the disjoint-pair count (*).
private theorem gainBalancingAtLargeCliqueModel_aux_count {I : Type} [Fintype I] (Y : BinarySpace Θ) (F : Θ → 𝔽₂)
    (p : I → Θ → 𝔽₂) (two : ∀ i, (support (p i)).ncard = 2)
    (apart : Pairwise fun i j ↦ Disjoint (support (p i)) (support (p j)))
    (many : 2 * 2 ^ finrank 𝔽₂ Y < Fintype.card I)
    (ok : ∀ i, ∃ u ∈ Y, ∃ z, ZeroOrPair z ∧ F + p i = u + z) : F ∈ Y := by
  choose u mem z pair eq using ok
  have small (i) : (support (z i)).ncard ≤ 2 := by
    rcases pair i with h | ⟨a,b,h⟩
    · simp [h]
    rw [h]
    by_cases e : a = b
    · subst b
      change (support (Relations.pair a a)).ncard ≤ 2
      simp [Relations.self_pair]
    change (support (Relations.pair a b)).ncard ≤ 2
    rw [Relations.support_pair e,Set.ncard_pair e]
  let y : I → Y := fun i ↦ ⟨u i,mem i⟩
  have big : Fintype.card Y * 2 < Fintype.card I := by
    rw [Module.card_eq_pow_finrank (K := 𝔽₂), ZMod.card, mul_comm]
    exact many
  obtain ⟨w,h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card y big
  let A := Finset.univ.filter (fun i ↦ y i = w)
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin 3) ≤ Fintype.card A by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact h)
  let a := r.trans (Function.Embedding.subtype _)
  let d := F - w.val
  have rep (j) : d + p (a j) = z (a j) := by
    have val : u (a j) = w.val := congrArg Subtype.val (Finset.mem_filter.mp (r j).property).2
    unfold d
    rw [sub_add_eq_add_sub,eq,val,add_sub_cancel_left]
  have twice (v : Θ → 𝔽₂) : v + v = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero _
  have sub : support (p (a 0)) ∪ support (p (a 1)) ⊆ support (z (a 0)) ∪ support (z (a 1)) := by
    have cancel : p (a 0) + p (a 1) = z (a 0) + z (a 1) := by
      rw [← rep,← rep,add_add_add_comm,twice,zero_add]
    rw [← gainBalancingAtLargeCliqueModel_aux_union (apart (a.injective.ne (by decide : (0 : Fin 3) ≠ 1))),cancel]
    exact support_add _ _
  have same := Set.eq_of_subset_of_ncard_le sub (by
    rw [Set.ncard_union_eq (apart (a.injective.ne (by decide : (0 : Fin 3) ≠ 1))),two,two]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small _) (small _)))
  have ins : support d ⊆ support (p (a 0)) ∪ support (p (a 1)) := by
    have hd : d = z (a 0) + p (a 0) := by rw [← rep,add_assoc,twice,add_zero]
    rw [hd]
    exact (support_add _ _).trans (Set.union_subset (Set.subset_union_left.trans same.ge)
      Set.subset_union_left)
  have dis : Disjoint (support d) (support (p (a 2))) := Disjoint.mono_left ins
    (Set.disjoint_union_left.mpr ⟨apart (a.injective.ne (by decide : (0 : Fin 3) ≠ 2)),
      apart (a.injective.ne (by decide : (1 : Fin 3) ≠ 2))⟩)
  have size := small (a 2)
  rw [← rep,gainBalancingAtLargeCliqueModel_aux_union dis,Set.ncard_union_eq dis,two] at size
  have zero : d = 0 := Relations.bits_equal (by
    rw [support_zero]
    exact (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega))
  exact (sub_eq_zero.mp zero).symm ▸ w.property

theorem gainBalancingAtLargeCliqueModel_aux_evenPair (u v : Θ) : Cliques.pair u v ∈ ev Θ := by
  apply LinearMap.mem_ker.mpr
  simp [LinearMap.sum_apply,Cliques.pair,Finset.sum_add_distrib,CharTwo.add_self_eq_zero]

theorem gainBalancingAtLargeCliqueModel_aux_correct [Nonempty Θ] (S : E → Θ → 𝔽₂)
    (even : ∀ e, S e ∈ ev Θ) (all : ∀ i j, i ≠ j → ∃ e, S e = Cliques.pair i j)
    {k : ℕ} (low : layers (gainBalancingAtLargeCliqueModel_aux_rows S) ≤ k) :
    ∃ Y : BinarySpace Θ, finrank 𝔽₂ Y ≤ f k ∧
      ∀ e, ∃ u ∈ Y, ∃ z, ZeroOrPair z ∧ S e = u + z := by
  have surj : Set.SurjOn S Set.univ {x : Θ → 𝔽₂ | (support x).ncard = 2} := by
    intro x hx
    obtain ⟨i,j,ne,eq⟩ := Set.ncard_eq_two.mp hx
    obtain ⟨e,he⟩ := all i j ne
    exact ⟨e,Set.mem_univ _,he.trans (Relations.bits_equal ((Relations.support_pair ne).trans eq.symm))⟩
  obtain ⟨Q,_,bij⟩ := surj.exists_bijOn_subset
  have ran : LinearMap.range (combination S) = Terminal.even Θ := by
    refine le_antisymm ?_ (Terminal.even_le_of_pairs ?_)
    · have ev_eq : ev Θ = Terminal.even Θ := by
        ext z
        simp [ev, evenSpace, Terminal.even, Relations.parity, LinearMap.sum_apply]
      rw [← ev_eq]
      rintro _ ⟨z,rfl⟩
      rw [combination,LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (even i)
    intro i j
    by_cases ne : i = j
    · subst j
      rw [Relations.self_pair]
      exact Submodule.zero_mem _
    obtain ⟨e,he⟩ := all i j ne
    exact ⟨_, (combination_single S e).trans he⟩
  have rank : finrank 𝔽₂ (gainBalancingAtLargeCliqueModel_aux_rows S) + 1 = Nat.card Θ := by
    have h := Binary.finrank_add_finrank_dual (gainBalancingAtLargeCliqueModel_aux_rows S)
    rw [gainBalancingAtLargeCliqueModel_aux_dual] at h
    have d := (combination S).finrank_range_add_finrank_ker
    rw [ran,finrank_pi] at d
    rw [Nat.card_eq_fintype_card,← Terminal.finrank_even Θ]
    exact congrArg (· + 1) (Nat.add_right_cancel (h.trans d.symm))
  obtain ⟨Y,size,fix⟩ := (spanningCliques k _ _ _ Q S low ⟨gainBalancingAtLargeCliqueModel_aux_mem S,rank,even,bij⟩).1
  refine ⟨Y,size,fun e ↦ ?_⟩
  by_cases he : e ∈ Q
  · obtain ⟨i,j,ne,eq⟩ := Set.ncard_eq_two.mp (bij.mapsTo he)
    exact ⟨0,Y.zero_mem,_,.inr ⟨i,j,Relations.bits_equal (eq.trans (Relations.support_pair ne).symm)⟩,
      (zero_add _).symm⟩
  exact fix e he

section

variable {g m : ℕ} (B : BinarySpace (Fin g))

private abbrev gainBalancingAtLargeCliqueModel_aux_Edges (m : ℕ) := LabeledEdges B.toAddSubgroup m

private def gainBalancingAtLargeCliqueModel_aux_complete (m : ℕ) : BinarySpace (gainBalancingAtLargeCliqueModel_aux_Edges B m) :=
  gainBalancingAtLargeCliqueModel_aux_rows (fun e : gainBalancingAtLargeCliqueModel_aux_Edges B m ↦ (Cliques.pair e.1.val.1 e.1.val.2, (e.2.val : Cliques.Bits g)))

private theorem gainBalancingAtLargeCliqueModel_aux_completeMem (y : gainBalancingAtLargeCliqueModel_aux_Edges B m → 𝔽₂) :
    y ∈ gainBalancingAtLargeCliqueModel_aux_complete B m ↔ ∃ (p : Fin m → 𝔽₂) (α : Cliques.Bits g →ₗ[𝔽₂] 𝔽₂),
      ∀ e, y e = p e.1.val.1 + p e.1.val.2 + α e.2.val := by
  let _ : DecidableEq (Fin m) := Classical.typeDecidableEq _
  rw [gainBalancingAtLargeCliqueModel_aux_complete,gainBalancingAtLargeCliqueModel_aux_mem]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun i ↦ a (Pi.single i 1,0),a.comp (LinearMap.inr _ _ _),fun e ↦ ?_⟩
    rw [ha,LinearMap.comp_apply,LinearMap.inr_apply,← map_add,← map_add]
    simp [Cliques.pair,Prod.mk_add_mk]
    rfl
  rintro ⟨p,α,h⟩
  refine ⟨(dotProductBilin 𝔽₂ 𝔽₂ p).coprod α,fun e ↦ ?_⟩
  change y e = p ⬝ᵥ Cliques.pair e.1.val.1 e.1.val.2 + α e.2.val
  rw [h,Cliques.pair,dotProduct_add,dotProduct_single,dotProduct_single,mul_one,mul_one]

end

section

variable {g m q : ℕ} (B : BinarySpace (Fin g))

private def gainBalancingAtLargeCliqueModel_aux_contract (D : B →ₗ[𝔽₂] (Fin m → 𝔽₂)) (e : gainBalancingAtLargeCliqueModel_aux_Edges B m) :=
  Cliques.pair e.1.val.1 e.1.val.2 + D e.2

-- The images of the contracted basis labels are their ordinary pairs.
private theorem gainBalancingAtLargeCliqueModel_aux_pinBasis (b : Basis (Fin q) 𝔽₂ B)
    (a c : Fin q → Fin m) (ne : ∀ i, a i ≠ c i)
    (D : B →ₗ[𝔽₂] (Fin m → 𝔽₂)) (basis : ∀ i, D (b i) = Cliques.pair (a i) (c i)) :
    layers (gainBalancingAtLargeCliqueModel_aux_rows (gainBalancingAtLargeCliqueModel_aux_contract B D)) ≤ layers (gainBalancingAtLargeCliqueModel_aux_complete B m) := by
  let _ : DecidableEq (Fin m) := Classical.typeDecidableEq _
  let edge (i : Fin q) : gainBalancingAtLargeCliqueModel_aux_Edges B m := (⟨(a i,c i),ne i⟩,b i)
  let P := Set.range edge
  have same : Block.center (gainBalancingAtLargeCliqueModel_aux_complete B m) P = gainBalancingAtLargeCliqueModel_aux_rows (gainBalancingAtLargeCliqueModel_aux_contract B D) := by
    ext y
    rw [Wing.mem_center_iff,gainBalancingAtLargeCliqueModel_aux_mem,gainBalancingAtLargeCliqueModel_aux_completeMem]
    constructor
    · rintro ⟨⟨p,α,val⟩,pin⟩
      let l : (Fin m → 𝔽₂) →ₗ[𝔽₂] 𝔽₂ := dotProductBilin 𝔽₂ 𝔽₂ p
      have agree : α.comp B.subtype = l.comp D := by
        apply b.ext
        intro i
        have h := pin _ ⟨i,rfl⟩
        rw [val] at h
        change p (a i) + p (c i) + α (b i).val = 0 at h
        rw [LinearMap.comp_apply,LinearMap.comp_apply,basis]
        change α (b i).val = p ⬝ᵥ Cliques.pair (a i) (c i)
        rw [Cliques.pair,dotProduct_add,dotProduct_single,dotProduct_single,mul_one,mul_one]
        exact (add_left_cancel (h.trans (CharTwo.add_self_eq_zero _).symm))
      refine ⟨l,fun e ↦ ?_⟩
      have h : α e.2.val = l (D e.2) := DFunLike.congr_fun agree e.2
      rw [val,h,gainBalancingAtLargeCliqueModel_aux_contract,map_add]
      change _ = p ⬝ᵥ Cliques.pair _ _ + _
      rw [Cliques.pair,dotProduct_add,dotProduct_single,dotProduct_single,mul_one,mul_one]
    rintro ⟨l,hl⟩
    obtain ⟨α,ha⟩ := (l.comp D).exists_extend
    constructor
    · refine ⟨fun i ↦ l (Pi.single i 1),α,fun e ↦ ?_⟩
      have val : α e.2.val = l (D e.2) := DFunLike.congr_fun ha e.2
      rw [hl,gainBalancingAtLargeCliqueModel_aux_contract,Cliques.pair,map_add,map_add,val]
      rfl
    rintro _ ⟨i,rfl⟩
    rw [hl,gainBalancingAtLargeCliqueModel_aux_contract,map_add]
    change l (Cliques.pair (a i) (c i)) + l (D (b i)) = 0
    rw [basis,CharTwo.add_self_eq_zero]
  have low := Readout.copyFlags (gainBalancingAtLargeCliqueModel_aux_complete B m) P id
  rw [Replication.copies_id,same] at low
  exact low

end

private theorem gainBalancingAtLargeCliqueModel_aux_rank {g m k : ℕ} (B : BinarySpace (Fin g))
    (room : 2 * (g + (2 * 2 ^ f k + 1)) ≤ m)
    (low : layers (gainBalancingAtLargeCliqueModel_aux_complete B m) ≤ k) : finrank 𝔽₂ B ≤ f k := by
  let _ : DecidableEq (Fin m) := Classical.typeDecidableEq _
  let _ : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  let q := finrank 𝔽₂ B
  let s := 2 * 2 ^ f k + 1
  let I := Fin q ⊕ Fin s
  have small : q ≤ g := by simpa [finrank_pi] using B.finrank_le
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Bool × I) ≤ Fintype.card (Fin m) by
      simp only [I,s,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
      omega)
  let a : I → Fin m := fun i ↦ r (true,i)
  let c : I → Fin m := fun i ↦ r (false,i)
  have ac (i j) : a i ≠ c j := fun h ↦ (by decide : true ≠ false) (congrArg Prod.fst (r.injective h))
  let p (i : I) := Cliques.pair (a i) (c i)
  have supp (i) : support (p i) = {a i,c i} := Relations.support_pair (ac i i)
  have dis : Pairwise fun i j ↦ Disjoint (support (p i)) (support (p j)) := by
    intro i j ne
    rw [supp,supp,Set.disjoint_left]
    intro v vi vj
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at vi vj
    rcases vi with rfl | rfl <;> rcases vj with h | h
    · exact ne (congrArg Prod.snd (r.injective h))
    · exact ac _ _ h
    · exact ac _ _ h.symm
    · exact ne (congrArg Prod.snd (r.injective h))
  let b : Basis (Fin q) 𝔽₂ B := Module.finBasis 𝔽₂ B
  let F : Fin q → Fin m → 𝔽₂ := p ∘ Sum.inl
  let L := b.constr 𝔽₂ (fun i ↦ (⟨F i,gainBalancingAtLargeCliqueModel_aux_evenPair _ _⟩ : ev (Fin m)))
  let D := (ev (Fin m)).subtype.comp L
  have basis (i) : D (b i) = F i := by
    unfold D L
    rw [LinearMap.comp_apply,Basis.constr_basis]
    rfl
  have bound := (gainBalancingAtLargeCliqueModel_aux_pinBasis B b (a ∘ Sum.inl) (c ∘ Sum.inl) (fun _ ↦ ac _ _) D basis).trans low
  have even (e) : gainBalancingAtLargeCliqueModel_aux_contract B D e ∈ ev (Fin m) :=
    Submodule.add_mem _ (gainBalancingAtLargeCliqueModel_aux_evenPair _ _) (L e.2).property
  have all (u v : Fin m) (ne : u ≠ v) : ∃ e, gainBalancingAtLargeCliqueModel_aux_contract B D e = Cliques.pair u v := by
    refine ⟨(⟨(u,v),ne⟩,0),?_⟩
    change Cliques.pair u v + D 0 = _
    rw [map_zero,add_zero]
  obtain ⟨Y,size,fix⟩ := gainBalancingAtLargeCliqueModel_aux_correct _ even all bound
  have inside (i) : F i ∈ Y := by
    apply gainBalancingAtLargeCliqueModel_aux_count Y (F i) (fun j : Fin s ↦ p (.inr j))
    · intro j
      rw [supp,Set.ncard_pair (ac _ _)]
    · exact fun _ _ ne ↦ dis (Sum.inr_injective.ne ne)
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) size))
    intro j
    have hit := fix (⟨(a (.inr j),c (.inr j)), ac _ _⟩,b i)
    change ∃ u ∈ Y, ∃ z, ZeroOrPair z ∧ p (.inr j) + D (b i) = u + z at hit
    rwa [basis,add_comm (p _)] at hit
  have ind : LinearIndependent 𝔽₂ F := by
    apply Fintype.linearIndependent_iff.mpr
    intro l eq i
    have val := congrFun eq (a (.inl i))
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at val
    · simpa [F,p,Cliques.pair,Pi.single_apply,ac] using val
    intro j _ ne
    have off : a (.inl i) ∉ support (F j) := Set.disjoint_left.mp
      (dis (Sum.inl_injective.ne ne.symm)) (by rw [supp]; exact .inl rfl)
    rw [Pi.smul_apply,notMem_support.mp off,smul_zero]
  have le : Submodule.span 𝔽₂ (Set.range F) ≤ Y := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact inside i)
  have dim := (Submodule.finrank_mono le).trans size
  rw [finrank_span_eq_card ind,Fintype.card_fin] at dim
  exact dim

section

variable {g : ℕ} {U D : Type} (H : GainGraph (Cliques.Bits g) U D)

private def gainBalancingAtLargeCliqueModel_aux_Realized (S : Set U) (V : BinarySpace E) : Prop :=
  ∃ (P : Set E) (r : D → E),
    (∀ z ∈ Block.center V P, ∃ (p : U → 𝔽₂) (α : Cliques.Bits g →ₗ[𝔽₂] 𝔽₂),
       ∀ e, H.tail e ∈ S → H.head e ∈ S → z (r e) = p (H.tail e) + p (H.head e) + α (H.η e)) ∧
    ∀ (p : U → 𝔽₂) (α : Cliques.Bits g →ₗ[𝔽₂] 𝔽₂), ∃ z ∈ Block.center V P,
       ∀ e, H.tail e ∈ S → H.head e ∈ S → z (r e) = p (H.tail e) + p (H.head e) + α (H.η e)

private theorem gainBalancingAtLargeCliqueModel_aux_shiftRow (φ : U → Cliques.Bits g) (p : U → 𝔽₂)
    (α : Cliques.Bits g →ₗ[𝔽₂] 𝔽₂) (e : D) :
    p (H.tail e) + p (H.head e) + α (H.η e) =
      (p (H.tail e) + α (φ (H.tail e))) + (p (H.head e) + α (φ (H.head e))) + α (H.shift φ e) := by
  rw [GainGraph.shift,map_sub,map_add]
  have twice := CharTwo.add_self_eq_zero (α (φ (H.head e)))
  linear_combination -twice

private theorem gainBalancingAtLargeCliqueModel_aux_readComplete {m : ℕ} (B : BinarySpace (Fin g)) (V : BinarySpace E)
    (φ : U → Cliques.Bits g) (C : Fin m → Set U) (edge : gainBalancingAtLargeCliqueModel_aux_Edges B m → D)
    (apart : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (conn : ∀ i, ((H.graph {e | H.shift φ e = 0}).induce (C i)).Connected)
    (spec : ∀ a, H.tail (edge a) ∈ C a.1.val.1 ∧ H.head (edge a) ∈ C a.1.val.2 ∧
      H.shift φ (edge a) = a.2.val)
    (vis : gainBalancingAtLargeCliqueModel_aux_Realized H (⋃ i, C i) V) :
    layers (gainBalancingAtLargeCliqueModel_aux_complete B m) ≤ layers V := by
  obtain ⟨P,r,get,put⟩ := vis
  let R := {e | H.shift φ e = 0 ∧ ∃ i, H.tail e ∈ C i ∧ H.head e ∈ C i}
  have both (a) : H.tail (edge a) ∈ ⋃ i, C i ∧ H.head (edge a) ∈ ⋃ i, C i :=
    ⟨Set.mem_iUnion.mpr ⟨_,(spec a).1⟩,Set.mem_iUnion.mpr ⟨_,(spec a).2.1⟩⟩
  suffices Replication.copies (Block.center V (P ∪ r '' R)) (r ∘ edge) = gainBalancingAtLargeCliqueModel_aux_complete B m by
    rw [← this]
    exact Readout.copyFlags _ _ _
  ext y
  rw [Replication.mem_copies,gainBalancingAtLargeCliqueModel_aux_completeMem]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hz
    obtain ⟨p,α,val⟩ := get z (Wing.mem_center_iff.mpr ⟨mem,fun e he ↦ pin _ (.inl he)⟩)
    let q (v) := p v + α (φ v)
    have read (e) (ht : H.tail e ∈ ⋃ i, C i) (hh : H.head e ∈ ⋃ i, C i) :
        z (r e) = q (H.tail e) + q (H.head e) + α (H.shift φ e) :=
      (val e ht hh).trans (gainBalancingAtLargeCliqueModel_aux_shiftRow H φ p α e)
    have constant (i) {u v} (hu : u ∈ C i) (hv : v ∈ C i) : q v = q u := by
      have step (e) (ht : H.tail e ∈ C i) (hh : H.head e ∈ C i) (h : H.shift φ e = 0) :
          q (H.tail e) = q (H.head e) := by
        have eq := read e (Set.mem_iUnion.mpr ⟨_,ht⟩) (Set.mem_iUnion.mpr ⟨_,hh⟩)
        rw [pin _ (.inr ⟨e,⟨h,i,ht,hh⟩,rfl⟩),h,map_zero,add_zero,← CharTwo.sub_eq_add] at eq
        exact sub_eq_zero.mp eq.symm
      obtain ⟨b,T,sub,path⟩ := (geelenGerards_aux_conn _).mp (conn i) |>.2 u hu v hv
      apply geelenGerards_aux_Paths.follow path sub (L := {x | q x = q u}) rfl
      intro x y l hx hy adj prev
      change q y = _
      refine Eq.trans ?_ prev
      rcases adj.2 with ⟨e,h,rfl,rfl⟩|⟨e,h,rfl,rfl⟩
      · exact (step _ hx hy h).symm
      exact step _ hy hx h
    choose u hu using fun i ↦ ((geelenGerards_aux_conn _).mp (conn i)).1
    refine ⟨q ∘ u,α,fun a ↦ ?_⟩
    change z (r (edge a)) = _
    rw [read _ (both a).1 (both a).2,constant _ (hu _) (spec a).1,
      constant _ (hu _) (spec a).2.1,(spec a).2.2]
    rfl
  rintro ⟨q,α,val⟩
  let p (x : U) := if h : ∃ i, x ∈ C i then q h.choose else 0
  have inside (i) {x} (hx : x ∈ C i) : p x = q i := by
    have h : ∃ i, x ∈ C i := ⟨i,hx⟩
    have eq : h.choose = i :=
      Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (apart ne) h.choose_spec hx
    exact (dite_eq_left h).trans (congrArg q eq)
  obtain ⟨z,hz,read⟩ := put (fun x ↦ p x + α (φ x)) α
  have eval (e) (ht : H.tail e ∈ ⋃ i, C i) (hh : H.head e ∈ ⋃ i, C i) :
      z (r e) = p (H.tail e) + p (H.head e) + α (H.shift φ e) := by
    rw [read e ht hh,GainGraph.shift,map_sub,map_add,CharTwo.sub_eq_add]
    abel
  obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hz
  refine ⟨z,Wing.mem_center_iff.mpr ⟨mem,?_⟩,funext fun a ↦ ?_⟩
  · rintro _ (h|⟨e,⟨he,i,ht,hh⟩,rfl⟩)
    · exact pin _ h
    rw [eval _ (Set.mem_iUnion.mpr ⟨_,ht⟩) (Set.mem_iUnion.mpr ⟨_,hh⟩),he,map_zero,
      inside _ ht,inside _ hh,CharTwo.add_self_eq_zero,zero_add]
  change z (r (edge a)) = _
  rw [eval _ (both a).1 (both a).2,inside _ (spec a).1,inside _ (spec a).2.1,
    (spec a).2.2,val]

end

section

open GraphicFrames

variable {g : ℕ} (F : Frame E Θ) (η : E → Cliques.Bits g)
    (i : gainBalancingAtLargeCliqueModel_aux_Active F) (w : gainBalancingAtLargeCliqueModel_aux_Pick F η i.val)

private abbrev gainBalancingAtLargeCliqueModel_aux_live (u : Θ) := u ∈ F.T i.val ∧ gainBalancingAtLargeCliqueModel_aux_src F i ≠ .inl u

private def gainBalancingAtLargeCliqueModel_aux_slot (u : Θ) (hu : gainBalancingAtLargeCliqueModel_aux_live F i u) : Cell F.F i.val :=
  (w.keep u hu.1).choose

private def gainBalancingAtLargeCliqueModel_aux_pin : Set (Cell F.F i.val) :=
  {e | e ∈ w.pool ∧ ∀ u (hu : gainBalancingAtLargeCliqueModel_aux_live F i u), gainBalancingAtLargeCliqueModel_aux_slot F η i w u hu ≠ e}

private theorem gainBalancingAtLargeCliqueModel_aux_slots {u v : Θ} (hu : gainBalancingAtLargeCliqueModel_aux_live F i u) (hv : gainBalancingAtLargeCliqueModel_aux_live F i v)
    (eq : gainBalancingAtLargeCliqueModel_aux_slot F η i w u hu = gainBalancingAtLargeCliqueModel_aux_slot F η i w v hv) : u = v := by
  by_contra ne
  have size : 3 ≤ (F.T i.val).ncard := by
    by_cases star : (F.T i.val).ncard = 3
    · exact star.ge
    have root : gainBalancingAtLargeCliqueModel_aux_src F i = .inl i.property.choose := dite_eq_right star
    have ru : i.property.choose ≠ u := fun e ↦ hu.2 (root.trans (congrArg Sum.inl e))
    have rv : i.property.choose ≠ v := fun e ↦ hv.2 (root.trans (congrArg Sum.inl e))
    have sub : ({i.property.choose,u,v} : Set Θ) ⊆ F.T i.val :=
      Set.insert_subset i.property.choose_spec (Set.insert_subset hu.1 (Set.singleton_subset_iff.mpr hv.1))
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_insert_of_notMem (by simp [ru,rv]),Set.ncard_pair ne] at le
    exact le
  obtain ⟨a,ha,out⟩ : ∃ a ∈ F.T i.val, a ∉ ({u,v} : Set Θ) := by
    by_contra! h
    have le := Set.ncard_le_ncard (show F.T i.val ⊆ {u,v} from fun _ he ↦ h _ he)
    rw [Set.ncard_pair ne] at le
    omega
  have ua : u ≠ a := fun e ↦ out (.inl e.symm)
  have va : v ≠ a := fun e ↦ out (.inr e.symm)
  obtain ⟨z,hz,val⟩ := w.full u hu.1 a ha ua
  have h : reading F.F i.val z u = reading F.F i.val z v :=
    ((w.keep u hu.1).choose_spec.2 z hz).symm.trans
      ((congrArg z eq).trans ((w.keep v hv.1).choose_spec.2 z hz))
  simp [val,Cliques.pair,ua,va,Ne.symm ne] at h

private def gainBalancingAtLargeCliqueModel_aux_draw (a : Θ → 𝔽₂) (e : Cell F.F i.val) : 𝔽₂ :=
  ∑ u, if hu : gainBalancingAtLargeCliqueModel_aux_live F i u then if gainBalancingAtLargeCliqueModel_aux_slot F η i w u hu = e then a u else 0 else 0

private theorem gainBalancingAtLargeCliqueModel_aux_drawAt (a : Θ → 𝔽₂) {u : Θ} (hu : gainBalancingAtLargeCliqueModel_aux_live F i u) :
    gainBalancingAtLargeCliqueModel_aux_draw F η i w a (gainBalancingAtLargeCliqueModel_aux_slot F η i w u hu) = a u := by
  unfold gainBalancingAtLargeCliqueModel_aux_draw
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _),dite_eq_left hu,ite_eq_left rfl]
  intro v _ ne
  split
  next hv => exact ite_eq_right (fun h ↦ ne (gainBalancingAtLargeCliqueModel_aux_slots F η i w hv hu h))
  rfl

private theorem gainBalancingAtLargeCliqueModel_aux_drawOff (a : Θ → 𝔽₂) {e} (he : e ∈ gainBalancingAtLargeCliqueModel_aux_pin F η i w) :
    gainBalancingAtLargeCliqueModel_aux_draw F η i w a e = 0 := by
  apply Finset.sum_eq_zero
  intro u _
  split
  next hu => exact ite_eq_right (he.2 u hu)
  rfl

private theorem gainBalancingAtLargeCliqueModel_aux_drawSum (a : Θ → 𝔽₂)
    (off : ∀ u ∈ F.T i.val, gainBalancingAtLargeCliqueModel_aux_src F i = .inl u → a u = 0)
    (connected : F.Connected)
    {z} (hz : z ∈ gainBalancingAtLargeCliqueModel_aux_space F i.val w.pool) :
    gainBalancingAtLargeCliqueModel_aux_draw F η i w a ⬝ᵥ z = a ⬝ᵥ reading F.F i.val z := by
  have mem := (gainBalancingAtLargeCliqueModel_aux_readings F i.val connected).1.le
    (Submodule.mem_map_of_mem (Wing.mem_center_iff.mp hz).1)
  have sub := (gainBalancingAtLargeCliqueModel_aux_even.mp mem).1
  simp only [dotProduct,gainBalancingAtLargeCliqueModel_aux_draw,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : gainBalancingAtLargeCliqueModel_aux_live F i u
  · simp only [dite_eq_left hu,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true]
    rw [gainBalancingAtLargeCliqueModel_aux_slot,(w.keep u hu.1).choose_spec.2 z hz]
  simp only [dite_eq_right hu,zero_mul,Finset.sum_const_zero]
  by_cases h : u ∈ F.T i.val
  · rw [off u h (Classical.byContradiction fun ne ↦ hu ⟨h,ne⟩),zero_mul]
  rw [notMem_support.mp (fun he ↦ h (sub he)),mul_zero]

end

section

open GraphicFrames

variable {g : ℕ} (F : Frame E Θ) (η : E → Cliques.Bits g)
    (i : gainBalancingAtLargeCliqueModel_aux_Active F) (w : gainBalancingAtLargeCliqueModel_aux_Pick F η i.val)

private abbrev gainBalancingAtLargeCliqueModel_aux_lift (e : E) := (F.F.column e, η e)

private def gainBalancingAtLargeCliqueModel_aux_visible (β : (F.Ambient × Cliques.Bits g) →ₗ[𝔽₂] 𝔽₂) :
    (Θ → 𝔽₂) →ₗ[𝔽₂] 𝔽₂ :=
  β.comp (((LinearMap.inl 𝔽₂ _ _).prod w.gain))

private theorem gainBalancingAtLargeCliqueModel_aux_evaluate (β : (F.Ambient × Cliques.Bits g) →ₗ[𝔽₂] 𝔽₂)
    {z} (hz : z ∈ gainBalancingAtLargeCliqueModel_aux_space F i.val w.pool) :
    (fun e : Cell F.F i.val ↦ β (gainBalancingAtLargeCliqueModel_aux_lift F η e.val)) ⬝ᵥ z =
      gainBalancingAtLargeCliqueModel_aux_visible F η i w β (reading F.F i.val z) := by
  rw [← gainBalancingAtLargeCliqueModel_aux_eval]
  change β (columnSum (fun e : Cell F.F i.val ↦ gainBalancingAtLargeCliqueModel_aux_lift F η e.val) z) =
    β ((reading F.F i.val z,0),w.gain (reading F.F i.val z))
  rw [w.value z hz]
  obtain ⟨S,cell,rfl⟩ := gainBalancingAtLargeCliqueModel_aux_subsetWord F i.val z
  have dep := (gainBalancingAtLargeCliqueModel_aux_dep F i.val cell).mp (Wing.mem_center_iff.mp hz).1
  rw [gainBalancingAtLargeCliqueModel_aux_sumWord F i.val (gainBalancingAtLargeCliqueModel_aux_lift F η) cell,gainBalancingAtLargeCliqueModel_aux_trace F i.val cell,gainBalancingAtLargeCliqueModel_aux_sumWord F i.val η cell]
  congr 1
  apply Prod.ext
  · apply Prod.ext
    · rw [Prod.fst_sum]
    rw [Prod.fst_sum,Prod.snd_sum]
    exact dep
  rw [Prod.snd_sum]

private def gainBalancingAtLargeCliqueModel_aux_pull (z : E → 𝔽₂) (u : Θ) : 𝔽₂ :=
  if h : gainBalancingAtLargeCliqueModel_aux_live F i u then z (gainBalancingAtLargeCliqueModel_aux_slot F η i w u h).val else 0

private theorem gainBalancingAtLargeCliqueModel_aux_pullPair (connected : F.Connected)
    (β : (F.Ambient × Cliques.Bits g) →ₗ[𝔽₂] 𝔽₂) (z : E → 𝔽₂)
    (val : ∀ e, z e = β (gainBalancingAtLargeCliqueModel_aux_lift F η e)) (off : ∀ e ∈ gainBalancingAtLargeCliqueModel_aux_pin F η i w, z e.val = 0)
    {u v : Θ} (hu : u ∈ F.T i.val) (hv : v ∈ F.T i.val) :
    gainBalancingAtLargeCliqueModel_aux_pull F η i w z u + gainBalancingAtLargeCliqueModel_aux_pull F η i w z v = gainBalancingAtLargeCliqueModel_aux_visible F η i w β (Cliques.pair u v) := by
  by_cases ne : u = v
  · subst v
    change _ = gainBalancingAtLargeCliqueModel_aux_visible F η i w β (Relations.pair u u)
    rw [Relations.self_pair,map_zero,CharTwo.add_self_eq_zero]
  let a := gainBalancingAtLargeCliqueModel_aux_pull F η i w z
  have rep (e) (he : e ∈ w.pool) : gainBalancingAtLargeCliqueModel_aux_draw F η i w a e = β (gainBalancingAtLargeCliqueModel_aux_lift F η e.val) := by
    rw [← val]
    by_cases pin : ∀ u (h : gainBalancingAtLargeCliqueModel_aux_live F i u), gainBalancingAtLargeCliqueModel_aux_slot F η i w u h ≠ e
    · rw [gainBalancingAtLargeCliqueModel_aux_drawOff F η i w a ⟨he,pin⟩,off _ ⟨he,pin⟩]
    push Not at pin
    obtain ⟨x,h,rfl⟩ := pin
    rw [gainBalancingAtLargeCliqueModel_aux_drawAt F η i w a h]
    exact dite_eq_left h
  obtain ⟨x,hx,eq⟩ := w.full u hu v hv ne
  have same : gainBalancingAtLargeCliqueModel_aux_draw F η i w a ⬝ᵥ x = (fun e : Cell F.F i.val ↦ β (gainBalancingAtLargeCliqueModel_aux_lift F η e.val)) ⬝ᵥ x := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e ∈ w.pool
    · rw [rep _ he]
    rw [(Wing.mem_center_iff.mp hx).2 _ he,mul_zero,mul_zero]
  have kill (y) (_ : y ∈ F.T i.val) (h : gainBalancingAtLargeCliqueModel_aux_src F i = .inl y) : a y = 0 :=
    dite_eq_right (fun b ↦ b.2 h)
  rw [gainBalancingAtLargeCliqueModel_aux_drawSum F η i w a kill connected hx,gainBalancingAtLargeCliqueModel_aux_evaluate F η i w β hx,eq] at same
  rw [← same,Cliques.pair,dotProduct_add,dotProduct_single,dotProduct_single,mul_one,mul_one]

private theorem gainBalancingAtLargeCliqueModel_aux_extendCell (connected : F.Connected)
    (β : (F.Ambient × Cliques.Bits g) →ₗ[𝔽₂] 𝔽₂) (c : 𝔽₂)
    (a : Θ → 𝔽₂) (ha : ∀ u, a u = c + gainBalancingAtLargeCliqueModel_aux_visible F η i w β (Pi.single u 1))
    (off : ∀ u ∈ F.T i.val, gainBalancingAtLargeCliqueModel_aux_src F i = .inl u → a u = 0) :
    ∃ q : Cliques.Bits (F.F.dim i.val) →ₗ[𝔽₂] 𝔽₂, ∀ e ∈ w.pool,
      β (gainBalancingAtLargeCliqueModel_aux_lift F η e.val) + q (F.priv e.val i.val) = gainBalancingAtLargeCliqueModel_aux_draw F η i w a e := by
  let _ : DecidableEq (Cell F.F i.val) := Classical.typeDecidableEq _
  let L := gainBalancingAtLargeCliqueModel_aux_visible F η i w β
  let d := gainBalancingAtLargeCliqueModel_aux_draw F η i w a - (fun e : Cell F.F i.val ↦ β (gainBalancingAtLargeCliqueModel_aux_lift F η e.val))
  let pr (e : Cell F.F i.val) := F.priv e.val i.val
  let A : BinarySpace (Cell F.F i.val) := Block.center ⊤ w.poolᶜ
  have kill (z) (hz : z ∈ A) (zero : combination pr z = 0) :
      (dotProductBilin 𝔽₂ 𝔽₂ d) z = 0 := by
    have dep : z ∈ gainBalancingAtLargeCliqueModel_aux_space F i.val w.pool := Wing.mem_center_iff.mpr
      ⟨LinearMap.mem_ker.mpr zero,(Wing.mem_center_iff.mp hz).2⟩
    change d ⬝ᵥ z = 0
    unfold d
    rw [sub_dotProduct,gainBalancingAtLargeCliqueModel_aux_evaluate F η i w β dep,
      gainBalancingAtLargeCliqueModel_aux_drawSum F η i w a off connected dep,sub_eq_zero]
    let y := reading F.F i.val z
    have even : ∑ u, y u = 0 := by
      have mem := (gainBalancingAtLargeCliqueModel_aux_readings F i.val connected).1.le
        (Submodule.mem_map_of_mem (Wing.mem_center_iff.mp dep).1)
      simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using LinearMap.mem_ker.mp mem.1
    have recov : ∑ u, y u • (Pi.single u 1 : Θ → 𝔽₂) = y := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    have eq := congrArg L recov
    rw [map_sum] at eq
    change a ⬝ᵥ y = L y
    rw [dotProduct_comm]
    simp only [dotProduct,ha,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,even,zero_mul,zero_add]
    simpa only [map_smul,smul_eq_mul] using eq
  obtain ⟨q,hq⟩ := gainBalancingAtLargeCliqueModel_aux_factor A (combination pr) (dotProductBilin 𝔽₂ 𝔽₂ d) kill
  refine ⟨q,fun e he ↦ ?_⟩
  have h := hq (Pi.single e 1) (Wing.mem_center_iff.mpr ⟨Submodule.mem_top,fun j hj ↦
    Pi.single_eq_of_ne (show j ≠ e from fun h ↦ hj (h.symm ▸ he)) _⟩)
  have value : q (F.priv e.val i.val) = d ⬝ᵥ Pi.single e 1 :=
    (congrArg q (combination_single pr e)).symm.trans h
  unfold d at value
  rw [dotProduct_single,mul_one,Pi.sub_apply] at value
  rw [value,add_sub_cancel]

end

section

open GraphicFrames

variable {g : ℕ} (F : Frame E Θ) (η : E → Cliques.Bits g)
    (x : ∀ i : gainBalancingAtLargeCliqueModel_aux_Active F, gainBalancingAtLargeCliqueModel_aux_Pick F η i.val) (connected : F.Connected)

private def gainBalancingAtLargeCliqueModel_aux_pins (S : Set (Nodes F.T)) : Set E :=
  {e | ∃ i : gainBalancingAtLargeCliqueModel_aux_Active F, gainBalancingAtLargeCliqueModel_aux_src F i ∈ S ∧ ∃ a ∈ gainBalancingAtLargeCliqueModel_aux_pin F η i (x i), a.val = e}

private def gainBalancingAtLargeCliqueModel_aux_ret (e : gainBalancingAtLargeCliqueModel_aux_Arm F) : E :=
  (gainBalancingAtLargeCliqueModel_aux_slot F η e.val.1 (x e.val.1) e.val.2 e.property).val

private theorem gainBalancingAtLargeCliqueModel_aux_takeRows (S : Set (Nodes F.T))
    (β : (F.Ambient × Cliques.Bits g) →ₗ[𝔽₂] 𝔽₂) (z : E → 𝔽₂)
    (val : ∀ e, z e = β (gainBalancingAtLargeCliqueModel_aux_lift F η e)) (off : ∀ e ∈ gainBalancingAtLargeCliqueModel_aux_pins F η x S, z e = 0)
    (conn : F.Connected) :
    let H := (gainBalancingAtLargeCliqueModel_aux_arms F η conn).net x
    ∃ (p : Nodes F.T → 𝔽₂) (α : Cliques.Bits g →ₗ[𝔽₂] 𝔽₂),
      ∀ e, H.tail e ∈ S → H.head e ∈ S → z (gainBalancingAtLargeCliqueModel_aux_ret F η x e) =
        p (H.tail e) + p (H.head e) + α (H.η e) := by
  let L i := gainBalancingAtLargeCliqueModel_aux_visible F η i (x i) β
  let a i := gainBalancingAtLargeCliqueModel_aux_pull F η i (x i) z
  let atCenter (i : gainBalancingAtLargeCliqueModel_aux_Active F) := a i i.property.choose + L i (Pi.single i.property.choose 1)
  let star (j : {c // (F.T c).ncard = 3}) :=
    if h : (F.T j.val).Nonempty then atCenter ⟨j.val,h⟩ else 0
  let b (u : Θ) := β ((Pi.single u 1,0),0)
  let α := β.comp (LinearMap.inr 𝔽₂ F.Ambient (Cliques.Bits g))
  refine ⟨Sum.elim b star,α,?_⟩
  rintro ⟨⟨i,u⟩,hu,ne⟩ inside _
  let r := i.property.choose
  have pair : a i r + a i u = L i (Cliques.pair r u) :=
    gainBalancingAtLargeCliqueModel_aux_pullPair F η i (x i) conn β z val (fun e he ↦ off _ ⟨i,inside,e,he,rfl⟩)
      i.property.choose_spec hu
  have eq : z (gainBalancingAtLargeCliqueModel_aux_slot F η i (x i) u ⟨hu,ne⟩).val = a i u := by
    unfold a gainBalancingAtLargeCliqueModel_aux_pull
    rw [dite_eq_left (show gainBalancingAtLargeCliqueModel_aux_live F i u from ⟨hu,ne⟩)]
  change z (gainBalancingAtLargeCliqueModel_aux_slot F η i (x i) u ⟨hu,ne⟩).val =
    Sum.elim b star (gainBalancingAtLargeCliqueModel_aux_src F i) + b u + α ((x i).gain (gainBalancingAtLargeCliqueModel_aux_label F i u))
  rw [eq]
  by_cases h : (F.T i.val).ncard = 3
  · have root : Sum.elim b star (gainBalancingAtLargeCliqueModel_aux_src F i) = atCenter i := by
      rw [gainBalancingAtLargeCliqueModel_aux_src,dite_eq_left h]
      exact dite_eq_left i.property
    have one : L i (Pi.single u 1) = b u + α ((x i).gain (Pi.single u 1)) := by
      change β ((Pi.single u 1,0),(x i).gain (Pi.single u 1)) = β ((Pi.single u 1,0),0) + β (0,(x i).gain (Pi.single u 1))
      rw [← map_add]
      simp
    rw [root,gainBalancingAtLargeCliqueModel_aux_label,ite_eq_left h,add_assoc,← one]
    change _ = a i r + L i (Pi.single r 1) + L i (Pi.single u 1)
    rw [add_assoc,← map_add,← show a i r + a i u = L i (Pi.single r 1 + Pi.single u 1) from pair,
      ← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have root : gainBalancingAtLargeCliqueModel_aux_src F i = .inl r := dite_eq_right h
  have zero : a i r = 0 := dite_eq_right (fun t ↦ t.2 root)
  rw [zero,zero_add] at pair
  rw [pair,gainBalancingAtLargeCliqueModel_aux_label,ite_eq_right h,root]
  change β ((Cliques.pair r u,0),(x i).gain (Cliques.pair r u)) =
    β ((Pi.single r 1,0),0) + β ((Pi.single u 1,0),0) + β (0,(x i).gain (Cliques.pair r u))
  rw [← map_add,← map_add]
  simp [Cliques.pair]

end

section

open GraphicFrames

variable {g : ℕ} (F : Frame E Θ) (η : E → Cliques.Bits g)
    (x : ∀ i : gainBalancingAtLargeCliqueModel_aux_Active F, gainBalancingAtLargeCliqueModel_aux_Pick F η i.val) (connected : F.Connected)

private theorem gainBalancingAtLargeCliqueModel_aux_giveRows (p : Nodes F.T → 𝔽₂) (α : Cliques.Bits g →ₗ[𝔽₂] 𝔽₂)
    (conn : F.Connected) :
    let H := (gainBalancingAtLargeCliqueModel_aux_arms F η conn).net x
    ∃ β : (F.Ambient × Cliques.Bits g) →ₗ[𝔽₂] 𝔽₂,
      (∀ y γ, β ((y,0),γ) = (p ∘ Sum.inl) ⬝ᵥ y + α γ) ∧
      (∀ S, ∀ e ∈ gainBalancingAtLargeCliqueModel_aux_pins F η x S, β (gainBalancingAtLargeCliqueModel_aux_lift F η e) = 0) ∧
      ∀ e, β (gainBalancingAtLargeCliqueModel_aux_lift F η (gainBalancingAtLargeCliqueModel_aux_ret F η x e)) = p (H.tail e) + p (H.head e) + α (H.η e) := by
  let l : (Θ → 𝔽₂) →ₗ[𝔽₂] 𝔽₂ := dotProductBilin 𝔽₂ 𝔽₂ (p ∘ Sum.inl)
  let b : (F.Ambient × Cliques.Bits g) →ₗ[𝔽₂] 𝔽₂ :=
    (l.comp (LinearMap.fst _ _ _)).coprod α
  let a (i : gainBalancingAtLargeCliqueModel_aux_Active F) (u : Θ) :=
    p (gainBalancingAtLargeCliqueModel_aux_src F i) + p (.inl u) + α ((x i).gain (gainBalancingAtLargeCliqueModel_aux_label F i u))
  let c (i : gainBalancingAtLargeCliqueModel_aux_Active F) := p (gainBalancingAtLargeCliqueModel_aux_src F i) +
    if (F.T i.val).ncard = 3 then 0 else α ((x i).gain (Pi.single i.property.choose 1))
  have form (i u) : a i u = c i + gainBalancingAtLargeCliqueModel_aux_visible F η i (x i) b (Pi.single u 1) := by
    have h : gainBalancingAtLargeCliqueModel_aux_visible F η i (x i) b (Pi.single u 1) =
        p (.inl u) + α ((x i).gain (Pi.single u 1)) := by
      change (p ∘ Sum.inl) ⬝ᵥ (Pi.single u 1 : Θ → 𝔽₂) + _ = _
      rw [dotProduct_single,mul_one]
      rfl
    rw [h]
    unfold a c gainBalancingAtLargeCliqueModel_aux_label
    split
    · rw [add_zero,add_assoc]
    rw [Cliques.pair,map_add,map_add]
    abel
  have off (i u) (_ : u ∈ F.T i.val) (h : gainBalancingAtLargeCliqueModel_aux_src F i = .inl u) : a i u = 0 := by
    by_cases star : (F.T i.val).ncard = 3
    · simp [gainBalancingAtLargeCliqueModel_aux_src,star] at h
    have eq : i.property.choose = u := Sum.inl.inj ((dite_eq_right star).symm.trans h)
    rw [show a i u = p (gainBalancingAtLargeCliqueModel_aux_src F i) + p (.inl u) + α ((x i).gain (gainBalancingAtLargeCliqueModel_aux_label F i u)) from rfl,
      h,CharTwo.add_self_eq_zero,gainBalancingAtLargeCliqueModel_aux_label,ite_eq_right star,eq]
    change 0 + α ((x i).gain (Relations.pair u u)) = 0
    rw [Relations.self_pair,map_zero,map_zero,zero_add]
  choose q val using fun i ↦ gainBalancingAtLargeCliqueModel_aux_extendCell F η i (x i) conn b (c i) (a i) (form i) (off i)
  let Q (i : gainBalancingAtLargeCliqueModel_aux_Active F) : (F.Ambient × Cliques.Bits g) →ₗ[𝔽₂] 𝔽₂ :=
    (q i).comp ((LinearMap.proj i.val).comp
      ((LinearMap.snd _ _ _).comp (LinearMap.fst _ _ _)))
  let β := b + ∑ i, Q i
  have eval (i : gainBalancingAtLargeCliqueModel_aux_Active F) (e : Cell F.F i.val) (he : e ∈ (x i).pool) :
      β (gainBalancingAtLargeCliqueModel_aux_lift F η e.val) = gainBalancingAtLargeCliqueModel_aux_draw F η i (x i) (a i) e := by
    rw [← val i e he]
    unfold β
    rw [LinearMap.add_apply,LinearMap.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rfl
    intro j _ ne
    change q j ((F.F.column e.val).2 j.val) = 0
    rw [F.F.privatePart _ _ (by rw [e.property]; exact Subtype.val_injective.ne (Ne.symm ne)),map_zero]
  refine ⟨β,?_,?_,?_⟩
  · intro y γ
    unfold β
    rw [LinearMap.add_apply,LinearMap.sum_apply,Finset.sum_eq_zero,add_zero]
    · rfl
    intro i _
    exact map_zero (q i)
  · rintro S _ ⟨i,_,e,he,rfl⟩
    rw [eval i e he.1,gainBalancingAtLargeCliqueModel_aux_drawOff F η i (x i) _ he]
  intro e
  let i := e.val.1
  let u := e.val.2
  exact (eval i _ ((x i).keep u e.property.1).choose_spec.1).trans
    (gainBalancingAtLargeCliqueModel_aux_drawAt F η i (x i) (a i) (u := u) e.property)

end

section

open GraphicFrames

variable {g : ℕ} (F : Frame E Θ) (η : E → Cliques.Bits g)
    (x : ∀ i : gainBalancingAtLargeCliqueModel_aux_Active F, gainBalancingAtLargeCliqueModel_aux_Pick F η i.val) (connected : F.Connected)

private def gainBalancingAtLargeCliqueModel_aux_used (S : Set (Nodes F.T)) : Set E :=
  gainBalancingAtLargeCliqueModel_aux_pins F η x S ∪ gainBalancingAtLargeCliqueModel_aux_ret F η x ''
    {e | gainBalancingAtLargeCliqueModel_aux_src F e.val.1 ∈ S ∧ Sum.inl e.val.2 ∈ S}

private abbrev gainBalancingAtLargeCliqueModel_aux_part (S : Set (Nodes F.T)) :=
  columnSpan (gainBalancingAtLargeCliqueModel_aux_lift F η) (gainBalancingAtLargeCliqueModel_aux_used F η x S)

private theorem gainBalancingAtLargeCliqueModel_aux_realize (S : Set (Nodes F.T)) (V : BinarySpace E)
    (K : Submodule 𝔽₂ (F.Ambient × Cliques.Bits g))
    (rep : RepresentsMod (gainBalancingAtLargeCliqueModel_aux_lift F η) K V)
    (clear : Disjoint (gainBalancingAtLargeCliqueModel_aux_part F η x S) K) :
    gainBalancingAtLargeCliqueModel_aux_Realized ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).net x) S V := by
  refine ⟨gainBalancingAtLargeCliqueModel_aux_pins F η x S,gainBalancingAtLargeCliqueModel_aux_ret F η x,?_,?_⟩
  · intro z hz
    obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hz
    obtain ⟨β,_,val⟩ := (rep _).mp mem
    exact gainBalancingAtLargeCliqueModel_aux_takeRows F η x S β z val off connected
  intro p α
  obtain ⟨β,_,off,val⟩ := gainBalancingAtLargeCliqueModel_aux_giveRows F η x p α connected
  have kill (y) (hy : y ∈ gainBalancingAtLargeCliqueModel_aux_part F η x S) (zero : K.mkQ y = 0) : β y = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at zero
    rw [Submodule.disjoint_def.mp clear y hy zero,map_zero]
  obtain ⟨l,hl⟩ := gainBalancingAtLargeCliqueModel_aux_factor _ K.mkQ β kill
  have agree (e) (he : e ∈ gainBalancingAtLargeCliqueModel_aux_used F η x S) : l (K.mkQ (gainBalancingAtLargeCliqueModel_aux_lift F η e)) = β (gainBalancingAtLargeCliqueModel_aux_lift F η e) :=
    hl _ (Submodule.subset_span ⟨e,he,rfl⟩)
  let z e := l (K.mkQ (gainBalancingAtLargeCliqueModel_aux_lift F η e))
  have mem : z ∈ V := by
    refine (rep z).mpr ⟨l.comp K.mkQ,?_,fun _ ↦ rfl⟩
    intro y hy
    rw [LinearMap.mem_ker,LinearMap.comp_apply,show K.mkQ y = 0 by rwa [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero],map_zero]
  exact ⟨z,Wing.mem_center_iff.mpr ⟨mem,fun e he ↦ (agree e (.inl he)).trans (off S e he)⟩,
    fun e ht hh ↦ (agree _ (.inr ⟨e,⟨ht,hh⟩,rfl⟩)).trans (val e)⟩

private theorem gainBalancingAtLargeCliqueModel_aux_privateSupport {S : Set (Nodes F.T)} {y} (hy : y ∈ gainBalancingAtLargeCliqueModel_aux_part F η x S)
    (c : F.C) (nz : y.1.2 c ≠ 0) :
    ∃ i : gainBalancingAtLargeCliqueModel_aux_Active F, i.val = c ∧ gainBalancingAtLargeCliqueModel_aux_src F i ∈ S := by
  by_contra miss
  let l : (F.Ambient × Cliques.Bits g) →ₗ[𝔽₂] Cliques.Bits (F.F.dim c) :=
    (LinearMap.proj c).comp ((LinearMap.snd _ _ _).comp (LinearMap.fst _ _ _))
  have sub : gainBalancingAtLargeCliqueModel_aux_part F η x S ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply F.F.privatePart
    intro eq
    rcases he with ⟨i,hi,a,_,rfl⟩ | ⟨d,hd,rfl⟩
    · exact miss ⟨i,a.property.symm.trans eq,hi⟩
    exact miss ⟨d.val.1,(gainBalancingAtLargeCliqueModel_aux_slot F η d.val.1 (x d.val.1) d.val.2 d.property).property.symm.trans eq,hd.1⟩
  exact nz (LinearMap.mem_ker.mp (sub hy))

include connected in
private theorem gainBalancingAtLargeCliqueModel_aux_publicSupport {S : Set (Nodes F.T)} {y} (hy : y ∈ gainBalancingAtLargeCliqueModel_aux_part F η x S)
    (priv : y.1.2 = 0) (u : Θ) (nz : y.1.1 u ≠ 0) : Sum.inl u ∈ S := by
  by_contra miss
  let p : Nodes F.T → 𝔽₂ := Pi.single (.inl u) 1
  obtain ⟨β,form,off,val⟩ := gainBalancingAtLargeCliqueModel_aux_giveRows F η x p 0 connected
  have vanish (v : Nodes F.T) (hv : v ∈ S) : p v = 0 :=
    Pi.single_eq_of_ne (show v ≠ .inl u from fun e ↦ miss (e ▸ hv)) _
  have sub : gainBalancingAtLargeCliqueModel_aux_part F η x S ≤ LinearMap.ker β := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    apply LinearMap.mem_ker.mpr
    rcases he with he | ⟨e,he,rfl⟩
    · exact off S e he
    rw [val,LinearMap.zero_apply,add_zero]
    change p (gainBalancingAtLargeCliqueModel_aux_src F e.val.1) + p (.inl e.val.2) = 0
    rw [vanish _ he.1,vanish _ he.2,zero_add]
  have h : β ((y.1.1,y.1.2),y.2) = 0 := LinearMap.mem_ker.mp (sub hy)
  have eq : p ∘ Sum.inl = Pi.single u 1 := by
    funext v
    simp [p,Pi.single_apply]
  rw [priv,form,eq,single_dotProduct,one_mul,LinearMap.zero_apply,add_zero] at h
  exact nz h

include connected in
private theorem gainBalancingAtLargeCliqueModel_aux_separate {I : Type} [Fintype I] (S : I → Set (Nodes F.T))
    (apart : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (y : I → F.Ambient × Cliques.Bits g)
    (mem : ∀ i, y i ∈ gainBalancingAtLargeCliqueModel_aux_part F η x (S i)) (zero : ∑ i, y i = 0) :
    ∀ i, (y i).1 = 0 := by
  have priv (i) : (y i).1.2 = 0 := by
    funext c
    by_contra nz
    obtain ⟨a,eq,here⟩ := gainBalancingAtLargeCliqueModel_aux_privateSupport F η x (mem i) c nz
    have h := congrArg (fun v : F.Ambient × Cliques.Bits g ↦ v.1.2 c) zero
    simp only [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply] at h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
    · exact nz h
    intro j _ ne
    by_contra nonzero
    obtain ⟨b,beq,there⟩ := gainBalancingAtLargeCliqueModel_aux_privateSupport F η x (mem j) c nonzero
    have same : a = b := Subtype.ext (eq.trans beq.symm)
    exact Set.disjoint_left.mp (apart ne) there (same ▸ here)
  intro i
  refine Prod.ext ?_ (priv i)
  funext u
  by_contra nz
  have here := gainBalancingAtLargeCliqueModel_aux_publicSupport F η x connected (mem i) (priv i) u nz
  have h := congrArg (fun v : F.Ambient × Cliques.Bits g ↦ v.1.1 u) zero
  simp only [Prod.fst_sum,Finset.sum_apply,Prod.fst_zero,Pi.zero_apply] at h
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
  · exact nz h
  intro j _ ne
  by_contra nonzero
  have there := gainBalancingAtLargeCliqueModel_aux_publicSupport F η x connected (mem j) (priv j) u nonzero
  exact Set.disjoint_left.mp (apart ne) there here

end

private theorem gainBalancingAtLargeCliqueModel_aux_avoid {g t : ℕ} (F : Frame E Θ) (η : E → Cliques.Bits g)
    (connected : F.Connected) (x : ∀ i : gainBalancingAtLargeCliqueModel_aux_Active F, gainBalancingAtLargeCliqueModel_aux_Pick F η i.val)
    (S : Fin (t+1) → Set (Nodes F.T)) (apart : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (V : BinarySpace E) (gain : F.Gained V η t) :
    ∃ i, gainBalancingAtLargeCliqueModel_aux_Realized ((gainBalancingAtLargeCliqueModel_aux_arms F η connected).net x) (S i) V := by
  obtain ⟨K,small,_,pure,rep⟩ := gain
  suffices ∃ i, Disjoint (gainBalancingAtLargeCliqueModel_aux_part F η x (S i)) K by
    obtain ⟨i,clear⟩ := this
    exact ⟨i,gainBalancingAtLargeCliqueModel_aux_realize F η x connected (S i) V K rep clear⟩
  by_contra! h
  have meet (i) : ∃ v ∈ gainBalancingAtLargeCliqueModel_aux_part F η x (S i), v ∈ K ∧ v ≠ 0 := by
    by_contra! no
    exact h i (Submodule.disjoint_def.mpr no)
  choose v here mem nz using meet
  have ind : LinearIndependent 𝔽₂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c rel i
    have van := gainBalancingAtLargeCliqueModel_aux_separate F η x connected S apart (fun j ↦ c j • v j)
      (fun j ↦ Submodule.smul_mem _ _ (here j)) rel i
    have eq : c i • v i = 0 := by
      have y := K.smul_mem (c i) (mem i)
      refine Prod.ext van (pure _ ?_)
      rw [← van]
      exact y
    exact (smul_eq_zero.mp eq).resolve_right (nz i)
  have le : Submodule.span 𝔽₂ (Set.range v) ≤ K := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact mem i)
  have size := (Submodule.finrank_mono le).trans small
  rw [finrank_span_eq_card ind,Fintype.card_fin] at size
  omega

theorem gainBalancingAtLargeCliqueModel_aux_boundRank (k t : ℕ) : ∃ b ≥ 1, gainBalancingAtLargeCliqueModel_aux_dimension k t b := by
  let m := 2 * (t + (2 * 2 ^ f k + 1))
  let b := (t+1)*m
  have pos : 0 < m := by unfold m; positivity
  refine ⟨b,Nat.mul_pos (Nat.succ_pos _) pos,?_⟩
  intro E Θ _ _ g F V η connected x B R gain low gt minor
  let H := (gainBalancingAtLargeCliqueModel_aux_arms F η connected).net x
  obtain ⟨φ,C,e,apart,conn,spec⟩ := minor
  let r : Fin (t+1) × Fin m ≃ Fin b := finProdFinEquiv
  let D (i : Fin (t+1)) (j : Fin m) := C (r (i,j))
  let S (i) := ⋃ j, D i j
  have separate : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro u hi hj
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hi
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hj
    exact Set.disjoint_left.mp (apart (r.injective.ne (show (i,a) ≠ (j,c) from
      fun h ↦ ne (congrArg Prod.fst h)))) ha hc
  obtain ⟨i,vis⟩ := gainBalancingAtLargeCliqueModel_aux_avoid F η connected x S separate V gain
  let a : Fin m ↪ Fin b := ⟨fun j ↦ r (i,j),fun _ _ h ↦ congrArg Prod.snd (r.injective h)⟩
  let edge (y : gainBalancingAtLargeCliqueModel_aux_Edges B m) : gainBalancingAtLargeCliqueModel_aux_Arm F :=
    (e (⟨(a y.1.val.1,a y.1.val.2),a.injective.ne y.1.property⟩,y.2)).val
  have small := gainBalancingAtLargeCliqueModel_aux_readComplete H B V φ (D i) edge
    (fun _ _ ne ↦ apart (a.injective.ne ne)) (fun j ↦ conn (a j))
    (fun y ↦ spec (⟨(a y.1.val.1,a y.1.val.2),a.injective.ne y.1.property⟩,y.2)) vis
  exact gainBalancingAtLargeCliqueModel_aux_rank B (Nat.mul_le_mul_left 2 (Nat.add_le_add_right gt _)) (small.trans low)

end
end GroupOptimization.DeltaModularIP
end
