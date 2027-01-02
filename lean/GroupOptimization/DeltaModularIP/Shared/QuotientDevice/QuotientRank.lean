import GroupOptimization.DeltaModularIP.Shared.Device.Steps
import GroupOptimization.DeltaModularIP.Shared.Focus.Graph
import GroupOptimization.DeltaModularIP.Shared.QuotientDevice.Full

/-! # A quotient frame on connected equation blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Binary Relations Block Device

theorem frameOn :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Replication Focus in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (U : Space E) (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      Clean U t → Shows U t s f → Frame t s (product U t) f := by
  intro E M C _ _ _ U t s f clean h
  have list := h.list
  refine ⟨list.blocks,list.blockMap,?_,list.live,list.distinct,?_⟩
  · intro i
    rcases list.shape i with good | two
    · exact good
    left
    intro j hj k hk
    obtain ⟨x,hx,sub,read⟩ := list.witness j
    obtain ⟨y,hy,sub',read'⟩ := list.witness k
    rw [show s j = i from hj] at sub
    rw [show s k = i from hk] at sub'
    obtain ⟨e,he⟩ := Function.ne_iff.mp hx.2.1
    have comp : Clique.Component (equations (product U t) f) (t ⁻¹' {i}) := by
      have eq := clean e
      rw [show t e = i from sub he] at eq
      rw [equations,h.zero]
      exact eq
    exact Colour.unique list comp Set.Subset.rfl two hj hk
      ⟨x,hx,sub,read⟩ ⟨y,hy,sub',read'⟩
  intro j
  obtain ⟨x,hx,sub,read⟩ := list.witness j
  exact ⟨_,sub,exposeWord _ _ _ _ hx read⟩

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

/-! # Additivity of rank on unions of independent blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Device Mark

theorem privateRank :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication Block Focus in
    open Grid in
    ∀ {E C : Type} [Fintype E] (U : Space E) (t : E → C),
      Clique.Independent U t → ∀ A B : Set C,
      rk U (t ⁻¹' A) + rk U (t ⁻¹' B) =
        rk U (t ⁻¹' (A ∪ B)) + rk U (t ⁻¹' (A ∩ B)) := by
  intro E C _ U t ind A B
  let W (S : Set C) := U.map (keep (t ⁻¹' S))
  have mem (S : Set C) (x) : x ∈ W S ↔ x ∈ U ∧ ∀ i, t i ∉ S → x i = 0 := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨ind S y hy,fun i hi ↦ Set.indicator_of_notMem
        (show i ∉ t ⁻¹' S from hi) y⟩
    rintro ⟨hx,zero⟩
    refine ⟨x,hx,?_⟩
    funext i
    by_cases hi : t i ∈ S
    · exact Set.indicator_of_mem (show i ∈ t ⁻¹' S from hi) x
    exact (Set.indicator_of_notMem (show i ∉ t ⁻¹' S from hi) x).trans (zero i hi).symm
  have mono : Monotone W := by
    intro S T st x hx
    obtain ⟨hu,zero⟩ := (mem S x).mp hx
    exact (mem T x).mpr ⟨hu,fun i hi ↦ zero i (fun h ↦ hi (st h))⟩
  have meet : W A ⊓ W B = W (A ∩ B) := by
    refine le_antisymm ?_ (le_inf (mono Set.inter_subset_left) (mono Set.inter_subset_right))
    rintro x ⟨ha,hb⟩
    obtain ⟨hu,za⟩ := (mem A x).mp ha
    refine (mem _ x).mpr ⟨hu,?_⟩
    intro i hi
    by_cases h : t i ∈ A
    · exact ((mem B x).mp hb).2 i (fun h' ↦ hi ⟨h,h'⟩)
    exact za i h
  have join : W A ⊔ W B = W (A ∪ B) := by
    refine le_antisymm (sup_le (mono Set.subset_union_left) (mono Set.subset_union_right)) ?_
    rintro _ ⟨x,hx,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,⟨x,hx,rfl⟩,_,mono (show B \ A ⊆ B from Set.sdiff_subset)
      (show keep (t ⁻¹' (B \ A)) x ∈ W (B \ A) from ⟨x,hx,rfl⟩),?_⟩
    funext i
    by_cases a : t i ∈ A <;> by_cases b : t i ∈ B <;> simp [keep,a,b]
  have rank := Submodule.finrank_sup_add_finrank_inf_eq (W A) (W B)
  rw [join,meet] at rank
  simpa only [W,finrank_keep,rk] using rank.symm

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

/-! # Rank decomposition on a union of whole blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Binary Relations Device Focus
open scoped Classical

/-- Restricting to whole blocks commutes with the display. On the
restricted space the kernel consists precisely of the private pieces
retained in those blocks. -/
theorem rank :
    open Finset Matrix Module Function Cap Saturation in
    open Replication Block in
    open Mark Grid in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (U : Space E) (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      Shows U t s f → ∀ A : Set C,
      rk U (t ⁻¹' A) = rk (U.map f) (s ⁻¹' A) + rk (pieces U t) (t ⁻¹' A) := by
  intro E M C _ _ _ U t s f shows A
  let P := keep (t ⁻¹' A)
  let Q := keep (s ⁻¹' A)
  have image : (U.map P).map f = (U.map f).map Q := by
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,(shows.list.blockMap A x (le_product U t hx)).symm⟩
    rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,shows.list.blockMap A x (le_product U t hx)⟩
  have kernel : U.map P ⊓ LinearMap.ker f = (pieces U t).map P := by
    apply le_antisymm
    · rintro _ ⟨⟨x,hx,rfl⟩,zero⟩
      refine ⟨P x,shows.zero.le ⟨shows.list.blocks A x (le_product U t hx),zero⟩,?_⟩
      funext i
      by_cases hi : t i ∈ A <;> simp [P,keep,hi]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,pieces_le U t hx,rfl⟩,
      (shows.zero.ge (pieces_independent U t A x hx)).2⟩
  have eq := finrank_map_add_finrank_inf_ker (U.map P) f
  rw [image,kernel] at eq
  dsimp only [P,Q] at eq
  simp only [finrank_keep] at eq
  exact eq.symm

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

/-! # The primal and dual overlap identities for whole blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

open Mark Grid

private theorem primal [Fintype E] [Fintype M] [Fintype C] (h : Shows U t s f) :
    Same t s U (U.map f) := by
  intro A B dis
  have privateParts := privateRank _ _ (pieces_independent U t) A B
  rw [Set.disjoint_iff_inter_eq_empty.mp dis,Set.preimage_empty,rank_empty] at privateParts
  rw [overlap,overlap,← Set.preimage_union,← Set.preimage_union,
    QuotientDevice.rank U t s f h A,QuotientDevice.rank U t s f h B,
    QuotientDevice.rank U t s f h (A ∪ B)]
  omega

private theorem order_eq [Fintype E] (U : Space E) (A : Set E) :
    cutOrder U A = overlap U A Aᶜ := by
  rw [overlap,Set.union_compl_self,rank_univ]
  rfl

theorem order :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (U : Space E) (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      Shows U t s f → ∀ A : Set C, cutOrder U (t ⁻¹' A) = cutOrder (U.map f) (s ⁻¹' A) := by
  intro E M C _ _ _ U t s f h A
  rw [order_eq,order_eq]
  exact primal h A Aᶜ disjoint_compl_right

private theorem dual_eq [Fintype E] (U : Space E) (A B : Set E) (dis : Disjoint A B) :
    overlap (dual U) A B = rk U Aᶜ + rk U Bᶜ - (rk U (A ∪ B)ᶜ + rk U Set.univ) := by
  have l := Padded.dual_rank U A
  have r := Padded.dual_rank U B
  have u := Padded.dual_rank U (A ∪ B)
  rw [Set.ncard_union_eq dis] at u
  rw [overlap,rank_univ]
  omega

theorem both :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (U : Space E) (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      Shows U t s f → Same t s U (U.map f) ∧ Same t s (dual U) (dual (U.map f)) := by
  intro E M C _ _ _ U t s f h
  refine ⟨primal h,?_⟩
  intro A B dis
  rw [dual_eq _ _ _ (dis.preimage t),dual_eq _ _ _ (dis.preimage s),
    ← Set.preimage_union,← Set.preimage_union]
  have privateParts := privateRank _ _ (pieces_independent U t) Aᶜ Bᶜ
  rw [← Set.compl_inter,Set.disjoint_iff_inter_eq_empty.mp dis,Set.compl_empty,
    ← Set.compl_union] at privateParts
  have left := QuotientDevice.rank U t s f h Aᶜ
  have right := QuotientDevice.rank U t s f h Bᶜ
  have outer := QuotientDevice.rank U t s f h (A ∪ B)ᶜ
  have all := QuotientDevice.rank U t s f h Set.univ
  simp only [Set.preimage_compl,Set.preimage_univ] at left right outer all privateParts
  omega

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

end

/-! # Zero inputs give the supported sections of the individual blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Binary Relations Block Device Focus
open scoped Classical

theorem block_iff {E : Type} (U : Space E) (S : Set E) (x : Bits E) :
    restrictCoords (ZMod 2) S x ∈ sectionSpace U S ↔ S.indicator x ∈ U := by
  rw [mem_sectionSpace]
  constructor
  · rintro ⟨y,hy,zero,same⟩
    have eq : S.indicator x = y := by
      funext e
      by_cases he : e ∈ S
      · rw [Set.indicator_of_mem he]
        exact (congrFun same ⟨e,he⟩).symm
      rw [Set.indicator_of_notMem he]
      exact (congrFun zero ⟨e,he⟩).symm
    exact eq ▸ hy
  intro hx
  refine ⟨_,hx,funext fun i ↦ Set.indicator_of_notMem i.property x,
    funext fun i ↦ Set.indicator_of_mem i.property x⟩

private theorem zero_iff {E C : Type} [Fintype E] [Fintype C] (U : Space E)
    (t : E → C) (a : Slots t) (y : Bits (E ⊕ C × Fin 2))
    (zero : marks E (C × Fin 2) y = 0) :
    y ∈ relation U t a ↔ phys E (C × Fin 2) y ∈ pieces U t := by
  rw [pieceMembership,relation,Submodule.mem_iInf]
  simp only [Submodule.mem_comap,LinearMap.sub_apply,LinearMap.comp_apply,pair,
    zero,map_zero,sub_zero,block_iff]

theorem sections :
    open Finset Matrix Module Function Cap Saturation in
    open Replication in
    ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (t : E → C) (a : Slots t),
      fiberZero (relation U t a) = pieces U t := by
  intro E C _ _ U t a
  ext x
  constructor
  · rintro ⟨y,⟨hy,hz⟩,rfl⟩
    exact (zero_iff U t a y (LinearMap.mem_ker.mp hz)).mp hy
  intro hx
  exact ⟨Sum.elim x 0,⟨(zero_iff U t a _ rfl).mpr hx,LinearMap.mem_ker.mpr rfl⟩,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

/-! # A two-input relation for every partition into blocks of order at most two -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

theorem realization :
    ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (t : E → C),
      (∀ c, cutOrder U (fiber t c) ≤ 2) →
      ∃ R : Relations.Rel E (C × Fin 2), Inputs t Prod.fst R ∧
        fiberZero R = pieces U t ∧ R.map (phys E (C × Fin 2)) = product U t := by
  intro E C _ _ U t small
  choose a fits using fun c ↦ localTwo U (fiber t c) (small c)
  exact ⟨relation U t a,full U t a,sections U t a,image U t a fits⟩

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

end

/-! # Recovering a space from the inputs attained by its words -/

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Relations Device

theorem feed_eq :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication Block Focus in
    ∀ {E I : Type} (R : Relations.Rel E I) (U : Space E),
      fiberZero R ≤ U → U ≤ R.map (phys E I) → feed R (spanInput R U) = U := by
  intro E I R U lower upper
  apply le_antisymm
  · rintro _ ⟨v,⟨hv,mem⟩,rfl⟩
    obtain ⟨w,⟨hw,hwU⟩,same⟩ := Submodule.mem_comap.mp mem
    have zero : v - w ∈ LinearMap.ker (marks E I) := by
      rw [LinearMap.mem_ker,map_sub,same,sub_self]
    have diff : phys E I (v - w) ∈ U := lower ⟨_,⟨R.sub_mem hv hw,zero⟩,rfl⟩
    rw [map_sub] at diff
    simpa only [sub_add_cancel] using U.add_mem diff (Submodule.mem_comap.mp hwU)
  intro x hx
  obtain ⟨v,hv,rfl⟩ := upper hx
  exact ⟨v,⟨hv,Submodule.mem_comap.mpr ⟨v,⟨hv,hx⟩,rfl⟩⟩,rfl⟩

theorem extract :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Replication Block Focus in
    ∀ {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
      (U : Space E) (t : E → C) (u : I → C) (R : Relations.Rel E I),
      Inputs t u R → fiberZero R ≤ U → U ≤ R.map (phys E I) →
      ∃ (M : Type) (_ : Fintype M) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
        Listed t s (R.map (phys E I)) f ∧ R.map (phys E I) ⊓ LinearMap.ker f = fiberZero R ∧
        Compression U (U.map f) := by
  intro E I C _ _ _ U t u R inputs lower upper
  obtain ⟨M,inst,s,g,catalog⟩ := allForms t R
  obtain ⟨f,list,eq,ker⟩ := inputList t u R s g inputs catalog
  refine ⟨M,inst,s,f,list,ker,?_⟩
  have compression := (expandForms t u R s g inputs catalog (spanInput R U)).2
  rw [← inputs.map_feed _ eq,feed_eq R U lower upper] at compression
  exact compression

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

/-! # A graphic compression of a regular space with a tangle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

theorem display :
    ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (t : E → C),
      (∀ c, cutOrder U (fiber t c) ≤ 2) →
      ∃ (M : Type) (_ : Fintype M) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M), Shows U t s f := by
  intro E C _ _ U t small
  obtain ⟨R,inp,ker,im⟩ := realization U t small
  have sub : fiberZero R ≤ U := by rw [ker]; exact pieces_le U t
  have cover : U ≤ R.map (phys E (C × Fin 2)) := by rw [im]; exact le_product U t
  obtain ⟨M,inst,s,f,list,zero,comp⟩ := extract U t Prod.fst R inp sub cover
  rw [im,ker] at zero
  rw [im] at list
  exact ⟨M,inst,s,f,list,zero,comp⟩

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

end

/-! # Refining the blocks to connected components without changing the sections -/

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Binary Focus
open scoped Classical

theorem refinement :
    open Finset Matrix Module Function Cap Saturation in
    open Relations Replication Block Device in
    ∀ {E C : Type} [Fintype E] (U : Space E) (t : E → C),
      ∃ p : E → E, Clique.Refines p t ∧ pieces U p = pieces U t ∧ Clean U p := by
  intro E C _ U t
  obtain ⟨p,ind,comp⟩ := Clique.splitComponents (dual (pieces U t))
  have old := independent_dual (pieces_independent U t)
  have ref : Clique.Refines p t := by
    intro i j same
    let S := p ⁻¹' {p j}
    let T := t ⁻¹' {t j}
    have closed : Clique.ClosedOn (dual (pieces U t)) (S ∩ T) := by
      intro x hx
      have eq : (S ∩ T).indicator x = S.indicator (T.indicator x) := by
        funext e
        by_cases he : e ∈ S <;> simp [Set.indicator,he]
      rw [eq]
      exact ind _ _ (old _ x hx)
    have eq := (comp j).2.2 _ Set.inter_subset_left ⟨j,rfl,rfl⟩ closed
    exact (eq.symm.subset (show i ∈ S from same)).2
  have eq : pieces U p = pieces U t := by
    apply le_antisymm
    · intro x hx A
      have pre : t ⁻¹' A = p ⁻¹' (p '' (t ⁻¹' A)) := by
        refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
        rintro i ⟨j,hj,same⟩
        change t i ∈ A
        rw [← ref j i same]
        exact hj
      rw [pre]
      exact hx _
    have both := independent_dual ind
    rw [dual_dual] at both
    exact fun x hx A ↦ pieces_le U t (both A x hx)
  refine ⟨p,ref,eq,?_⟩
  rw [Clean,eq]
  exact comp

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

/-! # The graph of marks on connected pieces of small shores -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

theorem connectedGraph :
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E → Prop),
      Regular U → Flag.Tangle U 10 P →
      ∃ (W : Space E) (C M : Type) (_ : Fintype C) (_ : Fintype M) (t : E → C)
        (p : E → E) (s : M → E) (f : Bits E →ₗ[ZMod 2] Bits M),
        Polarity U W ∧ Partition U P 2 t ∧ Clique.Refines p t ∧ pieces W p = pieces W t ∧
        Clean W p ∧ (∀ i, cutOrder W (fiber p i) ≤ 2) ∧ Shows W p s f ∧
        Frame p s (product W p) f ∧ Clique.Graphical (W.map f) := by
  intro E _ U P reg orient
  obtain ⟨W,C,inst,t,pol,part,_,drawing⟩ :=
    graphicList U U 0 P reg (le_of_eq (distance_self U)) orient
  obtain ⟨p,refines,same,clean⟩ := refinement W t
  have small (c) : cutOrder W (fiber t c) ≤ 2 := by
    rcases pol with rfl|rfl
    · exact (part c).1
    rw [cutOrder_dual]
    exact (part c).1
  have fine (i) : cutOrder W (fiber p i) ≤ 2 := by
    by_cases active : i ∈ Set.range p
    · obtain ⟨e,rfl⟩ := active
      exact (inherited W t p refines same e).trans (small _)
    have emp : fiber p i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ active ⟨e,he⟩
    rw [emp]
    exact (cutOrder_le_finrank_project W ∅).trans ((Grid.rank_empty W).trans_le (by decide))
  obtain ⟨M,mi,s,f,showing⟩ := display W p fine
  refine ⟨W,C,M,inst,mi,t,p,s,f,pol,part,refines,same,clean,fine,showing,
    frameOn W p s f clean showing,graph W p s f showing ?_⟩
  rwa [same]

end GroupOptimization.DeltaModularIP.Shared.QuotientDevice

end
