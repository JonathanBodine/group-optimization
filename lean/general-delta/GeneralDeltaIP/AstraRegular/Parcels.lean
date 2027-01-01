import GeneralDeltaChallenges.AstraRegularParcels
import GeneralDeltaIP.GroupReduce.Section
import GeneralDeltaIP.GroupActive.Groups
import GeneralDeltaIP.GroupExchange.Update
import GeneralDeltaIP.CliqueComponents.Split

/-! # Reading active outputs and splitting off the marked components -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Parcels

open Binary Relations Block Clique Function Module
open scoped Classical

open Wing

private theorem active_eq {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (L : Relations.Rel E M) (g : M → I) (C : Space I) (A : Set M)
    (cover : ∀ i, ∃ a ∈ A, g a = i) (full : ∀ i, ∃ c ∈ C, c i ≠ 0)
    (range_eq : ∀ z, (∃ x ∈ L, marks E M x = z) ↔ support z ⊆ A ∧ collapse g z ∈ C) :
    active L = A := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro i ⟨x,hx,hit⟩
    exact ((range_eq _).mp ⟨x,hx,rfl⟩).1 hit
  have onto : Surjective (g ∘ (Subtype.val : A → M)) := by
    intro i
    obtain ⟨a,ha,eq⟩ := cover i
    exact ⟨⟨a,ha⟩,eq⟩
  have all := Regroup.all_active (Prune.prune L A) C onto full (by
    intro z hz
    rw [← Prune.collapse_pad] at hz
    have sub : support (Prune.pad A z) ⊆ A := by
      rw [Prune.pad_support]
      rintro _ ⟨i,_,rfl⟩
      exact i.property
    obtain ⟨x,hx,eq⟩ := (range_eq _).mpr ⟨sub,hz⟩
    exact ⟨_,⟨x,hx,rfl⟩,funext fun j ↦ (congrFun eq j.val).trans (Prune.pad_mem z j)⟩)
  rw [Prune.reach] at all
  intro i hi
  exact all.symm.subset (Set.mem_univ (⟨i,hi⟩ : A))

private theorem component_le {J : Type} {U : Space J} {R S : Set J}
    (c : Component U S) (cl : ClosedOn U R) (hit : (S ∩ R).Nonempty) : S ⊆ R := by
  have eq : S ∩ R = S := by
    apply c.2.2 _ Set.inter_subset_left hit
    intro x hx
    have eq : (S ∩ R).indicator x = S.indicator (R.indicator x) := by
      funext j
      by_cases h : j ∈ S <;> by_cases k : j ∈ R <;> simp [h,k]
    rw [eq]
    exact c.2.1 _ (cl _ hx)
  exact fun i hi ↦ (show i ∈ S ∩ R from eq.symm ▸ hi).2

theorem structureLaws : Structure := by
  refine ⟨active_eq,splitComponents,?_⟩
  intro E M I _ _ _ T L s r g C even mx grp best D h R
  have sub : active L ⊆ D := Set.Subset.rfl
  have evenR := Prune.even sub (fun x hx ↦ even x (grp.le hx))
  have mxR := Prune.maximum sub (mx.between grp le_rfl grp.sectioned)
  have grpR := Prune.grouped sub rfl (grp.between le_rfl grp.le)
  have all := Prune.full (show active L = D from rfl)
  refine ⟨?_,fun d e i F G ↦ nested R R s r h C d e i F G evenR mxR grpR all,?_⟩
  · intro d
    rcases readLaws R R s r h C d evenR mxR grpR all with pure|lit
    · left
      intro x hx zero
      apply pure (Prune.cut E D x) ⟨x,hx,rfl⟩
      change collapse h (marks E D (Prune.cut E D x)) = 0
      unfold h
      rwa [← Prune.collapse_pad,Prune.recover sub hx]
    exact .inr lit
  intro U O
  have carriers : ∀ x ∈ carrying U O, (support x ∩ O).ncard = 2 ∧ x ∈ T := by
    rintro x ⟨el,j,hj,b,rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_keep_iff.mp el.1
    have no : Sum.inr b ∉ live L := fun h ↦ hj (Set.indicator_of_notMem
      (Set.notMem_compl_iff.mpr h) _)
    have nz : y (.inr b) ≠ 0 := by
      rwa [mem_support,Set.indicator_of_mem (Set.mem_compl no)] at hj
    rw [← weight_eq]
    exact fresh T L s r g C y even mx grp best (exterior_step grp.sectioned hy el)
      ⟨b,no,nz⟩
  constructor
  · intro x el
    rw [weight_eq]
    rcases (support x ∩ O).eq_empty_or_nonempty with emp|hit
    · exact .inl (emp ▸ Set.ncard_empty _)
    exact .inr (carriers _ ⟨el,hit⟩)
  intro tag independent components P H
  let G := region U O
  have split := carrierSplit U O (fun x hx ↦ (carriers x hx).1)
  have incl : Submodule.span (ZMod 2) (carrying U O) ≤ U :=
    Submodule.span_le.mpr fun x hx ↦ hx.1.1
  have closed : ClosedOn U G := fun x hx ↦ incl (split x hx).1
  have subG : H ⊆ G := by
    rintro i ⟨j,⟨⟨x,hx,nz⟩,out⟩,eq⟩
    exact component_le (components j) closed ⟨j,rfl,(split x hx).2 ⟨nz,out⟩⟩ eq.symm
  have off : H ⊆ (live L)ᶜ := by
    intro i hi
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (subG hi)
    obtain ⟨h,hit⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y,_,rfl⟩ := mem_keep_iff.mp h.1.1
    exact by_contra fun out ↦ hit (Set.indicator_of_notMem out y)
  have lift : center U Hᶜ ≤ T := by
    intro x hx
    obtain ⟨mem,zero⟩ := mem_center_iff.mp hx
    have le : support x ⊆ G := fun i hi ↦ subG (by_contra fun no ↦ hi (zero i no))
    have lift : Submodule.span (ZMod 2) (carrying U O) ≤ T :=
      Submodule.span_le.mpr fun x hx ↦ (carriers x hx).2
    exact Splitting.keep le ▸ lift (split x mem).1
  have piece (S) (sub : S ⊆ P) (x) (hx : x ∈ T) : (tag ⁻¹' S).indicator x ∈ center U Hᶜ := by
    have inc : tag ⁻¹' S ⊆ H := Set.preimage_mono sub
    have eq : (tag ⁻¹' S).indicator ((live L)ᶜ.indicator x) = (tag ⁻¹' S).indicator x := by
      funext j
      by_cases hj : j ∈ tag ⁻¹' S
      · simp [hj,off (inc hj)]
      simp [hj]
    refine mem_center_iff.mpr ⟨?_,fun i hi ↦ Set.indicator_of_notMem (fun h ↦ hi (inc h)) _⟩
    rw [← eq]
    exact independent S _ (mem_keep_iff.mpr ⟨x,hx,rfl⟩)
  refine ⟨off,lift,?_,?_,fun S hs x hx ↦ lift (piece S hs x hx)⟩
  · refine le_antisymm ?_ (sup_le inf_le_left lift)
    intro x hx
    have left : H.indicator x ∈ center U Hᶜ := piece P Set.Subset.rfl x hx
    exact Submodule.mem_sup.mpr ⟨_,mem_center_iff.mpr ⟨T.sub_mem hx (lift left),
      fun i hi ↦ sub_eq_zero.mpr (Set.indicator_of_mem hi x).symm⟩,_,left,sub_add_cancel _ _⟩
  ext b
  constructor
  · rintro ⟨x,hx,nz⟩
    by_contra no
    obtain ⟨ht,zero⟩ := mem_center_iff.mp hx
    have mem : Sum.inr b ∈ live U := ⟨_,mem_keep_iff.mpr ⟨x,ht,rfl⟩,
      (Set.indicator_of_mem (show Sum.inr b ∈ (live L)ᶜ from no) x).trans_ne nz⟩
    exact nz (zero _ ⟨_,⟨mem,b,rfl⟩,rfl⟩)
  rintro ⟨x,hx,nz⟩
  exact ⟨x,mem_center_iff.mpr ⟨grp.le hx,fun j hj ↦ by_contra fun n ↦
    off hj ⟨x,hx,n⟩⟩,nz⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Parcels
