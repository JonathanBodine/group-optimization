import GeneralDeltaIP.GroupActive.Sections

/-! # Group parities depend only on active marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations.Prune

open Module Function Finset Block Wing
open scoped Classical

variable {E M : Type} {T L : Rel E M} {D : Set M}

theorem faithful (D : Set M) (h : Faithful T) : Faithful (prune T D) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  exact congrArg (cut E D) (h hx hy he)

theorem full (eq : active T = D) : active (prune T D) = Set.univ := by
  rw [reach,eq]
  exact Set.eq_univ_of_forall fun i ↦ i.property

variable [Fintype M]

theorem even (sub : active T ⊆ D) (h : EvenMarks T) : EvenMarks (prune T D) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [← h x hx]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ ↦ rfl)
  exact fun m hn ↦ outside sub hx fun hm ↦ hn ⟨⟨m,hm⟩,rfl⟩

variable {I : Type}

theorem collapse_pad (g : M → I) (z : Bits D) :
    collapse g (pad D z) = collapse (g ∘ Subtype.val) z := by
  have sum {J : Type} [Fintype J] (f : J → I) (w : Bits J) (i : I) :
      collapse f w i = ∑ a, if f a = i then w a else 0 := by
    rw [collapse_apply,← sum_filter]
    congr 1
    ext a
    rw [Set.mem_toFinset,mem_filter,and_iff_right (mem_univ _)]
    rfl
  funext i
  rw [sum,sum]
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro m hm
    rw [pad_out _ (fun h ↦ hm ⟨⟨m,h⟩,rfl⟩),ite_self]
  intro j
  rw [pad_mem]
  rfl

theorem grouped [Fintype I] {g : M → I} {s r : ℕ} {C : Space I}
    (sub : active T ⊆ D) (eq : active L = D) (grp : Grouped T L s r g C) :
    Grouped (prune T D) (prune L D) s r (g ∘ Subtype.val) C := by
  have inL := eq.subset
  refine ⟨sectioned sub grp.sectioned,grp.count,?_,grp.rank,grp.full,grp.weight,?_,?_⟩
  · intro i
    obtain ⟨a,ha,he⟩ := grp.cover i
    exact ⟨⟨a,inL ha⟩,by rw [full eq]; exact Set.mem_univ _,he⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    have h : marks E M x = marks E M y := by
      rw [← recover inL hx,← recover inL hy,he]
    exact congrArg _ (grp.inj hx hy h)
  intro z
  rw [full eq,← collapse_pad]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [recover inL hx]
    exact ⟨Set.subset_univ _,grp.code hx⟩
  rintro ⟨_,hc⟩
  have supp : support (pad D z) ⊆ active L := by
    rw [pad_support,eq]
    rintro _ ⟨i,_,rfl⟩
    exact i.property
  obtain ⟨x,hx,he⟩ := grp.lift supp hc
  refine ⟨_,⟨x,hx,rfl⟩,?_⟩
  funext i
  exact (congrFun he i.val).trans (pad_mem z i)

end GroupOptimization.GeneralDeltaIP.Relations.Prune
