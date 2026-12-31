import GeneralDeltaIP.CriticalLift.Sites
import GeneralDeltaIP.SheetWord.Results

/-! # Disjoint cyclic supports consume either negative packing or word packing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}

theorem SiteWord.mono (word : SiteWord f H) (sub : H ⊆ R) : SiteWord f R := by
  obtain ⟨E,ne,zero,inside⟩ := word
  exact ⟨E,ne,zero,fun i hi ↦ ⟨sub (inside i hi).1,sub (inside i hi).2⟩⟩

theorem siteAlternative : SiteAlternative := by
  rintro V I inst f _ ⟨S,live,rfl⟩
  obtain ⟨T,sub,loop,strong⟩ := strong_core live
  by_cases good : Sheet T
  · exact Or.inr ((sheetWord f T good loop).mono (sites_mono sub))
  exact Or.inl (negative_of_conflict strong (sites_mono sub) good)

variable [Fintype V]

theorem negative_limit (pack : (lift (Set.range f)).Pack univ k) : Limit (Negative f) k := by
  intro n g bad dis
  let b := both ∘ g
  have pw : Pairwise fun i j ↦ Disjoint (b i) (b j) := by
    intro i j ne
    exact disjoint_left.mpr fun v hi hj ↦ disjoint_left.mp (dis ne)
      ((in_both (x := v)).mp hi) ((in_both (x := v)).mp hj)
  have ne (i) : (b i).Nonempty := by
    obtain ⟨_,v,_,walk⟩ := bad i
    exact ⟨v,walk.left⟩
  have inj : Function.Injective b := by
    intro i j eq
    by_contra h
    obtain ⟨v,hv⟩ := ne i
    exact disjoint_left.mp (pw h) hv (eq ▸ hv)
  have size := pack (univ.image b) (by
    intro S hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact ⟨subset_univ _,both_stable f _,bad i⟩) (by
      intro S hs T ht h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      exact pw (fun e ↦ h (congrArg b e)))
  simpa [card_image_of_injective _ inj] using size

omit [Fintype V] in
private theorem limit_part {n : ℕ} {g : Fin n → Finset V}
    {P : Finset V → Prop} (lim : Limit P k) (dis : Pairwise fun i j ↦ Disjoint (g i) (g j))
    (A : Finset (Fin n)) (good : ∀ i ∈ A, P (g i)) : A.card ≤ k := by
  let e := A.orderEmbOfFin rfl
  exact lim _ (g ∘ e) (fun i ↦ good _ (A.orderEmbOfFin_mem rfl i))
    fun _ _ h ↦ dis (e.injective.ne h)

theorem sitePacking : SitePacking := by
  intro V I _ _ f p a pack lim n g cyc dis
  let A := univ.filter (fun i ↦ Negative f (g i))
  have h₁ := limit_part (negative_limit pack) dis A (fun _ h ↦ (mem_filter.mp h).2)
  have h₂ := limit_part (limit_words lim) dis (univ \ A) (fun i h ↦
    (siteAlternative f _ (cyc i)).resolve_left (fun m ↦ (mem_sdiff.mp h).2
      (mem_filter.mpr ⟨mem_univ i,m⟩)))
  have size := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ,Fintype.card_fin] at size
  omega

end GroupOptimization.GeneralDeltaIP.Flow
