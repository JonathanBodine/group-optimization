import GeneralDeltaChallenges.MarkMinimal
import GeneralDeltaIP.WingCost.Basic
import GeneralDeltaIP.Replication.Read

/-! # Minimizing labelled minors and transporting exterior panels

The pins of a second operation lift through the first label injection.
This both composes tagged minors and transports a panel with its selected
exterior coordinates. A strict reduction of the label count terminates
the search for a smallest linked minor.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Binary Block Wing Function Replication
open scoped Classical

variable {ι κ η C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {V : Submodule (ZMod 2) (κ → ZMod 2)} {W : Submodule (ZMod 2) (η → ZMod 2)}
    {e : C → Fin 3 → ι} {r : C → Fin 3 → κ} {s : C → Fin 3 → η}

namespace Tagged

theorem refl (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι) :
    Tagged B e B e := by
  refine ⟨id,∅,injective_id,fun _ ↦ Set.notMem_empty _,fun _ _ ↦ rfl,?_⟩
  rw [copies_id]
  ext x
  simp [mem_center_iff]

theorem lift (h : Tagged B e V r) (J : Set κ) :
    ∃ (f : κ → ι) (H : Set ι), Injective f ∧ (∀ i, i ∉ J → f i ∉ H) ∧
      (∀ c j, f (r c j) = e c j) ∧ center V J = copies (center B H) f := by
  obtain ⟨f,H,inj,off,eq,rfl⟩ := h
  refine ⟨f,H ∪ f '' J,inj,?_,eq,?_⟩
  · rintro i hi (bad | ⟨j,hj,same⟩)
    · exact off i bad
    exact hi (inj same ▸ hj)
  ext x
  rw [mem_center_iff,mem_copies]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,pin⟩
    obtain ⟨mem,zero⟩ := mem_center_iff.mp hy
    refine ⟨y,mem_center_iff.mpr ⟨mem,?_⟩,rfl⟩
    rintro i (hi | ⟨j,hj,rfl⟩)
    · exact zero _ hi
    exact pin j hj
  rintro ⟨y,hy,rfl⟩
  obtain ⟨mem,zero⟩ := mem_center_iff.mp hy
  refine ⟨⟨y,mem_center_iff.mpr ⟨mem,fun i hi ↦ zero i (.inl hi)⟩,rfl⟩,?_⟩
  exact fun i hi ↦ zero _ (.inr (Set.mem_image_of_mem _ hi))

theorem trans (h : Tagged B e V r) (k : Tagged V r W s) : Tagged B e W s := by
  obtain ⟨g,J,ig,off,eq,rfl⟩ := k
  obtain ⟨f,H,inj,avoid,tag,pin⟩ := h.lift J
  refine ⟨f ∘ g,H,inj.comp ig,fun i ↦ avoid _ (off i),?_,?_⟩
  · exact fun c j ↦ (congrArg f (eq c j)).trans (tag c j)
  rw [pin,copies_comp]

theorem regular [Fintype ι] (h : Tagged B e V r) (reg : Regular B) : Regular V := by
  obtain ⟨f,H,_,_,_,rfl⟩ := h
  apply Replication.regular f
  simpa using Cost.center_regular (reg.sectionSpace Hᶜ)

theorem frame [Fintype C] (h : Tagged B e V r) (fr : Frame B e)
    (links : Links V r univ 0) : Frame V r := by
  obtain ⟨f,H,_,_,eq,rfl⟩ := h
  refine ⟨fr.many,?_,?_,?_,links⟩
  · intro c hc d hd ne i j same
    apply fr.separate c hc d hd ne i j
    rw [← eq,← eq,same]
  · intro c i j same
    apply fr.inj c
    rw [← eq,← eq,same]
  rintro c _ ⟨x,hx,rfl⟩
  simpa only [read_apply,eq] using fr.sums c x hx.1

end Tagged

theorem transport : Transport := by
  rintro ι κ C B e V r L n h ⟨τ,g,J,b,distinct,inside,inj,off,shape⟩
  obtain ⟨f,H,fi,avoid,tag,pin⟩ := h.lift J
  let u := fun i j ↦ f (g i j)
  have eq : labels (e ∘ τ) u = f ∘ labels (r ∘ τ) g := by
    funext ⟨i,j⟩
    cases j with
    | inl j => exact (tag (τ i) j).symm
    | inr => rfl
  refine ⟨τ,u,H,b,distinct,inside,?_,?_,?_⟩
  · rw [eq]
    exact fi.comp inj
  · rw [eq]
    exact fun x ↦ avoid _ (off x)
  rw [panel,eq,← copies_comp,← pin]
  exact shape

private theorem smallest [Fintype C] {ι : Type} [Fintype ι]
    {B : Submodule (ZMod 2) (ι → ZMod 2)} {e : C → Fin 3 → ι}
    (reg : Regular B) (fr : Frame B e) :
    ∃ (κ : Type) (_ : Fintype κ) (V : Submodule (ZMod 2) (κ → ZMod 2))
      (r : C → Fin 3 → κ), Regular V ∧ Tagged B e V r ∧ Smallest V r := by
  by_cases done : ∀ {κ : Type} [Fintype κ] (V : Submodule (ZMod 2) (κ → ZMod 2))
      (r : C → Fin 3 → κ), Tagged B e V r → Links V r univ 0 → Fintype.card ι ≤ Fintype.card κ
  · exact ⟨ι,_,B,e,reg,Tagged.refl B e,⟨fr,done⟩⟩
  push Not at done
  obtain ⟨κ,inst,V,r,h,links,lt⟩ := done
  obtain ⟨η,fη,W,s,regW,k,least⟩ := smallest (h.regular reg) (h.frame fr links)
  exact ⟨η,fη,W,s,regW,h.trans k,least⟩
termination_by Fintype.card ι

theorem minimize : Minimize := by
  intro ι C _ _ B e reg fr
  exact smallest reg fr

end GroupOptimization.GeneralDeltaIP.Mark
