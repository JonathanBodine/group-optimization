import GeneralDeltaChallenges.BlockDetach
import GeneralDeltaIP.Sum.Distance
import GeneralDeltaIP.Regularity.Closure

/-! # Independent summands on disjoint subsets of the labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block.Replacement

open Binary Module
open scoped Classical

abbrev Space (ι : Type) := Submodule (ZMod 2) (ι → ZMod 2)

variable {ι : Type} {S T : Set ι} {P Q : Space ι}

def On (P : Space ι) (S : Set ι) : Prop := ∀ x ∈ P, ∀ i ∉ S, x i = 0

def pad (S : Set ι) (V : Space S) : Space ι := cutSum S V ⊥

theorem mem_pad {V : Space S} {x : ι → ZMod 2} :
    x ∈ pad S V ↔ restrictCoords (ZMod 2) S x ∈ V ∧ ∀ i ∉ S, x i = 0 := by
  rw [pad,mem_cutSum,Submodule.mem_bot]
  exact and_congr_right fun _ ↦ ⟨fun h i hi ↦ congrFun h ⟨i,hi⟩,
    fun h ↦ funext fun i ↦ h _ i.property⟩

theorem pad_on (S : Set ι) (V : Space S) : On (pad S V) S :=
  fun _ hx ↦ (mem_pad.mp hx).2

theorem on_section (B : Space ι) (S : Set ι) : pad S (sectionSpace B S) ≤ B := by
  intro x hx
  obtain ⟨mem,zero⟩ := mem_pad.mp hx
  obtain ⟨y,hy,h₀,h₁⟩ := mem_sectionSpace.mp mem
  have eq : y = x := by
    funext i
    by_cases hi : i ∈ S
    · exact congrFun h₁ ⟨i,hi⟩
    exact (congrFun h₀ ⟨i,hi⟩).trans (zero i hi).symm
  exact eq ▸ hy

theorem On.le_section (h : On P S) (le : P ≤ Q) : P ≤ pad S (sectionSpace Q S) := by
  intro x hx
  exact mem_pad.mpr ⟨mem_sectionSpace.mpr ⟨x,le hx,funext fun i ↦ h x hx _ i.property,rfl⟩,
    h x hx⟩

theorem On.sup (h : On P S) (g : On Q T) : On (P ⊔ Q) (S ∪ T) := by
  intro x hx i hi
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [Pi.add_apply,h y hy i (fun a ↦ hi (.inl a)),g z hz i (fun a ↦ hi (.inr a)),zero_add]

theorem On.cut (h : On P S) (g : On Q T) (d : Disjoint S T) :
    P ⊔ Q = cutSum S (project P S) (project Q Sᶜ) := by
  have other (z) (hz : z ∈ Q) (i) (hi : i ∈ S) : z i = 0 :=
    g z hz i (fun ht ↦ Set.disjoint_left.mp d hi ht)
  ext x
  rw [mem_cutSum]
  constructor
  · intro hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨mem_project.mpr ⟨y,hy,?_⟩,mem_project.mpr ⟨z,hz,?_⟩⟩
    · funext i
      simp [other z hz _ i.property]
    funext i
    simp [h y hy _ i.property]
  rintro ⟨h₁,h₂⟩
  obtain ⟨y,hy,ey⟩ := mem_project.mp h₁
  obtain ⟨z,hz,ez⟩ := mem_project.mp h₂
  refine Submodule.mem_sup.mpr ⟨y,hy,z,hz,?_⟩
  funext i
  by_cases hi : i ∈ S
  · rw [Pi.add_apply,other z hz i hi,add_zero]
    exact congrFun ey ⟨i,hi⟩
  rw [Pi.add_apply,h y hy i hi,zero_add]
  exact congrFun ez ⟨i,hi⟩

variable [Fintype ι]

theorem pad_rank (S : Set ι) (V : Space S) : finrank (ZMod 2) (pad S V) =
    finrank (ZMod 2) V := by
  rw [pad,finrank_cutSum,finrank_bot,add_zero]

theorem On.rank (h : On P S) (g : On Q T) (d : Disjoint S T) :
    finrank (ZMod 2) ↥(P ⊔ Q) = finrank (ZMod 2) P + finrank (ZMod 2) Q := by
  have eq : P ⊓ Q = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    funext i
    by_cases hi : i ∈ S
    · exact g x hx.2 i (fun ht ↦ Set.disjoint_left.mp d hi ht)
    exact h x hx.1 i hi
  have rank := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rwa [eq,finrank_bot,add_zero] at rank

theorem On.regular (h : On P S) (g : On Q T) (d : Disjoint S T)
    (hp : Regular P) (hq : Regular Q) : Regular (P ⊔ Q) := by
  rw [h.cut g d]
  exact (hp.project _).cutSum (hq.project _)

omit [Fintype ι] in
theorem On.rank_project (h : On P S) :
    finrank (ZMod 2) (project P S) = finrank (ZMod 2) P := by
  have inj : Function.Injective ((restrictCoords (ZMod 2) S).comp P.subtype) := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · exact congrFun he ⟨i,hi⟩
    exact (h _ x.property i hi).trans (h _ y.property i hi).symm
  have rank := LinearMap.finrank_range_of_inj inj
  rwa [LinearMap.range_comp, Submodule.range_subtype] at rank

end GroupOptimization.GeneralDeltaIP.Block.Replacement
