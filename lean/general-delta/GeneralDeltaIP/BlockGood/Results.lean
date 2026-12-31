import GeneralDeltaIP.BlockGood.Step
import GeneralDeltaIP.BlockClear.Pins

/-! # A single expansion for all good blocks

Release the private slots in each selected block. The remaining pins can
be cleared without changing any selected entry. Reading just those
entries, with a regular zero coordinate for padding, completes the
expansion of 98c6ed174daf279d.
-/

namespace GroupOptimization.GeneralDeltaIP.Block

open Binary Replication
open scoped Classical

namespace GoodExpansion

variable {ι C : Type} [Fintype ι] [Fintype C]
    {B : Submodule (ZMod 2) (ι → ZMod 2)} {p : ι → C} {I : Set ι}

omit [Fintype C] in
theorem release (hp : Pivots B p I) (G : Finset C) (good : ∀ c ∈ G, Good B (fiber p c)) :
    Expansion (center B I) (center B (I \ region p G)) := by
  induction G using Finset.induction_on with
  | empty =>
    have eq : I \ region p ∅ = I := by ext; simp [region]
    rw [eq]
    exact .refl
  | @insert c G ne ih =>
    have dis : Disjoint (fiber p c) (I \ region p (insert c G)) := by
      refine Set.disjoint_left.mpr fun i hi hi' ↦ hi'.2 ?_
      exact Finset.mem_insert.mpr (Or.inl hi)
    apply step (hp c) dis (good _ (Finset.mem_insert_self ..))
    have eq : (I \ region p (insert c G)) ∪ (fiber p c ∩ I) = I \ region p G := by
      ext i
      by_cases h : p i = c <;> simp [region,fiber,h,ne]
    rw [eq]
    exact ih (fun i hi ↦ good i (Finset.mem_insert_of_mem hi))

theorem read_region (hp : Pivots B p I) (G : Finset C) (good : ∀ c ∈ G, Good B (fiber p c)) :
    Expansion (center B I) (project B (region p G)) := by
  let S := region p G
  have whole : Whole p Sᶜ := by
    intro i j eq
    change p i ∉ G → p j ∉ G
    rw [eq]
    exact id
  have eq : project B S = project (center B (I \ S)) S := by
    refine le_antisymm ?_ (project_mono inf_le_left S)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,sub,pins⟩ := hp.clear_on whole x
    refine mem_project.mpr ⟨x - z,⟨B.sub_mem hx hz,LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · exact funext fun i ↦ sub_eq_zero.mpr (pins i ⟨i.property.2,i.property.1⟩).symm
    have out (i : S) : z i = 0 := by_contra fun hn ↦ sub hn i.property
    exact funext fun i ↦ show x i - z i = x i by rw [out,sub_zero]
  change Expansion (center B I) (project B S)
  rw [eq]
  exact (release hp G good).read (Subtype.val : S → ι)

theorem pad {A : Submodule (ZMod 2) (ι → ZMod 2)} (S : Set ι)
    (h : Expansion A (project B S)) : Expansion A (keep B S) := by
  let Z : Submodule (ZMod 2) (Unit → ZMod 2) := ⊥
  let pick : ι → Unit ⊕ S := fun i ↦ if hi : i ∈ S then .inr ⟨i,hi⟩ else .inl ()
  suffices eq : keep B S = copies (directSum Z (project B S)) pick by
    rw [eq]
    exact (h.independent (show Regular Z from regular_bot)).read pick
  ext x
  rw [keep,mem_cutSum,Submodule.mem_bot]
  constructor
  · rintro ⟨left,right⟩
    refine mem_copies.mpr ⟨Sum.elim (0 : Unit → ZMod 2) (restrictCoords (ZMod 2) S x),
      mem_directSum.mpr ⟨Z.zero_mem,left⟩,?_⟩
    funext i
    by_cases hi : i ∈ S
    · simp [pick,hi]
    have e : x i = 0 := congrFun right ⟨i,hi⟩
    simp [pick,hi,e]
  intro hx
  obtain ⟨y,hy,rfl⟩ := mem_copies.mp hx
  obtain ⟨zero,left⟩ := mem_directSum.mp hy
  have eq : restrictCoords (ZMod 2) S (read (ZMod 2) pick y) = y ∘ Sum.inr :=
    funext fun i ↦ by simp [pick,i.property]
  refine ⟨eq.symm ▸ left,?_⟩
  have e : y (.inl ()) = 0 := congrFun (show y ∘ Sum.inl = 0 from zero) ()
  funext i
  simp [pick,show i.val ∉ S from i.property,e]

end GoodExpansion

theorem goodExpansion : GoodExpansion := by
  intro ι C _ _ B p I G hp good
  exact GoodExpansion.pad _ (GoodExpansion.read_region hp G good)

theorem goodDistance : GoodDistance := by
  intro ι C _ _ B p I G hp good
  exact (GoodExpansion.read_region hp G good).bound

end GroupOptimization.GeneralDeltaIP.Block
