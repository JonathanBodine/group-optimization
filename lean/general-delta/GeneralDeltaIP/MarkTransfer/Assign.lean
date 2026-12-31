import GeneralDeltaChallenges.Mark
import GeneralDeltaIP.WingPairs.Results

/-! # Assigning entire blocks to shores of the original center -/

namespace GroupOptimization.GeneralDeltaIP.Mark.Majorities

open Module Binary Block Wing Finset
open scoped Classical

variable {ι C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {S D : Set ι}

/-- Vanishing on the shore forces vanishing on the block. -/
def Knows (U : Submodule (ZMod 2) (ι → ZMod 2)) (S D : Set ι) : Prop :=
  ∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∀ j ∈ D, x j = 0

theorem Knows.rank [Fintype ι] (h : Knows U S D) :
    finrank (ZMod 2) (project U D) ≤ finrank (ZMod 2) (project U S) := by
  have sub : U ⊓ LinearMap.ker (restrictCoords (ZMod 2) S) ≤
      U ⊓ LinearMap.ker (restrictCoords (ZMod 2) D) := by
    rintro x ⟨hx,hx'⟩
    refine ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ h x hx ?_ i i.property)⟩
    exact fun j hj ↦ congrFun (LinearMap.mem_ker.mp hx') ⟨j,hj⟩
  have h₁ := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) S)
  have h₂ := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) D)
  have h₃ := Submodule.finrank_mono sub
  unfold project
  omega

theorem opposite (e : Fin 3 → ι) (S : Set ι) : votes e Sᶜ ↔ ¬ votes e S := by
  simp only [votes, Set.mem_compl_iff]
  tauto

/-- Any two coordinates determine the whole marked block. -/
theorem marked {e : Fin 3 → ι} (reads : ReadsAll U D e) (h : votes e S) :
    Knows U S D := by
  intro x hx zero
  apply reads.2.2 x hx
  have sum : x (e 2) = x (e 0) + x (e 1) :=
    (reads.2.1.2 _ _ _).mp ⟨x,hx,rfl,rfl,rfl⟩
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · intro i
    fin_cases i <;> simp [sum, zero _ a, zero _ b]
  · have eq : x (e 1) = 0 := by simpa [zero _ a,zero _ b] using sum.symm
    intro i
    fin_cases i <;> simp [eq, zero _ a, zero _ b]
  · have eq : x (e 0) = 0 := by simpa [zero _ a,zero _ b] using sum.symm
    intro i
    fin_cases i <;> simp [eq, zero _ a, zero _ b]

/-- Witnesses to both failures would give a represented sum nonzero on
two words of disjoint support. -/
theorem either [Fintype ι] {P : Set ι → Prop} {p : ι → C} {I : Set ι}
    (sys : System U P p I) (c : C) (S : Set ι) :
    Knows (center U I) S (fiber p c) ∨ Knows (center U I) Sᶜ (fiber p c) := by
  by_contra bad
  unfold Knows at bad
  push Not at bad
  obtain ⟨⟨x,hx,left,i,hi,ni⟩,⟨y,hy,right,j,hj,nj⟩⟩ := bad
  have yi := right i (fun h ↦ ni (left i h))
  have xj := left j (by by_contra h; exact nj (right j h))
  have ne : i ≠ j := fun eq ↦ ni (eq.symm ▸ xj)
  have two : 2 ≤ Nat.card (fiber p c) := by
    rw [Nat.card_coe_set_eq]
    have sub : ({i,j} : Set ι) ⊆ fiber p c := Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)
    simpa [ne] using Set.ncard_le_ncard sub
  have sums := (sys.wings c two).2.1.sums
  obtain ⟨k,_,eq⟩ := sums i hi j hj ⟨x,hx,fun he ↦ ni (he.trans xj)⟩
  have xk : x k ≠ 0 := by rwa [eq x hx,xj,add_zero]
  have yk := right k (fun h ↦ xk (left k h))
  rw [eq y hy,yi,zero_add] at yk
  exact nj yk

end GroupOptimization.GeneralDeltaIP.Mark.Majorities
