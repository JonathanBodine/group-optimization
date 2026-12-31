import GeneralDeltaChallenges.CliqueSeam
import GeneralDeltaIP.CliqueReadPair.Results

/-! # An unrestricted mark space gives a pair map on physical words -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Matrix Module Binary Function Relations
open scoped Classical

namespace FreeRead

variable {E T : Type} [Fintype E] [Fintype T]

/-- Evaluate a physical word on a chosen lift of each unit mark. -/
def reading (r : T → Bits (E ⊕ T)) : Bits E →ₗ[ZMod 2] Bits T where
  toFun w i := w ⬝ᵥ phys E T (r i)
  map_add' _ _ := funext fun _ ↦ add_dotProduct _ _ _
  map_smul' _ _ := funext fun _ ↦ smul_dotProduct _ _ _

theorem mapping (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits T)
    (simple : ∀ x, Pair.Elementary X x → ∃ i j, f x = pair i j) :
    Pair.Mapping X f := by
  constructor
  · let g := (parity (Set.univ : Set T)).comp f
    have sub : X ≤ LinearMap.ker g := by
      refine (span_elementary X).trans (Submodule.span_le.mpr ?_)
      intro x hx
      obtain ⟨i,j,eq⟩ := simple _ hx
      apply LinearMap.mem_ker.mpr
      change parity Set.univ (f x) = 0
      rw [eq,pair,map_add,parity_single,parity_single]
      simp [double_zero]
    intro x hx
    simpa [g,parity] using LinearMap.mem_ker.mp (sub hx)
  intro x hx
  obtain ⟨i,j,eq⟩ := simple _ hx
  rw [eq,Nat.card_coe_set_eq]
  by_cases ne : i = j
  · simp [ne,self_pair]
  rw [support_pair ne,Set.ncard_pair ne]

end FreeRead

theorem freeMap : FreeMap := by
  intro E T _ _ B full simple
  have lift (i : T) : ∃ z ∈ B, marks E T z = Pi.single i 1 := by
    have h : Pi.single i 1 ∈ B.map (marks E T) := by rw [full]; trivial
    exact h
  choose r mem value using lift
  let f := FreeRead.reading r
  have read (w) (i) : f w i = w ⬝ᵥ phys E T (r i) := rfl
  refine ⟨f,FreeRead.mapping _ _ ?_,?_⟩
  · intro w hw
    obtain ⟨i,j,eq⟩ := simple w hw
    refine ⟨i,j,?_⟩
    funext t
    rw [read,eq _ (mem t)]
    change marks E T (r t) i + marks E T (r t) j = pair i j t
    rw [value]
    simp only [pair,Pi.add_apply,Pi.single_apply,eq_comm]
  ext w
  constructor
  · intro hw
    have zero (z) (hz : z ∈ B) : w ⬝ᵥ phys E T z = 0 :=
      (dotProduct_comm _ _).trans (mem_dual.mp hw _ ⟨z,hz,rfl⟩)
    exact ⟨(mem_insideWords _ _).mpr (fun z hz _ ↦ zero z hz),
      LinearMap.mem_ker.mpr (funext fun i ↦ zero _ (mem i))⟩
  rintro ⟨⟨y,hy,rfl⟩,kill⟩
  have mark : marks E T y = 0 := by
    funext i
    have eq := mem_dual.mp hy _ (mem i)
    have zero := congrFun (LinearMap.mem_ker.mp kill) i
    rw [read,Pi.zero_apply] at zero
    rw [Vertices.split,dotProduct_comm (phys E T (r i)),zero,zero_add,value,
      single_dotProduct,one_mul] at eq
    exact eq
  apply mem_dual.mpr
  rintro _ ⟨z,hz,rfl⟩
  have eq := mem_dual.mp hy z hz
  rwa [Vertices.split,mark,dotProduct_zero,add_zero] at eq

end GroupOptimization.GeneralDeltaIP.Clique
