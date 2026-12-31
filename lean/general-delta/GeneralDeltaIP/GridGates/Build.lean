import GeneralDeltaIP.GridGates.Read

/-! # Common and independent positions in the local gates -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Function Finset
open scoped Classical

namespace Gates

variable {E : Type} [Fintype E] {C : Set E} {k : ℕ} {p : Fin k → E}

theorem sum_range (inj : Injective p) (x : Bits E) :
    response x (Set.range p) = ∑ i, x (p i) := by
  unfold response
  trans ∑ e ∈ univ.image p, x e
  · apply sum_congr _ (fun _ _ ↦ rfl)
    ext
    simp
  exact sum_image inj.injOn

theorem realize_range (sub : Set.range p ⊆ C) (inj : Injective p)
    (y : Bits (Fin k)) (zero : ∑ i, y i = 0) :
    ∃ x : Bits E, Allows C (Set.range p) x ∧ ∀ i, x (p i) = y i := by
  let x : Bits E := Function.extend p y 0
  have eq (i) : x (p i) = y i := inj.extend_apply _ _ _
  have off : ∀ e ∈ C \ Set.range p, x e = 0 := by
    intro e he
    exact Function.extend_apply' _ _ _ he.2
  refine ⟨x,⟨?_,off⟩,eq⟩
  rw [restrict sub off,sum_range inj]
  simp only [eq,zero]

theorem constant (y : Bits (Fin k)) (same : ∀ i j, y i = y j) :
    ∃ b, ∀ i, b = y i := by
  by_cases ne : Nonempty (Fin k)
  · exact ⟨y ne.some,same ne.some⟩
  exact ⟨0,fun i ↦ (ne ⟨i⟩).elim⟩

end Gates

theorem leftGate : LeftGate := by
  intro E T _ _ C M Q common k d uni inj mem part
  cases common with
  | false =>
    have units : DistinctUnits C M Q := uni
    obtain ⟨p,into,unique,diff⟩ := units
    have sub : Set.range (p ∘ d) ⊆ C := Set.range_subset_iff.mpr fun i ↦ into (mem i)
    have one : Injective (p ∘ d) := fun i j eq ↦ inj (unique (mem i) (mem j) eq)
    refine ⟨_,p ∘ d,sub,fun i ↦ Set.mem_range_self i,?_,?_,?_⟩
    · intro x allow i
      apply Gates.read allow (part i).1.1 (into (mem i))
      rintro _ ⟨j,rfl⟩ ne
      exact diff _ (mem i) _ (mem j) (fun eq ↦ ne (congrArg p eq))
    · intro x allow
      change ∑ i, x ((p ∘ d) i) = 0
      rw [← Gates.sum_range one, ← Gates.restrict sub allow.2]
      exact allow.1
    exact fun y zero ↦ Gates.realize_range sub one y zero
  | true =>
    have pair : ConstantPair C M Q := uni
    obtain ⟨a,ha,b,hb,ne,diff⟩ := pair
    refine ⟨{a,b},fun _ ↦ a,Gates.pair_inside ha hb,fun _ ↦ Set.mem_insert _ _,?_,?_,?_⟩
    · exact fun x allow i ↦ Gates.pair_read allow (part i).1.1 ha (diff _ (mem i))
    · exact fun _ _ _ _ ↦ rfl
    intro y same
    obtain ⟨v,eq⟩ := Gates.constant y same
    obtain ⟨x,allow,read⟩ := Gates.realize_pair ha hb ne v
    exact ⟨x,allow,fun i ↦ read.trans (eq i)⟩

theorem rightGate_of_twoMasks (h : TwoMasks) : RightGate := by
  intro E _ C S T s t
  obtain ⟨a,ha,b,hb,ne,left,right⟩ := h C S T s t
  exact ⟨{a,b},Gates.pair_inside ha hb,a,Set.mem_insert _ _,
    fun _ allow ↦ ⟨Gates.pair_read allow s.1.1 ha left,Gates.pair_read allow t.1.1 ha right⟩,
    Gates.realize_pair ha hb ne⟩

end GroupOptimization.GeneralDeltaIP.Grid
