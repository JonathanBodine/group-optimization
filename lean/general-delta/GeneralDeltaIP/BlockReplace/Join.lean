import GeneralDeltaIP.BlockReplace.Pack

/-! # A joint exterior projection with two independent interior spaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block.Replacement

open Binary Module Finset
open scoped Classical

variable {ι C : Type} {S T : Set ι} {P Q : Space ι}

theorem On.indicator (h : On P S) (x : ι → ZMod 2) :
    restrictCoords (ZMod 2) S x ∈ project P S ↔ S.indicator x ∈ P := by
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := mem_project.mp hx
    have ey : y = S.indicator x := by
      funext i
      by_cases hi : i ∈ S
      · rw [Set.indicator_of_mem hi]
        exact congrFun eq ⟨i,hi⟩
      rw [Set.indicator_of_notMem hi,h y hy i hi]
    exact ey ▸ hy
  intro hx
  exact mem_project.mpr ⟨_,hx,funext fun i ↦ Set.indicator_of_mem i.property x⟩

theorem On.split (h : On P S) (g : On Q T) (d : Disjoint S T) (x : ι → ZMod 2) :
    restrictCoords (ZMod 2) (S ∪ T) x ∈ project (P ⊔ Q) (S ∪ T) ↔
      S.indicator x ∈ P ∧ T.indicator x ∈ Q := by
  rw [(h.sup g).indicator]
  constructor
  · intro hx
    obtain ⟨y,hy,z,hz,eq⟩ := Submodule.mem_sup.mp hx
    have left : S.indicator x = y := by
      funext i
      have ei := congrFun eq i
      by_cases hi : i ∈ S
      · rw [Pi.add_apply,g z hz i (fun ht ↦ Set.disjoint_left.mp d hi ht),add_zero,
          Set.indicator_of_mem (show i ∈ S ∪ T from .inl hi)] at ei
        rw [Set.indicator_of_mem hi,ei]
      rw [Set.indicator_of_notMem hi,h y hy i hi]
    have right : T.indicator x = z := by
      funext i
      have ei := congrFun eq i
      by_cases hi : i ∈ T
      · rw [Pi.add_apply,h y hy i (fun hs ↦ Set.disjoint_left.mp d hs hi),zero_add,
          Set.indicator_of_mem (show i ∈ S ∪ T from .inr hi)] at ei
        rw [Set.indicator_of_mem hi,ei]
      rw [Set.indicator_of_notMem hi,g z hz i hi]
    rwa [left,right,and_iff_right hy]
  rintro ⟨hx,hy⟩
  rw [Set.indicator_union_of_disjoint d]
  exact Submodule.mem_sup.mpr ⟨_,hx,_,hy,rfl⟩

theorem pack_iff (p : ι → C) (T : Finset C) (M : ∀ c, Space (fiber p c))
    (x : ι → ZMod 2) :
    (region p T).indicator x ∈ pack p T M ↔
      ∀ c ∈ T, restrictCoords (ZMod 2) (fiber p c) x ∈ M c := by
  refine ⟨fun hx c hc ↦ ?_,pack_indicator p T M⟩
  have eq : restrictCoords (ZMod 2) (fiber p c) ((region p T).indicator x) =
      restrictCoords (ZMod 2) (fiber p c) x := by
    funext i
    have hi : p i.val = c := i.property
    exact Set.indicator_of_mem (show i.val ∈ region p T from
      (show p i.val ∈ T from hi.symm ▸ hc)) x
  rw [← eq]
  exact pack_read p T M hx c

def assemble (B : Space ι) (S T : Set ι) (P Q : Space ι) : Space ι :=
  cutSum (S ∪ T) (project (P ⊔ Q) (S ∪ T)) (project B (S ∪ T)ᶜ)

theorem mem_assemble (B : Space ι) (h : On P S) (g : On Q T) (d : Disjoint S T)
    (x : ι → ZMod 2) :
    x ∈ assemble B S T P Q ↔
      restrictCoords (ZMod 2) (S ∪ T)ᶜ x ∈ project B (S ∪ T)ᶜ ∧
      S.indicator x ∈ P ∧ T.indicator x ∈ Q := by
  rw [assemble,mem_cutSum,h.split g d,and_comm]

variable [Fintype ι]

theorem rank_assemble (B : Space ι) (h : On P S) (g : On Q T) (d : Disjoint S T) :
    finrank (ZMod 2) (assemble B S T P Q) = finrank (ZMod 2) P +
      finrank (ZMod 2) Q + finrank (ZMod 2) (project B (S ∪ T)ᶜ) := by
  rw [assemble,finrank_cutSum,(h.sup g).rank_project,h.rank g d]

theorem cost_assemble (B : Space ι) (h : On P S) (g : On Q T) (d : Disjoint S T)
    (hp : Regular P) (hq : Regular Q) :
    regularDistance (assemble B S T P Q) ≤ regularDistance (project B (S ∪ T)ᶜ) := by
  apply (regularDistance_cutSum_le _ _ _).trans
  rw [((h.regular g d hp hq).project _).zero,zero_add]

end GroupOptimization.GeneralDeltaIP.Block.Replacement
