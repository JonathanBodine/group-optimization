import GeneralDeltaIP.Paper5.Trace

/-! # Two feasible child solutions with unchanged total cost and label -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Matrix Finset ResiduePatterns
open scoped Classical

variable {G : Type} [AddCommGroup G] {n h : ℕ}
open GroupOptimization.Ports GroupConstrainedIP

variable {T : Matrix (Fin h) (Fin n) ℤ} {τ : Fin 3 ↪ Fin n}
    {x y l u : Fin n → ℤ} {q : Triple} {γ : (Fin n → ℤ) →+ G} {r : G}

theorem atPort (τ : Fin 3 ↪ Fin n) (q : Triple) (l : Fin n → ℤ) (i : Fin 3) :
    level τ q l (τ i) = q i := by
  have e : ∃ j, τ j = τ i := ⟨i,rfl⟩
  rw [level,dite_eq_left e,τ.injective e.choose_spec]

theorem inFiber :
    x ∈ fiber T τ l u γ q r ↔ T *ᵥ x = 0 ∧ γ x = r ∧ x ∘ τ = q ∧
      ∀ i ∉ Set.range τ, l i ≤ x i ∧ x i ≤ u i := by
  simp only [fiber,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨lo,hi⟩,ker,lab⟩
    refine ⟨ker,lab,?_,?_⟩
    · funext i
      exact le_antisymm ((hi _).trans_eq (atPort τ q u i)) ((atPort τ q l i).symm.trans_le (lo _))
    intro i e
    have a := lo i
    have b := hi i
    change ¬ ∃ j, τ j = i at e
    rw [level,dite_eq_right e] at a b
    exact ⟨a,b⟩
  rintro ⟨ker,lab,ports,bounds⟩
  have both (i : Fin n) : level τ q l i ≤ x i ∧ x i ≤ level τ q u i := by
    by_cases e : i ∈ Set.range τ
    · obtain ⟨j,rfl⟩ := e
      rw [atPort,atPort,show x (τ j) = q j from congrFun ports j]
      exact ⟨le_rfl,le_rfl⟩
    change ¬ ∃ j, τ j = i at e
    rw [level,level,dite_eq_right e,dite_eq_right e]
    exact bounds i e
  exact ⟨⟨fun i ↦ (both i).1,fun i ↦ (both i).2⟩,ker,lab⟩

theorem meetJoin {a b : Triple} {s : G} (tu : T.IsTotallyUnimodular)
    (plane : ZeroTrace T τ) (ha : x ∈ fiber T τ l u γ (trace3 a) r)
    (hb : y ∈ fiber T τ l u γ (trace3 b) s) :
    ∃ z w, z ∈ fiber T τ l u γ (trace3 (a ⊓ b)) (γ z) ∧
      w ∈ fiber T τ l u γ (trace3 (a ⊔ b)) (γ w) ∧ z + w = x + y ∧ γ z + γ w = r + s := by
  obtain ⟨hx,labx,px,bdx⟩ := inFiber.mp ha
  obtain ⟨hy,laby,py,bdy⟩ := inFiber.mp hb
  have eq : (y-x) ∘ τ = trace3 b - trace3 a := by rw [← px,← py]; rfl
  obtain ⟨order,sum⟩ := traceOrder a b
  obtain ⟨d,ker,inside,read⟩ := kernelPortion (x := y-x) tu plane
    (by rw [mulVec_sub,hx,hy,sub_self]) (lattice_sub (traceZero (a ⊓ b)) (traceZero a))
    (by rwa [eq])
  have good (i) (m : i ∉ Set.range τ) :
      (l i ≤ (x+d) i ∧ (x+d) i ≤ u i) ∧ (l i ≤ (y-d) i ∧ (y-d) i ≤ u i) := by
    have p := inside i
    have e := bdx i m
    have w := bdy i m
    simp only [Pi.add_apply,Pi.sub_apply] at p ⊢
    omega
  refine ⟨x+d,y-d,inFiber.mpr ⟨?_,rfl,?_,fun i e ↦ (good i e).1⟩,
    inFiber.mpr ⟨?_,rfl,?_,fun i e ↦ (good i e).2⟩,by abel,?_⟩
  · rw [mulVec_add,hx,ker,add_zero]
  · change x ∘ τ + d ∘ τ = _
    rw [px,read]
    abel
  · rw [mulVec_sub,hy,ker,sub_self]
  · change y ∘ τ - d ∘ τ = _
    apply add_left_cancel (a := trace3 (a ⊓ b))
    rw [py,read,sum]
    abel
  rw [map_add,map_sub,labx,laby]
  abel

theorem childConvolution : ChildConvolution := by
  intro G _ n h T τ l u c γ tu plane a b r s
  rcases (fiber T τ l u γ (trace3 a) r).eq_empty_or_nonempty with e | left
  · exact ⟨r,s,rfl,by simp [child,e]⟩
  rcases (fiber T τ l u γ (trace3 b) s).eq_empty_or_nonempty with e | right
  · exact ⟨r,s,rfl,by simp [child,e]⟩
  obtain ⟨x,hx,px⟩ := exists_mem_eq_inf _ left (fun x ↦ (↑(c ⬝ᵥ x) : WithTop ℤ))
  obtain ⟨y,hy,py⟩ := exists_mem_eq_inf _ right (fun x ↦ (↑(c ⬝ᵥ x) : WithTop ℤ))
  obtain ⟨z,w,hz,hw,eq,lab⟩ := meetJoin tu plane hx hy
  refine ⟨_,_,lab,?_⟩
  unfold child
  rw [px,py,← WithTop.coe_add,← dotProduct_add,← eq,dotProduct_add,WithTop.coe_add]
  exact add_le_add (inf_le hz) (inf_le hw)

end GroupOptimization.GeneralDeltaIP.Paper.S5
