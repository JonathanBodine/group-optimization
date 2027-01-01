import GeneralDeltaIP.AstraStars.Ten

/-! # Equality of the exceptional displays with label padding -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose

open GroupSFM.Machine Binary PortChart Paper.S4 Paper.S4.Center
open Paper.S4.Pruning (Tree)
open scoped Classical

variable {e n m k : ℕ}

open Matrix Module

variable {U : DisplayTree.Space e} {V : DisplayTree.Space n} {E : Set (Fin n)}

structure Pad (U : DisplayTree.Space e) (V : DisplayTree.Space n) (E : Set (Fin n)) where
  R : (Fin e → Bin) → (Fin n → Bin) → Prop
  all_left : ∀ x ∈ U, ∃ y ∈ V, R x y
  all_right : ∀ y ∈ V, ∃ x ∈ U, R x y
  see : ∀ i ∈ E, ∃ a, ∀ x y, R x y → y i = x a
  cover : ∀ a, ∃ i ∈ E, ∀ x y, R x y → y i = x a
  absent : ∀ i ∉ E, ∀ y ∈ V, y i = 0

set_option maxHeartbeats 1000000 in
theorem ten_inj : Function.Injective ten.col := by
  suffices ∀ i j : Fin 10, i ≠ j → ∃ a, ten a i ≠ ten a j from
    fun i j eq ↦ by
      by_contra n
      obtain ⟨a,h⟩ := this i j n
      exact h (congrFun eq a)
  decide

theorem Pad.labels (P : Pad U V E) (h : parallel Set.univ U) : parallel E V := by
  obtain ⟨g,onto,rep⟩ := h
  simp only [Set.indicator_univ] at rep
  choose a see using P.see
  let f (i : Fin n) := if hi : i ∈ E then g (a i hi) else 0
  have agree (x) (hx : x ∈ BinaryCode.space ten) (y) (hy : y ∈ V) (r : P.R (x ∘ g) y) :
      E.indicator (x ∘ f) = y := by
    ext i
    by_cases hi : i ∈ E
    · rw [Set.indicator_of_mem hi,see i hi _ _ r]
      simp [f,hi]
    rw [Set.indicator_of_notMem hi,P.absent i hi y hy]
  refine ⟨f,fun b ↦ ?_,fun y ↦ ?_⟩
  · obtain ⟨c,_,rfl⟩ := onto b
    obtain ⟨i,hi,eq⟩ := P.cover c
    refine ⟨i,hi,ten_inj (funext fun r ↦ ?_)⟩
    have ht : ten r ∈ BinaryCode.space ten := Submodule.subset_span ⟨r,rfl⟩
    obtain ⟨y,hy,rh⟩ := P.all_left _ ((rep _).mpr ⟨_,ht,rfl⟩)
    have same := congrFun (agree _ ht y hy rh) i
    rw [Set.indicator_of_mem hi,eq _ _ rh] at same
    exact same
  constructor
  · intro hy
    obtain ⟨w,hw,r⟩ := P.all_right y hy
    obtain ⟨x,hx,rfl⟩ := (rep _).mp hw
    exact ⟨x,hx,agree x hx y hy r⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨y,hy,r⟩ := P.all_left _ ((rep _).mpr ⟨_,hx,rfl⟩)
  exact (agree x hx y hy r).symm ▸ hy

theorem parallel_rank (h : parallel E V) : finrank Bin V = 5 := by
  obtain ⟨f,onto,rep⟩ := h
  let t : (Fin 10 → Bin) →ₗ[Bin] (Fin n → Bin) :=
    LinearMap.pi fun i ↦ if i ∈ E then LinearMap.proj (f i) else 0
  have eq (x) : t x = E.indicator (x ∘ f) := by
    ext i
    by_cases hi : i ∈ E <;> simp [t,hi]
  have inj : Function.Injective t := by
    intro x y e
    ext a
    obtain ⟨i,hi,rfl⟩ := onto a
    simpa [eq,hi] using congrFun e i
  have same : V = (BinaryCode.space ten).map t := by
    ext y
    simp only [rep,Submodule.mem_map,eq]
  rw [same,← (Submodule.equivMapOfInjective t inj _).finrank_eq]
  exact ten_rank

theorem Pad.graphic (P : Pad U V E) (h : ∀ x ∈ U, ∀ i j, x i = x j) :
    PathTest.IsGraphic V := by
  by_cases zero : ∀ y ∈ V, y = 0
  · refine ⟨1,fun _ ↦ 0,fun _ ↦ 0,?_⟩
    ext y
    constructor
    · intro hy
      exact ⟨0,by rw [zero y hy,map_zero]⟩
    rintro ⟨x,rfl⟩
    have hz : Subdivision.diff Bin (fun _ : Fin n ↦ (0 : Fin 1)) (fun _ ↦ 0) x = 0 :=
      funext fun i ↦ sub_self _
    rw [hz]
    exact Submodule.zero_mem _
  push Not at zero
  obtain ⟨w,hw,ne⟩ := zero
  obtain ⟨i,nz⟩ := Function.ne_iff.mp ne
  have hi : i ∈ E := by
    by_contra off
    exact nz (P.absent i off w hw)
  have one : w i = 1 := (by decide : ∀ a : Bin, a ≠ 0 → a = 1) _ nz
  let a := fun _ : Fin n ↦ (0 : Fin 2)
  let b := fun j : Fin n ↦ if j ∈ E then (1 : Fin 2) else 0
  have read (y) (hy : y ∈ V) (j : Fin n) : y j = if j ∈ E then y i else 0 := by
    split
    · next hj =>
      obtain ⟨x,hx,r⟩ := P.all_right y hy
      obtain ⟨l,hl⟩ := P.see i hi
      obtain ⟨m,hm⟩ := P.see j hj
      exact (hm x y r).trans ((h x hx m l).trans (hl x y r).symm)
    exact P.absent j (by assumption) _ hy
  refine ⟨2,a,b,?_⟩
  ext y
  constructor
  · intro hy
    refine ⟨![0,y i],funext fun j ↦ ?_⟩
    rw [read y hy j]
    by_cases hj : j ∈ E <;> simp [Subdivision.diff,a,b,hj]
  rintro ⟨x,rfl⟩
  have vals : Subdivision.diff Bin a b x = (x 1 - x 0) • w := by
    ext j
    rw [Pi.smul_apply,read w hw j,one]
    by_cases hj : j ∈ E <;> simp [Subdivision.diff,a,b,hj]
  rw [vals]
  exact V.smul_mem _ hw

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose
