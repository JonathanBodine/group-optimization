import GeneralDeltaChallenges.AstraRegularSelected
import GeneralDeltaIP.MarkBound.Results

/-! # Assigning blocks when only two of the three directions occur inside -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Blocks

open Binary Block Wing Finset Function
open scoped Classical

open Mark Module

variable {ι C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {I D : Set ι} {M : Finset C}

open Mark.Majorities

structure Directions (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι) (e : Fin 3 → ι) : Prop where
  first : e 0 ∈ D
  second : e 1 ∈ D
  tri : Triangle B e
  detect : ∀ x ∈ B, x (e 0) = 0 → x (e 1) = 0 → ∀ k ∈ D, x k = 0

variable {e : Fin 3 → ι}

theorem Directions.sum (h : Directions B D e) : SumLaw B e :=
  fun x hx ↦ (h.tri.2 _ _ _).mp ⟨x,hx,rfl,rfl,rfl⟩

theorem Directions.zeros (h : Directions B D e) (x) (hx : x ∈ B)
    (zero : ∀ i ∈ D, x i = 0) : ∀ i, x (e i) = 0 := by
  intro i
  fin_cases i
  · exact zero _ h.first
  · exact zero _ h.second
  exact (h.sum _ hx).trans (by rw [zero _ h.first,zero _ h.second,zero_add])

theorem Directions.formulas [Fintype ι] (h : Directions B D e) (i) (hi : i ∈ D) :
    (∀ x ∈ B, x i = 0) ∨ ∃ j, ∀ x ∈ B, x i = x (e j) :=
  Port.reads_triangle h.tri (LinearMap.proj i) (fun x hx hz ↦ h.detect x hx (hz 0) (hz 1) i hi)

theorem directions [Fintype ι] (rank : finrank (ZMod 2) (project B D) = 2)
    (supplies : Shows B D Set.univ) : ∃ e, Directions B D e := by
  obtain ⟨i,hi,j,hj,attain,read⟩ := Representatives.pair rank
  obtain ⟨x,hx,xi,xj⟩ := attain 1 0
  obtain ⟨y,hy,yi,yj⟩ := attain 0 1
  have diff : x i ≠ x j := by simp [xi,xj]
  obtain ⟨k,_,sum⟩ := supplies.sums i hi j hj ⟨x,hx,diff⟩
  have ij : i ≠ j := fun eq ↦ diff (congrArg x eq)
  have ik : i ≠ k := fun eq ↦ by simpa [sum y hy,yi,yj] using congrArg y eq
  have jk : j ≠ k := fun eq ↦ by simpa [sum x hx,xi,xj] using congrArg x eq
  refine ⟨![i,j,k],hi,hj,⟨?_,?_⟩,read⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [ij,ik,jk,ij.symm,ik.symm,jk.symm]
  intro a b c
  change (∃ w ∈ B, w i = a ∧ w j = b ∧ w k = c) ↔ c = a + b
  constructor
  · rintro ⟨w,hw,rfl,rfl,rfl⟩
    exact sum w hw
  rintro rfl
  obtain ⟨w,hw,wi,wj⟩ := attain a b
  exact ⟨w,hw,wi,wj,by rw [sum w hw,wi,wj]⟩


theorem supplies {c : C} [Fintype ι] [Fintype C] (hp : Pivots B p I)
    (order : cutOrder B (fiber p c) ≤ 2)
    (shown : cutOrder B (fiber p c) = 2 → Shows (center B I) (fiber p c) Set.univ) :
    Shows (center B I) (fiber p c) Set.univ := by
  by_cases two : cutOrder B (fiber p c) = 2
  · exact shown two
  rintro g reads ⟨x,hx,ne⟩
  obtain ⟨S,size,eq⟩ := reads.sparse
  rw [hp.fiber_rank] at size
  have pos : 0 < S.card := by
    apply card_pos.mpr
    by_contra! empty
    exact ne (by simp [eq x hx,empty])
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  exact ⟨i,Set.mem_univ _,fun y hy ↦ by simpa using (eq y hy).symm⟩

theorem known {S : Set ι} {e : Fin 3 → ι} (reads : Directions B D e) (h : votes e S) :
    Knows B S D := by
  intro x hx zero
  suffices h : ∀ i, x (e i) = 0 from reads.detect _ hx (h 0) (h 1)
  have sum : x (e 2) = x (e 0) + x (e 1) :=
    (reads.tri.2 _ _ _).mp ⟨x,hx,rfl,rfl,rfl⟩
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
theorem chooseSide [Fintype ι] {p : ι → C} {I : Set ι}
    (sys : ∀ c, Shows (center B I) (fiber p c) Set.univ) (c : C) (S : Set ι) :
    Knows (center B I) S (fiber p c) ∨ Knows (center B I) Sᶜ (fiber p c) := by
  by_contra bad
  unfold Knows at bad
  push Not at bad
  obtain ⟨⟨x,hx,left,i,hi,ni⟩,⟨y,hy,right,j,hj,nj⟩⟩ := bad
  have yi := right i (fun h ↦ ni (left i h))
  have xj := left j (by by_contra h; exact nj (right j h))
  have sums := (sys c).sums
  obtain ⟨k,_,eq⟩ := sums i hi j hj ⟨x,hx,fun he ↦ ni (he.trans xj)⟩
  have xk : x k ≠ 0 := by rwa [eq x hx,xj,add_zero]
  have yk := right k (fun h ↦ xk (left k h))
  rw [eq y hy,yi,zero_add] at yk
  exact nj yk

theorem assign {ι C : Type} [Fintype ι] [Fintype C]
    {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {p : ι → C} {I : Set ι} {M : Finset C} {e : ↥M → Fin 3 → ι}
    (sys : ∀ c, Shows (center B I) (fiber p c) Set.univ)
    (reads : ∀ c : ↥M, Directions (center B I) (fiber p c.val) (e c)) (S : Set ι) :
    ∃ T : Finset C, (∀ c : ↥M, c.val ∈ T ↔ votes (e c) S) ∧
      Knows (center B I) S (region p T) ∧ Knows (center B I) Sᶜ (region p T)ᶜ := by
  let T := univ.filter fun c : C ↦ if hc : c ∈ M then votes (e ⟨c,hc⟩) S
    else Knows (center B I) S (fiber p c)
  have mark (c : ↥M) : c.val ∈ T ↔ votes (e c) S := by simp [T,c.property]
  refine ⟨T,mark,?_,?_⟩
  · intro x hx zero i hi
    change p i ∈ T at hi
    by_cases hm : p i ∈ M
    · exact known (reads ⟨p i,hm⟩) ((mark ⟨p i,hm⟩).mp hi) x hx zero i rfl
    have ok : Knows (center B I) S (fiber p (p i)) := by simpa [T,hm] using hi
    exact ok x hx zero i rfl
  intro x hx zero i hi
  change p i ∉ T at hi
  by_cases hm : p i ∈ M
  · have vote := (opposite _ _).mpr (mt (mark ⟨p i,hm⟩).mpr hi)
    exact known (reads ⟨p i,hm⟩) vote x hx zero i rfl
  have bad : ¬ Knows (center B I) S (fiber p (p i)) := by simpa [T,hm] using hi
  exact ((chooseSide sys (p i) S).resolve_left bad) x hx zero i rfl


theorem transfer [Fintype ι] [Fintype C] {e : ↥M → Fin 3 → ι}
    (hp : Pivots B p I) (sys : ∀ c, Shows (center B I) (fiber p c) Set.univ)
    (linked : Linked (order B p) M)
    (reads : ∀ c : ↥M, Directions (center B I) (fiber p c.val) (e c)) :
    Links (center B I) e univ 0 := by
  intro S
  obtain ⟨T,mark,left,right⟩ := assign sys reads S
  have a : (side e univ S).card ≤ (M ∩ T).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro c hc
    exact mem_inter.mpr ⟨c.property,(mark c).mpr (mem_filter.mp hc).2⟩
  have b : (side e univ Sᶜ).card ≤ (M \ T).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro c hc
    have no := (Majorities.opposite _ _).mp (mem_filter.mp hc).2
    exact mem_sdiff.mpr ⟨c.property,mt (mark c).mp no⟩
  rw [add_zero]
  refine (Nat.mul_le_mul_left 2 (min_le_min a b)).trans ((linked T).trans ?_)
  unfold Wing.order
  rw [← (clear_eq B p I (region p T) hp (region_whole p T)).2]
  exact Nat.sub_le_sub_right (Nat.add_le_add left.rank right.rank) _


/-- No selected direction can be determined by a different selected block.
Otherwise that pair of blocks would be determined by just three coordinates. -/
theorem independent [Fintype ι] [Fintype C] {e : ↥M → Fin 3 → ι}
    (hp : Pivots B p I) (linked : Linked (order B p) M) (large : 4 ≤ M.card)
    (reads : ∀ c : ↥M, Directions (center B I) (fiber p c.val) (e c))
    {c d : ↥M} (ne : c ≠ d) (i : Fin 3)
    (forced : ∀ x ∈ center B I, (∀ j ∈ fiber p d.val, x j = 0) → x (e c i) = 0) : False := by
  let U := center B I
  let T : Finset C := {c.val,d.val}
  have sub : T ⊆ M := insert_subset c.property (singleton_subset_iff.mpr d.property)
  have two : T.card = 2 := by simp [T,show c.val ≠ d.val from mt Subtype.ext ne]
  have link := linked T
  rw [inter_eq_right.mpr sub,card_sdiff_of_subset sub,two] at link
  have high : 4 ≤ cutOrder U (region p T) := by
    unfold U
    rw [(clear_eq B p I _ hp (region_whole p T)).2]
    unfold order at link
    omega
  let a := if i = 0 then e c 1 else e c 0
  let S : Set ι := {a,e d 0,e d 1}
  have few : S.ncard ≤ 3 := by
    exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (by simp)) _)
  have knows : Knows U S (region p T) := by
    intro x hx zero j hj
    have dead := (reads d).detect x hx (zero _ (by simp [S])) (zero _ (by simp [S]))
    have one := forced x hx dead
    have another := zero a (by simp [S])
    have both : x (e c 0) = 0 ∧ x (e c 1) = 0 := by
      have sum := (reads c).sum _ hx
      fin_cases i <;> simp [a] at one another <;> simp_all only [add_zero,zero_add,and_self]
    rcases mem_insert.mp (show p j ∈ T from hj) with h|h
    · exact (reads c).detect _ hx both.1 both.2 j h
    exact dead j (mem_singleton.mp h)
  have bound := (high.trans (cutOrder_le_finrank_project U _)).trans knows.rank
  have upper := (Submodule.finrank_le (project U S))
  rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at upper
  exact (show ¬4 ≤ 3 by decide) ((bound.trans upper).trans few)

theorem separate [Fintype ι] [Fintype C] {e : ↥M → Fin 3 → ι}
    (hp : Pivots B p I) (linked : Linked (order B p) M) (large : 4 ≤ M.card)
    (reads : ∀ c : ↥M, Directions (center B I) (fiber p c.val) (e c)) :
    Separated e univ ∧ ∀ c d j, e c j ∈ fiber p d.val → c = d := by
  constructor
  · intro c _ d _ ne i j eq
    exact independent hp linked large reads ne i
      (fun x hx hz ↦ eq ▸ (reads d).zeros x hx hz j)
  intro c d j mem
  exact by_contra fun ne ↦ independent hp linked large reads ne j (fun _ _ zero ↦ zero _ mem)

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Blocks
