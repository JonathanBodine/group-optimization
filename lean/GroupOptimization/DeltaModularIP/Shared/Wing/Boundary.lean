import GroupOptimization.DeltaModularIP.Shared.Pair.CellGraph

/-! # The three pair sums of an active triple

Each marked coordinate is the sum of two consecutive readings in a
cyclic numbering. Their equations have two incidences per original
label and one per marker, giving a graphic kernel.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wing

open Binary Block Function
open scoped Classical

namespace Triple

variable {ι : Type} {D : Set ι} {B : Submodule (ZMod 2) (ι → ZMod 2)}

private def turn : Fin 3 → Fin 3 := ![1,2,0]

private def entry {α : Type} (i : α) : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i

private def pairs (e : Fin 3 ≃ D) : Ports ι := fun i ↦
  entry (e i).val + entry (e (turn i)).val

private def equations (e : Fin 3 ≃ D) :
    (D ⊕ Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  LinearMap.pi fun i : Fin 3 ↦ entry (Sum.inl (e i)) +
    entry (Sum.inl (e (turn i))) + entry (Sum.inr i)

private theorem edges (e : Fin 3 ≃ D) : Pair.EdgeMap (equations e) := by
  intro a
  rw [Nat.card_coe_set_eq]
  cases a with
  | inl v =>
    obtain ⟨j,rfl⟩ := e.surjective v
    have ne : j ≠ turn (turn j) := (by decide : ∀ t, t ≠ turn (turn t)) j
    have card : ({j,turn (turn j)} : Set (Fin 3)).ncard = 2 :=
      Set.ncard_eq_two.mpr ⟨_,_,ne,rfl⟩
    refine (Set.ncard_le_ncard ?_).trans card.le
    intro i hi
    by_contra off
    have h₁ : i ≠ j := fun h ↦ off (.inl h)
    have h₂ : turn i ≠ j := by
      rintro rfl
      exact off (.inr ((by decide : ∀ t, t = turn (turn (turn t))) i))
    exact hi (by simp [equations,entry,h₁,h₂])
  | inr j =>
    have small : ({j} : Set (Fin 3)).ncard ≤ 2 := by simp
    refine (Set.ncard_le_ncard ?_).trans small
    intro i hi
    by_contra off
    exact hi (by simp [equations,entry,show i ≠ j from off])

private theorem even (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a = b) x y

private theorem graphic (e : Fin 3 ≃ D) (top : project B D = ⊤) :
    Regular (B.map (mark D (pairs e))) := by
  have eq : B.map (mark D (pairs e)) = LinearMap.ker (equations e) := by
    ext v
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨x,hx,rfl⟩
      funext i
      exact (even _ _).mpr rfl
    intro hz
    have mem : v ∘ Sum.inl ∈ project B D := by rw [top]; exact Submodule.mem_top
    obtain ⟨x,hx,read⟩ := mem_project.mp mem
    refine ⟨x,hx,?_⟩
    funext j
    cases j with
    | inl u => exact congrFun read u
    | inr i =>
      have val (u : D) : x u.val = v (.inl u) := congrFun read u
      change x (e i).val + x (e (turn i)).val = v (.inr i)
      rw [val,val]
      exact (even _ _).mp (congrFun hz i)
  rw [eq]
  let _ := Fintype.ofEquiv (Fin 3) e
  exact Pair.graphicKernel (equations e) (edges e)

private theorem triangle (e : Fin 3 ≃ D) (top : project B D = ⊤) :
    Triangle (B.map (mark D (pairs e))) Sum.inr := by
  refine ⟨Sum.inr_injective,fun a b c ↦ ?_⟩
  constructor
  · rintro ⟨_,⟨x,_,rfl⟩,rfl,rfl,rfl⟩
    exact (by decide : ∀ u v w : ZMod 2, w + u = (u + v) + (v + w))
      (x (e 0)) (x (e 1)) (x (e 2))
  rintro rfl
  let y : Fin 3 → ZMod 2 := ![a,0,b]
  have mem : y ∘ e.symm ∈ project B D := by rw [top]; exact Submodule.mem_top
  obtain ⟨x,hx,read⟩ := mem_project.mp mem
  have val (i) : x (e i).val = y i := by simpa using congrFun read (e i)
  refine ⟨_,⟨x,hx,rfl⟩,?_,?_,?_⟩
  · change x (e 0).val + x (e 1).val = a
    rw [val,val]
    exact add_zero _
  · change x (e 1).val + x (e 2).val = b
    rw [val,val]
    exact zero_add _
  change x (e 2).val + x (e 0).val = a + b
  rw [val,val]
  exact add_comm b a

theorem augment (e : Fin 3 ≃ D) (top : project B D = ⊤)
    (sec : sectionSpace B D = Submodule.span (ZMod 2) {(1 : D → ZMod 2)}) : Augments B D := by
  refine ⟨pairs e,⟨fun x _ ↦ ?_,triangle e top⟩,graphic e top⟩
  rw [sec,Submodule.mem_span_singleton]
  constructor
  · intro zero
    have same (i) : x (e i).val = x (e (turn i)).val := (even _ _).mp (zero i)
    refine ⟨x (e 0).val,?_⟩
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp only [Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,restrictCoords_apply]
    fin_cases i
    · rfl
    · exact same 0
    exact (same 2).symm
  rintro ⟨t,eq⟩ i
  have val (j : D) : x j.val = t := by simpa using (congrFun eq j).symm
  exact (even _ _).mpr ((val (e i)).trans (val (e (turn i))).symm)

end Triple

theorem tripleRegular :
    open Finset Matrix Module in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι),
      ThreeConnected B → Active B D → Nat.card D = 3 → Augments B D := by
  intro ι _ B D h act size
  obtain ⟨top,sec⟩ := triple_section h act size
  rw [Nat.card_eq_fintype_card] at size
  exact Triple.augment (Fintype.equivFinOfCardEq size).symm top sec

theorem suppliers :
    open Finset Matrix Module in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (P : Set ι → Prop) (p : ι → C) (I : Set ι), ThreeConnected B → System B P p I →
      ∀ c, BadWing B (fiber p c) → Shows (center B I) (fiber p c) (fiber p c) := by
  intro ι C _ _ B P p I h sys c bad
  have lower := cutOrder_le_card B (fiber p c)
  rw [bad.1,← Nat.card_eq_fintype_card] at lower
  obtain ⟨active,_,showOn⟩ := sys.wings c lower
  have ne : Nat.card (fiber p c) ≠ 3 := fun eq ↦ bad.2 (tripleRegular B _ h active eq)
  have := active.1
  exact showOn (by omega)

end GroupOptimization.DeltaModularIP.Shared.Wing

end
