import GeneralDeltaChallenges.AstraDiskSystems
import GeneralDeltaIP.SignalForbidden.Results

/-! # Translating the layered equations to a timed chart -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Binary Relations Border Timed Signal
open scoped Classical

variable {R C S T : Type} {n m : ℕ} [Fintype R] [Fintype C] [Fintype T]
    {P : Data R C S T} {Z : Set (R × Fin m)} {J : Set (C × Fin (m+1))}
    {p : Offset R T} {x : Bits R} {z : Bits T} {φ ψ : Fin (m+1) → Bits R}

def timing (Z : Set (R × Fin m)) (J : Set (C × Fin (m+1))) : Schedule R C ↥(Zᶜ) J where
  row i := i.val.1
  col j := j.val.1
  time i := -(i.val.2.val : ℤ) - 1
  test j := -(j.val.2.val : ℤ)

def expandZero (Z : Set (R × Fin m)) (w : Bits ↥(Zᶜ)) : Bits (R × Fin m) :=
  fun e ↦ if h : e ∈ Zᶜ then w ⟨e,h⟩ else 0

omit [Fintype R] in
lemma expandZero_inj : Function.Injective (expandZero Z) := by
  intro u v eq
  ext i
  simpa only [expandZero,dite_eq_left i.property] using congrFun eq i.val

omit [Fintype R] in
lemma expandZero_eq {ξ : Bits (R × Fin m)} (h : ∀ e ∈ Z, ξ e = 0) :
    expandZero Z (fun i ↦ ξ i.val) = ξ := by
  funext e
  by_cases he : e ∈ Z
  · simp [expandZero,he,h e he]
  simp [expandZero,he]

lemma prefixCollect (Z : Set (R × Fin m)) (w : Bits ↥(Zᶜ)) (l : Fin (m+1)) :
    partialSum (expandZero Z w) l =
      collect (fun i : ↥(Zᶜ) ↦ i.val.1) (fun i ↦ if i.val.2.val < l.val then w i else 0) := by
  funext i
  let f := fun e : R × Fin m ↦
    if e.1 = i then (if e.2.val < l.val then expandZero Z w e else 0) else 0
  have all : partialSum (expandZero Z w) l i = ∑ e, f e := by
    rw [Fintype.sum_prod_type]
    simp [f,partialSum]
  rw [all,← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ Zᶜ)]
  have hz : (∑ e : {i // ¬ i ∈ Zᶜ}, f e.val) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    simp only [f,expandZero,dite_eq_right e.property,ite_self]
  rw [hz,add_zero]
  unfold collect
  apply Finset.sum_congr rfl
  intro e _
  simp only [f,expandZero,dite_eq_left e.property]

omit [Fintype C] in
lemma totalCollect (Z : Set (R × Fin m)) (J : Set (C × Fin (m+1))) (w : Bits ↥(Zᶜ)) :
    totals (expandZero Z w) = collect (timing Z J).row w := by
  unfold totals
  rw [prefixCollect]
  simp only [Fin.val_last,Fin.isLt,ite_true]
  rfl

omit [Fintype C] in
lemma readCollect (Z : Set (R × Fin m)) (J : Set (C × Fin (m+1))) (w : Bits ↥(Zᶜ))
    (j : J) : partialSum (expandZero Z w) j.val.2 =
      collect (timing Z J).row (atTest (timing Z J) w j) := by
  rw [prefixCollect]
  apply congrArg (collect (timing Z J).row)
  funext i
  simp only [atTest,timing]
  apply if_congr _ rfl rfl
  omega

omit [Fintype C] in
lemma systemChart (P : Data R C S T) (Z : Set (R × Fin m)) (J : Set (C × Fin (m+1)))
    (w : Bits ↥(Zᶜ)) (z : Bits T) :
    system P Z J z (expandZero Z w) ↔
      ∀ j : J, evaluate (table P (timing Z J).row (timing Z J).col
        (timing Z J).time (timing Z J).test).entry w j = z ⬝ᵥ P.feed ((timing Z J).col j) := by
  have pins : ∀ e ∈ Z, expandZero Z w e = 0 := by
    intro e he
    simp [expandZero,he]
  unfold system
  rw [and_iff_right pins,Subtype.forall]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [totalCollect Z J, readCollect Z J w ⟨j,hj⟩, readTest]
  exact (show ∀ a b c : ZMod 2, a+b+c = 0 ↔ a+c = b by decide) _ _ _


lemma systemNonzero (good : admissible P) (free : Zᶜ.Nonempty)
    (sol : ∀ z, ∃! ξ, system P Z J z ξ) :
    ∃ z ξ, system P Z J z ξ ∧ evaluate P.out (totals ξ) ≠ 0 := by
  by_contra! zero
  have : Nonempty ↥(Zᶜ) := free.to_subtype
  let M := timing Z J
  let A := table P M.row M.col M.time M.test
  have inj : detects A.entry := by
    intro w h
    have ok (v : Bits ↥(Zᶜ)) (hv : evaluate A.entry v = 0) :
        system P Z J 0 (expandZero Z v) := by
      apply (systemChart _ _ _ _ _).mpr
      intro j
      change evaluate A.entry v j = _
      rw [hv, Pi.zero_apply,zero_dotProduct]
    exact expandZero_inj ((sol 0).unique (ok w h) (ok 0 (by ext; simp [evaluate])))
  apply noSilent A (good M.row M.col M.time M.test) inj
  intro t
  let z : Bits T := Pi.single t 1
  obtain ⟨ξ,hξ,_⟩ := sol z
  let w : Bits ↥(Zᶜ) := fun i ↦ ξ i.val
  have eq : expandZero Z w = ξ := expandZero_eq hξ.1
  have hw := (systemChart P Z J w z).mp (eq.symm ▸ hξ)
  refine ⟨w,funext fun j ↦ ?_,?_⟩
  · exact (hw j).trans (by simp [z,A,M,table])
  have silent := zero z ξ hξ
  rw [← eq,totalCollect Z J,collectEval] at silent
  exact silent

lemma unpinned (count : Z.ncard + J.ncard ≤ Fintype.card R * m) (read : J.Nonempty) :
    Zᶜ.Nonempty := by
  by_contra h
  have eq : Z = univ := eq_univ_of_forall fun e ↦ by_contra fun he ↦ h ⟨e,he⟩
  rw [eq,ncard_univ,Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card] at count
  have pos : 0 < J.ncard := (ncard_pos (Set.toFinite _)).mpr read
  omega

theorem forbiddenSystems : ForbiddenSystems := by
  intro R C S T _ _ _ P good m Z J count read sol
  exact systemNonzero good (unpinned count read) sol

end GroupOptimization.GeneralDeltaIP.Astra.Disk
