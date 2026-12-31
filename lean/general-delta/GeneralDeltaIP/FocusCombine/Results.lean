import GeneralDeltaIP.FocusView.Results
import GeneralDeltaChallenges.FocusCore

/-! # Reassembling unions of blocks through a one-reading center -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block GroupOptimization.GeneralDeltaIP.Flag

variable {E M I J C : Type} {U : Space E} {Z : Space M} {X : Space I} {x y : Bits E}
    {S T D R : Set E} {p : E → C} {q : C → Set M} {f : Bits E →ₗ[ZMod 2] Bits M}
    {P : Set E → Prop} {A : Set C} {c : C} {b k : ℕ}

theorem merge : Merge := by
  intro E M C _ _ _ U Z p q f h J d
  refine ⟨h.image,?_,?_⟩
  · intro j
    obtain ⟨c,hc⟩ := h.cover j
    exact ⟨d c,c,rfl,hc⟩
  exact fun x hx j ↦ wholeView U Z p q f h x hx (fiber d j)

theorem View.maps (h : View U Z p q f) (hx : x ∈ U) : f x ∈ Z :=
  h.image ▸ (show f x ∈ U.map f from ⟨_,hx,rfl⟩)

theorem View.lift (h : View U Z p q f) {z : Bits M} (hz : z ∈ Z) :
    ∃ x ∈ U, f x = z := by
  rw [← h.image] at hz
  exact hz

theorem View.same (h : View U Z p q f) (hx : x ∈ U) (hy : y ∈ U)
    (eq : Set.EqOn x y (fiber p c)) : Set.EqOn (f x) (f y) (q c) := by
  have z := h.off (U.sub_mem hx hy) c (fun i hi ↦ sub_eq_zero.mpr (eq hi))
  rw [map_sub] at z
  exact fun i hi ↦ sub_eq_zero.mp (z hi)

variable {a : E → M}

theorem View.action (h : View U Z a (units M) f) (hx : x ∈ U) (B : Set M)
    (keep : (a ⁻¹' B).indicator x ∈ U) :
    f ((a ⁻¹' B).indicator x) = B.indicator (f x) := by
  funext j
  by_cases hj : j ∈ B
  · rw [Set.indicator_of_mem hj]
    apply h.same keep hx (c := j) _ (show j ∈ units M j from rfl)
    intro i hi
    exact Set.indicator_of_mem (show i ∈ a ⁻¹' B by change a i ∈ B; rwa [show a i = j from hi]) x
  rw [Set.indicator_of_notMem hj]
  apply h.off keep j _ (show j ∈ units M j from rfl)
  intro i hi
  exact Set.indicator_of_notMem (show i ∉ a ⁻¹' B from fun h ↦ hj ((show a i = j from hi) ▸ h)) _

theorem seen_units (B : Set M) : seen (units M) B = B := by
  ext i
  simp [seen,units]

theorem View.keep [Fintype E] [Fintype M] (h : View U Z a (units M) f)
    (hx : x ∈ U) (B : Set M) (keep : B.indicator (f x) ∈ Z) :
    (a ⁻¹' B).indicator x ∈ U := by
  obtain ⟨y,hy,image⟩ := h.lift keep
  have first := wholeView _ _ _ _ _ h (x-y) (U.sub_mem hx hy) B
  have last := wholeView _ _ _ _ _ h y hy Bᶜ
  rw [seen_units,map_sub,image] at first
  rw [seen_units,image] at last
  have u := (first.mp (fun i hi ↦ by simp [hi])).1
  have v := (last.mp (fun i hi ↦ Set.indicator_of_notMem hi _)).1
  have eq : (a ⁻¹' B).indicator (x-y) + (y-(a ⁻¹' Bᶜ).indicator y) = (a ⁻¹' B).indicator x := by
    funext i
    by_cases hi : a i ∈ B <;> simp [hi]
  exact eq ▸ U.add_mem u (U.sub_mem hy v)

theorem combined : Combined := by
  intro E M I C _ _ _ _ U Z X p a q f g h l
  refine ⟨?_,l.cover,?_⟩
  · rw [Submodule.map_comp,h.image,l.image]
  intro x hx c
  have test := l.remove _ (h.maps hx) c
  rw [LinearMap.comp_apply,test]
  change _ ↔ (p ⁻¹' fiber a c).indicator x ∈ _
  constructor
  · rintro ⟨mem,dead⟩
    have keep := h.keep hx _ mem
    exact ⟨keep,LinearMap.mem_ker.mpr (by
      rw [LinearMap.comp_apply,h.action hx _ keep]; exact dead)⟩
  rintro ⟨mem,dead⟩
  rw [← h.action hx _ mem]
  exact ⟨h.maps mem,dead⟩

end GroupOptimization.GeneralDeltaIP.Focus
