import GeneralDeltaIP.Paper6.ArityAttach
import GeneralDeltaIP.Paper6.ArityOriginal

/-! # Elimination and extension of all signed prices at once -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Finset Matrix Module Function Polyhedra Binary PortMinor PortSign
open Gain.Reading Stable.Clause
open scoped Classical

variable {I Y : Type} {s t w r : ℕ} {h m n v : I → ℕ}
  {A : Panel Y t h m n} {R : ∀ i, Network (m i) (n i) (v i)}
  {e : Fin t ⊕ Fresh R ≃ Fin s}

def accepts (A : Panel Y t h m n) (R : ∀ i, Network (m i) (n i) (v i))
    (e : Fin t ⊕ Fresh R ≃ Fin s) (x : Fin s → ℚ) (w : Physical n Y → ℚ) :=
  x ᵥ* native (fixed A R e) = w ∘ Sum.inr ∧
    ∀ i, (R i).realizes (price x ∘ assign A R e i) (fun j ↦ w (.inl ⟨i,j⟩))

theorem old (ok : ∀ i, (R i).Replaces (A.block i)) (x : Fin s → ℚ) (i : I) :
    (price x ∘ assign A R e i) ∘ (R i).original = price (x ∘ e ∘ Sum.inl) ∘ A.labels i := by
  ext j
  simp only [Function.comp_apply,assign_old ok,price_lift]

theorem lower (ok : ∀ i, (R i).Replaces (A.block i)) {x : Fin s → ℚ} {w : Physical n Y → ℚ}
    (h : accepts A R e x w) : permits A (x ∘ e ∘ Sum.inl) w := by
  refine ⟨(price_fixed x).symm.trans h.1,fun i ↦ ((ok i).exactRows _ _).mpr ?_⟩
  exact ⟨_,old ok x i,h.2 i⟩

theorem raise (ok : ∀ i, (R i).Replaces (A.block i)) {x : Fin t → ℚ} {w : Physical n Y → ℚ}
    (h : permits A x w) : ∃ y, accepts A R e y w := by
  choose q ho hv using fun i ↦ ((ok i).exactRows _ _).mp (h.2 i)
  let y := (Sum.elim x (fun a : Fresh R ↦ q a.1 a.2.1)) ∘ e.symm
  have yx : y ∘ e ∘ Sum.inl = x := by ext i; simp [y]
  refine ⟨y,?_,fun i ↦ ?_⟩
  · rw [price_fixed,yx]
    exact h.1
  have eq : price y ∘ assign A R e i = q i := by
    ext j
    by_cases h : j ∈ Set.range (R i).original
    · obtain ⟨a,rfl⟩ := h
      exact congrFun (((old ok y i).trans (by rw [yx,← ho i])) :
        (price y ∘ assign A R e i) ∘ (R i).original = q i ∘ (R i).original) a
    simp [assign_new i j h,price_site,Stable.Box.act,y]
  rw [eq]
  exact hv i

theorem zero_extended [Fintype I] [DecidableEq I] (hd : A.Ready)
    (ok : ∀ i, (R i).Replaces (A.block i)) {x : Fin s → ℚ}
    (h : accepts A R e x 0) : x = 0 := by
  have hx := zero_price hd (lower ok h)
  have hy (i : I) : price x ∘ assign A R e i = 0 := by
    refine (ok i).unique _ _ _ ?_ (h.2 i) ?_
    · rw [old ok,hx]
      ext j
      simp [price]
    intro j
    simp [Wing.realizes]
    change (0 : Fin ((R i).size j) → ℚ) - 0 ᵥ* rat ((R i).piece j).A ∈ _
    simp
  ext j
  obtain ⟨a,rfl⟩ := e.surjective j
  rcases a with i|⟨i,j,hj⟩
  · exact congrFun hx i
  have eq := congrFun (hy i) j
  simpa [assign_new i j hj,price_site,Stable.Box.act] using eq

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
