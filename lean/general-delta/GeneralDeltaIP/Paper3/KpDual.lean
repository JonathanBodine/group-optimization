import GeneralDeltaIP.Paper3.KpJoin

/-! # Physical dual of a seam with dependent terminal scores -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open PairRepair

variable {t : Fin r → T} {p : Bits E →ₗ[ZMod 2] Bits (Fin r)} {u : T → Bits (Fin r)}

open Terminal

variable {a c : Bits E → T ⊕ V}

open Pair.Presentation

theorem seam_part (seam : Seam U I X a c B) :
    dual U ≤ center (insideWords B) Iᶜ ⊔ X := by
  let S := Pasting.rows I X a c B id
  have eq : insideWords S = center (insideWords B) Iᶜ ⊔ X := Pasting.words seam.exterior
  rw [← eq]
  intro y hy
  apply (mem_insideWords S y).mpr
  rintro w ⟨z,hz,same,val,check⟩ zero
  rw [dotProduct_comm]
  apply mem_dual.mp hy
  refine (seam.rows _).mpr ⟨z,hz,fun i ↦ w (.inr (.inr i)),same,?_⟩
  have val' (i : T ⊕ V) : Sum.elim (marks E T z) (fun j ↦ w (.inr (.inr j))) i =
      w (.inr (Sum.map id id i)) := by
    cases i with
    | inl k => exact val k
    | inr => rfl
  intro x hx
  rw [val',val',check x hx]

theorem seam_dual (sc : Scores B t p u) (seam : Seam U I X a c B)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin r ⊕ V))
    (read : ∀ x z v, z ∈ B → Fits I X a c x z v →
        ∀ y ∈ X, y ⬝ᵥ x = g y ⬝ᵥ Sum.elim (readTerm E t z) v) :
    dual U = (center (insideWords B) Iᶜ ⊔ X) ⊓
      LinearMap.ker (combine I ((terminal _ V).comp p) g) := by
  let f := (terminal (Fin r) V).comp p
  have test (x y) (hx : x ∈ center (insideWords B) Iᶜ) (hy : y ∈ X) :
      x+y ∈ dual U ↔ f x = g y := by
    have action (w z v) (hz : z ∈ B) (fits : Fits I X a c w z v) :
        w ⬝ᵥ (x+y) = (f x + g y) ⬝ᵥ Sum.elim (readTerm E t z) v := by
      rw [dotProduct_comm,add_dotProduct,read _ _ _ hz fits _ hy,
        ← Pasting.dot_eq (Pair.mem_onSet.mp hx).2 fits.1,sc.inside x hx.1 z hz,
        add_dotProduct,Vertices.split (f x)]
      change _ = (p x ⬝ᵥ readTerm E t z + (0 : Bits V) ⬝ᵥ v) + _
      rw [zero_dotProduct,add_zero]
    rw [mem_dual]
    constructor
    · intro h
      have sum : f x + g y = 0 := by
        apply dotProduct_eq_zero
        intro m
        obtain ⟨z,hz,hit⟩ := sc.basis.onto (phys _ _ m)
        obtain ⟨w,hw⟩ := seam.extend z hz (marks _ _ m)
        have eq := h w ((seam.rows w).mpr ⟨z,hz,_,hw⟩)
        rw [action w z _ hz hw,hit] at eq
        have re : Sum.elim (phys (Fin r) V m) (marks _ _ m) = m := by ext (_|_) <;> rfl
        rwa [re] at eq
      simpa only [add_assoc,twice,add_zero,zero_add] using congrArg (· + g y) sum
    intro eq w hw
    obtain ⟨z,hz,v,fits⟩ := (seam.rows _).mp hw
    rw [action _ _ _ hz fits,eq,twice,zero_dotProduct]
  ext w
  constructor
  · intro hw
    refine ⟨seam_part seam hw,?_⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (seam_part seam hw)
    exact (agree (Pair.mem_onSet.mp hx).2 (seam.exterior y hy)).mpr ((test x y hx hy).mp hw)
  rintro ⟨hw,h⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  exact (test x y hx hy).mpr ((agree (Pair.mem_onSet.mp hx).2 (seam.exterior y hy)).mp h)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
