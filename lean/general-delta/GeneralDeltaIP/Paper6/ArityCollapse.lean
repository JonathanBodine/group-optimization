import GeneralDeltaIP.Paper6.ArityLevel
import GeneralDeltaIP.Paper6.ArityPad

/-! # Erasing one padded terminal by identifying it with an original site -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

namespace Drop

variable {v : ℕ}

abbrev Big (v : ℕ) := Fin (v+1+1)
abbrev Small (v : ℕ) := Fin (v+1)

def route (a b x : Big v) : Big v := if x = a then b else x

theorem route_ne {a b : Big v} (ne : b ≠ a) (x : Big v) : route a b x ≠ a := by
  by_cases h : x = a <;> simp [route,h,ne]

def fold {a b : Big v} (ne : b ≠ a) (x : Big v) : Small v :=
  (Fin.exists_succAbove_eq (route_ne ne x)).choose

variable {a b : Big v} (ne : b ≠ a)

theorem image (x : Big v) : a.succAbove (fold ne x) = route a b x :=
  (Fin.exists_succAbove_eq (route_ne ne x)).choose_spec

theorem surj : Surjective (fold ne) := by
  intro x
  refine ⟨a.succAbove x,Fin.succAbove_right_injective (p := a) ?_⟩
  rw [image,route,if_neg (Fin.succAbove_ne a x)]

theorem merge : fold ne a = fold ne b := by
  apply Fin.succAbove_right_injective (p := a)
  simp [image,route,ne]

theorem off {x y : Big v} (hx : x ≠ a) (hy : y ≠ a) (eq : fold ne x = fold ne y) :
    x = y := by
  simpa [image,route,hx,hy] using congrArg a.succAbove eq

theorem inj {J : Type} (f : J → Big v) (hf : Injective f)
    (x : Big v → ℚ) (apart : x a ≠ x b)
    (flat : ∀ i j, x (f i) = x (f j)) : Injective (fold ne ∘ f) := by
  intro i j eq
  have same : route a b (f i) = route a b (f j) :=
    (image ne _).symm.trans ((congrArg a.succAbove eq).trans (image ne _))
  apply hf
  have h := flat i j
  unfold route at same
  split_ifs at same <;> grind

theorem descend (x : Big v → ℚ) (eq : x a = x b) :
    (x ∘ a.succAbove) ∘ fold ne = x := by
  ext i
  by_cases hi : i = a <;> simp [image,route,hi,eq]

end Drop

namespace Wing

variable {v w : ℕ}

def map (f : Fin (v+1) → Fin (w+1)) (U : Wing v n) : Wing w n :=
  ⟨U.p,U.k,U.d,U.T,U.A,U.basis,f ∘ U.sites⟩

end Wing

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
