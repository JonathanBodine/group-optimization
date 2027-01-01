import GeneralDeltaIP.Paper3.KpChargeBody

/-!
# The territory coefficient map and the physical row for a pure price
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} [Fintype E] [Fintype M] {k : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M} {i : E} {w : Bits E} {a : M}


open Signed Routing

variable {m : ℕ} {P : Fin m → Set (M ⊕ E)} {r : M ⊕ E → Fin m}
    {c : ∀ i, Choice X t f g R Y i}

def output (c : ∀ i, Choice X t f g R Y i) (r : M ⊕ E → Fin m) : Bits E →ₗ[ZMod 2] Bits (Fin m) :=
  (collapse r).comp (response c)

def play (c : ∀ i, Choice X t f g R Y i) (r : M ⊕ E → Fin m) (v : Bits (Fin m)) : Bits E :=
  fun e ↦ output c r (Pi.single e 1) ⬝ᵥ v

theorem play_dot (c : ∀ i, Choice X t f g R Y i) (r : M ⊕ E → Fin m) (v : Bits (Fin m))
    (w : Bits E) : w ⬝ᵥ play c r v = output c r w ⬝ᵥ v := by
  have sum : ∑ e, w e • (Pi.single e 1 : Bits E) = w := by
    ext e
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [← sum,map_sum,sum_dotProduct]
  simp only [map_smul,smul_dotProduct,smul_eq_mul]
  rfl

theorem play_pair {e : E} {x y : M ⊕ E} (inCell : e ∈ t ⁻¹' {i})
    (slot : (c i).resp (Pi.single e 1) = pair x y)
    (r : M ⊕ E → Fin m) (v : Bits (Fin m)) :
    play c r v e = v (r x) + v (r y) := by
  change collapse r (response c (Pi.single e 1)) ⬝ᵥ v = _
  rw [response_local c (single_support inCell),slot,collapse_pair,pair_dot]

theorem pure_trace (vis : Visible X t f g R Y) (c : ∀ i, Choice X t f g R Y i)
    (r : M ⊕ E → Fin m) (v : Bits (Fin m)) :
    ∃ p, Traced X f g (play c r v) p 0 ∧ ∀ e ∈ pinSet c, play c r v e = 0 := by
  let p := R.indicator (fun a ↦ v (r (.inl a)))
  let q := fun i ↦ v (r (.inr i))
  have zero : Set.EqOn p 0 Y :=
    fun _ h ↦ Set.indicator_of_notMem (Set.disjoint_right.mp vis.apart h) _
  refine ⟨p,(response_free vis c zero _).mpr ⟨q,?_⟩⟩
  intro w
  rw [play_dot,output,LinearMap.comp_apply,collapse_dot]
  apply Pasting.dot_eq (lives c w)
  rintro (a|i) h
  · exact (Set.indicator_of_mem (show a ∈ R from h) (fun a ↦ v (r (.inl a)))).symm
  rfl

theorem star_zero (d : Choice X t f g R Y i) {y : Bits E} {v : Bits E}
    (read : ∀ w, support w ⊆ t ⁻¹' {i} →
      w ⬝ᵥ y = d.resp w ⬝ᵥ Sum.elim (0 : Bits M) v)
    (off : ∀ w, d.resp w (.inr i) = 0 ∨ v i = 0) :
    ∀ e ∈ t ⁻¹' {i}, y e = 0 := by
  intro e he
  have eq := read _ (single_support he)
  rw [single_dotProduct,one_mul] at eq
  rw [eq]
  apply Finset.sum_eq_zero
  rintro (a|j) _
  · exact mul_zero _
  by_cases ji : j = i
  · subst j
    exact mul_eq_zero.mpr (off _)
  exact mul_eq_zero_of_left (center_off d ji) _

theorem trace_zero {x : Bits E} {p : Bits M} (vis : Visible X t f g R Y)
    (tr : Traced X f g x p 0) (off : Set.EqOn p 0 Y) (same : Set.EqOn p 0 R) :
    Traced X f g x 0 0 := by
  intro z hz
  rw [tr _ hz,Pasting.dot_eq (vis.live z hz) (show Set.EqOn p 0 (R ∪ Y) from
    fun _ h ↦ h.elim (fun m ↦ same m) (fun m ↦ off m))]

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
