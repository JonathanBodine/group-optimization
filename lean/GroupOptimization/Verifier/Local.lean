import GroupOptimization.Statements.StarRefinement
import GroupOptimization.TU.NetworkMatrices
import GroupOptimization.Verifier.Parity

/-!
# Sums of local equations

After passing to integral coordinates, all displays give homogeneous
lattices closed under division by a common factor. The cographic case
uses integer division of the vertex potentials. No divisibility of the
individual potentials is required.
-/

namespace GroupOptimization.Verifier

open Polyhedra StarRefinement Matrix

abbrev Vector := ℕ → ℤ

variable {e : ℕ}

def Local : Display e → Vec ℤ e → Prop
  | .graphic _ G, y => G.incidence *ᵥ y = 0
  | .cographic v H, y => ∃ p : Fin v → ℤ, ∀ i, y i = p (H.head i) - p (H.tail i)
  | .matrix _ A, y => A *ᵥ y = 0

def Valid : Display e → Prop
  | .graphic .. | .cographic .. => True
  | .matrix _ A => TotallyUnimodular A

def coords (b : Bag) (x : Vector) (i : Fin b.edges) := signed (b.neg i) (x (b.label i))

def Ker (T : SumTree) (x : Vector) : Prop := ∀ b ∈ T.bags, Local b.rep (coords b x)

theorem allows_iff (b : Bag) (x : Vector) : b.allows x ↔ Local b.rep (coords b x) := by
  rcases b with ⟨_, e, d, _, _⟩
  cases d with
  | graphic v G =>
    simp [Bag.allows, Local]
    rfl
  | cographic v H => rfl
  | matrix r A =>
    simp [Bag.allows, Local, ← funext_iff]
    rfl

variable {d : Display e} {x y : Vec ℤ e}

theorem local_zero (d : Display e) : Local d 0 := by
  cases d with
  | graphic v G => exact Matrix.mulVec_zero _
  | cographic v H => exact ⟨0, by simp⟩
  | matrix r A => exact Matrix.mulVec_zero _

theorem Local.add (hx : Local d x) (hy : Local d y) : Local d (x + y) := by
  cases d with
  | graphic v G | matrix v G => simp only [Local, mulVec_add] at *; rw [hx, hy, add_zero]
  | cographic v H =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, fun i ↦ by simp only [Pi.add_apply, hp, hq]; abel⟩

theorem Local.scale (hx : Local d x) (s : ℤ) : Local d (s • x) := by
  cases d with
  | graphic v G | matrix v G => simp only [Local, mulVec_smul] at *; rw [hx, smul_zero]
  | cographic v H =>
    obtain ⟨p, hp⟩ := hx
    exact ⟨s • p, fun i ↦ by simp only [Pi.smul_apply, hp, smul_sub]⟩

theorem quotient_diff (a b z s : ℤ) (hs : s ≠ 0) (hz : s * z = a - b) :
    z = a / s - b / s := by
  have ha : a = b + z * s := by rw [mul_comm z, hz]; abel
  rw [ha, Int.add_mul_ediv_right _ _ hs]
  abel

theorem Local.divide {s : ℤ} (hs : s ≠ 0) (hx : Local d (s • x)) : Local d x := by
  cases d with
  | graphic v G | matrix v G =>
    simp only [Local, mulVec_smul, smul_eq_zero, hs, false_or] at *
    exact hx
  | cographic v H =>
    obtain ⟨p, hp⟩ := hx
    exact ⟨fun j ↦ p j / s, fun i ↦ quotient_diff _ _ _ _ hs (hp i)⟩

theorem Local.round (hx : Local d x) (hv : Valid d) :
    ∃ y, (∀ i, Matches (y i) (x i)) ∧ Local d y := by
  cases d with
  | graphic v G => exact kernel_signing (incidence_tu G) hx
  | matrix r A => exact kernel_signing hv hx
  | cographic v H =>
    obtain ⟨p, hp⟩ := hx
    let q (j) := p j % 2
    refine ⟨fun i ↦ q (H.head i) - q (H.tail i), fun i ↦ ?_, q, fun _ ↦ rfl⟩
    rw [hp]
    simp only [q, Matches, Ternary]
    have hr (j) : 0 ≤ p j % 2 ∧ p j % 2 < 2 :=
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have h₁ := hr (H.head i)
    have h₂ := hr (H.tail i)
    constructor
    · omega
    · exact (Int.sub_emod ..).symm

theorem sign_scale (a : Bool) (s z : ℤ) : signed a (s * z) = s * signed a z := by
  cases a <;> simp [signed]

theorem sign_add (a : Bool) (s z : ℤ) : signed a (s + z) = signed a s + signed a z := by
  cases a <;> simp [signed, add_comm]

theorem sign_invol (a : Bool) (z : ℤ) : signed a (signed a z) = z := by
  cases a <;> simp [signed]

theorem coords_smul (b : Bag) (s : ℤ) (x : Vector) : coords b (s • x) = s • coords b x :=
  funext fun _ ↦ sign_scale ..

theorem ker_zero (T : SumTree) : Ker T 0 := by
  intro b _
  have h : coords b 0 = 0 := by ext i; simp [coords, signed]
  rw [h]
  exact local_zero _

variable {T : SumTree} {z w : Vector}

theorem Ker.add (hz : Ker T z) (hw : Ker T w) : Ker T (z + w) := by
  intro b hb
  have h : coords b (z+w) = coords b z + coords b w := funext fun _ ↦ sign_add ..
  rw [h]
  exact (hz b hb).add (hw b hb)

theorem Ker.scale (hz : Ker T z) (s : ℤ) : Ker T (s • z) := by
  intro b hb
  rw [coords_smul]
  exact (hz b hb).scale _

theorem Ker.sub (hz : Ker T z) (hw : Ker T w) : Ker T (z - w) := by
  simpa [sub_eq_add_neg] using hz.add (hw.scale (-1))

theorem Ker.divide {s : ℤ} (hs : s ≠ 0) (hz : Ker T (s • z)) : Ker T z := by
  intro b hb
  have h := hz b hb
  rw [coords_smul] at h
  exact Local.divide hs h

end GroupOptimization.Verifier
