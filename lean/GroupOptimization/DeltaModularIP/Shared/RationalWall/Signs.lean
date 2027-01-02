import GroupOptimization.DeltaModularIP.Shared.Patchwork.Row

/-! # First localization on a rational wall projection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

open Replication PortCut Patchwork

variable {L : Submodule ℚ (F ⊕ Steps D → ℚ)} {d p : ℕ}

/-- The labels here are oriented in increasing coordinates along the original links. -/
def Exact (D : Link r → ℕ) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) :=
  copies L Sum.inr = paths ℚ (lo r) (hi r) D

def Input [Fintype F] (d p : ℕ) (D : Link r → ℕ) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) :=
  rho L ≤ d ∧ Exact D L ∧ ¬ HasMinor (modTwo L) (Clique.gradient p)

/-- The path input only needs the central half-squares specified in PathTest. -/
def Short : Prop :=
  ∀ d p b, 2 ≤ d → 5 ≤ p → ∃ h : ℕ,
    ∀ r, 10 ≤ r → ∀ (D : Link r → ℕ) {F : Type} [Fintype F]
      (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (T : Relations.Rel F (Mark D)),
      Input d p D L → Faithful T → EvenMarks T →
      distance (modTwo L) (wallSpace D T) ≤ b → PathTest D T h

end GroupOptimization.DeltaModularIP.Shared.RationalWall

end

/-! # All three localization conclusions for a common display -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

open Replication PortCut Patchwork

variable {L : Submodule ℚ (F ⊕ Steps D → ℚ)} {d p : ℕ}

def Located [Fintype F] (D : Link r → ℕ) (U : Relations.Rel F (Steps D)) (a b c : ℕ) :=
  ∃ (H : Type) (_ : Fintype H) (T : Relations.Rel F (Mark D)) (q : F → H)
    (B : Set (Site r)) (o : Site r) (k x y n : ℕ),
    k ≤ a ∧ B.ncard ≤ a ∧ distance U (wallSpace D T) ≤ b ∧ r ≤ c*n ∧
    Good D T q B o k x y n ∧ Both (wallSpace D T) (region D T q (square r x y n))

def sizeBound (k d b h : ℕ) :=
  PortCut.scale k (joint k h) * (2 * Patchwork.units k (2 * (2*d + 2*(b+(joint k h+1))) + 1))

def Family (ok : ∀ r, (Link r → ℕ) → Prop) (d p : ℕ) :=
  ∃ a b c r₀ : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 10 ≤ r₀ ∧
    ∀ r, r₀ ≤ r → ∀ D, ok r D → ∀ {F : Type} [Fintype F]
      (L : Submodule ℚ (F ⊕ Steps D → ℚ)), Input d p D L → Located D (modTwo L) a b c

def Localization : Prop :=
  ∀ d p, 2 ≤ d → 5 ≤ p → Family (fun _ _ ↦ True) d p

end GroupOptimization.DeltaModularIP.Shared.RationalWall

end

/-! # Allowing either orientation on every step of the rational wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {F V E I : Type} {a z : I → V} {d b p r : ℕ} {U X : Space E}

def turn (s : E → Bool) : (E → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun x e := if s e then -x e else x e
  map_add' x y := by ext e; by_cases h : s e <;> simp [h]; abel
  map_smul' c x := by ext e; by_cases h : s e <;> simp [h]

open Wall

def signed (D : Link r → ℕ) (s : Steps D → Bool) :=
  (paths ℚ (lo r) (hi r) D).map (turn s)

end GroupOptimization.DeltaModularIP.Shared.RationalWall

end

/-! # Completing a prescribed labelled projection without losing any physical coordinate -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {F V E I : Type} {a z : I → V} {d b p r : ℕ} {U X : Space E}

open Wall

def On (L : Submodule ℚ (E → ℚ)) (r : ℕ) :=
  ∃ (D : Link r → ℕ) (s : Steps D → Bool) (f : Steps D → E),
    Injective f ∧ copies L f = signed D s

def Given [Fintype E] (L : Submodule ℚ (E → ℚ)) (r a b c : ℕ) :=
  ∃ (D : Link r → ℕ) (s : Steps D → Bool) (F : Type) (_ : Fintype F) (e : F ⊕ Steps D ≃ E),
    copies (copies L e) Sum.inr = signed D s ∧ Located D (copies (modTwo L) e) a b c

end GroupOptimization.DeltaModularIP.Shared.RationalWall

end

/-! # Reorienting rational coordinates preserves the spectrum and binary reduction -/

namespace GroupOptimization.DeltaModularIP.Shared.RationalWall

open Matrix Cap Saturation

variable {E : Type} {r : ℕ} (s : E → Bool)

private theorem twice (x : E → ℚ) : turn s (turn s x) = x := by
  funext e
  cases h : s e <;> simp [turn,h]

private def signAt (e : E) : ℤ := if s e then -1 else 1

private def oriented (A : Matrix (Fin r) E ℤ) :=
  Matrix.of fun i e ↦ A i e * signAt s e

private theorem magnitude_eq (A : Matrix (Fin r) E ℤ) :
    magnitude (oriented s A) = magnitude A := by
  funext I
  have eq : (oriented s A).submatrix id I =
      A.submatrix id I * diagonal (signAt s ∘ I) := by
    ext i j
    rw [mul_diagonal]
    rfl
  have unit (e : E) : |signAt s e| = 1 := by cases h : s e <;> simp [signAt,h]
  unfold magnitude
  apply (Nat.cast_injective (R := ℤ))
  rw [Int.natCast_natAbs,Int.natCast_natAbs,eq,det_mul,det_diagonal,abs_mul,Finset.abs_prod]
  simp [unit]

private theorem presents {A : Matrix (Fin r) E ℤ} {L : Submodule ℚ (E → ℚ)}
    (hA : Presents A L) : Presents (oriented s A) (L.map (turn s)) := by
  have rows : ((oriented s A).map (Int.castRingHom ℚ)).row =
      turn s ∘ (A.map (Int.castRingHom ℚ)).row := by
    funext i e
    cases h : s e <;> simp [turn,oriented,signAt,h]
  have inj : Function.Injective (turn s) :=
    Function.LeftInverse.injective (twice s)
  constructor
  · rw [rows]
    exact hA.1.map' (turn s) (LinearMap.ker_eq_bot.mpr inj)
  rw [← hA.2,rowSpace,rowSpace,Submodule.map_span,← Set.range_comp,rows]

private theorem mod_le (L : Submodule ℚ (E → ℚ)) : modTwo L ≤ modTwo (L.map (turn s)) := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_modTwo.mp hx
  refine mem_modTwo.mpr ⟨fun e ↦ if s e then -z e else z e,⟨_,hz,?_⟩,?_⟩
  · funext e
    cases h : s e <;> simp [turn,h]
  funext e
  have neg : ∀ y : ZMod 2, -y = y := by decide
  cases h : s e <;> simp [neg]

theorem reorient :
    open Finset Module Binary Function in
    open scoped Classical in
    open Relations Replication Subdivision in
    ∀ {E : Type} [Fintype E] (s : E → Bool) (L : Submodule ℚ (E → ℚ)),
      spectrum (L.map (turn s)) = spectrum L ∧ modTwo (L.map (turn s)) = modTwo L := by
  intro E _ s L
  constructor
  · obtain ⟨A,hA⟩ := exists_presentation L
    rw [(presents s hA).spectrum_eq,hA.spectrum_eq]
    simp only [matrixSpectrum,normalized,content,magnitude_eq]
  have eq : (turn s).comp (turn s) = LinearMap.id := LinearMap.ext (twice s)
  refine le_antisymm ?_ (mod_le s L)
  simpa only [← Submodule.map_comp,eq,Submodule.map_id] using mod_le s (L.map (turn s))

end GroupOptimization.DeltaModularIP.Shared.RationalWall
