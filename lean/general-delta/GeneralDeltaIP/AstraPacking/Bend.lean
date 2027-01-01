import GeneralDeltaIP.AstraPacking.Reach
import GeneralDeltaIP.AstraPacking.Rectangle

/-! # Nonzero prices at zero trace residue give parallel families of choices -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing
variable {A : Arm G} {m q J : ℕ} {t s : Transfer} {z : G}
variable [Fintype G] {D : Axes} {x y : Transfer} {a b : G} {K B : ℕ}

def Bent (D : Axes) (A : Arm G) : Prop :=
  ∃ (m : ℕ) (a : G), reach (Fintype.card G) ≤ m ∧ m ≤ 2*reach (Fintype.card G) ∧
    kills G m ∧ offer A (D.diag m) a ∧ a ≠ 0

def line (D : Axes) (A : Arm G) (c : Transfer →+ G) (z : G) (k : ℕ) : Prop :=
  k ≤ 2*reach (Fintype.card G) ∧ kills G k ∧
    ∀ x, valid D.I x → Box (sq (Fintype.card G)) x →
      offer A (D.diag k + x) (z + c x)

theorem lines (bent : Bent D A) :
    ∃ (c : Transfer →+ G) (z : G) (n : ℕ),
      z ≠ 0 ∧ line D A c 0 (off (Fintype.card G)) ∧ line D A c z n := by
  obtain ⟨m,a,big,le,kill,hi,nz⟩ := bent
  have p := Fintype.card_pos (α := G)
  have low := off_le p
  obtain ⟨c,h⟩ := common (D := D) (m := m) (zero A) hi (sub_zero _)
    (sq_le p) kills_off big
  refine ⟨c,a,m - off (Fintype.card G),nz, ⟨by omega, kills_off, ?_⟩,
    ⟨by omega,kill.minus kills_off (by omega),?_⟩⟩
  · intro x hx bx
    simpa only [zero_add] using (h x hx bx).1
  · intro x hx bx
    have eq : D.diag (m - off (Fintype.card G)) =
        D.diag m - D.diag (off (Fintype.card G)) := by
      rw [Axes.diag, Nat.cast_sub (by omega),sub_smul]; rfl
    rw [eq, show D.diag m - D.diag (off (Fintype.card G)) + x =
      D.diag m - (D.diag (off (Fintype.card G)) - x) by abel]
    exact (h x hx bx).2

def joins (A B : Arm G) (S : Set G) :=
  ∀ t a b, offer A t a → offer B t b → a + b ∈ S

def localLabels (A : Arm G) (D : Axes) (c : Transfer →+ G) : Set G :=
  corrected A c '' {x | ArmLift A.E A.F (cut A D.I) x}

theorem glue_line {B : Arm G} {S : Set G} {c : Transfer →+ G}
    (join : joins A B S) (supply : D.stock A (stock (Fintype.card G)))
    (h : line D B c z m) : ∀ a ∈ localLabels A D c, a + z ∈ S := by
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨ok,hk⟩ := restricted.mp hu
  obtain ⟨y,hy,vy,by',eq⟩ := compress ok hk.2 (corrected A c)
  have first := advance supply by' (show offer A (y ∘ A.σ) (A.label y) from
    ⟨_,hy,rfl,rfl⟩) h.1 h.2.1
  rw [← eq]
  change A.label y + c (y ∘ A.σ) + z ∈ S
  rw [add_assoc, add_comm _ z]
  exact join _ _ _ first (h.2.2 _ vy by')

def Rigid (S : Set G) : Prop := ∀ t, (∀ a ∈ S, a + t ∈ S) → t = 0

theorem strict {B : Arm G} {S : Set G} (join : joins A B S) (rigid : Rigid S)
    (supply : D.stock A (stock (Fintype.card G))) (bent : Bent D B) :
    ∃ c, line D B c 0 (off (Fintype.card G)) ∧ localLabels A D c ⊂ S := by
  obtain ⟨c,z,n,nz,h,k⟩ := lines bent
  refine ⟨c,h,fun a ha ↦ by simpa using glue_line join supply h a ha,fun sub ↦ ?_⟩
  exact nz (rigid z fun a ha ↦ glue_line join supply k a (sub ha))

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
