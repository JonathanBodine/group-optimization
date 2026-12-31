import GeneralDeltaIP.SlotAnchors.Results

/-! # Reading all inactive positions using one comparison per group -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}
    {y : Fin s → Fin m → Bits r} {A : Finset (Fin k)} {B : Finset (Fin m)}
    {a : Fin k → Fin m} {i L : Fin s}

theorem copies_congr {R S U : Fin m → Fin m → Prop} {d : Fin m}
    (eq : ∀ j ∈ B, ∀ l ∈ B, R j l ↔ S j l) :
    copies B R U d = copies B S U d := by
  have h : B.filter (pointsTo B R U) = B.filter (pointsTo B S U) := by
    ext l
    simp only [mem_filter,pointsTo]
    constructor
    · rintro ⟨hl,q,hq,cover⟩
      exact ⟨hl,q,hq,fun j hj ↦ (cover j hj).imp_left (eq j hj l hl).mp⟩
    rintro ⟨hl,q,hq,cover⟩
    exact ⟨hl,q,hq,fun j hj ↦ (cover j hj).imp_left (eq j hj l hl).mpr⟩
  unfold copies
  rw [h]

theorem copies_mem (R S : Fin m → Fin m → Prop) {d : Fin m} (hd : d ∈ B) :
    copies B R S d ∈ B := by
  unfold copies
  dsimp only
  split
  · exact hd
  split
  · exact (mem_filter.mp (min'_mem _ _)).1
  exact hd

def constantHint (L : Fin s) (o : Fin m) : Hint s k m :=
  ⟨L,false,⟨∅,fun _ ↦ o,fun _ ↦ o⟩,o,true⟩

theorem chooseHints (hs : 0 < s) (hm : 0 < m) (src : accepts g T b x)
    (h : ∀ u, u ∉ A → resolved g x y A u) :
    ∃ f : Fin k → Hint s k m,
      ∀ i ∈ occurs g x A, ∀ j, g j ∉ A → ∀ R,
        (∀ v ∈ carrier g A, ∀ w ∈ carrier g A, R v w ↔ x i v = x i w) →
        let u := (f (g j)).read g T (carrier g A) R
        u ∈ carrier g A ∧ y i j = x i u := by
  have ex (u : Fin k) : ∃ p : Hint s k m, u ∉ A → ∀ i ∈ occurs g x A,
      ∀ j, g j = u → ∀ R, (∀ v ∈ carrier g A, ∀ w ∈ carrier g A, R v w ↔ x i v = x i w) →
        p.read g T (carrier g A) R ∈ carrier g A ∧ y i j = x i (p.read g T (carrier g A) R) := by
    by_cases ha : u ∈ A
    · exact ⟨constantHint ⟨0,hs⟩ ⟨0,hm⟩,fun q ↦ (q ha).elim⟩
    rcases h _ ha with ⟨d,hd,copy⟩|⟨L,d,hd,copy⟩
    · exact ⟨constantHint ⟨0,hs⟩ d,fun _ i hi j hj _ _ ↦ ⟨hd,copy i hi j hj⟩⟩
    obtain ⟨p,hp⟩ := trace_ok hm (src.1 L).2.1
    refine ⟨⟨L,b L,p,d,false⟩,?_⟩
    intro _ i hi j hj R eq
    simp only [Hint.read,Bool.false_eq_true,↓reduceIte,hp]
    rw [copies_congr (S := ker (x i)) eq]
    exact ⟨copies_mem _ _ hd,copy i hi j hj⟩
  choose f ok using ex
  exact ⟨f,fun i hi j hj ↦ ok (g j) hj i hi j rfl⟩

end GroupOptimization.GeneralDeltaIP.PathSlots
