import GeneralDeltaChallenges.TrackNetCut
import GroupOptimization.Minimization.Programs

/-! # A uniform directed linkage or separation procedure for Theorem 3.16(3)

Both alternatives give the witnesses themselves. Deterministic output allows the
routine to be used under the counted loop of cut improvements.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Menger

open GroupSFM GroupSFM.Machine
open scoped Classical

structure Routine where
  flag {n : ℕ} (G : Fin n → Fin n → Prop) (X Y : Set (Fin n)) (m : ℕ) : Prop
  A {n : ℕ} (G : Fin n → Fin n → Prop) (X Y : Set (Fin n)) (m : ℕ) : Set (Fin n)
  B {n : ℕ} (G : Fin n → Fin n → Prop) (X Y : Set (Fin n)) (m : ℕ) : Set (Fin n)
  D {n : ℕ} (G : Fin n → Fin n → Prop) (X Y : Set (Fin n)) (m : ℕ) : Fin (m+1) → Set (Fin n)
  pack {n : ℕ} (G : Fin n → Fin n → Prop) (X Y : Set (Fin n)) (m : ℕ) :
    flag G X Y m → TrackNet.pack G X Y (D G X Y m)
  split {n : ℕ} (G : Fin n → Fin n → Prop) (X Y : Set (Fin n)) (m : ℕ) :
    ¬ flag G X Y m → TrackNet.Split G X Y (A G X Y m) (B G X Y m) ∧
      (A G X Y m ∩ B G X Y m).ncard ≤ m
  flagCode {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}
    {G : ∀ i, Fin (n i) → Fin (n i) → Prop} {X Y : ∀ i, Set (Fin (n i))}
    (size : SP E fun i ↦ .idx (n i)) (bound : SP E fun i ↦ .idx (m i))
    (graph : SP E fun i ↦ .vec (n i) fun x ↦ .vec (n i) fun y ↦ .bit (decide (G i x y)))
    (first : SP E fun i ↦ .mask (X i).toFinset) (last : SP E fun i ↦ .mask (Y i).toFinset) :
    SP E fun i ↦ .bit (decide (flag (G i) (X i) (Y i) (m i)))
  aCode {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}
    {G : ∀ i, Fin (n i) → Fin (n i) → Prop} {X Y : ∀ i, Set (Fin (n i))}
    (size : SP E fun i ↦ .idx (n i)) (bound : SP E fun i ↦ .idx (m i))
    (graph : SP E fun i ↦ .vec (n i) fun x ↦ .vec (n i) fun y ↦ .bit (decide (G i x y)))
    (first : SP E fun i ↦ .mask (X i).toFinset) (last : SP E fun i ↦ .mask (Y i).toFinset) :
    SP E fun i ↦ .mask (A (G i) (X i) (Y i) (m i)).toFinset
  bCode {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}
    {G : ∀ i, Fin (n i) → Fin (n i) → Prop} {X Y : ∀ i, Set (Fin (n i))}
    (size : SP E fun i ↦ .idx (n i)) (bound : SP E fun i ↦ .idx (m i))
    (graph : SP E fun i ↦ .vec (n i) fun x ↦ .vec (n i) fun y ↦ .bit (decide (G i x y)))
    (first : SP E fun i ↦ .mask (X i).toFinset) (last : SP E fun i ↦ .mask (Y i).toFinset) :
    SP E fun i ↦ .mask (B (G i) (X i) (Y i) (m i)).toFinset
  dCode {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}
    {G : ∀ i, Fin (n i) → Fin (n i) → Prop} {X Y : ∀ i, Set (Fin (n i))}
    (size : SP E fun i ↦ .idx (n i)) (bound : SP E fun i ↦ .idx (m i))
    (graph : SP E fun i ↦ .vec (n i) fun x ↦ .vec (n i) fun y ↦ .bit (decide (G i x y)))
    (first : SP E fun i ↦ .mask (X i).toFinset) (last : SP E fun i ↦ .mask (Y i).toFinset) :
    SP E fun i ↦ .vec (m i + 1) fun j ↦ .mask (D (G i) (X i) (Y i) (m i) j).toFinset

def UniformMenger : Prop := Nonempty Routine

end GroupOptimization.GeneralDeltaIP.Paper.S3.Menger
