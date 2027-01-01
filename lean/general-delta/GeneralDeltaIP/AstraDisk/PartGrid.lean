import GeneralDeltaIP.AstraDisk.Layers

/-! # Extending terminal values to the realizer and the uncovered grid -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Binary Relations Border Timed Signal
open scoped Classical

variable {S T : Type} {n m : ℕ} {P : Road n S T}
    {part : Label n → Fin (n+1)} {B : Fin (n+1) → Set (Cell n m)}
    {x : Bits (Fin (n+1))} {z : Bits T}
    {φ ψ : Fin (m+1) → Bits (Fin (n+1))}

/-- Vertical copies within a block and downwards from uncovered cells. -/
def copies (B : Fin (n+1) → Set (Cell n m)) : Set (Fin (n+1) × Fin m) :=
  {e | ∀ j, (e.1,e.2.succ) ∈ B j → (e.1,e.2.castSucc) ∈ B j}

def ties (B : Fin (n+1) → Set (Cell n m)) : Set (Fin n × Fin (m+1)) :=
  {e | ∃ j, (e.1.castSucc,e.2) ∈ B j ∧ (e.1.succ,e.2) ∈ B j}

namespace Realization

variable (h : Realization m part B)
include h

lemma same {j k u} (hj : u ∈ B j) (hk : u ∈ B k) : j = k :=
  by_contra fun ne ↦ disjoint_left.mp (h.disjoint ne) hj hk

lemma copy {i l j} (h₁ : (i,Fin.castSucc l) ∈ B j) (h₂ : (i,Fin.succ l) ∈ B j) :
    (i,l) ∈ copies B := fun _ hk ↦ h.same h₂ hk ▸ h₁

lemma notThrough (hs : ∃ i, part (i,false) ≠ part (i,true)) : (copies B)ᶜ.Nonempty := by
  by_contra no
  obtain ⟨i,ne⟩ := hs
  have all (l : Fin (m+1)) : (i,l) ∈ B (part (i,true)) := by
    induction l using Fin.reverseInduction
    · exact (h.ends _ (i,true)).mpr rfl
    rename_i l ih
    have cp : (i,l) ∈ copies B := by_contra fun hi ↦ no ⟨(i,l),hi⟩
    exact cp _ ih
  exact ne ((h.ends _ (i,false)).mp (all 0))

omit h in
def paint (B : Fin (n+1) → Set (Cell n m)) (part : Label n → Fin (n+1))
    (f : Bits (Fin (n+1))) (l : Fin (m+1)) (i : Fin (n+1)) : ZMod 2 :=
  Fin.induction (motive := fun _ ↦ ZMod 2) (f (part (i,false))) (fun k prev ↦
    if hk : ∃ j, (i,k.succ) ∈ B j then f hk.choose else prev) l

lemma paint_mem (f : Bits (Fin (n+1))) {l i j} (hm : (i,l) ∈ B j) :
    paint B part f l i = f j := by
  induction l using Fin.induction with
  | zero =>
    change f (part (i,false)) = _
    rw [(h.ends _ (i,false)).mp hm]
  | succ k _ =>
    have hk : ∃ j, (i,k.succ) ∈ B j := ⟨_,hm⟩
    simp only [paint,Fin.induction_succ,dite_eq_left hk]
    rw [h.same hk.choose_spec hm]

lemma paint_copy (f : Bits (Fin (n+1))) {l i} (hc : (i,l) ∈ copies B) :
    paint B part f l.castSucc i = paint B part f l.succ i := by
  by_cases hk : ∃ j, (i,l.succ) ∈ B j
  · obtain ⟨j,hj⟩ := hk
    rw [h.paint_mem f hj,h.paint_mem f (hc _ hj)]
  simp only [paint, Fin.induction_succ,dite_eq_right hk]

end Realization

end GroupOptimization.GeneralDeltaIP.Astra.Disk
