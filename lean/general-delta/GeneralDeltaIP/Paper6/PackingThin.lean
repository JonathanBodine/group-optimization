import GeneralDeltaChallenges.Paper6Packing
import GeneralDeltaIP.WalkUnit.Pulse

/-! # Minimal parity conflicts project to simple odd cycles -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


open private first_use from GeneralDeltaIP.WalkUnit.Ends
open private last_arc from GeneralDeltaIP.WalkUnit.Pulse

section

variable {W : Type} {D : Finset (W × W)} {s t u v x y : W}

theorem no_exit (a : Thin D s t) (e : (t,x) ∈ D) : False := by
  obtain h|h := first_use a.1 t x
  · exact a.2 _ e h
  exact a.2 _ e h.1

theorem unique_exit (a : Thin D s t) (e : (u,x) ∈ D) (f : (u,y) ∈ D) : x = y := by
  induction D using Finset.strongInductionOn generalizing t with
  | _ D ih =>
    obtain rfl|⟨v,h⟩ := last_arc a.1
    · exact False.elim (a.2 _ e .refl)
    have b := a.dropLast h
    by_cases eq : u = v
    · subst u
      have must (z) (hz : (v,z) ∈ D) : z = t := by
        by_contra bad
        exact no_exit b (mem_erase.mpr ⟨by simp [bad],hz⟩)
      exact (must _ e).trans (must _ f).symm
    exact ih _ (erase_ssubset h) b (mem_erase.mpr ⟨by simp [eq],e⟩)
      (mem_erase.mpr ⟨by simp [eq],f⟩)

theorem comparable (a : Thin D s t) (e : (u,x) ∈ D) (f : (v,y) ∈ D) :
    CanReach D v u ∨ CanReach D u v := by
  obtain ⟨left,right⟩ := thinEnds a u x e
  obtain h|h := first_use left v y
  · obtain k|k := first_use right v y
    · by_cases eq : (u,x) = (v,y)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact .inl .refl
      exact False.elim (a.2 _ f ((h.tail (mem_erase.mpr ⟨eq,e⟩)).trans k))
    exact .inr (.head e (k.1.mono (erase_subset _ _)))
  exact .inl (.head f h.2)

end

variable {V : Type} {D : Arcs V}

def conflict (F : Arcs V) : Prop := ∃ x b, CanReach F (x,b) (x,!b)

def minimal (F : Arcs V) : Prop := conflict F ∧ ∀ E ⊆ F, conflict E → F ⊆ E

theorem minimal.thin (h : minimal D) : ∃ x b, Thin D (x,b) (x,!b) := by
  let _ : DecidableEq (Node V) := fun a b ↦ Classical.propDecidable (a = b)
  obtain ⟨x,b,p⟩ := h.1
  refine ⟨x,b,p,?_⟩
  intro e he q
  exact (mem_erase.mp (h.2 _ (erase_subset _ _) ⟨x,b,q⟩ he)).1 rfl

theorem minimal.same (h : minimal D) {u v y} (f : (v,y) ∈ D)
    (p : CanReach D u v) (eq : u.1 = v.1) : u = v := by
  let _ : DecidableEq (Node V) := fun a b ↦ Classical.propDecidable (a = b)
  have q := first_use p v y
  have r := q.elim id (fun a ↦ a.1)
  by_contra bad
  have ne : u.2 ≠ v.2 := fun e ↦ bad (Prod.ext eq e)
  have b : (!u.2) = v.2 := by cases a : u.2 <;> cases c : v.2 <;> simp_all
  have z := h.2 _ (erase_subset (v,y) D) ⟨u.1,u.2,by
    rw [show (u.1,!u.2) = v from Prod.ext eq b]; exact r⟩ f
  exact (mem_erase.mp z).1 rfl

theorem minimal.unique (h : minimal D) (e) (he : e ∈ D) (f) (hf : f ∈ D)
    (eq : e.1.1 = f.1.1) : e = f := by
  obtain ⟨u,x⟩ := e
  obtain ⟨v,y⟩ := f
  obtain ⟨s,b,a⟩ := h.thin
  have huv : u = v := by
    rcases comparable a he hf with p|p
    · exact (h.same he p eq.symm).symm
    exact h.same hf p eq
  subst v
  exact Prod.ext rfl (unique_exit a he hf)

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking
