import TrimodularIP.Reduction.Window
import TrimodularIP.Reduction.Cutoff

/-!
# Recovering a working optimum from one call
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset Polyhedra IP GroupConstrainedIP
open scoped Classical

variable {m n : ℕ}

variable {M : Mat ℤ m n} {b : Vec ℤ m} {w : Vec ℤ n} {v : Vec ℚ n}

def Maximizer (M : Mat ℤ m n) (b : Vec ℤ m) (w : Vec ℤ n) (x : Vec ℤ n) : Prop :=
  M *ᵥ x ≤ b ∧ ∀ y, M *ᵥ y ≤ b → w ⬝ᵥ y ≤ w ⬝ᵥ x

/-- The consequences needed from the working vertex in Paper II, Lemma 11.2. -/
structure Proximity (M : Mat ℤ m n) (b : Vec ℤ m) (w : Vec ℤ n) (v : Vec ℚ n) : Prop where
  feasible : overQ M *ᵥ v ≤ intVec ℚ b
  nearby : (∃ y, M *ᵥ y ≤ b) → ∃ z, Maximizer M b w z ∧ Near M v z

def Best (M : Mat ℤ m n) (b : Vec ℤ m) (w : Vec ℤ n) : Option (Vec ℤ n) → Prop
  | none => ∀ y, ¬ M *ᵥ y ≤ b
  | some x => Maximizer M b w x

theorem Proximity.retained (h : Proximity M b w v) (hn : 1 ≤ n)
    {x} (hx : M *ᵥ x ≤ b) :
    ∃ z, (window M b v).Allows z ∧ w ⬝ᵥ x ≤ w ⬝ᵥ (shift v + z) := by
  obtain ⟨y,⟨hy,ho⟩,he⟩ := h.nearby ⟨x,hx⟩
  refine ⟨y - shift v,(allows_window hn h.feasible _).mpr ?_,?_⟩
  · rw [show shift v + (y - shift v) = y by abel]
    exact ⟨hy,he⟩
  · rw [show shift v + (y - shift v) = y by abel]
    exact ho x hx

theorem Proximity.recover (h : Proximity M b w v) (hn : 1 ≤ n)
    {o} (ho : (window M b v).Optimum w o) :
    Best M b w (o.map (shift v + ·)) := by
  cases o with
  | none =>
    intro x hx
    obtain ⟨z,hz,_⟩ := h.retained hn hx
    exact ho z hz
  | some y =>
    refine ⟨((allows_window hn h.feasible _).mp ho.1).1,fun x hx ↦ ?_⟩
    obtain ⟨z,hz,hc⟩ := h.retained hn hx
    refine hc.trans ?_
    simp only [dotProduct_add]
    exact add_le_add_right (ho.2 z hz) _

theorem Proximity.box_answer (h : Proximity M b w v) (hn : 1 ≤ n)
    (hm : ∀ i j, |M i j| ≤ 3) (hb : HasBlock M)
    {r : ℕ} {p : Fin r → Fin m} (hp : Private p (window M b v).k)
    {u} (hu : Preserves w u (cutoff n)) {o}
    (ho : ((window M b v).box p).Optimum (Strip.pad r u) o) :
    Best M b w (o.map fun z ↦ shift v + Strip.restrict z) := by
  have hk := fun i ↦ (window_bounds hn h.feasible hm i).2
  have he := (window M b v).optimum_of_box p hp ho
  have ha := h.recover hn (Strip.uncompress hn hb hk hu he)
  rwa [Option.map_map] at ha

end GroupOptimization.TrimodularIP.Short
