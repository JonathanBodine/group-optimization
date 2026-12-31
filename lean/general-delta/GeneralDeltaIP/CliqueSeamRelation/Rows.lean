import GeneralDeltaChallenges.CliqueSeam
import GeneralDeltaIP.CliqueReadPair.Results

/-! # Free terminal coordinates for the pasted relation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique.Pasting

open Relations Matrix Binary Replication
open scoped Classical

variable {E T V : Type} [Fintype E] {U X : Space E} {I : Set E}
    {B H : Relations.Rel E T} {a c : Bits E → T ⊕ V} {p : T → T}

/-- The old marks read the free coordinates at their representatives.
The new marks are the exterior potentials themselves. -/
def rows (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
    (H : Relations.Rel E T) (p : T → T) : Relations.Rel E (T ⊕ V) where
  carrier := {w | ∃ z ∈ H, Set.EqOn (phys E T z) (phys E (T ⊕ V) w) I ∧
    (∀ i, z (.inr i) = w (.inr (.inl (p i)))) ∧
    ∀ y, Pair.Elementary X y → y ⬝ᵥ phys E (T ⊕ V) w =
      w (.inr (Sum.map p id (a y))) + w (.inr (Sum.map p id (c y)))}
  zero_mem' := by
    refine ⟨0,H.zero_mem,fun _ _ ↦ rfl,fun _ ↦ rfl,?_⟩
    intro y _
    rw [map_zero,dotProduct_zero]
    simp
  add_mem' := by
    rintro w w' ⟨z,hz,s,m,h⟩ ⟨z',hz',s',m',h'⟩
    refine ⟨z+z',H.add_mem hz hz',?_,?_,?_⟩
    · intro i hi
      rw [map_add,map_add,Pi.add_apply,Pi.add_apply,s hi,s' hi]
    · intro i
      rw [Pi.add_apply,Pi.add_apply,m,m']
    intro y hy
    rw [map_add,dotProduct_add,h y hy,h' y hy,Pi.add_apply,Pi.add_apply,add_add_add_comm]
  smul_mem' := by
    rintro r w ⟨z,hz,s,m,h⟩
    refine ⟨r • z,H.smul_mem _ hz,?_,?_,?_⟩
    · intro i hi
      rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,s hi]
    · intro i
      rw [Pi.smul_apply,Pi.smul_apply,m]
    intro y hy
    rw [map_smul,dotProduct_smul,h y hy,Pi.smul_apply,Pi.smul_apply,smul_add]

theorem build {x : Bits E} {z : Bits (E ⊕ T)} {m : Bits T} {v : Bits V}
    (hz : z ∈ H) (eq : read (ZMod 2) p m = marks E T z) (fit : Fits I X a c x z v) :
    Sum.elim x (Sum.elim m v) ∈ rows I X a c H p := by
  have eval (i : T ⊕ V) :
      Sum.elim (marks E T z) v i = Sum.elim m v (Sum.map p id i) := by
    cases i with
    | inl u => exact (congrFun eq u).symm
    | inr => rfl
  refine ⟨z,hz,fit.1,fun i ↦ (congrFun eq i).symm,?_⟩
  intro y hy
  exact (fit.2 y hy).trans (congrArg₂ (· + ·) (eval _) (eval _))

variable [Fintype T]

theorem projection (key : Keyed H p) (I : Set E) (X : Space E)
    (a c : Bits E → T ⊕ V) (x : Bits E) :
    x ∈ (rows I X a c H p).map (phys E (T ⊕ V)) ↔ Stitched I X a c H x := by
  constructor
  · rintro ⟨w,⟨z,hz,s,m,h⟩,rfl⟩
    let v := fun j ↦ w (.inr (.inr j))
    have eval (i : T ⊕ V) : w (.inr (Sum.map p id i)) = Sum.elim (marks E T z) v i := by
      cases i with
      | inl u => exact (m u).symm
      | inr => rfl
    exact ⟨z,hz,v,s,fun y hy ↦ (h y hy).trans (congrArg₂ (· + ·) (eval _) (eval _))⟩
  rintro ⟨z,hz,v,fit⟩
  obtain ⟨m,_,eq⟩ := mem_copies.mp (key.1.le (Submodule.mem_map_of_mem hz))
  exact ⟨_,build hz eq fit,rfl⟩

theorem free (seam : Seam U I X a c B) (sub : H ≤ B) (key : Keyed H p) :
    (rows I X a c H p).map (marks E (T ⊕ V)) = ⊤ := by
  apply top_unique
  intro w _
  let m := w ∘ Sum.inl
  let v := w ∘ Sum.inr
  obtain ⟨z,hz,eq⟩ := key.1.ge (mem_copies.mpr
    (show ∃ y ∈ (⊤ : Space T), read (ZMod 2) p y = read (ZMod 2) p m from
      ⟨m,Submodule.mem_top,rfl⟩))
  obtain ⟨x,fit⟩ := seam.extend z (sub hz) v
  refine ⟨_,build hz eq.symm fit,?_⟩
  funext i
  cases i <;> rfl

end GroupOptimization.GeneralDeltaIP.Clique.Pasting
