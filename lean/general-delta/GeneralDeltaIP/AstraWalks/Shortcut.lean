import GeneralDeltaIP.AstraWalks.NetCompress

/-! # A simple list in the adjacency graph of the visited tracks -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Tour

variable {S : Finset I} {T : Tour f S} {C : Series} {m i j k : ℕ} {R : ℕ → Bool}
  {L : Tracks} {X Y : Finset ℕ}

open Relation

variable {M : Tracks} {D E : Set ℕ} {z : ℕ}


def Bridge (T : Tour f S) (D : Set ℕ) (X Y : Finset ℕ) :=
  ∃ i ∈ X, i ∈ D ∧ ∃ j ∈ Y, j ∈ D ∧ T.Contact i j

def ListPath (T : Tour f S) (M : Tracks) (D : Set ℕ) (X Y : Finset ℕ) :=
  ∃ C m, Distinct M C (m+1) ∧ C 0 = X ∧ C m = Y ∧
    ∀ i < m, T.Bridge D (C i) (C (i+1))

theorem ListPath.append {W} (p : T.ListPath M D X Y) (w : W ∈ M)
    (g : T.Bridge D Y W) : T.ListPath M D X W := by
  obtain ⟨C,m,u,x,y,h⟩ := p
  by_cases old : ∃ i < m+1, C i = W
  · obtain ⟨i,t,e⟩ := old
    exact ⟨C,i,⟨fun j v ↦ u.1 _ (by omega),fun j a k b ↦
      u.2 (show j < m+1 from lt_of_lt_of_le a t) (show k < m+1 from lt_of_lt_of_le b t)⟩,x,e,fun j v ↦ h _ (by omega)⟩
  push Not at old
  let B (j : ℕ) := if j ≤ m then C j else W
  refine ⟨B,m+1,⟨?_,?_⟩,by simp [B,x],by simp [B],?_⟩
  · intro i hi
    unfold B
    split
    next t => exact u.1 i (by omega)
    exact w
  · intro i hi j hj e
    change i < m+1+1 at hi
    change j < m+1+1 at hj
    unfold B at e
    split_ifs at e with a b
    · exact u.2 (show i < m+1 from by omega) (show j < m+1 from by omega) e
    · exact (old i (by omega) e).elim
    · exact (old j (by omega) e.symm).elim
    omega
  intro i t
  rcases Nat.le_of_lt_succ t |>.eq_or_lt with e|e
  · subst i
    simpa [B,y] using g
  simpa [B,e.le,show i+1 ≤ m from e] using h i e

def component (T : Tour f S) (M : Tracks) (D : Set ℕ) (i : ℕ) :=
  {j | j ∈ D ∧ T.Path M D i j}

theorem shortcut (o : T.Orderly L) (s : M ⊆ L) (h : T.Path M D i j)
    (x : X ∈ M) (a : i ∈ X) (y : Y ∈ M) (b : j ∈ Y) :
    T.ListPath M (T.component M D i) X Y := by
  induction h generalizing Y with
  | refl =>
    obtain rfl := o.layout.unique (s x) (s y) a b
    exact ⟨fun _ ↦ X,0,⟨fun _ _ ↦ x,fun _ hi _ hj _ ↦ by
      simp only [Set.mem_Iio] at hi hj; omega⟩,rfl,rfl,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | @tail j k r e ih =>
    rcases e.2.2.2.2 with ⟨_,A,w,v,t⟩|c
    · have eq := o.layout.unique (s w) (s y) t b
      exact ih y (eq ▸ v)
    obtain ⟨A,w,v⟩ := e.2.2.1
    exact (ih w v).append y ⟨j,v,⟨e.1,r⟩,k,b,⟨e.2.1,r.tail e⟩,c⟩

/-- Attach the split track at the two ends, keeping links out of
its two different sides separate. -/
def wrap (X : Finset ℕ) (C : Series) (m : ℕ) (i : ℕ) :=
  if i = 0 then X else if i ≤ m+1 then C (i-1) else X

theorem wrap_zero (X : Finset ℕ) (C : Series) (m : ℕ) : wrap X C m 0 = X := by simp [wrap]

theorem wrap_inner (X : Finset ℕ) (C : Series) {i m : ℕ} (h : i ≤ m) :
    wrap X C m (i+1) = C i := by simp [wrap,h]

theorem wrap_valid (x : X ∈ M) (u : Distinct (M.erase X) C (m+1)) :
    ClosedList M (wrap X C m) (m+2) := by
  refine ⟨by omega,⟨?_,?_⟩,by simp [wrap]⟩
  · rintro (_|i) h
    · exact x
    rw [wrap_inner _ _ (by omega)]
    exact (mem_erase.mp (u.1 _ (by omega))).2
  rintro (_|i) hi (_|j) hj e
  · rfl
  · have t : j < m+1 := Nat.lt_of_succ_lt_succ hj
    rw [wrap_zero,wrap_inner _ _ (by omega)] at e
    exact ((mem_erase.mp (u.1 j t)).1 e.symm).elim
  · have t : i < m+1 := Nat.lt_of_succ_lt_succ hi
    rw [wrap_zero,wrap_inner _ _ (by omega)] at e
    exact ((mem_erase.mp (u.1 i t)).1 e).elim
  have a : i < m+1 := Nat.lt_of_succ_lt_succ hi
  have b : j < m+1 := Nat.lt_of_succ_lt_succ hj
  rw [wrap_inner _ _ (by omega),wrap_inner _ _ (by omega)] at e
  exact congrArg Nat.succ (u.2 a b e)

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
