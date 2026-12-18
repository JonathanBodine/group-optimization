import GroupOptimization.Minimization.Selection

/-!
# Dense rational vectors and matrices
-/

namespace GroupOptimization.GroupSFM.Machine

open GroupOptimization.RationalTape
open scoped Matrix

namespace Value

variable {m n : ℕ}

def mat (A : Matrix (Fin m) (Fin n) ℚ) := vec m fun i ↦ rats (A i)

@[simp] theorem rats_words (x : Fin n → ℚ) : (rats x).words = n + n + 1 := by
  simp [rats, words]

@[simp] theorem mat_words (A : Matrix (Fin m) (Fin n) ℚ) :
    (mat A).words = m * (n + n + 1) + m + 1 := by
  rw [mat, words]
  simp

theorem rats_width {B : ℕ} {x : Fin n → ℚ} (h : ∀ i, ratSize (x i) ≤ B) :
    (rats x).width ≤ B :=
  Finset.sup_le fun i _ ↦ h i

theorem rats_entry (x : Fin n → ℚ) (i) : ratSize (x i) ≤ (rats x).width :=
  Finset.le_sup (f := fun j ↦ ratSize (x j)) (Finset.mem_univ i)

theorem mat_width {B : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    (h : ∀ i j, ratSize (A i j) ≤ B) : (mat A).width ≤ B :=
  Finset.sup_le fun i _ ↦ rats_width (h i)

theorem mat_entry (A : Matrix (Fin m) (Fin n) ℚ) (i j) : ratSize (A i j) ≤ (mat A).width :=
  (rats_entry (A i) j).trans
    (Finset.le_sup (f := fun k ↦ (rats (A k)).width) (Finset.mem_univ i))

end Value

namespace Run

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
variable {x y : ∀ u, Fin (n u) → ℚ} {A : ∀ u, Matrix (Fin (m u)) (Fin (n u)) ℚ}
variable {i : ∀ u, Fin (m u)} {j : ∀ u, Fin (n u)}

theorem vector (hn : SP E (fun u ↦ .idx (n u)))
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .rat (x i.1 i.2))) :
    SP E (fun u ↦ .rats (x u)) :=
  hn.vec body

theorem entry (hx : SP E (fun u ↦ .rats (x u))) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .rat (x u (j u))) :=
  hx.get (i := j) hj

theorem line (hA : SP E (fun u ↦ .mat (A u))) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .rats (A u (i u))) :=
  hA.get (i := i) hi

theorem dot (hx : SP E (fun u ↦ .rats (x u))) (hy : SP E (fun u ↦ .rats (y u))) :
    SP E (fun u ↦ .rat (dotProduct (x u) (y u))) :=
  hx.len.sumQ fun _ l hi ↦ ((hx.pull l).entry hi).mulQ ((hy.pull l).entry hi)

theorem mulVec (hA : SP E (fun u ↦ .mat (A u))) (hx : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .rats (A u *ᵥ x u)) :=
  hA.len.vector fun _ l hi ↦ ((hA.pull l).line hi).dot (hx.pull l)

theorem update {U : Ω → Type*} {v : ∀ u, Fin (n u) → U u}
    {e : ∀ u, U u → Value} {a : ∀ u, U u}
    (hv : SP E (fun u ↦ .vec (n u) fun k ↦ e u (v u k)))
    (hj : SP E (fun u ↦ .idx (j u).val)) (ha : SP E (fun u ↦ e u (a u))) :
    SP E (fun u ↦ .vec (n u) fun k ↦ e u (Function.update (v u) (j u) (a u) k)) := by
  refine hv.len.vec fun D l hk ↦ ?_
  have ht := hk.eqFin (hj.pull l)
  refine (ht.ite (ha.pull l) ((hv.pull l).get (i := fun i ↦ i.2) hk)).congr fun i ↦ ?_
  split
  · rename_i h; rw [h, Function.update_self]
  · rename_i h; rw [Function.update_of_ne h]

theorem updateQ {a : Ω → ℚ} (hx : SP E (fun u ↦ .rats (x u)))
    (hj : SP E (fun u ↦ .idx (j u).val)) (ha : SP E (fun u ↦ .rat (a u))) :
    SP E (fun u ↦ .rats (Function.update (x u) (j u) (a u))) :=
  hx.update (U := fun _ ↦ ℚ) (e := fun _ ↦ .rat) (v := x) (a := a) hj ha

end Run

end GroupOptimization.GroupSFM.Machine
