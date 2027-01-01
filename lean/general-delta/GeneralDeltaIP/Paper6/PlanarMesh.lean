import GeneralDeltaIP.Paper6.PlanarDual
import GeneralDeltaIP.Paper6.PlanarLayout

/-! # The corner graph of a split grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Planar

open Finset FlowScalar ResiduePatterns FlowPrivate GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


namespace Data

variable (D : Data)

def mesh : Graph (Fin D.a) D.Face := ⟨D.start,D.stop⟩

def ring : Graph D.Edge D.Face :=
  ⟨Sum.elim D.start (fun i ↦ D.anchor (i+1)),Sum.elim D.stop D.anchor⟩

theorem cell_at (r : Fin D.p) (a : Fin D.m) :
    D.cell r a = some (r,a) := by simp [cell,r.isLt,a.isLt]

theorem start_at (e : Arc D.p D.m) :
    D.start (D.index e) = D.cell e.1 e.2.1 := by simp [start,cell_at]

theorem stop_at (r : Fin D.p) (a : Fin D.m) (j : Fin 3) :
    D.stop (D.index (r,a,j)) =
      ![D.cell (r.val+1) a,D.cell r (a.val+1),D.cell (r.val+1) (a.val+1)] j := by
  simp [stop]

theorem mesh_loopless : D.mesh.loopless := by
  intro i
  obtain ⟨⟨r,a,j⟩,rfl⟩ := D.index.surjective i
  change D.start _ ≠ D.stop _
  rw [start_at,stop_at,cell_at]
  fin_cases j <;> simp [cell,Fin.ext_iff] <;> split <;> simp [Fin.ext_iff]

theorem tension_loopless : D.tension.loopless := by
  rintro (j|i)
  · exact fun e ↦ D.mesh_loopless j (Sum.inl.inj e)
  simp [tension]

theorem mesh_connected : D.mesh.connected := by
  intro y h
  have go (r : ℕ) (a : Fin D.m) : y (D.cell r a) = y none := by
    by_cases inr : r < D.p
    · suffices t : ∀ k r : ℕ, D.p ≤ r+k → y (D.cell r a) = y none from t D.p r (by omega)
      intro k
      induction k with
      | zero => intro i hi; simp [cell,show ¬i < D.p by omega]
      | succ k ih =>
        intro i hi
        by_cases h' : i < D.p
        · have z := congrFun h (D.index (⟨i,h'⟩,a,0))
          change y (D.stop _) - y (D.start _) = 0 at z
          rw [start_at,stop_at] at z
          exact (sub_eq_zero.mp z).symm.trans (ih (i+1) (by omega))
        simp [cell,h']
    simp [cell,inr]
  have all (v : D.Face) : y v = y none := by
    rcases v with _|⟨r,a⟩
    · rfl
    rw [← D.cell_at r a]
    exact go r a
  exact fun u v ↦ (all u).trans (all v).symm

theorem ring_connected : D.ring.connected := by
  intro y h
  exact D.mesh_connected y (funext fun j ↦ congrFun h (.inl j))

theorem tension_connected : D.tension.connected := by
  intro y h
  have c := D.mesh_connected (y ∘ Sum.inl) (funext fun j ↦ congrFun h (.inl j))
  have all (v : D.Corner) : y v = y (.inl none) := by
    rcases v with f|i
    · exact c f none
    exact (sub_eq_zero.mp (congrFun h (.inr i))).trans (c (D.anchor i) none)
  exact fun u v ↦ (all u).trans (all v).symm

def heights (y : D.Face → ℤ) : Height := fun r a ↦ y none - y (D.cell r a)

def values (H : Height) : D.Face → ℤ
  | none => 0
  | some (r,a) => - H r a

theorem heights_values {H : Height} (bound : ∀ r a, D.p ≤ r ∨ D.m ≤ a → H r a = 0) :
    D.heights (D.values H) = H := by
  funext r a
  by_cases h : r < D.p ∧ a < D.m
  · simp [heights,cell,h,values]
  simp [heights,cell,h,values,bound r a (by omega)]

theorem wire_grad (y : D.Face → ℤ) :
    (wire (D.heights y) : Arc D.p D.m → ℤ) = D.mesh.gradient y ∘ D.index := by
  funext e
  rcases e with ⟨r,a,j⟩
  change _ = y (D.stop _) - y (D.start _)
  rw [start_at,stop_at]
  fin_cases j <;> simp [wire,heights] <;> ring

end Data

end GroupOptimization.GeneralDeltaIP.Paper.S6.Planar
