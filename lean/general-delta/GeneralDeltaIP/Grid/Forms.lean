import GeneralDeltaIP.Grid.Rank

/-! # Reading the part of a square boundary on one side of a cut -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary
open scoped Classical

noncomputable section

variable {n : ℕ} (S : Set (Edge n)) (i j : Fin n)

def weight (e : Edge n) : ZMod 2 := if e ∈ S then 1 else 0

def coordinate (e : Edge n) : (S → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  if h : e ∈ S then LinearMap.proj ⟨e,h⟩ else 0

def boundary : (S → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  coordinate S (.inl (i,j.castSucc)) - coordinate S (.inl (i,j.succ)) -
  coordinate S (.inr (i.castSucc,j)) + coordinate S (.inr (i.succ,j))

theorem read_coordinate (e : Edge n) (x : Edge n → ZMod 2) :
    coordinate S e (restrictCoords _ S x) = weight S e * x e := by
  by_cases h : e ∈ S
  · rw [coordinate,dite_eq_left h,weight,ite_eq_left h,one_mul]
    rfl
  simp [coordinate,h,weight]

theorem on_section (x : S → ZMod 2) (hx : x ∈ sectionSpace (gradient n) S) :
    boundary S i j x = 0 := by
  obtain ⟨u,⟨y,rfl⟩,h₀,rfl⟩ := mem_sectionSpace.mp hx
  have h (e : Edge n) : coordinate S e (restrictCoords _ S (difference n y)) =
      difference n y e := by
    by_cases he : e ∈ S
    · rw [read_coordinate,weight,ite_eq_left he,one_mul]
    · have hz : difference n y e = 0 := congrFun h₀ ⟨e,he⟩
      rw [read_coordinate,hz,mul_zero]
  simp only [boundary,LinearMap.add_apply,LinearMap.sub_apply,h]
  simp [difference]
  abel

def touches (v : Vertex n) : Prop :=
  (v.1 = i.castSucc ∨ v.1 = i.succ) ∧ (v.2 = j.castSucc ∨ v.2 = j.succ)

theorem off_square (v : Vertex n) (hv : ¬ touches i j v) :
    boundary S i j (restrictCoords _ S (difference n (Pi.single v 1))) = 0 := by
  have ha : (i.castSucc,j.castSucc) ≠ v := by rintro rfl; simp [touches] at hv
  have hb : (i.succ,j.castSucc) ≠ v := by rintro rfl; simp [touches] at hv
  have hc : (i.castSucc,j.succ) ≠ v := by rintro rfl; simp [touches] at hv
  have hd : (i.succ,j.succ) ≠ v := by rintro rfl; simp [touches] at hv
  simp [boundary,read_coordinate,difference,Pi.single_apply,ha,hb,hc,hd]

end

end GroupOptimization.GeneralDeltaIP.Grid
