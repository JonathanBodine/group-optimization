import GeneralDeltaIP.FarmLP.Band
import GeneralDeltaIP.FarmLP.Average
import GeneralDeltaIP.PanelChart.Greedy

/-! # Linear readings of global heights and private row coefficients -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm

open Finset Matrix Gain Terminals

variable {s n k : ℕ} (F : Farm n s)

abbrev Index (d : Fin s → ℕ) := Σ i, Fin (d i)
abbrev Rows := Fin n ⊕ Index F.N
abbrev Cols := Fin n ⊕ Index F.K

def publicRow (A : Placement n) (a b : ℤ) (j : Fin n) :=
  a * (pathMatrix A 0 j - pathMatrix A 1 j) + b * (pathMatrix A 1 j - pathMatrix A 2 j)

def priv (i : Fin s) (l : Fin (F.N i)) (j : Fin s) (q : Fin (F.K j)) :=
  if e : j = i then (F.site i).T (e ▸ q) l else 0

def matrix : Matrix F.Rows F.Cols ℤ := Matrix.of fun r c ↦
  match r,c with
  | .inl i, .inl j => if j = i then 2 else 0
  | .inl _, .inr _ => 0
  | .inr ⟨i,l⟩, .inl j => publicRow (F.path i) ((F.site i).a l) ((F.site i).b l) j
  | .inr ⟨i,l⟩, .inr ⟨j,q⟩ => F.priv i l j q

def band (lo hi w : Fin n → ℤ) (m : ℤ) : Band F.Rows F.Cols where
  A := F.matrix
  lo := Sum.elim lo fun j ↦ (F.site j.1).I.lower j.2 - (F.site j.1).c j.2
  hi := Sum.elim hi fun j ↦ (F.site j.1).I.upper j.2 - (F.site j.1).c j.2
  w := Sum.elim w fun j ↦ 2 * m * (F.site j.1).w j.2

private theorem unit {I J : Type} {A : Matrix I J ℤ} (tu : A.IsTotallyUnimodular)
    (i : I) (j : J) : |A i j| ≤ 1 := by
  obtain ⟨s,hs⟩ := tu.apply i j
  rw [← hs]
  cases s <;> decide

private theorem coeff {D : Site n k} (ok : D.Valid) (j : Fin n) :
    |D.a j| ≤ 1 ∧ |D.b j| ≤ 1 := by
  obtain ⟨_,u,v,g⟩ := ok
  generalize D.a = a, D.b = b at g ⊢
  cases g with
  | none => simp
  | edge _ _ tu _ => exact ⟨unit tu 0 j,by simp⟩
  | pair _ _ _ _ tu _ => exact ⟨unit tu 0 (.inl j),unit tu (Fin.succ 0) (.inl j)⟩

private theorem pin_small (A : Placement n) (i : Fin 3) (j : Fin n) :
    |pathMatrix A i j| ≤ 1 := by
  rcases e : A i with _ | ⟨k,s⟩
  · simp [pathMatrix,e,Terminals.pin]
  cases s <;> simp [pathMatrix,e,Terminals.pin,Reading.unit,Stable.Box.act] <;> split <;> simp

theorem small (ok : F.Valid) (r : F.Rows) (c : F.Cols) : |F.matrix r c| ≤ 4 := by
  rcases r with i | ⟨i,l⟩ <;> rcases c with j | ⟨j,q⟩
  · simp [matrix]; split <;> decide
  · simp [matrix]
  · obtain ⟨a,b⟩ := coeff (ok i) l
    have single (x : ℤ) (hx : |x| ≤ 1) (u v : Fin 3) :
        |x * (pathMatrix (F.path i) u j - pathMatrix (F.path i) v j)| ≤ 2 := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans ?_
      rw [one_mul]
      exact (abs_sub _ _).trans (add_le_add (pin_small _ _ _) (pin_small _ _ _))
    exact (abs_add_le _ _).trans (add_le_add (single _ a 0 1) (single _ b 1 2))
  change |F.priv i l j q| ≤ 4
  unfold priv
  split
  · obtain ⟨_,_,_,g⟩ := ok i
    exact (unit (private_data g).1 _ _).trans (by decide)
  decide

def height (z : F.Cols → ℤ) (i : Fin n) := z (.inl i)
def localVar (z : F.Cols → ℤ) (i : Fin s) (r : Fin (F.K i)) := z (.inr ⟨i,r⟩)

def physical (p : ℕ) (z : F.Cols → ℤ) : F.Word :=
  fun i ↦ shift (F.site i).a (F.site i).b (F.site i).c p (place (F.path i) (F.height z)) +
    (F.site i).Tᵀ *ᵥ F.localVar z i

theorem global_read (z : F.Cols → ℤ) (i : Fin n) :
    (F.matrix *ᵥ z) (.inl i) = 2 * F.height z i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,matrix,height]

private theorem pin_read (A : Placement n) (h : Fin n → ℤ) (j : Fin 3) :
    pathMatrix A j ⬝ᵥ h = place A h j := by
  rcases e : A j with _ | ⟨k,s⟩
  · simp [place,pathMatrix,e,Terminals.pin,dotProduct]
  cases s <;> simp [place,pathMatrix,e,Terminals.pin,dotProduct,Reading.unit,Stable.Box.act]

theorem local_read (p : ℕ) (z : F.Cols → ℤ) (i : Fin s) (l : Fin (F.N i)) :
    (F.matrix *ᵥ z) (.inr ⟨i,l⟩) = F.physical p z i l - p * (F.site i).c l := by
  have pr (a b : ℤ) : publicRow (F.path i) a b ⬝ᵥ F.height z =
      a * (place (F.path i) (F.height z) 0 - place (F.path i) (F.height z) 1) +
      b * (place (F.path i) (F.height z) 1 - place (F.path i) (F.height z) 2) := by
    rw [← pin_read,← pin_read,← pin_read]
    simp only [publicRow,dotProduct,add_mul,mul_assoc,sub_mul,sum_add_distrib,
      sum_sub_distrib,← mul_sum]
  rw [mulVec,dotProduct,Fintype.sum_sum_type]
  change publicRow _ _ _ ⬝ᵥ F.height z +
    (∑ j : Index F.K, F.priv i l j.1 j.2 * F.localVar z j.1 j.2) = _
  rw [pr,Fintype.sum_sigma,sum_eq_single i]
  · simp only [physical,shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec,
      transpose_apply,dotProduct,priv,↓reduceDIte]
    ring
  · intro j _ ne
    simp [priv,ne]
  simp

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm
