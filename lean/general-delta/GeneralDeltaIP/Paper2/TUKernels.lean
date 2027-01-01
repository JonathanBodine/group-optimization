import GeneralDeltaIP.Paper2.TUAlignment
import GeneralDeltaIP.Glue.Signing

/-! # Exact coupled equations after identifying the shared coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Assembly

open Matrix Polyhedra StarRefinement LaminarTrees Binary.Glue
open scoped Classical

variable {n : ℕ} {o : Output} {R : Type} [CommRing R]

theorem entry_dot (i : Index o) (r : Fin (data o i).rows) (F : Finset ℕ)
    (x : ℕ → R) (hx : ∀ a ∉ F, x a = 0) :
    (∑ a ∈ F, (Int.castRingHom R) (entry o i r a) * x a) =
      ((data o i).matrix.map (Int.castRingHom R) *ᵥ reading o i x) r := by
  simp only [entry,map_sum,Finset.sum_mul,mulVec,dotProduct,map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single ((bag o i).label k)]
  · simp only [ite_true,reading,signed]
    split <;> simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro ha
    simp [hx _ ha]

theorem coupled (o : Output) (s : Finset (Index o)) (R : Type) [CommRing R] :
    Coupled o s R := by
  intro x
  let y : ℕ → R := fun a ↦ if h : a ∈ labels o s then x ⟨a,h⟩ else 0
  have vanish (a : ℕ) (ha : a ∉ labels o s) : y a = 0 := by simp [y,ha]
  have eq (i : ↥s) :
      reading o i.val y =
        (fun k ↦ signed ((bag o i.val).neg k) (x (column o s i k))) := by
    ext k
    have hm : (bag o i.val).label k ∈ labels o s := (column o s i k).property
    simp [reading,y,hm,column]
  simp only [funext_iff,Sigma.forall,Pi.zero_apply]
  refine forall_congr' fun i ↦ forall_congr' fun r ↦ ?_
  have dot := entry_dot i.val r (labels o s) y vanish
  rw [eq i, ← Finset.sum_coe_sort] at dot
  simpa [mulVec,dotProduct,stack,y] using congrArg (· = 0) dot

def response (o : Output) (i : Index o) (u : Fin (data o i).rows → ℤ) (a : ℕ) :=
  ∑ r, entry o i r a * u r

theorem response_zero (i : Index o) (u : Fin (data o i).rows → ℤ) (a : ℕ)
    (h : a ∉ (bag o i).labels) : response o i u a = 0 := by
  have hn (k : Fin (bag o i).edges) : (bag o i).label k ≠ a := fun e ↦ h ⟨k,e⟩
  simp [response,entry,hn]

theorem Valid.response_signed (h : Valid o n) (i : Index o)
    (u : Fin (data o i).rows → ℤ) (k : Fin (bag o i).edges) :
    response o i u ((bag o i).label k) =
      signed ((bag o i).neg k) (activity (data o i).matrix u k) := by
  cases hk : (bag o i).neg k <;>
    simp [response,entry,signed,(h.injective i).eq_iff,hk,activity]

theorem Valid.response_ternary (h : Valid o n) (i : Index o)
    (u : Fin (data o i).rows → ℤ)
    (good : ∀ k, Ternary (activity (data o i).matrix u k)) (a : ℕ) :
    Ternary (response o i u a) := by
  by_cases ha : a ∈ (bag o i).labels
  · obtain ⟨k,rfl⟩ := ha
    rw [h.response_signed]
    unfold signed
    split
    · simpa using ternary_scale (good k) (.inr rfl : (-1:ℤ) = 1 ∨ (-1:ℤ) = -1)
    · exact good k
  rw [response_zero _ _ _ ha]
  exact .inl rfl

theorem response_orthogonal (i : Index o) (u : Fin (data o i).rows → ℤ)
    (l : Link) (x : ℕ → ℤ) (hx : ∀ a ∉ l.keys, x a = 0)
    (kernel : (data o i).matrix *ᵥ reading o i x = 0) :
    (∑ a ∈ l.keys.toFinset, response o i u a * x a) = 0 := by
  simp only [response,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have dot := entry_dot i r l.keys.toFinset x (by simpa)
  have hz : (∑ a ∈ l.keys.toFinset, entry o i r a * x a) = 0 := by simpa [kernel] using dot
  simp_rw [mul_right_comm (entry o i r _) (u r)]
  rw [← Finset.sum_mul,hz,zero_mul]

end GroupOptimization.GeneralDeltaIP.Paper.S2.Assembly
