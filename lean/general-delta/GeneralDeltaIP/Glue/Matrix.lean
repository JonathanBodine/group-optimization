import GeneralDeltaIP.Glue.Signing

/-! # Appending two checks to a block diagonal matrix

The checks compare the two pairs of markers modulo two. Over the integers
each pair comes with its own signs. We may negate all selected rows on the
right to keep both check columns balanced.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary.Glue

open Matrix Polyhedra Verifier

variable {I J ι κ : Type} {A : Matrix I ι ℤ} {B : Matrix J κ ℤ}
variable {a : Fin 2 → ι} {b : Fin 2 → κ} {e f : Fin 2 → ℤ}

def checkedMatrix (A : Matrix I ι ℤ) (B : Matrix J κ ℤ)
    (a : Fin 2 → ι) (b : Fin 2 → κ) (e f : Fin 2 → ℤ) :
    Matrix (I ⊕ J) ((ι ⊕ κ) ⊕ Fin 2) ℤ :=
  fromCols (fromBlocks A 0 0 B) (fromRows (fun i k ↦ A i (a k) * e k)
    (fun j k ↦ B j (b k) * f k))

variable [Fintype I] [Fintype J]

private theorem activity_check (u : I → ℤ) (v : J → ℤ) (s : ℤ) (k : Fin 2) :
    activity (checkedMatrix A B a b e f) (Sum.elim u (fun j ↦ v j * s)) (.inr k) =
      activity A u (a k) * e k + activity B v (b k) * f k * s := by
  simp only [activity,checkedMatrix,Fintype.sum_sum_type,fromCols_apply_inr,
    Sum.elim_inl,Sum.elim_inr,Finset.sum_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
  · change A i (a k) * e k * u i = _
    ring
  · change B i (b k) * f k * (v i * s) = _
    ring

theorem checkedMatrix_tu [Fintype ι] [Fintype κ]
    (hA : A.IsTotallyUnimodular) (hB : B.IsTotallyUnimodular)
    (ha : Compatible A a e) (hb : Compatible B b f) :
    (checkedMatrix A B a b e f).IsTotallyUnimodular := by
  apply (tu_iff_rows _).mpr
  intro x
  obtain ⟨u,hu,hU⟩ := (tu_iff_rows _).mp hA (x ∘ Sum.inl)
  obtain ⟨v,hv,hV⟩ := (tu_iff_rows _).mp hB (x ∘ Sum.inr)
  obtain ⟨s,hs,hpair⟩ := align (x := fun k ↦ activity A u (a k) * e k)
    (y := fun k ↦ activity B v (b k) * f k)
    (fun k ↦ ternary_scale (hU _) (ha.unit k)) (fun k ↦ ternary_scale (hV _) (hb.unit k))
    (ha.bound u hU) (hb.bound v hV)
  refine ⟨Sum.elim u (fun j ↦ v j * s),?_,?_⟩
  · rintro (i | j)
    · exact hu i
    · exact matches_scale (hv j) hs
  · rintro ((i | j) | k)
    · simpa [activity,checkedMatrix,Fintype.sum_sum_type] using hU i
    · simpa [activity,checkedMatrix,Fintype.sum_sum_type,Finset.sum_mul,mul_assoc] using
        ternary_scale (hV j) hs
    · rw [activity_check]
      exact hpair k

end GroupOptimization.GeneralDeltaIP.Binary.Glue
