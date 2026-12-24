import TrimodularIP.Timing.ShiftCode

/-!
Bounded widths, signed offsets, and the input to the private-variable construction.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

open Program
variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
    {M : ∀ u, Mat ℤ (m u) (n u)} {b : ∀ u, Vec ℤ (m u)} {v : ∀ u, Fractions (n u)}

theorem radiusCode (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .rat (↑(3*(n i:ℤ) : ℤ) : ℚ)) :=
  ((Run.literalInt E 3).mulQ hn.castQ).congr fun _ ↦ by simp

theorem loCode
    (ht : SP E (fun i ↦ .integerVector (M i *ᵥ shift (v i).val)))
    (hn : SP E (fun i ↦ .idx (n i)))
    (ha : SP E (fun i ↦ .integerVector (divide (-imageNum (M i) (v i)) (factor (v i))))) :
    SP E (fun i ↦ .integerVector (lower (M i) (v i).val)) := by
  refine ht.len.vector fun _ l hj ↦ ?_
  have hs := ((ha.pull l).entry hj).negQ.subQ ((ht.pull l).entry hj)
  exact (hs.subQ ((radiusCode hn).pull l)).congr fun _ ↦ by simp [lo_eq,divide]

theorem upCode
    (ht : SP E (fun i ↦ .integerVector (M i *ᵥ shift (v i).val)))
    (hn : SP E (fun i ↦ .idx (n i)))
    (ha : SP E (fun i ↦ .integerVector (divide (imageNum (M i) (v i)) (factor (v i)))))
    (hb : SP E (fun i ↦ .integerVector (b i))) :
    SP E (fun i ↦ .integerVector (upper (M i) (b i) (v i).val)) := by
  refine ht.len.vector fun _ l hj ↦ ?_
  have hs := (ht.pull l).entry hj
  have h₁ := (((ha.pull l).entry hj).subQ hs).addQ ((radiusCode hn).pull l)
  have h₂ := ((hb.pull l).entry hj).subQ hs
  exact (h₁.minQ h₂).congr fun _ ↦ by simp [up_eq,divide]

theorem widthsCode {l h : ∀ u, Vec ℤ (m u)} {s : Ω → ℕ}
    (hl : SP E (fun i ↦ .integerVector (l i)))
    (hh : SP E (fun i ↦ .integerVector (h i)))
    (hs : SP E (fun i ↦ .idx (s i))) (hb : ∀ i j, (h i j - l i j).toNat ≤ s i) :
    SP E (fun i ↦ .indices fun j ↦ (h i j - l i j).toNat) := by
  refine hl.len.vec fun D f hj ↦ ?_
  have hd := ((hh.pull f).entry hj).subZ ((hl.pull f).entry hj)
  refine Run.boundedIndex ?_ (hs.pull f) (fun i ↦ hb i.1 i.2)
  have hd' := (hd.ltQ (Run.zeroQ D)).iteQ (Run.zeroQ D) hd
  refine hd'.congr fun i ↦ ?_
  by_cases ha : h i.1 i.2 - l i.1 i.2 < 0
  · have ha' : (↑(h i.1 i.2 - l i.1 i.2) : ℚ) < 0 := by exact_mod_cast ha
    simp only [ha',ite_true,Int.toNat_eq_zero.mpr ha.le,Nat.cast_zero]
  have he := Int.toNat_of_nonneg (not_lt.mp ha)
  apply congrArg Value.rat
  rw [ite_eq_right (by exact_mod_cast ha : ¬ (↑(h i.1 i.2 - l i.1 i.2) : ℚ) < 0)]
  exact_mod_cast he.symm

/-- Compute the translation, lower endpoints and truncated integral widths.
This includes the empty set of rows. The upper bound on each width is used
to create an index, without converting the original right hand side to one. -/
theorem windowAct (u : Act E (fun _ ↦ Seed.seed true))
    (hm : Act E (fun i ↦ .integerMatrix (M i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hv : Act E (fun i ↦ .fractions (v i)))
    (hw : ∀ i j, (window (M i) (b i) (v i).val).k j ≤ 6*n i) :
    Act E (fun i ↦ .integerVector (shift (v i).val)) ∧
    Act E (fun i ↦ .integerVector (window (M i) (b i) (v i).val).l) ∧
    Act E (fun i ↦ .indices (window (M i) (b i) (v i).val).k) := by
  have hs := computeAct u hv (fun _ h x ↦ shiftCode (v := v) h x)
  have ht := mapAct u (hm.pair hs) (fun _ x ↦ productCode x.fst x.snd)
  have hq := computeAct u (hm.pair hv) (fun _ h x ↦ imagesCode (v := v) h x.fst x.snd)
  have hx := ht.pair hv.fst.len
  have hl := mapAct u (hx.pair hq.fst) (fun _ x ↦ loCode (v := v) x.fst.fst x.fst.snd x.snd)
  have hh := mapAct u (hx.pair (hq.snd.pair hb)) (fun _ x ↦
    upCode (v := v) x.fst.fst x.fst.snd x.snd.fst x.snd.snd)
  refine ⟨hs,hl,mapAct u (hl.pair (hh.pair hv.fst.len)) fun D h ↦ ?_⟩
  exact widthsCode h.fst h.snd.fst ((Run.const D 6).mul h.snd.snd) hw

end GroupOptimization.TrimodularIP.Short.Translation
