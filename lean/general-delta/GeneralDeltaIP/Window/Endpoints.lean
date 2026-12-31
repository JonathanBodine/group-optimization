import GeneralDeltaIP.Window.Bounds
import TrimodularIP.Timing.WindowCode

/-!
# The charged rounding step

Use the common positive denominator of the vertex coordinates. The
integer quotient of a negated numerator supplies the negated ceiling,
including for negative values. Paper II's bounded-index conversion is
used only after subtracting the endpoints.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Window.Query

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program TrimodularIP.Short.Translation

variable {Δ : ℕ}

section

variable {I : Instance} (Q : Query I Δ)

theorem lower_eq (i : Fin I.m) :
    Q.lower i = - ((-imageNum I.A Q.v i) / (factor Q.v : ℤ)) - (I.n * Δ : ℕ) := by
  have hr : ((I.n * Δ : ℕ) : ℚ) = (((I.n * Δ : ℕ) : ℤ) : ℚ) := by simp
  rw [lower, hr, Int.ceil_sub_intCast, ← image_eq]
  have hf : ⌊-((imageNum I.A Q.v i : ℚ) / factor Q.v)⌋ =
      -⌈(imageNum I.A Q.v i : ℚ) / factor Q.v⌉ := Int.floor_neg
  rw [← neg_div, Int.floor_div_natCast, ← Int.cast_neg, Int.floor_intCast] at hf
  omega

theorem upper_eq (i : Fin I.m) :
    Q.upper i = min (imageNum I.A Q.v i / (factor Q.v : ℤ) + (I.n * Δ : ℕ)) (I.b i) := by
  have hr : ((I.n * Δ : ℕ) : ℚ) = (((I.n * Δ : ℕ) : ℤ) : ℚ) := by simp
  rw [upper, hr, Int.floor_add_intCast, ← image_eq, Int.floor_div_natCast, Int.floor_intCast]

end

variable {Ω : Type} {E : Env Ω} {I : Ω → Instance} {Q : ∀ i, Query (I i) Δ}

theorem lowerCode (hn : SP E (fun i ↦ .idx (I i).n))
    (ha : SP E (fun i ↦ .integerVector
      (divide (-imageNum (I i).A (Q i).v) (factor (Q i).v)))) :
    SP E (fun i ↦ .integerVector (Q i).lower) := by
  have hr := (hn.mul (Run.const E Δ)).castQ
  refine ha.len.vector fun _ t hj ↦ ?_
  exact (((ha.pull t).entry hj).negQ.subQ (hr.pull t)).congr fun _ ↦ by simp [lower_eq,divide]

theorem upperCode (hn : SP E (fun i ↦ .idx (I i).n))
    (ha : SP E (fun i ↦ .integerVector
      (divide (imageNum (I i).A (Q i).v) (factor (Q i).v))))
    (hb : SP E (fun i ↦ .integerVector (I i).b)) :
    SP E (fun i ↦ .integerVector (Q i).upper) := by
  have hr := (hn.mul (Run.const E Δ)).castQ
  refine ha.len.vector fun _ t hj ↦ ?_
  have hs := ((ha.pull t).entry hj).addQ (hr.pull t)
  exact (hs.minQ ((hb.pull t).entry hj)).congr fun _ ↦ by simp [upper_eq,divide]

theorem endpointsAct (u : Act E (fun _ ↦ Seed.seed true))
    (hm : Act E (fun i ↦ .integerMatrix (I i).A))
    (hb : Act E (fun i ↦ .integerVector (I i).b))
    (hv : Act E (fun i ↦ .fractions (Q i).v))
    (h : ∀ i, (Q i).Valid) :
    Act E (fun i ↦ .pair (.integerVector (Q i).lower) (.pair (.integerVector (Q i).upper)
      (.indices fun j ↦ ((Q i).upper j - (Q i).lower j).toNat))) := by
  have hn := hv.fst.len
  have hq := computeAct u (hm.pair hv) (fun _ hs x ↦
    imagesCode (v := fun i ↦ (Q i).v) hs x.fst x.snd)
  have hl := mapAct u (hn.pair hq.fst) (fun _ x ↦ lowerCode (Q := Q) x.fst x.snd)
  have hh := mapAct u (hn.pair (hq.snd.pair hb)) (fun _ x ↦
    upperCode (Q := Q) x.fst x.snd.fst x.snd.snd)
  refine hl.pair (hh.pair (mapAct u (hl.pair (hh.pair hn)) fun D x ↦ ?_))
  exact widthsCode x.fst x.snd.fst (((Run.const D 2).mul x.snd.snd).mul (Run.const D Δ))
    fun i j ↦ Int.toNat_le.mpr ((h i).width j)

end GroupOptimization.GeneralDeltaIP.Window.Query
