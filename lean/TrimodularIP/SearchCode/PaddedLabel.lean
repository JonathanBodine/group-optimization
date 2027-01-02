import TrimodularIP.SearchCode.ChartCode
import TrimodularIP.SearchCode.Labels
import TrimodularIP.Algorithm.AllTight

/-! # Padded optimal label calls

Zero rows may be inserted at every loose position. This preserves
feasibility and both lexicographic comparisons.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Chart

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive
open scoped Classical

variable {m n : ℕ} {X : UnitBox (Fin m) n} {v : Point n}
    {D : Matrix (X.Tight v) (Fin n) ℤ} {u H y : Vec ℤ n} {p : ℤ}

theorem on_tight (i : X.Tight v) (y : Vec ℤ n) :
    (Pad.matrix D *ᵥ y) i.val = (D *ᵥ y) i := by
  rw [Matrix.mulVec,Pad.tight]; rfl

theorem off_tight {i : Fin m} (hi : ¬ (X.slack v i = 0 ∨ X.slack v i = 1)) (y : Vec ℤ n) :
    (Pad.matrix D *ᵥ y) i = 0 := by
  rw [Matrix.mulVec,Pad.zero hi,zero_dotProduct]

theorem cost_eq (b : Point m) (y : Vec ℤ n) :
    b ⬝ᵥ realVec (Pad.matrix D *ᵥ y) = (b ∘ Subtype.val) ⬝ᵥ realVec (D *ᵥ y) := by
  rw [dotProduct,dotProduct,← Fintype.sum_subtype_add_sum_subtype
    (fun i ↦ X.slack v i = 0 ∨ X.slack v i = 1)]
  simp only [Function.comp_apply, realVec_apply,on_tight]
  apply add_eq_left.mpr
  exact Finset.sum_eq_zero fun i _ ↦ by rw [off_tight i.property,Int.cast_zero,mul_zero]

def label (D : Matrix (X.Tight v) (Fin n) ℤ) (u H : Vec ℤ n) (p : ℤ) : Label (Fin m) n :=
  ⟨Pad.matrix D, X.fixed, H, p, -(H ⬝ᵥ u)⟩

theorem weight_eq (y : Vec ℤ n) :
    (label D u H p).weight y = (X.vertexLabel v D u H p).weight y := by
  unfold Label.weight label vertexLabel
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ X.slack v i = 0 ∨ X.slack v i = 1)]
  simp only [on_tight]
  exact add_eq_left.mpr (Finset.sum_eq_zero fun i _ ↦ off_tight i.property _)

theorem feasible_iff :
    (label D u H p).Feasible y ↔ (X.vertexLabel v D u H p).Feasible y := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_,fun i ↦ ?_,fun i hi ↦ ?_,h.residue⟩
    · exact (on_tight (D := D) i y) ▸ h.lower i.val
    · exact (on_tight (D := D) i y) ▸ h.upper i.val
    · exact (on_tight (D := D) i y).symm.trans (h.vanish i.val hi)
  intro h
  refine ⟨fun i ↦ ?_,fun i ↦ ?_,fun i hi ↦ ?_,h.residue⟩
  · by_cases hi : X.slack v i = 0 ∨ X.slack v i = 1
    · exact (h.lower ⟨i,hi⟩).trans_eq (on_tight ⟨i,hi⟩ y).symm
    exact (off_tight hi y).symm.le
  · by_cases hi : X.slack v i = 0 ∨ X.slack v i = 1
    · exact (on_tight ⟨i,hi⟩ y).trans_le (h.upper ⟨i,hi⟩)
    exact (off_tight hi y).trans_le zero_le_one
  by_cases hk : X.slack v i = 0 ∨ X.slack v i = 1
  · exact (on_tight ⟨i,hk⟩ y).trans (h.vanish ⟨i,hk⟩ hi)
  exact off_tight hk _

theorem label_answer {o : Option (Vec ℤ n)} {b : Point m}
    (ho : (label D u H p).Answer b o) :
    (X.vertexLabel v D u H p).Answer (b ∘ Subtype.val) o := by
  cases o with
  | none => exact fun _ hz ↦ ho _ (feasible_iff.mpr hz)
  | some y =>
    refine ⟨feasible_iff.mp ho.1, fun z hz ↦ ?_⟩
    have e := ho.2 z (feasible_iff.mpr hz)
    rw [weight_eq,weight_eq] at e
    simpa only [label,vertexLabel,cost_eq] using e

section
variable {Ω : Type} {src : Ω → Value} {m n : Ω → ℕ}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {v : ∀ i, Point (n i)}
    {D : ∀ i, Matrix ((X i).Tight (v i)) (Fin (n i)) ℤ}
    {u H w : ∀ i, Vec ℤ (n i)} {p : Ω → ℤ} {c : ∀ i, Fractions (m i)}

theorem optimize (seed : Binary src (fun _ ↦ Seed.seed true))
    (h : Binary src (fun i ↦ (X i).encoded (w i)))
    (hd : Binary src (fun i ↦ .integerMatrix (Pad.matrix (D i))))
    (hu : Binary src (fun i ↦ .integerVector (u i)))
    (hh : Binary src (fun i ↦ .integerVector (H i)))
    (hp : Binary src (fun i ↦ .rat (p i)))
    (hc : Binary src (fun i ↦ .fractions (c i)))
    (hprime : ∀ i, p i = 2 ∨ p i = 3) (htu : ∀ i, (D i).IsTotallyUnimodular) :
    ∃ o : ∀ i, Option (Vec ℤ (n i)), Binary src (fun i ↦ Label.packed (o i)) ∧
      ∀ i, ((X i).vertexLabel (v i) (D i) (u i) (H i) (p i)).Answer
        (liftQ (c i).val ∘ Subtype.val) (o i) := by
  have t : Binary src (fun i ↦ .rat (↑(-(H i ⬝ᵥ u i)) : ℚ)) :=
    Binary.map seed (hh.pair hu) fun _ g ↦
      (g.fst.dot g.snd).negQ.congr fun i ↦ by simp [dotProduct]
  have k := Binary.map seed hp (fun _ g ↦ indexCode g hprime)
  have a : Binary src (fun i ↦ (label (D i) (u i) (H i) (p i)).input (c i) (p i).natAbs) :=
    k.pair (hd.pair (h.snd.snd.fst.pair (hh.pair (t.pair hc))))
  obtain ⟨o,ho,e⟩ := Label.optimizeBinary seed a
    (fun i ↦ by rcases hprime i with b|b <;> norm_num [b])
    (fun i ↦ by rcases hprime i with b|b <;> norm_num [label,b])
    (fun i ↦ Pad.tu (htu i))
  exact ⟨o,ho,fun i ↦ label_answer (e i)⟩

end

end GroupOptimization.TrimodularIP.UnitBox.Chart
