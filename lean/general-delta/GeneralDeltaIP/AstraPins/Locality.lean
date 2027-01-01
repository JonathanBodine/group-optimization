import GeneralDeltaIP.AstraPins.Components
import GeneralDeltaIP.AstraThree.Components

/-! # Lemma 18.3. Every active block belongs to just one link component. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three.Region

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Gain.Reading Paper.S6

variable {I : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t m n u : ℕ}
    {P : Parts E p t} {B : (I × Fin 3) → Fin t → ℤ}

open Paper.S6.Signed Stable.Clause Pins

variable {c : ℕ} {g : Fin m ≃ ((I × Fin 3) ⊕ Empty)}
    {C : Fin c → Finset (Fin t)}

theorem ends {L : Mat ℤ m t} (h : Components L C) (s : ∀ i, Simple (L i))
    {j : Fin m} {v w : Fin t} (hv : L j v ≠ 0) (hw : L j w ≠ 0) :
    idx h v = idx h w := by
  rcases s j with e|⟨a,e⟩|⟨a,b,d,e⟩
  · exact (hv (by rw [e];rfl)).elim
  · have v' : v = a.1 := by_contra fun ne ↦ hv (by simp [e,unit,ne])
    have w' : w = a.1 := by_contra fun ne ↦ hw (by simp [e,unit,ne])
    rw [v',w']
  have v' : v = a.1 ∨ v = b.1 := by_contra fun bad ↦
    hv (by simp [e,unit,(not_or.mp bad).1,(not_or.mp bad).2])
  have w' : w = a.1 ∨ w = b.1 := by_contra fun bad ↦
    hw (by simp [e,unit,(not_or.mp bad).1,(not_or.mp bad).2])
  have cross := idx_link h (i := a) (j := b) ⟨d,(j,true),e⟩
  rcases v' with rfl|rfl <;> rcases w' with rfl|rfl <;> simp [cross]

theorem coordinates {x y a b : ℚ} (hx : x ≠ 0 ∨ y ≠ 0) (ha : a ≠ 0 ∨ b ≠ 0) :
    (x ≠ 0 ∧ a ≠ 0) ∨ (y ≠ 0 ∧ b ≠ 0) ∨ (x+y ≠ 0 ∧ a+b ≠ 0) := by
  by_cases e : x = 0
  · have hn := hx.resolve_left (not_not.mpr e)
    by_cases hb : b = 0
    · exact .inr (.inr (by simp [e,hb,hn,ha.resolve_right (not_not.mpr hb)]))
    exact .inr (.inl ⟨hn,hb⟩)
  by_cases f : a = 0
  · have hb := ha.resolve_left (not_not.mpr f)
    by_cases hy : y = 0
    · exact .inr (.inr (by simp [f,hy,hb,e]))
    exact .inr (.inl ⟨hy,hb⟩)
  exact .inl ⟨e,f⟩

def touches (P : Parts E p t) (i : I) (v : Fin t) := (P i).u v ≠ 0 ∨ (P i).v v ≠ 0

omit [Fintype I] [DecidableEq I] in
theorem one_component (a : Describes P B) (h : Components (links B g) C)
    {i : I} {v w} (hv : touches P i v) (hw : touches P i w) : idx h v = idx h w := by
  have use (k : Fin 3) (x : ports P v (i,k) ≠ 0) (y : ports P w (i,k) ≠ 0) :
      idx h v = idx h w := by
    refine ends h (simple a g) (j := g.symm (.inl (i,k))) ?_ ?_
    · simpa [links] using (show B (i,k) v ≠ 0 from fun hz ↦ x (by rw [a.chart,hz,Int.cast_zero]))
    simpa [links] using (show B (i,k) w ≠ 0 from fun hz ↦ y (by rw [a.chart,hz,Int.cast_zero]))
  rcases coordinates hv hw with x|x|x
  · exact use 0 x.1 x.2
  · exact use 1 x.1 x.2
  exact use 2 x.1 x.2

end GroupOptimization.GeneralDeltaIP.Astra.Three.Region
