import TrimodularIP.Linkage.Border

/-! # A pairwise position cover on three joint columns -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}

variable {l m : τ}

theorem Joint.triangle (h : MassRows D F γ) (hu : Joint D u)
    (i j k : ι) (hs : position D i (u s) = 0) (ht : position D i (u t) = 1)
    (hl : position D i (u l) = 1) (is' : position D j (u s) = 1)
    (it' : position D j (u t) = 0) (il' : position D j (u l) = 1)
    (js : position D k (u s) = 1) (jt : position D k (u t) = 1)
    (jl : position D k (u l) = 0) : False := by
  have hb := hu.minor h ![.inl i,.inl j,.inl k] ![s,t,l]
  have he (a : ι) (b : τ) : (stacked D F *ᵥ u b) (.inl a) = position D a (u b) := rfl
  norm_num [Matrix.det_fin_three,he,hs,ht,hl,is',it',il',js,jt,jl] at hb

theorem Witness.triangle [Fintype τ] (h : LocalData D F γ I) (hu : LiftFamily D I p u)
    (hw : Witness D I c p u K d)
    (hs : s ∈ K) (ht : t ∈ K) (hl : l ∈ K) (hm : m ∈ K)
    (hst : s ≠ t) (hsl : s ≠ l) (htl : t ≠ l)
    (hms : m ≠ s) (hmt : m ≠ t) (hml : m ≠ l)
    (hpair : ∀ a ∈ K, ∀ b ∈ K, a ≠ b →
      ∃ i, position D i (u a) = 1 ∧ position D i (u b) = 1) : False := by
  obtain ⟨i,hit,hil⟩ := hpair t ht l hl htl
  obtain ⟨j,hjs,hjl⟩ := hpair s hs l hl hsl
  obtain ⟨k,hks,hkt⟩ := hpair s hs t ht hst
  have no (a : ι) := hw.edge.no_three (i := a) h.rows (hw.hits s hs) (hw.hits t ht) (hw.hits l hl) hst hsl htl
  have his := (hu.binary h s i).resolve_right fun hs ↦ no _ hs hit hil
  have hjt := (hu.binary h t j).resolve_right fun ht ↦ no _ hjs ht hjl
  have hkl := (hu.binary h l k).resolve_right fun hl ↦ no _ hks hkt hl
  have hj := hw.edge.adjusted (hw.hits m hm)
  apply hj.triangle (s := some s) (t := some t) (l := some l) h.rows i j k <;>
    simp [attachDir,replaceLift,hms,hmt,hml,his,hit,hil,hjs,hjt,hjl,hks,hkt,hkl]

end GroupOptimization.TrimodularIP.Linkage
