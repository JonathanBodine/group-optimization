import TrimodularIP.Caps.Det

/-! # The three forbidden configurations in Appendix C (Claim 7.D) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


variable {α : Type} {v : α → τ} {o : τ} {G : α → α → Prop}
  {i j k l : α}

/-- Pair rows on the core and their binary traces on the extra column.
Only the edges on distinct vertices are used. -/
structure PairTrace (F : Matrix κ (Fin n) ℝ) (u : τ → Fin n → ℝ) (v : α → τ) (o : τ)
    (G : α → α → Prop) : Prop where
  symm : ∀ {i j}, G i j → G j i
  pair : ∀ i j, i ≠ j → ∃ r,
    (∀ k, centered F r (u (v k)) = if k = i ∨ k = j then 2/3 else -(1/3)) ∧
    centered F r (u o) = if G i j then 2/3 else -(1/3)

def SpokeTrace (F : Matrix κ (Fin n) ℝ) (u : τ → Fin n → ℝ) (v : α → τ) (o : τ) :=
  ∀ i, ∃ r, (∀ k, centered F r (u (v k)) = if k = i then 2/3 else -(1/3)) ∧
    centered F r (u o) = 2/3

def NoIsolate (G : α → α → Prop) := ∀ i, ∃ j, i ≠ j ∧ G i j

namespace PairTrace

set_option maxHeartbeats 600000 in
theorem noSingle (h : MassRows D F γ) (hu : Joint D u) (hp : PairTrace F u v o G)
    (hs : SpokeTrace F u v o ∨ NoIsolate G)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : G j k) (hj : ¬ G i j) (hk : ¬ G i k) : False := by
  have hr : ∃ r, centered F r (u (v i)) = 2/3 ∧ centered F r (u (v j)) = -(1/3) ∧
      centered F r (u (v k)) = -(1/3) ∧ centered F r (u o) = 2/3 := by
    rcases hs with hs|hs
    · obtain ⟨r,hr,ht⟩ := hs i
      exact ⟨r,by simp [hr],by simp [hr,hij.symm],by simp [hr,hik.symm],ht⟩
    obtain ⟨m,hm,hm'⟩ := hs i
    have hjm : j ≠ m := by rintro rfl; exact hj hm'
    have hkm : k ≠ m := by rintro rfl; exact hk hm'
    obtain ⟨r,hr,ht⟩ := hp.pair i m hm
    exact ⟨r,by simp [hr],by simp [hr,hij.symm,hjm],by simp [hr,hik.symm,hkm],
      by simp [ht,hm']⟩
  obtain ⟨r,hr,hs,ht,hx⟩ := hr
  obtain ⟨a,ha,ha'⟩ := hp.pair i j hij
  obtain ⟨b,hb,hb'⟩ := hp.pair i k hik
  obtain ⟨c,hc,hc'⟩ := hp.pair j k hjk
  have bd := centeredMinor h hu ![a,b,c,r] ![v i,v j,v k,o]
  norm_num [det4,Matrix.det_fin_three,ha,hb,hc,ha',hb',hc',hr,hs,ht,hx,he,hj,hk,
    hij,hik,hjk,hij.symm,hik.symm,hjk.symm] at bd

set_option maxHeartbeats 2000000 in
theorem noTwoParts (h : MassRows D F γ) (hu : Joint D u) (hp : PairTrace F u v o G)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (h1 : ¬ G i j) (h2 : G i k) (h3 : G i l) (h4 : G j k) (h5 : ¬ G k l) : False := by
  obtain ⟨a,ha,ha'⟩ := hp.pair i j hij
  obtain ⟨b,hb,hb'⟩ := hp.pair i k hik
  obtain ⟨c,hc,hc'⟩ := hp.pair i l hil
  obtain ⟨d,hd,hd'⟩ := hp.pair j k hjk
  obtain ⟨e,he,he'⟩ := hp.pair k l hkl
  have bd := centeredMinor h hu ![a,b,c,d,e] ![v i,v j,v k,v l,o]
  norm_num [det5,det4,Matrix.det_fin_three,ha,hb,hc,hd,he,ha',hb',hc',hd',he',
    h1,h2,h3,h4,h5,hij,hik,hil,hjk,hjl,hkl,hij.symm,hik.symm,hil.symm,hjk.symm,
    hjl.symm,hkl.symm] at bd

set_option maxHeartbeats 600000 in
theorem noTriangle (h : MassRows D F γ) (hu : Joint D u) (hp : PairTrace F u v o G)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hj : G i j) (hk : G i k) (he : G j k)
    (r : κ) (hr : centered F r (u (v i)) = -(1/3)) (hs : centered F r (u (v j)) = -(1/3))
    (ht : centered F r (u (v k)) = -(1/3)) (hx : centered F r (u o) = 2/3) : False := by
  obtain ⟨a,ha,ha'⟩ := hp.pair i j hij
  obtain ⟨b,hb,hb'⟩ := hp.pair i k hik
  obtain ⟨c,hc,hc'⟩ := hp.pair j k hjk
  have bd := centeredMinor h hu ![a,b,c,r] ![v i,v j,v k,o]
  norm_num [det4,Matrix.det_fin_three,ha,hb,hc,ha',hb',hc',hr,hs,ht,hx,he,hj,hk,
    hij,hik,hjk,hij.symm,hik.symm,hjk.symm] at bd

end PairTrace

end GroupOptimization.TrimodularIP.Caps
