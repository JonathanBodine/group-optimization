import GeneralDeltaIP.HeightScheme.Long
import GeneralDeltaIP.HeightCopies.View

/-! # Eliminating a bounded number of disjoint unbalanced sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

private theorem recluster {H q : ℕ} {D : Atlas n} {U : Matrix (Fin k) (Fin n) ℤ}
    {S F : Finset (Fin n)} (sub : S ⊆ F) (ok : D.Valid)
    (rep : D.Presents U F) (height : D.Bounded F H) (pack : D.G.Pack univ q) :
    ∃ E : Atlas n, E.Valid ∧ E.Clean S ∧ E.Presents U S ∧ E.Bounded S H ∧ E.G.Pack univ q := by
  have up {x : Fin n → ℝ} (onS : On S x) : On F x :=
    fun i hi ↦ onS i (fun mem ↦ hi (sub mem))
  obtain ⟨E,π,hE,clean,new,bound,c,_⟩ := contract D U S ok
    (fun x hx ↦ rep _ (up hx)) (fun x p hx ↦ height x p (up hx))
  exact ⟨E,hE,clean,new,bound,packingContraction _ _ π c q (pack.mono (subset_univ _))⟩

theorem choices : Choices := by
  intro q H d
  obtain ⟨b,many⟩ := longOptions q H d
  refine ⟨room H,b,by unfold room; simp,fun t ↦ ?_⟩
  obtain ⟨K,opts⟩ := many t
  let c := 2*(K+1)*(2*H)
  refine ⟨c,?_⟩
  intro n k U fit
  obtain ⟨D,ok,rep,pack,hD⟩ := view_of_fit fit
  have build (p : ℕ) (le : p ≤ q) (E : Atlas n) (F : Finset (Fin n)) (valid : E.Valid)
      (pres : E.Presents U F) (height : E.Bounded F H) (bound : E.G.Pack univ p) :
      Scheme U t b c (margin d) (room H) p F := by
    induction p generalizing E F with
    | zero =>
      rw [Scheme]
      intro S sub
      obtain ⟨J,hj,cj,pj,bj,hp⟩ := recluster sub valid pres height bound
      exact opts J U S hj cj pj bj (fun A hA dis ↦ (hp A hA dis).trans le)
        (fun bad ↦ hp.zero (Mirror.Stable.univ _) ⟨K,bad⟩)
    | succ p ih =>
      rw [Scheme]
      intro S sub
      obtain ⟨J,hj,cj,pj,bj,hp⟩ := recluster sub valid pres height bound
      by_cases short : J.G.Short univ K
      · obtain ⟨Z,L,size,good,after,small,less⟩ := shortDrop J U S hj cj pj bj hp short
        exact Or.inr ⟨Z,size,ih (by omega) L _ good after small less⟩
      exact Or.inl (opts J U S hj cj pj bj (fun A hA dis ↦ (hp A hA dis).trans le) short)
  exact build q le_rfl D _ ok rep (hD H rfl) pack

end GroupOptimization.GeneralDeltaIP.Terrain
