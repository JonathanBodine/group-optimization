import GeneralDeltaIP.Paper7.Short
import GeneralDeltaIP.Paper7.Cuts
import GeneralDeltaIP.HeightScheme.Choices

/-! # Explicit quantitative options on every support -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet

open Gain Terrain Finset Matrix
open scoped Classical
open private clear from GeneralDeltaIP.HeightScheme.Long
open private recluster from GeneralDeltaIP.HeightScheme.Choices

variable {H t q R n k b c : ℕ} {δ : ℝ}

private theorem long (ht : 0 < t) (pos : 0 < δ)
    (radius : reach H δ ≤ R) (limit : (8*q+1)*(2*R+3) ≤ b)
    (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ) (F : Finset (Fin n))
    (ok : D.Valid) (clean : D.Clean F) (rep : D.Presents U F) (height : D.Bounded F H)
    (pack : D.G.Pack univ q) (large : ¬ D.G.Short univ (32*t)) :
    Options U F t b δ (room H) := by
  obtain ⟨B,good,overlap⟩ := Patches.cuts (reach H δ + 1) ht pack large
  refine ⟨fun i ↦ F \ D.zone (B i) (2*H),fun i ↦ D.zone (B i) (reach H δ),
    zoneOverlap _ _ _ ok.toLocal (fun i ↦ (good i).1) ?_,
    fun i ↦ localChange _ _ _ _ _ ok clean rep height (good i).1 pos,
    fun i ↦ balanced _ _ _ _ _ ok rep sdiff_subset (good i).1 (good i).2
      (clear ok clean height _ (good i).1)⟩
  exact fun v ↦ (overlap v).trans ((Nat.mul_le_mul_left _ (by omega)).trans limit)

theorem choices (ht : 0 < t) (pos : 0 < δ) (radius : reach H δ ≤ R)
    (limit : (8*q+1)*(2*R+3) ≤ b) (enough : 32*t*(2*H) ≤ c)
    {U : Matrix (Fin k) (Fin n) ℤ} {F : Finset (Fin n)} (D : Atlas n)
    (ok : D.Valid) (rep : D.Presents U F) (height : D.Bounded F H) (pack : D.G.Pack univ q) :
    Scheme U t b c δ (room H) q F := by
  let K := 32*t
  have opts := long (n := n) (k := k) ht pos radius limit
  have build (p : ℕ) (le : p ≤ q) (E : Atlas n) (F : Finset (Fin n)) (valid : E.Valid)
      (pres : E.Presents U F) (height : E.Bounded F H) (bound : E.G.Pack univ p) :
      Scheme U t b c δ (room H) p F := by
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
      · obtain ⟨Z,L,size,good,after,small,less⟩ := drop J U S hj cj pj bj hp short
        exact Or.inr ⟨Z,size.trans enough,ih (by omega) L _ good after small less⟩
      exact Or.inl (opts J U S hj cj pj bj (fun A hA dis ↦ (hp A hA dis).trans le) short)
  exact build q le_rfl D F ok rep height pack

end GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet
