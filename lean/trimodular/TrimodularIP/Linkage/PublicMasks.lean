import TrimodularChallenges.PropagationMasks
import TrimodularIP.Linkage.PublicFree
import TrimodularIP.Linkage.Simultaneous
import TrimodularIP.Linkage.Masks
import TrimodularIP.Linkage.Gap

/-! # Masks and strict gap on the public unit fibers -/

namespace GroupOptimization.TrimodularIP
open Matrix Circuits Finset Function Sites Sites.Projection Linkage
open scoped Classical

namespace SiteSystem.Local
variable {A : SiteSystem} (h : A.Local)
include h

theorem selected {τ : Type} {p : τ → A.ι} {u : τ → Fin A.n → ℝ} {P : A.Cost}
    (hu : A.Minima p u P) : Selected A.D A.I p u P :=
  ⟨⟨hu.1,hu.2.1,fun t ↦ (h.lifts_eq (hu.1 t)) ▸ (hu.2.2.1 t)⟩,hu.2.2.2⟩

theorem simultaneous {τ : Type} {p : τ → A.ι} {u : τ → Fin A.n → ℝ} {P : A.Cost}
    (hs : A.Selection p u) (hu : A.Minima p u P) : Simultaneous A.D A.I p u P := by
  obtain ⟨c,hg,hc⟩ := hs
  exact ⟨h.selected hu,c,hg,h.selected hc⟩

theorem obstruction {P : A.Cost} (hn : A.NoTwo) (ho : A.Obstructed P) :
    Linkage.Obstruction A.D A.F A.I P := by
  obtain ⟨i,hi,j,hj,hne,⟨hf,h₁,h₂⟩,hs⟩ := ho
  exact ⟨h.noTwo_iff.mp hn,hf,i,hi,j,hj,hne,h₁,h₂,mt (h.single_iff hi hj).mpr hs⟩

theorem count {k l m : A.κ} {x : Fin A.n → ℝ} {i : A.ι}
    (hx : x ∈ Lifts A.D A.I i) (he : A.triple k l m x = 1) :
    A.hitCount k l m x = 2 := by
  have read (j) : (if A.center j x = 2/3 then (1:ℝ) else 0) = A.center j x + 1/3 := by
    have hz : A.center j x = 2/3 ∨ A.center j x = -1/3 := lift_value h.localData hx j
    rcases hz with e|e <;> rw [e] <;> norm_num
  rw [hitCount,read,read,read]
  change A.center k x + A.center l x + A.center m x = 1 at he
  linarith

theorem certified {P : A.Cost} {i j : A.ι} (hi : i ∈ A.I) (hj : j ∈ A.I)
    (hc : A.CenteredPair P i j) : Certified A.D A.F A.I P i j := by
  rcases hc with ⟨k,rfl,hf,hu,hv⟩|⟨⟨k,l,rfl⟩|⟨k,l,m,rfl⟩,hf,hu,hv⟩
  · exact certified_single (k := k) hf ((h.universal_iff hi _).mp hu) ((h.universal_iff hj _).mp hv)
  · exact certified_diff (k := k) (l := l) h.localData hf hu hv
  exact certified_sum (k := k) (l := l) (m := m) h.localData hf hu hv

end SiteSystem.Local

theorem SiteSystem.extremeDirection {A : SiteSystem} {x d : Fin A.n → ℝ}
    (he : Turn A.D A.I x d) : A.ExtremeDirection x d :=
  ⟨mem_kernel.mp he.kernel,he.tangent,he.active,fun y hy ↦ he.line y (mem_kernel.mpr hy)⟩

theorem minimizingMasks : MinimizingMasks := by
  intro A h hn k l m P ho τ p u hs hu s t hst h₁ h₂
  have pair := (h.simultaneous hs hu).pair h.localData (h.noTwo_iff.mp hn) hst
  have aux {k l m : A.κ} := masks (x := u s) (y := u t) (k := k) (l := l) (m := m) h.localData (h.obstruction hn ho) (hu.1 s) (hu.1 t) h₁ h₂
  obtain ⟨hx,hy,_⟩ := aux (k := k) (l := l) (m := m) rfl pair
  refine ⟨⟨h₁,_,pair.first.mem h.localData,hx⟩,⟨h₂,_,pair.second.mem h.localData,hy⟩,
    h.count pair.first.1 hx,h.count pair.second.1 hy,?_⟩
  intro j hj
  have hj' : ∃ a b, P = triple A.F j a b := by
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact ⟨_,_,rfl⟩
    · exact ⟨_,_,triple.swap _ _ _ _⟩
    exact ⟨_,_,(triple.last _ _ _ _).trans (triple.swap _ _ _ _)⟩
  obtain ⟨a,b,hp⟩ := hj'
  obtain ⟨_,_,he,dec,dec'⟩ := aux hp pair
  refine ⟨he,fun ha ↦ ?_,fun hb ↦ ?_⟩
  · obtain ⟨d,hd,hz,hd'⟩ := dec ha
    exact ⟨d,SiteSystem.extremeDirection hd,hz,hd'⟩
  obtain ⟨d,hd,hz,hd'⟩ := dec' hb
  exact ⟨d,SiteSystem.extremeDirection hd,hz,hd'⟩

theorem markedTripleGap : MarkedTripleGap := by
  intro A h hn p P hi hp hm hc
  have nt := h.noTwo_iff.mp hn
  have mark := (h.marked_iff _).mp hm
  have cert := h.certified (hi 0) (hi 1) hc
  have ne : (0 : Fin 3) ≠ 1 := by decide
  constructor
  · obtain ⟨r,hr,he,hgap⟩ := gap h.localData nt mark hi hp ne cert
    exact ⟨r,(positionRay_iff h.rows.rounding).mp hr,he,fun u hu ↦ hgap u fun t ↦
      (h.lifts_eq (hi t)) ▸ hu t⟩
  rintro u ⟨c,hg,hs⟩ hu
  have he := gap_selection h.localData nt mark ne cert hg (h.selected hs) (h.selected hu)
  exact ⟨he.hit,he.position⟩

end GroupOptimization.TrimodularIP
