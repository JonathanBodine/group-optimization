import TrimodularIP.Obstruction.Midpoint
import TrimodularIP.Linkage.AdjacentB
import TrimodularIP.Sites.TightSlacks

/-! # On a clear isolated set, every other site is empty for a pair certificate -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

variable [Fintype κ] {q : Index ι κ → ℤ} {p l : ι} {w : ι → ℝ}

theorem Clear.noMulti (hc : Clear D I S) (h : LocalData D F γ I)
    (hex : Excludes D F γ) : NoMulti D I S := by
  intro r hr hs
  by_contra! ht
  obtain ⟨T,hT,hm⟩ := markedTriple h hex hr ht
  exact hc T (hT.trans hs) hm

omit [Fintype κ] in
theorem unit_lo (h : LocalData D F γ I) (hp : UnitForm D F P) (hr : IsLift D I i r) :
    -1 ≤ P (realVec r) := by
  have hv (k) : -1/3 ≤ centered F k (realVec r) ∧ centered F k (realVec r) ≤ 2/3 := by
    rcases centered_lift h hr k with he|he <;> rw [he] <;> norm_num
  rcases hp with ⟨a,rfl⟩|⟨k,l,rfl⟩|⟨k,l,m,rfl⟩
  · exact le_trans (by norm_num) (show 0 ≤ position D a (realVec r) from hr.1.nonneg _)
  · rw [LinearMap.sub_apply]
    linarith [hv k,hv l]
  rw [LinearMap.add_apply,LinearMap.add_apply]
  linarith [hv k,hv l,hv m]

theorem unit_hi (hp : UnitForm D F P) (hy : InQ3 D F y) : P y ≤ 1 := by
  obtain ⟨q,hq,hb,he⟩ := unit_realized hp
  have hh := slack_nn hq hy
  rw [slack,hb,he] at hh
  exact sub_nonneg.mp hh

namespace Isolated
variable (H : Isolated h S)
include H

theorem no_single (hn : NoTwo D I) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    ¬ Single D F I {i,j} := by
  have hs : ({i,j} : Finset ι) ⊆ I :=
    insert_subset (H.subset hi) (singleton_subset_iff.mpr (H.subset hj))
  have hc : ({i,j} : Finset ι).card = 2 := by simp [hne]
  exact fun hh ↦ H.unlinked i hi j hj hne
    (single_hit h hs (small hn (by omega) (fun hm ↦ by have := hm.1;omega)) hh)

theorem empty (hex : Excludes D F γ) (hc : Clear D I S)
    (hi : i ∈ S) (hj : j ∈ S) (hl : l ∈ S)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hp : UnitForm D F P) (hf : Free D I P)
    (ha : Lower D I P i 1) (hb : Lower D I P j 1) : UnitMin D I P l (-1) := by
  obtain ⟨q,hq,hq',hdl⟩ := local_cover h H.subset (hc.noMulti h hex) hi hj
    (H.no_single (no_two h hex) hi hj hij) hp hf ha hb
  have hn (u) (hu : u ∈ S) (hmin : Lower D I P u 1) : normal h q u = 1 := by
    obtain ⟨c,hh⟩ := minimum h (H.subset hu) hf
    obtain ⟨r,hr,he⟩ := hh.2
    apply le_antisymm (abs_le.mp (normal_bound h hq _)).2
    rw [normal_in h q (H.subset hu)]
    exact ((hmin _ (lift_mem h hr)).trans_eq he).trans (hdl ⟨u,H.subset hu⟩ hu c hh)
  have hz := H.omitted hex hi hj hl hij hil hjl hq hq' (hn i hi ha) (hn j hj hb)
  rw [normal_in h q (H.subset hl)] at hz
  obtain ⟨c,hh⟩ := minimum h (H.subset hl) hf
  obtain ⟨r,hr,he⟩ := hh.2
  have hc' : c = -1 := le_antisymm ((hdl ⟨l,H.subset hl⟩ hl c hh).trans_eq hz)
    ((unit_lo h hp hr).trans_eq he)
  exact hc' ▸ hh

end Isolated
end GroupOptimization.TrimodularIP.Obstruction
