import GeneralDeltaIP.Paper6.OrderInside

/-! # Bisection inside a single coarse time interval -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Orders

open Finset Flow.Orders GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open scoped Classical


variable {n : ℕ} {d : Space n} {A B X Y : Finset (Fin n)} {k l r t C : ℕ}
    {T : Trace d} {a : ℚ}

def Narrow (T : Trace d) (A : Finset (Fin n)) (k : ℕ) (a : ℚ) :=
  ∀ i ∈ T.stream A k, ∀ j ∈ T.stream A k, T.t j - T.t i ≤ a

theorem stream_mono (sub : B ⊆ A) : T.stream B k ⊆ T.stream A k := by
  intro j h
  obtain ⟨l,v,b⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨l,sub v,b⟩

theorem Narrow.sub (h : Narrow T A k a) (s : B ⊆ A) : Narrow T B k a :=
  fun i hi j hj ↦ h i (stream_mono s hi) j (stream_mono s hj)

theorem block_span (T : Trace d) (A : Finset (Fin n)) (k) : Narrow T A k (1/32) := by
  intro i hi j hj
  have lb := Nat.floor_le (show 0 ≤ 32*T.t i by linarith [T.nonneg i])
  have ub := Nat.lt_floor_add_one (32*T.t j)
  have eq : (⌊32*T.t i⌋₊ : ℚ) = ↑⌊32*T.t j⌋₊ :=
    congrArg Nat.cast ((mem_filter.mp hi).2.2.trans (mem_filter.mp hj).2.2.symm)
  linarith

theorem bisect (time : T.t T.last ≤ 3*C) (pos : 0 ≤ a) (span : Narrow T A k a)
    (budget : r+2 ≤ splits C)
    (solve : ∀ X ⊆ A, Narrow T X k (a/2) → Seek T C r X) :
    Seek T C (r+2) A := by
  by_cases ne : (T.stream A k).Nonempty
  · obtain ⟨first,hf,low⟩ := exists_min_image (T.stream A k) T.t ne
    let I := (T.stream A k).filter fun i ↦ T.t i ≤ T.t first + a/2
    have active : I.Nonempty := ⟨first,mem_filter.mpr ⟨hf,by linarith⟩⟩
    let m := I.max' active
    obtain ⟨hm,early⟩ := mem_filter.mp (I.max'_mem active)
    obtain ⟨b,lb,ub,cb⟩ := radius time false (T.x m)
    obtain ⟨f,lf,uf,cf⟩ := radius time true (T.x m)
    let B := ball d false (T.x m) b
    let F := ball d true (T.x m) f
    have before (j) (hj : j ∈ T.stream A k) (le : j ≤ m) : T.x j ∈ B := by
      simp [B,ball]
      exact (T.cost j m le).trans ((block_span T A k j hj m hm).trans lb)
    have after (j) (hj : j ∈ T.stream A k) (le : m ≤ j) : T.x j ∈ F := by
      simp [F,ball]
      exact (T.cost m j le).trans ((block_span T A k m hm j hj).trans lf)
    have suffix : Narrow T (A \ B) k (a/2) := by
      intro i hi j hj
      have iA := stream_mono sdiff_subset hi
      have jA := stream_mono sdiff_subset hj
      have late : T.t first + a/2 < T.t i := by
        by_contra! bad
        have le : i ≤ m := I.le_max' _ (mem_filter.mpr ⟨iA,bad⟩)
        exact (mem_sdiff.mp (mem_filter.mp hi).2.1).2 (before i iA le)
      linarith [span first hf j jA]
    have frontSpan : Narrow T ((A ∩ B) \ F) k (a/2) := by
      intro i hi j hj
      have sub : (A ∩ B) \ F ⊆ A := sdiff_subset.trans inter_subset_left
      have iA := stream_mono sub hi
      have jA := stream_mono sub hj
      have le : j ≤ m := le_of_not_gt fun gt ↦
        (mem_sdiff.mp (mem_filter.mp hj).2.1).2 (after j jA gt.le)
      linarith [low i iA,T.mono le]
    have near : (A ∩ B) ∩ F ⊆ Flow.Orders.near d (T.x m) := by
      intro v hv
      obtain ⟨h,g⟩ := mem_inter.mp hv
      have back := (mem_inter.mp h).2
      simp [B,F,ball,Flow.Orders.near] at back g ⊢
      exact ⟨by simpa using g.trans uf,by simpa using back.trans ub⟩
    exact Seek.split (by omega) (Form.disk ..) cb
      (Seek.split (by omega) (Form.disk ..) cf (Seek.single _ near)
        (solve _ (sdiff_subset.trans inter_subset_left) frontSpan))
      (solve _ sdiff_subset suffix).up
  exact (solve A Subset.rfl (fun i hi ↦ False.elim (ne ⟨i,hi⟩))).up.up

end GroupOptimization.GeneralDeltaIP.Paper.S6.Orders
