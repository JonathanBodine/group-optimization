module

public import GroupOptimization.WallBlocks.Clean

/-!
# A clean interval in every sufficiently long gap

The first and last two clusters of the chosen run are left as buffers.
All remaining vertices have times in the interval between the input
cutoffs of the two sample clusters.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Blocks

open DirectedPaths Finset

variable {V : Type*} [DecidableEq V] {D : Digraph V}
    {W p r l m c a : ℕ} {P : Chain D W p} {R : Linkage D r}

namespace Window

theorem separate (P : Chain D W p) {J : Window p l} {K : Window p m}
    (h : J.start+l ≤ K.start) : Disjoint (J.area P) (K.area P) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨i,hi⟩ ⟨j,hj⟩
  have ht : J.start+i.val = K.start+j.val := congrArg Fin.val (same P hi hj)
  omega

theorem pick (P : Chain D W p) (hl : 0 < l) (hsize : a+c*l ≤ p)
    (X : Finset V) (hx : X.card < c) :
    ∃ J : Window p l, a ≤ J.start ∧ J.start+l ≤ a+c*l ∧
      ∀ v ∈ J.area P, v ∉ X := by
  have fit (i : Fin c) : a+i.val*l+l ≤ a+c*l :=
    (Nat.add_assoc ..).trans_le (Nat.add_le_add_left
      ((Nat.succ_mul i.val l).symm.trans_le (Nat.mul_le_mul_right _ i.isLt)) _)
  let B (i : Fin c) : Window p l := ⟨a+i.val*l,hl,(fit i).trans hsize⟩
  have earlier {i j : Fin c} (h : i < j) : Disjoint ((B i).area P) ((B j).area P) := by
    apply separate
    change a+i.val*l+l ≤ a+j.val*l
    rw [Nat.add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have diff : Pairwise fun i j ↦ Disjoint ((B i).area P) ((B j).area P) := by
    intro i j h
    rcases h.lt_or_gt with ht|ht
    · exact earlier ht
    exact (earlier ht).symm
  obtain ⟨i,_,hh⟩ := survive (fun i ↦ (B i).area P) diff
    (Y := univ) (X := X) (by simpa)
  exact ⟨B i,Nat.le_add_right ..,fit i,hh⟩

theorem subset {J : Window p l} {K : Window p m}
    (h : K.start ≤ J.start) (g : J.start+l ≤ K.start+m) :
    J.area P ⊆ K.area P := by
  rintro v ⟨i,hi⟩
  apply (K.mem hi).mpr
  change K.start ≤ J.start+i.val ∧ J.start+i.val < K.start+m
  omega

end Window

def space (r m : ℕ) := (2*r+1)*(m+4)

namespace Timing

variable [Fintype V] (T : Timing P R) (N : Normal P)

include N in
theorem bracket (hw : 3*r < W) (hm : 0 < m) {i j : Fin p}
    (gap : i.val+1+space r m ≤ j.val) {b t : ℤ}
    (hi : T.many i b) (hj : ¬ T.many j (t-1)) :
    ∃ K : Window p m, i.val < K.start ∧ K.start+m ≤ j.val ∧
      ∀ v ∈ K.area P, T.d v ∈ Set.Icc t b := by
  obtain ⟨J,h₁,h₂,free⟩ := Window.pick (a := i.val+1) (c := 2*r+1) (l := m+4) P
    (by omega) (gap.trans j.isLt.le) (T.X b ∪ T.X (t-1))
    ((card_union_le ..).trans_lt (by have := (T.cut b).1; have := (T.cut (t-1)).1; omega))
  have fit : J.start+(m+4) ≤ j.val := h₂.trans gap
  let K : Window p m := ⟨J.start+2,hm,by omega⟩
  refine ⟨K,show i.val < J.start+2 by omega,show J.start+2+m ≤ j.val by omega,?_⟩
  have clean {k : Fin p} (hk : J.start ≤ k.val ∧ k.val < J.start+(m+4)) :
      T.Clean k b ∧ T.Clean k (t-1) :=
    ⟨fun _ hv hm ↦ free _ ((J.mem hv).mpr hk) (mem_union_left _ hm),
      fun _ hv hm ↦ free _ ((J.mem hv).mpr hk) (mem_union_right _ hm)⟩
  rintro v ⟨a,ha⟩
  let ahead : Fin p := ⟨J.start+3+a.val,by omega⟩
  let far : Fin p := ⟨J.start+4+a.val,by omega⟩
  let behind : Fin p := ⟨J.start+1+a.val,by omega⟩
  have hc := clean (k := K.idx a) (by simp only [Window.idx,K]; omega)
  have up := T.upper N hw (clean (k := behind) (by dsimp [behind]; omega)).1 hc.1
    (by dsimp [behind,Window.idx,K]; omega)
    (show i ≤ behind by rw [Fin.le_def]; dsimp [behind]; omega) hi v ha
  have low := T.lower N hw hc.2 (clean (k := ahead) (by dsimp [ahead]; omega)).2
    (by dsimp [ahead,Window.idx,K]; omega)
    (clean (k := far) (by dsimp [far]; omega)).2 (by dsimp [ahead,far]; omega)
    (show far ≤ j by rw [Fin.le_def]; dsimp [far]; omega) hj v ha
  exact ⟨by omega,up⟩

end Timing
end GroupOptimization.WallBridge.Blocks
