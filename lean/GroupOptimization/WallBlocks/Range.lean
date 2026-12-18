module

public import GroupOptimization.WallBlocks.Pick

/-!
# Strict decrease between samples

The only bad exits of a constant-level window are strict jumps out of
that level. Select one of r+1 successive windows avoiding all their
tails. Such a window would supply the desired cycle.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Blocks

open DirectedPaths

variable {V : Type*} [DecidableEq V] [Fintype V] {D : Digraph V}
    {W p r g h u w l : ℕ} {P : Chain D W p} {R : Linkage D r}

def run (r u : ℕ) := (r+1)*(u+4)
def spacing (r u : ℕ) := 1 + space r (run r u)
def clusters (r u h : ℕ) := (2*h-1)*spacing r u + 1

theorem run_ge (r u : ℕ) : u+4 ≤ run r u := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem gap_sep {a b : ℕ} (h : a < b) (r u : ℕ) :
    a*spacing r u + 1 + space r (run r u) ≤ b*spacing r u := by
  rw [Nat.add_assoc]
  exact (Nat.succ_mul a (spacing r u)).symm.trans_le (Nat.mul_le_mul_right _ h)

namespace Timing

variable (T : Timing P R) (N : Normal P) (hp : 0 < p) (hR : Returns P hp R)
    (hr : 3*w ≤ r) (hW : 3*r < W) (hl : 0 < l) (hu : l ≤ u)
    (hn : ¬ Nonempty (VertexCycle (P.graph ⊔ R.arcGraph) w l))

include N hp hR hr hW hl hu hn

theorem strict {i j : Fin p} (fit : i.val+1+space r (run r u) ≤ j.val)
    {b t : ℤ} (hi : ∀ a, T.many i a ↔ b ≤ a) (hj : ∀ a, T.many j a ↔ t ≤ a) :
    t < b ∧ ∃ K : Window p (u+4), i.val < K.start ∧ K.start+(u+4) ≤ j.val ∧
      ∀ v ∈ K.area P, T.d v ∈ Set.Icc t b := by
  have hm := run_ge r u
  obtain ⟨J,h₁,h₂,between⟩ := T.bracket N hW (by omega) fit ((hi b).mpr le_rfl)
    (mt (hj (t-1)).mp (by omega))
  constructor
  · have le : t ≤ b := (hj b).mp
      (T.later hW (show i ≤ j by rw [Fin.le_def]; omega) ((hi b).mpr le_rfl))
    by_contra! ge
    obtain ⟨Y,hy,close⟩ := T.flat (l := l) N hp hR hr (by omega) b
    have hsize : J.start+(r+1)*l ≤ J.start+run r u :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : l ≤ u+4)) _
    obtain ⟨B,hb,hc,hd⟩ := Window.pick P hl (hsize.trans J.ok) Y (Nat.lt_succ_of_le hy)
    have he := hc.trans hsize
    apply hn (close B ⟨by omega,by omega⟩ ?_)
    intro v hv
    obtain ⟨h₃,h₄⟩ := between v (Window.subset hb he hv)
    exact ⟨by omega,hd v hv⟩
  have ok : J.start+(u+4) ≤ J.start+run r u := Nat.add_le_add_left hm _
  let K : Window p (u+4) := ⟨J.start,by omega,ok.trans J.ok⟩
  exact ⟨K,h₁,ok.trans h₂,fun v hv ↦ between v (Window.subset (J := K) (K := J) le_rfl ok hv)⟩

theorem spaced (fit : clusters r u h ≤ p) :
    ∃ K : Fin h → Window p (u+4), (∀ i, (K i).Interior) ∧
      ∀ i j, i < j → (K i).start+(u+4) ≤ (K j).start ∧
        ∀ x ∈ (K i).area P, ∀ y ∈ (K j).area P, T.d y < T.d x := by
  choose μ hμ using T.threshold hW
  let sample (i : Fin (2*h)) : Fin p := ⟨i.val*spacing r u,
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le
      (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt i.isLt))) fit⟩
  let a (i : Fin h) : Fin (2*h) := ⟨2*i.val,by omega⟩
  let b (i : Fin h) : Fin (2*h) := ⟨2*i.val+1,by omega⟩
  have steps {i j} (hij : i < j) := T.strict N hp hR hr hW hl hu hn
    (i := sample i) (j := sample j) (gap_sep hij r u) (hμ _) (hμ _)
  choose K left right values using fun i ↦ (steps (i := a i) (j := b i)
    (Nat.lt_succ_self _)).2
  refine ⟨K,fun i ↦ ⟨Nat.zero_lt_of_lt (left i),(right i).trans_lt (sample (b i)).isLt⟩,?_⟩
  intro i j hij
  have h₁ : b i < a j := show 2*i.val+1 < 2*j.val by omega
  have h₂ : sample (b i) ≤ sample (a j) := Nat.mul_le_mul_right _ h₁.le
  exact ⟨((right i).trans h₂).trans (left j).le,fun x hx y hy ↦
    ((values j y hy).2.trans_lt (steps h₁).1).trans_le (values i x hx).1⟩

end Timing
end GroupOptimization.WallBridge.Blocks
