import GeneralDeltaIP.FlowOrder.Gate

/-! # Forward budgets and remembered exclusions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

def cap (T : Trace d) (a : ℚ) (A : Finset (Fin n)) (i : ℕ) :=
  T.t (tip (T.stream A i)) + a

def cone (T : Trace d) (a : ℚ) (A : Finset (Fin n)) (s : ℕ → Finset ℕ) (i : ℕ) :=
  ball d true (T.x (tip (s i))) (T.cap a A i - T.t (tip (s i)))

def covered (T : Trace d) (k : ℕ) (a : ℚ) (A : Finset (Fin n)) (s : ℕ → Finset ℕ) :=
  A ∩ (active k s).biUnion (T.cone a A s)

def view (T : Trace d) (k : ℕ) (a : ℚ) (A : Finset (Fin n)) (s : ℕ → Finset ℕ)
    (Z : ℕ → Finset (Fin n)) := T.covered k a A s \ (range k).biUnion Z

variable {Z : ℕ → Finset (Fin n)}

structure Frame (T : Trace d) (k : ℕ) (a : ℚ) (A : Finset (Fin n)) (s : ℕ → Finset ℕ)
    (Z : ℕ → Finset (Fin n)) : Prop where
  short : T.Short k a s
  sub : ∀ i < k, s i ⊆ T.stream A i
  live : ∀ i < k, ∀ j ∈ T.stream A i, j ∈ s i ↔ T.x j ∈ T.view k a A s Z
  suffix : T.Suffix A (T.view k a A s Z)
  exp : ∀ i < k, Form d (k+1) (Z i)
  guard : ∀ i ∈ active k s, ∀ v ∈ Z i, d.dist v (T.x (tip (s i))) ≤ a

theorem Frame.form (h : T.Frame k a A s Z) {l} (f : Form d l A) :
    Form d (l+2*k+4) (T.view k a A s Z) := by
  have cov : Form d (0+(active k s).card) ((active k s).biUnion (T.cone a A s)) :=
    Form.join _ _ fun i _ ↦ Form.disk ..
  have excl := Form.join (range k) Z (fun i hi ↦ h.exp i (mem_range.mp hi))
  have := active_size (k := k) (s := s)
  exact ((f.up (l := l+2*k+2)).inter cov.up).diff
    (excl.up (by rw [card_range]; omega))

theorem in_covered (small : T.Small A a)
    (sub : ∀ i < k, s i ⊆ T.stream A i)
    {i j : ℕ} (hi : i < k) (mem : j ∈ s i) : T.x j ∈ T.covered k a A s := by
  have g := sub i hi mem
  have b := small i _ (tip_mem ⟨j,g⟩) j g
  refine mem_inter.mpr ⟨(mem_filter.mp g).2.1,mem_biUnion.mpr ⟨i,
    mem_filter.mpr ⟨mem_range.mpr hi,j,mem⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
  simp only [ite_true,cap]
  linarith [T.cost _ _ (tip_le mem)]

theorem covered_info (sub : ∀ i < k, s i ⊆ T.stream A i)
    {v : Fin n} (mem : v ∈ T.covered k a A s) :
    ∃ i ∈ active k s, d.dist (T.x (tip (s i))) v ≤ a ∧
      d.dist (T.x (tip (s i))) v ≤ T.cap a A i - T.t (tip (s i)) := by
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp (mem_inter.mp mem).2
  have hle := T.mono (tip_le (sub i (mem_range.mp (mem_filter.mp hi).1)
    (tip_mem (mem_filter.mp hi).2)))
  simp [cone,ball,cap] at h
  exact ⟨i,hi,by linarith,h⟩

theorem empty_frame (small : T.Small A a) (pos : 0 < a)
    (mass : (k:ℚ) * (4*a) < 1/16) (tiny : a ≤ 1/16)
    (all : ∀ j, j ≤ T.last → T.block j < k) :
    T.Frame k a A (T.stream A) (fun _ ↦ ∅) := by
  have mem (i j) (h : j ∈ T.stream A i) :
      T.x j ∈ T.view k a A (T.stream A) (fun _ ↦ ∅) := by
    have b := all j (by have := mem_range.mp (mem_filter.mp h).1; omega)
    rw [(mem_filter.mp h).2.2] at b
    exact mem_sdiff.mpr ⟨in_covered small (fun _ _ ↦ Subset.rfl) b h,by simp⟩
  exact ⟨⟨pos,mass,tiny,fun i _ j hj l hl ↦ small i l hl j hj⟩,fun _ _ ↦ Subset.rfl,
    fun i _ j h ↦ iff_of_true h (mem i j h),fun i _ _ j hj _ _ ↦ mem i j hj,
    fun _ _ ↦ Form.none,by simp⟩

end Trace

end GroupOptimization.GeneralDeltaIP.Flow.Orders
