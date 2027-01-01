import GeneralDeltaIP.AstraTree.Progress
import GeneralDeltaIP.AstraBasics.Narrow
import GeneralDeltaIP.Paper1.Decode

/-! # Reducing both width conventions to bounded optimization -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary GroupConstrainedIP.Certificates TrimodularIP.Program Finset Paper.S1.Local

variable {I : RawBox} {g W C D k : ℕ} {a : LinearReply I.n} {l u : Vec ℤ I.n}
  {Ω : Type*} {E : Env Ω} {U : Ω → RawBox} {F : ∀ i, Range (U i)}

def box (I : RawBox) (l u : Vec ℤ I.n) : Box := ⟨I,l,u⟩

def reply {n : ℕ} (a : LinearReply n) : Option (Vec ℤ n) → Answer n
  | none => .infeasible
  | some x => Cut.answer a x

def Suitable (I : RawBox) (W : ℕ) (a : LinearReply I.n) (l u : Vec ℤ I.n) :=
  Width univ l u W ∧ ∀ y, (box I l u).Solved y → I.Correct (reply a y)

def Prepared (I : RawBox) (W : ℕ) (z : Value) :=
  ∃ (a : LinearReply I.n) (l u : Vec ℤ I.n),
    z = .pair (.idx W) (.pair a.encode (.pair (.integerVector l) (.integerVector u))) ∧
    Suitable I W a l u

theorem finite_ok (ll : I.lower = fun j ↦ some (l j))
    (uu : I.upper = fun j ↦ some (u j)) :
    Suitable I (univ.sup fun j ↦ (u j-l j).toNat) .infeasible l u := by
  have fit (x : Vec ℤ I.n) : (box I l u).Feasible x ↔ I.Feasible x := by
    simp [RawBox.Feasible,Box.Feasible,box,Box.tag,Within,ll,uu,and_assoc]
    rfl
  refine ⟨fun j _ ↦ ?_,?_⟩
  · have t := le_sup (s := univ) (f := fun j ↦ (u j-l j).toNat) (mem_univ j)
    exact Int.toNat_le.mp t
  rintro (_|x) h
  · exact fun x hx ↦ h x ((fit x).mpr hx)
  exact ⟨(fit x).mp h.1,fun y hy ↦ h.2 _ ((fit y).mpr hy)⟩

def lo (I : RawBox) (l : Vec ℤ I.n) : Vec ℤ I.n :=
  fun j ↦ match I.lower j with | some v => max (l j) v | none => l j

def hi (I : RawBox) (u : Vec ℤ I.n) : Vec ℤ I.n :=
  fun j ↦ match I.upper j with | some v => min (u j) v | none => u j

theorem meets (x : Vec ℤ I.n) : (box I (lo I l) (hi I u)).Feasible x ↔
    I.Feasible x ∧ l ≤ x ∧ x ≤ u := by
  have low : lo I l ≤ x ↔ l ≤ x ∧ ∀ j v, I.lower j = some v → v ≤ x j := by
    simp only [Pi.le_def,← forall_and]
    apply forall_congr'
    intro j
    cases e : I.lower j <;> simp [lo,e]
  have high : x ≤ hi I u ↔ x ≤ u ∧ ∀ j v, I.upper j = some v → x j ≤ v := by
    simp only [Pi.le_def,← forall_and]
    apply forall_congr'
    intro j
    cases e : I.upper j <;> simp [hi,e]
  simp only [Box.Feasible,box,Box.tag,RawBox.Feasible,Within]
  tauto

theorem infinite_ok (h : I.Clip (I.radius g C) a l u) :
    Suitable I (2*(I.n+g)*C) a (lo I l) (hi I u) := by
  refine ⟨fun j _ ↦ ?_,?_⟩
  · have e : Module.finrank ℚ I.space ≤ I.n := by
      simpa [Vec] using Submodule.finrank_le I.space
    have t : I.radius g C ≤ (I.n+g)*C := Nat.mul_le_mul_right C (by omega)
    have f := h.1 j
    rw [mul_assoc]
    unfold lo hi
    split <;> split <;> omega
  rintro (_|x) s
  · intro x hx
    obtain ⟨y,hy⟩ := h.2.1.mpr ⟨x,hx⟩
    exact s y ((meets _).mpr hy)
  have hx := (meets _).mp s.1
  have b := h.2.2
  cases a with
  | infeasible => exact (b x hx.1).elim
  | optimal _ =>
    obtain ⟨y,hy,ly,uy⟩ := b ⟨x,hx.1⟩
    exact ⟨hx.1,fun z hz ↦ (hy.2 z hz).trans (s.2 y ((meets _).mpr ⟨hy.1,ly,uy⟩))⟩
  | unbounded _ _ _ => exact b x hx.1

end GroupOptimization.GeneralDeltaIP.Astra.Shore
