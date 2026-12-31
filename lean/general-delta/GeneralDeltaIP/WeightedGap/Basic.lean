import GeneralDeltaChallenges.Bias
import GeneralDeltaIP.OddWalks.Results

/-! # Choosing between colors and extending a stable set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} {G : Graph V} {A B C S U : Finset V}
    {a : V → ℤ} {d g r : ℕ} {μ : V → V → ℚ}

theorem Pack.mono (p : Pack G A r) (sub : B ⊆ A) : Pack G B r :=
  fun D le ↦ p D (fun i ↦ (le i).trans sub)

theorem Girth.mono (h : Girth G U a g) (sub : A ⊆ U) : Girth G A a g :=
  fun x n walk ↦ h x n (walk.mono sub)

theorem shortest (odd : Odd G A) (a : V → ℤ) : ∃ g, Girth G A a g ∧ ∃ x, Walk G A a x x true g := by
  obtain ⟨x,m,walk⟩ := odd
  obtain ⟨n,path⟩ := walk.change a
  have ex : ∃ k, ∃ y, Walk G A a y y true k := ⟨n,x,path⟩
  exact ⟨Nat.find ex,fun x _ h ↦ Nat.find_min' ex ⟨x,h⟩,Nat.find_spec ex⟩

theorem bestOfTwo (w : V → ℚ) (S : Bool → Finset V) :
    ∃ b, total w (S false) + total w (S true) ≤ 2*total w (S b) := by
  rcases le_total (total w (S false)) (total w (S true)) with h|h
  · exact ⟨true,by linarith⟩
  exact ⟨false,by linarith⟩

theorem colored [Fintype V] (noOdd : ¬ Odd G A) (w : V → ℚ) :
    ∃ S ⊆ A, Independent G S ∧ total w A ≤ 2*total w S := by
  obtain ⟨b,proper⟩ := bipartition G A noOdd
  let S := fun d ↦ A.filter (fun x ↦ b x = d)
  obtain ⟨d,best⟩ := bestOfTwo w S
  refine ⟨S d,filter_subset _ _,?_,?_⟩
  · intro x hx y hy e
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    exact proper hx hy e (ex.trans ey.symm)
  apply le_trans _ best
  simp only [total,S,sum_filter,← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ by cases h : b i <;> simp

theorem Independent.combine {T : Finset V} (left : Independent G S)
    (right : Independent G T) (clear : ∀ x ∈ S, ∀ y ∈ T, ¬ G.adj x y) : Independent G (S ∪ T) := by
  intro x hx y hy e
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact left hx hy e
  · exact clear x hx y hy e
  · exact clear y hy x hx (G.sym e)
  exact right hx hy e

end GroupOptimization.GeneralDeltaIP.Stable
