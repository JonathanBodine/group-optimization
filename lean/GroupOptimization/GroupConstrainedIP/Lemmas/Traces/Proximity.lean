import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Basis
import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Centered

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Traces
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine StarRefinement Assembly Signed Circuits
open scoped Classical

variable {n b k : ℕ} {S : SignedTree n b k}

abbrev Full (S : SignedTree n b k) := Joint S Finset.univ (R := ℤ)

theorem fullSubtree (S : SignedTree n b k) : Subtree S Finset.univ := by
  refine ⟨⟨S.tree.root,Finset.mem_univ _⟩,?_⟩
  intro W hw hn
  by_contra! h
  have he (j) : S.tree.parent j ∈ W ↔ S.tree.child j ∈ W :=
    h j (Finset.mem_univ _) (Finset.mem_univ _)
  by_cases hr : S.tree.root ∈ W
  · exact hw.2 (fun u _ ↦ S.tree.connected (· ∈ W) hr he u)
  obtain ⟨u,hu⟩ := hn
  exact S.tree.connected (· ∉ W) hr (fun j ↦ (he j).not) u hu

theorem whole (V : S.Valid) (a) : a ∈ scope S Finset.univ := by
  rcases a with a|⟨j,i⟩
  · obtain ⟨u,hu,_⟩ := V.owns a
    exact ⟨u,Finset.mem_univ _,hu⟩
  exact ⟨_,Finset.mem_univ _,Or.inl rfl⟩

def takeValue {G : Type} [AddCommGroup G] (a : Fin n → G) :
    (Coordinates n k → ℤ) →+ G where
  toFun x := evaluate a (x ∘ Sum.inl)
  map_zero' := by simp [evaluate]
  map_add' x y := by simp [evaluate,add_smul,Finset.sum_add_distrib]

theorem original {x : Coordinates n k → ℤ} (hx : Full S x) : S.Matched (x ∘ Sum.inl) := by
  refine ⟨port x,fun u ↦ ?_⟩
  obtain ⟨y,hy,hpos,hq⟩ := hx u (Finset.mem_univ _)
  exact ⟨y,hy,hpos,fun j hj ↦ funext (hq j hj)⟩

end GroupOptimization.GroupConstrainedIP.Traces
