import GeneralDeltaChallenges.PathTest

/-! # Combining components at a common ground vertex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathTest

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths Polyhedra Subdivision
open scoped Classical

variable {r n m : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {B : Matrix (Fin r) (Fin n) ℤ} {T : TreeEdges r} {P : ColumnPairs r n}

def site (f : Fin r → Fin m) (v : Fin m) : Fin (r+1) :=
  if h : ∃ i, f i = v then (Classical.choose h).succ else 0

def identify (G : Digraph m n) (f : Fin r → Fin m) : Digraph (r+1) n :=
  ⟨site f ∘ G.tail,site f ∘ G.head⟩

def PickRows : Prop :=
  ∀ {m n r : ℕ} (G : Digraph m n) (s : Fin r → Fin n),
    Bijective (fun x : Binary.rowSpace G.incidence ↦ x.val ∘ s) →
    ∃ f : Fin r → Fin m, Injective f ∧
      ((G.incidence.map (Int.castRingHom (ZMod 2))).submatrix f s).det ≠ 0

def Identify : Prop :=
  ∀ {m n r : ℕ} (G : Digraph m n) (f : Fin r → Fin m) (s : Fin r → Fin n),
    Injective f → ((G.incidence.map (Int.castRingHom (ZMod 2))).submatrix f s).det ≠ 0 →
    let P := identify G f
    (P.select s).Tree ∧ Binary.rowSpace P.incidence ≤ Binary.rowSpace G.incidence

def PathBasis : Prop :=
  ∀ {m n r : ℕ} (G : Digraph m n) (s : Fin r → Fin n),
    Bijective (fun x : Binary.rowSpace G.incidence ↦ x.val ∘ s) →
    ∃ P : ColumnPairs r n, (P.select s).Tree ∧
      (pathMatrix (P.select s) P).submatrix id s = 1 ∧
      Binary.rowSpace (pathMatrix (P.select s) P) = Binary.rowSpace G.incidence

end GroupOptimization.GeneralDeltaIP.PathTest
