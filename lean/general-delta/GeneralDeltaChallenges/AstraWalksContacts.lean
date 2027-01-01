import GeneralDeltaChallenges.AstraWalksOrbits
import GeneralDeltaChallenges.AstraWalksGrid
import GeneralDeltaChallenges.Segments

/-! # Appendix K. Dense contacts, simultaneous requests, and an anchored fence -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

def size (r b : ℕ) := max 2 (max r b)

def height (r b k w : ℕ) := max 2 (max k (w + 2 * size r b))

def rows (r b k w : ℕ) := 2*k*(height r b k w).factorial + w

def sample (r b k w : ℕ) := (height r b k w) ^ (2 ^ (rows r b k w))

def histories (r b k w : ℕ) :=
  let z := rows r b k w
  let t := sample r b k w
  t*(z+1)*(t*z*3^z)^z

def budget (r b k w n : ℕ) :=
  sample r b k w + rows r b k w + 2*n*histories r b k w + 1

def limit (r b k w n : ℕ) (η : ℝ) :=
  5*n + 4*⌈(budget r b k w n : ℝ)*(8/η)^rows r b k w⌉₊

/-- Any witnesses of H.3 with height at least eight may be used. -/
structure Adequate (r b k w : ℕ) : Prop where
  hr : 2 ≤ r
  hb : 2 ≤ b
  hk : 1 ≤ k
  hw : 1 ≤ w
  large : 8 ≤ height r b k w
  fence : ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V)
      (L : Linkage D k) (C : Linkage D w), OrderedTraversals L C →
      ∃ H : Linkage D k, IsContactHullFamily L C H ∧
        ∃ F : AlternatingFence D (2 * size r b) (size r b),
          F.arcGraph ≤ H.arcGraph ⊔ C.arcGraph ∧
          (∀ x, F.UsesVertex x → H.UsesVertex x ∨ C.UsesVertex x) ∧
          F.cols.starts ⊆ H.starts ∧ F.cols.ends ⊆ H.ends

def Rungs (f : I → Dart V) (A : Finset V) (D : Digraph (State V)) (r b c : ℕ) : Prop :=
  ∃ F : AlternatingFence D (2*r) b,
    (∀ x, F.UsesVertex x → ¬ F.UsesVertex (mate x)) ∧ Anchor f A F.cols c

def refs (Q : Linkage D r) : Digraph (State V) :=
  ⟨fun x y ↦ Q.arcGraph.Adj x y ∨ Q.arcGraph.Adj (mate y) (mate x)⟩

def weight [Fintype V] (H : Digraph (State V)) (P : Linkage D n) : ℤ :=
  ∑ x : State V, if ∃ y, P.arcGraph.Adj x y ∧ ¬ H.Adj x y then 1 else 0

def Lightest [Fintype V] (S : Finset (State V)) (H : Digraph (State V)) (P : Linkage D n) :=
  P.starts ⊆ S ∧ P.ends ⊆ S.image mate ∧ ∀ L : Linkage D n,
    L.starts ⊆ S → L.ends ⊆ S.image mate → weight H P ≤ weight H L

def dense (P : Linkage D n) (Q : Linkage D r) (η : ℝ) :=
  univ.filter fun j ↦ η*n ≤ ((univ.filter fun i ↦
    ¬ Disjoint (used (P.paths i).verts) (used (Q.paths j).verts)).card : ℝ)

def References (f : I → Dart V) (A : Finset V) (Q : Linkage D r) :=
  PhysicalPaths D (fun i ↦ (Q.paths i).verts) ∧ Anchor f A Q 4

def DenseFence : Prop :=
  (∀ r b, 2 ≤ r → 2 ≤ b → ∃ k w, Adequate r b k w) ∧
  ∀ r b k w, Adequate r b k w → ∀ {V I : Type} [Fintype V]
    (f : I → Dart V) A (D : Digraph (State V)), Displays f D →
    ∀ {m n : ℕ} (Q : Linkage D m), References f A Q → ∀ S, Sheet S →
    ∀ (P : Linkage D n), Lightest S (refs Q) P →
    ∀ η, 0 < η → η ≤ 1 → 8*(rows r b k w : ℝ) ≤ η*n →
      limit r b k w n η < (dense P Q η).card → Rungs f A D r b 6

def request (q r b k w : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => q + 2
  | j+2 =>
    let n := max (2*request q r b k w (j+1)) (16*rows r b k w)
    max n (q+2*((j+1)*limit r b k w n (1/2)+1))

def Heads (f : I → Dart V) (A : Finset V) (S : Finset (State V)) :=
  ∃ H : S → DirPath (directed f), Load H 4 ∧
    ∀ x, (H x).start.1 ∈ A ∧ (H x).finish = x.val

def Representatives : Prop :=
  ∀ q r b k w, Adequate r b k w → ∀ {V I : Type} [Fintype V]
    (f : I → Dart V) L A Ω d, Marked f L A Ω d → (lift (Set.range f)).Pack univ q →
    ¬ Rungs f A (directed f) r b 10 →
    ∀ (j : ℕ), 1 ≤ j → ∀ D, Displays f D → ∀ S : Fin j → Finset (State V),
      (∀ i, Sheet (S i) ∧ Joins D (S i) ((S i).image mate) (request q r b k w j) ∧
        Heads f A (S i)) → Samples D S

def quota (q r b k w c : ℕ) := max (2*request q r b k w c) (16*c*rows r b k w)

def required (q r b k w c a : ℕ) :=
  let n := quota q r b k w c
  let t := limit r b k w n (1/(2*c))
  (1 + c + c^2*t) * (2*n + (t+1)*a)

def MarkCycles : Prop :=
  ∀ q r b k w, Adequate r b k w → ∀ {V I : Type} [Fintype V]
    (f : I → Dart V) L A Ω d, Marked f L A Ω d → (lift (Set.range f)).Pack univ q →
    ¬ Rungs f A (directed f) r b 10 →
    ∀ c a, q < c → 1 ≤ a → required q r b k w c a ≤ d →
      ∃ C : Fin (c-q) → GainGraphs.SimpleCycle (Orbits.base f),
        (∀ i, Sheet (C i).verts ∧ a ≤ (sites (C i).verts ∩ A).card) ∧
        Pairwise fun i j ↦ Disjoint (sites (C i).verts) (sites (C j).verts)

def MarkFence : Prop :=
  ∀ q r b ℓ, 2 ≤ r → 2 ≤ b → 1 ≤ ℓ → ∃ d₀ : ℕ, ℓ < d₀ ∧
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) L A Ω d,
      Marked f L A Ω d → d₀ ≤ d → (lift (Set.range f)).Pack univ q →
      Rungs f A (directed f) r b 10 ∧
      ∀ F : AlternatingFence (directed f) (2*r) b, Separate F.cols → Anchor f A F.cols 10 →
        ∀ X : Finset V, X.card ≤ ℓ → (Lost f X (Ω X) F.cols).card ≤ 100*X.card

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
