import GeneralDeltaChallenges.SignedPairs

/-! # Loopless signed multigraphs, Euler tours, and the balancing extension (L.1–2)

A dart is an edge with an arbitrary choice of reading direction. Its two
end signs are the tail sign and the negative of the head sign. We count
unbalanced cycles via sets of edges admitting no switching (equivalently,
sets containing an unbalanced cycle). This allows parallel edges.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I : Type} (f : I → Dart V)

def Word (X : Finset I) := X.Nonempty ∧ ∑ i ∈ X, (f i).val = 0

def recolor (σ : V → Bool) (x : State V) := x.2 ^^ σ x.1

def Direct (σ : V → Bool) (X : Finset I) := ∀ i ∈ X,
  recolor σ (f i).tail = recolor σ (f i).head

def Negative (X : Finset I) := ¬ ∃ σ, Direct f σ X

def vertices (X : Finset I) := X.biUnion fun i ↦ {(f i).tail.1,(f i).head.1}

def FewWords (a : ℕ) := ∀ {J : Type} [Fintype J] (X : J → Finset I),
  (∀ j, Word f (X j)) → Pairwise (fun j k ↦ Disjoint (X j) (X k)) → Fintype.card J ≤ a

def FewCycles (q : ℕ) := ∀ {J : Type} [Fintype J] (X : J → Finset I),
  (∀ j, Negative f (X j)) →
  Pairwise (fun j k ↦ Disjoint (vertices f (X j)) (vertices f (X k))) → Fintype.card J ≤ q

def crosses (r : V → ℕ) (t : ℕ) (e : Dart V) :=
  ¬ (r e.tail.1 < t ↔ r e.head.1 < t)

def cut [Fintype I] (r : V → ℕ) (t : ℕ) := univ.filter fun i ↦ crosses r t (f i)

def imbalance [Fintype I] (v : V) := ∑ i, (f i).val v

def Balanced [Fintype I] := ∀ v, imbalance f v = 0

def Extension : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (a q b : ℕ),
  FewWords f a → FewCycles f q → (∑ v, (imbalance f v).natAbs) ≤ b →
  ∃ (U E : Type) (_ : Fintype U) (_ : Fintype E) (v : V ↪ U) (e : I ↪ E) (g : E → Dart U),
    Fintype.card U ≤ Fintype.card V + b ∧ Fintype.card E ≤ Fintype.card I + b ∧
    (∀ i, (g (e i)).tail = Prod.map v id (f i).tail ∧
      (g (e i)).head = Prod.map v id (f i).head) ∧
    Balanced g ∧ FewWords g (max 1 (a+b)) ∧ FewCycles g (q+b) ∧
    ∀ r t, (cut f (r ∘ v) t).card ≤ (cut g r t).card

/-- No edge partition at disjoint sets of incident vertices. -/
def Connected (S : Finset I) := ∀ X ⊆ S, X.Nonempty → X ≠ S →
  ¬ Disjoint (vertices f X) (vertices f (S \ X))

structure Tour (S : Finset I) where
  x : ℕ → State V
  edge : ℕ → I
  inj : Set.InjOn edge (Set.Iio S.card)
  covers : (range S.card).image edge = S
  arc : ∀ i < S.card, (f (edge i)).Goes (x i) (x (i+1))
  closed : x S.card = x 0

def Euler : Prop :=
  ∀ {V I : Type} (f : I → Dart V) (a : ℕ) (S : Finset I),
  FewWords f a → Connected f S → Word f S →
  ∃ T : Tour f S, ∀ v, ((range S.card).filter fun i ↦ (T.x i).1 = v).card ≤ 2*a ∧
    (S.filter fun i ↦ (f i).tail.1 = v ∨ (f i).head.1 = v).card ≤ 4*a

end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
