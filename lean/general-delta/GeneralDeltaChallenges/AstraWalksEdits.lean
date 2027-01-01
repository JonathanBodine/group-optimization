import GeneralDeltaChallenges.AstraWalksBalance

/-! # Cutwidth search and the two deletion guarantees in Proposition 13.7 -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}



open GroupSFM.Machine GroupConstrainedIP Relation

def cover (f : I → Dart V) (S : Finset I) (x y : State V) :=
  ∃ i ∈ S, (f i).Goes x y

def acyclic (f : I → Dart V) (S : Finset I) :=
  ∀ x y, cover f S x y → ¬ ReflTransGen (cover f S) y x

def dropEdges [Fintype I] (f : I → Dart V) (D : Finset V) :=
  univ.filter fun i ↦ (f i).tail.1 ∈ D ∨ (f i).head.1 ∈ D

def DirectedTU : Prop :=
  ∀ {n m : ℕ} (f : Fin m → Dart (Fin n)) (σ : Fin n → Bool) (S : Finset (Fin m)),
    Direct f σ S → (Matrix.of fun v (i : S) ↦ (f i).val v).IsTotallyUnimodular

def vertexLimit (w a q : ℕ) := (1+2*w)*(a+q)

def edgeLimit (w a q : ℕ) := 2*w*vertexLimit w a q

def cBalance (a q b : ℕ) := balanceCost (edgeLimit (omegaBound a q b) a q)

def Job.encodeEdits (J : Job) (r : Fin J.n → ℕ) (D : Finset (Fin J.n)) (σ : Fin J.n → Bool) :=
  Value.pair (.vec J.n fun x ↦ .idx (r x))
    (.pair (.mask D) (.pair (.mask (dropEdges J.graph D)) (.vec J.n fun v ↦ .bit (σ v))))

/-- The time parameter uses the actual optimal width w. No promises
or numerical bounds are supplied to the program. -/
def FastEdits : Prop :=
  ∃ (p : ICode) (d e : ℕ), ∀ J : Job,
    ∃ (w : ℕ) (r : Fin J.n → ℕ) (D : Finset (Fin J.n)) (σ : Fin J.n → Bool),
      Runs p d e ((2+J.n+J.m)^(w+1)) J.src (fun y ↦ y = J.encodeEdits r D σ) ∧
      Width J.graph univ r w ∧ (∀ t k, Width J.graph univ t k → w ≤ k) ∧
      acyclic J.graph (univ \ dropEdges J.graph D) ∧
      Direct J.graph σ (univ \ dropEdges J.graph D) ∧
      ∀ a q b, FewWords J.graph a → FewCycles J.graph q →
        (∑ v, (imbalance J.graph v).natAbs) ≤ b →
        w ≤ omegaBound a q b ∧ D.card ≤ vertexLimit w a q ∧
        (dropEdges J.graph D).card ≤ edgeLimit w a q

def CheapEdits : Prop :=
  ∃ σ : ∀ J : Job, Fin J.n → Bool, BitData Job.src (fun J ↦ J.reply (σ J)) ∧
    ∀ J, Direct J.graph (σ J) (univ \ unsatisfied J.graph (σ J)) ∧
    ∀ a q b, FewWords J.graph a → FewCycles J.graph q →
      (∑ v, (imbalance J.graph v).natAbs) ≤ b →
      (unsatisfied J.graph (σ J)).card ≤ cBalance a q b

def SignedEditing : Prop := DirectedTU ∧ Cutwidth ∧ FastEdits ∧ PolynomialBalance ∧ CheapEdits

end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails

