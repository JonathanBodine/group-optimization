import GeneralDeltaChallenges.FlowEqualityCore
import GeneralDeltaChallenges.Segments

/-! # Anchored fences allowing paired strong components outside the hub

Here the hub covers the self-mate components. Cycles on other sheets
are allowed. All losses are charged to physical site deletions.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset DirectedPaths LinkageWall FenceClosure
open scoped Classical

variable {I V : Type} {D : Digraph (State V)} {r t : ℕ}

def HubPersistent (f : I → Dart V) (R : Finset V) (d : ℕ) : Prop :=
  ∀ X : Finset V, X.card ≤ d → ∃ S, Equality.Hub f (R \ X) S

def HubRobust (f : I → Dart V) (R A : Finset V) (d : ℕ) : Prop :=
  A.card = d ∧ ∀ X : Finset V, X.card < d → ∀ S, Equality.Hub f (R \ X) S →
    (A \ sites S).card ≤ X.card

def HubMarks (f : I → Dart V) (R : Finset V) (d : ℕ) : Prop :=
  ∃ L A, Trail f R L ∧ A ⊆ used L ∧ HubRobust f R A d

def HubMarkIntervals : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V)
    (B : Finset (Finset (State V))) (L : List (State V)) (d : ℕ),
    (∀ T ∈ B, ∃ H ⊆ R, Equality.Hub f H T) → Trail f R L →
    Eludes (touched B L) (2*d*(d+1)) → HubMarks f R d

def HubRobustMarks : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V) (p d : ℕ), 0 < d →
    (lift (Set.range f)).Pack univ p → HubPersistent f R ((p+1)*(2*d*(d+1))) →
      HubMarks f R d

def HubMarkedLinks : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R A : Finset V) (d : ℕ),
    HubPersistent f R d → HubRobust f R A d → Linked f R A

def HubAnchored (f : I → Dart V) (R : Finset V) (b c : ℕ) (Q : Linkage D r) : Prop :=
  ∀ X : Finset V, X.card ≤ b → ∀ T, Equality.Hub f (R \ X) T →
    (univ.filter (fun i ↦ ∃ x ∈ (Q.paths i).verts, x ∉ T)).card ≤ c * X.card

def HubBoard (f : I → Dart V) (R : Finset V) (b c s : ℕ) : Prop :=
  ∃ D ≤ inside f R, OneSheet D ∧
    ∃ F : AlternatingFence D (2*s) s, HubAnchored f R b c F.cols

def HubSparseSheet (f : I → Dart V) (R : Finset V) (b c z K : ℕ) : Prop :=
  ∀ D ≤ inside f R, OneSheet D → ∀ {m r : ℕ} (P : Linkage D m) (Q : Linkage D r),
    1 ≤ m → HubAnchored f R b c Q → RelMinimal P Q.arcGraph → ¬ CommonContacts P Q z (K*m)

def HubLight (f : I → Dart V) (R : Finset V) (b c z : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ D ≤ inside f R, Displays f D → ∀ {r : ℕ} (Q : Linkage D r), Displays f Q.arcGraph →
    HubAnchored f R b c Q → ∀ S n, Sheet S → Joins D S (S.image mate) n →
    ∃ P : Linkage D n, P.starts ⊆ S ∧ P.ends ⊆ S.image mate ∧ (heavy P Q z).card ≤ B n

def HubSheetReduction : Prop :=
  ∀ s, 2 ≤ s → ∃ z K, 0 < z ∧ 0 < K ∧ ∀ {V I : Type} [Fintype V]
    (f : I → Dart V) (R : Finset V) (b c : ℕ),
    ¬ HubBoard f R b (2*c + 10) s → HubSparseSheet f R b c z K

def HubContactReduction : Prop :=
  ∀ z K, 0 < z → ∃ B, ∀ {V I : Type} [Fintype V]
    (f : I → Dart V) (R : Finset V) (b c : ℕ),
    HubSparseSheet f R b c z K → HubLight f R b c (2*z) B

def HubLightReduction : Prop :=
  ∀ s, 2 ≤ s → ∃ z B, 0 < z ∧ ∀ {V I : Type} [Fintype V]
    (f : I → Dart V) (R : Finset V) (b c : ℕ),
    ¬ HubBoard f R b (2*c + 10) s → HubLight f R b c z B

def HubSafePaths (f : I → Dart V) (R : Finset V) (b c : ℕ) (L : Fin r → List (State V)) : Prop :=
  ∀ X : Finset V, X.card ≤ b → ∀ T, Equality.Hub f (R \ X) T →
    (univ.filter (fun i ↦ ∃ x ∈ L i, x ∉ T)).card ≤ c * X.card

def HubPhysicalLight (f : I → Dart V) (R : Finset V) (b c z : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ D ≤ inside f R, Displays f D → ∀ {r : ℕ} (L : Fin r → List (State V)),
    PhysicalPaths D L → HubSafePaths f R b c L → ∀ S n, Sheet S → Joins D S (S.image mate) n →
    ∃ P : Linkage D n, P.starts ⊆ S ∧ P.ends ⊆ S.image mate ∧ (crowded P L z).card ≤ B n

def HubBothReadings : Prop :=
  ∀ {V I : Type} (f : I → Dart V) (R : Finset V) (b c z : ℕ) (B : ℕ → ℕ),
    HubLight f R b (2*c) z B → HubPhysicalLight f R b c (2*z) B

def HubEntry (f : I → Dart V) (R : Finset V) (b c : ℕ) (S : Finset (State V)) : Prop :=
  ∀ X : Finset V, X.card ≤ b → ∀ T, Equality.Hub f (R \ X) T →
    (S.filter (fun v ↦ ¬ ∃ x ∈ T, WalkAvoiding (inside f R) x v (both X))).card ≤ c * X.card

def HubSafeRequest : Prop :=
  ∀ {V I : Type} (f : I → Dart V) (R : Finset V) (b c : ℕ)
    (D : Digraph (State V)), D ≤ inside f R → ∀ S, HubEntry f R b c S →
    ∀ (n : ℕ) (L : Fin n → List (State V)), (∀ i, RegularPath D S (L i)) →
      Pairwise (fun i j ↦ Disjoint (used (L i)) (used (L j))) →
      HubSafePaths f R b (2*c+1) L

def HubOffers (f : I → Dart V) (R : Finset V) (b c r n : ℕ) : Prop :=
  ∀ D ≤ inside f R, Displays f D → ∀ S : Fin r → Finset (State V),
    (∀ i, Sheet (S i) ∧ HubEntry f R b c (S i) ∧ Joins D (S i) ((S i).image mate) n) →
      Samples D S

def HubSimultaneous : Prop :=
  ∀ (p z : ℕ) (B : ℕ → ℕ) (r : ℕ), ∃ n : ℕ, 0 < n ∧
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V) (b c : ℕ),
      (lift (Set.range f)).Pack univ p → HubPhysicalLight f R b (2*c+1) z B →
        HubOffers f R b c r n

structure HubSegments (f : I → Dart V) (R A : Finset V) (b n : ℕ)
    (L : Fin t → List (State V)) (S : Fin t → Finset (State V)) : Prop where
  paths : PhysicalPaths (inside f R) L
  safe : HubSafePaths f R b 3 L
  sheet : Sheet (forward L)
  onPath : ∀ i, S i ⊆ (L i).toFinset
  marks : ∀ i, sites (S i) ⊆ A
  size : ∀ i, n ≤ (S i).card

def HubMarkedSegments : Prop :=
  ∀ {I V : Type} (f : I → Dart V) (R A : Finset V) (b n d t : ℕ),
    0 < n → b < d → t*n ≤ d → HubRobust f R A d →
      ∀ M, Trail f R M → A ⊆ used M →
      ∃ (L : Fin t → List (State V)) (S : Fin t → Finset (State V)), HubSegments f R A b n L S

def HubTrimRequest : Prop :=
  ∀ {I V : Type} (f : I → Dart V) (R : Finset V) (b n : ℕ)
    (W H : Finset (State V)), Sheet W → H ⊆ W →
    ∀ P : Linkage (inside f R) n, P.starts ⊆ H → P.ends ⊆ H.image mate →
    HubAnchored f R b 4 P →
    (∀ i, ∀ x ∈ (P.paths i).verts, x ∈ W → x ∈ H) →
    (∀ i, ∀ x ∈ (P.paths i).verts, mate x ∈ W → mate x ∈ H) →
      ∃ T ⊆ H, HubEntry f R b 8 T ∧ Joins (exterior (inside f R) W) T (T.image mate) n

def HubForcedBoard : Prop :=
  ∀ p b s, 2 ≤ s → ∃ d, b < d ∧ ∀ {V I : Type} [Fintype V] (f : I → Dart V)
    (R : Finset V), (lift (Set.range f)).Pack univ p → ∀ L A, Trail f R L → A ⊆ used L →
      Linked f R A → HubRobust f R A d → HubBoard f R b 78 s

def HubFence : Prop :=
  ∀ p b s : ℕ, 2 ≤ s → ∃ d, ∀ {V I : Type} [Fintype V] (f : I → Dart V)
    (R : Finset V), (lift (Set.range f)).Pack univ p →
      HubPersistent f R d → HubBoard f R b 78 s

end GroupOptimization.GeneralDeltaIP.Flow
