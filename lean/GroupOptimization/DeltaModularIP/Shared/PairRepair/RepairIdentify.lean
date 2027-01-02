import GroupOptimization.DeltaModularIP.Shared.Relations.GroupChoice
import GroupOptimization.DeltaModularIP.Shared.Wing.Cost

/-! # Free lists and detecting lists of binary coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def zeroOn (A : Set I) (x : Bits I) := ∀ i ∈ A, x i = 0

def sees (U : Space I) (A : Set I) := ∀ x ∈ U, zeroOn A x → x = 0

def onto (U : Space I) (A : Set I) :=
  ∀ y : Bits I, ∃ x ∈ U, ∀ i ∈ A, x i = y i

def chart (U : Space I) (A : Set I) := sees U A ∧ onto U A

def size (O : Set I) (x : Bits I) := (support x ∩ O).ncard

def Large (U : Space I) (O : Set I) (m : ℕ) :=
  ∀ x ∈ U, x ≠ 0 → m < size O x

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Three disjoint output lists on a section -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def lists (U : Space I) (O : Set I) (B : Fin 3 → Set I) :=
  Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ ∀ i, B i ⊆ O ∧ sees U (B i)

def Three (U : Space I) (O : Set I) := ∃ B, lists U O B

def Limit (U : Space I) (O : Set I) (n : ℕ) :=
  ∀ L, Section U L → Three L O → finrank (ZMod 2) L ≤ n

def rankAt (U : Space I) (O : Set I) (m : ℕ) (s : ℕ) :=
  ∃ L, Section U L ∧ Three L O ∧ Large L O m ∧ finrank (ZMod 2) L = s

def RankLimit (U : Space I) (O : Set I) (m s : ℕ) :=
  rankAt U O m s ∧ ∀ r, rankAt U O m r → r ≤ s

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Disjoint detecting lists and lower bounds on support -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Function Module Relations

theorem threeCharts_of_basis (pick : (
    open Finset Matrix Binary Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {I : Type} [Fintype I] (U : Space I) (A : Set I), sees U A →
      ∃ C ⊆ A, chart U C ∧ C.ncard = finrank (ZMod 2) U)) :
    open Finset Matrix Binary Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I), Three U O →
      ∃ B : Fin 3 → Set I, lists U O B ∧ (∀ i, chart U (B i)) ∧
        (⋃ i, B i).ncard ≤ 3 * finrank (ZMod 2) U := by
  rintro I _ U O ⟨B, apart, good⟩
  choose C sub basis card using fun i ↦ pick U (B i) (good i).2
  refine ⟨C, ⟨fun i j ne ↦ (apart ne).mono (sub i) (sub j),
    fun i ↦ ⟨(sub i).trans (good i).1, (basis i).1⟩⟩, basis, ?_⟩
  have cover : (⋃ i, C i) ⊆ (C 0 ∪ C 1) ∪ C 2 := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    fin_cases i
    · exact .inl (.inl hi)
    · exact .inl (.inr hi)
    · exact .inr hi
  have h := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
  have h' := Set.ncard_union_le (C 0) (C 1)
  rw [card] at h
  rw [card, card] at h'
  omega

theorem wideThree_of_basis (pick : (
    open Finset Matrix Binary Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {I : Type} [Fintype I] (U : Space I) (A : Set I), sees U A →
      ∃ C ⊆ A, chart U C ∧ C.ncard = finrank (ZMod 2) U)) :
    open Finset Matrix Binary Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {I : Type} [Fintype I] (U : Space I) (O A : Set I),
      Large U O (A.ncard + 2 * finrank (ZMod 2) U) → Three U (O \ A) := by
  intro I _ U O A large
  let r := finrank (ZMod 2) U
  have detect (B : Set I) (small : B.ncard ≤ A.ncard + 2*r) : sees U (O \ B) := by
    intro x hx zero
    by_contra live
    have sub : support x ∩ O ⊆ B := by
      rintro i ⟨hi, ho⟩
      by_contra out
      exact hi (zero i ⟨ho, out⟩)
    exact (large x hx live).not_ge ((Set.ncard_le_ncard sub).trans small)
  obtain ⟨B, b, hb, cb⟩ := pick U _ (detect A (by omega))
  obtain ⟨C, c, hc, cc⟩ := pick U _ (detect (A ∪ B) (by
    have := Set.ncard_union_le A B
    unfold r
    omega))
  have hd := detect (A ∪ B ∪ C) (by
    have := Set.ncard_union_le A B
    have := Set.ncard_union_le (A ∪ B) C
    unfold r
    omega)
  have bc : Disjoint B C := Set.disjoint_left.mpr fun _ x y ↦ (c y).2 (.inr x)
  have bd : Disjoint B (O \ (A ∪ B ∪ C)) :=
    Set.disjoint_left.mpr fun _ x y ↦ y.2 (.inl (.inr x))
  have cd : Disjoint C (O \ (A ∪ B ∪ C)) := Set.disjoint_left.mpr fun _ x y ↦ y.2 (.inr x)
  refine ⟨![B,C,O \ (A ∪ B ∪ C)], ?_, ?_⟩
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact bc
      | exact bc.symm
      | exact bd
      | exact bd.symm
      | exact cd
      | exact cd.symm
  intro i
  fin_cases i
  · exact ⟨b, hb.1⟩
  · exact ⟨fun _ h ↦ ⟨(c h).1, fun a ↦ (c h).2 (.inl a)⟩, hc.1⟩
  exact ⟨fun _ h ↦ ⟨h.1, fun a ↦ h.2 (.inl (.inl a))⟩, hd⟩

theorem threeLarge :
    open Finset Matrix Binary Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I), Three U O → Large U O 2 := by
  rintro I _ U O ⟨B, apart, good⟩ x hx live
  have hit (i : Fin 3) : ∃ j ∈ B i, x j ≠ 0 := by
    by_contra! zero
    exact live ((good i).2 x hx zero)
  choose f mem nz using hit
  have inj : Injective f := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (apart ne) (mem i) (eq.symm ▸ mem j)
  have sub : Set.range f ⊆ support x ∩ O := by
    rintro _ ⟨i, rfl⟩
    exact ⟨nz i, (good i).1 (mem i)⟩
  have le := Set.ncard_le_ncard sub
  rw [Set.ncard_range_of_injective inj, Nat.card_fin] at le
  exact le

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Minimal use of pins on a specified shore -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def fixed (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I) :=
  H ⊆ K ∧ Disjoint D K ∧ Three (center (center U H) D) O ∧
    finrank (ZMod 2) (center (center U H) D) = u

def release (W : Space I) (D : Set I) (d : I) (x : Bits I) :=
  x ∈ W ∧ ∀ i ∈ D, x i = if i = d then 1 else 0

structure FewPins (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I) : Prop where
  valid : fixed U O K u H D
  best : ∀ H' D', fixed U O K u H' D' → D.ncard ≤ D'.ncard

def agrees (Y : Space I) (B : Set I) (x : Bits I) :=
  ∃ y ∈ Y, ∀ i ∈ B, x i = y i

def Exceptional (Y : Space I) (O : Set I) (B : Fin 3 → Set I) (x : Bits I) :=
  ¬ agrees Y (O \ ⋃ i, B i) x

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Counting and clearing exceptional pins -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def excSet (W : Space I) (D O : Set I) (B : Fin 3 → Set I) :=
  { d | d ∈ D ∧ ∃ x, release W D d x ∧ Exceptional (center W D) O B x }

def markRank (u : ℕ) := 3*u + 2^(3*u) + u

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Pair blocks and the one-dimensional extension -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def flag (A : Set I) : Bits I := A.indicator (fun _ ↦ 1)

def exterior (P : J → Set I) := (⋃ j, P j)ᶜ

def constantOn (P : J → Set I) (x : Bits I) :=
  ∀ j, ∀ a ∈ P j, ∀ b ∈ P j, x a = x b

structure Layout (O : Set I) (P : J → Set I) : Prop where
  apart : Pairwise (fun i j ↦ Disjoint (P i) (P j))
  pair : ∀ i, (P i ∩ O).ncard = 2

structure Blocks (U : Space I) (O : Set I) (P : J → Set I) : Prop extends Layout O P where
  missing : ∀ i, flag (P i) ∉ U
  doubles : ∀ i j, flag (P i) + flag (P j) ∈ U
  rigid : ∀ x ∈ center U (exterior P), constantOn P x

structure OpenBlocks (V : Space I) (O : Set I) (P : J → Set I) : Prop extends Layout O P where
  singles : ∀ i, flag (P i) ∈ V
  rigid : ∀ x ∈ center V (exterior P), constantOn P x

def singlePin (P D : Set I) := ∃ d ∈ D, d ∈ P ∧ ∀ e ∈ D, e ∈ P → e = d

def usable (P D B : Set I) := Disjoint P B ∧ singlePin P D

def budget (u : ℕ) := 3*u + 2^u + 2^(3*u)

def blockNeed (n : ℕ) := budget (n+1) + 2

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Two disjoint column bases and a common prediction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def rows (f : J → Bits I) (R : Set J) := Submodule.span (ZMod 2) (f '' R)

def Square (f : J → Bits I) (R : Set J) (A : Set I) :=
  chart (rows f R) A ∧ finrank (ZMod 2) (rows f R) = R.ncard

structure Twin (f : J → Bits I) (T : Set J) (C : Set I) (R : Set J) (A B : Set I) : Prop where
  sub : R ⊆ T
  left : A ⊆ C
  right : B ⊆ C
  apart : Disjoint A B
  first : Square f R A
  second : Square f R B

def predicts (C D : Set I) (x y : Bits I) :=
  (∀ i ∈ D, x i = y i) ∧ size C (x-y) ≤ 1

def manyEqual (f : J → Bits I) (T : Set J) (A : Set I) :=
  ∀ i ∈ T, ∀ j ∈ T, ∀ e ∈ A, f i e = f j e

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Reading a section in identity coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def IdentityRows (U : Space I) (D : Set I) (f : I → Bits I) :=
  chart U D ∧ ∀ i ∈ D, release U D i (f i)

def col (f : I → Bits I) (i : I) : Bits I := fun j ↦ f j i

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Short lifts of elementary words on a projection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def Atom (U : Space I) (K : Set I) (x : Bits I) :=
  x ∈ U ∧ ¬ zeroOn K x ∧
    ∀ y ∈ U, ¬ zeroOn K y → support y ∩ K ⊆ support x ∩ K → ∀ i ∈ K, y i = x i

def Frame (U : Space I) (K B : Set I) :=
  B ⊆ K ∧ onto U B ∧ center U B = center U K

def Lift (U : Space I) (K : Set I) (V : Space I) :=
  V ≤ U ∧ sees V K ∧ ∀ x ∈ U, agrees V K x

def ShortReps (U : Space I) (O K : Set I) (m : ℕ) :=
  ∀ x, Atom U K x → ∃ y ∈ U, (∀ i ∈ K, x i = y i) ∧ size O y ≤ m

def ShortFrame (V : Space I) (O K : Set I) (m : ℕ) (B : Set I) :=
  B ⊆ K ∧ chart V B ∧ ∀ i ∈ B, ∀ x, release V B i x → size O x ≤ m

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Doubled marked coordinates and sparse physical readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def parityCut (f : I → Bits I) (S : Set I) (p : I) := center (rows f S) {p}

structure Doubled (f : I → Bits I) (O D S : Set I) (p : I) (g : I → I) : Prop where
  sub : S ⊆ D
  marked : D ⊆ O
  common : p ∈ O
  one : ∀ i ∈ S, f i p = 1
  other : ∀ i ∈ S, g i ∈ O \ D
  inj : Set.InjOn g S
  copy : ∀ x ∈ parityCut f S p, ∀ i ∈ S, x (g i) = x i
  rest : ∀ x ∈ parityCut f S p, zeroOn (O \ (S ∪ g '' S)) x

def sparse (f : I → Bits I) (O T : Set I) :=
  ∀ e ∈ Oᶜ, ∃ c : ZMod 2, {i ∈ T | f i e ≠ c}.ncard ≤ 1

def cleanBound (n : ℕ) :=
  n + 2^(2*n+1) * (2*(n+1) + 2^(n+1)*blockNeed n)

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Thresholds for removing a long elementary word -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def cutoff (n : ℕ) : ℕ → ℕ
  | 0 => 4*n+4
  | k+1 => cutoff n k * (2^markRank n + 4) + 2*n

def longBound (n : ℕ) := cutoff n n

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # From the two rank reductions to a uniform relation repair -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def output (E M : Type) : Set (E ⊕ M) := Set.range Sum.inr

def finishCost (n : ℕ) := 3 * (longBound n * 2^cleanBound n)

def repairCost (n : ℕ) := n + (Finset.range (n+1)).sup finishCost

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Bounding the rank of a witness by comparison of output spaces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def closePairs (U : Space M) (k : ℕ) :=
  ∃ W, Generated W ∧ distance U W ≤ k

def pinned (T : Relations.Rel E M) (k : ℕ) :=
  ∀ D, closePairs (attainable T D) k

def repair [Fintype M] (T : Relations.Rel E M) (k : ℕ) :=
  ∃ R, EvenMarks R ∧ PairGen R ∧ distance T R ≤ k

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Repairs inferred from the output tables of a display -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def physical (E M : Type) : Set (E ⊕ M) := Set.range Sum.inl

def tableCost (T : Relations.Rel E M) (k : ℕ) :=
  ∀ B ⊆ physical E M, chart T B →
    ∃ F : Space M, finrank (ZMod 2) F ≤ k ∧
      ∀ i ∈ B, ∀ x, release T B i x → ∃ e ∈ F, wt (marks E M x - e) ≤ 2

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Three predictions and the cost of editing a table -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def Triple (f : J → Bits I) (R : Set J) (O : Set I) :=
  Three (rows f R) O ∧ finrank (ZMod 2) (rows f R) = R.ncard

def editRows (f : J → Bits I) (D : Set J) (k : ℕ) :=
  ∃ F : Space I, finrank (ZMod 2) F ≤ k ∧
    ∀ j ∈ D, ∃ e ∈ F, wt (f j - e) ≤ 2

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Removing the ambiguity of attainable marks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def nullMarks (T : Relations.Rel E M) := attainable T Set.univ

def domain (T : Relations.Rel E M) := T.map (phys E M)

def Collapse (W : Space M) (h : Bits M →ₗ[ZMod 2] Bits M) :=
  LinearMap.ker h = W ∧ ∀ x, wt (h x) ≤ wt x

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Extracting a pair display and controlling its linear map -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def vanishing (T : Relations.Rel E M) :=
  (T ⊓ LinearMap.ker (marks E M)).map (phys E M)

def display (U : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) : Relations.Rel E M :=
  U.comap (phys E M) ⊓ LinearMap.ker (marks E M - f.comp (phys E M))

def DisplayRepair [Fintype M] (U : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (k : ℕ) :=
  ∃ (V : Space E) (g : Bits E →ₗ[ZMod 2] Bits M), Pair.Mapping V g ∧
    distance (display U f) (display V g) ≤ 2*k ∧ distance U V ≤ k ∧
    distance (U ⊓ LinearMap.ker f) (V ⊓ LinearMap.ker g) ≤ k ∧
    finrank (ZMod 2) (LinearMap.range (f-g)) ≤ k

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Matching attainable readings across two shores -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def matchEq (E M : Type) :=
  (marks E M).comp (LinearMap.fst (ZMod 2) (Bits (E ⊕ M)) (Bits (E ⊕ M))) -
    (marks E M).comp (LinearMap.snd (ZMod 2) (Bits (E ⊕ M)) (Bits (E ⊕ M)))

def matchOut (E M : Type) :=
  (phys E M).comp (LinearMap.fst (ZMod 2) (Bits (E ⊕ M)) (Bits (E ⊕ M))) +
    (phys E M).comp (LinearMap.snd (ZMod 2) (Bits (E ⊕ M)) (Bits (E ⊕ M)))

def matching (T R : Relations.Rel E M) :=
  (T.prod R ⊓ LinearMap.ker (matchEq E M)).map (matchOut E M)

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Matching vertex coefficients on an interface -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def coeff [Fintype E] [Fintype M] (T : Relations.Rel E M) (S : Set E) :=
  center (dual T) (Sum.inl '' Sᶜ)

def translation (T : Relations.Rel E M) :=
  Sum.elim (0 : Bits E) (1 : Bits M) ∈ T

def freeInput (T : Relations.Rel E M) := T.map (marks E M) = ⊤

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Pair generation detected by multiplication of potential readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def multiplicative (W : Space I) :=
  ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W

def edgeRead (a b : E → J) (p : M → J) (S : Set E) :
    Bits J →ₗ[ZMod 2] Bits (E ⊕ M) :=
  LinearMap.pi (Sum.elim (fun e ↦ if e ∈ S then
    (LinearMap.proj (a e) : Bits J →ₗ[ZMod 2] ZMod 2) + LinearMap.proj (b e) else 0)
    (fun i ↦ LinearMap.proj (p i)))

def edgeSide (a b : E → J) (p : M → J) (S : Set E) :=
  LinearMap.range (edgeRead a b p S)

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # A pair join from vertex or gap repairs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def boundaryMap (E : Type) (d : Bits M →ₗ[ZMod 2] Bits J) :
    Bits (E ⊕ M) →ₗ[ZMod 2] Bits (E ⊕ J) :=
  LinearMap.pi (Sum.elim (fun i ↦ LinearMap.proj (.inl i))
    (fun j ↦ (LinearMap.proj j).comp (d.comp (marks E M))))

def gaps (T : Relations.Rel E M) (d : Bits M →ₗ[ZMod 2] Bits J) :=
  T.map (boundaryMap E d)

def constantsOnly (d : Bits M →ₗ[ZMod 2] Bits J) :=
  ∀ x, d x = 0 → ∃ c : ZMod 2, ∀ i, x i = c

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Coordinate lists on binary sections -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

theorem mem_cut : x ∈ center U A ↔ x ∈ U ∧ zeroOn A x := Wing.mem_center_iff

theorem cut_le (U : Space I) (A : Set I) : center U A ≤ U := inf_le_left

theorem cut_empty (U : Space I) : center U ∅ = U := by
  ext z
  simp [mem_cut,zeroOn]

theorem cut_all (U : Space I) : center U Set.univ = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  exact (show z = 0 from funext fun i ↦ (mem_cut.mp hz).2 i trivial)

theorem cut_union (U : Space I) (A B : Set I) :
    center U (A ∪ B) = center (center U A) B := by
  ext z
  simp only [mem_cut,zeroOn,Set.mem_union]
  grind

theorem cut_sub (u : U ≤ V) (s : A ⊆ B) : center U B ≤ center V A := by
  intro z hz
  obtain ⟨hu,pin⟩ := mem_cut.mp hz
  exact mem_cut.mpr ⟨u hu,fun i hi ↦ pin i (s hi)⟩

theorem section_le (s : Section U V) : V ≤ U := by
  obtain ⟨A,rfl⟩ := s
  exact cut_le _ _

theorem section_cut (s : Section U V) (A : Set I) : Section U (center V A) := by
  obtain ⟨B,rfl⟩ := s
  exact ⟨B ∪ A,(cut_union ..).symm⟩

theorem sees.restrict (h : sees U A) (le : V ≤ U) : sees V A :=
  fun x hx ↦ h x (le hx)

theorem sees.more (h : sees U A) (sub : A ⊆ B) : sees U B :=
  fun x hx z ↦ h x hx (fun i hi ↦ z i (sub hi))

theorem sees.agree (h : sees U A) (hx : x ∈ U) (hy : y ∈ U)
    (eq : ∀ i ∈ A, x i = y i) : x = y :=
  sub_eq_zero.mp (h _ (U.sub_mem hx hy) (fun i hi ↦ sub_eq_zero.mpr (eq i hi)))

theorem Three.restrict (h : Three U O) (le : V ≤ U) : Three V O := by
  obtain ⟨B,dis,info⟩ := h
  exact ⟨B,dis,fun i ↦ ⟨(info i).1,(info i).2.restrict le⟩⟩

theorem Three.more (h : Three U O) (sub : O ⊆ P) : Three U P := by
  obtain ⟨B,dis,info⟩ := h
  exact ⟨B,dis,fun i ↦ ⟨(info i).1.trans sub,(info i).2⟩⟩

theorem Large.lower (h : Large U O m) (le : n ≤ m) : Large U O n :=
  fun x hx nx ↦ le.trans_lt (h x hx nx)

theorem sees_of_bot (A : Set I) : sees ⊥ A := fun _ h _ ↦ h

theorem three_bot (O : Set I) : Three ⊥ O :=
  ⟨fun _ ↦ ∅,fun _ _ _ ↦ Set.disjoint_empty _,fun _ ↦ ⟨Set.empty_subset _,sees_of_bot _⟩⟩

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Unit readings of a binary chart -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Finset
open scoped Classical

theorem onUnits :
    open Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {I : Type} [Fintype I] (U : Space I) (A : Set I),
      onto U A ↔ ∀ i ∈ A, ∃ x ∈ U, ∀ j ∈ A, x j = if j = i then 1 else 0 := by
  intro I _ U A
  constructor
  · intro onto i _
    exact onto (fun j ↦ if j = i then 1 else 0)
  intro units y
  choose x mem read using fun i : A ↦ units i.val i.property
  refine ⟨∑ i : A, y i.val • x i,U.sum_mem (fun i _ ↦ U.smul_mem _ (mem i)),?_⟩
  intro j hj
  unfold Bits at x
  erw [Finset.sum_apply,sum_eq_single_of_mem (⟨j,hj⟩ : A) (mem_univ _)]
  · simp [read _ j hj]
  intro i _ ne
  have diff : j ≠ i.val := fun eq ↦ ne (Subtype.ext eq.symm)
  simp [read i j hj,diff]

theorem unitElementary :
    open Matrix Module Binary Function Cap Saturation in
    open Block in
    ∀ {I : Type} [Fintype I] (U : Space I) (A : Set I), chart U A →
      ∀ i ∈ A, ∀ x ∈ U, (∀ j ∈ A, x j = if j = i then 1 else 0) → Pair.Elementary U x := by
  intro I _ U A basis i hi x hx unit
  have one : x i = 1 := by simp [unit i hi]
  refine ⟨hx,fun eq ↦ one_ne_zero (one.symm.trans (congrFun eq i)),?_⟩
  intro y hy nz sub
  have off (j) (hj : j ∈ A) (ne : j ≠ i) : y j = 0 :=
    by_contra fun n ↦ sub (show j ∈ Function.support y from n) ((unit j hj).trans (ite_eq_right ne))
  have hit : y i ≠ 0 := by
    intro zero
    apply nz
    apply basis.1 y hy
    intro j hj
    by_cases eq : j = i
    · rwa [eq]
    exact off j hj eq
  have same : x - y = 0 := by
    apply basis.1 _ (U.sub_mem hx hy)
    intro j hj
    apply sub_eq_zero.mpr
    by_cases eq : j = i
    · rw [eq,one]
      exact ((by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hit).symm
    rw [unit j hj,ite_eq_right eq,off j hj eq]
  rw [sub_eq_zero.mp same]

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Transporting short representatives across a basis exchange -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

variable {i j : I}

theorem bit_one {a : ZMod 2} (h : a ≠ 0) : a = 1 :=
  (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ h

theorem size_le [Fintype I] (h : support x ∩ O ⊆ A) : size O x ≤ A.ncard :=
  Set.ncard_le_ncard h

theorem size_sub [Fintype I] (O : Set I) (x y : Bits I) :
    size O (x - y) ≤ size O x + size O y := by
  refine (size_le ?_).trans (Set.ncard_union_le (support x ∩ O) (support y ∩ O))
  rintro a ⟨live,ha⟩
  by_cases hit : x a = 0
  · exact .inr ⟨fun h ↦ live (by simp [hit,h]),ha⟩
  exact .inl ⟨hit,ha⟩

theorem Lift.atom (l : Lift U K V) (h : Atom V K x) : Atom U K x := by
  refine ⟨l.1 h.1,h.2.1,?_⟩
  intro y hy nz sub
  obtain ⟨z,hz,eq⟩ := l.2.2 y hy
  have nz' : ¬zeroOn K z := fun a ↦ nz (fun i hi ↦ (eq i hi).trans (a i hi))
  have sub' : support z ∩ K ⊆ support x ∩ K :=
    fun a ha ↦ sub ⟨fun e ↦ ha.1 ((eq a ha.2).symm.trans e),ha.2⟩
  exact fun i hi ↦ (eq i hi).trans (h.2.2 z hz nz' sub' i hi)

theorem frame_of_chart (sub : B ⊆ K) (c : chart V B) : Frame V K B := by
  refine ⟨sub,c.2,le_antisymm ?_ (cut_sub le_rfl sub)⟩
  intro x hx
  obtain ⟨hv,hz⟩ := mem_cut.mp hx
  rw [c.1 _ hv hz]
  exact Submodule.zero_mem _

theorem short_of_twice [Fintype I] (s : ShortReps U O K m) (h : Large (center U K) O (3*m))
    (hx : Atom U K x) (small : size O x ≤ 2*m) : size O x ≤ m := by
  obtain ⟨y,hy,eq,le⟩ := s x hx
  have pin : x - y ∈ center U K := mem_cut.mpr
    ⟨U.sub_mem hx.1 hy,fun i hi ↦ sub_eq_zero.mpr (eq i hi)⟩
  have same : x - y = 0 := by
    by_contra ne
    have := size_sub O x y
    have := h _ pin ne
    omega
  rw [sub_eq_zero.mp same]
  exact le

theorem shortFrame_swap [Fintype I] (swap : (
    ∀ {I : Type} [Fintype I] (V : Space I) (B : Set I), chart V B →
      ∀ i ∈ B, ∀ x, release V B i x → ∀ j ∉ B, x j ≠ 0 →
      chart V (insert j (B \ {i})) ∧ ∀ k ∈ insert j (B \ {i}), ∀ y,
        release V (insert j (B \ {i})) k y →
        y = x ∨ release V B k y ∨ release V B k (y + x))) (fr : (
    ∀ {I : Type} [Fintype I] (U : Space I) (K B : Set I), Frame U K B →
      ∀ i ∈ B, ∀ x, release U B i x → Atom U K x))
    (s : ShortReps U O K m) (h : Large (center U K) O (3*m))
    (l : Lift U K V) (base : ShortFrame V O K m B)
    (hi : i ∈ B) (rx : release V B i x) (hj : j ∈ K) (nj : j ∉ B) (hit : x j ≠ 0) :
    ShortFrame V O K m (insert j (B \ {i})) := by
  obtain ⟨ch,swapunit⟩ := swap V B base.2.1 i hi x rx j nj hit
  have sub := Set.insert_subset hj (Set.sdiff_subset.trans base.1 : B \ {i} ⊆ K)
  refine ⟨sub,ch,?_⟩
  intro k hk y ry
  have small := base.2.2 i hi x rx
  apply short_of_twice s h (l.atom (fr _ _ _ (frame_of_chart sub ch) k hk y ry))
  rcases Set.mem_insert_iff.mp hk with eq | hk'
  · subst k
    have new : release V (insert j (B \ {i})) j x := by
      refine ⟨rx.1,?_⟩
      rintro a (rfl | ha)
      · simp [bit_one hit]
      have diff : a ≠ j := fun e ↦ nj (e ▸ ha.1)
      rw [rx.2 a ha.1,ite_eq_right (show a ≠ i from ha.2),ite_eq_right diff]
    have eq := ch.1.agree ry.1 new.1 (fun a ha ↦ (ry.2 a ha).trans (new.2 a ha).symm)
    rw [eq]
    omega
  rcases swapunit k hk y ry with rfl | old | both
  · omega
  · have := base.2.2 k hk'.1 y old
    omega
  have := base.2.2 k hk'.1 _ both
  have bound := size_sub O (y+x) x
  rw [add_sub_cancel_right] at bound
  omega

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Identifying the blocks of a sparse parity section -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Function
open scoped Classical

variable {I : Type} [Fintype I] {U V : Space I} {O D T : Set I} {f : I → Bits I}

private theorem third (large : 3 ≤ T.ncard) (i j : I) :
    ∃ k ∈ T, i ≠ k ∧ j ≠ k := by
  by_contra! bad
  have sub : T ⊆ {i,j} := by
    intro k hk
    by_cases eq : i = k
    · exact Or.inl eq.symm
    exact Or.inr (bad k hk eq).symm
  have bound := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_singleton] at bound
  omega

/-- A physical reading with at most one deviation from a constant is either
zero on the parity section or agrees with its exceptional coordinate. -/
private theorem readSparse (pr : (
    open Finset Matrix Module Binary Cap Saturation in
    ∀ {I : Type} [Fintype I] (f : I → Bits I) (S : Set I) (p : I),
      (∀ i ∈ S, f i p = 1) →
      ∀ e a, ∀ c : ZMod 2, (∀ i ∈ S, f i e = f i a + c) →
      ∀ x ∈ parityCut f S p, x e = x a)) (ident : IdentityRows V D f)
    (sub : T ⊆ D) (p : I) (one : ∀ i ∈ T, f i p = 1) (thin : sparse f O T)
    (e : I) (he : e ∉ O) (x : Bits I) (hx : x ∈ parityCut f T p) (nz : x e ≠ 0) :
    ∃ i : T, ∀ y ∈ parityCut f T p, y e = y i.val := by
  obtain ⟨c, small⟩ := thin e he
  by_cases all : ∀ i ∈ T, f i e = c
  · have same := pr f T p one e p (c - 1)
      (fun i hi ↦ by rw [all i hi, one i hi]; abel) x hx
    exact (nz (same.trans ((mem_cut.mp hx).2 p rfl))).elim
  push Not at all
  obtain ⟨i, hi, diff⟩ := all
  refine ⟨⟨i,hi⟩, pr f T p one e i c ?_⟩
  intro j hj
  rw [(ident.2 j (sub hj)).2 i (sub hi)]
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact (by decide : ∀ a b : ZMod 2, a ≠ b → a = 1 + b) _ _ diff
  rw [ite_eq_right eq, zero_add]
  exact by_contra fun ne ↦ eq (Set.ncard_le_one_iff_subsingleton.mp small ⟨hi,diff⟩ ⟨hj,ne⟩)

theorem identifyBlocks_of_rows (sec : (
    open Finset Matrix Module Binary Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (D : Set I) (f : I → Bits I),
      IdentityRows U D f → ∀ R ⊆ D, rows f R = center U (D \ R) ∧ Square f R R)) (pr : (
    open Finset Matrix Module Binary Cap Saturation in
    ∀ {I : Type} [Fintype I] (f : I → Bits I) (S : Set I) (p : I),
      (∀ i ∈ S, f i p = 1) →
      ∀ e a, ∀ c : ZMod 2, (∀ i ∈ S, f i e = f i a + c) →
      ∀ x ∈ parityCut f S p, x e = x a)) :
    open Finset Matrix Module Binary Cap Saturation in
    ∀ {I : Type} [Fintype I] (U V : Space I) (O D S T : Set I) (f : I → Bits I)
      (p : I) (g : I → I), Section U V → IdentityRows V D f → Doubled f O D S p g →
      T ⊆ S → 3 ≤ T.ncard → sparse f O T → Large V O 3 →
      ∃ P : T → Set I, Blocks U O P := by
  intro I _ U V O D S T f p g sectionV ident dbl sub large thin clean
  let W := parityCut f T p
  let P (i : T) := {e | ∀ x ∈ W, x e = x i.val}
  have td := sub.trans dbl.sub
  have rowEq := (sec V D f ident T td).1
  have within : W ≤ V := (cut_le _ _).trans (rowEq.le.trans (cut_le _ _))
  have sectionW : Section U W := by
    unfold W parityCut
    rw [rowEq]
    exact section_cut (section_cut sectionV _) _
  have smaller : W ≤ parityCut f S p :=
    cut_sub (Submodule.span_mono (Set.image_mono sub)) le_rfl
  have unit (i : T) (j : I) (hj : j ∈ T) :
      f i.val j = if j = i.val then 1 else 0 :=
    (ident.2 i.val (td i.property)).2 j (td hj)
  have pairWord (i j : T) : f i.val + f j.val ∈ W := by
    have row (k : T) : f k.val ∈ rows f T := Submodule.subset_span ⟨_,k.property,rfl⟩
    refine mem_cut.mpr ⟨(rows f T).add_mem (row i) (row j), ?_⟩
    rintro _ rfl
    rw [Pi.add_apply, dbl.one _ (sub i.property), dbl.one _ (sub j.property)]
    decide
  have test (i j : T) : ∃ x ∈ W, x i.val = 1 ∧ (i ≠ j → x j.val = 0) := by
    obtain ⟨k, hk, ik, jk⟩ := third large i.val j.val
    let t : T := ⟨k,hk⟩
    refine ⟨_, pairWord i t, ?_, ?_⟩
    · rw [Pi.add_apply, unit i _ i.property, unit t _ i.property]
      simp [t, ik]
    intro ne
    have ji : j.val ≠ i.val := fun h ↦ ne (Subtype.ext h.symm)
    rw [Pi.add_apply, unit i _ j.property, unit t _ j.property]
    simp [t, ji, jk]
  have apart : Pairwise (fun i j ↦ Disjoint (P i) (P j)) := by
    intro i j ne
    obtain ⟨x, hx, one, zero⟩ := test i j
    refine Set.disjoint_left.mpr fun e hi hj ↦ ?_
    exact one_ne_zero (one.symm.trans (((hi x hx).symm.trans (hj x hx)).trans (zero ne)))
  have self (i : T) : i.val ∈ P i := fun _ _ ↦ rfl
  have copy (i : T) : g i.val ∈ P i := fun x hx ↦ dbl.copy _ (smaller hx) _ (sub i.property)
  have marked (e : I) (he : e ∈ O) (x : Bits I) (hx : x ∈ W) (nz : x e ≠ 0) :
      ∃ i : T, e = i.val ∨ e = g i.val := by
    have hit : e ∈ S ∪ g '' S := by_contra fun off ↦ nz (dbl.rest _ (smaller hx) e ⟨he, off⟩)
    have keep (k : I) (hk : k ∈ S) (live : x k ≠ 0) : k ∈ T := by
      have mem := (mem_cut.mp hx).1
      rw [rowEq] at mem
      exact by_contra fun off ↦ live ((mem_cut.mp mem).2 k ⟨dbl.sub hk, off⟩)
    rcases hit with es | ⟨k, hk, rfl⟩
    · exact ⟨⟨e, keep e es nz⟩, .inl rfl⟩
    rw [dbl.copy x (smaller hx) k hk] at nz
    exact ⟨⟨k, keep k hk nz⟩, .inr rfl⟩
  have pairs (i : T) : (P i ∩ O).ncard = 2 := by
    have eq : P i ∩ O = {i.val, g i.val} := by
      ext e
      constructor
      · rintro ⟨ei, eo⟩
        obtain ⟨x,hx,one,_⟩ := test i i
        obtain ⟨j, h⟩ := marked e eo x hx (by rw [ei x hx, one]; exact one_ne_zero)
        have ej : e ∈ P j := h.elim (fun eq ↦ eq.symm ▸ self j) (fun eq ↦ eq.symm ▸ copy j)
        have same : i = j := by_contra fun ne ↦ Set.disjoint_left.mp (apart ne) ei ej
        subst j
        exact h
      rintro (rfl | h)
      · exact ⟨self i, dbl.marked (td i.property)⟩
      change e = g i.val at h
      subst e
      exact ⟨copy i, (dbl.other _ (sub i.property)).1⟩
    rw [eq]
    exact Set.ncard_pair fun h ↦ (dbl.other _ (sub i.property)).2 (h ▸ td i.property)
  have supported : center U (exterior P) ≤ W := by
    obtain ⟨K, eq⟩ := sectionW
    have out : K ⊆ exterior P := by
      intro e he mem
      obtain ⟨i, ei⟩ := Set.mem_iUnion.mp mem
      obtain ⟨x, hx, one, _⟩ := test i i
      have zero := (mem_cut.mp (eq ▸ hx : x ∈ center U K)).2 e he
      exact one_ne_zero (one.symm.trans ((ei x hx).symm.trans zero))
    exact (cut_sub le_rfl out).trans eq.ge
  refine ⟨P, ⟨apart, pairs⟩, ?_, ?_, ?_⟩
  · intro i mem
    have pin : zeroOn (exterior P) (flag (P i)) := fun e he ↦
      Set.indicator_of_notMem (fun h ↦ he (Set.mem_iUnion.mpr ⟨i,h⟩)) _
    have nz : flag (P i) ≠ 0 := fun eq ↦ by
      have h := congrFun eq i.val
      simp [flag, self i] at h
    have big := clean _ (within (supported (mem_cut.mpr ⟨mem,pin⟩))) nz
    have incl : support (flag (P i)) ∩ O ⊆ P i ∩ O := by
      rintro e ⟨live, eo⟩
      exact ⟨by_contra fun off ↦ live (Set.indicator_of_notMem off _), eo⟩
    exact (by decide : ¬ 3 < 2) (big.trans_le ((Set.ncard_le_ncard incl).trans_eq (pairs i)))
  · intro i j
    have eq : flag (P i) + flag (P j) = f i.val + f j.val := by
      funext e
      by_cases active : ∃ k, e ∈ P k
      · obtain ⟨k, hk⟩ := active
        have bit (s : T) : flag (P s) e = f s.val k.val := by
          rw [unit s _ k.property]
          by_cases same : k = s
          · subst s
            simp [flag, hk]
          have ne : k.val ≠ s.val := fun h ↦ same (Subtype.ext h)
          simp [flag, Set.disjoint_left.mp (apart same) hk, ne]
        exact (congrArg₂ (· + ·) (bit i) (bit j)).trans (hk _ (pairWord i j)).symm
      push Not at active
      have zero : (f i.val + f j.val) e = 0 := by
        by_contra nz
        by_cases eo : e ∈ O
        · obtain ⟨k, rfl | rfl⟩ := marked e eo _ (pairWord i j) nz
          · exact active k (self k)
          exact active k (copy k)
        obtain ⟨k, live⟩ := readSparse pr ident td p (fun s hs ↦ dbl.one _ (sub hs))
          thin e eo _ (pairWord i j) nz
        exact active k live
      rw [zero]
      simp [flag, active]
    rw [eq]
    exact section_le sectionW (pairWord i j)
  intro x hx i a ha b hb
  exact (ha x (supported hx)).trans (hb x (supported hx)).symm

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Reading row combinations on a square of columns -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block
open scoped Classical

theorem columnTest :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (f : I → Bits I) (R A : Set I),
      Square (col f) R A → sees (rows f A) R := by
  intro I _ f R A square x hx zero
  have image : f '' A = Set.range (fun j : A ↦ f j.val) := by
    ext y
    exact ⟨fun ⟨j,hj,eq⟩ ↦ ⟨⟨j,hj⟩,eq⟩,fun ⟨j,eq⟩ ↦ ⟨j,j.property,eq⟩⟩
  rw [rows,image,Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c,hc⟩ := hx
  -- The coefficients define a functional on columns supported on A.
  let L : Bits I →ₗ[ZMod 2] ZMod 2 :=
    ∑ j : A, c j • (LinearMap.proj j.val : Bits I →ₗ[ZMod 2] ZMod 2)
  have eval (z) : L z = ∑ j : A, c j * z j.val := by
    simp [L,LinearMap.sum_apply]
  have value (i) : x i = L (col f i) := by
    rw [eval,← hc]
    erw [Finset.sum_apply]
    rfl
  have vanish : rows (col f) R ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact LinearMap.mem_ker.mpr ((value i).symm.trans (zero i hi))
  funext i
  obtain ⟨y,hy,eq⟩ := square.1.2 (col f i)
  rw [value,eval]
  have h := LinearMap.mem_ker.mp (vanish hy)
  rw [eval] at h
  exact (Finset.sum_congr rfl fun j _ ↦ congrArg (c j * ·) (eq j j.property).symm).trans h

theorem rowsApart_of_sections (sec : (
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (D : Set I) (f : I → Bits I),
      IdentityRows U D f → ∀ R ⊆ D, rows f R = center U (D \ R) ∧ Square f R R)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (D : Set I) (f : I → Bits I),
      IdentityRows U D f → ∀ A ⊆ D, ∀ B ⊆ D, Disjoint A B →
      ∀ R, Square (col f) R A → sees (center (rows f (A ∪ B)) R) B := by
  intro I _ U D f idRows A ha B hb _ R square x hx zero
  obtain ⟨mem,off⟩ := mem_cut.mp hx
  rw [(sec U D f idRows _ (Set.union_subset ha hb)).1] at mem
  obtain ⟨hu,pins⟩ := mem_cut.mp mem
  apply columnTest f R A square x _ off
  rw [(sec U D f idRows A ha).1]
  refine mem_cut.mpr ⟨hu,fun i hi ↦ ?_⟩
  by_cases hit : i ∈ B
  · exact zero i hit
  exact pins i ⟨hi.1,fun h ↦ h.elim hi.2 hit⟩

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Clearing the nonexceptional pins and counting binary patterns -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Function
open scoped Classical

/-- Each active pin has a unit release that can be matched on the output
coordinates outside the three charts. Subtract it before clearing the rest. -/
theorem clearPins :
    open Finset Matrix Module Binary Cap Saturation in
    ∀ {I : Type} [Fintype I] (W : Space I) (D O : Set I) (B : Fin 3 → Set I),
      onto W D → ∀ x ∈ W, zeroOn (excSet W D O B) x →
      agrees (center W D) (O \ ⋃ i, B i) x := by
  intro I _ W D O B free x hx zero
  induction count : (D ∩ support x).ncard using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases done : zeroOn D x
    · exact ⟨x, mem_cut.mpr ⟨hx, done⟩, fun _ _ ↦ rfl⟩
    unfold zeroOn at done
    push Not at done
    obtain ⟨d, hd, nz⟩ := done
    obtain ⟨z, hz, unit⟩ := (onUnits W D).mp free d hd
    have good : d ∉ excSet W D O B := fun bad ↦ nz (zero d bad)
    have matchZ : agrees (center W D) (O \ ⋃ i, B i) z :=
      by_contra fun bad ↦ good ⟨hd, z, ⟨hz, unit⟩, bad⟩
    have next : zeroOn (excSet W D O B) (x - z) := by
      intro i hi
      have ne : i ≠ d := fun eq ↦ good (eq ▸ hi)
      exact sub_eq_zero.mpr ((zero i hi).trans ((unit i hi.1).trans (ite_eq_right ne)).symm)
    have strict : D ∩ support (x - z) ⊂ D ∩ support x := by
      have one := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ nz
      have off : d ∉ support (x - z) := fun hit ↦ hit (sub_eq_zero.mpr (by simp [one, unit d hd]))
      refine ⟨?_, fun sub ↦ off (sub ⟨hd, nz⟩).2⟩
      rintro i ⟨hi, hit⟩
      have ne : i ≠ d := fun eq ↦ off (eq ▸ hit)
      exact ⟨hi, fun miss ↦ hit (sub_eq_zero.mpr (miss.trans ((unit i hi).trans
        (ite_eq_right ne)).symm))⟩
    obtain ⟨y, hy, agree⟩ := ih _ ((Set.ncard_lt_ncard strict).trans_eq count)
      (x - z) (W.sub_mem hx hz) next rfl
    obtain ⟨t, ht, same⟩ := matchZ
    refine ⟨y + t, (center W D).add_mem hy ht, fun i hi ↦ ?_⟩
    change x i = y i + t i
    rw [← same i hi, ← agree i hi]
    exact (sub_add_cancel _ _).symm

theorem countPatterns :
    open Finset Matrix Module Binary Cap Saturation in
    ∀ {I J : Type} [Fintype I] [Fintype J] (A : Set I) (L : Set J) (x : J → Bits I),
      (∀ i ∈ L, ∀ j ∈ L, (∀ a ∈ A, x i a = x j a) → i = j) → L.ncard ≤ 2^A.ncard := by
  intro I J _ _ A L x unique
  let f : L → A → ZMod 2 := fun i a ↦ x i a
  have inj : Injective f := by
    intro i j eq
    exact Subtype.ext (unique i i.property j j.property (fun a ha ↦ congrFun eq ⟨a, ha⟩))
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fun, ZMod.card] at bound
  simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using bound

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Errors of the first prediction on a clean section -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

variable {f : I → Bits I} [Fintype I]

theorem error_union (idn : IdentityRows U D f) (large : Large U O 3) (sub : S ⊆ D)
    (same : manyEqual f S A) {i j} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    (y : Bits I) :
    2 ≤ ((support (f i - y) ∩ ((O \ D) \ A)) ∪
        (support (f j - y) ∩ ((O \ D) \ A))).ncard := by
  let F (k) := support (f k - y) ∩ ((O \ D) \ A)
  have a := idn.2 i (sub hi)
  have b := idn.2 j (sub hj)
  have nz : f i - f j ≠ 0 := by
    intro eq
    have clash := congrFun (sub_eq_zero.mp eq) i
    simp [a.2 i (sub hi),b.2 i (sub hi),ne] at clash
  have l := large _ (U.sub_mem a.1 b.1) nz
  have incl : support (f i - f j) ∩ O ⊆ ({i,j} : Set I) ∪ (F i ∪ F j) := by
    rintro e ⟨hit,ho⟩
    by_cases d : e ∈ D
    · left
      by_contra h
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at h
      apply hit
      simp [a.2 e d,b.2 e d,h.1,h.2]
    right
    have off : e ∉ A := fun m ↦ hit (sub_eq_zero.mpr (same i hi j hj e m))
    by_cases c : f i e = y e
    · exact .inr ⟨sub_ne_zero.mpr (fun eq ↦ hit (sub_eq_zero.mpr (c.trans eq.symm))),⟨ho,d⟩,off⟩
    exact .inl ⟨sub_ne_zero.mpr c,⟨ho,d⟩,off⟩
  have h := (size_le incl).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_pair ne] at h
  change 2 ≤ (F i ∪ F j).ncard
  omega

theorem error_distinct (idn : IdentityRows U D f) (large : Large U O 3)
    (sub : S ⊆ D) (same : manyEqual f S A) (many : 1 < S.ncard)
    (small : ∀ i ∈ S, size ((O \ D) \ A) (f i - y) ≤ 1) :
    ∃ g : I → I, Set.InjOn g S ∧ ∀ i ∈ S, support (f i - y) ∩ ((O \ D) \ A) = {g i} := by
  obtain ⟨i0,_⟩ := Set.nonempty_of_ncard_ne_zero (show S.ncard ≠ 0 by omega)
  let _ : Nonempty I := ⟨i0⟩
  let F (k) := support (f k - y) ∩ ((O \ D) \ A)
  have eq (i) (hi : i ∈ S) : ∃ e, F i = {e} := by
    obtain ⟨j,hj,ne⟩ : ∃ j ∈ S, i ≠ j := by
      by_contra! h
      have inc : S ⊆ {i} := fun j hj ↦ (h j hj).symm
      have := Set.ncard_le_ncard inc
      rw [Set.ncard_singleton] at this
      omega
    apply Set.ncard_eq_one.mp
    have count := (error_union idn large sub same hi hj ne y).trans (Set.ncard_union_le _ _)
    exact le_antisymm (small i hi) (by
      change 2 ≤ (F i).ncard + (F j).ncard at count
      have : (F j).ncard ≤ 1 := small j hj
      omega)
  choose! g v using eq
  refine ⟨g,?_,v⟩
  intro i hi j hj sameg
  by_contra ne
  have count : 2 ≤ (F i ∪ F j).ncard := error_union idn large sub same hi hj ne y
  rw [v i hi,v j hj,sameg,Set.union_self,Set.ncard_singleton] at count
  omega

theorem common_hit (idn : IdentityRows U D f) (large : Large U O 3)
    (sub : S ⊆ D) (same : manyEqual f S A) (many : 1 < S.ncard)
    (small : ∀ i ∈ S, size ((O \ D) \ A) (f i - y) ≤ 1)
    (zero : ∀ i ∈ S, (∀ e ∈ A, f i e = 0) → y = 0) :
    ∃ p ∈ A, ∀ i ∈ S, f i p = 1 := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show S.ncard ≠ 0 by omega)
  have a := idn.2 i (sub hi)
  have nz : f i ≠ 0 := by
    intro eq
    have clash := a.2 i (sub hi)
    simp [eq] at clash
  obtain ⟨p,hp,hit⟩ : ∃ p ∈ A, f i p ≠ 0 := by
    by_contra! hz
    have h := small i hi
    rw [zero i hi hz,sub_zero] at h
    have inc : support (f i) ∩ O ⊆ {i} ∪ (support (f i) ∩ ((O \ D) \ A)) := by
      rintro e ⟨he,ho⟩
      by_cases d : e ∈ D
      · exact .inl (by_contra fun ne ↦ he ((a.2 e d).trans (ite_eq_right (show e ≠ i from ne))))
      exact .inr ⟨he,⟨ho,d⟩,fun ha ↦ he (hz e ha)⟩
    have count := (size_le inc).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_singleton] at count
    have := large _ a.1 nz
    unfold size at *
    omega
  exact ⟨p,hp,fun j hj ↦ (same j hj i hi p hp).trans (bit_one hit)⟩

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Maximum section rank and comparison of releases -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Module
open scoped Classical

theorem maximumExists :
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I) (m : ℕ), ∃ s, RankLimit U O m s := by
  intro I _ U O m
  let ranks := (Finset.range (finrank (ZMod 2) U + 1)).filter (rankAt U O m)
  have mem (s) : s ∈ ranks ↔ rankAt U O m s := by
    refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨?_, h⟩⟩
    obtain ⟨L, sub, _, _, rfl⟩ := h
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_mono (section_le sub)))
  have ne : ranks.Nonempty := by
    refine ⟨_, (mem _).mpr ⟨⊥, ⟨Set.univ, (cut_all U).symm⟩, three_bot O, ?_, rfl⟩⟩
    exact fun _ hx nz ↦ (nz hx).elim
  obtain ⟨s, hs, best⟩ := ranks.exists_max_image id ne
  exact ⟨s, (mem s).mp hs, fun r hr ↦ best r ((mem r).mpr hr)⟩

theorem increase :
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U V : Space I) (O : Set I) (n a : ℕ),
      U ≤ V → finrank (ZMod 2) V ≤ finrank (ZMod 2) U + a → Limit U O n → Limit V O (n+a) := by
  intro I _ U V O n a le bound limit L sectionL three
  have inter : Section U (U ⊓ L) := by
    obtain ⟨S, rfl⟩ := sectionL
    refine ⟨S, ?_⟩
    ext x
    rw [Submodule.mem_inf, mem_cut, mem_cut]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, le h.1, h.2⟩⟩
  have low := limit _ inter (three.restrict inf_le_right)
  have high := Submodule.finrank_mono (sup_le le (section_le sectionL))
  have rank := Submodule.finrank_sup_add_finrank_inf_eq U L
  omega

theorem compareReleases_of_votes (v : (
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → let W := center U H
      let Y := center W D
      ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
      ∀ d ∈ D, ∀ x, release W D d x → Exceptional Y O B x →
      ∀ e ∈ K, ∃ i j, i ≠ j ∧ agrees Y (insert e (B i)) x ∧ agrees Y (insert e (B j)) x)) :
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
      FewPins U O K u H D → let W := center U H
      let Y := center W D
      ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
      ∀ d ∈ D, ∀ x, release W D d x → Exceptional Y O B x →
      ∀ f ∈ D, ∀ z, release W D f z → Exceptional Y O B z →
      (∀ i ∈ ⋃ j, B j, x i = z i) → ∀ e ∈ K, x e = z e := by
  intro I _ U O K u H D few W Y B valid charts d hd x rx ex f hf z rz ez same e he
  obtain ⟨i, j, ij, xi, xj⟩ := v U O K u H D few B valid charts d hd x rx ex e he
  obtain ⟨k, l, kl, zk, zl⟩ := v U O K u H D few B valid charts f hf z rz ez e he
  have compare (s : Fin 3) (xs : agrees Y (insert e (B s)) x)
      (zs : agrees Y (insert e (B s)) z) : x e = z e := by
    obtain ⟨a, ha, xa⟩ := xs
    obtain ⟨b, hb, zb⟩ := zs
    have eq : a = b := (valid.2 s).2.agree ha hb fun t ht ↦
      (xa t (.inr ht)).symm.trans ((same t (Set.mem_iUnion.mpr ⟨s, ht⟩)).trans (zb t (.inr ht)))
    rw [xa e (Set.mem_insert _ _), zb e (Set.mem_insert _ _), eq]
  have overlap : i = k ∨ i = l ∨ j = k ∨ j = l := by omega
  rcases overlap with rfl | rfl | rfl | rfl
  · exact compare _ xi zk
  · exact compare _ xi zl
  · exact compare _ xj zk
  exact compare _ xj zl

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Active output coordinates on short projected words -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Binary Function Finset
open scoped Classical

/-- Group the live coordinates by the output word witnessing activity.
Each nonempty fiber lies in the support of one short word. -/
theorem smallActive :
    open Matrix Module Cap Saturation in
    ∀ {I : Type} [Fintype I] (W : Space I) (O : Set I) (m r : ℕ),
      finrank (ZMod 2) (project W O) ≤ r →
      (∀ i ∈ live W ∩ O, ∃ x ∈ W, x i ≠ 0 ∧ size O x ≤ m) →
      (live W ∩ O).ncard ≤ m * 2^r := by
  intro I _ W O m r rank short
  let A := live W ∩ O
  let P := project W O
  choose x mem hit bound using fun i : A ↦ short i i.property
  let f : A → P := fun i ↦ ⟨_, mem_project.mpr ⟨x i, mem i, rfl⟩⟩
  have card : Fintype.card P ≤ 2^r := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact Nat.pow_le_pow_right (by decide) rank
  have small (p : P) : Fintype.card {i : A // f i = p} ≤ m := by
    cases isEmpty_or_nonempty {i : A // f i = p} with
    | inl => simp
    | inr h =>
      obtain ⟨i, rfl⟩ := h.some
      let S := support (x i) ∩ O
      have incl (j : {j : A // f j = f i}) : j.val.val ∈ S := by
        have eq : x j.val j.val = x i j.val :=
          congrArg (fun t : P ↦ t.val ⟨j.val, j.val.property.2⟩) j.property
        exact ⟨fun miss ↦ hit j.val (eq.trans miss), j.val.property.2⟩
      let g : {j : A // f j = f i} → S := fun j ↦ ⟨_, incl j⟩
      have inj : Injective g := fun _ _ eq ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : S ↦ z.val) eq))
      have count : S.ncard ≤ m := bound i
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at count
      exact (Fintype.card_le_of_injective g inj).trans count
  change A.ncard ≤ _
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm, Fintype.card_sigma]
  calc
    _ ≤ ∑ _p : P, m := sum_le_sum fun p _ ↦ small p
    _ = m * Fintype.card P := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left m card

/-- A word through the chosen coordinate with minimum support on K is
atomic there. A proper subword or its difference would improve the minimum. -/
theorem smallOnPins :
    open Matrix Module Cap Saturation in
    ∀ {I : Type} [Fintype I] (V : Space I) (O K H : Set I) (m : ℕ),
      sees V K → H ⊆ K → (∀ x, Atom V K x → size O x ≤ m) →
      ∀ i ∈ live (center V H) ∩ O, ∃ x ∈ center V H, x i ≠ 0 ∧ size O x ≤ m := by
  rintro I _ V O K H m detect sub short i ⟨⟨z, hz, hit⟩, _⟩
  let F := {x : Bits I | x ∈ center V H ∧ x i ≠ 0}
  obtain ⟨x, ⟨hx, nz⟩, least⟩ := Set.exists_min_image F (size K) F.toFinite ⟨z, hz, hit⟩
  obtain ⟨mem, pins⟩ := mem_cut.mp hx
  refine ⟨x, hx, nz, short x ⟨mem, fun zero ↦ nz (congrFun (detect x mem zero) i), ?_⟩⟩
  intro y hy nonzero inc
  have pinY : zeroOn H y := by
    intro j hj
    exact by_contra fun ne ↦ (inc ⟨ne, sub hj⟩).1 (pins j hj)
  have miss : y i ≠ 0 := by
    intro zero
    have strict : support (x-y) ∩ K ⊂ support x ∩ K := by
      constructor
      · rintro j ⟨diff, hj⟩
        refine ⟨?_, hj⟩
        intro absent
        have off : y j = 0 := by_contra fun ne ↦ (inc ⟨ne, hj⟩).1 absent
        exact diff (sub_eq_zero.mpr (absent.trans off.symm))
      intro backwards
      apply nonzero
      intro j hj
      by_contra active
      have same : x j = y j := (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b)
        _ _ (inc ⟨active, hj⟩).1 active
      exact (backwards (inc ⟨active, hj⟩)).1 (sub_eq_zero.mpr same)
    exact (Set.ncard_lt_ncard strict).not_ge (least (x-y)
      ⟨(center V H).sub_mem hx (mem_cut.mpr ⟨hy, pinY⟩), by simpa [zero] using nz⟩)
  have rev : support x ∩ K ⊆ support y ∩ K := by
    by_contra bad
    exact (Set.ncard_lt_ncard ⟨inc, bad⟩).not_ge (least y ⟨mem_cut.mpr ⟨hy, pinY⟩, miss⟩)
  intro j hj
  by_cases off : y j = 0
  · exact off.trans (Eq.symm (by_contra fun ne ↦ (rev ⟨ne, hj⟩).1 off))
  exact (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ off (inc ⟨off, hj⟩).1

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Reading the second copy of a mark after a parity cut -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Function
open scoped Classical

/-- A constant discrepancy of two columns becomes a multiple of the parity
coordinate throughout the row space. -/
theorem parityRead :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {I : Type} [Fintype I] (f : I → Bits I) (S : Set I) (p : I),
      (∀ i ∈ S, f i p = 1) →
      ∀ e a, ∀ c : ZMod 2, (∀ i ∈ S, f i e = f i a + c) →
      ∀ x ∈ parityCut f S p, x e = x a := by
  intro I _ f S p one e a c diff x hx
  let ev := fun k ↦ (LinearMap.proj k : Bits I →ₗ[ZMod 2] ZMod 2)
  let L := ev e - (ev a + c • ev p)
  have sub : rows f S ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    apply LinearMap.mem_ker.mpr
    change f i e - (f i a + c * f i p) = 0
    rw [one i hi, mul_one, diff i hi, sub_self]
  obtain ⟨mem, zero⟩ := mem_cut.mp hx
  have eq : x e - (x a + c * x p) = 0 := LinearMap.mem_ker.mp (sub mem)
  simpa only [zero p rfl, mul_zero, add_zero] using sub_eq_zero.mp eq

/-- A distinct error position for each row becomes a copy of its identity
coordinate. All remaining marked positions are constant across the rows. -/
theorem copies_of_errors {I : Type} [Fintype I] {U : Space I} {O D S A : Set I}
    {f : I → Bits I} {p : I} {g : I → I} {y : Bits I} (idn : IdentityRows U D f)
    (sd : S ⊆ D) (do' : D ⊆ O) (a : A ⊆ O \ D) (hp : p ∈ A)
    (one : ∀ i ∈ S, f i p = 1) (same : manyEqual f S A) (inj : Set.InjOn g S)
    (err : ∀ i ∈ S, support (f i - y) ∩ ((O \ D) \ A) = {g i}) :
    Doubled f O D S p g := by
  have hit (i) (hi : i ∈ S) : f i (g i) - y (g i) ≠ 0 ∧ g i ∈ (O \ D) \ A := by
    have h : g i ∈ support (f i - y) ∩ ((O \ D) \ A) := by rw [err i hi]; exact rfl
    exact h
  have exactAt (i) (hi : i ∈ S) (e) (he : e ∈ (O \ D) \ A) (ne : e ≠ g i) :
      f i e = y e := by
    apply sub_eq_zero.mp
    by_contra nz
    have h : e ∈ support (f i - y) ∩ ((O \ D) \ A) := ⟨nz, he⟩
    rw [err i hi] at h
    exact ne h
  refine ⟨sd, do', (a hp).1, one, fun i hi ↦ (hit i hi).2.1, inj, ?_, ?_⟩
  · intro x hx i hi
    refine parityRead f S p one (g i) i (y (g i)) ?_ x hx
    intro j hj
    rw [(idn.2 j (sd hj)).2 i (sd hi)]
    by_cases eq : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact sub_eq_iff_eq_add.mp ((by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ (hit i hi).1)
    rw [ite_eq_right eq, zero_add]
    exact exactAt j hj _ (hit i hi).2 (fun sameG ↦ eq (inj hi hj sameG))
  intro x hx e he
  have constant : ∃ c, ∀ i ∈ S, f i e = c := by
    by_cases hd : e ∈ D
    · refine ⟨0, fun i hi ↦ ?_⟩
      have ne : e ≠ i := fun eq ↦ he.2 (.inl (eq.symm ▸ hi))
      exact ((idn.2 i (sd hi)).2 e hd).trans (ite_eq_right ne)
    by_cases ha : e ∈ A
    · by_cases live : S.Nonempty
      · obtain ⟨j, hj⟩ := live
        exact ⟨f j e, fun i hi ↦ same i hi j hj e ha⟩
      exact ⟨0, fun i hi ↦ (live ⟨i, hi⟩).elim⟩
    exact ⟨y e, fun i hi ↦ exactAt i hi e ⟨⟨he.1, hd⟩, ha⟩
      (fun eq ↦ he.2 (.inr ⟨i, hi, eq.symm⟩))⟩
  obtain ⟨c, value⟩ := constant
  refine (parityRead f S p one e p (c - 1) ?_ x hx).trans ((mem_cut.mp hx).2 p rfl)
  intro i hi
  rw [value i hi, one i hi, add_sub_cancel]

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # A flat interval in the sequence of maximum ranks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

theorem rankAt.lower (h : rankAt U O t s) (le : m ≤ t) : rankAt U O m s := by
  obtain ⟨L,sub,three,large,dim⟩ := h
  exact ⟨L,sub,three,large.lower le,dim⟩

theorem rankAt.bound (h : rankAt U O t s) (lim : Limit U O n) : s ≤ n := by
  obtain ⟨L,sub,three,_,rfl⟩ := h
  exact lim L sub three

theorem cut_step (n k : ℕ) :
    3 * cutoff n k ≤ cutoff n (k+1) ∧
    cutoff n k * 2^markRank n + 2*n ≤ cutoff n (k+1) := by
  rw [cutoff,Nat.mul_add]
  omega

theorem cut_mono (n : ℕ) : Monotone (cutoff n) := by
  apply monotone_nat_of_le_succ
  intro i
  have := (cut_step n i).1
  omega

theorem cut_min (n k : ℕ) : 4*n+4 ≤ cutoff n k :=
  (show 4*n+4 = cutoff n 0 from rfl).le.trans (cut_mono n (Nat.zero_le k))

theorem flatInterval :
    ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I) (n : ℕ), Limit U O n →
      rankAt U O (longBound n) 1 →
      ∃ m t s, 2*n+2 ≤ m ∧ 3*m ≤ t ∧ m * 2^markRank n + 2*n ≤ t ∧
        0 < s ∧ s ≤ n ∧ RankLimit U O m s ∧ RankLimit U O t s := by
  intro I _ U O n lim large
  choose r best using fun k ↦ maximumExists U O (cutoff n k)
  have upper (k) : r k ≤ n := (best k).1.bound lim
  have lower (k) (le : k ≤ n) : 1 ≤ r k :=
    (best k).2 1 (large.lower (cut_mono n le))
  have down (k) : r (k+1) ≤ r k :=
    (best k).2 _ ((best _).1.lower (cut_mono n (Nat.le_succ _)))
  by_contra deny
  have strict (k) (lt : k < n) : r (k+1) < r k := by
    apply lt_of_le_of_ne (down k)
    intro eq
    have := cut_min n k
    exact deny ⟨_,_,_,show 2*n+2 ≤ cutoff n k by omega,(cut_step n k).1,(cut_step n k).2,
      lower k lt.le,upper k,best k,eq ▸ best (k+1)⟩
  have descend (k) (le : k ≤ n) : r k + k ≤ n := by
    induction k with
    | zero => exact upper 0
    | succ k ih =>
      have := strict k le
      have := ih (by omega)
      omega
  have := descend n le_rfl
  have := lower n le_rfl
  omega

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end

/-! # Matching modulo the two spaces of marks with zero physical reading -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations

theorem matchSpec :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E M : Type} (T R : Relations.Rel E M) (z : Bits E),
      z ∈ matching T R ↔ ∃ x ∈ T, ∃ y ∈ R,
        marks E M x = marks E M y ∧ z = phys E M x + phys E M y := by
  intro E M T R z
  constructor
  · rintro ⟨⟨x,y⟩,⟨⟨hx,hy⟩,eq⟩,rfl⟩
    exact ⟨x,hx,y,hy,sub_eq_zero.mp (LinearMap.mem_ker.mp eq),rfl⟩
  rintro ⟨x,hx,y,hy,eq,rfl⟩
  exact ⟨(x,y),⟨⟨hx,hy⟩,LinearMap.mem_ker.mpr (sub_eq_zero.mpr eq)⟩,rfl⟩

private theorem lift_null {E M : Type} {T : Relations.Rel E M} {m : Bits M}
    (hm : m ∈ nullMarks T) : ∃ a ∈ T, phys E M a = 0 ∧ marks E M a = m := by
  obtain ⟨a,ha,rfl⟩ := hm
  obtain ⟨mem,zero⟩ := mem_cut.mp ha
  exact ⟨a,mem,funext fun i ↦ zero _ ⟨i,trivial,rfl⟩,rfl⟩

theorem matchQuotient :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M)
      (h : Bits M →ₗ[ZMod 2] Bits M),
      LinearMap.ker h = nullMarks T ⊔ nullMarks R → ∀ z, z ∈ matching T R ↔
        ∃ x ∈ T, ∃ y ∈ R, h (marks E M x) = h (marks E M y) ∧ z = phys E M x + phys E M y := by
  intro E M _ _ T R h ker z
  rw [matchSpec T R z]
  constructor
  · rintro ⟨x,hx,y,hy,eq,out⟩
    exact ⟨x,hx,y,hy,congrArg h eq,out⟩
  rintro ⟨x,hx,y,hy,eq,out⟩
  have diff : marks E M x - marks E M y ∈ nullMarks T ⊔ nullMarks R := by
    rw [← ker,LinearMap.mem_ker,map_sub,eq,sub_self]
  obtain ⟨u,hu,v,hv,sum⟩ := Submodule.mem_sup.mp diff
  obtain ⟨a,ha,pa,rfl⟩ := lift_null hu
  obtain ⟨b,hb,pb,rfl⟩ := lift_null hv
  refine ⟨x-a,T.sub_mem hx ha,y+b,R.add_mem hy hb,?_,?_⟩
  · rw [map_sub,map_add,sub_eq_iff_eq_add,add_assoc,add_comm (marks E M b),sum]
    exact (add_sub_cancel _ _).symm
  rw [map_sub,map_add,pa,pb,sub_zero,add_zero,out]

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Matching repaired relations supported on opposite shores -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Binary Relations Block

theorem matchCost :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T R T' R' : Relations.Rel E M),
      distance (matching T R) (matching T' R') ≤ distance T T' + distance R R' := by
  intro E M _ _ T R T' R'
  have prod := distance_triangle (T.prod R) (T'.prod R) (T'.prod R')
  rw [distance_prod_right, distance_prod_left] at prod
  unfold matching
  exact (distance_map_le _ _ _).trans ((distance_inf_le _ _ _).trans prod)

theorem keepShore :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (S : Set E) (k : ℕ),
      Pair.Supported (domain T) S → repair T k →
      ∃ R, Pair.Supported (domain R) S ∧ EvenMarks R ∧ PairGen R ∧ distance T R ≤ k := by
  rintro E M _ _ T S k shore ⟨R, even, gen, cost⟩
  let A := (Sum.inl : E → E ⊕ M) '' Sᶜ
  have fixed : center T A = T := by
    refine le_antisymm (cut_le _ _) ?_
    intro x hx
    refine mem_cut.mpr ⟨hx, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact by_contra fun nz ↦ hi (shore _ ⟨x, hx, rfl⟩ (show i ∈ Function.support (phys E M x) from nz))
  refine ⟨center R A, ?_, fun x hx ↦ even x (cut_le _ _ hx), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ i hit
    exact by_contra fun off ↦ hit ((mem_cut.mp hx).2 _ ⟨i, off, rfl⟩)
  · intro D
    have more := gen (Sᶜ ∪ D)
    rw [attainable, Set.image_union, cut_union] at more
    exact more
  rw [← fixed]
  exact (distance_inf_le _ _ _).trans cost

theorem matchNear_of_join (joins : (
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M) (S : Set E),
      Pair.Supported (domain T) S → Pair.Supported (domain R) Sᶜ →
      EvenMarks T → PairGen T → EvenMarks R → PairGen R → Pair.Join (matching T R) S)) :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    ∀ {E M : Type} [Fintype E] [Fintype M] (T R : Relations.Rel E M) (S : Set E) (k l : ℕ),
      Pair.Supported (domain T) S → Pair.Supported (domain R) Sᶜ →
      repair T k → repair R l →
      ∃ W, Pair.Join W S ∧ distance (matching T R) W ≤ k + l := by
  intro E M _ _ T R S k l left right first second
  obtain ⟨T', st, et, gt, ct⟩ := keepShore T S k left first
  obtain ⟨R', sr, er, gr, cr⟩ := keepShore R Sᶜ l right second
  exact ⟨matching T' R', joins T' R' S st sr et gt er gr,
    (matchCost T R T' R').trans (Nat.add_le_add ct cr)⟩

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Bounding three detecting lists by the distance to a pair-generated space -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Relations Block Function Module Binary
open scoped Classical

theorem kernelSum :
    open Finset Matrix Cap Saturation in
    ∀ {M : Type} [Fintype M] (W : Space M) (B : Fin 3 → Set M),
      Generated W → Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
      W ≤ center W (B 0) ⊔ center W (B 1) ⊔ center W (B 2) := by
  intro M _ W B gen apart
  refine gen.trans (Submodule.span_le.mpr ?_)
  intro x hx
  have miss : ∃ i, zeroOn (B i) x := by
    by_contra fail
    have hit (i) : ∃ j ∈ B i, x j ≠ 0 := by
      by_contra! zero
      exact fail ⟨i,zero⟩
    choose f mem nz using hit
    have inj : Injective f := by
      intro i j eq
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) (mem i) (eq.symm ▸ mem j)
    have sub : Set.range f ⊆ support x := by
      rintro _ ⟨i,rfl⟩
      exact nz i
    have bound := (Set.ncard_le_ncard sub).trans hx.2
    rw [Set.ncard_range_of_injective inj,Nat.card_fin] at bound
    exact (by decide : ¬3 ≤ 2) bound
  obtain ⟨i,zero⟩ := miss
  have mem : x ∈ center W (B i) := mem_cut.mpr ⟨hx.1,zero⟩
  fin_cases i
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left mem)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right mem)
  exact Submodule.mem_sup_right mem

theorem witnessBound :
    open Finset Matrix Cap Saturation in
    ∀ {M : Type} [Fintype M] (U : Space M) (k : ℕ), Three U Set.univ →
      closePairs U k → finrank (ZMod 2) U ≤ 3*k := by
  rintro M _ U k ⟨B,apart,good⟩ ⟨W,gen,dist⟩
  let K (i : Fin 3) := center W (B i)
  -- Each kernel in W misses the intersection because its list detects U.
  have small (i) : finrank (ZMod 2) ↥(U ⊓ W) + finrank (ZMod 2) (K i) ≤
      finrank (ZMod 2) W := by
    have zero : (U ⊓ W) ⊓ K i = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      exact (good i).2 x hx.1.1 (mem_cut.mp hx.2).2
    rw [← Submodule.finrank_sup_add_finrank_inf_eq,zero,finrank_bot,add_zero]
    exact Submodule.finrank_mono (sup_le inf_le_right (cut_le W _))
  have cover : W ≤ K 0 ⊔ K 1 ⊔ K 2 := kernelSum W B gen apart
  have first := Submodule.finrank_sup_add_finrank_inf_eq (K 0) (K 1)
  have second := Submodule.finrank_sup_add_finrank_inf_eq (K 0 ⊔ K 1) (K 2)
  have bound := (Submodule.finrank_mono cover).trans (Nat.le.intro second)
  have h₀ := small 0
  have h₁ := small 1
  have h₂ := small 2
  unfold distance at dist
  omega

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Graphs of linear maps and rank-controlled corrections -/

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Binary Relations Module

theorem displaySpec :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E M : Type} (U : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      let T := display U f
      Faithful T ∧ domain T = U ∧ vanishing T = U ⊓ LinearMap.ker f ∧
      ∀ x, x ∈ T ↔ phys E M x ∈ U ∧ marks E M x = f (phys E M x) := by
  intro E M U f T
  have mem (x) : x ∈ T ↔ phys E M x ∈ U ∧ marks E M x = f (phys E M x) := by
    simp only [T, display, Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
  have lift (x) (hx : x ∈ U) : Sum.elim x (f x) ∈ T := (mem _).mpr ⟨hx, rfl⟩
  refine ⟨?_, ?_, ?_, mem⟩
  · intro x hx y hy eq
    have same := ((mem _).mp hx).2.trans ((congrArg f eq).trans ((mem _).mp hy).2.symm)
    funext i
    cases i with
    | inl i => exact congrFun eq i
    | inr i => exact congrFun same i
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ((mem x).mp hx).1
    exact fun x hx ↦ ⟨_, lift x hx, rfl⟩
  apply le_antisymm
  · rintro _ ⟨x, ⟨hx, zero⟩, rfl⟩
    obtain ⟨hu, eq⟩ := (mem x).mp hx
    exact ⟨hu, LinearMap.mem_ker.mpr (eq.symm.trans (LinearMap.mem_ker.mp zero))⟩
  rintro x ⟨hx, zero⟩
  exact ⟨_, ⟨lift x hx, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp zero)⟩, rfl⟩

theorem mapCorrection :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (R Q : Relations.Rel E M) (k : ℕ),
      distance (display U f) R ≤ k → Q ≤ R → Faithful Q →
      ∃ g, Q = display (domain Q) g ∧ finrank (ZMod 2) (LinearMap.range (f-g)) ≤ k := by
  intro E M _ _ U f R Q k cost sub faithful
  let r := (phys E M).comp Q.subtype
  obtain ⟨lift, inv⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨q, agree⟩ := lift.exists_extend
  let b := Q.subtype.comp q
  have recover (x) (hx : x ∈ Q) : b (phys E M x) = x := by
    let v : Q := ⟨x,hx⟩
    apply faithful (q (r v)).property hx
    change r (q (r v)) = r v
    have eq : q (r v) = lift (r.rangeRestrict v) := DFunLike.congr_fun agree (r.rangeRestrict v)
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun inv (r.rangeRestrict v))
  let err := f.comp (phys E M) - marks E M
  let g := f - err.comp b
  have matchQ (x) (hx : x ∈ Q) : g (phys E M x) = marks E M x := by
    simp only [g, LinearMap.sub_apply, LinearMap.comp_apply, recover x hx, err, sub_sub_cancel]
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨inj, _, _, mem⟩ := displaySpec (domain Q) g
    have incl : Q ≤ display (domain Q) g :=
      fun x hx ↦ (mem x).mpr ⟨⟨x, hx, rfl⟩, (matchQ x hx).symm⟩
    refine le_antisymm incl ?_
    intro x hx
    obtain ⟨y, hy, eq⟩ := ((mem x).mp hx).1
    exact inj (incl hy) hx eq ▸ hy
  have image : LinearMap.range (f - g) ≤ R.map err := by
    unfold g
    rw [sub_sub_cancel]
    rintro _ ⟨x, rfl⟩
    exact ⟨b x, sub (q x).property, rfl⟩
  have common : display U f ⊓ R ≤ R ⊓ LinearMap.ker err := by
    rintro x ⟨hx, hr⟩
    have eq := (((displaySpec U f).2.2.2 x).mp hx).2
    exact ⟨hr, LinearMap.mem_ker.mpr (sub_eq_zero.mpr eq.symm)⟩
  apply (Submodule.finrank_mono image).trans
  have bound := ((distance_le_iff _ _).mp cost).2
  have rank := finrank_map_add_finrank_inf_ker R err
  have le := Submodule.finrank_mono common
  omega

end GroupOptimization.DeltaModularIP.Shared.PairRepair

/-! # Matrix rank formulation of the display estimate -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def matrixCost [Fintype I] (A : Matrix J I (ZMod 2)) (k : ℕ) :=
  ∃ B : Matrix J I (ZMod 2), (A - B).rank ≤ k ∧ ∀ i, wt (B i) ≤ 2

def OutputTable (T : Relations.Rel E M) (B : Set (E ⊕ M)) (A : Matrix B M (ZMod 2)) :=
  B ⊆ physical E M ∧ chart T B ∧
    ∀ i : B, ∀ x, release T B i.val x → A i = marks E M x

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end
