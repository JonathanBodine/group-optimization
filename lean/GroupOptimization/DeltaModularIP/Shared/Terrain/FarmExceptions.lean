import GroupOptimization.DeltaModularIP.Shared.ForestCode.ForestCutCode
import GroupOptimization.DeltaModularIP.Shared.Gain.CoreFind
import GroupOptimization.DeltaModularIP.Shared.Stable.PolynomialStable
import GroupOptimization.DeltaModularIP.Shared.Terrain.SortedScore

/-! # A signed site on the doubled grid and its motion reward -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset
open scoped Classical

abbrev Placement (n : ℕ) := Fin 3 → Option (Stable.Clause.Literal (Fin n))

variable {n : ℕ} (A : Placement n)

/-- A missing literal reads the grounded height zero. -/
def place (y : Fin n → ℤ) (j : Fin 3) : ℤ :=
  match A j with
  | none => 0
  | some (i, b) => Stable.Box.act b (y i)

def lower (y : Fin n → ℤ) := layer 2 (place A y) 0
def upper (y : Fin n → ℤ) := layer 2 (place A y) 1

variable (x z : Fin n → ℤ) (P N : Finset (Fin n))

def turn (i : Fin n) : ℤ :=
  z i + ((if i ∈ P then 1 else 0) - (if i ∈ N then 1 else 0)) * (z i - x i)

def push (i : Fin n) : ℤ :=
  x i + (if i ∈ P then 2 else 0) * (z i - x i)

/-- On a descending local coordinate the inward and outward roles swap. -/
def rises (j : Fin 3) : Prop :=
  match A j with
  | none => False
  | some (i, _) => if place A x j ≤ place A z j then i ∈ P else i ∈ N

def layerC (j : Fin 3) : ℤ :=
  if rises A x z P N j then upper A z j else lower A z j

def layerE (j : Fin 3) : ℤ :=
  if rises A x z N P j then lower A z j else upper A z j

def eligible (A : Placement n) (D : (Fin 3 → ℤ) → Prop) (x z : Fin n → ℤ)
    (P N : Finset (Fin n)) : Prop :=
  D (layerC A x z P N) ∧ D (layerE A x z P N)

def reward (A : Placement n) (w : (Fin 3 → ℤ) → ℤ) (x z : Fin n → ℤ)
    (P N : Finset (Fin n)) : ℤ :=
  w (layerC A x z P N) + w (layerE A x z P N) - w (lower A z) - w (upper A z)

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Signed layer identities for disjoint motions -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset
open scoped Classical

variable {n : ℕ} (A : Placement n) {x z : Fin n → ℤ} {P N : Finset (Fin n)}

theorem layers_even (even : ∀ i, x i % 2 = 0) : upper A x = lower A x := by
  funext j
  cases h : A j with
  | none => simp [lower, upper, layer, place, h]
  | some a =>
    obtain ⟨i, b⟩ := a
    have e := even i
    cases b <;> simp [lower, upper, layer, place, h, Stable.Box.act] <;> omega

theorem push_even (even : ∀ i, x i % 2 = 0) (P : Finset (Fin n)) :
    ∀ i, push x z P i % 2 = 0 := by
  intro i
  have e := even i
  unfold push
  split <;> omega

private theorem coordinates (even : ∀ i, x i % 2 = 0) (near : ∀ i, |z i - x i| ≤ 1)
    (sep : Disjoint P N) (j : Fin 3) :
    layerC A x z P N j = lower A (turn x z P N) j ∧
    layerE A x z P N j = upper A (turn x z P N) j ∧
    layerC A x z ∅ N j = min (layerC A x z P N j) (lower A x j) ∧
    layerE A x z ∅ N j = max (layerE A x z P N j) (lower A x j) ∧
    lower A (push x z P) j =
      min (max (layerC A x z P N j) (lower A x j)) (layerE A x z P N j) := by
  cases h : A j with
  | none => simp [layerC, layerE, rises, lower, upper, layer, place, h]
  | some a =>
    obtain ⟨i, b⟩ := a
    have e := even i
    have close := abs_le.mp (near i)
    rcases (show (i ∈ P ∧ i ∉ N) ∨ (i ∉ P ∧ i ∈ N) ∨ (i ∉ P ∧ i ∉ N) from by
      have : i ∈ P → i ∉ N := fun hp ↦ disjoint_left.mp sep hp
      tauto) with ⟨hp, hn⟩ | ⟨hp, hn⟩ | ⟨hp, hn⟩ <;>
      cases b <;>
      simp [layerC, layerE, rises, lower, upper, layer, place, turn, push,
        Stable.Box.act, h, hp, hn] <;>
      (try split_ifs) <;> omega

theorem layers_turn (even : ∀ i, x i % 2 = 0) (near : ∀ i, |z i - x i| ≤ 1)
    (sep : Disjoint P N) :
    layerC A x z P N = lower A (turn x z P N) ∧
    layerE A x z P N = upper A (turn x z P N) :=
  ⟨funext fun j ↦ (coordinates A even near sep j).1,
   funext fun j ↦ (coordinates A even near sep j).2.1⟩

theorem layers_push (even : ∀ i, x i % 2 = 0) (near : ∀ i, |z i - x i| ≤ 1)
    (sep : Disjoint P N) :
    layerC A x z ∅ N = layerC A x z P N ⊓ lower A x ∧
    layerE A x z ∅ N = layerE A x z P N ⊔ lower A x ∧
    lower A (push x z P) = (layerC A x z P N ⊔ lower A x) ⊓ layerE A x z P N :=
  ⟨funext fun j ↦ (coordinates A even near sep j).2.2.1,
   funext fun j ↦ (coordinates A even near sep j).2.2.2.1,
   funext fun j ↦ (coordinates A even near sep j).2.2.2.2⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Supermodularity and comparison with the outward integral motion -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset
open scoped Classical

variable {n : ℕ} (A : Placement n) (x z : Fin n → ℤ)
  (P N Q M : Finset (Fin n))

theorem lower_le_upper (y : Fin n → ℤ) : lower A y ≤ upper A y := by
  intro j
  simp [lower, upper, layer]
  omega

private theorem rises_union (j : Fin 3) :
    rises A x z (P ∪ Q) (N ∪ M) j ↔ rises A x z P N j ∨ rises A x z Q M j := by
  cases h : A j with
  | none => simp [rises, h]
  | some a =>
    obtain ⟨i, b⟩ := a
    simp only [rises, h, mem_union]
    split <;> rfl

private theorem rises_inter (j : Fin 3) :
    rises A x z (P ∩ Q) (N ∩ M) j ↔ rises A x z P N j ∧ rises A x z Q M j := by
  cases h : A j with
  | none => simp [rises, h]
  | some a =>
    obtain ⟨i, b⟩ := a
    simp only [rises, h, mem_inter]
    split <;> rfl

private theorem rises_diff (j : Fin 3) :
    rises A x z (P \ N) (N \ P) j ↔ rises A x z P N j ∧ ¬ rises A x z N P j := by
  cases h : A j with
  | none => simp [rises, h]
  | some a =>
    obtain ⟨i, b⟩ := a
    simp only [rises, h, mem_sdiff]
    split <;> rfl

private theorem start :
    layerC A x z ∅ ∅ = lower A z ∧ layerE A x z ∅ ∅ = upper A z := by
  have never (j) : ¬ rises A x z ∅ ∅ j := by
    unfold rises
    split <;> simp
  constructor <;> funext j <;> simp [layerC, layerE, never]

/-- The C layer preserves joins and meets. The E layer reverses them. -/
private theorem lattice :
    layerC A x z (P ∪ Q) (N ∪ M) = layerC A x z P N ⊔ layerC A x z Q M ∧
    layerC A x z (P ∩ Q) (N ∩ M) = layerC A x z P N ⊓ layerC A x z Q M ∧
    layerE A x z (P ∪ Q) (N ∪ M) = layerE A x z P N ⊓ layerE A x z Q M ∧
    layerE A x z (P ∩ Q) (N ∩ M) = layerE A x z P N ⊔ layerE A x z Q M := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    funext j
    have h := lower_le_upper A z j
    simp only [layerC, layerE, rises_union, rises_inter, Pi.sup_apply, Pi.inf_apply]
  · by_cases a : rises A x z P N j <;> by_cases b : rises A x z Q M j <;>
      simp [a, b, h]
  · by_cases a : rises A x z P N j <;> by_cases b : rises A x z Q M j <;>
      simp [a, b, h]
  · by_cases a : rises A x z N P j <;> by_cases b : rises A x z M Q j <;>
      simp [a, b, h]
  · by_cases a : rises A x z N P j <;> by_cases b : rises A x z M Q j <;>
      simp [a, b, h]

private theorem reduce_layers :
    layerC A x z (P \ N) (N \ P) = layerC A x z P N ⊓ layerE A x z P N ∧
    layerE A x z (P \ N) (N \ P) = layerC A x z P N ⊔ layerE A x z P N := by
  constructor <;> funext j
  all_goals
    have h := lower_le_upper A z j
    simp only [layerC, layerE, rises_diff, Pi.sup_apply, Pi.inf_apply]
    by_cases a : rises A x z P N j <;> by_cases b : rises A x z N P j <;>
      simp [a, b] <;> omega

variable {D : (Fin 3 → ℤ) → Prop} {w : (Fin 3 → ℤ) → ℤ} {x z : Fin n → ℤ}

theorem sitePairReward
    (sm : ∀ {h r}, D h → D r → D (h ⊓ r) ∧ D (h ⊔ r) ∧
      w h + w r ≤ w (h ⊓ r) + w (h ⊔ r))
    (lo : D (lower A z)) (hi : D (upper A z)) :
    Stable.Motion.PairReward (eligible A D x z) (reward A w x z) := by
  obtain ⟨c0, e0⟩ := start A x z
  constructor
  · rw [eligible, c0, e0]
    exact ⟨lo, hi⟩
  · intro P N Q M p q
    obtain ⟨c, _, e, _⟩ := lattice A x z P N Q M
    rw [eligible, c, e]
    exact ⟨(sm p.1 q.1).2.1, (sm p.2 q.2).1⟩
  · intro P N Q M p q
    obtain ⟨_, c, _, e⟩ := lattice A x z P N Q M
    rw [eligible, c, e]
    exact ⟨(sm p.1 q.1).1, (sm p.2 q.2).2.1⟩
  · intro P N p
    obtain ⟨c, e⟩ := reduce_layers A x z P N
    rw [eligible, c, e]
    exact ⟨(sm p.1 p.2).1, (sm p.1 p.2).2.1⟩
  · rw [reward, c0, e0]
    omega
  · intro P N Q M p q
    obtain ⟨cu, ci, eu, ei⟩ := lattice A x z P N Q M
    simp only [reward, cu, ci, eu, ei]
    have c := (sm p.1 q.1).2.2
    have e := (sm p.2 q.2).2.2
    omega
  · intro P N p
    obtain ⟨c, e⟩ := reduce_layers A x z P N
    simp only [reward, c, e]
    have bound := (sm p.1 p.2).2.2
    omega

theorem siteMotion :
    ∀ {n : ℕ} (A : Placement n) {D : (Fin 3 → ℤ) → Prop} {w : (Fin 3 → ℤ) → ℤ}
      {x z : Fin n → ℤ},
      (∀ {h r}, D h → D r → D (h ⊓ r) ∧ D (h ⊔ r) ∧ w h + w r ≤ w (h ⊓ r) + w (h ⊔ r)) →
      (∀ i, x i % 2 = 0) → (∀ i, |z i - x i| ≤ 1) →
      D (lower A x) → D (lower A z) → D (upper A z) →
      Stable.Motion.PairReward (eligible A D x z) (reward A w x z) ∧
      ∀ P N, Disjoint P N →
        (eligible A D x z P N ↔ D (lower A (turn x z P N)) ∧ D (upper A (turn x z P N))) ∧
        reward A w x z P N = w (lower A (turn x z P N)) + w (upper A (turn x z P N)) -
          w (lower A z) - w (upper A z) ∧
        (eligible A D x z P N → eligible A D x z ∅ N ∧ D (lower A (push x z P)) ∧
          reward A w x z P N ≤ reward A w x z ∅ N + w (lower A (push x z P)) - w (lower A x)) := by
  intro n A D w x z sm even near center lo hi
  refine ⟨sitePairReward A sm lo hi, ?_⟩
  intro P N sep
  obtain ⟨cl, eu⟩ := layers_turn A even near sep
  refine ⟨by rw [eligible, cl, eu], by rw [reward, cl, eu], ?_⟩
  intro pair
  obtain ⟨c, e, out⟩ := layers_push A even near sep
  have nested : layerC A x z P N ≤ layerE A x z P N := by
    rw [cl, eu]
    exact lower_le_upper A _
  have trim : (layerC A x z P N ⊔ lower A x) ⊔ layerE A x z P N =
      layerE A x z P N ⊔ lower A x := by
    rw [sup_assoc, sup_comm (lower A x), ← sup_assoc, sup_eq_right.mpr nested]
  obtain ⟨inward, joint, first⟩ := sm pair.1 center
  obtain ⟨outward, top, second⟩ := sm joint pair.2
  rw [trim] at top second
  refine ⟨?_, ?_, ?_⟩
  · rw [eligible, c, e]
    exact ⟨inward, top⟩
  · rwa [out]
  · simp only [reward, c, e, out]
    omega

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # A family of private sites with common integral heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset
open scoped Classical

open Matrix Gain GroupSFM GroupSFM.Machine

variable {n s k : ℕ}

def Site.input (D : Site n k) : Value :=
  .pair (.integerMatrix D.T) (.pair (.integerVector D.a) (.pair (.integerVector D.b)
    (.pair (.integerVector D.c) (.pair D.I.input (.integerVector D.w)))))

structure Farm (n s : ℕ) where
  N : Fin s → ℕ
  K : Fin s → ℕ
  site : ∀ i, Site (N i) (K i)
  path : Fin s → Placement n

namespace Farm

variable (F : Farm n s)

abbrev Word := ∀ i, Fin (F.N i) → ℤ

def input : Value :=
  .pair (.idx n) (.pair (.vec s fun i => (F.site i).input)
    (.vec s fun i => .integerMatrix (Terminals.pathMatrix (F.path i))))

def encode (x : F.Word) : Value := .vec s fun i => .integerVector (x i)

def accepts (h : Fin n → ℤ) (x : F.Word) : Prop :=
  ∀ i, (F.site i).accepts (place (F.path i) h) (x i)

def price (x : F.Word) : ℤ := ∑ i, (F.site i).w ⬝ᵥ (x i)

def gain {H : Type} [AddCommGroup H] (γ : ∀ i, Fin (F.N i) → H) (x : F.Word) : H :=
  ∑ i, Gain.label (γ i) (x i)

def Legal (y : Fin n → ℤ) : Prop :=
  ∀ i, (F.site i).doubled (place (F.path i) y)

def score (y : Fin n → ℤ) : ℤ :=
  ∑ i, (F.site i).doubleScore (place (F.path i) y)

def tilted (w : Fin n → ℤ) (m : ℤ) (y : Fin n → ℤ) : ℤ :=
  m * F.score y + ∑ i, w i * y i

def Valid : Prop := ∀ i, (F.site i).Valid

def Limits (B : ℕ) : Prop :=
  ∀ h x, F.accepts h x → ∀ i, |h i| ≤ (B:ℤ)

def Packed (q : ℕ) : Prop :=
  ∃ A : Matrix (Fin (s*3)) (Fin n) ℤ,
    Stable.Clause.Packing (Gain.Reading.physical A) q ∧
    ∀ i, Terminals.Placed (Terminals.rows A i) (F.path i)

end Farm

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Optimization at one private site, with or without a fixed mark -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n k p : ℕ}

structure Site.Result (n : ℕ) where
  yes : Bool
  x : Fin n → ℤ

def Site.Result.input (r : Site.Result n) : Value :=
  .pair (.bit r.yes) (.integerVector r.x)

structure Site.Optimal (D : Site n k) (h : Fin 3 → ℤ)
    (P : (Fin n → ℤ) → Prop) (r : Site.Result n) : Prop where
  iff_exists : r.yes = true ↔ ∃ x, D.accepts h x ∧ P x
  accepts : r.yes = true → D.accepts h r.x
  mark : r.yes = true → P r.x
  best : ∀ x, D.accepts h x → P x → D.w ⬝ᵥ x ≤ D.w ⬝ᵥ r.x

abbrev Site.Selector := ∀ {n k : ℕ}, Site n k → (Fin 3 → ℤ) → Site.Result n

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open scoped Classical

variable {n k p : ℕ}

namespace SitePricing

open TrimodularIP.Margin TrimodularIP.Program

open private cast_kernel from GroupOptimization.DeltaModularIP.Shared.Gain.PanelRead

variable {D : Site n k} {r g : ℕ} {H : Matrix (Fin r) (Fin n) ℤ}

def request (D : Site n k) (h : Fin 3 → ℤ) (L : Labelling.{0} p)
    (γ : Fin n → L.G) (a : L.G) (H : Matrix (Fin r) (Fin n) ℤ) : Base :=
  ⟨n,r,H,H *ᵥ shift D.a D.b D.c 1 h,⟨L.m,L.G,L.add,L.e,γ,a⟩,.bit false⟩

theorem ready (valid : D.Valid) (h : Fin 3 → ℤ) (L : Labelling.{0} p)
    (γ : Fin n → L.G) (a : L.G) (ord : L.m ≤ g)
    (cert : Cap.Presents H (Binary.dual (Cap.rowSpace D.T))) :
    (request D h L γ a H).Ready regularDisplay 1 g := by
  obtain ⟨_,_,_,given⟩ := valid
  have cap : Cap.rho (Cap.rowSpace H) ≤ 1 := by
    rw [cert.2,Cap.rho_dual]
    exact Cap.rho_le_iff.mpr (Binary.tu_lift (private_data given).1).1
  exact ⟨cert.1,cap,ord,cap⟩

theorem feasible (valid : D.Valid) (h : Fin 3 → ℤ) (L : Labelling.{0} p)
    (γ : Fin n → L.G) (a : L.G) (cert : Cap.Presents H (Binary.dual (Cap.rowSpace D.T)))
    (x : Fin n → ℤ) :
    (request D h L γ a H).feasible D.I x ↔ D.accepts h x ∧ Gain.label γ x = a := by
  obtain ⟨_,_,_,given⟩ := valid
  obtain ⟨_,U,eq,ker⟩ := HeightsFrame.dualMatrix (private_data given).2.1
  have same := cert.2.trans eq.symm
  let z := shift D.a D.b D.c 1 h
  have e : H *ᵥ x = H *ᵥ z ↔ Fiber D.T D.a D.b D.c 1 h x := by
    change _ ↔ ∃ v, (realMatrix D.T)ᵀ *ᵥ v = realGain (x-z)
    rw [← ker,← sub_eq_zero,← mulVec_sub,← cast_kernel]
    exact ⟨real_kernel_mono same.ge,real_kernel_mono same.le⟩
  change D.I.Contains x ∧ H *ᵥ x = H *ᵥ z ∧ Gain.label γ x = a ↔ _
  rw [e,Site.accepts,and_assoc]

end SitePricing
end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open scoped Classical

variable {n k p : ℕ}

namespace SitePricing

open TrimodularIP.Margin TrimodularIP.Program

open private independent sameRows dualInput from GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayOrder

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n k p : Ω → ℕ}
  {D : ∀ i, Site (n i) (k i)} {h : Ω → Fin 3 → ℤ}

theorem equations (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (D i).input)) :
    ∃ (r : Ω → ℕ) (H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ),
      Binary src (fun i ↦ .integerMatrix (H i)) ∧
      ∀ i, Cap.Presents (H i) (Binary.dual (Cap.rowSpace (D i).T)) := by
  have prog : Computes (binaryEnv src) (fun i v ↦
      ∃ r, ∃ H : Matrix (Fin r) (Fin (n i)) ℤ, v = .integerMatrix H ∧
        Cap.Presents H (Binary.dual (Cap.rowSpace (D i).T))) := by
    refine Reading.Core.chooseAct seed data fun F x ↦ ?_
    obtain ⟨K,d,ok⟩ := dualInput (H := fun i ↦ (D i).T) (x.snd.fst.len.both x.fst)
    have mat : SP F (fun i ↦ .mat (overQ (K i))) := d.snd
    have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
    refine ⟨_,mat.pickRows ids,fun i ↦ ⟨_,independent (K i),rfl,?_⟩⟩
    rw [← ok]
    exact sameRows (K i)
  obtain ⟨_,out,proof⟩ := prog
  choose r H enc ok using proof
  exact ⟨r,H,actCongr out enc,ok⟩

theorem shiftCode (data : SP E (fun i ↦ (D i).input))
    (key : SP E (fun i ↦ .integerVector (h i))) :
    SP E (fun i ↦ .integerVector (shift (D i).a (D i).b (D i).c 1 (h i))) := by
  have first := key.entry (j := fun _ ↦ 0) (Run.zero E)
  have second := key.entry (j := fun _ ↦ 1) (Run.one E)
  have third := key.entry (j := fun _ ↦ 2) (Run.const E 2)
  have r := first.subQ second
  have s := second.subQ third
  refine data.snd.fst.len.vector fun _ l j ↦ ?_
  have a := (data.snd.fst.pull l).entry j
  have b := (data.snd.snd.fst.pull l).entry j
  have c := (data.snd.snd.snd.fst.pull l).entry j
  refine ((c.addQ ((r.pull l).mulQ a)).addQ ((s.pull l).mulQ b)).congr fun i ↦ ?_
  simp [shift]

theorem call {r : Ω → ℕ} {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {L : ∀ i, Labelling.{0} (p i)} {γ : ∀ i, Fin (n i) → (L i).G} {a : ∀ i, (L i).G}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (D i).input))
    (key : Binary src (fun i ↦ .integerVector (h i)))
    (lab : Binary src (fun i ↦ (L i).input))
    (tags : Binary src (fun i ↦ .labels (L i).e (γ i)))
    (rhs : Binary src (fun i ↦ .groupIndex (L i).e (a i)))
    (mat : Binary src (fun i ↦ .integerMatrix (H i))) :
    Binary src (fun i ↦ (request (D i) (h i) (L i) (γ i) (a i) (H i)).input (D i).I (-(D i).w)) := by
  have labels := lab.fst.pair (tags.pair rhs)
  have costs : Binary src (fun i ↦ .integerVector (-(D i).w)) := by
    refine Binary.map seed data fun _ z ↦ ?_
    exact negProgram z.snd.snd.snd.snd.snd
  have right : Binary src (fun i ↦ .integerVector
      (H i *ᵥ shift (D i).a (D i).b (D i).c 1 (h i))) := by
    refine Binary.map seed (mat.pair (data.pair key)) fun _ x ↦ ?_
    exact x.fst.matrixVecZ (shiftCode (D := D) (h := h) x.snd.fst x.snd.snd)
  have no : Binary src (fun _ ↦ .bit false) := Act.bool seed.fst false
  exact seed.pair ((mat.pair right).pair
    (no.pair (labels.pair (data.snd.snd.snd.snd.fst.pair costs))))

end SitePricing
end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open scoped Classical

variable {n k p : ℕ}

open TrimodularIP.Margin TrimodularIP.Program SitePricing

theorem siteOracle :
    ∀ {Ω : Type} {src : Ω → Value} {g : ℕ} {n k p : Ω → ℕ}
      {D : ∀ i, Site (n i) (k i)} {h : Ω → Fin 3 → ℤ}
      {L : ∀ i, Labelling.{0} (p i)}
      {γ : ∀ i, Fin (n i) → (L i).G} {a : ∀ i, (L i).G},
      BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
      BitData src (fun i ↦ (D i).input) → BitData src (fun i ↦ .integerVector (h i)) →
      BitData src (fun i ↦ (L i).input) → BitData src (fun i ↦ .labels (L i).e (γ i)) →
      BitData src (fun i ↦ .groupIndex (L i).e (a i)) →
      (∀ i, (D i).Valid) → (∀ i, (L i).m ≤ g) →
      ∃ r : ∀ i, Site.Result (n i), BitData src (fun i ↦ (r i).input) ∧
        ∀ i, (D i).Optimal (h i) (fun x ↦ Gain.label (γ i) x = a i) (r i) := by
  intro Ω src g n k p D h L γ a seed arg val lab tags target valid order
  have one : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp seed
  have input := bitData_iff.mp arg
  obtain ⟨r,H,mat,cert⟩ := equations (D := D) one input
  let J := fun i ↦ request (D i) (h i) (L i) (γ i) (a i) (H i)
  have enc := call (L := L) (D := D) (γ := γ) (h := h) (H := H) (a := a)
    one input (bitData_iff.mp val) (bitData_iff.mp lab) (bitData_iff.mp tags) (bitData_iff.mp target) mat
  have solve : Procedure src (fun i ↦ (J i).optimal (D i).I (-(D i).w)) := by
    obtain ⟨q,d,e,run⟩ := regularBase 1 g
    exact Procedure.pre ⟨q,d,e,fun i ↦ run (J i)
      (ready (valid i) (h i) (L i) (γ i) (a i) (order i) (cert i)) (D i).I (-(D i).w)⟩ enc
  have eq (i x) : (J i).feasible (D i).I x ↔
      (D i).accepts (h i) x ∧ Gain.label (γ i) x = a i :=
    SitePricing.feasible (valid i) (h i) (L i) (γ i) (a i) (cert i) x
  have run : Procedure src (fun i out ↦ ∃ res : Site.Result (n i), out = res.input ∧
      (D i).Optimal (h i) (fun x ↦ Gain.label (γ i) x = a i) res) := by
    refine StepCode.dispatch (Y := fun i ↦ Fin (n i) → ℤ)
      (pack := fun _ ↦ Value.integerVector) solve ?_ ?_
    · intro Ξ π x code good
      have yes : Binary src (fun _ ↦ .bit true) := Act.bool one.fst true
      refine ((yes.pull π).pair code).result fun i ↦ ⟨⟨true,x i⟩,rfl,?_⟩
      have accepted := (eq _ _).mp (good i).1
      refine ⟨⟨fun _ ↦ ⟨x i,accepted⟩,fun _ ↦ rfl⟩,fun _ ↦ accepted.1,
        fun _ ↦ accepted.2,fun y hy ha ↦ ?_⟩
      apply neg_le_neg_iff.mp
      rw [← neg_dotProduct,← neg_dotProduct]
      exact (good i).2 y ((eq _ _).mpr ⟨hy,ha⟩)
    intro Ξ π missing
    have no : Binary src (fun _ ↦ .bit false) := Act.bool one.fst false
    have zero : Binary src (fun i ↦ .integerVector (0 : Fin (n i) → ℤ)) := by
      refine Binary.map one input fun _ u ↦ u.snd.fst.len.vector fun F _ _ ↦ ?_
      exact (Run.zeroQ F).congr fun _ ↦ by simp
    refine ((no.pair zero).pull π).result fun i ↦ ⟨⟨false,0⟩,rfl,?_⟩
    have bad x hx ha : False := missing i ⟨x,(eq _ _).mpr ⟨hx,ha⟩⟩
    exact ⟨⟨fun h ↦ (by cases h),fun ⟨x,hx,ha⟩ ↦ (bad x hx ha).elim⟩,fun h ↦ (by cases h),
      fun h ↦ (by cases h),fun x hx ha ↦ (bad x hx ha).elim⟩
  obtain ⟨_,program,proof⟩ := Procedure.iff_binary.mp run
  choose res code ok using proof
  exact ⟨res,bitData_iff.mpr (program.congr code),ok⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! A query family indexed by all valid sites fixes one deterministic choice
of optimizer, including when several words have the same profit. -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open scoped Classical

variable {n k p : ℕ}

namespace SitePricing

open TrimodularIP.Margin TrimodularIP.Program

private structure Query where
  n : ℕ
  k : ℕ
  D : Site n k
  h : Fin 3 → ℤ
  valid : D.Valid

private def source (i : Query) :=
  Value.pair (Seed.seed true) (.pair i.D.input (.integerVector i.h))

private def trivial : Labelling.{0} 0 := FactorTable.basis 0 1 (by decide)

open private constant from GroupOptimization.DeltaModularIP.Shared.Gain.Complement

private theorem universal : ∃ r : ∀ i : Query, Site.Result i.n,
    Binary source (fun i ↦ (r i).input) ∧
    ∀ i : Query, i.D.Optimal i.h (fun _ ↦ True) (r i) := by
  have arg : Binary source source := Binary.arg _ _
  have lab : Binary source (fun _ ↦ trivial.input) :=
    Binary.map arg.fst arg.fst fun _ _ ↦ constant _
  have tags : Binary source (fun i ↦ .labels trivial.e (0 : Fin i.n → trivial.G)) := by
    refine Binary.map arg.fst arg.snd.fst fun _ d ↦ d.snd.fst.len.vec fun F _ _ ↦ ?_
    exact Run.const F (trivial.e.symm 0).val
  obtain ⟨r,code,ok⟩ := siteOracle (D := Query.D) (h := Query.h) (g := trivial.m)
    (L := fun _ ↦ trivial) (γ := fun _ ↦ 0) (a := fun _ ↦ trivial.r)
    (bitData_iff.mpr arg.fst) (bitData_iff.mpr arg.snd.fst) (bitData_iff.mpr arg.snd.snd)
    (bitData_iff.mpr lab) (bitData_iff.mpr tags) (bitData_iff.mpr lab.snd.snd)
    Query.valid (fun _ ↦ le_rfl)
  have eq (i : Query) : (fun x ↦ Gain.label (0 : Fin i.n → trivial.G) x = trivial.r) =
      (fun _ ↦ True) := by
    funext x
    apply propext
    exact iff_true_intro (by change Gain.label (0 : Fin i.n → trivial.G) x = 0; simp [Gain.label])
  exact ⟨r,bitData_iff.mp code,fun i ↦ eq i ▸ ok i⟩

end SitePricing

open TrimodularIP.Margin SitePricing

/-- A single choice of an unmarked maximizer works in every family of queries. -/
theorem plainSiteOracle :
    ∃ select : Site.Selector,
      (∀ {n k : ℕ} (D : Site n k) (h : Fin 3 → ℤ), D.Valid →
        D.Optimal h (fun _ ↦ True) (select D h)) ∧
      ∀ {Ω : Type} {src : Ω → Value} {n k : Ω → ℕ}
        {D : ∀ i, Site (n i) (k i)} {h : Ω → Fin 3 → ℤ},
        BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
        BitData src (fun i ↦ (D i).input) → BitData src (fun i ↦ .integerVector (h i)) →
        (∀ i, (D i).Valid) → BitData src (fun i ↦ (select (D i) (h i)).input) := by
  obtain ⟨r,code,ok⟩ := universal
  let chooseWord : Site.Selector := fun {n k} D h ↦
    if v : D.Valid then r ⟨n,k,D,h,v⟩ else ⟨false,0⟩
  refine ⟨chooseWord,?_,?_⟩
  · intro n k D h v
    simpa only [chooseWord,dite_eq_left v] using ok ⟨n,k,D,h,v⟩
  intro Ω src n k D h seed data key valid
  let query (i : Ω) : Query := ⟨n i,k i,D i,h i,valid i⟩
  have arg : Binary src (fun i ↦ source (query i)) :=
    (bitData_iff.mp seed).pair ((bitData_iff.mp data).pair (bitData_iff.mp key))
  refine bitData_iff.mpr ((arg.seq (code.pull query)).congr fun i ↦ ?_)
  simp only [chooseWord,dite_eq_left (valid i),query]

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Branching on the sites at which the unmarked choice needs correction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

def SelGood (select : Site.Selector) : Prop :=
  ∀ {n k : ℕ} (D : Site n k) (h : Fin 3 → ℤ), D.Valid →
    D.Optimal h (fun _ ↦ True) (select D h)

namespace Farm

variable {n s : ℕ} (F : Farm n s)

abbrev Boxes := ∀ i, Box (F.N i)

def restrict (I : F.Boxes) : Farm n s :=
  { F with site := fun i ↦ { F.site i with I := I i } }

def baseline (select : Site.Selector) (h : Fin n → ℤ) : F.Word :=
  fun i ↦ (select (F.site i) (place (F.path i) h)).x

structure Narrows (I : F.Boxes) (g : ℕ) : Prop where
  inside : ∀ i x, (I i).Contains x → (F.site i).I.Contains x
  few : ∃ S : Finset (Fin s), S.card < g ∧
    (∀ i ∉ S, I i = (F.site i).I) ∧ ∀ i ∈ S, (I i).lower = (I i).upper

def CoversMarks {H : Type} [AddCommGroup H] (γ : ∀ i, Fin (F.N i) → H)
    {m : ℕ} (I : Fin m → F.Boxes) : Prop :=
  ∀ (select : Site.Selector), SelGood select →
  ∀ h x, F.accepts h x → ∃ j : Fin m,
    let R := F.restrict (I j)
    let y := R.baseline select h
    R.accepts h y ∧ F.gain γ y = F.gain γ x ∧ F.price x ≤ F.price y

end Farm

def FarmExceptions : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {g : ℕ} {n s p B : Ω → ℕ}
    {F : ∀ i, Farm (n i) (s i)} {L : ∀ i, Labelling.{0} (p i)}
    {γ : ∀ i j, Fin ((F i).N j) → (L i).G},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (F i).input) → BitData src (fun i ↦ .idx (B i)) →
    BitData src (fun i ↦ (L i).input) →
    BitData src (fun i ↦ .vec (s i) fun j ↦ .labels (L i).e (γ i j)) →
    (∀ i, (F i).Valid) → (∀ i, (F i).Limits (B i)) → (∀ i, (L i).m ≤ g) →
    ∃ (m : Ω → ℕ) (I : ∀ i, Fin (m i) → (F i).Boxes),
      BitData src (fun i ↦ .idx (m i)) ∧
      BitData src (fun i ↦ .vec (m i) fun j ↦ ((F i).restrict (I i j)).input) ∧
      (∀ i j, (F i).Narrows (I i j) g) ∧ ∀ i, (F i).CoversMarks (γ i) (I i)

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Restriction of site boxes and a short representation of the mark difference -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Finset
variable {n k s g : ℕ} {F : Farm n s} {I : F.Boxes}

namespace Farm.Narrows

theorem accepts (hn : F.Narrows I g) {h x} (ha : (F.restrict I).accepts h x) :
    F.accepts h x :=
  fun i ↦ ⟨hn.inside i _ (ha i).1,(ha i).2⟩

theorem valid (_ : F.Narrows I g) (hv : F.Valid) : (F.restrict I).Valid := hv

theorem limits (hn : F.Narrows I g) {B : ℕ} (hl : F.Limits B) :
    (F.restrict I).Limits B :=
  fun h x ha ↦ hl h x (hn.accepts ha)

theorem packed (_ : F.Narrows I g) {q : ℕ} (hp : F.Packed q) : (F.restrict I).Packed q := hp

end Farm.Narrows

namespace Exc

variable {H : Type} [AddCommGroup H]

/-- The successive partial sums of a minimal representation are distinct and nonzero. -/
theorem short [Fintype H] (v : Fin s → H) :
    ∃ S : Finset (Fin s), S.card < Fintype.card H ∧ ∑ i ∈ S, v i = ∑ i, v i := by
  let A := univ.filter (fun S : Finset (Fin s) ↦ ∑ i ∈ S, v i = ∑ i, v i)
  obtain ⟨S,hs,least⟩ := exists_min_image A card
    (show A.Nonempty from ⟨univ,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  have eq := (mem_filter.mp hs).2
  have diff (U V : Finset (Fin s)) (sub : U ⊂ V) (le : V ⊆ S) :
      ∑ i ∈ U, v i ≠ ∑ i ∈ V, v i := by
    intro same
    have ne : (V \ U).Nonempty := sdiff_nonempty.mpr sub.2
    have small : S \ (V \ U) ⊂ S := by
      refine ⟨sdiff_subset,fun rev ↦ ?_⟩
      obtain ⟨x,hx⟩ := ne
      exact (mem_sdiff.mp (rev (le (mem_sdiff.mp hx).1))).2 hx
    apply (card_lt_card small).not_ge
    apply least
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [sum_sdiff_eq_sub (sdiff_subset.trans le),sum_sdiff_eq_sub sub.1,same,sub_self,sub_zero,eq]⟩
  let P := fun i ↦ S.filter (· ≤ i)
  have inc {i j} (hj : j ∈ S) (lt : i < j) : P i ⊂ P j := by
    refine ⟨fun l hl ↦ ?_,fun rev ↦ lt.not_ge ?_⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hl).1,(mem_filter.mp hl).2.trans lt.le⟩
    exact (mem_filter.mp (rev (mem_filter.mpr ⟨hj,le_rfl⟩))).2
  let b := fun i ↦ ∑ j ∈ P i, v j
  have inj : Set.InjOn b S := by
    intro i hi j hj h
    rcases lt_trichotomy i j with l | e | l
    · exact (diff _ _ (inc hj l) (filter_subset _ _) h).elim
    · exact e
    · exact (diff _ _ (inc hi l) (filter_subset _ _) h.symm).elim
  have sub : S.image b ⊂ univ := by
    refine ⟨subset_univ _,fun rev ↦ ?_⟩
    obtain ⟨i,hi,zero⟩ := mem_image.mp (rev (mem_univ (0 : H)))
    have e : ∅ ⊂ P i := empty_ssubset.mpr ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩
    exact diff _ _ e (filter_subset _ _) (by rw [sum_empty]; exact zero.symm)
  exact ⟨S,by simpa only [card_image_of_injOn inj, card_univ] using card_lt_card sub,eq⟩

end Exc
end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Correcting only the terms of a short subsum -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Exc
open Finset

variable {n k s B g m : ℕ} {H : Type} [AddCommGroup H] {F : Farm n s}

structure Guess (s : ℕ) (H : Type) where
  sites : Finset (Fin s)
  h : Fin s → Fin 3 → ℤ
  a : Fin s → H

def Complete (B g : ℕ) (G : Fin m → Guess s H) : Prop :=
  ∀ (S : Finset (Fin s)) (h : Fin s → Fin 3 → ℤ) (a : Fin s → H),
    S.card < g → (∀ i j, |h i j| ≤ (B:ℤ)) →
    ∃ j, (G j).sites = S ∧ ∀ i ∈ S, (G j).h i = h i ∧ (G j).a i = a i

def fixed (D : Site n k) (r : Site.Result n) (active : Prop)
    (inside : r.yes = true → D.I.Contains r.x) : Box n :=
  if e : active ∧ r.yes = true then
    ⟨r.x,r.x,fun i ↦ ⟨(D.I.bounds i).1.trans (inside e.2 i).1,le_rfl,
      (inside e.2 i).2.trans (D.I.bounds i).2.2⟩⟩
  else D.I

theorem unchanged {D : Site n k} {r : Site.Result n} {active : Prop}
    {inside : r.yes = true → D.I.Contains r.x} (e : ¬(active ∧ r.yes = true)) :
    fixed D r active inside = D.I := dite_eq_right e

theorem rigid {D : Site n k} {r : Site.Result n} {active : Prop}
    {inside : r.yes = true → D.I.Contains r.x} (e : active ∧ r.yes = true) :
    (fixed D r active inside).lower = r.x ∧ (fixed D r active inside).upper = r.x := by
  simp [fixed,e]

variable {γ : ∀ i, Fin (F.N i) → H} {G : Guess s H}
  {r : ∀ i, Site.Result (F.N i)}

def Answers (F : Farm n s) (γ : ∀ i, Fin (F.N i) → H) (G : Guess s H)
    (r : ∀ i, Site.Result (F.N i)) : Prop :=
  ∀ i, (F.site i).Optimal (G.h i) (fun x ↦ Gain.label (γ i) x = G.a i) (r i)

def boxes (ok : Answers F γ G r) : F.Boxes :=
  fun i ↦ fixed (F.site i) (r i) (i ∈ G.sites) fun a ↦ ((ok i).accepts a).1

theorem narrows (ok : Answers F γ G r) (bound : G.sites.card < g) :
    F.Narrows (boxes ok) g := by
  constructor
  · intro i x hx
    by_cases e : i ∈ G.sites ∧ (r i).yes = true
    · have eq : x = (r i).x := by
        funext j
        have p := hx j
        simp only [boxes,rigid e |>.1,rigid e |>.2] at p
        exact le_antisymm p.2 p.1
      exact eq.symm ▸ ((ok i).accepts e.2).1
    simpa only [boxes,unchanged e] using hx
  · exact ⟨_,lt_of_le_of_lt (card_filter_le G.sites (fun i ↦ (r i).yes = true)) bound,
      fun i hi ↦ unchanged (fun h ↦ hi (mem_filter.mpr h)),
      fun i hi ↦ by simp [boxes,fixed,(mem_filter.mp hi).1,(mem_filter.mp hi).2]⟩

theorem pick {select : Site.Selector} (sel : SelGood select) {D : Site n k}
    (valid : D.Valid) {h : Fin 3 → ℤ} {x : Fin n → ℤ} (hx : D.accepts h x) :
    D.accepts h (select D h).x ∧ D.w ⬝ᵥ x ≤ D.w ⬝ᵥ (select D h).x := by
  have opt := sel D h valid
  exact ⟨opt.accepts (opt.iff_exists.mpr ⟨x,hx,trivial⟩),opt.best x hx trivial⟩

theorem localWin {select : Site.Selector} (sel : SelGood select) (valid : F.Valid)
    (ok : Answers F γ G r) {h x} (hx : F.accepts h x) (i : Fin s)
    (hit : i ∈ G.sites → G.h i = place (F.path i) h ∧ G.a i = Gain.label (γ i) (x i)) :
    let R := F.restrict (boxes ok)
    let u := place (F.path i) h
    let y := R.baseline select h i
    (R.site i).accepts u y ∧
    (F.site i).w ⬝ᵥ x i ≤ (F.site i).w ⬝ᵥ y ∧
    Gain.label (γ i) y = if i ∈ G.sites then Gain.label (γ i) (x i)
      else Gain.label (γ i) (F.baseline select h i) := by
  intro R u y
  by_cases hi : i ∈ G.sites
  · obtain ⟨he,ae⟩ := hit hi
    have ha : (F.site i).accepts (G.h i) (x i) := he.symm ▸ hx i
    have yes := (ok i).iff_exists.mpr ⟨x i,ha,ae.symm⟩
    have lo : (R.site i).I.lower = (r i).x := by simp [R,Farm.restrict,boxes,fixed,hi,yes]
    have up : (R.site i).I.upper = (r i).x := by simp [R,Farm.restrict,boxes,fixed,hi,yes]
    have yes' := (ok i).accepts yes
    rw [he] at yes'
    have own : (R.site i).accepts u (r i).x :=
      ⟨fun j ↦ by rw [lo,up]; exact ⟨le_rfl,le_rfl⟩,yes'.2⟩
    have live : (R.site i).accepts u y := (pick (D := R.site i) sel (valid i) own).1
    have eq : y = (r i).x := by
      funext j
      have h' := live.1 j
      rw [lo,up] at h'
      exact le_antisymm h'.2 h'.1
    refine ⟨live,?_⟩
    rw [eq,ite_eq_left hi]
    exact ⟨(ok i).best _ ha ae.symm,((ok i).mark yes).trans ae⟩
  have eq : R.site i = F.site i := by
    have old : boxes ok i = (F.site i).I := unchanged (fun z ↦ hi z.1)
    change { F.site i with I := boxes ok i } = _
    rw [old]
  have ey : y = F.baseline select h i := congrArg (fun D ↦ (select D u).x) eq
  rw [eq,ey,ite_eq_right hi]
  exact ⟨(pick sel (valid i) (hx i)).1,(pick sel (valid i) (hx i)).2,rfl⟩

theorem covers [Fintype H] (hv : F.Valid) (lim : F.Limits B) (size : Fintype.card H ≤ g)
    {A : Fin m → Guess s H} (all : Complete B g A)
    {wins : Fin m → ∀ i, Site.Result (F.N i)} (ok : ∀ j, Answers F γ (A j) (wins j)) :
    F.CoversMarks γ (fun j ↦ boxes (ok j)) := by
  intro select sel h x hx
  let u := fun i ↦ place (F.path i) h
  let a := fun i ↦ Gain.label (γ i) (x i)
  let b := fun i ↦ Gain.label (γ i) (F.baseline select h i)
  obtain ⟨S,small,eq⟩ := short (fun i ↦ a i - b i)
  have bounds (i j) : |u i j| ≤ (B:ℤ) := by
    unfold u place
    split
    · simp
    · rename_i t z _
      unfold Stable.Box.act
      split <;> simpa using lim h x hx t
  obtain ⟨j,sites,keys⟩ := all S u a (small.trans_le size) bounds
  have good (i) := localWin sel hv (ok j) hx i (fun hi ↦ keys i (sites ▸ hi))
  refine ⟨j,fun i ↦ (good i).1,?_,sum_le_sum (fun i _ ↦ (good i).2.1)⟩
  unfold Farm.gain
  rw [← sub_add_cancel (∑ i, Gain.label (γ i) ((F.restrict (boxes (ok j))).baseline select h i))
      (∑ i, b i),← sum_sub_distrib]
  suffices he : ∑ i, (Gain.label (γ i) ((F.restrict (boxes (ok j))).baseline select h i) - b i) =
      ∑ i ∈ S, (a i - b i) by
    rw [he,eq,sum_sub_distrib,sub_add_cancel]
  symm
  refine sum_subset_zero_on_sdiff (subset_univ S) ?_ ?_
  · intro i hi
    have no : i ∉ (A j).sites := sites.symm ▸ (mem_sdiff.mp hi).2
    exact sub_eq_zero.mpr ((good i).2.2.trans (ite_eq_right no))
  · intro i hi
    have yes : i ∈ (A j).sites := sites.symm ▸ hi
    exact congrArg (· - b i) ((good i).2.2.trans (ite_eq_left yes)).symm

end Exc
end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Enumerating bounded sets of triples of heights with one prescribed group value -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Exc
open Graphic.Grid Finset
open Stable (Numbering smallSet)
variable {s B p g : ℕ} {L : Labelling.{0} p}

abbrev side (B : ℕ) := B + B + 1
abbrev width (B m : ℕ) := side B * side B * side B * m

def coord (B : ℕ) (j : Fin (side B)) : ℤ := (j.val : ℤ) - B

def heights (B m : ℕ) (t : Fin (width B m)) : Fin 3 → ℤ :=
  ![coord B (row (row (row t))),coord B (col (row (row t))),coord B (col (row t))]

def target (B : ℕ) (L : Labelling.{0} p) (t : Fin (width B L.m)) : L.G :=
  L.e (col t)

theorem encode (L : Labelling.{0} p) (u : Fin 3 → ℤ) (a : L.G) (lim : ∀ j, |u j| ≤ (B:ℤ)) :
    ∃ t : Fin (width B L.m), heights B L.m t = u ∧ target B L t = a := by
  have digit (j) : ∃ x, coord B x = u j := by
    obtain ⟨l,h⟩ := abs_le.mp (lim j)
    refine ⟨⟨(u j + B).toNat,by unfold side; omega⟩,?_⟩
    simp only [coord]; omega
  choose x hx using digit
  refine ⟨pack (pack (pack (x 0) (x 1)) (x 2)) (L.e.symm a),?_,?_⟩
  · funext i
    fin_cases i <;> simp [heights,row_pack,col_pack,hx]
  · simp [target,col_pack]

def options {w : ℕ} (R : Finset (Fin (s*w))) (i : Fin s) :=
  univ.filter (fun j : Fin w ↦ pack i j ∈ R)

def selected (B : ℕ) (L : Labelling.{0} p) (R : Finset (Fin (s * width B L.m))) (i : Fin s) :
    Fin (width B L.m) :=
  ForestCode.prefer ⟨0,by
    have pos : 0 < L.m := (L.e.symm 0).val.zero_le.trans_lt (L.e.symm 0).isLt
    unfold width side
    positivity⟩ (options R i)

def decode (B : ℕ) (L : Labelling.{0} p) (R : Finset (Fin (s * width B L.m))) :
    Guess s L.G where
  sites := univ.filter fun i ↦ (options R i).Nonempty
  h i := heights B L.m (selected B L R i)
  a i := target B L (selected B L R i)

theorem few (R : Finset (Fin (s * width B L.m))) : (decode B L R).sites.card ≤ R.card := by
  refine le_trans (b := (R.image row).card) (card_le_card ?_) card_image_le
  intro i hi
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  exact mem_image.mpr ⟨pack i j,(mem_filter.mp hj).2,row_pack i j⟩

abbrev count (s B m g : ℕ) := (s * width B m + 1) ^ (g-1)

def list (s B g : ℕ) (L : Labelling.{0} p) (j : Fin (count s B L.m g)) : Guess s L.G :=
  decode B L (smallSet (Numbering.fin (s * width B L.m)) (g-1) j)

theorem bound (ord : L.m ≤ g) (j : Fin (count s B L.m g)) :
    (list s B g L j).sites.card < g := by
  have lt := (L.e.symm 0).isLt
  exact lt_of_le_of_lt ((few _).trans (Stable.smallSet_card _ _ _)) (by omega)

theorem complete : Complete B g (list s B g L) := by
  intro S h a card lim
  choose t ht using fun i ↦ encode L (h i) (a i) (lim i)
  let R := S.image (fun i ↦ pack i (t i))
  have opt (i j) : j ∈ options R i ↔ i ∈ S ∧ j = t i := by
    simp only [options,mem_filter,mem_univ,true_and,R,mem_image]
    constructor
    · rintro ⟨l,hl,eq⟩
      have e := congrArg row eq
      have f := congrArg col eq
      rw [row_pack,row_pack] at e
      rw [col_pack,col_pack] at f
      subst l
      exact ⟨hl,f.symm⟩
    rintro ⟨hi,rfl⟩
    exact ⟨i,hi,rfl⟩
  obtain ⟨j,hj⟩ := Stable.smallSet_covers (Numbering.fin _) (g-1) R
    (card_image_le.trans (by omega))
  refine ⟨j,?_⟩
  unfold list
  rw [hj]
  constructor
  · ext i
    change i ∈ univ.filter (fun i ↦ (options R i).Nonempty) ↔ i ∈ S
    simp [Finset.Nonempty,opt]
  · intro i hi
    have eq : selected B L R i = t i := by
      have ne : (options R i).Nonempty := ⟨t i,(opt _ _).mpr ⟨hi,rfl⟩⟩
      exact (opt i _).mp (by
        rw [selected,ForestCode.prefer,dite_eq_left ne]
        exact min'_mem _ _) |>.2
    simp only [decode,eq]
    exact ht i

end Exc
end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Computing the individual instructions of a branch -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Exc

open Graphic.Grid Finset
variable {Ω : Type} {E : Env Ω} {s p B m : Ω → ℕ} {g : ℕ}
  {L : ∀ i, Labelling.{0} (p i)} {j : ∀ i, Fin (s i)}

theorem orderCode (lab : SP E (fun i ↦ (L i).input)) :
    SP E (fun i ↦ .idx (L i).m) := lab.labellingGroup.snd.len

theorem radius (R : SP E (fun i ↦ .idx (B i))) :
    SP E (fun i ↦ .idx (side (B i))) := (R.add R).add (Run.one E)

theorem widthCode (R : SP E (fun i ↦ .idx (B i))) (M : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ .idx (width (B i) (m i))) := by
  have r := radius R
  exact ((r.mul r).mul r).mul M

theorem heightCode {v : ∀ i, Fin (width (B i) (m i))}
    (R : SP E (fun i ↦ .idx (B i))) (M : SP E (fun i ↦ .idx (m i)))
    (key : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .integerVector (heights (B i) (m i) (v i))) := by
  have r := radius R
  have rr := r.mul r
  have all := (rr.mul r).gridRow M key
  have both := rr.gridRow r all
  have x := (r.gridRow r both).castQ.subQ R.castQ
  have y := (r.unpackVertex r both).castQ.subQ R.castQ
  have z := (r.unpackVertex rr all).castQ.subQ R.castQ
  refine (Run.const E 3).vector fun D l t ↦ ?_
  refine ((t.eq (Run.zero D)).ite (x.pull l)
    ((t.eq (Run.one D)).ite (y.pull l) (z.pull l))).congr ?_
  rintro ⟨i,j⟩
  fin_cases j <;> simp [heights,coord] <;> rfl

def command {s p : ℕ} (L : Labelling.{0} p) (G : Guess s L.G) (j : Fin s) : Value :=
  .pair (.bit (decide (j ∈ G.sites))) (.pair (.integerVector (G.h j)) (.groupIndex L.e (G.a j)))

theorem commandCode {u : ∀ i, Fin (count (s i) (B i) (L i).m g)}
    (size : SP E (fun i ↦ .idx (s i))) (R : SP E (fun i ↦ .idx (B i)))
    (lab : SP E (fun i ↦ (L i).input))
    (branch : SP E (fun i ↦ .idx (u i).val))
    (site : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ command (L i) (list (s i) (B i) g (L i) (u i)) (j i)) := by
  let w := fun i ↦ width (B i) (L i).m
  let T := fun i ↦ Stable.smallSet (Stable.Numbering.fin (s i * w i)) (g-1) (u i)
  let v := fun i ↦ selected (B i) (L i) (T i) (j i)
  have M := orderCode (L := L) lab
  have W := widthCode R M
  have bits : SP E (fun i ↦ .mask (T i)) := by
    have code := Stable.smallCode (g-1) (L := fun i ↦ Stable.Numbering.fin (s i * w i))
      (a := u) (size.mul W) branch
    refine code.congr fun i ↦ ?_
    apply congrArg (Value.vec (s i * w i))
    funext y
    exact congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  have mask : SP E (fun i ↦ .mask (options (T i) (j i))) := by
    refine W.mask fun _ l k ↦ ?_
    have test := (bits.pull l).mem (i := fun i : Steps w ↦ pack (j i.1) i.2) ((W.pull l).packIndex
      (i := fun i : Steps w ↦ j i.1) (v := fun i : Steps w ↦ i.2) (site.pull l) k)
    exact test.iff fun _ ↦ by simp [options]
  have live := W.any (R := fun i x ↦ x ∈ options (T i) (j i)) fun _ l t ↦ (mask.pull l).mem t
  have key : SP E (fun i ↦ .idx (v i).val) :=
    ForestCode.preferCode (x := fun i ↦ ⟨0,by
      have pos : 0 < (L i).m := Nat.zero_le _ |>.trans_lt ((L i).e.symm 0).isLt
      unfold width side
      positivity⟩) (Run.zero E) mask
  refine (live.iff ?_).both ((heightCode (v := v) R M key).both (Q := fun _ _ ↦ True) ?_)
  · intro i
    exact ⟨fun h ↦ mem_filter.mpr ⟨mem_univ _,h⟩,fun h ↦ (mem_filter.mp h).2⟩
  · have r := radius R
    refine (M.unpackVertex ((r.mul r).mul r) key).congr fun i ↦ ?_
    change Value.idx (col (v i)).val = Value.idx ((L i).e.symm (target (B i) (L i) (v i))).val
    rw [target,Equiv.symm_apply_apply]

end Exc
end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Solving the marked local queries and changing only successful boxes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Exc

open TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {s p n : Ω → ℕ} {g : ℕ}
  {F : ∀ i, Farm (n i) (s i)} {L : ∀ i, Labelling.{0} (p i)}
  {γ : ∀ i j, Fin ((F i).N j) → (L i).G}
  {G : ∀ i, Guess (s i) (L i).G}

theorem replaceCode {E : Env Ω} {k : Ω → ℕ} {D : ∀ i, Site (n i) (k i)}
    {r : ∀ i, Site.Result (n i)} {P : Ω → Prop} [DecidablePred P]
    (ok : ∀ i, (r i).yes = true → (D i).I.Contains (r i).x)
    (data : SP E (fun i ↦ (D i).input))
    (active : SP E (fun i ↦ .bit (decide (P i))))
    (answer : SP E (fun i ↦ (r i).input)) :
    SP E (fun i ↦ ({ D i with I := fixed (D i) (r i) (P i) (ok i) } : Site _ _).input) := by
  have pin := active.conj answer.fst.holds
  have b := data.snd.snd.snd.snd
  have box : SP E (fun i ↦ (fixed (D i) (r i) (P i) (ok i)).input) := by
    refine (pin.ite (answer.snd.both answer.snd) b.fst).congr fun i ↦ ?_
    by_cases h : P i ∧ (r i).yes = true <;> simp [fixed,h,Box.input]
  exact data.fst.both (data.snd.fst.both (data.snd.snd.fst.both
    (data.snd.snd.snd.fst.both (box.both b.snd))))

theorem applyBranch (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (F i).input))
    (lab : Binary src (fun i ↦ (L i).input))
    (tags : Binary src (fun i ↦ .vec (s i) fun j ↦ .labels (L i).e (γ i j)))
    (cmd : Binary src (fun i ↦ .vec (s i) (command (L i) (G i))))
    (hv : ∀ i, (F i).Valid) (ord : ∀ i, (L i).m ≤ g) :
    ∃ (r : ∀ i j, Site.Result ((F i).N j)) (ok : ∀ i, Answers (F i) (γ i) (G i) (r i)),
      Binary src (fun i ↦ ((F i).restrict (boxes (ok i))).input) := by
  let loc := fun i : Steps s ↦ Value.pair (src i.1) (.idx i.2.val)
  let key := Binary.arg (fun i : Steps s ↦ src i.1) (fun i ↦ .idx i.2.val)
  have one : Binary loc (fun _ ↦ Seed.seed true) := key.fst.seq (seed.pull Sigma.fst)
  have D : Binary loc (fun i ↦ ((F i.1).site i.2).input) :=
    Binary.map one ((key.fst.seq (data.snd.fst.pull Sigma.fst)).pair key.snd) fun _ x ↦
      x.fst.get (i := fun i ↦ i.2) x.snd
  have instruction : Binary loc (fun i ↦ command (L i.1) (G i.1) i.2) :=
    Binary.map one ((key.fst.seq (cmd.pull Sigma.fst)).pair key.snd) fun _ x ↦
      x.fst.get (i := fun i ↦ i.2) x.snd
  have marks : Binary loc (fun i ↦ .labels (L i.1).e (γ i.1 i.2)) :=
    Binary.map one ((key.fst.seq (tags.pull Sigma.fst)).pair key.snd) fun _ x ↦
      x.fst.get (i := fun i ↦ i.2) x.snd
  obtain ⟨r,run,cert⟩ := siteOracle (g := g)
    (D := fun i : Steps s ↦ (F i.1).site i.2) (h := fun i ↦ (G i.1).h i.2)
    (L := fun i ↦ L i.1) (γ := fun i ↦ γ i.1 i.2) (a := fun i ↦ (G i.1).a i.2)
    (bitData_iff.mpr one) (bitData_iff.mpr D) (bitData_iff.mpr instruction.snd.fst)
    (bitData_iff.mpr (key.fst.seq (lab.pull Sigma.fst))) (bitData_iff.mpr marks)
    (bitData_iff.mpr instruction.snd.snd) (fun i ↦ hv _ _) (fun i ↦ ord _)
  let wins := fun i j ↦ r ⟨i,j⟩
  have ok (i) : Answers (F i) (γ i) (G i) (wins i) := fun j ↦ cert ⟨i,j⟩
  have size : Binary src (fun i ↦ .idx (s i)) := Binary.map seed tags fun _ d ↦ d.len
  refine ⟨wins,ok,data.fst.pair (Binary.pair ?_ data.snd.snd)⟩
  refine Binary.tab (v := fun i j ↦ (((F i).restrict (boxes (ok i))).site j).input) size ?_
  refine Binary.map one (D.pair (instruction.fst.pair (bitData_iff.mp run))) fun _ x ↦ ?_
  exact replaceCode (D := fun i ↦ (F i.1).site i.2) (r := r)
    (P := fun i ↦ i.2 ∈ (G i.1).sites)
    (fun i e ↦ ((cert i).accepts e).1) x.fst x.snd.fst x.snd.snd

end Exc
end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Exception branches preserving every attainable mark at no loss -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open TrimodularIP.Margin Exc

private theorem tableCode {Ω : Type} {E : Env Ω} {s B p : Ω → ℕ} {g : ℕ}
    {L : ∀ i, Labelling.{0} (p i)} {j : ∀ i, Fin (Exc.count (s i) (B i) (L i).m g)}
    (size : SP E (fun i ↦ .idx (s i))) (R : SP E (fun i ↦ .idx (B i)))
    (lab : SP E (fun i ↦ (L i).input)) (key : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .vec (s i) (command (L i) (Exc.list (s i) (B i) g (L i) (j i)))) := by
  refine size.vec fun D l site ↦ ?_
  exact commandCode (E := D) (s := fun i ↦ s i.1) (B := fun i ↦ B i.1)
    (p := fun i ↦ p i.1) (g := g) (L := fun i ↦ L i.1) (u := fun i ↦ j i.1)
    (j := fun i ↦ i.2) (size.pull l) (R.pull l) (lab.pull l) (key.pull l) site

theorem farmExceptions : FarmExceptions := by
  intro Ω src g n s p B F L γ seed data bound labels tags hv hl order
  have one : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp seed
  have arg := bitData_iff.mp data
  have lab := bitData_iff.mp labels
  have radius := bitData_iff.mp bound
  let m := fun i ↦ Exc.count (s i) (B i) (L i).m g
  let A := fun i ↦ Exc.list (s i) (B i) g (L i)
  have size : Binary src (fun i ↦ .idx (s i)) :=
    Binary.map one arg.snd.fst fun _ u ↦ u.len
  have count : Binary src (fun i ↦ .idx (m i)) := by
    refine Binary.map one (size.pair (radius.pair lab)) fun _ u ↦ ?_
    exact Stable.smallCount (g-1) (u.fst.mul (widthCode u.snd.fst (orderCode (L := L) u.snd.snd)))
  let branch := fun i : Steps m ↦ Value.pair (src i.1) (.idx i.2.val)
  let key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have start : Binary branch (fun _ ↦ Seed.seed true) := key.fst.seq (one.pull Sigma.fst)
  have large := key.fst.seq ((size.pair (radius.pair lab)).pull Sigma.fst)
  have cmds : Binary branch (fun i ↦ .vec (s i.1) (command (L i.1) (A i.1 i.2))) := by
    refine Binary.map start (large.pair key.snd) fun _ u ↦ ?_
    exact tableCode (Ω := Steps m) (s := fun i ↦ s i.1) (B := fun i ↦ B i.1)
      (p := fun i ↦ p i.1) (g := g) (L := fun i ↦ L i.1) (j := fun i ↦ i.2)
      u.fst.fst u.fst.snd.fst u.fst.snd.snd u.snd
  obtain ⟨r,ok,code⟩ := applyBranch (g := g) (src := branch)
    (F := fun i : Steps m ↦ F i.1) (L := fun i ↦ L i.1) (γ := fun i ↦ γ i.1)
    (G := fun i ↦ A i.1 i.2) start (key.fst.seq (arg.pull Sigma.fst))
    (key.fst.seq (lab.pull Sigma.fst)) (key.fst.seq ((bitData_iff.mp tags).pull Sigma.fst)) cmds
    (fun i ↦ hv i.1) (fun i ↦ order i.1)
  let I := fun i j ↦ boxes (ok ⟨i,j⟩)
  refine ⟨m,I,bitData_iff.mpr count,bitData_iff.mpr (Binary.tab
    (v := fun i j ↦ ((F i).restrict (I i j)).input) count code),?_,?_⟩
  · exact fun i j ↦ narrows (ok ⟨i,j⟩) (Exc.bound (order i) j)
  · intro i
    have card : Fintype.card (L i).G ≤ g := by
      rw [Fintype.card_congr (L i).e.symm,Fintype.card_fin]
      exact order i
    exact covers (γ := γ i) (hv i) (hl i) card (A := A i) complete
      (wins := fun j ↦ r ⟨i,j⟩) (fun j ↦ ok ⟨i,j⟩)

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Pairing opposite layers of common height totals -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix

def slice (N : ℕ) (a : ℤ) (j : Fin N) := (a + j.val) / N

def center {t : ℕ} (N : ℕ) (h : Fin t → ℤ) (j : Fin N) (i : Fin t) :=
  slice N (h i) j + slice N (h i) j.rev

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Reflected layers, signs, and rounding intervals -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset

variable {N t : ℕ} {a b l u : ℤ}

theorem slice_spec (a : ℤ) (j : Fin N) :
    slice N a j * N ≤ a + j.val ∧ a + j.val < (slice N a j + 1) * N := by
  have pos : (0:ℤ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  exact ⟨(Int.le_ediv_iff_mul_le pos).mp le_rfl,lt_of_not_ge fun h ↦
    (show ¬ slice N a j + 1 ≤ slice N a j by omega) ((Int.le_ediv_iff_mul_le pos).mpr h)⟩

private theorem pos_of_index (j : Fin N) : (0:ℤ) < N := by
  exact_mod_cast Nat.zero_lt_of_lt j.isLt

private theorem reverse_val (j : Fin N) : (j.val:ℤ) + j.rev.val = N - (1:ℤ) := by
  have := j.isLt
  simp only [Fin.val_rev]
  omega

/-- Negating the total exchanges the two members of the pair. -/
theorem slice_neg (a : ℤ) (j : Fin N) : slice N (-a) j = -slice N a j.rev := by
  obtain ⟨l,u⟩ := slice_spec a j.rev
  have e := reverse_val j
  have pos := pos_of_index j
  apply le_antisymm
  · have h : ¬ -slice N a j.rev + 1 ≤ slice N (-a) j := by
      intro k
      have le := (Int.le_ediv_iff_mul_le pos).mp k
      linarith
    omega
  apply (Int.le_ediv_iff_mul_le pos).mpr
  linarith

theorem slice_zero (j : Fin N) : slice N 0 j = 0 := by
  have le : (j.val : ℤ) < N := by exact_mod_cast j.isLt
  simpa [slice] using Int.ediv_eq_zero_of_lt (Int.natCast_nonneg j.val) le

theorem place_center (A : Placement t) (h : Fin t → ℤ) (j : Fin N) :
    place A (center N h j) = center N (place A h) j := by
  funext i
  rcases hx : A i with _ | ⟨v,s⟩
  · simp [place,center,hx,slice_zero]
  cases s <;> simp [place,center,hx,Stable.Box.act,slice_neg]

theorem sum_rev {G : Type} [AddCommMonoid G] (f : Fin N → G) :
    (∑ j : Fin N, f j.rev) = ∑ j, f j := by
  let e : Equiv.Perm (Fin N) := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  exact Equiv.sum_comp e f

theorem sum_slice (a : ℤ) (pos : 0 < N) : ∑ j, slice N a j = a := by
  have h := congrFun (layer_sum (fun _ ↦ a) pos) 0
  rw [Finset.sum_apply] at h
  exact h

theorem sum_center (h : Fin t → ℤ) (pos : 0 < N) :
    (∑ j, center N h j) = (2:ℤ) • h := by
  ext i
  simp only [Finset.sum_apply,center,sum_add_distrib,sum_rev,sum_slice _ pos,Pi.smul_apply,
    smul_eq_mul,two_mul]

/-- The pair differs from twice the mean by strictly less than one. -/
theorem center_bounds (h : Fin t → ℤ) (j : Fin N) (i : Fin t)
    (lo : N*l ≤ 2*h i) (hi : 2*h i ≤ N*u) :
    l ≤ center N h j i ∧ center N h j i ≤ u := by
  obtain ⟨a,b⟩ := slice_spec (h i) j
  obtain ⟨c,d⟩ := slice_spec (h i) j.rev
  have e := reverse_val j
  have p := (pos_of_index j).le
  unfold center
  constructor
  · by_contra! bad
    have := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt bad) p
    linarith
  by_contra! bad
  have := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt bad) p
  linarith

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Simultaneous doubled feasibility and profit from reflected pairs -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset Matrix

variable {N t n k : ℕ} {D : Site n k} {x : Fin n → ℤ}

private theorem close (a : ℤ) {j k : Fin N} (le : j ≤ k) :
    slice N a j ≤ slice N a k ∧ slice N a k ≤ slice N a j + 1 := by
  refine ⟨Int.ediv_le_ediv (by omega) (by omega),?_⟩
  obtain ⟨_,hi⟩ := slice_spec a j
  obtain ⟨lo,_⟩ := slice_spec a k
  have small : (k.val:ℤ) < N := by exact_mod_cast k.isLt
  by_contra! bad
  have gap := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt bad) (Int.natCast_nonneg N)
  linarith

theorem center_layers (h : Fin 3 → ℤ) (j : Fin N) :
    layer 2 (center N h j) 0 = layer N h (min j j.rev) ∧
    layer 2 (center N h j) 1 = layer N h (max j j.rev) := by
  have eq (i) : center N h j i =
      slice N (h i) (min j j.rev) + slice N (h i) (max j j.rev) := by
    rcases le_total j j.rev with le | le
    · rw [min_eq_left le,max_eq_right le]; rfl
    rw [min_eq_right le,max_eq_left le,add_comm]; rfl
  constructor <;> ext i
  · have := close (h i) (min_le_max (a := j) (b := j.rev))
    change (center N h j i + 0) / 2 = slice N (h i) (min j j.rev)
    rw [eq]
    omega
  have := close (h i) (min_le_max (a := j) (b := j.rev))
  change (center N h j i + 1) / 2 = slice N (h i) (max j j.rev)
  rw [eq]
  omega

theorem center_score (D : Site n k) (h : Fin 3 → ℤ) (j : Fin N) :
    D.doubleScore (center N h j) = D.score (layer N h j) + D.score (layer N h j.rev) := by
  rw [Site.doubleScore,(center_layers h j).1,(center_layers h j).2]
  rcases le_total j j.rev with le | le
  · rw [min_eq_left le,max_eq_right le]
  rw [min_eq_right le,max_eq_left le,add_comm]

theorem sortedAverage :
    ∀ {t n k N : ℕ} {D : Site n k} (A : Placement t) {h : Fin t → ℤ} {x : Fin n → ℤ},
      0 < N → D.Valid → D.total (place A h) N x →
      (∀ j, D.doubled (place A (center N h j))) ∧
        2 * (D.w ⬝ᵥ x) ≤ ∑ j, D.doubleScore (place A (center N h j)) := by
  intro t n k N D A h x pos ok total
  obtain ⟨feas,price⟩ := total.price ok pos
  constructor
  · intro j
    rw [place_center,Site.doubled,(center_layers _ j).1,(center_layers _ j).2]
    exact ⟨feas _,feas _⟩
  simp_rw [place_center,center_score]
  rw [sum_add_distrib,sum_rev (fun j ↦ D.score (layer N (place A h) j)),two_mul]
  exact add_le_add price price

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Unlabelled optimization over a doubled height box -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open GroupSFM.Machine

namespace Farm

variable {n s : ℕ} (F : Farm n s) (lo hi w : Fin n → ℤ) (m : ℤ)

def inBox (y : Fin n → ℤ) := F.Legal y ∧ ∀ j, lo j ≤ y j ∧ y j ≤ hi j

def Separates := ∀ y z, F.Legal y → F.Legal z →
  (∀ j, lo j ≤ y j ∧ y j ≤ hi j) → (∀ j, lo j ≤ z j ∧ z j ≤ hi j) →
  F.tilted w m y = F.tilted w m z → y = z

def Opt (y : Fin n → ℤ) :=
  F.inBox lo hi y ∧ ∀ z, F.inBox lo hi z → F.tilted w m z ≤ F.tilted w m y

end Farm

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Pricing linear readings in a two-sided box -/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix FiniteLP Stable

structure Band (I J : Type) where
  A : Matrix I J ℤ
  lo : I → ℤ
  hi : I → ℤ
  w : I → ℤ

namespace Band

variable {I J : Type} [Fintype I] [Fintype J] (P : Band I J)
  (e : Stable.Numbering I) (f : Stable.Numbering J)

def holds (p : ℕ) (z : J → ℤ) :=
  ∀ i, p * P.lo i ≤ (P.A *ᵥ z) i ∧ (P.A *ᵥ z) i ≤ p * P.hi i

def price (z : J → ℤ) := P.w ⬝ᵥ (P.A *ᵥ z)

def mat := P.A.submatrix e.e f.e

def model : Problem (Fin (e.n+e.n)) (Fin f.n) :=
  ⟨Gain.stack (P.mat e f) (-(P.mat e f)), Fin.append (P.hi ∘ e.e) (-(P.lo ∘ e.e)),
    (P.mat e f)ᵀ *ᵥ (P.w ∘ e.e)⟩

omit [Fintype I] [Fintype J] in
theorem small (h : ∀ i j, |P.A i j| ≤ 4) : (P.model e f).Small 3 := by
  intro i j
  have b (i : Fin e.n) : |P.mat e f i j| ≤ 4 := h _ _
  apply Nat.size_le.mpr
  change ((Fin.append (P.mat e f) (-(P.mat e f)) i) j).natAbs < _
  induction i using Fin.addCases with
  | left i => erw [Fin.append_left]; have := abs_le.mp (b i); omega
  | right i => erw [Fin.append_right,Matrix.neg_apply]; have := abs_le.mp (b i); omega

omit [Fintype I] [Fintype J] in
private theorem rows (z : Fin f.n → ℚ) (i : Fin e.n) :
    ((P.model e f).A.map (Int.castRingHom ℚ) *ᵥ z) (i.castAdd e.n) =
      ((P.mat e f).map (Int.castRingHom ℚ) *ᵥ z) i ∧
    ((P.model e f).A.map (Int.castRingHom ℚ) *ᵥ z) (i.natAdd e.n) =
      -((P.mat e f).map (Int.castRingHom ℚ) *ᵥ z) i := by
  have a := Fin.append_left (P.mat e f) (-(P.mat e f)) i
  have b := Fin.append_right (P.mat e f) (-(P.mat e f)) i
  simp only [model,Gain.stack,mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,a,b]
  simp

omit [Fintype I] [Fintype J] in
theorem noRay : (P.model e f).noRay := by
  intro z hz
  have eq : (P.mat e f).map (Int.castRingHom ℚ) *ᵥ z = 0 := by
    funext i
    have a := hz (i.castAdd e.n)
    have b := hz (i.natAdd e.n)
    rw [(P.rows e f z i).1,Pi.zero_apply] at a
    rw [(P.rows e f z i).2,Pi.zero_apply] at b
    exact a.antisymm (neg_nonpos.mp b)
  let a := fun i ↦ (P.w (e.e i) : ℚ)
  have c : (fun j ↦ ((P.model e f).c j : ℚ)) =
      ((P.mat e f).map (Int.castRingHom ℚ))ᵀ *ᵥ a := by
    ext
    simp [model,a,mulVec,dotProduct]
  rw [c,mulVec_transpose,← dotProduct_mulVec,eq,dotProduct_zero]

private theorem fraction {r : ℕ} (v z : Fin r → ℤ) (p : ℕ) :
    (fun i ↦ (v i : ℚ)) ⬝ᵥ (fun i ↦ (z i : ℚ) / p) = ((v ⬝ᵥ z : ℤ) : ℚ) / p := by
  simp [dotProduct,Finset.sum_div,mul_div_assoc]

omit [Fintype I] in
theorem clear {p : ℕ} (pos : 0 < p) (z : Fin f.n → ℤ) :
    (P.model e f).holds (fun j ↦ (z j : ℚ) / p) ↔ P.holds p (z ∘ f.e.symm) := by
  let x := fun j ↦ (z j : ℚ) / p
  have eval (i : Fin e.n) : ((P.mat e f).map (Int.castRingHom ℚ) *ᵥ x) i =
      (((P.A *ᵥ (z ∘ f.e.symm)) (e.e i) : ℤ) : ℚ) / p := by
    have eq : (P.mat e f i) ⬝ᵥ z = (P.A *ᵥ (z ∘ f.e.symm)) (e.e i) :=
      Fintype.sum_equiv f.e _ _ fun j ↦ by simp [mat]
    rw [← eq]
    exact fraction _ _ _
  have pp : (0:ℚ) < p := by exact_mod_cast pos
  have lo (i : Fin e.n) :
      ((P.model e f).A.map (Int.castRingHom ℚ) *ᵥ x) (i.natAdd e.n) ≤
        ((P.model e f).b (i.natAdd e.n) : ℚ) ↔
        p * P.lo (e.e i) ≤ (P.A *ᵥ (z ∘ f.e.symm)) (e.e i) := by
    rw [(P.rows e f x i).2,eval,show (P.model e f).b (i.natAdd e.n) = -P.lo (e.e i)
      from Fin.append_right (P.hi ∘ e.e) (-(P.lo ∘ e.e)) i,Int.cast_neg,
      neg_le_neg_iff,le_div_iff₀ pp,mul_comm]
    exact_mod_cast Iff.rfl
  have hi (i : Fin e.n) :
      ((P.model e f).A.map (Int.castRingHom ℚ) *ᵥ x) (i.castAdd e.n) ≤
        ((P.model e f).b (i.castAdd e.n) : ℚ) ↔
        (P.A *ᵥ (z ∘ f.e.symm)) (e.e i) ≤ p * P.hi (e.e i) := by
    rw [(P.rows e f x i).1,eval,show (P.model e f).b (i.castAdd e.n) = P.hi (e.e i)
      from Fin.append_left (P.hi ∘ e.e) (-(P.lo ∘ e.e)) i,div_le_iff₀ pp,mul_comm]
    exact_mod_cast Iff.rfl
  constructor
  · intro h i
    obtain ⟨i,rfl⟩ := e.e.surjective i
    exact ⟨(lo i).mp (h _),(hi i).mp (h _)⟩
  intro h i
  induction i using Fin.addCases with
  | left i => exact (hi i).mpr (h _).2
  | right i => exact (lo i).mpr (h _).1

theorem price_eq (z : Fin f.n → ℤ) :
    (P.model e f).c ⬝ᵥ z = P.price (z ∘ f.e.symm) := by
  change ((P.mat e f)ᵀ *ᵥ (P.w ∘ e.e)) ⬝ᵥ z = _
  rw [mulVec_transpose,← dotProduct_mulVec]
  apply Fintype.sum_equiv e.e
  intro i
  change P.w (e.e i) * _ = P.w (e.e i) * _
  congr 1
  exact Fintype.sum_equiv f.e _ _ fun j ↦ by simp [mat]

theorem compare {p : ℕ} (pos : 0 < p) {z : Fin f.n → ℤ}
    (opt : (P.model e f).maximizes (fun i ↦ (z i : ℚ) / p)) {y : J → ℤ} (hy : P.holds 2 y) :
    p * P.price y ≤ 2 * P.price (z ∘ f.e.symm) := by
  have eq : (y ∘ f.e) ∘ f.e.symm = y := by ext; simp
  have lift := (P.clear e f (p := 2) (by decide) (y ∘ f.e)).mpr (eq.symm ▸ hy)
  have h := opt.2 _ lift
  rw [fraction,fraction,price_eq,price_eq,
    div_le_div_iff₀ (by norm_num) (by positivity),mul_comm,mul_comm _ ((2 : ℕ) : ℚ),eq] at h
  exact_mod_cast h

end Band
end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Clearing the relaxation denominator and recovering the unique optimal heights -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

open Matrix Finset

variable {n s N : ℕ} (F : Farm n s) (lo hi w : Fin n → ℤ) (m : ℤ)

def scaled (N : ℕ) (h : Fin n → ℤ) (x : F.Word) : Prop :=
  (∀ i, N * lo i ≤ 2 * h i ∧ 2 * h i ≤ N * hi i) ∧
    ∀ i, (F.site i).total (place (F.path i) h) N (x i)

def value (h : Fin n → ℤ) (x : F.Word) := 2 * (m * F.price x + w ⬝ᵥ h)

variable {F lo hi w m} {h : Fin n → ℤ} {x : F.Word}

theorem realize (w : Fin n → ℤ) (m : ℤ) (ok : F.inBox lo hi h) :
    ∃ x, F.scaled lo hi 2 h x ∧ F.value w m h x = 2 * F.tilted w m h := by
  choose x hx eq using fun i ↦ Site.doubleScore_attained (ok.1 i)
  have price_eq : F.price x = F.score h := sum_congr rfl fun i _ ↦ eq i
  refine ⟨x,⟨fun i ↦ ?_,hx⟩,?_⟩
  · have := ok.2 i
    norm_num
    omega
  rw [value,price_eq]
  rfl

theorem scaled.round (ok : F.Valid) (pos : 0 < N) (hm : 0 < m)
    (point : F.scaled lo hi N h x)
    (best : ∀ z, F.inBox lo hi z → (N:ℤ) * F.tilted w m z ≤ F.value w m h x)
    (sep : F.Separates lo hi w m) :
    F.Opt lo hi w m (fun i ↦ 2 * h i / (N:ℤ)) := by
  have member (j : Fin N) : F.inBox lo hi (center N h j) :=
    ⟨fun i ↦ (sortedAverage _ pos (ok i) (point.2 i)).1 j,
      fun i ↦ center_bounds h j i (point.1 i).1 (point.1 i).2⟩
  have profit : 2 * F.price x ≤ ∑ j, F.score (center N h j) := by
    unfold price score
    rw [mul_sum,sum_comm (s := (univ : Finset (Fin N)))]
    exact sum_le_sum fun i _ ↦ (sortedAverage _ pos (ok i) (point.2 i)).2
  have value_le : F.value w m h x ≤ ∑ j, F.tilted w m (center N h j) := by
    change _ ≤ ∑ j, (m * F.score (center N h j) + w ⬝ᵥ center N h j)
    rw [sum_add_distrib,← mul_sum,← dotProduct_sum,sum_center h pos,dotProduct_smul,
      smul_eq_mul,value]
    linarith only [mul_le_mul_of_nonneg_left profit hm.le]
  have equal (j : Fin N) : (N:ℤ) * F.tilted w m (center N h j) = F.value w m h x := by
    refine (best _ (member j)).antisymm (le_of_not_gt fun lt ↦ ?_)
    have strict := sum_lt_sum (s := univ) (fun i _ ↦ best _ (member i))
      ⟨j,mem_univ j,lt⟩
    rw [← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at strict
    exact strict.not_ge (mul_le_mul_of_nonneg_left value_le (Nat.cast_nonneg _))
  let j : Fin N := ⟨0,pos⟩
  have p : 0 < (N:ℤ) := by exact_mod_cast pos
  have common (i : Fin N) : center N h i = center N h j :=
    sep _ _ (member i).1 (member j).1 (member i).2 (member j).2
      (mul_left_cancel₀ p.ne' ((equal i).trans (equal j).symm))
  have eq : (fun i ↦ 2 * h i / (N:ℤ)) = center N h j := by
    have all := sum_center h pos
    rw [sum_congr rfl (fun i _ ↦ common i),sum_const,card_univ,Fintype.card_fin] at all
    funext i
    have e : (N:ℤ) * center N h j i = 2 * h i := by
      simpa [nsmul_eq_mul] using congrFun all i
    rw [← e,Int.mul_ediv_cancel_left _ p.ne']
  rw [eq]
  exact ⟨member j,fun z hz ↦ le_of_mul_le_mul_left ((best z hz).trans_eq (equal j).symm) p⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

/-! # Physical coordinates and local sites of a supplied panel -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Matrix Gain Terminals PortMap GroupSFM GroupSFM.Machine
open scoped Classical

variable {n t f q : ℕ} {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {P : Fin n → Placement t}

def panelFarm (S : Shore.Family n) (D : Boards (Shore.Domain S) p)
    (P : Fin n → Placement t) (z : Fin n → ℤ) (I : Gain.Box n) (c : Fin n → ℤ) :
    Farm t n where
  N i := (S i).card
  K := p
  site i := ⟨(D i).T, (D i).a, (D i).b, z ∘ Shore.label S i,
    ⟨I.lower ∘ Shore.label S i, I.upper ∘ Shore.label S i, fun _ ↦ I.bounds _⟩,
    (-c) ∘ Shore.label S i⟩
  path := P

def panelBound (n : ℕ) := n * heightLimit n

def Farm.indices (U : Farm t n) (π : ∀ i, Fin (U.N i) → Fin n) : Value :=
  .vec n fun i ↦ .vec (U.N i) fun j ↦ .idx (π i j).val

def Farm.parts (U : Farm t n) (π : ∀ i, Fin (U.N i) → Fin n)
    {G : Type} (x : Fin n → G) : ∀ i, Fin (U.N i) → G := fun i ↦ x ∘ π i

structure Assigned (q : ℕ) (J : Base) (I : Gain.Box J.n) (c : Fin J.n → ℤ)
    (U : Farm t J.n) (π : ∀ i, Fin (U.N i) → Fin J.n) : Prop where
  bijective : Function.Bijective (fun j : Σ i, Fin (U.N i) ↦ π j.1 j.2)
  valid : U.Valid
  packed : U.Packed q
  limits : U.Limits (panelBound J.n)
  forward : ∀ x, I.Contains x → J.T *ᵥ x = J.f → ∃ h, U.accepts h (U.parts π x)
  reverse : (∃ x, J.T *ᵥ x = J.f) → ∀ h x, U.accepts h (U.parts π x) →
    I.Contains x ∧ J.T *ᵥ x = J.f
  price : ∀ x, U.price (U.parts π x) = -(c ⬝ᵥ x)
  gain : ∀ {G : Type} [AddCommGroup G] (γ : Fin J.n → G) x,
    U.gain (U.parts π γ) (U.parts π x) = Gain.label γ x

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # A bonus scheme for independent rounding choices at signed sites -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset Stable GroupSFM GroupSFM.Machine
open scoped Classical

variable {n s : ℕ}

def roundAt (y : Fin n → ℤ) (b : Fin n → Bool) (i : Fin n) : ℤ :=
  (y i + if b i then 1 else 0) / 2

def localBits (A : Placement n) (b : Fin n → Bool) (j : Fin 3) : Bool :=
  match A j with
  | none => false
  | some (i, a) => b i == a

def choice (A : Placement n) (y : Fin n → ℤ) (t : Cubic.Bits) (j : Fin 3) : ℤ :=
  (place A y j + if t j then 1 else 0) / 2

/-- An all-true requirement on a grounded position is impossible. -/
def dead (A : Placement n) (j : Fin Cubic.h) : Prop :=
  Cubic.goal j = true ∧ ∃ k, Cubic.incl j k ∧ A k = none

/-- A selected position violates the bonus if the sign of its literal
agrees with the input bit precisely when the goal is false. -/
def conflict (A : Placement n) (j : Fin Cubic.h) (x : Clause.Literal (Fin n)) : Prop :=
  ∃ k, Cubic.incl j k ∧ A k = some (x.1, if Cubic.goal j then !x.2 else x.2)

def layerScheme (A : Fin s → Placement n) (w : Fin s → Fin Cubic.h → ℤ) :
    Bonus.Scheme n (s * Cubic.h) where
  reward u :=
    let (i, j) := finProdFinEquiv.symm u
    if dead (A i) j then 0 else w i j
  forbid u :=
    let (i, j) := finProdFinEquiv.symm u
    conflict (A i) j

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Localizing a doubled-grid optimum by pinning outward directions -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset

variable {n s : ℕ} {H : Type} [AddCommGroup H] (A : Fin s → Placement n)

def legal (D : Fin s → (Fin 3 → ℤ) → Prop) (y : Fin n → ℤ) : Prop :=
  ∀ j, D j (lower (A j) y) ∧ D j (upper (A j) y)

def val (w : Fin s → (Fin 3 → ℤ) → ℤ) (c y : Fin n → ℤ) : ℤ :=
  (∑ j, (w j (lower (A j) y) + w j (upper (A j) y))) + ∑ i, c i * y i

def mark (l : Fin s → (Fin 3 → ℤ) → H) (y : Fin n → ℤ) : H :=
  ∑ j, l j (lower (A j) y)

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Combining site rewards and a linear perturbation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset Stable.Motion

variable {n s : ℕ} (A : Fin s → Placement n) (D : Fin s → (Fin 3 → ℤ) → Prop)
  (w : Fin s → (Fin 3 → ℤ) → ℤ) (c x z : Fin n → ℤ)

def joint (P N : Finset (Fin n)) : Prop :=
  ∀ j, eligible (A j) (D j) x z P N

private def tiltGain (P : Finset (Fin n)) := ∑ i ∈ P, c i * (z i - x i)

def jointReward (P N : Finset (Fin n)) :=
  (∑ j, reward (A j) (w j) x z P N) + (tiltGain c x z P - tiltGain c x z N)

private theorem tilt_reduce (P N : Finset (Fin n)) :
    tiltGain c x z (P \ N) - tiltGain c x z (N \ P) =
    tiltGain c x z P - tiltGain c x z N := by
  have split (U W : Finset (Fin n)) :
      tiltGain c x z (U \ W) + tiltGain c x z (U ∩ W) = tiltGain c x z U := by
    have dis : Disjoint (U \ W) (U ∩ W) :=
      disjoint_left.mpr fun _ hu hw ↦ (mem_sdiff.mp hu).2 (mem_inter.mp hw).2
    unfold tiltGain
    rw [← sum_union dis]
    simp
  have a := split P N
  have b := split N P
  rw [inter_comm N P] at b
  omega

theorem jointLaw (law : ∀ j, PairReward (eligible (A j) (D j) x z)
    (reward (A j) (w j) x z)) :
    PairReward (joint A D x z) (jointReward A w c x z) where
  empty j := (law j).empty
  union _ _ _ _ h k j := (law j).union (h j) (k j)
  inter _ _ _ _ h k j := (law j).inter (h j) (k j)
  reduce _ _ h j := (law j).reduce (h j)
  zero := by simp [jointReward, fun j ↦ (law j).zero]
  sup P N Q M h k := by
    have modular (U W : Finset (Fin n)) : tiltGain c x z (U ∪ W) + tiltGain c x z (U ∩ W) =
        tiltGain c x z U + tiltGain c x z W := sum_union_inter
    have sum := sum_le_sum (s := univ) (fun j _ ↦ (law j).sup (h j) (k j))
    rw [sum_add_distrib, sum_add_distrib] at sum
    unfold jointReward
    linarith only [sum, modular P Q, modular N M]
  improve P N h := by
    unfold jointReward
    rw [tilt_reduce]
    exact add_le_add_left (sum_le_sum fun j _ ↦ (law j).improve (h j)) _

private theorem tilt_sum (U : Finset (Fin n)) : tiltGain c x z U =
    ∑ i, if i ∈ U then c i * (z i - x i) else 0 := by
  rw [← sum_filter]
  simp [tiltGain]

private theorem tilt_turn (P N : Finset (Fin n)) :
    (∑ i, c i * turn x z P N i) - (∑ i, c i * z i) =
      tiltGain c x z P - tiltGain c x z N := by
  rw [tilt_sum, tilt_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold turn
  split_ifs <;> ring

private theorem tilt_push (P : Finset (Fin n)) :
    (∑ i, c i * push x z P i) - (∑ i, c i * x i) = 2 * tiltGain c x z P := by
  rw [tilt_sum, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold push
  split_ifs <;> ring

variable {A D w c x z}

theorem joint_turn (A : Fin s → Placement n) (D : Fin s → (Fin 3 → ℤ) → Prop)
    (w : Fin s → (Fin 3 → ℤ) → ℤ) (c : Fin n → ℤ)
    (even : ∀ i, x i % 2 = 0) (near : ∀ i, |z i - x i| ≤ 1)
    {P N} (sep : Disjoint P N) :
    (joint A D x z P N ↔ legal A D (turn x z P N)) ∧
    jointReward A w c x z P N = val A w c (turn x z P N) - val A w c z := by
  have layers j := layers_turn (A j) even near sep
  constructor
  · simp only [joint, eligible, legal, fun j ↦ (layers j).1, fun j ↦ (layers j).2]
  · simp only [jointReward, reward, val, fun j ↦ (layers j).1, fun j ↦ (layers j).2,
      sum_sub_distrib, sum_add_distrib]
    linarith only [tilt_turn c x z P N]

/-- The pushed center is even. Its two layers therefore coincide, so
its change in doubled score bounds twice the outward reward. -/
theorem joint_push (c : Fin n → ℤ)
    (sm : ∀ j, ∀ {h r}, D j h → D j r → D j (h ⊓ r) ∧ D j (h ⊔ r) ∧
      w j h + w j r ≤ w j (h ⊓ r) + w j (h ⊔ r))
    (even : ∀ i, x i % 2 = 0) (near : ∀ i, |z i - x i| ≤ 1)
    (dx : legal A D x) (dz : legal A D z) {P N} (sep : Disjoint P N)
    (ok : joint A D x z P N) :
    joint A D x z ∅ N ∧ legal A D (push x z P) ∧
      2 * jointReward A w c x z P N ≤
        2 * jointReward A w c x z ∅ N + val A w c (push x z P) - val A w c x := by
  have localBound j := ((siteMotion (A j) (sm j) even near
    (dx j).1 (dz j).1 (dz j).2).2 P N sep).2.2 (ok j)
  have both j := layers_even (A j) (push_even (z := z) even P)
  refine ⟨fun j ↦ (localBound j).1, ?_, ?_⟩
  · intro j
    rw [both]
    exact ⟨(localBound j).2.1, (localBound j).2.1⟩
  · have bound := sum_le_sum (s := univ) (fun j _ ↦ (localBound j).2.2)
    rw [sum_sub_distrib, sum_add_distrib] at bound
    simp only [jointReward, val, both, fun j ↦ layers_even (A j) even,
      sum_add_distrib, show tiltGain c x z ∅ = 0 by simp [tiltGain]]
    linarith only [bound, tilt_push c x z P]

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Bounding the number of outward pins at a temporary maximum -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset

variable {n s : ℕ} {H : Type} [AddCommGroup H] {x z y : Fin n → ℤ}

/-- Each site reads at most three membership bits, even if some
positions are grounded or repeated. -/
theorem mark_degree (A : Fin s → Placement n) (l : Fin s → (Fin 3 → ℤ) → H)
    (x z : Fin n → ℤ) : PolyHit.Degree 3 (fun P ↦ mark A l (push x z P)) := by
  apply PolyHit.Degree.sum (s := univ)
    (f := fun j P ↦ l j (lower (A j) (push x z P)))
  intro j _
  let U := fun k ↦ match A j k with
    | none => (∅ : Finset (Fin n))
    | some (i, _) => {i}
  apply PolyHit.localDegree (univ.biUnion U)
  · have small (k) : (U k).card ≤ 1 := by unfold U; split <;> simp
    exact card_biUnion_le.trans ((sum_le_sum fun k _ ↦ small k).trans (by simp))
  intro P Q same
  apply congrArg (l j)
  funext k
  cases h : A j k with
  | none => simp [lower, layer, place, h]
  | some a =>
    obtain ⟨i, b⟩ := a
    have mem : i ∈ univ.biUnion U := mem_biUnion.mpr ⟨k, mem_univ _, by simp [U, h]⟩
    simp [lower, layer, place, h, push, same i mem]

private def obey (x z : Fin n → ℤ) (T : Finset (Fin n)) (u : Fin n → ℤ) : Prop :=
  ∀ i ∈ T, (z i - x i) * (u i - z i) ≤ 0

private theorem obey_mid (T : Finset (Fin n)) {u v : Fin n → ℤ}
    (hu : obey x z T u) (hv : obey x z T v) :
    obey x z T (evenMid u v) ∧ obey x z T (oddMid u v) := by
  constructor <;> intro i hi <;>
    have a := hu i hi <;> have b := hv i hi <;>
    simp only [mul_nonpos_iff, evenMid, oddMid, evenHalf, oddHalf] at a b ⊢ <;> omega

/-- A unit improvement using only changed coordinates is a disjoint
motion. Its outward component misses all the imposed pins. -/
private theorem motion_of_unit (T : Finset (Fin n)) (near : ∀ i, |z i - x i| ≤ 1)
    (obeys : obey x z T y) (step : ∀ i, |y i - z i| ≤ 1)
    (fixed : ∀ i, z i = x i → y i = z i) :
    ∃ P N, Disjoint P N ∧ Disjoint P T ∧ turn x z P N = y := by
  let P := univ.filter fun i ↦ 0 < (z i - x i) * (y i - z i)
  let N := univ.filter fun i ↦ (z i - x i) * (y i - z i) < 0
  refine ⟨P, N, disjoint_left.mpr ?_, disjoint_left.mpr ?_, ?_⟩
  · exact fun _ hp hn ↦ (mem_filter.mp hp).2.not_ge (mem_filter.mp hn).2.le
  · exact fun _ hp ht ↦ (mem_filter.mp hp).2.not_ge (obeys _ ht)
  funext i
  have a := abs_le.mp (near i)
  have b := abs_le.mp (step i)
  have f := fixed i
  rcases (show z i - x i = -1 ∨ z i - x i = 0 ∨ z i - x i = 1 by omega) with e | e | e <;>
    simp [turn, P, N, e] <;> (try split_ifs) <;> omega

private theorem inward_near (near : ∀ i, |z i - x i| ≤ 1) (N : Finset (Fin n)) :
    ∀ i, |turn x z ∅ N i - x i| ≤ 1 := by
  intro i
  have h := abs_le.mp (near i)
  by_cases hi : i ∈ N <;> simp [turn, hi, abs_le]
  omega

/-- All sites may use different domains, rewards and arbitrary group-valued
tables. The only bound on the number of pins comes from degree three. -/
theorem motionBox :
    ∀ {H : Type} [AddCommGroup H] [Fintype H] {t : ℕ}, PolyHit.HitAt H 3 t →
      ∀ {n s : ℕ} (A : Fin s → Placement n) (D : Fin s → (Fin 3 → ℤ) → Prop)
        (w : Fin s → (Fin 3 → ℤ) → ℤ) (l : Fin s → (Fin 3 → ℤ) → H)
        (c : Fin n → ℤ) {x z : Fin n → ℤ},
        (∀ j, ∀ {h r}, D j h → D j r → D j (h ⊓ r) ∧ D j (h ⊔ r) ∧
          w j h + w j r ≤ w j (h ⊓ r) + w j (h ⊔ r)) →
        Midpoint (legal A D) (val A w c) →
        (∀ i, x i % 2 = 0) → legal A D x →
        (∀ u, (∀ i, u i % 2 = 0) → legal A D u → mark A l u = mark A l x →
          val A w c u ≤ val A w c x) →
        legal A D z → (∀ i, |z i - x i| ≤ 1) →
        (∀ u, legal A D u → (∀ i, |u i - x i| ≤ 1) → val A w c u ≤ val A w c z) →
        ∃ T : Finset (Fin n), T.card ≤ t ∧ ∀ y, legal A D y →
          (∀ i ∈ T, (z i - x i) * (y i - z i) ≤ 0) → val A w c y ≤ val A w c z := by
  intro H _ _ t hit n s A D w l c x z sm md even dx center dz near temporary
  have law := jointLaw A D w c x z
    (fun j ↦ sitePairReward (A j) (sm j) (dz j).1 (dz j).2)
  have condition : ∀ P N, joint A D x z P N → Disjoint P N →
      mark A l (push x z P) = mark A l (push x z ∅) → jointReward A w c x z P N ≤ 0 := by
    intro P N admissible sep same
    obtain ⟨inward, outward, bound⟩ := joint_push c sm even near dx dz sep admissible
    have eq : push x z ∅ = x := by funext i; simp [push]
    rw [eq] at same
    have hi := center _ (push_even even P) outward same
    obtain ⟨leg, gain⟩ := joint_turn A D w c even near (disjoint_empty_left N)
    have lo := temporary _ (leg.mp inward) (inward_near near N)
    omega
  obtain ⟨T, size, pins⟩ := Stable.Motion.pairPins hit law (mark_degree A l x z) condition
  refine ⟨T, size, ?_⟩
  intro y dy hy
  by_contra! better
  have localMid := md.restrict (P := obey x z T) (fun _ _ ↦ obey_mid T)
  have here : obey x z T z := by simp [obey]
  obtain ⟨u, ⟨du, hu⟩, improved, step, fixed⟩ := midpointBox localMid even ⟨dz, here⟩ near
    (fun v hv ↦ temporary v hv.1) ⟨y, ⟨dy, hy⟩, better⟩
  obtain ⟨P, N, sep, avoids, eq⟩ := motion_of_unit T near hu step fixed
  obtain ⟨leg, gain⟩ := joint_turn A D w c even near sep
  rw [eq] at leg gain
  have control := pins P N (leg.mpr du) avoids
  omega

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Trial lists covering all label tables for a bounded farm -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open GroupSFM.Machine

def Farm.Covers {n s m : ℕ} (F : Farm n s) (g : ℕ) (y : Fin m → Fin n → ℤ) :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H], Fintype.card H ≤ g →
    ∀ (l : Fin s → (Fin 3 → ℤ) → H) (x : Fin n → ℤ), F.Legal x → (∀ i, x i % 2 = 0) →
    ∃ j, F.Legal (y j) ∧ ∃ b : Fin n → Bool,
      let u := fun i ↦ 2 * roundAt (y j) b i
      F.Legal u ∧ mark F.path l u = mark F.path l x ∧ F.score x ≤ F.score u

def FarmTrials : Prop :=
  ∀ (g : ℕ) {Ω : Type} {src : Ω → Value} {n s B : Ω → ℕ} {F : ∀ i, Farm (n i) (s i)},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) → BitData src (fun i ↦ (F i).input) →
    BitData src (fun i ↦ .idx (B i)) → (∀ i, (F i).Valid) → (∀ i, (F i).Limits (B i)) →
    ∃ (m : Ω → ℕ) (y : ∀ i, Fin (m i) → Fin (n i) → ℤ),
      BitData src (fun i ↦ .vec (m i) fun j ↦ .integerVector (y i j)) ∧
      ∀ i, (F i).Covers g (y i)

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

/-! # Lexicographic tilt on a bounded box of doubled heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm.Trials

open Finset Matrix Stable

variable {n s : ℕ} {F : Farm n s} {k : ℕ} {x y : Fin n → ℤ}

def digits (n k : ℕ) := Box.tilt k (0 : Fin n → ℤ)

def noise (n k : ℕ) := (∑ i, digits n k i) * (2 * (k:ℤ))

def scale (n k : ℕ) := 2 * noise n k + 1

private theorem nonneg (n k : ℕ) (i : Fin n) : 0 ≤ digits n k i := by
  simp [digits,Box.tilt,Box.base]
  positivity

theorem scale_pos (n k : ℕ) : 0 < scale n k := by
  have h : 0 ≤ noise n k :=
    mul_nonneg (sum_nonneg fun i _ ↦ nonneg n k i) (by positivity)
  unfold scale
  omega

private theorem noise_bound (h : Box.restricts k x) : |digits n k ⬝ᵥ x| ≤ noise n k := by
  rw [noise,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg (nonneg n k i)]
  exact mul_le_mul_of_nonneg_left (h i) (nonneg n k i)

theorem improve (hx : Box.restricts k x) (hy : Box.restricts k y) (lt : F.score x < F.score y) :
    F.tilted (digits n k) (scale n k) x < F.tilted (digits n k) (scale n k) y := by
  have h := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt lt) (scale_pos n k).le
  rw [mul_add,mul_one] at h
  have gap : digits n k ⬝ᵥ x < scale n k + digits n k ⬝ᵥ y := by
    have a := abs_le.mp (noise_bound hx)
    have b := abs_le.mp (noise_bound hy)
    unfold scale
    omega
  unfold tilted
  rw [dotProduct,dotProduct] at gap
  omega

theorem unique (hx : Box.restricts k x) (hy : Box.restricts k y)
    (e : F.tilted (digits n k) (scale n k) x = F.tilted (digits n k) (scale n k) y) : x = y := by
  have eq := le_antisymm (le_of_not_gt fun lt ↦ e.symm.not_lt (improve hy hx lt))
    (le_of_not_gt fun lt ↦ e.not_lt (improve hx hy lt))
  apply (Box.gridDigits k 0).1 x y hx hy
  unfold tilted at e
  rw [eq] at e
  exact add_left_cancel e

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm.Trials

end

/-! # Guessing unit neighbourhoods on a bounded number of coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm.Trials

open Finset Stable Stable.Box
open Stable.Clause (Literal)

variable {n s t k : ℕ} {x z : Fin n → ℤ}

def cap (k : ℕ) (d : Literal (Fin n) → ℤ) (b : Bool) (i : Fin n) :=
  min (2 * (k:ℤ)) (d (i,b))

def low (k : ℕ) (d : Literal (Fin n) → ℤ) := -(cap k d false)
def high (k : ℕ) (d : Literal (Fin n) → ℤ) := cap k d true

abbrev count (n k t : ℕ) := ((Guess.slots n k).n + 1)^(2*t)

def limitsAt (n k t : ℕ) := Guess.guesses n k (2*t)

theorem separates (F : Farm n s) (k : ℕ) (d : Literal (Fin n) → ℤ) :
    F.Separates (low k d) (high k d) (digits n k) (scale n k) := by
  have bound (u : Fin n → ℤ) (h : ∀ i, low k d i ≤ u i ∧ u i ≤ high k d i) :
      restricts k u := by
    intro i
    have a := h i
    simp only [high,low,cap,Pi.neg_apply] at a
    rw [abs_le]
    omega
  exact fun x y _ _ hx hy ↦ unique (bound x hx) (bound y hy)

private def cube (n k : ℕ) : System (Fin n) where
  k := k
  upper := fun _ ↦ k
  bound := fun _ _ ↦ 2 * (k:ℤ)
  box := fun _ ↦ le_rfl
  symm := fun _ _ ↦ rfl

/-- Pin both signs to the unit neighbourhood. The outward sign suffices
for optimality, and the other sign preserves the temporary maximizer. -/
theorem pin (bound : ∀ i, |x i| ≤ 2 * (k:ℤ) - 1) (even : ∀ i, x i % 2 = 0)
    (near : ∀ i, |z i - x i| ≤ 1) (T : Finset (Fin n)) (size : T.card ≤ t) :
    ∃ j : Fin (count n k t), let d := limitsAt n k t j
      (∀ i, low k d i ≤ z i ∧ z i ≤ high k d i) ∧
      ∀ u : Fin n → ℤ, (∀ i, low k d i ≤ u i ∧ u i ≤ high k d i) →
        ∀ i ∈ T, (z i - x i) * (u i - z i) ≤ 0 := by
  let a := fun i ↦ x i / 2
  have ok : holds (cube n k) a := by
    constructor
    · rintro ⟨i,b⟩
      have h := abs_le.mp (bound i)
      cases b <;> simp only [atLit,act,cube,a,Bool.false_eq_true,↓reduceIte] <;> omega
    intro i j e
    exact False.elim (lt_irrefl _ e.2)
  have small : (T ×ˢ (univ : Finset Bool)).card ≤ 2*t := by
    rw [card_product,card_univ,Fintype.card_bool]
    omega
  obtain ⟨j,hj⟩ := Guess.covers (2*t) _ _ ok _ small
  refine ⟨j,?_⟩
  dsimp only [limitsAt]
  erw [hj]
  constructor
  · intro i
    have h := abs_le.mp (bound i)
    have e := even i
    have b := abs_le.mp (near i)
    by_cases hi : i ∈ T <;>
      simp [high,low,cap,limits,atLit,act,cube,a,hi] <;> omega
  intro u hu i hi
  have b := abs_le.mp (near i)
  have e := even i
  have h := hu i
  simp [high,low,cap,limits,atLit,act,cube,a,hi] at h
  rw [mul_nonpos_iff]
  omega

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm.Trials

end

/-! # Applying motion localization to the lexicographically tilted farm -/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm.Trials

open Finset

variable {n s B : ℕ} {F : Farm n s} {x z : Fin n → ℤ}

theorem even_bound (lim : F.Limits B) (ok : F.Legal x) (even : ∀ i, x i % 2 = 0) :
    ∀ i, |x i| ≤ 2 * (B:ℤ) := by
  let h := fun i ↦ x i / 2
  have eq (j) : place (F.path j) h = lower (F.path j) x := by
    funext a
    rcases e : F.path j a with _ | ⟨i,b⟩
    · simp [place,lower,layer,e]
    have ev := even i
    cases b <;> simp [place,lower,layer,e,h,Stable.Box.act]
    omega
  choose w hw using fun j ↦ (ok j).1
  have yes : F.accepts h w := fun j ↦ by rw [eq]; exact hw j
  intro i
  have u := lim h w yes i
  have e := even i
  simp only [h,abs_le] at u ⊢
  omega

theorem midpoints (ok : F.Valid) : Midpoint F.Legal F.score := by
  refine Midpoint.sum (E := fun i x ↦ (F.site i).doubled (place (F.path i) x))
    (f := fun i x ↦ (F.site i).doubleScore (place (F.path i) x)) ?_
  intro i
  apply (Site.valid_midpoint (ok i)).signed
  intro j
  rcases e : F.path i j with _ | ⟨k,b⟩
  · exact Or.inl fun _ ↦ by simp [place,e]
  right
  exact ⟨k,by cases b <;> simp [place,e,Stable.Box.act]⟩

theorem tilt_midpoints (ok : F.Valid) (w : Fin n → ℤ) {m : ℤ} (pos : 0 < m) :
    Midpoint F.Legal (F.tilted w m) := by
  intro x y hx hy
  obtain ⟨e,o,b⟩ := midpoints ok hx hy
  refine ⟨e,o,?_⟩
  have sum : (∑ i, w i * x i) + (∑ i, w i * y i) =
      (∑ i, w i * evenMid x y i) + (∑ i, w i * oddMid x y i) := by
    simp only [← sum_add_distrib,← mul_add,evenMid,oddMid,half_sum]
  unfold tilted
  linarith only [sum,mul_le_mul_of_nonneg_left b pos.le]

variable {H : Type} [AddCommGroup H] [Fintype H] {t : ℕ}

theorem pinned (hit : PolyHit.HitAt H 3 t) (ok : F.Valid)
    (l : Fin s → (Fin 3 → ℤ) → H) (w : Fin n → ℤ) {m : ℤ} (pos : 0 < m)
    (even : ∀ i, x i % 2 = 0) (legalX : F.Legal x)
    (optimal : ∀ u, (∀ i, u i % 2 = 0) → F.Legal u → mark F.path l u = mark F.path l x →
      F.tilted w m u ≤ F.tilted w m x)
    (legalZ : F.Legal z) (near : ∀ i, |z i - x i| ≤ 1)
    (temp : ∀ u, F.Legal u → (∀ i, |u i - x i| ≤ 1) → F.tilted w m u ≤ F.tilted w m z) :
    ∃ T : Finset (Fin n), T.card ≤ t ∧ ∀ y, F.Legal y →
      (∀ i ∈ T, (z i - x i) * (y i - z i) ≤ 0) → F.tilted w m y ≤ F.tilted w m z := by
  let cost := fun i h ↦ m * (F.site i).score h
  have eq : val F.path cost w = F.tilted w m := by
    funext u
    simp only [val,cost,tilted,score,Site.doubleScore,lower,upper,mul_sum,mul_add]
  rw [← eq] at optimal temp ⊢
  have md := tilt_midpoints ok w pos
  rw [← eq] at md
  refine motionBox hit F.path (fun j ↦ (F.site j).feasible) cost l w ?_
    md even legalX optimal legalZ near temp
  intro i h r hh hr
  obtain ⟨a,b,c⟩ := (sortedScore (ok i)).1 hh hr
  refine ⟨a,b,?_⟩
  simpa only [cost,mul_add] using mul_le_mul_of_nonneg_left c pos.le

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm.Trials

end

/-! # A successful trial for every finite-group label fibre -/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm.Trials

open Stable

variable {n s B t g : ℕ} {F : Farm n s} {H : Type} [AddCommGroup H] {x : Fin n → ℤ}

def Solved (F : Farm n s) (k t : ℕ) (y : Fin (count n k t) → Fin n → ℤ) :=
  ∀ j, let d := limitsAt n k t j
    (∃ u, F.inBox (low k d) (high k d) u) →
      F.Opt (low k d) (high k d) (digits n k) (scale n k) (y j)

private theorem bestEven (lim : F.Limits B)
    (l : Fin s → (Fin 3 → ℤ) → H) (hx : F.Legal x) (ev : ∀ i, x i % 2 = 0) :
    ∃ y, F.Legal y ∧ (∀ i, y i % 2 = 0) ∧ mark F.path l y = mark F.path l x ∧
      F.score x ≤ F.score y ∧ ∀ u, (∀ i, u i % 2 = 0) → F.Legal u →
      mark F.path l u = mark F.path l y →
      F.tilted (digits n (B+1)) (scale n (B+1)) u ≤
        F.tilted (digits n (B+1)) (scale n (B+1)) y := by
  let S := {u | F.Legal u ∧ (∀ i, u i % 2 = 0) ∧ mark F.path l u = mark F.path l x}
  have fin : S.Finite :=
    (Set.Finite.pi (fun _ : Fin n ↦ Set.finite_Icc (-(2 * (B:ℤ))) (2 * (B:ℤ)))).subset
      (fun _ h i _ ↦ abs_le.mp (even_bound lim h.1 h.2.1 i))
  have mem : x ∈ S := ⟨hx,ev,rfl⟩
  obtain ⟨y,⟨hy,ey,e⟩,top⟩ := Set.exists_max_image S
    (F.tilted (digits n (B+1)) (scale n (B+1))) fin ⟨x,mem⟩
  have bounded (u) (h : u ∈ S) : Box.restricts (B+1) u := fun i ↦ by
    have := even_bound lim h.1 h.2.1 i
    omega
  refine ⟨y,hy,ey,e,?_,fun _ he hu hm ↦ top _ ⟨hu,he,hm.trans e⟩⟩
  exact le_of_not_gt fun gt ↦ (top x mem).not_gt
    (improve (bounded y ⟨hy,ey,e⟩) (bounded x mem) gt)

private theorem temporary (hx : F.Legal x) (w : Fin n → ℤ) (m : ℤ) :
    ∃ z, F.Legal z ∧ (∀ i, |z i - x i| ≤ 1) ∧
      ∀ u, F.Legal u → (∀ i, |u i - x i| ≤ 1) → F.tilted w m u ≤ F.tilted w m z := by
  let S := {u | F.Legal u ∧ ∀ i, |u i - x i| ≤ 1}
  have fin : S.Finite := by
    refine (Set.Finite.pi (fun i ↦ Set.finite_Icc (x i - 1) (x i + 1))).subset ?_
    intro u hu i _
    have a := abs_le.mp (hu.2 i)
    exact ⟨by omega,by omega⟩
  obtain ⟨z,⟨hz,near⟩,top⟩ := Set.exists_max_image S (F.tilted w m) fin
    ⟨x,hx,by simp⟩
  exact ⟨z,hz,near,fun u hu h ↦ top u ⟨hu,h⟩⟩

theorem coverage (hit : ∀ (H : Type) [AddCommGroup H] [Fintype H],
      Fintype.card H ≤ g → PolyHit.HitAt H 3 t)
    (ok : F.Valid) (lim : F.Limits B) {y : Fin (count n (B+1) t) → Fin n → ℤ}
    (solved : Solved F (B+1) t y) :
    F.Covers g y := by
  intro G _ _ card l u hu eu
  let k := B + 1
  obtain ⟨x,hx,ev,tag,price,best⟩ := bestEven lim l hu eu
  obtain ⟨z,hz,near,temp⟩ := temporary hx (digits n k) (scale n k)
  obtain ⟨T,small,optimal⟩ := pinned (hit G card) ok l (digits n k) (scale_pos n k)
    ev hx best hz near temp
  have bound (i) : |x i| ≤ 2 * (k:ℤ) - 1 := by
    have := even_bound lim hx ev i
    unfold k
    omega
  obtain ⟨j,hj,correct⟩ := pin bound ev near T small
  have win := solved j ⟨z,hz,hj⟩
  have eq : y j = z := separates F k (limitsAt n k t j) (y j) z win.1.1 hz win.1.2 hj
    ((optimal _ win.1.1 (correct _ win.1.2)).antisymm (win.2 _ ⟨hz,hj⟩))
  let b := fun i ↦ decide (z i < x i)
  have round : (fun i ↦ 2 * roundAt (y j) b i) = x := by
    funext i
    have h := abs_le.mp (near i)
    have e := ev i
    simp only [roundAt,b,eq,decide_eq_true_eq]
    split <;> omega
  refine ⟨j,win.1.1,b,?_⟩
  dsimp only
  rw [round]
  exact ⟨hx,tag,price⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm.Trials

end

/-! # Optimizing a single rounding cube at three-terminal sites -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset
open scoped Classical

open Matrix GroupSFM GroupSFM.Machine

variable {n s p q k : ℕ} (F : Farm n s) (select : Site.Selector)
  (y : Fin n → ℤ) {H : Type} [AddCommGroup H] (γ : ∀ i, Fin (F.N i) → H)

namespace Farm

structure Bid {n s : ℕ} (D : Farm n s) where
  yes : Prop
  word : D.Word

def Bid.input {n s : ℕ} {D : Farm n s} (r : D.Bid) :=
  Value.pair (.bit (decide r.yes)) (D.encode r.word)

def ValidBid (a : H) (r : F.Bid) :=
  r.yes → (∃ h, F.accepts h r.word) ∧ F.gain γ r.word = a

def beats (r : F.Bid) (x : F.Word) := r.yes ∧ F.price x ≤ F.price r.word

def Starts (a : H) (h : Fin n → ℤ) :=
  let x := F.baseline select h
  F.accepts h x ∧ F.gain γ x = a

def RoundAnswer (a : H) (r : F.Bid) : Prop :=
  F.ValidBid γ a r ∧ (F.Legal y → ∀ b, F.Starts select γ a (roundAt y b) →
    F.beats r (F.baseline select (roundAt y b)))

def Quality (a : H) (r : F.Bid) :=
  F.ValidBid γ a r ∧ ∀ h x, F.accepts h x → F.gain γ x = a → F.beats r x

end Farm

def FarmRound : Prop :=
  ∃ select : Site.Selector, SelGood select ∧
  ∀ {Ω : Type} {src : Ω → Value} {q g : ℕ} {n s p : Ω → ℕ}
    {F : ∀ i, Farm (n i) (s i)} {L : ∀ i, Labelling.{0} (p i)}
    {γ : ∀ i j, Fin ((F i).N j) → (L i).G} {y : ∀ i, Fin (n i) → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (F i).input) →
    BitData src (fun i ↦ (L i).input) →
    BitData src (fun i ↦ .vec (s i) fun j ↦ .labels (L i).e (γ i j)) →
    (∀ i, (F i).Valid) → (∀ i, (F i).Packed q) → (∀ i, (L i).m ≤ g) →
    BitData src (fun i ↦ .integerVector (y i)) →
    ∃ r : ∀ i, (F i).Bid, BitData src (fun i ↦ (r i).input) ∧
      ∀ i, (F i).RoundAnswer select (y i) (γ i) (L i).r (r i)

def FarmPricing : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {q g : ℕ} {n s p : Ω → ℕ}
    {F : ∀ i, Farm (n i) (s i)} {L : ∀ i, Labelling.{0} (p i)}
    {γ : ∀ i j, Fin ((F i).N j) → (L i).G} {B : Ω → ℕ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (F i).input) →
    BitData src (fun i ↦ (L i).input) →
    BitData src (fun i ↦ .vec (s i) fun j ↦ .labels (L i).e (γ i j)) →
    (∀ i, (F i).Valid) → (∀ i, (F i).Packed q) → (∀ i, (L i).m ≤ g) →
    BitData src (fun i ↦ .idx (B i)) → (∀ i, (F i).Limits (B i)) →
    ∃ r : ∀ i, (F i).Bid, BitData src (fun i ↦ (r i).input) ∧
      ∀ i, (F i).Quality (γ i) (L i).r (r i)

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # One private pricing table for each rounding cube -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset
open scoped Classical

open Stable GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cubic Matrix GroupSFM GroupSFM.Machine

def SelCode (select : Site.Selector) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n k : Ω → ℕ}
    {D : ∀ i, Site (n i) (k i)} {h : Ω → Fin 3 → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (D i).input) → BitData src (fun i ↦ .integerVector (h i)) →
    (∀ i, (D i).Valid) → BitData src (fun i ↦ (select (D i) (h i)).input)

namespace Cube

variable {n s : ℕ} (F : Farm n s) (select : Site.Selector) (y : Fin n → ℤ)

def entry (i : Fin s) (t : Bits) :=
  select (F.site i) (choice (F.path i) y t)

def live (i : Fin s) (t : Bits) := (entry F select y i t).yes = true

def raw (i : Fin s) (t : Bits) := (F.site i).w ⬝ᵥ (entry F select y i t).x

def fee := 2 * (∑ i, budget (F.site i).w) + 1

def curve (i : Fin s) := Cubic.extend (live F select y i) (raw F select y i) (fee F)

def scheme := layerScheme F.path (fun i ↦ weights (curve F select y i))

def ready (b : Fin n → Bool) := ∀ i, live F select y i (localBits (F.path i) b)

def word (b : Fin n → Bool) := F.baseline select (roundAt y b)

def total (b : Fin n → Bool) := ∑ i, curve F select y i (localBits (F.path i) b)

end Cube

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end

/-! # Computing the maximum of a possibly empty table of successful bids -/

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm

open Finset Matrix GroupSFM GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

private def above {n s : ℕ} {F : Farm n s} (x y : F.Bid) := y.yes → F.beats x y.word

private theorem winner {n s m : ℕ} {F : Farm n s} (v : Fin m → F.Bid)
    (live : ∃ j, (v j).yes) : ∃ j, ∀ k, above (v j) (v k) := by
  have ne : (univ.filter fun j ↦ (v j).yes).Nonempty := by
    obtain ⟨j, valid⟩ := live
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, valid⟩⟩
  obtain ⟨j, hj, best⟩ := exists_max_image _ (fun k ↦ F.price (v k).word) ne
  exact ⟨j, fun k ok ↦ ⟨(mem_filter.mp hj).2, best k (mem_filter.mpr ⟨mem_univ _, ok⟩)⟩⟩

variable {Ω : Type} {src : Ω → Value} {n s m : Ω → ℕ} {F : ∀ i, Farm (n i) (s i)}
    {v : ∀ i, Fin (m i) → (F i).Bid}

private theorem priceCode {E : Env Ω} {x : ∀ i, (F i).Word}
    (farm : SP E (fun i ↦ (F i).input))
    (point : SP E (fun i ↦ (F i).encode (x i))) :
    SP E (fun i ↦ .rat ((F i).price (x i))) := by
  have terms : SP E (fun i ↦ .rats (fun j ↦ (((F i).site j).w ⬝ᵥ x i j : ℤ))) := by
    refine farm.snd.fst.len.vector fun _ l j ↦ ?_
    have site := (farm.snd.fst.pull l).get (i := fun i ↦ i.2) j
    have word := (point.pull l).get (i := fun i ↦ i.2) j
    exact (site.snd.snd.snd.snd.snd.dot word).congr fun _ ↦ by simp [dotProduct]
  exact terms.sumQArray.congr fun i ↦ by simp [price]

private theorem aboveCode {E : Env Ω} {x y : ∀ i, (F i).Bid}
    (farm : SP E (fun i ↦ (F i).input))
    (left : SP E (fun i ↦ (x i).input))
    (right : SP E (fun i ↦ (y i).input)) :
    SP E (fun i ↦ .bit (decide (above (x i) (y i)))) := by
  have le := (priceCode farm right.snd).leQ (priceCode farm left.snd)
  exact (right.fst.imp (left.fst.conj le)).iff fun _ ↦ by simp only [above, beats, Int.cast_le]

private theorem winnerCode {E : Env Ω}
    (farm : SP E (fun i ↦ (F i).input))
    (data : SP E (fun i ↦ .vec (m i) fun j ↦ (v i j).input))
    (live : ∀ i, ∃ j, (v i j).yes) :
    SP E (fun i ↦ (v i (pick (winner (v i) (live i)))).input) := by
  have idx := data.len.selectIndex (R := fun i j ↦ ∀ k, above (v i j) (v i k))
    (fun i ↦ winner (v i) (live i)) ?_
  · exact data.get idx
  intro _ l j
  have entry := (data.pull l).get (i := fun i ↦ i.2) j
  refine (data.len.pull l).all (R := fun i k ↦ above (v i.1 i.2) (v i.1 k))
    fun _ r k ↦ ?_
  exact aboveCode (farm.pull (r.trans l)) (entry.pull r)
    ((data.pull (r.trans l)).get (i := fun i ↦ i.2) k)

private theorem firstCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (farm : Binary src (fun i ↦ (F i).input))
    (data : Binary src (fun i ↦ .vec (m i) fun j ↦ (v i j).input)) :
    ∃ a : ∀ i, (F i).Bid, (∀ i, ((a i).yes → ∃ j, v i j = a i) ∧
      ∀ j, above (a i) (v i j)) ∧ Binary src (fun i ↦ (a i).input) := by
  let live := fun i ↦ ∃ j, (v i j).yes
  let a := fun i ↦ if h : live i then v i (pick (winner (v i) h)) else ⟨False, 0⟩
  refine ⟨a, ?_, ?_⟩
  · intro i
    unfold a
    split
    · next h => exact ⟨fun _ ↦ ⟨_, rfl⟩, pick_spec (winner (v i) h)⟩
    · next h => exact ⟨fun bad ↦ bad.elim, fun j ok ↦ (h ⟨j, ok⟩).elim⟩
  have test : Binary src (fun i ↦ .bit (decide (live i))) := by
    refine Binary.map seed data fun _ h ↦ ?_
    exact h.len.any (R := fun i j ↦ (v i j).yes)
      fun _ l j ↦ ((h.pull l).get (i := fun i ↦ i.2) j).fst
  refine Binary.split (C := live) test ?_ ?_
  · let π := Subtype.val (p := live)
    refine Binary.map (seed.pull π) ((farm.pair data).pull π) fun _ h ↦ ?_
    exact (winnerCode h.fst h.snd (fun i ↦ i.property)).congr fun i ↦ by
      unfold a
      rw [dite_eq_left i.property]
  · let π := Subtype.val (p := fun i ↦ ¬ live i)
    refine Binary.map (seed.pull π) (farm.pull π) fun E h ↦ ?_
    have zero : SP E (fun i ↦ (F (π i)).encode 0) := by
      refine h.snd.fst.len.vec fun _ l j ↦ ?_
      have site := (h.snd.fst.pull l).get (i := fun i ↦ i.2) j
      exact site.snd.snd.snd.snd.snd.len.vector fun D _ _ ↦
        (Run.zeroQ D).congr fun _ ↦ by simp
    exact ((Run.no E).both zero).congr fun i ↦ by
      unfold a
      rw [dite_eq_right i.property]
      simp [Bid.input, π]

theorem mergeTable {b : ∀ u : Steps m, (F u.1).Bid}
    (seed : BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)))
    (farm : BitData src (fun i ↦ (F i).input))
    (count : BitData src (fun i ↦ .idx (m i)))
    (code : BitData (fun u : Steps m ↦ .pair (src u.1) (.idx u.2.val)) (fun u ↦ (b u).input)) :
    ∃ a : ∀ i, (F i).Bid, BitData src (fun i ↦ (a i).input) ∧
      ∀ i, ((a i).yes → ∃ j, b ⟨i,j⟩ = a i) ∧
        ∀ j x, (F i).beats (b ⟨i,j⟩) x → (F i).beats (a i) x := by
  let list := fun i (j : Fin (m i)) ↦ b ⟨i,j⟩
  have table : Binary src (fun i ↦ .vec (m i) fun j ↦ (list i j).input) :=
    Binary.tab (bitData_iff.mp count) (bitData_iff.mp code)
  obtain ⟨a,win,out⟩ := firstCode (v := list) (bitData_iff.mp seed) (bitData_iff.mp farm) table
  refine ⟨a, bitData_iff.mpr out, fun i ↦ ⟨(win i).1, ?_⟩⟩
  intro j x beats
  obtain ⟨yes, le⟩ := (win i).2 j beats.1
  exact ⟨yes, beats.2.trans le⟩

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Farm
