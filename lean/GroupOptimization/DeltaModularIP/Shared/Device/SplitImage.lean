import GroupOptimization.DeltaModularIP.Shared.Device.Cut
import GroupOptimization.DeltaModularIP.Shared.Binary.Width

/-! # Binary spaces close to products on blocks of at most three labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}

def Pieces (U : Space E) :=
  ∃ (C : Type) (_ : Fintype C) (t : E → C), Clique.Independent U t ∧
    ∀ c, (t ⁻¹' {c}).ncard ≤ 3

def Near (U : Space E) (a : ℕ) :=
  ∃ R, Pieces R ∧ distance U R ≤ a

def Tight [Fintype E] (U : Space E) (a : ℕ) :=
  finrank (ZMod 2) U ≤ a ∨ Fintype.card E ≤ finrank (ZMod 2) U + a

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Tracking the projections of small cuts across two compressions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

def clipped (U : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (B : Set E) (A : Set M) :=
  project ((U.map (keep B)).map f) A

def OnCuts (K : ∀ {I : Type} [Fintype I], Space I → ℕ → Prop)
    [Fintype E] (U : Space E) (g : ℕ → ℕ) :=
  ∀ S : Set E, K (project U S) (g (cutOrder U S)) ∨ K (project U Sᶜ) (g (cutOrder U S))

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # A large pair join and the two compression steps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

def localCuts [Fintype E] (U : Space E) (g : ℕ → ℕ) :=
  OnCuts (fun V b ↦ Near V b) U g

def Polarity [Fintype E] (U W : Space E) := W = U ∨ W = dual U

def WideJoin [Fintype E] (U : Space E) (h b : ℕ) :=
  ∃ (W J : Space E) (S : Set E), Polarity U W ∧ distance W J ≤ h ∧ Pair.Join J S ∧
    ¬ Near (project U S) b ∧ ¬ Near (project U Sᶜ) b

def moved (g : ℕ → ℕ) (h w : ℕ) := g (w+2*h) + (w+2*h) + h

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Two successive compressions before a pair join -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

/-- One choice of polarity, one edit of bounded distance, then any
simultaneous family of blocks in the split form. -/
def Step [Fintype E] (U : Space E) (V : Space M) (h : ℕ) :=
  ∃ (C : Type) (_ : Fintype C) (t : E → C) (s : M → C) (Y W Z : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f ∧ Polarity U W ∧ distance W Z ≤ h ∧ Realizes Y f Z ∧ Z.map f = V

def budget (g : ℕ → ℕ) (h w : ℕ) := moved g h w + w

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Splitting two independent readings with no exposed sum -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

/-- The words in the annihilator of the zero fiber give the complete
list of nonzero exposed readings. Two live readings may occur together. -/
structure Listed [Fintype E] (t : E → C) (s : M → C) (Y : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M) : Prop where
  blocks : Clique.Independent Y t
  blockMap : ∀ A : Set C, ∀ y ∈ Y, f ((t ⁻¹' A).indicator y) = (s ⁻¹' A).indicator (f y)
  shape : ∀ i, Shape (Y.map f) (s ⁻¹' {i}) ∨ (s ⁻¹' {i}).ncard = 2
  live : ∀ j, ∃ y ∈ Y, f y j ≠ 0
  distinct : ∀ i j, s i = s j → (∀ y ∈ Y, f y i = f y j) → i = j
  witness : ∀ j, ∃ x, Pair.Elementary (equations Y f) x ∧
    support x ⊆ t ⁻¹' {s j} ∧ Reads Y f x j
  account : ∀ i x, Pair.Elementary (equations Y f) x → support x ⊆ t ⁻¹' {i} →
    (∀ y ∈ Y, x ⬝ᵥ y = 0) ∨ ∃ j ∈ s ⁻¹' {i}, Reads Y f x j

def split (s : M → C) (j : M) : C × Option M :=
  (s j, if (s ⁻¹' {s j}).ncard = 2 then some j else none)

def Colour [Fintype E] (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (t : E → C) :=
  ∀ x, Pair.Elementary (equations Y f) x →
    (∃ i, support x ⊆ t ⁻¹' {i}) ∧
    ((∀ y ∈ Y, x ⬝ᵥ y = 0) ∨ ∃ j, Reads Y f x j ∧ support x ⊆ t ⁻¹' {s j})

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Input forms exposed by pins in an arbitrary binary relation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

abbrev Form (I : Type) := Bits I →ₗ[ZMod 2] ZMod 2

variable {I E M C : Type} {t : E → C} {u : I → C} {s : M → C}
    {R : Relations.Rel E I} {g : M → Form I} {f : Bits E →ₗ[ZMod 2] Bits M}
    {i : C} {x : Bits E} {v : Bits (E ⊕ I)} {a : Form I}

def fiberZero (R : Relations.Rel E I) := (R ⊓ LinearMap.ker (marks E I)).map (phys E I)

def Detected (R : Relations.Rel E I) (B : Set E) (a : Form I) :=
  a ≠ 0 ∧ ∃ P ⊆ B, attainable R P = LinearMap.ker a

def Gives [Fintype E] (R : Relations.Rel E I) (x : Bits E) (a : Form I) :=
  ∀ v ∈ R, x ⬝ᵥ phys E I v = a (marks E I v)

structure Inputs (t : E → C) (u : I → C) (R : Relations.Rel E I) : Prop where
  blocks : Clique.Independent R (Sum.elim t u)
  full : R.map (marks E I) = ⊤
  two : ∀ i, (u ⁻¹' {i}).ncard ≤ 2

structure Catalog (t : E → C) (R : Relations.Rel E I) (s : M → C) (g : M → Form I) : Prop where
  exactList : ∀ i a, Detected R (t ⁻¹' {i}) a ↔ ∃ j, s j = i ∧ g j = a
  distinct : ∀ j k, s j = s k → g j = g k → j = k

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Physical expansion and compression via exact input pin tests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {I E M C : Type} {t : E → C} {u : I → C} {s : M → C}
    {R : Relations.Rel E I} {g : M → Form I} {f : Bits E →ₗ[ZMod 2] Bits M}
    {i : C} {x : Bits E} {v : Bits (E ⊕ I)} {a : Form I}

/-- Supply any subspace of joint input assignments. -/
def feed (R : Relations.Rel E I) (Q : Space I) :=
  (R ⊓ Q.comap (marks E I)).map (phys E I)

/-- Ordinary untouched labels can be represented as single-bit identity
devices. No restriction is placed on the size of a physical block. -/
def Compression (U : Space E) (V : Space M) :=
  ∃ (I C : Type) (_ : Fintype I) (_ : Fintype C)
    (t : E → C) (u : I → C) (R : Relations.Rel E I) (s : M → C) (g : M → Form I),
    Inputs t u R ∧ Catalog t R s g ∧ V ≤ LinearMap.range (LinearMap.pi g) ∧
    U = feed R (V.comap (LinearMap.pi g))

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # The branch-width test for the final join -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

def WidthJoin [Fintype E] (U : Space E) (h b : ℕ) :=
  ∃ (W J : Space E) (S : Set E), Polarity U W ∧ distance W J ≤ h ∧ Pair.Join J S ∧
    b < branchWidth (project U S) ∧ b < branchWidth (project U Sᶜ)

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Rank and corank bounds under projection and edits -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Relations Module
open scoped Classical

variable {E : Type} [Fintype E] {U V : Space E} {a b : ℕ}

theorem tight_iff : Tight U a ↔ distance U ⊥ ≤ a ∨ distance U ⊤ ≤ a := by
  rw [distance_comm U ⊥,distance_of_le bot_le,distance_of_le le_top,
    finrank_bot,Nat.sub_zero,finrank_top,finrank_pi,Nat.sub_le_iff_le_add,add_comm a]
  rfl

theorem Tight.mono (ht : Tight U a) (le : a ≤ b) : Tight U b :=
  ht.imp (fun h ↦ h.trans le) (fun h ↦ h.trans (Nat.add_le_add_left le _))

theorem Tight.near (ht : Tight U a) : Near U a := by
  have small (e : E) : (id ⁻¹' {e} : Set E).ncard ≤ 3 := by simp
  rcases tight_iff.mp ht with low|high
  · refine ⟨⊥,⟨E,inferInstance,id,?_,small⟩,low⟩
    intro S x hx
    rw [Submodule.mem_bot] at hx
    simp [hx]
  exact ⟨⊤,⟨E,inferInstance,id,fun _ _ _ ↦ Submodule.mem_top,small⟩,high⟩

theorem Tight.dual (ht : Tight U a) : Tight (Binary.dual U) a := by
  have rank := finrank_add_finrank_dual U
  unfold Tight at *
  rcases ht with low|high
  · right
    exact rank.symm.trans_le ((Nat.add_le_add_right low _).trans_eq (Nat.add_comm ..))
  left
  rw [finrank_dual,Nat.sub_le_iff_le_add,add_comm a]
  exact high

theorem Tight.projection (ht : Tight U a) (S : Set E) : Tight (project U S) a := by
  rcases ht with low|high
  · exact .inl ((finrank_project_le U S).trans low)
  right
  have h : finrank (ZMod 2) (Binary.dual (project U S)) ≤ a := by
    rw [dual_project]
    refine (Submodule.finrank_mono (sectionSpace_le_project _ _)).trans
      ((finrank_project_le _ _).trans ?_)
    rw [finrank_dual,Nat.sub_le_iff_le_add,add_comm a]
    exact high
  exact (finrank_add_finrank_dual (project U S)).symm.trans_le (Nat.add_le_add_left h _)

theorem Tight.edit (ht : Tight U a) (d : distance U V ≤ b) : Tight V (a+b) := by
  have move (R : Space E) (near : distance U R ≤ a) : distance V R ≤ a+b := by
    rw [distance_comm] at d
    rw [add_comm]
    exact (distance_triangle V U R).trans (Nat.add_le_add d near)
  exact tight_iff.mpr ((tight_iff.mp ht).imp (move ⊥) (move ⊤))

theorem Tight.opposite {S : Set E} (ht : Tight (project U S) a) :
    Tight (project (Binary.dual U) S) (a + cutOrder U S) := by
  apply ht.dual.edit
  rw [dual_project,← cutOrder_eq_distance,cutOrder_dual]

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Separating the two marked directions of a binary block -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Function Relations Finset
open scoped Classical

variable {E M C : Type} [Fintype E] {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

namespace Listed

private theorem separate (h : Listed t s Y f) {i j : M} (same : s i = s j) (ne : i ≠ j) :
    ∃ x ∈ Y, f x i = 1 ∧ f x j = 0 := by
  have one : ∀ v : ZMod 2, v ≠ 0 → v = 1 := by decide
  obtain ⟨z,hz,nz⟩ := h.live j
  by_contra absent
  have scale (y) (hy : y ∈ Y) : f y i = f y j * f z i := by
    have zero : f (y - f y j • z) j = 0 := by simp [one _ nz]
    have off : f (y - f y j • z) i = 0 :=
      by_contra fun hit ↦ absent ⟨_,Y.sub_mem hy (Y.smul_mem _ hz),one _ hit,zero⟩
    simpa [sub_eq_zero] using off
  obtain ⟨x,hx,nx⟩ := h.live i
  have zi : f z i = 1 := one _ fun zero ↦ nx (by rw [scale x hx,zero,mul_zero])
  exact ne (h.distinct i j same fun y hy ↦ by rw [scale y hy,zi,mul_one])

theorem prescribe (h : Listed t s Y f) {i j : M} (same : s i = s j) (ne : i ≠ j)
    (a b : ZMod 2) : ∃ y ∈ Y, f y i = a ∧ f y j = b := by
  obtain ⟨x,hx,xi,xj⟩ := h.separate same ne
  obtain ⟨z,hz,zj,zi⟩ := h.separate same.symm ne.symm
  exact ⟨_,Y.add_mem (Y.smul_mem a hx) (Y.smul_mem b hz),by simp [xi,zi],by simp [xj,zj]⟩

private theorem localize (h : Listed t s Y f) (A : Set (C × Option M)) (y : Bits E)
    (hy : y ∈ Y) (c : C) :
    ∃ z ∈ Y, Set.EqOn (f z) ((split s ⁻¹' A).indicator (f y)) (s ⁻¹' {c}) := by
  by_cases size : (s ⁻¹' {c}).ncard = 2
  · obtain ⟨i,j,ne,eq⟩ := Set.ncard_eq_two.mp size
    have ci : s i = c := eq.symm.subset (.inl rfl)
    have cj : s j = c := eq.symm.subset (.inr rfl)
    let w := (split s ⁻¹' A).indicator (f y)
    obtain ⟨z,hz,zi,zj⟩ := h.prescribe (ci.trans cj.symm) ne (w i) (w j)
    rw [eq]
    exact ⟨z,hz,by rintro k (rfl|rfl); exact zi; exact zj⟩
  have same (j) (hj : s j = c) : split s j = (c,none) := by simp [split,hj,size]
  by_cases hit : (c,none) ∈ A
  · refine ⟨y,hy,fun j hj ↦ (Set.indicator_of_mem ?_ _).symm⟩
    change split s j ∈ A
    rwa [same j hj]
  refine ⟨0,Y.zero_mem,?_⟩
  intro j hj
  have out : j ∉ split s ⁻¹' A := fun mem ↦ hit ((same j hj) ▸ (show split s j ∈ A from mem))
  rw [map_zero,Set.indicator_of_notMem out,Pi.zero_apply]

theorem split_independent [Fintype C] (h : Listed t s Y f) :
    Clique.Independent (Y.map f) (split s) := by
  rintro A _ ⟨y,hy,rfl⟩
  choose z hz eq using h.localize A y hy
  refine ⟨∑ c, (t ⁻¹' {c}).indicator (z c),Y.sum_mem (fun c _ ↦ h.blocks _ _ (hz c)),?_⟩
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply]
  rw [sum_eq_single_of_mem (s j) (mem_univ _)]
  · rw [h.blockMap _ _ (hz _),Set.indicator_of_mem (show j ∈ s ⁻¹' {s j} from rfl)]
    exact eq (s j) (show j ∈ s ⁻¹' {s j} from rfl)
  intro c _ ne
  rw [h.blockMap _ _ (hz c)]
  exact Set.indicator_of_notMem (show j ∉ s ⁻¹' {c} from ne.symm) _

theorem split_shape (h : Listed t s Y f) (i : C × Option M) :
    Shape (Y.map f) (split s ⁻¹' {i}) := by
  obtain ⟨c,j⟩ := i
  by_cases size : (s ⁻¹' {c}).ncard = 2
  · left
    intro a ha b hb
    change split s a = (c,j) at ha
    change split s b = (c,j) at hb
    have ca : s a = c := congrArg Prod.fst ha
    have cb : s b = c := congrArg Prod.fst hb
    simpa [split,ca,cb,size] using ha.trans hb.symm
  have eq : split s ⁻¹' {(c,j)} = {a ∈ s ⁻¹' {c} | none = j} := by
    ext a
    change split s a = (c,j) ↔ s a = c ∧ none = j
    by_cases same : s a = c <;> simp [split,same,size]
  rw [eq]
  cases j with
  | none =>
    simp
    exact (h.shape c).resolve_right size
  | some j => left; simp

end Listed

theorem splitImage :
    open Matrix Module Binary Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Listed t s Y f → Clique.Independent (Y.map f) (split s) ∧
        ∀ i, Shape (Y.map f) (split s ⁻¹' {i}) := by
  intro E M C _ _ _ t s Y f listed
  exact ⟨listed.split_independent,listed.split_shape⟩

end GroupOptimization.DeltaModularIP.Shared.Device
