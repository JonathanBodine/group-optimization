import GroupOptimization.DeltaModularIP.Shared.Clique.DoubledCycle
import GroupOptimization.DeltaModularIP.Shared.Mark.Zones

/-! # Free shifts and triangle differences on the original labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}

def shift (e : Fin 3 → E) : Bits E := (Set.range e).indicator 1

def parity (e : Fin 3 → E) (x : Bits E) := x (e 0) + x (e 1) + x (e 2)

/-- Replace each of three entries by the sum of its two mates. -/
def omitOne (e : Fin 3 → E) : Bits E →ₗ[ZMod 2] Bits E where
  toFun x := x + parity e x • shift e
  map_add' x y := by
    have eq : parity e (x+y) = parity e x + parity e y := by
      simp only [parity,Pi.add_apply]
      ac_rfl
    rw [eq,add_smul,add_add_add_comm]
  map_smul' a x := by
    have eq : parity e (a • x) = a * parity e x := by simp [parity,mul_add]
    rw [eq,smul_add,smul_smul]
    rfl

def keep (A : Set E) : Bits E →ₗ[ZMod 2] Bits E where
  toFun x := A.indicator x
  map_add' x y := by ext i; by_cases h : i ∈ A <;> simp [h]
  map_smul' a x := by ext i; by_cases h : i ∈ A <;> simp [h]

def padded (X : Space E) (A B : Set E) := (center X A).map (keep B)

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Simultaneous replacement on disjoint triples -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}

def Apart (r : C → Fin 3 → E) (J : Finset C) :=
  (∀ i ∈ J, Injective (r i)) ∧
    ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Set.range (r i)) (Set.range (r j))

def Free (W : Space E) (r : C → Fin 3 → E) (J : Finset C) :=
  ∀ i ∈ J, shift (r i) ∈ W

def Even (W : Space E) (r : C → Fin 3 → E) (J : Finset C) :=
  ∀ i ∈ J, ∀ x ∈ W, parity (r i) x = 0

def turn (r : C → Fin 3 → E) (J : Finset C) : Bits E →ₗ[ZMod 2] Bits E where
  toFun x := x + ∑ i ∈ J, parity (r i) x • shift (r i)
  map_add' x y := by
    have eq (i) : parity (r i) (x+y) = parity (r i) x + parity (r i) y := by
      simp only [parity,Pi.add_apply]
      ac_rfl
    simp only [eq,add_smul,Finset.sum_add_distrib]
    ac_rfl
  map_smul' a x := by
    have eq (i) : parity (r i) (a • x) = a * parity (r i) x := by simp [parity,mul_add]
    simp only [eq,RingHom.id_apply,smul_add,Finset.smul_sum,smul_smul]

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Normal form for simultaneous compression by at most two inputs -/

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

/-- The exposed directions in a block are empty, a singleton, or a
triangle. A pair of independent directions with no exposed sum is
represented by two separate blocks. -/
def Shape (Z : Space M) (S : Set M) :=
  S.Subsingleton ∨ ∃ e : Fin 3 → M, Injective e ∧ Set.range e = S ∧ ∀ z ∈ Z, parity e z = 0

/-- A product of local relations with freely varying private coordinates.
The projection onto physical words is Y, and f records its marks. -/
structure Frame (t : E → C) (s : M → C) (Y : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M) : Prop where
  blocks : Clique.Independent Y t
  blockMap : ∀ A : Set C, ∀ y ∈ Y, f ((t ⁻¹' A).indicator y) = (s ⁻¹' A).indicator (f y)
  shape : ∀ i, Shape (Y.map f) (s ⁻¹' {i})
  live : ∀ j, ∃ y ∈ Y, f y j ≠ 0
  distinct : ∀ i j, s i = s j → (∀ y ∈ Y, f y i = f y j) → i = j
  expose : ∀ j, ∃ P ⊆ t ⁻¹' {s j}, (center Y P).map f = center (Y.map f) {j}

def Realizes (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (U : Space E) :=
  U ≤ Y ∧ Y ⊓ LinearMap.ker f ≤ U

def Assigns (Z : Space M) (A S : Set M) :=
  (∀ z ∈ Z, support z ⊆ A → support z ⊆ S) ∧
    (∀ z ∈ Z, support z ⊆ Aᶜ → support z ⊆ Sᶜ)

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Finding the original marked columns or a free star -/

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

def equations [Fintype E] (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) :=
  dual (Y ⊓ LinearMap.ker f)

def Reads [Fintype E] (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (x : Bits E) (j : M) := ∀ y ∈ Y, x ⬝ᵥ y = f y j

variable {I : Type}

/-- On D, the proposed word is zero except at the selected slots. -/
def Slots [Fintype E] [Fintype I] (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (B : Set E) (a : I → M) (op : Bits I →ₗ[ZMod 2] Bits I) :=
  ∃ D ⊆ B, ∃ l : I → E, Injective l ∧ Set.range l ⊆ D ∧
    ∀ y ∈ Y, ∀ w : Bits I,
      (∀ x ∈ equations Y f, support x ⊆ D → x ⬝ᵥ y = (x ∘ l) ⬝ᵥ w) ↔ op w = f y ∘ a

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # The compressed space as a physical minor followed by free-star replacements -/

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

def decode (a : Option (Fin 3 → M)) : Bits M →ₗ[ZMod 2] Bits M :=
  a.elim LinearMap.id omitOne

structure Positions (t : E → C) (s : M → C) (Y : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (c : C) (P : Set E)
    (l : ↥(s ⁻¹' {c}) → E) (a : Option (Fin 3 → M)) : Prop where
  pins : P ⊆ t ⁻¹' {c}
  inside : Set.range l ⊆ t ⁻¹' {c}
  apart : Disjoint P (Set.range l)
  injective : Injective l
  triple : ∀ e, a = some e → Injective e ∧ Set.range e = s ⁻¹' {c} ∧
    ∀ y ∈ Y, parity e (f y) = 0
  values : ∀ y ∈ Y, ∀ w : Bits M,
    (∃ x ∈ center Y P, f x = f y ∧ x ∘ l = w ∘ Subtype.val) ↔
    Set.EqOn (decode a w) (f y) (s ⁻¹' {c})

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Recovering the small surviving pieces of an internally four-connected minor -/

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

variable {I : Type}

/-- Labels in the same piece give distinct nonzero readings. -/
def Distinct (X : Space I) (t : I → C) :=
  (∀ i, ∃ x ∈ X, x i ≠ 0) ∧
    ∀ i j, t i = t j → (∀ x ∈ X, x i = x j) → i = j

def LocalMap (t : I → C) (u : Bits I →ₗ[ZMod 2] Bits I) :=
  ∀ i x, (∀ j, t j = t i → x j = 0) → u x i = 0

def survive (U : Space E) (P : Set E) (l : I → E) :=
  Replication.copies (center U P) l

def privatePart (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (P : Set E) (l : I → E) :=
  survive (Y ⊓ LinearMap.ker f) P l

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Restoring the distance bound through a compression -/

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

def ThinTest [Fintype E] (U : Space E) (t : E → C) (b : ℕ) :=
  ∀ {I : Type} [Fintype I] (P : Set E) (l : I → E), Injective l →
    Disjoint P (Set.range l) → InternalFour (survive U P l) →
    (∀ c, ((t ∘ l) ⁻¹' {c}).ncard ≤ 3) → regularDistance (survive U P l) ≤ b

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Expanding cuts from readings to physical blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Module Binary Function Relations Pair

namespace Cuts

variable {E C M : Type} {t : E → C} {s : M → C} {Y U : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

def sides (U : Space E) (S : Set E) := onSet U S ⊔ onSet U Sᶜ

theorem rank [Fintype E] (U : Space E) (S : Set E) :
    cutOrder U S + finrank (ZMod 2) (sides U S) = finrank (ZMod 2) U := by
  have zero : onSet U S ⊓ onSet U Sᶜ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    funext i
    by_contra nz
    exact (mem_onSet.mp hx.2).2 nz ((mem_onSet.mp hx.1).2 nz)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (onSet U S) (onSet U Sᶜ)
  rw [zero,finrank_bot,add_zero] at dim
  have eq (A : Set E) : finrank (ZMod 2) (onSet U A) + finrank (ZMod 2) (project U Aᶜ) =
      finrank (ZMod 2) U := by
    have h := finrank_sectionSpace_add_finrank_project U A
    rw [finrank_sectionSpace_eq_finrank_inf_ker] at h
    exact h
  have := eq S
  have h := eq Sᶜ
  rw [compl_compl] at h
  have := cutOrder_add_finrank U S
  rw [sides,dim]
  linarith!

theorem blocks (frame : Frame t s Y f) (real : Realizes Y f U) (B : Set C)
    {x : Bits E} (hx : x ∈ U) (sub : support (f x) ⊆ s ⁻¹' B) :
    (t ⁻¹' B).indicator x ∈ onSet U (t ⁻¹' B) ∧ f ((t ⁻¹' B).indicator x) = f x := by
  have eq : f ((t ⁻¹' B).indicator x) = f x := by
    rw [frame.blockMap B x (real.1 hx)]
    funext i
    by_cases hi : i ∈ s ⁻¹' B
    · exact Set.indicator_of_mem hi _
    rw [Set.indicator_of_notMem hi]
    exact (by_contra fun nz ↦ hi (sub nz) : f x i = 0).symm
  refine ⟨mem_onSet.mpr ⟨?_,Set.support_indicator_subset⟩,eq⟩
  have diff : (t ⁻¹' B).indicator x - x ∈ U :=
    real.2 ⟨Y.sub_mem (frame.blocks B x (real.1 hx)) (real.1 hx),
      LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
  simpa using U.add_mem diff hx

theorem lift (frame : Frame t s Y f) (real : Realizes Y f U) {A : Set M} {B : Set C}
    (sub : ∀ z ∈ U.map f, support z ⊆ A → support z ⊆ s ⁻¹' B) :
    onSet (U.map f) A ≤ (onSet U (t ⁻¹' B)).map f := by
  intro z hz
  obtain ⟨hit,sup⟩ := mem_onSet.mp hz
  have hs := sub z hit sup
  obtain ⟨x,hx,rfl⟩ := hit
  exact ⟨_,blocks frame real B hx hs⟩

theorem kernel (frame : Frame t s Y f) (real : Realizes Y f U) (B : Set C) :
    U ⊓ LinearMap.ker f ≤ sides U (t ⁻¹' B) ⊓ LinearMap.ker f := by
  rintro x ⟨hx,hz⟩
  have all (D : Set C) : support (f x) ⊆ s ⁻¹' D := by
    simp [LinearMap.mem_ker.mp hz]
  refine ⟨Submodule.mem_sup.mpr ⟨_,(blocks frame real B hx (all B)).1,_,
    (blocks frame real Bᶜ hx (all Bᶜ)).1,?_⟩,hz⟩
  funext i
  by_cases hi : t i ∈ B <;> simp [Set.indicator,hi]

end Cuts

theorem expandCut :
    open Finset Matrix Cap Saturation in
    open scoped Classical in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U → ∀ A B,
        Assigns (U.map f) A (s ⁻¹' B) → cutOrder U (t ⁻¹' B) ≤ cutOrder (U.map f) A := by
  intro E M C _ _ _ t s Y f frame U real A B assigns
  have sub : Cuts.sides (U.map f) A ≤ (Cuts.sides U (t ⁻¹' B)).map f := by
    rw [Cuts.sides,Cuts.sides,Submodule.map_sup]
    exact sup_le_sup (Cuts.lift frame real assigns.1)
      (Cuts.lift frame real (B := Bᶜ) assigns.2)
  have := Submodule.finrank_mono sub
  have := Submodule.finrank_mono (Cuts.kernel frame real B)
  have := finrank_map_add_finrank_inf_ker U f
  have := finrank_map_add_finrank_inf_ker (Cuts.sides U (t ⁻¹' B)) f
  have := Cuts.rank U (t ⁻¹' B)
  have := Cuts.rank (U.map f) A
  linarith!

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # The three-coordinate parity functional and the free shift -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Relations Binary Function
open scoped Classical

variable {E : Type} {e : Fin 3 → E}

theorem omitOne_apply (e : Fin 3 → E) (x : Bits E) (i : E) :
    omitOne e x i = x i + parity e x * shift e i := rfl

theorem shift_on (e : Fin 3 → E) (j : Fin 3) : shift e (e j) = 1 :=
  Set.indicator_of_mem (Set.mem_range_self j) _

theorem parity_shift (inj : Injective e) : parity e (shift e) = 1 := by
  simp only [parity,shift,Set.indicator,Set.mem_range,inj.eq_iff,exists_eq,ite_true,
    Pi.one_apply,CharTwo.add_self_eq_zero,zero_add]

theorem shift_dot [Fintype E] (inj : Injective e) (x : Bits E) :
    shift e ⬝ᵥ x = parity e x := by
  have eq : (∑ j, x (e j)) = shift e ⬝ᵥ x := by
    refine Fintype.sum_of_injective e inj _ _ ?_ ?_
    · intro i out
      rw [shift,Set.indicator_of_notMem out,zero_mul]
    intro j
    rw [shift_on,one_mul]
  rw [← eq,Fin.sum_univ_three]
  rfl

theorem omitOne_symmetric [Fintype E] (inj : Injective e) (x y : Bits E) :
    omitOne e x ⬝ᵥ y = x ⬝ᵥ omitOne e y := by
  change (x + parity e x • shift e) ⬝ᵥ y = x ⬝ᵥ (y + parity e y • shift e)
  rw [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    dotProduct_comm x (shift e),shift_dot inj,shift_dot inj,smul_eq_mul,smul_eq_mul,mul_comm]

end GroupOptimization.DeltaModularIP.Shared.Device
