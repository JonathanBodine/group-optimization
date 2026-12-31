import GeneralDeltaChallenges.FlowGlue
import GeneralDeltaChallenges.FlowScalar
import GeneralDeltaChallenges.FlowCertificate
import GeneralDeltaIP.FlowMoves.Flip
import GeneralDeltaIP.FarmLP.Numbering

/-! # Numbered slots for all gadgets, with signed public terminals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open FlowScalar Cone Terrain.Sorted.Farm
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    {A : Fin s → Path n} {T : Fin s → Menu G} {D : Fin s → Gadget}

def sizes (D : Fin s → Gadget) (i : Fin s) := 3 + (D i).n
def widths (D : Fin s → Gadget) (i : Fin s) := (D i).m

abbrev V (n : ℕ) (D : Fin s → Gadget) := Fin (full n (sizes D)).n
abbrev E (D : Fin s → Gadget) := Fin (blocks (widths D)).n

def pub (D : Fin s → Gadget) (v : Fin n) : V n D := (full n (sizes D)).e.symm (.inl v)
def priv (n : ℕ) (D : Fin s → Gadget) (i : Fin s) (j : Fin (sizes D i)) : V n D :=
  (full n (sizes D)).e.symm (.inr ⟨i,j⟩)

def addr (D : Fin s → Gadget) (i : Fin s) (j : Fin (D i).m) : E D :=
  (blocks (widths D)).e.symm ⟨i,j⟩

def part {H : Type} (x : E D → H) (i : Fin s) (j : Fin (D i).m) := x (addr D i j)

def pack {H : Type} (D : Fin s → Gadget) (y : ∀ i, Fin (D i).m → H) (e : E D) :=
  let p := (blocks (widths D)).e e
  y p.1 p.2

@[simp] theorem part_pack {H : Type} (y : ∀ i, Fin (D i).m → H) (i) :
    part (pack D y) i = y i := by
  funext j
  unfold part pack addr
  rw [Equiv.apply_symm_apply]

theorem edges {H : Type} [AddCommMonoid H] (D : Fin s → Gadget) (f : E D → H) :
    ∑ e, f e = ∑ i, ∑ j : Fin (D i).m, f (addr D i j) := by
  rw [← (blocks (widths D)).e.symm.sum_comp f,Fintype.sum_sigma]
  rfl

@[simp] theorem pub_priv (v : Fin n) (i j) : pub D v ≠ priv n D i j := by
  simp [pub,priv]

@[simp] theorem priv_priv (i : Fin s) (j k : Fin (sizes D i)) :
    priv n D i j = priv n D i k ↔ j = k := by simp [priv]

def place (A : Fin s → Path n) (D : Fin s → Gadget) (i : Fin s) (k : Fin 3) : State (V n D) :=
  match A i k with
  | some (v,b) => (pub D v,b)
  | none => (priv n D i (k.castAdd (D i).n),true)

def slot (A : Fin s → Path n) (D : Fin s → Gadget) (i : Fin s)
    (j : Fin (3+(D i).n)) : State (V n D) :=
  Fin.addCases (place A D i) (fun k ↦ (priv n D i (k.natAdd 3),true)) j

@[simp] theorem first (i : Fin s) (j : Fin 3) :
    slot A D i (j.castAdd (D i).n) = place A D i j := by simp [slot]

@[simp] theorem last (i : Fin s) (j : Fin (D i).n) :
    slot A D i (j.natAdd 3) = (priv n D i (j.natAdd 3),true) := by simp [slot]

structure Setup (A : Fin s → Path n) (D : Fin s → Gadget) : Prop where
  inj : ∀ i, Function.Injective fun j ↦ (slot A D i j).1
  loopless : ∀ i j, (D i).tail j ≠ (D i).head j

theorem setup {r} (h : Valid A T r) (ok : ∀ i, (D i).Valid (T i)) : Setup A D := by
  refine ⟨?_,fun i ↦ (ok i).loopless⟩
  intro i j l eq
  induction j using Fin.addCases <;> induction l using Fin.addCases <;>
    simp only [first,last] at eq
  · rename_i j l
    unfold place at eq
    split at eq <;> split at eq
    · simp only [pub,Equiv.apply_eq_iff_eq,Sum.inl.injEq] at eq
      subst_vars
      rw [h.separate i j l _ _ _ (by assumption) (by assumption)]
    · exact (pub_priv _ _ _ eq).elim
    · exact (pub_priv _ _ _ eq.symm).elim
    exact (priv_priv ..).mp eq
  · unfold place at eq
    split at eq
    · exact (pub_priv _ _ _ eq).elim
    exact (priv_priv ..).mp eq
  · unfold place at eq
    split at eq
    · exact (pub_priv _ _ _ eq.symm).elim
    exact (priv_priv ..).mp eq
  exact (priv_priv ..).mp eq

def Setup.localArc (h : Setup A D) (i : Fin s) (j : Fin (D i).m) : Dart (V n D) :=
  ⟨slot A D i ((D i).head j),slot A D i ((D i).tail j),
    fun eq ↦ h.loopless i j ((h.inj i eq).symm)⟩

def Setup.graph (h : Setup A D) := pack D h.localArc

@[simp] theorem Setup.graph_at (h : Setup A D) (i j) :
    h.graph (addr D i j) = h.localArc i j := congrFun (part_pack h.localArc i) j

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Glue
