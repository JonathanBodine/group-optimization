import GeneralDeltaIP.Paper3.KpChargeLegs

/-!
# Gluing local prices and pinning the internal physical arms
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Charge

open Matrix Binary Relations Block Clique Function
open Module (finrank)
open scoped Classical


variable {E M : Type} [Fintype E] [Fintype M] {k : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M} {i : E} {w : Bits E} {a : M}


open Signed Routing

variable {m : ℕ} {P : Fin m → Set (M ⊕ E)} {r : M ⊕ E → Fin m}
    {c : ∀ i, Choice X t f g R Y i}

variable {W : Space E} {s : ∀ i, Legs c r i} {x : Bits E} {p : Bits M} {u : Bits (Fin k)}

def arm (s : ∀ i, Legs c r i) : M ⊕ E → M ⊕ E → Option E
  | .inl a, .inr i => (s i).leg a
  | .inr i, .inl a => (s i).leg a
  | _, _ => none

def Reads (s : ∀ i, Legs c r i) (x : Bits E) (h : Bits (M ⊕ E)) :=
  ∀ a ∈ body (sees X t f R) R, ∀ b ∈ body (sees X t f R) R, ∀ l,
    (stars (sees X t f R)).adj a b l → value x (arm s a b) = h a + h b

theorem play_reads (s : ∀ i, Legs c r i) (v : Bits (Fin m)) :
    Reads s (play c r v) (v ∘ r) := by
  rintro (a|i) ha (b|j) hb l edge
  · exact False.elim edge
  · exact (s j).exact _ hb _ edge.1
  · exact ((s i).exact _ ha _ edge.1).trans (add_comm _ _)
  exact False.elim edge

theorem reads (s : ∀ i, Legs c r i) (tr : Traced X f g x p u)
    (off : ∀ e ∈ pinSet c, x e = 0) :
    ∃ h, Reads s x h ∧ ∀ a, h (.inl a) = p a := by
  choose h hit using fun i ↦ (s i).align p u x (fun _ hz ↦ tr _ (Section.mem.mp hz).1)
    (fun _ he ↦ off _ (Set.mem_iUnion.mpr ⟨i,he⟩))
  refine ⟨Sum.elim p h,?_,fun _ ↦ rfl⟩
  rintro (a|i) ha (b|j) hb l edge
  · exact False.elim edge
  · exact hit j hb _ edge.1
  · exact (hit i ha _ edge.1).trans (add_comm _ _)
  exact False.elim edge

theorem recover_zero (vis : Visible X t f g R Y) (s : ∀ i, Legs c r i)
    (tr : Traced X f g x p 0) (off : ∀ e ∈ pinSet c, x e = 0)
    (zero : Set.EqOn p 0 Y) {h : Bits (M ⊕ E)} (edges : Reads s x h)
    (matchP : ∀ a, h (.inl a) = p a) (vanish : Set.EqOn h 0 (body (sees X t f R) R)) :
    x = 0 := by
  have same : Set.EqOn p 0 R := fun a ha ↦
    (matchP a).symm.trans (vanish (show Sum.inl a ∈ body (sees X t f R) R from ha))
  have clear := trace_zero vis tr zero same
  ext e
  let i := t e
  apply (s i).detects x (fun _ hz ↦ clear _ (Section.mem.mp hz).1)
    (fun _ he ↦ off _ (Set.mem_iUnion.mpr ⟨i,he⟩)) _ e (show t e = i from rfl)
  intro nt a ha
  have left : Sum.inl a ∈ body (sees X t f R) R := ha.2
  have right : Sum.inr i ∈ body (sees X t f R) R := nt
  have eq := edges _ left _ right 0 ⟨ha,trivial⟩
  rw [vanish left,vanish right,Pi.zero_apply,Pi.zero_apply,zero_add] at eq
  exact eq

def pins (s : ∀ i, Legs c r i) :=
  pinSet c ∪ {e | ∃ a ∈ body (sees X t f R) R, ∃ b ∈ body (sees X t f R) R, ∃ l,
    (stars (sees X t f R)).adj a b l ∧ r a = r b ∧ arm s a b = some e}

theorem pin_sub (s : ∀ i, Legs c r i) : pinSet c ⊆ pins s := Set.subset_union_left

theorem zero_inside (s : ∀ i, Legs c r i) (off : ∀ e ∈ pins s, x e = 0)
    {a b : M ⊕ E} (ha : a ∈ body (sees X t f R) R) (hb : b ∈ body (sees X t f R) R)
    {l} (edge : (stars (sees X t f R)).adj a b l) (eq : r a = r b) :
    value x (arm s a b) = 0 := by
  cases val : arm s a b with
  | none => rfl
  | some e => exact off _ (.inr ⟨a,ha,b,hb,l,edge,eq,val⟩)

theorem play_center (vis : Visible X t f g R Y)
    (dualEq : dual W = X ⊓ LinearMap.ker f ⊓ LinearMap.ker g)
    (s : ∀ i, Legs c r i) (v : Bits (Fin m)) : play c r v ∈ center W (pins s) := by
  obtain ⟨p,tr,off⟩ := pure_trace vis c r v
  refine Wing.mem_center_iff.mpr ⟨(mem_iff_traced dualEq).mpr ⟨p,0,tr⟩,?_⟩
  rintro e (he|⟨a,ha,b,hb,l,edge,eq,lab⟩)
  · exact off _ he
  have val := play_reads s v a ha b hb l edge
  rw [lab,Function.comp_apply,Function.comp_apply,eq,CharTwo.add_self_eq_zero] at val
  exact val

end Kp.Charge

end GroupOptimization.GeneralDeltaIP.Paper.S3
