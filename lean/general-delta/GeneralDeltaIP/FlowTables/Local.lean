import GeneralDeltaIP.FlowTables.Spec
import GeneralDeltaIP.FlowTables.Physical

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


open Gain PortMap Terrain.Sorted

variable {J : Base} {t f q : ℕ} {S : Shore.Family J.n} {p : Fin J.n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel J.n (J.n*3) f}
    {A : Matrix (Fin (J.n*3)) (Fin t) ℤ} {P : Fin J.n → Terminals.Path t}
    {e : Fin J.n ≃ Shore.Cells S} {I : Gain.Box J.n} {c : Fin J.n → ℤ}
    {b : ∀ i, Fin (p i) → ℤ} {d : Fin t → ℤ}
    {T : Fin J.n → Menu J.L.G} {x : ∀ i, Fin (T i).size → Shore.Domain S i → ℤ}

def box {n : ℕ} (S : Shore.Family n) (I : Gain.Box n) (i : Fin n) : Gain.Box (S i).card :=
  ⟨I.lower ∘ Shore.label S i, I.upper ∘ Shore.label S i, fun _ ↦ I.bounds _⟩

def Good (J : Base) {S : Shore.Family J.n} {p : Fin J.n → ℕ}
    (D : Boards (Shore.Domain S) p) (b : ∀ i, Fin (p i) → ℤ)
    (I : Gain.Box J.n) (c : Fin J.n → ℤ)
    (T : Fin J.n → Menu J.L.G) (x : ∀ i, Fin (T i).size → Shore.Domain S i → ℤ) :=
  ∀ i, Correct (D i) (b i) (box S I i) (J.L.γ ∘ Shore.label S i)
    (c ∘ Shore.label S i) (T i) (x i)

structure Targets (J : Base) {S : Shore.Family J.n} {p : Fin J.n → ℕ}
    (D : Boards (Shore.Domain S) p) (F : PortMap.Panel J.n (J.n*3) f)
    (A : Matrix (Fin (J.n*3)) (Fin t) ℤ) (b : ∀ i, Fin (p i) → ℤ) (d : Fin t → ℤ) : Prop where
  localEq : ∀ z, J.T *ᵥ z = J.f → ∀ i, (D i).T *ᵥ (z ∘ Shore.label S i) = b i
  globalEq : ∀ z, J.T *ᵥ z = J.f → F.back A *ᵥ z = d
  check : (∃ z, J.T *ᵥ z = J.f) → ∀ z, (∀ i, (D i).T *ᵥ (z ∘ Shore.label S i) = b i) →
    F.back A *ᵥ z = d → J.T *ᵥ z = J.f

def model (J : Base) {S : Shore.Family J.n} (P : Fin J.n → Terminals.Path t)
    (T : Fin J.n → Menu J.L.G) (x : ∀ i, Fin (T i).size → Shore.Domain S i → ℤ)
    (d : Fin t → ℤ) : Model J t where
  A i := path (P i)
  T i := menu (P i) (T i)
  d := d
  N i := (S i).card
  π := Shore.label S
  x i := x i ∘ index (P i) (T i)

include D I c in
theorem word_part (part : Shore.Partition S) (y : Tables.Pick (model J P T x d).T)
    (i : Fin J.n) :
    (model J P T x d).word y ∘ Shore.label S i = x i (index (P i) (T i) (y i)) := by
  let U := panelFarm S D P 0 I c
  exact congrFun (Farm.parts_recover (U := U) (π := Shore.label S)
    (panelBijective part) (fun i ↦ x i (index (P i) (T i) (y i)))) i

theorem public_eq (part : Shore.Partition S)
    (he : ⇑e.symm = Shore.physical S) (hm : panelMatches D (Shore.ports J.n) e F)
    (ok : ∀ i, Placed (rows A i) (P i)) (z : Fin J.n → ℤ)
    (y : Tables.Pick (model J P T x d).T)
    (eq : ∀ i, (menu (P i) (T i)).q (y i) =
      fuse (P i) (FlowPrivate.trace (D i) (z ∘ Shore.label S i))) (v : Fin t) :
    Tables.total (model J P T x d).A (model J P T x d).T y v.succ = (F.back A *ᵥ z) v := by
  rw [public_matrix part he hm ok,Tables.total,Finset.sum_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  change Tables.emit (path (P i)) ((menu (P i) (T i)).q (y i)) v.succ = _
  rw [eq,realEmit]

end Wire
end GroupOptimization.GeneralDeltaIP.Flow
