import GeneralDeltaIP.Paper3.SparseBorder

/-!
# A sufficiently large pair of bases obstructs the routing alternatives
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

open Switch (PairIndex StripLabels foot tip fold)
open Subdivision (diff)


variable [Fintype V] [Fintype I] {X Y : Set V}

theorem borderBound [Fintype J] (sparse : SparseLimit m c h k)
    (x : PairIndex J → V) (even : Even A) (safe : Safe (system a z A) C m)
    (cost : C.card ≤ c) (ix : LinearIndependent K (restrictions A X))
    (iy : LinearIndependent K (restrictions A Y)) (size : Fintype.card I = Y.ncard)
    (inj : Injective x) (sub : Set.range x ⊆ Y) (border : Switch.Border a z X x h) :
    Fintype.card J ≤ 4*k := by
  obtain ⟨F,W,_,_,l,r,o,q,u,fixed,mobile,scheme⟩ := border
  obtain ⟨f,one,ind⟩ := basisColumns A Y x iy size inj sub
  let B := A ∘ f
  have ev : Even B := fun i ↦ even (f i)
  have rows := unsigned (rowMinor a z A f one)
  obtain ⟨b,bij⟩ := pickSquare B x (stripMap B u) ind (by
    intro b i j
    convert changes a z l r o q x u inj scheme B b i j using 1 <;> congr!)
  have minor := rows.trans (allStrips a z l r o q x u scheme B b)
  exact stripLimit sparse l r (collect B q) (q '' X) (stripMap B u b) bij
    ((collectRows B q).2 ev) (transfer B q X fixed (ix.comp f one)) mobile
    (safe.below minor) cost

theorem obstruct (limit : Limit m c h n) (even : Even A)
    (safe : Safe (system a z A) C m) (cost : C.card ≤ c)
    (ix : LinearIndependent K (restrictions A X))
    (iy : LinearIndependent K (restrictions A Y)) (card : Fintype.card I = Y.ncard)
    (sep : Disjoint X Y) (flex : Switch.Flexible a z X Y h n (4*(3*n)+1)) : False := by
  rcases flex with ⟨Z,sub,large,test⟩|⟨x,inj,sub,border⟩
  · exact (not_le.mpr large) (insideBound limit even safe cost ix iy card sep sub test)
  have bound := borderBound (sparsify limit) x even safe cost ix iy card inj sub border
  simp at bound

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
