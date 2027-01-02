import GroupOptimization.DeltaModularIP.Shared.ForestLift.ForestRegions
import GroupOptimization.DeltaModularIP.Shared.StarCode.StarMachine
import GroupOptimization.Minimization.Vectors

/-! # A common forest computed layer by layer -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)}

def neighbors (a z : Fin N → Fin m) (x y : Fin m) := ∃ e, adjacent a z e x y

def expand (a z : Fin N → Fin m) (F S : Finset (Fin m)) :=
  S ∪ Finset.univ.filter (fun x ↦ x ∉ F ∧ ∃ y ∈ S, neighbors a z x y)

def ball (a z : Fin N → Fin m) (F G : Finset (Fin m)) : ℕ → Finset (Fin m)
  | 0 => G
  | n+1 => expand a z F (ball a z F G n)

def layer (a z : Fin N → Fin m) (F G : Finset (Fin m)) (x : Fin m) :=
  #{i : Fin m | x ∉ ball a z F G i.val}

def earlier (a z : Fin N → Fin m) (F G : Finset (Fin m)) (x : Fin m) : Finset (Fin m) :=
  {y | y ∈ ball a z F G m ∧ neighbors a z x y ∧ layer a z F G y < layer a z F G x}

def prefer (x : Fin m) (S : Finset (Fin m)) :=
  if h : S.Nonempty then S.min' h else x

def parent (a z : Fin N → Fin m) (F G : Finset (Fin m)) (x : Fin m) :=
  if x ∈ ball a z F G m then prefer x (earlier a z F G x) else x

def barrier (A : Fin 4 → Finset (Fin m)) :=
  removed fun i : View ↦ A i.castSucc

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Path membership by bounded parent iteration -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)}

def visits (up : Fin m → Fin m) (v : Fin m) : Set (Fin m) :=
  {t | up t ≠ t ∧ ∃ j : Fin m, up^[j.val] v = t}

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Reading all forest paths by iterating the parent function -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open ForestLift GroupSFM GroupSFM.Machine Gain.Reading
open scoped Classical

private theorem reaches {m : ℕ} (T : ForestLift.Tree (Fin m)) (valid : Valid T)
    {t v : Fin m} (mem : t ∈ T.P v) : ∃ j < T.ht v, T.up^[j] v = t := by
  have active : v ∈ live T := by
    by_contra h
    rw [valid.1 v h] at mem
    exact mem
  have down := valid.2 v active
  by_cases eq : t = v
  · exact ⟨0,by omega,eq.symm⟩
  have prev : t ∈ T.P (T.up v) := by
    rw [T.prev]
    exact ⟨mem,eq⟩
  obtain ⟨j,hj,hit⟩ := reaches T valid prev
  exact ⟨j+1,by omega,by rw [Function.iterate_succ_apply,hit]⟩
termination_by T.ht v

private theorem nested_iterate {m : ℕ} (T : ForestLift.Tree (Fin m)) (j : ℕ) (v : Fin m) :
    T.P (T.up^[j] v) ⊆ T.P v := by
  induction j with
  | zero => exact Set.Subset.rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',T.prev]
    exact Set.sdiff_subset.trans ih

theorem traversal :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair StarCode in
    ∀ {m : ℕ} (T : ForestLift.Tree (Fin m)), Valid T →
      (∀ v, v ∈ T.P v ↔ T.up v ≠ v) → (∀ v, T.ht v ≤ m) → ∀ v, T.P v = visits T.up v := by
  intro m T valid active bound v
  ext t
  constructor
  · intro h
    obtain ⟨j,hj,hit⟩ := reaches T valid h
    exact ⟨(active t).mp (T.active h),⟨j,hj.trans_le (bound v)⟩,hit⟩
  rintro ⟨ne,j,hit⟩
  apply nested_iterate T j.val v
  rw [hit]
  exact (active t).mpr ne

theorem walkCode :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair StarCode in
    ∀ {Ω : Type} {E : Env Ω} {m j : Ω → ℕ}
      {up : ∀ i, Fin (m i) → Fin (m i)} {v : ∀ i, Fin (m i)},
      SP E (fun i ↦ Path.labels (up i)) → SP E (fun i ↦ .idx (v i).val) →
      SP E (fun i ↦ .idx (j i)) → SP E (fun i ↦ .idx ((up i)^[j i] (v i)).val) := by
  intro Ω E m j up v data start count
  let state := fun i k ↦ (up i)^[k] (v i)
  have store : Storage E j (fun i k ↦ .idx (state i k).val) (fun _ _ _ ↦ True) := by
    constructor
    · exact (data.len.idx_time.pull Sigma.fst).mono fun i ↦ (state i.1 i.2.val).isLt
    exact GroupSFM.Machine.Small.const 0
  refine count.fold start store fun _ l _ current ↦ ?_
  have next := (data.pull l).get (i := fun i ↦ state i.1 i.2.val) current
  exact next.congr fun i ↦ by simp only [state,Function.iterate_succ_apply']

theorem pathsCode :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair StarCode in
    ∀ {Ω : Type} {E : Env Ω} {m : Ω → ℕ} {T : ∀ i, ForestLift.Tree (Fin (m i))},
      (∀ i, Valid (T i)) → (∀ i v, v ∈ (T i).P v ↔ (T i).up v ≠ v) →
      (∀ i v, (T i).ht v ≤ m i) →
      SP E (fun i ↦ Path.labels (T i).up) →
      SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask ((T i).P v).toFinset) := by
  intro Ω E m T valid active bound data
  refine data.len.vec fun _ l v ↦ (data.len.pull l).mask fun _ k t ↦ ?_
  have parent := (data.pull (k.trans l)).get (i := fun i ↦ i.2) t
  have hit := (data.len.pull (k.trans l)).any
    (R := fun i j ↦ (T i.1.1).up^[j.val] i.1.2 = i.2) ?_
  · refine ((parent.eqFin t).neg.conj hit).iff fun i ↦ ?_
    rw [Set.mem_toFinset,traversal _ (valid _) (active _) (bound _)]
    rfl
  intro _ r j
  have loop := walkCode (v := fun i ↦ i.1.1.2) (data.pull (r.trans (k.trans l)))
    ((v.pull k).pull r) j
  exact loop.eqFin (t.pull r)

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Computable forest data on the input labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {v : ∀ i, Fin (m i)}
    {A : ∀ i, Fin 4 → Finset (Fin (m i))} {T : ∀ i, ForestLift.Tree (Fin (m i))}
    {P : ∀ i, Set (Fin (N i))} {e : ∀ i, Fin (N i)}

structure Known {Ω : Type} (E : Env Ω) {m : Ω → ℕ}
    (T : ∀ i, ForestLift.Tree (Fin (m i))) : Prop where
  up : SP E (fun i ↦ Path.labels (T i).up)
  ht : SP E (fun i ↦ Value.vec (m i) fun v ↦ .idx ((T i).ht v))
  paths : SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask ((T i).P v).toFinset)
  liveMask : SP E (fun i ↦ .mask (live (T i)).toFinset)

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # A deterministic common tree edge for each live vertex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ}

def candidates (a z : Fin N → Fin m) (A : Fin 4 → Finset (Fin m))
    (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)) (v : Fin m) : Finset (Fin N) :=
  {e | v ∈ live T ∧ e ∈ P ∧ adjacent a z e v (T.up v) ∧ ∀ i, onDomain a z A e i}

def pivots (a z : Fin N → Fin m) (A : Fin 4 → Finset (Fin m))
    (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)) :=
  fun v ↦ step ∅ (candidates a z A T P v)

def Selects (a z : Fin N → Fin m) (A : Fin 4 → Finset (Fin m))
    (T : ForestLift.Tree (Fin m)) (P : Set (Fin N))
    (B : ForestLift.Basis T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val)) :=
  (∀ v : live T, pivots a z A T P v.val = {(B.atEdge v).val}) ∧
    (∀ v : live T, ∀ i, onDomain a z A (B.atEdge v).val i) ∧
    ∀ v ∉ live T, pivots a z A T P v = ∅

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Computing switches by finite products along the parent paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {J : Fin m → Finset (Fin N)}

def paint (M : Fin m → Fin N → ℚ) (e : Fin N) (v : Fin m) : ℚ :=
  if M v e = -1 then -1 else 1

def factor (a z : Fin N → Fin m) (M : Fin m → Fin N → ℚ) (e : Fin N) :=
  -(paint M e (a e) * paint M e (z e))

def jump (a z : Fin N → Fin m) (J : Fin m → Finset (Fin N)) (M : Fin m → Fin N → ℚ)
    (v : Fin m) : ℚ := ∏ e ∈ J v, factor a z M e

def turn (T : ForestLift.Tree (Fin m)) (c : Fin m → ℚ) (v : Fin m) :=
  ∏ t ∈ (T.P v).toFinset, c t

def scale (J : Fin m → Finset (Fin N)) (M : Fin m → Fin N → ℚ)
    (w : Fin m → ℚ) (v : Fin m) :=
  ∏ e ∈ J v, w v * paint M e v

def tip (T : ForestLift.Tree (Fin m)) (a z : Fin N → Fin m) (M : Fin m → Fin N → ℚ)
    (w : Fin m → ℚ) (e : Fin N) :=
  if a e ∈ live T then w (a e) * paint M e (a e)
  else if z e ∈ live T then w (z e) * paint M e (z e)
  else 1

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Normalizing a supplied local chart on the chosen edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {J : Fin m → Finset (Fin N)}

structure Form (N m : ℕ) where
  r : Fin m → ℚ
  x : Fin N → ℚ
  y : Fin N → ℚ

def Form.output (K : Form N m) :=
  Value.pair (.rats K.r) (.pair (.rats K.x) (.rats K.y))

def Form.Signed (K : Form N m) :=
  (∀ v, polarity (K.r v)) ∧ (∀ e, polarity (K.x e)) ∧ (∀ e, polarity (K.y e))

def normalizeAt (T : ForestLift.Tree (Fin m)) (a z : Fin N → Fin m)
    (J : Fin m → Finset (Fin N)) (M : Fin m → Fin N → ℚ) : Form N m :=
  let w := turn T (jump a z J M)
  ⟨scale J M w,tip T a z M w,tip T z a M w⟩

def Form.Good (K : Form N m) (T : ForestLift.Tree (Fin m)) (a z : Fin N → Fin m)
    (P : Set (Fin N)) (B : ForestLift.Basis T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val))
    (M : Fin m → Fin N → ℚ) :=
  let l := a ∘ (Subtype.val : P → Fin N)
  let u := z ∘ (Subtype.val : P → Fin N)
  let x := K.x ∘ (Subtype.val : P → Fin N)
  let y := K.y ∘ (Subtype.val : P → Fin N)
  K.Signed ∧ (∀ e : P, (l e ∈ live T ∧ u e ∈ live T) ∨ x e = y e) ∧
    Identity T l u B K.r x y ∧
    rows (chart T l u K.r x y) = rows (fun (e : P) t ↦ M t e.val)

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Computing terminal vertices without enumerating column patterns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

variable {V I : Type} {T : ForestLift.Tree V}
    {r : View → V → ℚ} {b c : View → ℚ} {R : View → Prop}
    {u v : V} {S : Set V} {K : Finset V}

def limits (T : ForestLift.Tree V) (S : Set V) (t : V) :=
  (t ∈ S ∧ ∀ i ∈ S, T.ht i ≤ T.ht t) ∨
    ∃ v ∈ S, T.up v = t ∧ ∀ i ∈ S, T.ht v ≤ T.ht i

def slice (T : ForestLift.Tree V) (r : View → V → ℚ) (R : View → Prop)
    (u v : V) (b c : View → ℚ) (t : V) :=
  if ForestLift.opposite R b c then
    limits T (T.arm u v ∩ disagree r b R) t ∨ limits T (T.arm v u ∩ disagree r b R) t
  else
    limits T (T.P u ∩ disagree r b R) t ∨ limits T (T.P v ∩ disagree r c R) t

def marks [Fintype V] (T : ForestLift.Tree V) (C : ForestLift.Charts T I) : Finset V :=
  {t | ∃ e, slice T C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e) t}

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Labelled tables for the three normalized views -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ}

structure Table (N m : ℕ) where
  u : Fin N → Fin m
  v : Fin N → Fin m
  R : Fin N → View → Prop
  r : View → Fin m → ℚ
  x : Fin N → View → ℚ
  y : Fin N → View → ℚ

structure Given {Ω : Type} (E : Env Ω) {N m : Ω → ℕ}
    (D : ∀ i, Table (N i) (m i)) : Prop where
  u : SP E (fun i ↦ Path.labels (D i).u)
  v : SP E (fun i ↦ Path.labels (D i).v)
  dom : ∀ j, SP E (fun i ↦ .mask {e | (D i).R e j})
  r : ∀ j, SP E (fun i ↦ .rats ((D i).r j))
  x : ∀ j, SP E (fun i ↦ .rats (fun e ↦ (D i).x e j))
  y : ∀ j, SP E (fun i ↦ .rats (fun e ↦ (D i).y e j))

def Table.cuts (D : Table N m) (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)) :
    Finset (Fin m) :=
  {t | ∃ e ∈ P, slice T D.r (D.R e) (D.u e) (D.v e) (D.x e) (D.y e) t}

def roots (T : ForestLift.Tree (Fin m)) : Finset (Fin m) := {v | v ∉ live T}

def Table.terminals (D : Table N m) (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)) :=
  D.cuts T P ∪ step ∅ (roots T)

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Choosing the highest remaining edge in each region -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {D : Table N m} {K : Finset (Fin m)} {f : Fin m → Fin m}

def eligible (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m)) (i j : Fin m) :=
  j ∈ T.P i ∧ ∀ z ∈ K, z ∈ T.P i → z ≠ i → j ∉ T.P z

def options (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m)) (i : Fin m) :
    Finset (Fin m) :=
  {j | eligible T K i j ∧ ∀ t, eligible T K i t → T.ht j ≤ T.ht t}

def representative (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m)) (i : Fin m) :=
  prefer i (options T K i)

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Chart restrictions as a typed interface on the retained labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {D : Table N m} {K : Finset (Fin m)} {f : Fin m → Fin m}

structure FitsTable (D : Table N m) (P : Set (Fin N)) : Prop where
  signed : ∀ i v, polarity (D.r i v)
  left : ∀ e i, polarity (D.x e i)
  right : ∀ e i, polarity (D.y e i)
  seen : ∀ e ∈ P, many (D.R e)
  missing : ∀ e ∈ P, (∀ i, D.R e i) ∨ D.x e = D.y e

def FitsTable.chart (w : FitsTable D P) (T : ForestLift.Tree (Fin m)) :
    ForestLift.Charts T P where
  A := D.r
  R := D.R ∘ Subtype.val
  u := D.u ∘ Subtype.val
  v := D.v ∘ Subtype.val
  a := D.x ∘ Subtype.val
  b := D.y ∘ Subtype.val
  signed := w.signed
  left e := w.left e.val
  right e := w.right e.val
  seen e := w.seen _ e.property
  missing e := w.missing _ e.property

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Testing membership in the correction space using rational rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {D : Table N m} {K : Finset (Fin m)} {f : Fin m → Fin m}

def corrections (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m)) (s : Fin m → ℚ) :
    Fin m → Fin m → ℚ :=
  fun v ↦ if v ∈ K then term s (T.P v) 1 else 0

def stacked (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m)) (s t : Fin m → ℚ) :
    Matrix (Fin (m + m)) (Fin m) ℚ :=
  Matrix.of (Fin.append (corrections T K s) (corrections T K t))

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Computing correction rows and testing their joint span -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open ForestLift StarCode GroupSFM GroupSFM.Machine
open scoped Classical

private theorem span_rows {m : ℕ} (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m))
    (s : Fin m → ℚ) :
    correction T K s = Submodule.span ℚ (Set.range (corrections T K s)) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,ite_eq_left hv⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  rw [corrections]
  split
  · next h => exact Submodule.subset_span ⟨v,h,rfl⟩
  exact Submodule.zero_mem _

theorem correction_ok :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair in
    open Gain.Reading in
    ∀ {m : ℕ} (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m)) (s t : Fin m → ℚ),
      correction T K s ⊔ correction T K t = Submodule.span ℚ (Set.range (stacked T K s t).row) := by
  intro m T K s t
  have hit : Set.range (stacked T K s t).row =
      Set.range (corrections T K s) ∪ Set.range (corrections T K t) := by
    let a := corrections T K s
    let b := corrections T K t
    change Set.range (Fin.append a b) = Set.range a ∪ Set.range b
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      cases j using Fin.addCases with
      | left j => exact Or.inl ⟨j,(Fin.append_left ..).symm⟩
      | right j => exact Or.inr ⟨j,(Fin.append_right ..).symm⟩
    rintro (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨j.castAdd m,Fin.append_left ..⟩
    exact ⟨j.natAdd m,Fin.append_right ..⟩
  rw [hit,Submodule.span_union,span_rows,span_rows]

private theorem rowsCode {Ω : Type} {E : Env Ω} {m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {K : ∀ i, Finset (Fin (m i))}
    {s : ∀ i, Fin (m i) → ℚ} (forest : Known E T) (mask : SP E (fun i ↦ .mask (K i)))
    (vec : SP E (fun i ↦ .rats (s i))) :
    SP E (fun i ↦ .vec (m i) fun v ↦ .rats (corrections (T i) (K i) (s i) v)) := by
  refine mask.len.vec fun _ l v ↦ ?_
  have row := (forest.paths.pull l).get (i := fun i ↦ i.2) v
  have used := (mask.pull l).mem v
  refine row.len.vector fun F k j ↦ ?_
  have inside := (used.pull k).conj ((row.pull k).mem j)
  refine (inside.ite ((vec.pull (k.trans l)).entry j) (Run.zeroQ F)).congr fun i ↦ ?_
  by_cases h : i.1.2 ∈ K i.1.1
  · by_cases p : i.2 ∈ (T i.1.1).P i.1.2 <;> simp [corrections,term,mark,h,p]
  simp [corrections,h]

theorem correctionCode :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair in
    open Gain.Reading in
    ∀ {Ω : Type} {E : Env Ω} {m : Ω → ℕ}
      {T : ∀ i, ForestLift.Tree (Fin (m i))} {K : ∀ i, Finset (Fin (m i))}
      {s t x : ∀ i, Fin (m i) → ℚ}, Known E T → SP E (fun i ↦ .mask (K i)) →
      SP E (fun i ↦ .rats (s i)) → SP E (fun i ↦ .rats (t i)) → SP E (fun i ↦ .rats (x i)) →
      SP E (fun i ↦ .bit (decide (x i ∈ correction (T i) (K i) (s i) ⊔
        correction (T i) (K i) (t i)))) := by
  intro Ω E m T K s t x forest mask left right arg
  have data : SP E (fun i ↦ .mat (stacked (T i) (K i) (s i) (t i))) :=
    Run.concat (U := fun i ↦ Fin (m i) → ℚ) (encode := fun _ ↦ Value.rats)
      (x := fun i ↦ corrections (T i) (K i) (s i))
      (y := fun i ↦ corrections (T i) (K i) (t i))
      (rowsCode forest mask left) (rowsCode forest mask right)
  exact (inRowsCode data arg).iff fun _ ↦ by rw [correction_ok]

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Testing the four possible pairs of endpoint signs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {D : Table N m} {K : Finset (Fin m)} {f : Fin m → Fin m}

def passes (D : Table N m) (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m))
    (s : Fin m → ℚ) (e : Fin N) (x y : ℚ) :=
  ∀ i, D.R e i →
    column T s (D.u e) (D.v e) x y -
      column T (D.r i) (D.u e) (D.v e) (D.x e i) (D.y e i) ∈
        correction T K s ⊔ correction T K (D.r i)

def trySigns (p : ℚ → ℚ → Prop) : ℚ × ℚ :=
  if p 1 1 then (1,1) else if p 1 (-1) then (1,-1)
  else if p (-1) 1 then (-1,1) else (-1,-1)

def repair (D : Table N m) (T : ForestLift.Tree (Fin m))
    (K : Finset (Fin m)) (f : Fin m → Fin m) : Form N m :=
  let s := chooseRow D.r f
  let pair := fun e ↦ trySigns (passes D T K s e)
  ⟨s,fun e ↦ (pair e).1,fun e ↦ (pair e).2⟩

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Merging the three normalized charts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {D : Table N m} {K : Finset (Fin m)} {f : Fin m → Fin m}

def Table.merge (D : Table N m) (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)) :=
  let K := D.terminals T P
  repair D T K (representative T K)

def Form.matrix (Q : Form N m) (T : ForestLift.Tree (Fin m)) (a z : Fin N → Fin m) :=
  incidence T a z Q.x Q.y

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Computing one comparison on every label -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading Subdivision

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {D : Table N m} {K : Finset (Fin m)} {f : Fin m → Fin m}
variable {X : Fin 4 → Fin m → Fin N → ℚ} {L : Submodule ℚ (Fin N → ℚ)}
    {d k b : ℕ}

def views (a z : Fin N → Fin m) (A : Fin 4 → Finset (Fin m))
    (X : Fin 4 → Fin m → Fin N → ℚ) (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)) :
    Table N m :=
  let J := pivots a z A T P
  let W := fun i : View ↦ normalizeAt T a z J (X i.castSucc)
  ⟨a,z,onDomain a z A,fun i ↦ (W i).r,fun e i ↦ (W i).x e,fun e i ↦ (W i).y e⟩

def stitch (a z : Fin N → Fin m) (A : Fin 4 → Finset (Fin m))
    (X : Fin 4 → Fin m → Fin N → ℚ) (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)) :=
  let D := views a z A X T P
  let M := (D.merge T P).matrix T D.u D.v
  fun v e ↦ if e ∈ P then M e v else X 3 v e

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Signs along the paths of a rooted forest -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset ForestLift
open scoped Classical

variable {N m : ℕ}

theorem mulSign {x y : ℚ} (hx : polarity x) (hy : polarity y) : polarity (x*y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [polarity]

private theorem prodSign {I : Type} (S : Finset I) (c : I → ℚ) (h : ∀ i, polarity (c i)) :
    polarity (∏ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp [polarity]
  | @insert i S hi ih =>
    rw [prod_insert hi]
    exact mulSign (h i) ih

theorem paintSign (M : Fin m → Fin N → ℚ) (e : Fin N) (v : Fin m) :
    polarity (paint M e v) := by
  unfold paint
  split <;> simp [polarity]

theorem factorSign (a z : Fin N → Fin m) (M : Fin m → Fin N → ℚ) (e : Fin N) :
    polarity (factor a z M e) := by
  unfold factor
  rcases mulSign (paintSign M e (a e)) (paintSign M e (z e)) with h | h <;> simp [h,polarity]

theorem jumpSign (a z : Fin N → Fin m) (J : Fin m → Finset (Fin N))
    (M : Fin m → Fin N → ℚ) (v : Fin m) : polarity (jump a z J M v) :=
  prodSign (J v) _ (factorSign a z M)

theorem scaleSign (J : Fin m → Finset (Fin N)) (M : Fin m → Fin N → ℚ)
    (w : Fin m → ℚ) (hw : ∀ t, polarity (w t)) (v : Fin m) : polarity (scale J M w v) :=
  prodSign (J v) (fun e ↦ w v * paint M e v) fun e ↦ mulSign (hw v) (paintSign M e v)

theorem tipSign (T : ForestLift.Tree (Fin m)) (a z : Fin N → Fin m)
    (M : Fin m → Fin N → ℚ) (w : Fin m → ℚ) (hw : ∀ t, polarity (w t)) (e : Fin N) :
    polarity (tip T a z M w e) := by
  unfold tip
  split
  · exact mulSign (hw _) (paintSign _ _ _)
  split
  · exact mulSign (hw _) (paintSign _ _ _)
  exact Or.inl rfl

theorem turn_ok :
    open Matrix Module Binary Function Cap Saturation in
    open StarRepair StarCode in
    open GroupSFM GroupSFM.Machine Gain.Reading in
    ∀ {m : ℕ} (T : ForestLift.Tree (Fin m)) (c : Fin m → ℚ), (∀ v, polarity (c v)) →
      (∀ v, polarity (turn T c v)) ∧
        ∀ v ∈ live T, turn T c v = c v * turn T c (T.up v) := by
  intro m T c hc
  refine ⟨fun v ↦ prodSign (T.P v).toFinset c hc,?_⟩
  intro v hv
  have mem : v ∈ T.P v := hv
  have off : v ∉ (T.P (T.up v)).toFinset := by simp [T.prev]
  have eq : (T.P v).toFinset = insert v (T.P (T.up v)).toFinset := by
    ext t
    by_cases h : t = v <;> simp [T.prev,h,mem]
  rw [turn,eq,prod_insert off]
  rfl

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Reading the active endpoints and ignoring missing terms -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {J : Fin m → Finset (Fin N)} {w : Fin m → ℚ}

variable {B : ForestLift.Basis T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val)}

theorem paint_eq (h : polarity (M v e)) : paint M e v = M v e := by
  rcases h with h|h <;> norm_num [paint,h]

theorem read_paint (h : Sector a z A T P) (s : Marked a z (removed A) M) :
    incidence T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val)
      (fun e ↦ paint M e (a e)) (fun e ↦ paint M e (z e)) =
      fun (e : P) v ↦ M v e.val := by
  have sign := (h.mark (fun e v ↦ M v e.val)).mpr (signed_on s P)
  funext e v
  have test := sign e v
  simp only [Function.comp_apply] at test
  simp only [incidence, Function.comp_apply]
  by_cases hv : v ∈ live T
  · by_cases left : v = a e
    · subst v
      simp [hv] at test
      simp [hv,h.links _ e.property,paint_eq test]
    by_cases right : v = z e
    · subst v
      simp [hv] at test
      simp [hv,left,paint_eq test]
    simpa [hv,left,right,eq_comm] using test
  simpa [hv,eq_comm] using test

theorem tip_missing (T : ForestLift.Tree (Fin m)) (a z : Fin N → Fin m)
    (M : Fin m → Fin N → ℚ) (w : Fin m → ℚ) (e : Fin N) :
    (a e ∈ live T ∧ z e ∈ live T) ∨ tip T a z M w e = tip T z a M w e := by
  by_cases ha : a e ∈ live T <;> by_cases hz : z e ∈ live T <;> simp [tip,ha,hz]

theorem tip_term (h : Valid T) (a z : Fin N → Fin m) (M : Fin m → Fin N → ℚ)
    (w r : Fin m → ℚ) (e : Fin N) :
    term r (T.P (a e)) (tip T a z M w e) =
      term r (T.P (a e)) (w (a e) * paint M e (a e)) := by
  by_cases ha : a e ∈ live T
  · simp [tip,ha]
  funext t
  simp [term,mark,h.1 _ ha]

theorem tip_chart (h : Valid T) (a z : Fin N → Fin m) (P : Set (Fin N))
    (M : Fin m → Fin N → ℚ) (w r : Fin m → ℚ) :
    chart T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val)
      r (tip T a z M w ∘ Subtype.val) (tip T z a M w ∘ Subtype.val) =
    chart T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val) r
      (fun e ↦ w (a e) * paint M e (a e)) (fun e ↦ w (z e) * paint M e (z e)) := by
  funext e
  simp only [chart,column,Function.comp_apply,tip_term h]

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Each selected edge becomes its own coordinate vector -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {J : Fin m → Finset (Fin N)} {w : Fin m → ℚ}

variable {B : ForestLift.Basis T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val)}

theorem turned_parent (M : Fin m → Fin N → ℚ)
    (fix : J v = {e}) (alive : v ∈ live T) (step : adjacent a z e v (T.up v)) :
    let w := turn T (jump a z J M)
    w (T.up v) * paint M e (T.up v) = -(w v * paint M e v) := by
  have eq := (turn_ok T _ (jumpSign a z J M)).2 v alive
  have id : jump a z J M v = -(paint M e v * paint M e (T.up v)) := by
    rcases step with ⟨ha,hz⟩|⟨hz,ha⟩ <;> simp [jump,fix,factor,ha,hz,mul_comm]
  rw [id] at eq
  dsimp only
  rw [eq]
  rcases paintSign M e v with h|h <;> rw [h] <;> ring

private def coord {V : Type} (v : V) : V → ℚ := Pi.single v 1

private theorem pivot_unit (M : Fin m → Fin N → ℚ)
    (fix : J v = {e}) (alive : v ∈ live T) (step : adjacent a z e v (T.up v)) :
    let w := turn T (jump a z J M)
    column T (scale J M w) (a e) (z e)
      (w (a e) * paint M e (a e)) (w (z e) * paint M e (z e)) = coord v := by
  let w := turn T (jump a z J M)
  have hw := (turn_ok T _ (jumpSign a z J M)).1
  have eq : scale J M w v = w v * paint M e v := by simp [scale,fix]
  have neg : w (T.up v) * paint M e (T.up v) = -(scale J M w v) :=
    (turned_parent M fix alive step).trans (congrArg Neg.neg eq.symm)
  have unit := PivotSwitch.unit T (scale J M w) v alive (scaleSign J M w hw v)
  change column T (scale J M w) (a e) (z e)
      (w (a e) * paint M e (a e)) (w (z e) * paint M e (z e)) = _
  rcases step with ⟨ha,hz⟩|⟨hz,ha⟩
  · rw [ha,hz,neg,← eq]
    exact unit
  rw [ha,hz,neg,← eq,column,add_comm]
  exact unit

theorem identity (h : Sector a z A T P) (ok : Selects a z A T P B)
    (M : Fin m → Fin N → ℚ) :
    let K := normalizeAt T a z (pivots a z A T P) M
    Identity T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val) B
      K.r (K.x ∘ Subtype.val) (K.y ∘ Subtype.val) := by
  intro K t
  unfold K normalizeAt
  dsimp only
  rw [tip_chart h.valid]
  exact pivot_unit M (ok.1 t) t.property (B.steps t)

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Correctness of the computed normalization -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {J : Fin m → Finset (Fin N)} {w : Fin m → ℚ}

variable {B : ForestLift.Basis T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val)}

theorem formSigned (T : ForestLift.Tree (Fin m)) (a z : Fin N → Fin m)
    (J : Fin m → Finset (Fin N)) (M : Fin m → Fin N → ℚ) :
    (normalizeAt T a z J M).Signed := by
  have hw := (turn_ok T _ (jumpSign a z J M)).1
  exact ⟨scaleSign J M _ hw,tipSign T a z M _ hw,tipSign T z a M _ hw⟩

theorem makeForm :
    open GroupSFM GroupSFM.Machine Gain.Reading in
    ∀ {N m : ℕ} (a z : Fin N → Fin m) (A : Fin 4 → Finset (Fin m))
      (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)), Sector a z A T P →
      ∀ B, Selects a z A T P B → ∀ M, Marked a z (removed A) M →
      (normalizeAt T a z (pivots a z A T P) M).Good T a z P B M := by
  intro N m a z A T P h B sel M marked
  let J := pivots a z A T P
  let w := turn T (jump a z J M)
  have hw : ∀ v, polarity (w v) := (turn_ok T _ (jumpSign a z J M)).1
  refine ⟨formSigned T a z J M,fun e ↦ tip_missing T a z M w e,identity h sel M,?_⟩
  dsimp only [normalizeAt]
  rw [tip_chart h.valid,normalize _ _ _ _ _ _ h.valid (scaleSign J M w hw)]
  have eq := PivotSwitch.preserve T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val)
    (fun e ↦ paint M e (a e)) (fun e ↦ paint M e (z e)) w hw
  rw [read_paint h marked] at eq
  exact eq

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end

/-! # Evaluating a product of signs by counting negative factors -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open ForestLift GroupSFM GroupSFM.Machine
open scoped Classical

private theorem sign_eq {n : ℕ} (p : Fin n → ℚ) (s : Finset (Fin n))
    (signed : ∀ e, polarity (p e)) :
    (∏ e ∈ s, p e) = (-1 : ℚ) ^ (s.filter fun e ↦ p e = -1).card := by
  rw [← Finset.prod_const,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro e _
  rcases signed e with h|h <;> norm_num [h]

private theorem parityCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    (count : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .bit (decide (Even (n i)))) := by
  refine ((count.add (Run.one E)).any (R := fun i j ↦ n i = j.val + j.val)
    (fun _ l j ↦ (count.pull l).eq (j.add j))).iff fun i ↦ ?_
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j.val,h⟩
  rintro ⟨k,hk⟩
  exact ⟨⟨k,by omega⟩,hk⟩

theorem signProduct :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair StarCode in
    open Gain.Reading in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
      {p : ∀ i, Fin (n i) → ℚ} {S : ∀ i, Finset (Fin (n i))},
      SP E (fun i ↦ .rats (p i)) → SP E (fun i ↦ .mask (S i)) →
      (∀ i e, polarity (p i e)) → SP E (fun i ↦ .rat (∏ e ∈ S i, p i e)) := by
  intro Ω E n p S values mask signed
  have negatives : SP E (fun i ↦ .mask ((S i).filter fun e ↦ p i e = -1)) := by
    refine mask.len.mask fun F l e ↦ ?_
    have neg := ((values.pull l).entry e).eqQ (Run.oneQ F).negQ
    exact (((mask.pull l).mem e).conj neg).iff fun _ ↦ by rw [Finset.mem_filter]
  have even := parityCode negatives.card
  refine (even.ite (Run.oneQ E) (Run.oneQ E).negQ).congr fun i ↦ ?_
  rw [sign_eq _ _ (signed i)]
  split
  · next h => rw [Even.neg_one_pow h]
  next h => rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp h)]

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Growth from the layers of a bounded graph search -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset ForestLift
open scoped Classical

variable {N m : ℕ} (a z : Fin N → Fin m) (F G : Finset (Fin m))

private theorem increasing : Monotone (ball a z F G) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [ball,expand]
  exact subset_union_left

private theorem stable : ball a z F G (m+1) = ball a z F G m := by
  have grow (n : ℕ) : ball a z F G (n+1) = ball a z F G n ∨ n ≤ (ball a z F G n).card := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      by_cases eq : ball a z F G (n+1) = ball a z F G n
      · left
        exact (ball.eq_2 a z F G (n+1)).trans
          ((congrArg (expand a z F) eq).trans (ball.eq_2 a z F G n).symm)
      right
      have sub := increasing a z F G (Nat.le_succ n)
      exact Nat.succ_le_of_lt ((ih.resolve_left eq).trans_lt
        (card_lt_card (lt_of_le_of_ne sub (Ne.symm eq))))
  rcases grow m with eq|full
  · exact eq
  apply (eq_of_subset_of_card_le (increasing a z F G (Nat.le_succ m)) _).symm
  exact (card_le_univ _).trans ((Fintype.card_fin m).le.trans full)

private theorem predecessor (v : Fin m) (off : v ∉ G) (hv : v ∈ ball a z F G m) :
    (earlier a z F G v).Nonempty := by
  have first (n : ℕ) (h : v ∈ ball a z F G n) :
      ∃ i < n, v ∉ ball a z F G i ∧ v ∈ ball a z F G (i+1) := by
    induction n with
    | zero => exact (off h).elim
    | succ n ih =>
      by_cases prev : v ∈ ball a z F G n
      · obtain ⟨i,lt,rest⟩ := ih prev
        exact ⟨i,by omega,rest⟩
      exact ⟨n,Nat.lt_succ_self _,prev,h⟩
  obtain ⟨i,lt,prev,now⟩ := first m hv
  have hit := now
  rw [ball,expand,mem_union] at hit
  obtain ⟨y,hy,adj⟩ := (mem_filter.mp (hit.resolve_left prev)).2.2
  have mono := increasing a z F G
  refine ⟨y,mem_filter.mpr ⟨mem_univ _,mono lt.le hy,adj,?_⟩⟩
  unfold layer
  apply card_lt_card
  constructor
  · intro j hj
    refine mem_filter.mpr ⟨mem_univ _,fun h ↦ ?_⟩
    have le : i ≤ j.val := le_of_not_gt (fun low ↦ prev (mono low.le h))
    exact (mem_filter.mp hj).2 (mono le hy)
  intro sub
  have h := sub (mem_filter.mpr ⟨mem_univ (⟨i,lt⟩ : Fin m),prev⟩)
  exact (mem_filter.mp h).2 hy

theorem reached :
    open Matrix Module Binary Function Cap Saturation in
    open StarRepair StarCode in
    ∀ {N m : ℕ} (a z : Fin N → Fin m) (F G : Finset (Fin m)), Disjoint F G →
      ∃ R : Growth a z F G, R.U = ↑(ball a z F G m) ∧ R.up = parent a z F G ∧
        R.ht = layer a z F G := by
  intro N m a z F G dis
  have start (v) (hv : v ∈ G) (n : ℕ) : v ∈ ball a z F G n :=
    increasing a z F G (Nat.zero_le n) hv
  refine ⟨⟨↑(ball a z F G m),parent a z F G,layer a z F G,
    fun v hv ↦ start v hv m,?_,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · have outside (n : ℕ) (v) (hv : v ∈ ball a z F G n) : v ∉ F := by
      induction n with
      | zero => exact fun h ↦ disjoint_left.mp dis h hv
      | succ n ih =>
        rw [ball,expand,mem_union] at hv
        exact hv.elim ih fun h ↦ (mem_filter.mp h).2.1
    exact outside m
  · intro e x y adj hx hy
    change y ∈ ball a z F G m
    rw [← stable a z F G,ball,expand,mem_union]
    refine Or.inr (mem_filter.mpr ⟨mem_univ _,hy,x,hx,e,?_⟩)
    rcases adj with ⟨h,g⟩|⟨h,g⟩
    · exact Or.inr ⟨g,h⟩
    exact Or.inl ⟨g,h⟩
  · intro v h
    rcases h with out|root
    · exact ite_eq_right out
    have lowest : layer a z F G v = 0 := by
      simp [layer,start v root]
    have none : ¬(earlier a z F G v).Nonempty := by
      rintro ⟨y,hy⟩
      have lt := (mem_filter.mp hy).2.2.2
      rw [lowest] at lt
      exact (Nat.not_lt_zero _) lt
    rw [parent,ite_eq_left (start v root m),prefer,dite_eq_right none]
  intro v hv off
  have h := predecessor a z F G v off hv
  have mem : parent a z F G v ∈ earlier a z F G v := by
    rw [parent,ite_eq_left (show v ∈ ball a z F G m from hv),prefer,dite_eq_left h]
    exact min'_mem _ h
  obtain ⟨reached,adj,lt⟩ := (mem_filter.mp mem).2
  exact ⟨reached,lt,adj⟩

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # Computing normalized charts on the common forest -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open ForestLift StarCode GroupSFM GroupSFM.Machine Gain.Reading
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {a z : ∀ i, Fin (N i) → Fin (m i)}
    {J : ∀ i, Fin (m i) → Finset (Fin (N i))} {T : ∀ i, ForestLift.Tree (Fin (m i))}
    {M : ∀ i, Fin (m i) → Fin (N i) → ℚ} {w : ∀ i, Fin (m i) → ℚ}
    {e : ∀ i, Fin (N i)} {v : ∀ i, Fin (m i)}

private theorem paintCode (chart : SP E (fun i ↦ makeChart (M i)))
    (key : SP E (fun i ↦ .idx (e i).val)) (vertex : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .rat (paint (M i) (e i) (v i))) := by
  have val := (chart.get (i := v) vertex).entry key
  have neg := (Run.oneQ E).negQ
  refine ((val.eqQ neg).ite neg (Run.oneQ E)).congr fun i ↦ ?_
  unfold paint
  split <;> simp [*]

private theorem factorCode (left : SP E (fun i ↦ Path.labels (a i)))
    (right : SP E (fun i ↦ Path.labels (z i))) (chart : SP E (fun i ↦ makeChart (M i))) :
    SP E (fun i ↦ .rats (factor (a i) (z i) (M i))) := by
  refine left.len.vector fun _ l e ↦ ?_
  have p := (left.pull l).get (i := fun i ↦ i.2) e
  have q := (right.pull l).get (i := fun i ↦ i.2) e
  exact ((paintCode (chart.pull l) e p).mulQ (paintCode (chart.pull l) e q)).negQ

private theorem jumpCode (left : SP E (fun i ↦ Path.labels (a i)))
    (right : SP E (fun i ↦ Path.labels (z i)))
    (keys : SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask (J i v)))
    (chart : SP E (fun i ↦ makeChart (M i))) :
    SP E (fun i ↦ .rats (jump (a i) (z i) (J i) (M i))) := by
  have factors := factorCode left right chart
  refine keys.len.vector fun _ l v ↦ ?_
  exact signProduct (factors.pull l) ((keys.pull l).get (i := fun i ↦ i.2) v)
    (fun i ↦ factorSign _ _ _)

private theorem turnCode (known : Known E T) (weights : SP E (fun i ↦ .rats (w i)))
    (signs : ∀ i v, polarity (w i v)) :
    SP E (fun i ↦ .rats (turn (T i) (w i))) := by
  refine known.paths.len.vector fun _ l v ↦ ?_
  exact signProduct (weights.pull l) ((known.paths.pull l).get (i := fun i ↦ i.2) v)
    (fun i ↦ signs i.1)

private theorem scaleCode (keys : SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask (J i v)))
    (chart : SP E (fun i ↦ makeChart (M i))) (weights : SP E (fun i ↦ .rats (w i)))
    (signs : ∀ i v, polarity (w i v)) :
    SP E (fun i ↦ .rats (scale (J i) (M i) (w i))) := by
  refine keys.len.vector fun _ l v ↦ ?_
  have mask := (keys.pull l).get (i := fun i ↦ i.2) v
  refine signProduct (p := fun i e ↦ w i.1 i.2 * paint (M i.1) e i.2) ?_ mask
    (fun i e ↦ mulSign (signs _ _) (paintSign _ _ _))
  refine mask.len.vector fun _ k e ↦ ?_
  exact (((weights.pull l).entry v).pull k).mulQ (paintCode (chart.pull (k.trans l)) e (v.pull k))

private theorem tipCode (known : Known E T) (left : SP E (fun i ↦ Path.labels (a i)))
    (right : SP E (fun i ↦ Path.labels (z i))) (chart : SP E (fun i ↦ makeChart (M i)))
    (weights : SP E (fun i ↦ .rats (w i))) :
    SP E (fun i ↦ .rats (tip (T i) (a i) (z i) (M i) (w i))) := by
  refine left.len.vector fun F l e ↦ ?_
  have p := (left.pull l).get (i := fun i ↦ i.2) e
  have q := (right.pull l).get (i := fun i ↦ i.2) e
  have x := ((weights.pull l).entry p).mulQ (paintCode (chart.pull l) e p)
  have y := ((weights.pull l).entry q).mulQ (paintCode (chart.pull l) e q)
  have valid := known.liveMask.pull l
  refine ((valid.mem p).ite x ((valid.mem q).ite y (Run.oneQ F))).congr fun i ↦ ?_
  by_cases hp : a i.1 i.2 ∈ live (T i.1) <;> by_cases hq : z i.1 i.2 ∈ live (T i.1) <;>
    simp [tip,hp,hq]

theorem formCode :
    open Finset Matrix Module Binary Function Cap Saturation in
    open StarRepair in
    ∀ {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
      {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
      {a z : ∀ i, Fin (N i) → Fin (m i)}
      {J : ∀ i, Fin (m i) → Finset (Fin (N i))} {T : ∀ i, ForestLift.Tree (Fin (m i))}
      {M : ∀ i, Fin (m i) → Fin (N i) → ℚ},
      SP E (fun i ↦ pack (H i) (a i) (z i)) → Known E T →
      SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask (J i v)) →
      SP E (fun i ↦ makeChart (M i)) →
      SP E (fun i ↦ (normalizeAt (T i) (a i) (z i) (J i) (M i)).output) := by
  intro Ω E N m r H a z J T M src known keys chart
  have ends := src.snd.snd
  have signs := fun i ↦ jumpSign (a i) (z i) (J i) (M i)
  have weights := turnCode known (jumpCode ends.fst ends.snd keys chart) signs
  have scales := scaleCode keys chart weights (fun i ↦ (turn_ok (T i) _ (signs i)).1)
  exact scales.both ((tipCode known ends.fst ends.snd chart weights).both
    (tipCode known ends.snd ends.fst chart weights))

end GroupOptimization.DeltaModularIP.Shared.ForestCode

/-! # The common sector from bounded search -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

theorem buildSector :
    ∀ {N m : ℕ} [Nonempty (Fin m)] (a z : Fin N → Fin m)
      (A : Fin 4 → Finset (Fin m)), (Pairwise fun i j ↦ Disjoint (A i) (A j)) →
      let F := barrier A
      let G := A 3
      let U := ball a z F G m
      ∃ T : ForestLift.Tree (Fin m), Realizes T (parent a z F G) (layer a z F G) ∧
        (∀ v, T.ht v ≤ m) ∧ Sector a z A T (edgeSet a z ↑U) := by
  intro N m _ a z A disj
  obtain ⟨R,cover,up,depth⟩ := reached a z (barrier A) (A 3) (last_disjoint disj)
  obtain ⟨T,good,part⟩ := sector_of_growth disj R
  rw [cover] at part
  have eq := good.2.1.trans depth
  rw [up,depth] at good
  refine ⟨T,good,fun v ↦ ?_,part⟩
  rw [eq]
  exact (card_filter_le _ _).trans_eq (by simp)

end GroupOptimization.DeltaModularIP.Shared.ForestCode

end
