import GroupOptimization.DeltaModularIP.Shared.StarRepair.StarSpan

/-! # Terminals and regions on rooted forest paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

/-- Index each tree edge by its lower vertex. Roots carry the empty path. -/
structure Tree (V : Type) where
  P : V → Set V
  up : V → V
  ht : V → ℕ
  active : ∀ {u t}, t ∈ P u → t ∈ P t
  nested : ∀ {u t}, t ∈ P u → P t ⊆ P u
  depth : ∀ {u t}, t ∈ P u → t ≠ u → ht t < ht u
  chain : ∀ {u t s}, t ∈ P u → s ∈ P u → ht t ≤ ht s → t ∈ P s
  prev : ∀ t, P (up t) = P t \ {t}

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

namespace Tree

def arm (T : Tree V) (x y : V) := T.P x \ T.P y
def path (T : Tree V) (x y : V) := T.arm x y ∪ T.arm y x
def between (T : Tree V) (x y z : V) := T.path x z ⊆ T.path x y
def same (T : Tree V) (f : V → V) (x y : V) :=
  ∀ i ∈ T.path x y, ∀ j ∈ T.path x y, f i = f j

def blocks (T : Tree V) (H : Finset V) (S : Set V) :=
  S = ∅ ∨ (∃ t ∈ S, t ∈ H ∧ ∀ s ∈ S, T.ht s ≤ T.ht t) ∧
           (∃ t ∈ S, T.up t ∈ H ∧ ∀ s ∈ S, T.ht t ≤ T.ht s)

def avoid (T : Tree V) (H : Finset V) (D : Set V) (x y : V) :=
  ∃ z ∈ H, T.between x y z ∧ Disjoint (T.path x z) D

def anchors (T : Tree V) (H : Finset V) (A : Set V) :=
  A = ∅ ∨ ∃ t ∈ H, A = T.P t

structure Regions (T : Tree V) (H : Finset V) (f : V → V) : Prop where
  whole : ∀ x y, (∀ z ∈ H, ¬ T.between x y z) → T.same f x y
  shorter : ∀ x y z, z ∈ H → T.between x y z →
    ∃ w ∈ H, T.between x z w ∧ T.same f x w
  rooted : ∀ x, ∃ A, T.anchors H A ∧ A ⊆ T.P x ∧
    (∀ t ∈ H, t ∈ T.P x → t ∈ A) ∧
    (∀ i ∈ T.P x \ A, f i ∈ T.P x \ A) ∧
    (∀ i ∈ T.P x \ A, ∀ j ∈ T.P x \ A, f i = f j)

end Tree

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # Factoring the signs of retained pieces by a three-chart vote -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

abbrev View := Fin 3
def polarity (x : ℚ) := x = 1 ∨ x = -1
def many (R : View → Prop) := (R 0 ∧ R 1) ∨ (R 0 ∧ R 2) ∨ (R 1 ∧ R 2)

def vote (a : View → ℚ) := (a 0 + a 1 + a 2 - a 0 * a 1 * a 2) / 2

def chooseRow (A : View → V → ℚ) (f : V → V) (t : V) :=
  vote fun i ↦ A i t * A i (f t)

def disagree (A : View → V → ℚ) (b : View → ℚ) (R : View → Prop) :=
  {t : V | ∃ i, R i ∧ ∃ j, R j ∧ A i t * b i ≠ A j t * b j}

def Match (A : View → V → ℚ) (f : V → V) (b : View → ℚ) (R : View → Prop) (S : Set V) :=
  ∃ x, polarity x ∧ ∀ i, R i → ∀ t ∈ S, chooseRow A f t * x = A i t * b i

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # Factoring the majority sign on a piece with a common reference -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

private theorem product {x y : ℚ} (hx : polarity x) (hy : polarity y) : polarity (x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num [polarity]

private theorem sign_vote (a : View → ℚ) (ha : ∀ i, polarity (a i)) : polarity (vote a) := by
  unfold vote
  rcases ha 0 with h|h <;> rcases ha 1 with k|k <;> rcases ha 2 with l|l <;>
    norm_num [polarity,h,k,l]

private theorem scale (a : View → ℚ) {x : ℚ} (hx : polarity x) :
    vote (fun i ↦ a i * x) = vote a * x := by
  rcases hx with rfl|rfl <;> unfold vote <;> ring

private theorem majority {R : View → Prop} (hr : many R) (a : View → ℚ)
    {x : ℚ} (hx : polarity x) (eq : ∀ i, R i → a i = x) : vote a = x := by
  unfold vote
  rcases hr with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;> rw [eq _ h,eq _ k] <;>
    rcases hx with rfl|rfl <;> ring

theorem voteWorks :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ {V : Type} (A : View → V → ℚ) (f : V → V), (∀ i t, polarity (A i t)) →
      (∀ t, polarity (chooseRow A f t)) ∧
      ∀ (b : View → ℚ) (R : View → Prop) (S : Set V), (∀ i, polarity (b i)) → many R →
      (∀ i ∈ S, ∀ j ∈ S, f i = f j) → Disjoint S (disagree A b R) →
      ((∀ i, R i) ∨ ∀ t ∈ S, f t ∈ S) → Match A f b R S := by
  intro V A f signs
  have row (t : V) : polarity (chooseRow A f t) :=
    sign_vote _ fun i ↦ product (signs i t) (signs i (f t))
  refine ⟨row,?_⟩
  intro b R S hb hr constant clear views
  rcases S.eq_empty_or_nonempty with rfl|⟨s,hs⟩
  · exact ⟨1,Or.inl rfl,fun _ _ _ h ↦ h.elim⟩
  have agree (i) (hi : R i) (j) (hj : R j) (t) (ht : t ∈ S) : A i t * b i = A j t * b j :=
    by_contra fun ne ↦ Set.disjoint_left.mp clear ht ⟨i,hi,j,hj,ne⟩
  let B (i : View) := A i (f s) * b i
  have hB (i) : polarity (B i) := product (signs i _) (hb i)
  refine ⟨vote B,sign_vote B hB,?_⟩
  intro i hi t ht
  let a (j : View) := A j t * A j (f t)
  let x := A i t * b i
  have hx : polarity x := product (signs i _) (hb i)
  have onView (j) (hj : R j) : a j * x = B j := by
    unfold a x B
    rw [agree i hi j hj t ht,constant t ht s hs]
    rcases signs j t with h|h <;> rw [h] <;> ring
  have eq : vote (fun j ↦ a j * x) = vote B := by
    rcases views with all|closed
    · exact congrArg vote (funext fun j ↦ onView j (all j))
    have same (j) (hj : R j) : B j = B i := agree j hj i hi _ (closed s hs)
    exact (majority hr _ (hB i) (fun j hj ↦ (onView j hj).trans (same j hj))).trans
      (majority hr B (hB i) same).symm
  rw [scale a hx] at eq
  change vote a * vote B = x
  rw [← eq]
  have ha : polarity (vote a) := row t
  rcases ha with h|h <;> rw [h] <;> ring

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # Endpoint columns and the space of terminal corrections -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}
variable {A : View → V → ℚ} {f : V → V} {b₁ b₂ : View → ℚ} {R : View → Prop}

def mark (S : Set V) (t : V) : ℚ := if t ∈ S then 1 else 0

def term (a : V → ℚ) (S : Set V) (x : ℚ) := fun t ↦ a t * x * mark S t

def column (T : Tree V) (a : V → ℚ) (u v : V) (x y : ℚ) :=
  term a (T.P u) x + term a (T.P v) y

def correction (T : Tree V) (H : Finset V) (a : V → ℚ) :=
  Submodule.span ℚ ((fun t ↦ term a (T.P t) 1) '' (H : Set V))

def FitsOne (T : Tree V) (H : Finset V) (A : View → V → ℚ) (f : V → V)
    (R : View → Prop) (u : V) (b : View → ℚ) :=
  ∃ x, polarity x ∧ ∀ i, R i →
    term (chooseRow A f) (T.P u) x - term (A i) (T.P u) (b i) ∈
      correction T H (chooseRow A f) ⊔ correction T H (A i)

def Fits (T : Tree V) (H : Finset V) (A : View → V → ℚ) (f : V → V)
    (R : View → Prop) (u v : V) (b₁ b₂ : View → ℚ) :=
  ∃ x y, polarity x ∧ polarity y ∧ ∀ i, R i →
    column T (chooseRow A f) u v x y - column T (A i) u v (b₁ i) (b₂ i) ∈
      correction T H (chooseRow A f) ⊔ correction T H (A i)

def opposite (R : View → Prop) (b₁ b₂ : View → ℚ) :=
  (∀ i, R i) ∧ (∀ i, b₂ i = -b₁ i)

def cleanColumn (T : Tree V) (H : Finset V) (A : View → V → ℚ)
    (R : View → Prop) (u v : V) (b₁ b₂ : View → ℚ) :=
  if opposite R b₁ b₂ then
    T.blocks H (T.arm u v ∩ disagree A b₁ R) ∧
    T.blocks H (T.arm v u ∩ disagree A b₁ R)
  else
    T.blocks H (T.P u ∩ disagree A b₁ R) ∧
    T.blocks H (T.P v ∩ disagree A b₂ R)

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # What the differences of shared chart columns determine -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}
variable {A : View → V → ℚ} {f : V → V} {b₁ b₂ : View → ℚ} {R : View → Prop}

def unchanged (T : Tree V) (A : View → V → ℚ) (R : View → Prop)
    (b₁ b₂ : View → ℚ) (x y u v : V) :=
  ∀ i, R i → ∀ j, R j →
    column T (A i) x y (b₁ i) (b₂ i) - column T (A j) x y (b₁ j) (b₂ j) =
    column T (A i) u v (b₁ i) (b₂ i) - column T (A j) u v (b₁ j) (b₂ j)

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # A bounded list of patterns for the columns on shared domains -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}
variable {A : View → V → ℚ} {f : V → V} {b₁ b₂ : View → ℚ} {R : View → Prop}

def delta (T : Tree V) (A : View → V → ℚ) (R : View → Prop)
    (u v : V) (b₁ b₂ : View → ℚ) (i j : View) :=
  if R i ∧ R j then column T (A i) u v (b₁ i) (b₂ i) -
    column T (A j) u v (b₁ j) (b₂ j) else 0

structure Charts (T : Tree V) (E : Type) where
  A : View → V → ℚ
  R : E → View → Prop
  u : E → V
  v : E → V
  a : E → View → ℚ
  b : E → View → ℚ
  signed : ∀ i t, polarity (A i t)
  left : ∀ e i, polarity (a e i)
  right : ∀ e i, polarity (b e i)
  seen : ∀ e, many (R e)
  missing : ∀ e, (∀ i, R e i) ∨ a e = b e

def Charts.gap (C : Charts T E) (i j : View) (e : E) :=
  delta T C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e) i j

def Charts.Close (C : Charts T E) (d : ℕ) :=
  ∀ i j, finrank ℚ (Submodule.span ℚ (Set.range (C.gap i j))) ≤ d

def Charts.Twins (C : Charts T E) (e g : E) :=
  C.R e = C.R g ∧ C.a e = C.a g ∧ C.b e = C.b g ∧ ∀ i j, C.gap i j e = C.gap i j g

def codeCount (d : ℕ) := 2^9 * (9^d)^9

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # One signed matrix on the union of the three domains -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}
variable {A : View → V → ℚ} {f : V → V} {b₁ b₂ : View → ℚ} {R : View → Prop}

def colSpan (F : E → V → ℚ) := Submodule.span ℚ (Set.range F)
def rows (F : E → V → ℚ) := StarRepair.generated (fun v e ↦ F e v)

def Charts.old (C : Charts T E) (i : View) (e : E) :=
  column T (C.A i) (C.u e) (C.v e) (C.a e i) (C.b e i)

def Charts.fresh (C : Charts T E) (a : V → ℚ) (x y : E → ℚ) (e : E) :=
  column T a (C.u e) (C.v e) (x e) (y e)

def Charges (C : Charts T E) (B : E → V → ℚ) (d : ℕ) :=
  ∀ i, finrank ℚ (colSpan (fun e ↦ if C.R e i then C.old i e - B e else 0)) ≤ d

def joinBound (d : ℕ) := 3 * (2 * (4 * codeCount (2*d) + 1) + d)

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # Rooting a common spanning forest at every vertex of the last deletion set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

def adjacent (a z : E → V) (e : E) (x y : V) :=
  (a e = x ∧ z e = y) ∨ (z e = x ∧ a e = y)

def edgeSet (a z : E → V) (U : Set V) :=
  {e | a e ≠ z e ∧ (a e ∈ U ∨ z e ∈ U)}

structure Growth (a z : E → V) (F G : Finset V) where
  U : Set V
  up : V → V
  ht : V → ℕ
  inU : ∀ v ∈ G, v ∈ U
  out : ∀ v ∈ U, v ∉ F
  closed : ∀ e x y, adjacent a z e x y → x ∈ U → y ∉ F → y ∈ U
  zero : ∀ v, (v ∉ U ∨ v ∈ G) → up v = v
  back : ∀ v ∈ U, v ∉ G → up v ∈ U ∧ ht (up v) < ht v ∧ ∃ e, adjacent a z e v (up v)

def Realizes (T : Tree V) (up : V → V) (ht : V → ℕ) :=
  T.up = up ∧ T.ht = ht ∧ (∀ v, v ∈ T.P v ↔ up v ≠ v) ∧
  (∀ v, up v = v → T.P v = ∅)

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # A common reference from rational lifts of the normalized rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}
variable {A : View → V → ℚ} {f : V → V} {b₁ b₂ : View → ℚ} {R : View → Prop}

def Charts.domain (C : Charts T E) (i : View) := {e | C.R e i}

structure Common (C : Charts T E) (L : Submodule ℚ (E → ℚ)) (P : Set E) (d : ℕ) : Prop where
  kept : ∀ i, P ⊆ C.domain i
  agree : ∀ i, ∀ e ∈ P, C.old i e = C.old 0 e
  inside : ∀ i, project (rows (C.old i)) (C.domain i) ≤ project L (C.domain i)
  cost : finrank ℚ L ≤ finrank ℚ (project (rows (C.old 0)) P) + d

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # Lifting the chart rows through the original rational space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

variable [Fintype E] [Fintype V] {P : Set E} {C : Charts T E}
    {L : Submodule ℚ (E → ℚ)}

theorem rank_columns (F : E → V → ℚ) : finrank ℚ (colSpan F) = finrank ℚ (rows F) := by
  have h := (rank_eq_finrank_span_row (Matrix.of F)).symm.trans
    (rank_eq_finrank_span_cols (Matrix.of F))
  exact h

omit [Fintype E] [Fintype V] in
theorem read_rows (F : E → V → ℚ) (P : Set E) :
    project (rows F) P = rows (fun e : P ↦ F e.val) := by
  rw [project,rows,StarRepair.generated,Submodule.map_span,← Set.range_comp]
  rfl

omit [Fintype E] [Fintype V] in
theorem lift_at (h : Common C L P d) (i : View) :
    ∃ B : E → V → ℚ, rows B ≤ L ∧ ∀ e ∈ C.domain i, B e = C.old i e := by
  have get (t : V) : ∃ x ∈ L, ∀ e ∈ C.domain i, x e = C.old i e t := by
    let y (e : E) := C.old i e t
    have mem : y ∈ rows (C.old i) := Submodule.subset_span ⟨t,rfl⟩
    obtain ⟨x,xL,hx⟩ := mem_project.mp (h.inside i (Submodule.mem_map_of_mem mem))
    exact ⟨x,xL,fun e he ↦ congrFun hx ⟨e,he⟩⟩
  choose x mem hit using get
  refine ⟨fun e t ↦ x t e,Submodule.span_le.mpr ?_,fun e he ↦ funext fun t ↦ hit t e he⟩
  rintro _ ⟨t,rfl⟩
  exact mem t

theorem reference :
    ∀ {V E : Type} [Fintype V] [Fintype E] {T : Tree V} {d : ℕ} (C : Charts T E)
      (L : Submodule ℚ (E → ℚ)) (P : Set E), Common C L P d →
        ∃ B : E → V → ℚ, Charges C B d ∧ distance L (rows B) ≤ d := by
  intro V E _ _ T d C L P h
  choose B sub eq using lift_at h
  have piv : project (rows (C.old 0)) P = project (rows (B 0)) P := by
    rw [read_rows,read_rows]
    exact congrArg rows (funext fun e ↦ (eq 0 e (h.kept 0 e.property)).symm)
  have cost := h.cost
  rw [piv] at cost
  refine ⟨B 0,?_,?_⟩
  · intro i
    have dim := finrank_map_add_finrank_inf_ker L (restrictCoords ℚ P)
    have cmp := Submodule.finrank_mono (project_mono (sub 0) P)
    have val : finrank ℚ ↥(L ⊓ LinearMap.ker (restrictCoords ℚ P)) ≤ d := by
      unfold project at cost cmp
      omega
    have ker : rows (B i - B 0) ≤ L ⊓ LinearMap.ker (restrictCoords ℚ P) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      refine ⟨L.sub_mem (sub i (Submodule.subset_span ⟨t,rfl⟩))
        (sub 0 (Submodule.subset_span ⟨t,rfl⟩)),LinearMap.mem_ker.mpr ?_⟩
      funext e
      change B i e t - B 0 e t = 0
      rw [eq i _ (h.kept i e.property),eq 0 _ (h.kept 0 e.property),
        h.agree i _ e.property,sub_self]
    refine le_trans ?_ ((rank_columns (B i - B 0)).trans_le
      ((Submodule.finrank_mono ker).trans val))
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    dsimp only
    split
    next he =>
      rw [← eq i e he]
      exact Submodule.subset_span ⟨e,rfl⟩
    exact Submodule.zero_mem _
  rw [distance_comm,distance_of_le (sub 0)]
  have := finrank_project_le (rows (B 0)) P
  omega

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # Tree coordinates for an actual signed matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

def live (T : Tree V) := {v | v ∈ T.P v}

def Valid (T : Tree V) :=
  (∀ v, v ∉ live T → T.P v = ∅) ∧
    ∀ v ∈ live T, T.ht (T.up v) < T.ht v

def incidence (T : Tree V) (a z : E → V) (x y : E → ℚ) (e : E) (t : V) : ℚ :=
  if t ∈ live T then (if t = a e then x e else 0) + (if t = z e then y e else 0) else 0

def chart (T : Tree V) (a z : E → V) (r : V → ℚ) (x y : E → ℚ) (e : E) :=
  column T r (a e) (z e) (x e) (y e)

structure Basis (T : Tree V) (a z : E → V) where
  atEdge : live T → E
  steps : ∀ t, adjacent a z (atEdge t) t (T.up t)

def Identity (T : Tree V) (a z : E → V) (P : Basis T a z)
    (r : V → ℚ) (x y : E → ℚ) :=
  ∀ t : live T, chart T a z r x y (P.atEdge t) = Pi.single t.val 1

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # Changing between vertex potentials and signed root-path differences -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset
open scoped Classical

variable {E V : Type} [Fintype V]

private theorem combine (F : E → V → ℚ) (b : V → ℚ) (u : E → ℚ)
    (eq : ∀ e, ∑ t, b t * F e t = u e) : u ∈ rows F := by
  have same : u = ∑ t, b t • (fun e ↦ F e t) := by
    funext e
    rw [Finset.sum_apply]
    exact (eq e).symm
  rw [same]
  exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)

private theorem evaluate (T : Tree V) (valid : Valid T) (h : V → ℚ)
    (zero : ∀ v ∉ live T, h v = 0) (v : V) :
    ∑ t, (h t - h (T.up t)) * mark (T.P v) t = h v := by
  induction v using WellFounded.induction (measure T.ht).wf with
  | h v ih =>
    by_cases hv : v ∈ live T
    · have prev := ih (T.up v) (valid.2 v hv)
      have split (t) : mark (T.P v) t = mark (T.P (T.up v)) t +
          (if t = v then 1 else 0) := by
        rw [T.prev]
        by_cases eq : t = v
        · subst t
          simp [mark,show v ∈ T.P v from hv]
        simp [mark,eq]
      simp only [split,mul_add,sum_add_distrib,prev,mul_ite,mul_one,mul_zero,
        sum_ite_eq',mem_univ,ite_true]
      ring
    simp [valid.1 v hv,zero v hv,mark]

private theorem integrate (T : Tree V) (valid : Valid T) (r : V → ℚ)
    (sign : ∀ t, polarity (r t)) (h : V → ℚ) (zero : ∀ v ∉ live T, h v = 0)
    (v : V) (c : ℚ) :
    ∑ t, ((h t - h (T.up t)) * r t) * term r (T.P v) c t = h v * c := by
  calc
    _ = ∑ t, ((h t - h (T.up t)) * mark (T.P v) t) * c := by
      apply Finset.sum_congr rfl
      intro t _
      unfold term
      rcases sign t with eq|eq <;> rw [eq] <;> ring
    _ = _ := by rw [← sum_mul,evaluate T valid h zero]

theorem normalize :
    open Matrix Module Binary Function Cap Saturation in
    ∀ {V E : Type} [Fintype V] (T : Tree V) (a z : E → V) (r : V → ℚ) (x y : E → ℚ),
      Valid T → (∀ i, polarity (r i)) →
        rows (chart T a z r x y) = rows (incidence T a z x y) := by
  intro V E _ T a z r x y valid sign
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let h (t) := r i * mark (T.P t) i
    apply combine _ h
    intro e
    have eval (t) : h t * incidence T a z x y e t =
        (if t = a e then h t * x e else 0) + (if t = z e then h t * y e else 0) := by
      by_cases ht : t ∈ live T
      · simp [incidence,ht,mul_add,mul_ite]
      have zero : h t = 0 := by simp [h,mark,valid.1 t ht]
      simp [zero]
    simp only [eval,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,chart,column,
      Pi.add_apply,term,h]
    ring
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let h (t : V) : ℚ := if i ∈ live T ∧ i = t then 1 else 0
  have zero (v) (hv : v ∉ live T) : h v = 0 := by
    exact ite_eq_right (fun he : i ∈ live T ∧ i = v ↦ hv (he.2 ▸ he.1))
  apply combine _ (fun t ↦ (h t - h (T.up t)) * r t)
  intro e
  simp only [chart,column,Pi.add_apply,mul_add,sum_add_distrib,integrate T valid r sign h zero]
  by_cases hi : i ∈ live T <;> simp [incidence,h,hi,ite_mul]

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # Signed incidences with fixed surviving endpoints -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

def Fixed (T : Tree V) (a z : E → V) (X : E → V → ℚ) :=
  ∀ e v, if v ∈ live T ∧ (v = a e ∨ v = z e) then polarity (X e v) else X e v = 0

structure Local (T : Tree V) (a z : E → V) (P : Basis T a z) (R : E → View → Prop)
    (L : Submodule ℚ (E → ℚ)) (X : View → E → V → ℚ) (d : ℕ) : Prop where
  valid : Valid T
  root : ∃ o, T.P o = ∅
  links : ∀ e, a e ≠ z e
  signed : ∀ i, Fixed T a z (X i)
  seen : ∀ e, many (R e)
  internal : ∀ e, a e ∈ live T → z e ∈ live T → ∀ i, R e i
  fixed : ∀ t i, R (P.atEdge t) i
  inside : ∀ i, project (rows (X i)) {e | R e i} ≤ project L {e | R e i}
  cost : finrank ℚ L ≤ finrank ℚ (rows (X 0)) + d

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # Normalizing local matrices on the same tree edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem install_of (readSign : (
    ∀ {V E : Type} (T : Tree V) (a z : E → V), (∀ e, a e ≠ z e) →
      ∀ X, Fixed T a z X ↔ ∃ x y, (∀ e, polarity (x e)) ∧ (∀ e, polarity (y e)) ∧
        incidence T a z x y = X)) (change : (
    ∀ {V E : Type} [Fintype V] (T : Tree V) (a z : E → V) (P : Basis T a z)
      (x y : E → ℚ), Valid T → (∀ e, polarity (x e)) → (∀ e, polarity (y e)) →
      ∃ r x' y', (∀ i, polarity (r i)) ∧ (∀ e, polarity (x' e)) ∧ (∀ e, polarity (y' e)) ∧
        Identity T a z P r x' y' ∧
        rows (incidence T a z x' y') = rows (incidence T a z x y))) (adaptSign : (
    ∀ {V E : Type} (T : Tree V) (a z : E → V) (r : V → ℚ)
      (x y : E → ℚ), Valid T → (∀ e, polarity (x e)) → (∀ e, polarity (y e)) →
      ∃ x' y', (∀ e, polarity (x' e)) ∧ (∀ e, polarity (y' e)) ∧
        (∀ e, a e ∈ live T ∧ z e ∈ live T ∨ x' e = y' e) ∧
        chart T a z r x' y' = chart T a z r x y))
    (norm : (
    ∀ {V E : Type} [Fintype V] (T : Tree V) (a z : E → V) (r : V → ℚ) (x y : E → ℚ),
      Valid T → (∀ i, polarity (r i)) →
        rows (chart T a z r x y) = rows (incidence T a z x y))) :
    ∀ {V E : Type} [Fintype V] (T : Tree V) (a z : E → V) (P : Basis T a z)
      (X : E → V → ℚ), Valid T → (∀ e, a e ≠ z e) → Fixed T a z X →
      ∃ r x y, (∀ t, polarity (r t)) ∧ (∀ e, polarity (x e)) ∧ (∀ e, polarity (y e)) ∧
        (∀ e, a e ∈ live T ∧ z e ∈ live T ∨ x e = y e) ∧
        Identity T a z P r x y ∧ rows (chart T a z r x y) = rows X := by
  intro V E _ T a z P X valid links sig
  obtain ⟨p,q,sp,sq,rfl⟩ := (readSign T a z links X).mp sig
  obtain ⟨r,x,y,sr,sx,sy,ident,eq⟩ := change T a z P p q valid sp sq
  obtain ⟨f,g,sf,sg,absent,same⟩ := adaptSign T a z r x y valid sx sy
  refine ⟨r,f,g,sr,sf,sg,absent,?_,?_⟩
  · intro t
    rw [same]
    exact ident t
  rw [same,norm T a z r x y valid sr,eq]

theorem common_of_pivots {V E : Type} [Fintype V] [Fintype E] {T : Tree V}
    {d : ℕ} (full : (
    ∀ {V E : Type} [Fintype V] [Fintype E] (T : Tree V) (a z : E → V) (P : Basis T a z)
      (r : V → ℚ) (x y : E → ℚ), Identity T a z P r x y →
      finrank ℚ (project (rows (chart T a z r x y)) (Set.range P.atEdge)) =
        finrank ℚ (rows (chart T a z r x y)))) (C : Charts T E) (P : Basis T C.u C.v)
    (L : Submodule ℚ (E → ℚ)) (X : View → E → V → ℚ) (h : Local T C.u C.v P C.R L X d)
    (ident : ∀ i, Identity T C.u C.v P (C.A i) (fun e ↦ C.a e i) (fun e ↦ C.b e i))
    (eq : ∀ i, rows (C.old i) = rows (X i)) : Common C L (Set.range P.atEdge) d := by
  constructor
  · rintro i _ ⟨t,rfl⟩
    exact h.fixed t i
  · rintro i _ ⟨t,rfl⟩
    exact (ident i t).trans (ident 0 t).symm
  · intro i
    rw [eq]
    exact h.inside i
  have pivot : finrank ℚ (project (rows (C.old 0)) (Set.range P.atEdge)) =
      finrank ℚ (rows (C.old 0)) := full _ _ _ P _ _ _ (ident 0)
  rw [pivot,eq]
  exact h.cost

theorem glue_of (readSign : (
    ∀ {V E : Type} (T : Tree V) (a z : E → V), (∀ e, a e ≠ z e) →
      ∀ X, Fixed T a z X ↔ ∃ x y, (∀ e, polarity (x e)) ∧ (∀ e, polarity (y e)) ∧
        incidence T a z x y = X)) (norm : (
    ∀ {V E : Type} [Fintype V] (T : Tree V) (a z : E → V) (r : V → ℚ) (x y : E → ℚ),
      Valid T → (∀ i, polarity (r i)) →
        rows (chart T a z r x y) = rows (incidence T a z x y))) (setUp : (
    ∀ {V E : Type} [Fintype V] (T : Tree V) (a z : E → V) (P : Basis T a z)
      (X : E → V → ℚ), Valid T → (∀ e, a e ≠ z e) → Fixed T a z X →
      ∃ r x y, (∀ t, polarity (r t)) ∧ (∀ e, polarity (x e)) ∧ (∀ e, polarity (y e)) ∧
        (∀ e, a e ∈ live T ∧ z e ∈ live T ∨ x e = y e) ∧
        Identity T a z P r x y ∧ rows (chart T a z r x y) = rows X))
    (full : (
    ∀ {V E : Type} [Fintype V] [Fintype E] (T : Tree V) (a z : E → V) (P : Basis T a z)
      (r : V → ℚ) (x y : E → ℚ), Identity T a z P r x y →
      finrank ℚ (project (rows (chart T a z r x y)) (Set.range P.atEdge)) =
        finrank ℚ (rows (chart T a z r x y)))) (matchAll : (
    ∀ {V E : Type} [Fintype V] [Fintype E] {T : Tree V} {d : ℕ} (C : Charts T E)
      (L : Submodule ℚ (E → ℚ)) (P : Set E), Common C L P d → (∃ o, T.P o = ∅) →
        ∃ a x y, (∀ t, polarity (a t)) ∧ (∀ e, polarity (x e)) ∧ (∀ e, polarity (y e)) ∧
          distance L (rows (C.fresh a x y)) ≤ d + joinBound d)) :
    ∀ {V E : Type} [Fintype V] [Fintype E] {d : ℕ} (T : Tree V) (a z : E → V)
      (P : Basis T a z) (R : E → View → Prop) (L : Submodule ℚ (E → ℚ))
      (X : View → E → V → ℚ), Local T a z P R L X d →
      ∃ Y, Fixed T a z Y ∧ distance L (rows Y) ≤ d + joinBound d := by
  intro V E _ _ d T a z P R L X h
  choose r x y sr sx sy missing ident eq using
    fun i ↦ setUp T a z P (X i) h.valid h.links (h.signed i)
  let C : Charts T E := {
    A := r
    R := R
    u := a
    v := z
    a := fun e i ↦ x i e
    b := fun e i ↦ y i e
    signed := sr
    left := fun e i ↦ sx i e
    right := fun e i ↦ sy i e
    seen := h.seen
    missing := by
      intro e
      by_cases ok : a e ∈ live T ∧ z e ∈ live T
      · exact Or.inl (h.internal e ok.1 ok.2)
      exact Or.inr (funext fun i ↦ (missing i e).resolve_left ok) }
  have common := common_of_pivots full C P L X h ident eq
  obtain ⟨w,p,q,sw,sp,sq,cmp⟩ := matchAll C L _ common h.root
  refine ⟨_,(readSign _ _ _ h.links _).mpr ⟨p,q,sp,sq,rfl⟩,?_⟩
  rw [← norm T a z w p q h.valid sw]
  exact cmp

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # Splitting the graph at the last trial -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open StarRepair Subdivision

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

variable {a z : E → V} {A : Fin 4 → Finset V} {M : Fin 4 → V → E → ℚ}
    {L : Submodule ℚ (E → ℚ)} {P : Set E}

def onDomain (a z : E → V) (A : Fin 4 → Finset V) (e : E) (i : View) :=
  e ∈ domain (star a z) (A i.castSucc)

def Separate (Y : V → Set E) (S : Finset V) (P : Set E) :=
  ∀ t ∉ S, Y t ⊆ P ∨ Y t ⊆ Pᶜ

structure Sector (a z : E → V) (A : Fin 4 → Finset V)
    (T : Tree V) (P : Set E) : Prop where
  valid : Valid T
  root : ∃ o, T.P o = ∅
  links : ∀ e ∈ P, a e ≠ z e
  liveOn : ∀ e ∈ P, ∀ t, t = a e ∨ t = z e → (t ∈ live T ↔ t ∉ removed A)
  steps : ∀ t ∈ live T, ∃ e ∈ P, adjacent a z e t (T.up t) ∧ ∀ i, onDomain a z A e i
  seen : ∀ e ∈ P, many (onDomain a z A e)
  full : ∀ e ∈ P, a e ∈ live T → z e ∈ live T → ∀ i, onDomain a z A e i
  split : Separate (star a z) (removed A) P
  rest : Pᶜ ⊆ domain (star a z) (A 3)

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # A single comparison on all the original labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open StarRepair Subdivision

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

variable {a z : E → V} {A : Fin 4 → Finset V} {M : Fin 4 → V → E → ℚ}
    {L : Submodule ℚ (E → ℚ)} {P : Set E}

def editBound (D k : ℕ) :=
  let b := 4 * (D * budget D k)
  let d := k + Nat.log 2 D + b
  2*b + 3*(k + Nat.log 2 D) + (2*(d + joinBound d) + 2*d)

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # Restricting the signed comparisons to the common forest -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open StarRepair Subdivision

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

variable {a z : E → V} {A : Fin 4 → Finset V} {M : Fin 4 → V → E → ℚ}
    {L : Submodule ℚ (E → ℚ)} {P : Set E}

theorem inside_on {J W : Set E} {X : Submodule ℚ (E → ℚ)}
    (le : project X J ≤ project L J) (sub : W ⊆ J) : project X W ≤ project L W := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,eq⟩ := le (mem_project.mpr ⟨x,hx,rfl⟩)
  exact ⟨y,hy,funext fun e ↦ congrFun eq ⟨e,sub e.property⟩⟩

theorem double_inside {J : Set E} {X : Submodule ℚ (E → ℚ)}
    (le : project X J ≤ project L J) (P : Set E) :
    project (project X P) {e : P | e.val ∈ J} ≤ project (project L P) {e : P | e.val ∈ J} := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨y,hy,eq⟩ := le (mem_project.mpr ⟨x,hx,rfl⟩)
  exact ⟨_,mem_project.mpr ⟨y,hy,rfl⟩,funext fun e ↦ congrFun eq ⟨e.val.val,e.property⟩⟩

theorem restricted (M : V → E → ℚ) (P : Set E) :
    project (generated M) P = generated (fun v (e : P) ↦ M v e) := by
  rw [project,generated,Submodule.map_span,← Set.range_comp]
  rfl

theorem signed_on {S : Finset V} {N : V → E → ℚ} (ok : Marked a z S N) (P : Set E) :
    Marked (a ∘ (Subtype.val : P → E)) (z ∘ Subtype.val) S (fun v e ↦ N v e) :=
  fun v e ↦ ok v e

theorem Sector.mark (h : Sector a z A T P) (X : P → V → ℚ) :
    Fixed T (a ∘ Subtype.val) (z ∘ Subtype.val) X ↔
    Marked (a ∘ Subtype.val) (z ∘ Subtype.val) (removed A) (fun t e ↦ X e t) := by
  have eq (e : P) (t : V) : (t ∈ live T ∧ (t = a e ∨ t = z e)) ↔
      (t ∉ removed A ∧ e ∈ star (a ∘ Subtype.val) (z ∘ Subtype.val) t) := by
    simp only [StarRepair.star,Set.mem_ofPred_eq,Function.comp_apply]
    constructor
    · rintro ⟨act,hit⟩
      exact ⟨(h.liveOn _ e.property _ hit).mp act,h.links e e.property,hit.imp Eq.symm Eq.symm⟩
    rintro ⟨act,hit⟩
    have same := hit.2.imp Eq.symm Eq.symm
    exact ⟨(h.liveOn _ e.property _ same).mpr act,same⟩
  unfold Fixed Marked polarity
  simp only [Function.comp_apply,eq]
  exact forall_comm

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # Grouping edges by their proper terminal ancestors -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift.RegionProof

variable {V : Type} {T : Tree V} {H : Finset V} {x y i j z : V}

def pool (T : Tree V) (H : Finset V) (i : V) :=
  {j ∈ T.P i | ∀ z ∈ H, z ∈ T.P i → z ≠ i → j ∉ T.P z}

def Least (T : Tree V) (H : Finset V) (f : V → V) :=
  ∀ i, i ∈ T.P i → f i ∈ pool T H i ∧ ∀ j ∈ pool T H i, T.ht (f i) ≤ T.ht j

theorem pick [Fintype V] (T : Tree V) (H : Finset V) : ∃ f, Least T H f := by
  classical
  have each (i : V) : ∃ u, i ∈ T.P i →
      u ∈ pool T H i ∧ ∀ j ∈ pool T H i, T.ht u ≤ T.ht j := by
    by_cases active : i ∈ T.P i
    · have self : i ∈ pool T H i := by
        refine ⟨active,fun z _ zi ne iz ↦ ?_⟩
        exact (T.depth zi ne).not_ge (T.depth iz ne.symm).le
      obtain ⟨u,hu⟩ := Set.exists_min_image _ T.ht (pool T H i).toFinite ⟨i,self⟩
      exact ⟨u,fun _ ↦ hu⟩
    exact ⟨i,fun h ↦ (active h).elim⟩
  choose f hf using each
  exact ⟨f,hf⟩

theorem agree {f : V → V} (least : Least T H f)
    (actI : i ∈ T.P i) (actJ : j ∈ T.P j)
    (eq : ∀ z ∈ H, (z ∈ T.P i ∧ z ≠ i) ↔ (z ∈ T.P j ∧ z ≠ j))
    (meet : (pool T H i ∩ pool T H j).Nonempty) : f i = f j := by
  obtain ⟨w,iw,jw⟩ := meet
  obtain ⟨fi,mini⟩ := least i actI
  obtain ⟨fj,minj⟩ := least j actJ
  have li := T.chain fi.1 iw.1 (mini _ iw)
  have lj := T.chain fj.1 jw.1 (minj _ jw)
  have le := mini (f j) ⟨T.nested iw.1 lj,fun z hz zi ne ↦
    let h := (eq z hz).mp ⟨zi,ne⟩
    fj.2 z hz h.1 h.2⟩
  have ge := minj (f i) ⟨T.nested jw.1 li,fun z hz zj ne ↦
    let h := (eq z hz).mpr ⟨zj,ne⟩
    fi.2 z hz h.1 h.2⟩
  by_contra ne
  exact (T.depth (T.chain li lj le) ne).not_ge ge

theorem junction (hi : i ∈ T.arm x y) : T.P x ∩ T.P y ⊆ T.P i := by
  rintro t ⟨tx,ty⟩
  rcases le_total (T.ht t) (T.ht i) with h|h
  · exact T.chain tx hi.1 h
  exact (hi.2 (T.nested ty (T.chain hi.1 tx h))).elim

def Clear (T : Tree V) (H : Finset V) (x y : V) :=
  ∀ z ∈ H, T.P x ∩ T.P y ⊆ T.P z → T.P z ⊆ T.P x ∪ T.P y →
    T.P z = T.P x ∨ T.P z = T.P y

theorem Clear.flip (h : Clear T H x y) : Clear T H y x := by
  intro z hz sub sup
  rw [Set.inter_comm] at sub
  rw [Set.union_comm] at sup
  exact (h z hz sub sup).symm

theorem profile (clear : Clear T H x y) (hi : i ∈ T.arm x y) (z : V) (hz : z ∈ H) :
    (z ∈ T.P i ∧ z ≠ i) ↔ z ∈ T.P x ∩ T.P y := by
  constructor
  · rintro ⟨zi,ne⟩
    have zx := T.nested hi.1 zi
    refine ⟨zx,?_⟩
    by_contra zy
    rcases clear z hz (junction ⟨zx,zy⟩) ((T.nested zx).trans Set.subset_union_left) with eq|eq
    · have iz : i ∈ T.P z := eq.symm ▸ hi.1
      exact (T.depth zi ne).not_ge (T.depth iz ne.symm).le
    exact zy (eq ▸ T.active zx)
  exact fun h ↦ ⟨junction hi h,fun eq ↦ hi.2 (eq ▸ h.2)⟩

theorem same_arm_of {f : V → V} (least : Least T H f)
    (prof : ∀ {u}, u ∈ T.arm x y → ∀ z ∈ H,
      (z ∈ T.P u ∧ z ≠ u) ↔ z ∈ T.P x ∩ T.P y)
    (hi : i ∈ T.arm x y) (hj : j ∈ T.arm x y) : f i = f j := by
  apply agree least (T.active hi.1) (T.active hj.1)
    (fun z hz ↦ (prof hi z hz).trans (prof hj z hz).symm)
  have ok {u v} (hu : u ∈ T.arm x y) (hv : v ∈ T.arm x y) (uv : u ∈ T.P v) :
      u ∈ pool T H v := by
    refine ⟨uv,fun z hz zv ne uz ↦ hu.2 ?_⟩
    exact T.nested ((prof hv z hz).mp ⟨zv,ne⟩).2 uz
  rcases le_total (T.ht i) (T.ht j) with h|h
  · exact ⟨i,ok hi hi (T.active hi.1),ok hi hj (T.chain hi.1 hj.1 h)⟩
  exact ⟨j,ok hj hi (T.chain hj.1 hi.1 h),ok hj hj (T.active hj.1)⟩

theorem across [Fintype V] {f : V → V} (least : Least T H f) (root : ∃ z ∈ H, T.P z = ∅)
    (clear : Clear T H x y) (hi : i ∈ T.arm x y) (hj : j ∈ T.arm y x) : f i = f j := by
  have absent (z) (hz : z ∈ H) (eq : T.P z = T.P x ∩ T.P y) : False := by
    rcases clear z hz eq.ge
      (eq.le.trans (Set.inter_subset_left.trans Set.subset_union_left)) with left|right
    · exact hi.2 ((left.symm.trans eq).le hi.1).2
    exact hj.2 ((right.symm.trans eq).le hj.1).1
  have live : (T.P x ∩ T.P y).Nonempty := by
    obtain ⟨z,hz,empty⟩ := root
    by_contra no
    exact absent z hz (empty.trans (Set.not_nonempty_iff_eq_empty.mp no).symm)
  obtain ⟨w,hw,top⟩ := Set.exists_max_image _ T.ht (Set.toFinite _) live
  have prof (z) (hz : z ∈ H) :
      (z ∈ T.P j ∧ z ≠ j) ↔ z ∈ T.P x ∩ T.P y := by
    rw [Set.inter_comm]
    exact profile clear.flip hj z hz
  have no (z) (hz : z ∈ H) (hz' : z ∈ T.P x ∩ T.P y) : w ∉ T.P z := by
    intro wz
    apply absent z hz
    refine Set.Subset.antisymm (Set.subset_inter (T.nested hz'.1) (T.nested hz'.2)) ?_
    exact fun t ht ↦ T.nested wz (T.chain ht.1 hw.1 (top t ht))
  exact agree least (T.active hi.1) (T.active hj.1)
    (fun z hz ↦ (profile clear hi z hz).trans (prof z hz).symm)
    ⟨w,⟨junction hi hw,fun z hz zi ne ↦ no z hz ((profile clear hi z hz).mp ⟨zi,ne⟩)⟩,
      junction hj ⟨hw.2,hw.1⟩,fun z hz zj ne ↦ no z hz ((prof z hz).mp ⟨zj,ne⟩)⟩

theorem same [Fintype V] {f : V → V} (least : Least T H f) (root : ∃ z ∈ H, T.P z = ∅)
    (clear : Clear T H x y) : T.same f x y := by
  rintro i (hi|hi) j (hj|hj)
  · exact same_arm_of least (profile clear) hi hj
  · exact across least root clear hi hj
  · exact across least root clear.flip hi hj
  exact same_arm_of least (profile clear.flip) hi hj

end GroupOptimization.DeltaModularIP.Shared.ForestLift.RegionProof

/-! # Whole paths, initial paths and terminal-free root segments -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open RegionProof

variable {V : Type} {T : Tree V} {H : Finset V} {x y z : V}

private theorem between_of (common : T.P x ∩ T.P y ⊆ T.P z)
    (sub : T.P z ⊆ T.P x ∪ T.P y) : T.between x y z := by
  rintro i (⟨ix,iz⟩|⟨iz,ix⟩)
  · exact Or.inl ⟨ix,fun iy ↦ iz (common ⟨ix,iy⟩)⟩
  exact Or.inr ⟨(sub iz).resolve_left ix,ix⟩

private theorem nearest [Fintype V] (hz : z ∈ H) (T : Tree V) (x : V) :
    ∃ w ∈ H, T.between x z w ∧ Clear T H x w := by
  let C := {w | w ∈ H ∧ T.between x z w}
  obtain ⟨w,⟨hw,onPath⟩,best⟩ := Set.exists_min_image C (fun w ↦ (T.path x w).ncard)
    C.toFinite ⟨z,hz,Set.Subset.rfl⟩
  refine ⟨w,hw,onPath,?_⟩
  intro u hu common sub
  have le := between_of common sub
  have eq := Set.eq_of_subset_of_ncard_le le (best u ⟨hu,Set.Subset.trans le onPath⟩)
  right
  ext i
  have same : i ∈ T.path x u ↔ i ∈ T.path x w := Set.ext_iff.mp eq i
  simp only [Tree.path,Tree.arm,Set.mem_union,Set.mem_sdiff] at same
  tauto

private theorem anchor [Fintype V] (root : ∃ z ∈ H, T.P z = ∅) (x : V) :
    ∃ y ∈ H, (T.P y = ∅ ∨ y ∈ T.P x) ∧ ∀ z ∈ H, z ∈ T.P x → z ∈ T.P y := by
  let C := {z | z ∈ H ∧ z ∈ T.P x}
  by_cases live : C.Nonempty
  · obtain ⟨y,⟨hy,yx⟩,best⟩ := Set.exists_max_image C T.ht C.toFinite live
    exact ⟨y,hy,Or.inr yx,fun z hz zx ↦ T.chain zx yx (best z ⟨hz,zx⟩)⟩
  obtain ⟨y,hy,empty⟩ := root
  exact ⟨y,hy,Or.inl empty,fun z hz zx ↦ (live ⟨z,hz,zx⟩).elim⟩

theorem regions_of_least [Fintype V] {f : V → V} (root : ∃ z ∈ H, T.P z = ∅)
    (least : Least T H f) : T.Regions H f := by
  refine ⟨?_,?_,?_⟩
  · intro x y none
    exact same least root (fun z hz common sub ↦ (none z hz (between_of common sub)).elim)
  · intro x _ z hz _
    obtain ⟨w,hw,onPath,clear⟩ := nearest hz T x
    exact ⟨w,hw,onPath,same least root clear⟩
  intro x
  obtain ⟨y,hy,base,covers⟩ := anchor root x
  refine ⟨T.P y,Or.inr ⟨y,hy,rfl⟩,?_,covers,?_,?_⟩
  · rcases base with empty|yx
    · rw [empty]
      exact Set.empty_subset _
    exact T.nested yx
  · intro i hi
    have ok := (least i (T.active hi.1)).1
    refine ⟨T.nested hi.1 ok.1,?_⟩
    rcases base with empty|yx
    · rw [empty]
      exact Set.notMem_empty _
    have yy := T.active yx
    exact ok.2 y hy (junction (show i ∈ T.arm x y from hi) ⟨yx,yy⟩)
      (fun eq ↦ hi.2 (eq ▸ yy))
  intro i hi j hj
  refine same_arm_of least (x := x) (y := y) ?_ hi hj
  intro u hu z hz
  constructor
  · rintro ⟨zu,_⟩
    have zx := T.nested hu.1 zu
    exact ⟨zx,covers z hz zx⟩
  exact fun h ↦ ⟨junction hu h,fun eq ↦ hu.2 (eq ▸ h.2)⟩

theorem regions :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ {V : Type} [Fintype V] (T : Tree V) (H : Finset V),
      (∃ z ∈ H, T.P z = ∅) → ∃ f, T.Regions H f := by
  intro V _ T H root
  obtain ⟨f,least⟩ := pick T H
  exact ⟨f,regions_of_least root least⟩

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # A restricted pair of rooted paths is determined up to a single swap -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open scoped Classical

variable {V : Type} {T : Tree V} {D : Set V} {x y u v t s : V}

private theorem matching (eq : ∀ t ∈ D, mark (T.P x) t + mark (T.P y) t =
    mark (T.P u) t + mark (T.P v) t) (same : T.P x ∩ D = T.P u ∩ D) :
    T.P y ∩ D = T.P v ∩ D := by
  ext i
  by_cases hi : i ∈ D
  · have first : i ∈ T.P x ↔ i ∈ T.P u := by
      simpa [hi] using Set.ext_iff.mp same i
    have h := eq i hi
    simp only [mark,first,add_right_inj] at h
    by_cases hy : i ∈ T.P y <;> by_cases hv : i ∈ T.P v <;> simp [hy,hv] at h ⊢
  simp [hi]

private theorem witness (eq : ∀ t ∈ D, mark (T.P x) t + mark (T.P y) t =
    mark (T.P u) t + mark (T.P v) t) (ne : T.P x ∩ D ≠ T.P u ∩ D) :
    ∃ t, (t ∈ T.P x ∧ t ∈ T.P v ∧ t ∉ T.P y ∧ t ∉ T.P u) ∨
         (t ∈ T.P y ∧ t ∈ T.P u ∧ t ∉ T.P x ∧ t ∉ T.P v) := by
  by_contra miss
  apply ne
  ext t
  by_cases ht : t ∈ D
  · have h := eq t ht
    have off := not_exists.mp miss t
    simp only [Set.mem_inter_iff,ht,and_true]
    unfold mark at h
    split_ifs at h <;> norm_num at h <;> tauto
  simp [ht]

private theorem comparable (xt : t ∈ T.P x) (xs : s ∈ T.P x)
    (yt : t ∈ T.P y) (ys : s ∉ T.P y) (us : s ∈ T.P u) (ut : t ∉ T.P u) : False := by
  rcases le_total (T.ht t) (T.ht s) with h|h
  · exact ut (T.nested us (T.chain xt xs h))
  exact ys (T.nested yt (T.chain xs xt h))

theorem swap :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {V : Type} (T : Tree V) (D : Set V) (x y u v : V),
      (∀ t ∈ D, mark (T.P x) t + mark (T.P y) t = mark (T.P u) t + mark (T.P v) t) →
      (T.P x ∩ D = T.P u ∩ D ∧ T.P y ∩ D = T.P v ∩ D) ∨
        (T.P x ∩ D = T.P v ∩ D ∧ T.P y ∩ D = T.P u ∩ D) := by
  intro V T D x y u v eq
  by_cases same : T.P x ∩ D = T.P u ∩ D
  · exact Or.inl ⟨same,matching eq same⟩
  have rev (t) (h : t ∈ D) : mark (T.P x) t + mark (T.P y) t =
      mark (T.P v) t + mark (T.P u) t := (eq t h).trans (add_comm _ _)
  suffices other : T.P x ∩ D = T.P v ∩ D from Or.inr ⟨other,matching rev other⟩
  by_contra ne
  obtain ⟨t,⟨xt,vt,yt,ut⟩|⟨yt,ut,xt,vt⟩⟩ := witness eq same
  · obtain ⟨s,⟨xs,us,_,vs⟩|⟨ys,vs,xs,_⟩⟩ := witness rev ne
    · exact comparable xt xs vt vs us ut
    exact comparable vt vs xt xs ys yt
  obtain ⟨s,⟨xs,us,ys,_⟩|⟨ys,vs,_,us⟩⟩ := witness rev ne
  · exact comparable ut us yt ys xs xt
  exact comparable yt ys ut us vs vt

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # Stopping before the first forbidden edge on a forest path -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

private theorem common {V : Type} {T : Tree V} {x y t s : V}
    (ht : t ∈ T.arm x y) (sx : s ∈ T.P x) (sy : s ∈ T.P y) :
    s ∈ T.P t \ {t} := by
  have lt : T.ht s < T.ht t := by
    by_contra! le
    exact ht.2 (T.nested sy (T.chain ht.1 sx le))
  exact ⟨T.chain sx ht.1 lt.le,fun eq ↦ lt.ne (congrArg T.ht eq)⟩

theorem avoid :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ {V : Type} (T : Tree V) (H : Finset V) (D : Set V) (x y : V),
      T.blocks H (T.arm x y ∩ D) → T.blocks H (T.arm y x ∩ D) →
      (∀ z ∈ H, ¬ T.between x y z) ∧ Disjoint (T.path x y) D ∨ T.avoid H D x y := by
  intro V T H D x y left right
  rcases left with empty | ⟨⟨t,⟨ht,_⟩,mem,deep⟩,_⟩
  · have clear {s} (hs : s ∈ T.arm x y) (sd : s ∈ D) : False :=
      Set.notMem_empty s (empty ▸ (show s ∈ T.arm x y ∩ D from ⟨hs,sd⟩))
    rcases right with empty' | ⟨_,⟨t,⟨ht,_⟩,mem,shallow⟩⟩
    · have dis : Disjoint (T.path x y) D := by
        apply Set.disjoint_left.mpr
        rintro s (hs|hs) sd
        · exact clear hs sd
        exact Set.notMem_empty s (empty' ▸ (show s ∈ T.arm y x ∩ D from ⟨hs,sd⟩))
      by_cases hit : ∃ z ∈ H, T.between x y z
      · obtain ⟨z,hz,sub⟩ := hit
        exact Or.inr ⟨z,hz,sub,dis.mono_left sub⟩
      exact Or.inl ⟨fun z hz h ↦ hit ⟨z,hz,h⟩,dis⟩
    have first : T.arm x (T.up t) ⊆ T.arm x y := by
      rintro s ⟨sx,off⟩
      rw [T.prev] at off
      exact ⟨sx,fun sy ↦ off (common ht sy sx)⟩
    have second : T.arm (T.up t) x ⊆ T.arm y x := by
      rintro s ⟨st,off⟩
      rw [T.prev] at st
      exact ⟨T.nested ht.1 st.1,off⟩
    refine Or.inr ⟨T.up t,mem,Set.union_subset_union first second,Set.disjoint_left.mpr ?_⟩
    rintro s (hs|hs) sd
    · exact clear (first hs) sd
    have st := hs.1
    rw [T.prev] at st
    exact (T.depth st.1 st.2).not_ge (shallow s ⟨second hs,sd⟩)
  have first : T.arm x t ⊆ T.arm x y := by
    rintro s ⟨sx,off⟩
    exact ⟨sx,fun sy ↦ off (common ht sx sy).1⟩
  have sub : T.path x t ⊆ T.arm x y := by
    rintro s (hs|hs)
    · exact first hs
    exact (hs.2 (T.nested ht.1 hs.1)).elim
  refine Or.inr ⟨t,mem,sub.trans Set.subset_union_left,Set.disjoint_left.mpr ?_⟩
  rintro s (hs|hs) sd
  · exact hs.2 (T.chain hs.1 ht.1 (deep s ⟨first hs,sd⟩))
  exact hs.2 (T.nested ht.1 hs.1)

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # Joining the three charts by controlling their column errors -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Module
open scoped Classical

variable {V E : Type} {T : Tree V}

private noncomputable def charged (C : Charts T E) (B : E → V → ℚ) (i : View) :=
  colSpan (fun e ↦ if C.R e i then C.old i e - B e else 0)

private theorem old_mem (C : Charts T E) (B : E → V → ℚ) (e : E) (i : View) (hi : C.R e i) :
    C.old i e - B e ∈ charged C B i :=
  Submodule.subset_span ⟨e,ite_eq_left hi⟩

private theorem sup_cost [Fintype V] (U W : Submodule ℚ (V → ℚ)) :
    finrank ℚ ↥(U ⊔ W) ≤ finrank ℚ U + finrank ℚ W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

theorem control :
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {V E : Type} [Fintype V] [Fintype E] {d : ℕ}
      (T : Tree V) (C : Charts T E) (B : E → V → ℚ), Charges C B d →
      C.Close (2*d) := by
  intro V E _ _ d T C B cost i j
  have sub : Submodule.span ℚ (Set.range (C.gap i j)) ≤ charged C B i ⊔ charged C B j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    rw [Charts.gap,delta]
    split
    · rename_i h
      change C.old i e - C.old j e ∈ _
      rw [← sub_sub_sub_cancel_right (C.old i e) (C.old j e) (B e)]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (old_mem C B e i h.1))
        (Submodule.mem_sup_right (old_mem C B e j h.2))
    exact Submodule.zero_mem _
  rw [two_mul]
  exact (Submodule.finrank_mono sub).trans ((sup_cost _ _).trans (Nat.add_le_add (cost i) (cost j)))

private theorem correction_cost [Fintype V] (T : Tree V) (H : Finset V) (a : V → ℚ) :
    finrank ℚ (correction T H a) ≤ H.card := by
  refine (finrank_span_le_ncard _ (Set.toFinite _)).trans (le_trans Set.ncard_image_le ?_)
  rw [Set.ncard_coe_finset]

/-- Any set of endpoint signs passing the correction tests suffices. -/
theorem joint_bound [Fintype V] {d : ℕ} (C : Charts T E) (B : E → V → ℚ)
    (cost : Charges C B d) (K : Finset V) (bound : K.card ≤ 4 * codeCount (2*d) + 1)
    (a : V → ℚ) (x y : E → ℚ) (err : ∀ e i, C.R e i →
      C.fresh a x y e - C.old i e ∈ correction T K a ⊔ correction T K (C.A i)) :
    finrank ℚ (colSpan (C.fresh a x y - B)) ≤ joinBound d := by
  let U (i : View) := (correction T K a ⊔ correction T K (C.A i)) ⊔ charged C B i
  have costU (i : View) : finrank ℚ (U i) ≤ 2 * (4 * codeCount (2*d) + 1) + d := by
    rw [two_mul]
    refine (sup_cost _ _).trans (Nat.add_le_add ((sup_cost _ _).trans ?_) (cost i))
    exact Nat.add_le_add ((correction_cost T K a).trans bound)
      ((correction_cost T K (C.A i)).trans bound)
  have inc (e : E) (i : View) (hi : C.R e i) : (C.fresh a x y - B) e ∈ U i := by
    change C.fresh a x y e - B e ∈ _
    rw [← sub_add_sub_cancel _ (C.old i e) _]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (err e i hi))
      (Submodule.mem_sup_right (old_mem C B e i hi))
  -- Any two views together cover every column.
  have sub : colSpan (C.fresh a x y - B) ≤ U 0 ⊔ U 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    rcases C.seen e with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
    · exact Submodule.mem_sup_left (inc e 0 h)
    · exact Submodule.mem_sup_left (inc e 0 h)
    exact Submodule.mem_sup_right (inc e 1 h)
  refine (Submodule.finrank_mono sub).trans ((sup_cost _ _).trans ?_)
  refine (Nat.add_le_add (costU 0) (costU 1)).trans ?_
  rw [← two_mul,joinBound]
  exact Nat.mul_le_mul_right _ (by decide)

theorem joint_of (classifySets : (
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {V E : Type} [Fintype V] [Fintype E] {d : ℕ} (T : Tree V) (C : Charts T E),
      C.Close d → ∃ H : Finset V, H.card ≤ 4 * codeCount d ∧
        ∀ e, cleanColumn T H C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e))) (matchSigns : (
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {V : Type} (T : Tree V) (H : Finset V) (A : View → V → ℚ) (f : V → V)
      (R : View → Prop) (u v : V) (b₁ b₂ : View → ℚ),
      T.Regions H f → (∀ i t, polarity (A i t)) → many R →
      (∀ i, polarity (b₁ i)) → (∀ i, polarity (b₂ i)) →
      cleanColumn T H A R u v b₁ b₂ → Fits T H A f R u v b₁ b₂))
    (expand : ∀ {V : Type} {T : Tree V} {H K : Finset V} {A : View → V → ℚ}
      {R : View → Prop} {u v : V} {b₁ b₂ : View → ℚ},
      H ⊆ K → cleanColumn T H A R u v b₁ b₂ → cleanColumn T K A R u v b₁ b₂) :
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {V E : Type} [Fintype V] [Fintype E] {d : ℕ}
      (T : Tree V) (C : Charts T E) (B : E → V → ℚ),
      (∃ o, T.P o = ∅) → Charges C B d →
      ∃ a x y, (∀ t, polarity (a t)) ∧ (∀ e, polarity (x e)) ∧ (∀ e, polarity (y e)) ∧
        finrank ℚ (colSpan (C.fresh a x y - B)) ≤ joinBound d := by
  rintro V E _ _ d T C B ⟨o,ho⟩ cost
  obtain ⟨H,size,clean⟩ := classifySets T C (control T C B cost)
  let K := insert o H
  have bound : K.card ≤ 4 * codeCount (2*d) + 1 :=
    (Finset.card_insert_le o H).trans (Nat.add_le_add_right size _)
  obtain ⟨f,hf⟩ := regions T K ⟨o,Finset.mem_insert_self ..,ho⟩
  have fit (e : E) := matchSigns T K C.A f (C.R e) (C.u e) (C.v e) (C.a e) (C.b e)
    hf C.signed (C.seen e) (C.left e) (C.right e) (expand (Finset.subset_insert _ _) (clean e))
  unfold Fits at fit
  choose x y hx hy err using fit
  let a := chooseRow C.A f
  refine ⟨a,x,y,(voteWorks C.A f C.signed).1,hx,hy,?_⟩
  exact joint_bound C B cost K bound a x y err

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # Matching opposite endpoint signs along a path or up to its terminals -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open scoped Classical

variable {V : Type} {T : Tree V} {H : Finset V} {u v : V}

private theorem delta_eq {a c : V → ℚ} {x y : ℚ}
    (eq : ∀ t ∈ T.path u v, a t * x = c t * y) :
    term a (T.P u) x - term c (T.P u) y = term a (T.P v) x - term c (T.P v) y := by
  funext t
  by_cases hit : t ∈ T.path u v
  · simp only [Pi.sub_apply,term,eq t hit,sub_self]
  have both : t ∈ T.P u ↔ t ∈ T.P v :=
    ⟨fun hu ↦ by_contra fun hv ↦ hit (Or.inl ⟨hu,hv⟩),
     fun hv ↦ by_contra fun hu ↦ hit (Or.inr ⟨hv,hu⟩)⟩
  simp only [Pi.sub_apply,term,mark,both]

private theorem at_terminal (T : Tree V) (a : V → ℚ) (x : ℚ) (h : u ∈ H) :
    term a (T.P u) x ∈ correction T H a := by
  have mem : term a (T.P u) 1 ∈ correction T H a :=
    Submodule.subset_span ⟨u,h,rfl⟩
  have eq : term a (T.P u) x = x • term a (T.P u) 1 := by
    funext t
    simp only [term,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq]
  exact Submodule.smul_mem _ _ mem

private theorem near_terminal {A : View → V → ℚ} {f : V → V} {R : View → Prop}
    {b : View → ℚ} (reg : T.Regions H f) (signs : ∀ i t, polarity (A i t))
    (all : ∀ i, R i) (hb : ∀ i, polarity (b i)) (clear : T.avoid H (disagree A b R) u v) :
    FitsOne T H A f R u b := by
  obtain ⟨z,hz,bt,off⟩ := clear
  obtain ⟨w,hw,sub,same⟩ := reg.shorter u v z hz bt
  obtain ⟨x,hx,agree⟩ := (voteWorks A f signs).2 b R (T.path u w) hb
    (Or.inl ⟨all 0,all 1⟩) same (off.mono_left sub) (Or.inl all)
  refine ⟨x,hx,fun i hi ↦ ?_⟩
  rw [delta_eq (agree i hi)]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (at_terminal T _ _ hw))
    (Submodule.mem_sup_right (at_terminal T _ _ hw))

private theorem opposite_column (T : Tree V) (a c : V → ℚ) (u v : V) (x y b : ℚ) :
    column T a u v x (-y) - column T c u v b (-b) =
      (term a (T.P u) x - term c (T.P u) b) -
      (term a (T.P v) y - term c (T.P v) b) := by
  funext t
  simp only [column,Pi.add_apply,Pi.sub_apply,term]
  ring

private theorem neg_sign {x : ℚ} (h : polarity x) : polarity (-x) := by
  rcases h with rfl|rfl <;> simp [polarity]

theorem alignOpposite :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {V : Type} (T : Tree V) (H : Finset V) (A : View → V → ℚ) (f : V → V)
      (R : View → Prop) (u v : V) (b₁ b₂ : View → ℚ),
      T.Regions H f → (∀ i t, polarity (A i t)) → opposite R b₁ b₂ →
      (∀ i, polarity (b₁ i)) → cleanColumn T H A R u v b₁ b₂ → Fits T H A f R u v b₁ b₂ := by
  intro V T H A f R u v b₁ b₂ reg signs opp hb clean
  rw [cleanColumn,ite_eq_left opp] at clean
  have whole (same : T.same f u v) (off : Disjoint (T.path u v) (disagree A b₁ R)) :
      Fits T H A f R u v b₁ b₂ := by
    obtain ⟨x,hx,agree⟩ := (voteWorks A f signs).2 b₁ R (T.path u v) hb
      (Or.inl ⟨opp.1 0,opp.1 1⟩) same off (Or.inl opp.1)
    refine ⟨x,-x,hx,neg_sign hx,fun i hi ↦ ?_⟩
    rw [opp.2 i,opposite_column,delta_eq (agree i hi),sub_self]
    exact Submodule.zero_mem _
  rcases avoid T H _ u v clean.1 clean.2 with ⟨none,off⟩ | left
  · exact whole (reg.whole u v none) off
  rcases avoid T H _ v u clean.2 clean.1 with ⟨none,off⟩ | right
  · have eq : T.path v u = T.path u v := Set.union_comm _ _
    have same := reg.whole v u none
    unfold Tree.same at same
    rw [eq] at off same
    exact whole same off
  obtain ⟨x,hx,good⟩ := near_terminal reg signs opp.1 hb left
  obtain ⟨y,hy,other⟩ := near_terminal reg signs opp.1 hb right
  refine ⟨x,-y,hx,neg_sign hy,fun i hi ↦ ?_⟩
  rw [opp.2 i,opposite_column]
  exact Submodule.sub_mem _ (good i hi) (other i hi)

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # Voting on the part of a rooted path beyond its last terminal -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open scoped Classical

private theorem anchor_term {V : Type} {T : Tree V} {H : Finset V} {S : Set V}
    (anchor : T.anchors H S) (a : V → ℚ) (x : ℚ) :
    term a S x ∈ correction T H a := by
  rcases anchor with rfl | ⟨t,ht,rfl⟩
  · have zero : term a ∅ x = 0 := by ext; simp [term,mark]
    rw [zero]
    exact Submodule.zero_mem _
  have eq : term a (T.P t) x = x • term a (T.P t) 1 := by
    funext i
    simp only [term,Pi.smul_apply,smul_eq_mul,mul_one]
    ring
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,ht,rfl⟩)

theorem alignOne :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {V : Type} (T : Tree V) (H : Finset V) (A : View → V → ℚ) (f : V → V)
      (R : View → Prop) (u : V) (b : View → ℚ),
      T.Regions H f → (∀ i t, polarity (A i t)) → many R → (∀ i, polarity (b i)) →
      T.blocks H (T.P u ∩ disagree A b R) → FitsOne T H A f R u b := by
  intro V T H A f R u b regions signs manyR hb blocks
  obtain ⟨S,anchor,sub,contains,closed,constant⟩ := regions.rooted u
  have clear : Disjoint (T.P u \ S) (disagree A b R) := by
    apply Set.disjoint_left.mpr
    rintro i ⟨hi,out⟩ hit
    rcases blocks with empty | ⟨⟨t,ht,termT,deep⟩,_⟩
    · exact Set.notMem_empty i (empty ▸ (show i ∈ T.P u ∩ disagree A b R from ⟨hi,hit⟩))
    have below := T.chain hi ht.1 (deep i ⟨hi,hit⟩)
    have inS := contains t termT ht.1
    rcases anchor with rfl|⟨v,_,rfl⟩
    · exact Set.notMem_empty t inS
    exact out (T.nested inS below)
  obtain ⟨x,hx,agrees⟩ := (voteWorks A f signs).2 b R (T.P u \ S)
    hb manyR constant clear (Or.inr closed)
  refine ⟨x,hx,?_⟩
  intro i hi
  have eq : term (chooseRow A f) (T.P u) x - term (A i) (T.P u) (b i) =
      term (chooseRow A f) S x - term (A i) S (b i) := by
    funext t
    by_cases h : t ∈ S
    · simp [term,mark,h,sub h]
    by_cases ht : t ∈ T.P u
    · simp [term,mark,h,ht,agrees i hi t ⟨ht,h⟩]
    simp [term,mark,h,ht]
  rw [eq]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (anchor_term anchor _ _))
    (Submodule.mem_sup_right (anchor_term anchor _ _))

theorem align_of (opp : (
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {V : Type} (T : Tree V) (H : Finset V) (A : View → V → ℚ) (f : V → V)
      (R : View → Prop) (u v : V) (b₁ b₂ : View → ℚ),
      T.Regions H f → (∀ i t, polarity (A i t)) → opposite R b₁ b₂ →
      (∀ i, polarity (b₁ i)) → cleanColumn T H A R u v b₁ b₂ → Fits T H A f R u v b₁ b₂)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {V : Type} (T : Tree V) (H : Finset V) (A : View → V → ℚ) (f : V → V)
      (R : View → Prop) (u v : V) (b₁ b₂ : View → ℚ),
      T.Regions H f → (∀ i t, polarity (A i t)) → many R →
      (∀ i, polarity (b₁ i)) → (∀ i, polarity (b₂ i)) →
      cleanColumn T H A R u v b₁ b₂ → Fits T H A f R u v b₁ b₂ := by
  intro V T H A f R u v b₁ b₂ regions signs manyR h₁ h₂ clean
  by_cases h : opposite R b₁ b₂
  · exact opp T H A f R u v b₁ b₂ regions signs h h₁ clean
  rw [cleanColumn,ite_eq_right h] at clean
  obtain ⟨x,hx,left⟩ := alignOne T H A f R u b₁ regions signs manyR h₁ clean.1
  obtain ⟨y,hy,right⟩ := alignOne T H A f R v b₂ regions signs manyR h₂ clean.2
  refine ⟨x,y,hx,hy,?_⟩
  intro i hi
  rw [column,column,add_sub_add_comm]
  exact Submodule.add_mem _ (left i hi) (right i hi)

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # Switching the signs of vertex rows along the chosen forest -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open scoped Classical

namespace PivotSwitch

variable {V E : Type} {T : Tree V} {a z : E → V}

private theorem product {x y : ℚ} (hx : polarity x) (hy : polarity y) : polarity (x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num [polarity]

private noncomputable def weight (P : Basis T a z) (x y : E → ℚ) (valid : Valid T)
    (t : V) : ℚ :=
  if ht : t ∈ live T then
    -(x (P.atEdge ⟨t,ht⟩) * y (P.atEdge ⟨t,ht⟩)) * weight P x y valid (T.up t)
  else 1
termination_by T.ht t
decreasing_by exact valid.2 t ht

private theorem sign (P : Basis T a z) (x y : E → ℚ) (valid : Valid T)
    (hx : ∀ e, polarity (x e)) (hy : ∀ e, polarity (y e)) (t : V) :
    polarity (weight P x y valid t) := by
  induction t using WellFounded.induction (measure T.ht).wf with
  | h t ih =>
    rw [weight]
    split
    · rename_i ht
      apply product _ (ih (T.up t) (valid.2 t ht))
      rcases product (hx (P.atEdge ⟨t,ht⟩)) (hy (P.atEdge ⟨t,ht⟩)) with h|h <;>
        simp [h,polarity]
    exact Or.inl rfl

private theorem scale {F G : E → V → ℚ} (w : V → ℚ)
    (relation : ∀ e t, F e t = w t * G e t) : rows F ≤ rows G := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  have eq : (fun e ↦ F e t) = w t • (fun e ↦ G e t) := funext fun e ↦ relation e t
  change (fun e ↦ F e t) ∈ rows G
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)

theorem preserve (T : Tree V) (a z : E → V) (x y : E → ℚ) (w : V → ℚ)
    (hw : ∀ t, polarity (w t)) :
    rows (incidence T a z (fun e ↦ w (a e) * x e) (fun e ↦ w (z e) * y e)) =
      rows (incidence T a z x y) := by
  have rel (e : E) (t : V) :
      incidence T a z (fun e ↦ w (a e) * x e) (fun e ↦ w (z e) * y e) e t =
        w t * incidence T a z x y e t := by
    simp only [incidence,mul_ite,mul_add,mul_zero]
    split_ifs <;> grind
  refine le_antisymm (scale w rel) (scale w ?_)
  intro e t
  rw [rel]
  rcases hw t with h|h <;> simp [h]

theorem unit (T : Tree V) (r : V → ℚ) (t : V) (ht : t ∈ live T)
    (hr : polarity (r t)) :
    column T r t (T.up t) (r t) (-(r t)) = Pi.single t 1 := by
  funext v
  change t ∈ T.P t at ht
  by_cases h : v = t
  · subst v
    rcases hr with h|h <;> simp [column,term,T.prev,mark,ht,h]
  by_cases hv : v ∈ T.P t <;> simp [column,term,T.prev,mark,h,hv,Pi.single_eq_of_ne]

private theorem build (P : Basis T a z) (x y : E → ℚ) (valid : Valid T)
    (hx : ∀ e, polarity (x e)) (hy : ∀ e, polarity (y e)) :
    ∃ r x' y', (∀ i, polarity (r i)) ∧ (∀ e, polarity (x' e)) ∧ (∀ e, polarity (y' e)) ∧
      Identity T a z P r x' y' ∧
      rows (incidence T a z x' y') = rows (incidence T a z x y) := by
  let w := weight P x y valid
  have hw : ∀ t, polarity (w t) := sign P x y valid hx hy
  let X (e : E) := w (a e) * x e
  let Y (e : E) := w (z e) * y e
  have sx (e) : polarity (X e) := product (hw _) (hx e)
  have sy (e) : polarity (Y e) := product (hw _) (hy e)
  let r (t : V) := if ht : t ∈ live T then
    if a (P.atEdge ⟨t,ht⟩) = t then X (P.atEdge ⟨t,ht⟩) else Y (P.atEdge ⟨t,ht⟩) else 1
  have sr (t) : polarity (r t) := by
    unfold r
    split
    · split
      · exact sx _
      exact sy _
    exact Or.inl rfl
  refine ⟨r,X,Y,sr,sx,sy,?_,preserve T a z x y w hw⟩
  intro t
  let e := P.atEdge t
  have eq : w t = -(x e * y e) * w (T.up t) := by
    unfold w
    rw [weight, dite_eq_left t.property]
  have rt : r t = if a e = t then X e else Y e := by
    unfold r
    rw [dite_eq_left t.property]
  have goal := unit T r t t.property (sr t)
  change column T r (a e) (z e) (X e) (Y e) = _
  rcases P.steps t with ⟨ha,hz⟩|⟨hz,ha⟩
  · have he : a e = t := ha
    rw [ite_eq_left he] at rt
    have opp : Y e = -(X e) := by
      unfold X Y
      rw [he,show z e = T.up t from hz,eq]
      rcases hx e with h|h <;> rw [h] <;> ring
    rw [he,show z e = T.up t from hz,opp,← rt]
    exact goal
  have he : a e = T.up t := ha
  have ne : a e ≠ t := fun h ↦ (ne_of_lt (valid.2 t t.property)) (congrArg T.ht (he.symm.trans h))
  rw [ite_eq_right ne] at rt
  have opp : X e = -(Y e) := by
    unfold X Y
    rw [he,show z e = t from hz,eq]
    rcases hy e with h|h <;> rw [h] <;> ring
  rw [he,show z e = t from hz,opp,← rt,column,add_comm]
  exact goal

end PivotSwitch

theorem switchSigns :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {V E : Type} [Fintype V] (T : Tree V) (a z : E → V) (P : Basis T a z)
      (x y : E → ℚ), Valid T → (∀ e, polarity (x e)) → (∀ e, polarity (y e)) →
      ∃ r x' y', (∀ i, polarity (r i)) ∧ (∀ e, polarity (x' e)) ∧ (∀ e, polarity (y' e)) ∧
        Identity T a z P r x' y' ∧
        rows (incidence T a z x' y') = rows (incidence T a z x y) := by
  intro V E _ T a z P x y valid hx hy
  exact PivotSwitch.build P x y valid hx hy

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # Constructing edge paths from a decreasing parent map -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open scoped Classical

private noncomputable def edges {V : Type} (up : V → V) (ht : V → ℕ)
    (down : ∀ v, up v ≠ v → ht (up v) < ht v) (v : V) : Set V :=
  if _h : up v = v then ∅ else insert v (edges up ht down (up v))
termination_by ht v
decreasing_by exact down v _h

theorem paths :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {V : Type} (up : V → V) (ht : V → ℕ), (∀ v, up v ≠ v → ht (up v) < ht v) →
      ∃ T : Tree V, Realizes T up ht := by
  intro V up ht down
  let P := edges up ht down
  have root (v) (h : up v = v) : P v = ∅ := by
    rw [show P v = _ from edges.eq_1 up ht down v,dite_eq_left h]
  have step (v) (h : up v ≠ v) : P v = insert v (P (up v)) := by
    rw [show P v = _ from edges.eq_1 up ht down v,dite_eq_right h]
  have self (v) : v ∈ P v ↔ up v ≠ v := by
    by_cases h : up v = v
    · simp [root v h,h]
    simp [step v h,h]
  have props (v : V) :
      (∀ t ∈ P v, t ∈ P t ∧ P t ⊆ P v ∧ (t ≠ v → ht t < ht v)) ∧
      (∀ t ∈ P v, ∀ s ∈ P v, ht t ≤ ht s → t ∈ P s) := by
    induction v using WellFounded.induction (measure ht).wf with
    | h v ih =>
      by_cases eq : up v = v
      · simp [root v eq]
      obtain ⟨prev,chain⟩ := ih (up v) (down v eq)
      have lt (t) (h : t ∈ P (up v)) : ht t < ht v := by
        by_cases same : t = up v
        · exact same.symm ▸ down v eq
        exact ((prev t h).2.2 same).trans (down v eq)
      have sub : P (up v) ⊆ P v := (step v eq).symm ▸ Set.subset_insert _ _
      constructor
      · intro t tv
        rw [step v eq] at tv
        rcases tv with rfl|tp
        · exact ⟨(self _).mpr eq,Set.Subset.rfl,fun ne ↦ (ne rfl).elim⟩
        exact ⟨(prev t tp).1,(prev t tp).2.1.trans sub,fun _ ↦ lt t tp⟩
      intro t tv s sv le
      by_cases same : s = v
      · exact same.symm ▸ tv
      rw [step v eq] at tv sv
      have sp := sv.resolve_left same
      rcases tv with rfl|tp
      · exact ((lt _ sp).not_ge le).elim
      exact chain t tp s sp le
  have prev (v) : P (up v) = P v \ {v} := by
    by_cases eq : up v = v
    · simp [eq,root v eq]
    have off : v ∉ P (up v) :=
      fun h ↦ (down v eq).not_ge ((props _).1 _ h |>.2.2 (Ne.symm eq)).le
    rw [step v eq]
    ext t
    by_cases h : t = v <;> simp [h,off]
  let T : Tree V := ⟨P,up,ht,
    fun {u t} h ↦ ((props u).1 t h).1,
    fun {u t} h ↦ ((props u).1 t h).2.1,
    fun {u t} h ↦ ((props u).1 t h).2.2,
    fun {u t s} h k ↦ (props u).2 t h s k,prev⟩
  exact ⟨T,rfl,rfl,self,root⟩

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # Reading endpoint signs and filling absent entries -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open scoped Classical

theorem columns :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {V E : Type} (T : Tree V) (a z : E → V), (∀ e, a e ≠ z e) →
      ∀ X, Fixed T a z X ↔ ∃ x y, (∀ e, polarity (x e)) ∧ (∀ e, polarity (y e)) ∧
        incidence T a z x y = X := by
  intro V E T a z ne X
  constructor
  · intro h
    let sign (e : E) (v : V) := if v ∈ live T then X e v else 1
    have signed (e v) (endpt : v = a e ∨ v = z e) : polarity (sign e v) := by
      unfold sign
      split
      next hv => simpa [hv,endpt] using h e v
      exact Or.inl rfl
    refine ⟨fun e ↦ sign e (a e),fun e ↦ sign e (z e),
      fun e ↦ signed e _ (Or.inl rfl),fun e ↦ signed e _ (Or.inr rfl),?_⟩
    funext e v
    by_cases hv : v ∈ live T
    · by_cases left : v = a e
      · subst v
        simp [incidence,sign,hv,ne e]
      by_cases right : v = z e
      · subst v
        simp [incidence,sign,hv,left]
      simpa [incidence,hv,left,right,eq_comm] using h e v
    simpa [incidence,hv,eq_comm] using h e v
  rintro ⟨x,y,hx,hy,rfl⟩ e v
  by_cases hv : v ∈ live T
  · by_cases left : v = a e
    · subst v
      simp [incidence,hv,ne e,hx e]
    by_cases right : v = z e
    · subst v
      simp [incidence,hv,left,hy e]
    simp [incidence,hv,left,right]
  simp [incidence,hv]

theorem adapt :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {V E : Type} (T : Tree V) (a z : E → V) (r : V → ℚ)
      (x y : E → ℚ), Valid T → (∀ e, polarity (x e)) → (∀ e, polarity (y e)) →
      ∃ x' y', (∀ e, polarity (x' e)) ∧ (∀ e, polarity (y' e)) ∧
        (∀ e, a e ∈ live T ∧ z e ∈ live T ∨ x' e = y' e) ∧
        chart T a z r x' y' = chart T a z r x y := by
  intro V E T a z r x y valid hx hy
  let x' (e : E) := if a e ∈ live T then x e else y e
  let y' (e : E) := if z e ∈ live T then y e else x' e
  have sx (e) : polarity (x' e) := by unfold x'; split <;> [exact hx e; exact hy e]
  refine ⟨x',y',sx,?_,?_,?_⟩
  · intro e
    unfold y'
    split <;> [exact hy e; exact sx e]
  · intro e
    by_cases hz : z e ∈ live T
    · by_cases ha : a e ∈ live T
      · exact Or.inl ⟨ha,hz⟩
      exact Or.inr (by simp [x',y',ha,hz])
    exact Or.inr (by simp [y',hz])
  funext e
  unfold chart column
  congr 1
  · by_cases ha : a e ∈ live T
    · simp [x',ha]
    funext t
    simp [term,mark,valid.1 _ ha]
  by_cases hz : z e ∈ live T
  · simp [y',hz]
  funext t
  simp [term,mark,valid.1 _ hz]

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # Extending a rooted forest up to all reachable vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open scoped Classical

theorem grow :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {V E : Type} [Fintype V] (a z : E → V) (F G : Finset V), Disjoint F G →
      Nonempty (Growth a z F G) := by
  intro V E _ a z F G disj
  let forests : Set (Set V) := {U | (∀ v ∈ G, v ∈ U) ∧ (∀ v ∈ U, v ∉ F) ∧
    ∃ (up : V → V) (ht : V → ℕ),
      (∀ v, (v ∉ U ∨ v ∈ G) → up v = v) ∧
      ∀ v ∈ U, v ∉ G → up v ∈ U ∧ ht (up v) < ht v ∧ ∃ e, adjacent a z e v (up v)}
  have start : (G : Set V) ∈ forests := by
    refine ⟨fun _ h ↦ h, fun v h hf ↦ Finset.disjoint_left.mp disj hf h,
      id, fun _ ↦ 0, fun _ _ ↦ rfl, ?_⟩
    exact fun _ h out ↦ (out h).elim
  obtain ⟨U,⟨roots,safe,up,ht,fixed,back⟩,best⟩ :=
    Set.exists_max_image forests Set.ncard (Set.toFinite _) ⟨_,start⟩
  refine ⟨⟨U,up,ht,roots,safe,?_,fixed,back⟩⟩
  intro e x y edge hx hy
  by_contra miss
  have ne (v : V) (hv : v ∈ U) : v ≠ y := fun eq ↦ miss (eq ▸ hv)
  have extend : insert y U ∈ forests := by
    refine ⟨fun v h ↦ Set.mem_insert_of_mem y (roots v h), ?_,
      (fun v ↦ if v = y then x else up v),
      (fun v ↦ if v = y then ht x + 1 else ht v), ?_, ?_⟩
    · rintro v (rfl | hv)
      · exact hy
      exact safe v hv
    · intro v h
      have vy : v ≠ y := by
        rintro rfl
        exact h.elim (fun hn ↦ hn (Set.mem_insert _ _)) (fun hg ↦ miss (roots v hg))
      simp only [ite_eq_right vy]
      exact fixed v (h.imp_left fun hn hv ↦ hn (Set.mem_insert_of_mem y hv))
    · rintro v (rfl | hv) out
      · simp only [ite_true, ite_eq_right (ne x hx)]
        refine ⟨Set.mem_insert_of_mem _ hx, Nat.lt_succ_self _, e, ?_⟩
        exact edge.elim (fun h ↦ Or.inr ⟨h.2,h.1⟩) (fun h ↦ Or.inl ⟨h.2,h.1⟩)
      obtain ⟨hu,lt,step⟩ := back v hv out
      simp only [ite_eq_right (ne v hv), ite_eq_right (ne _ hu)]
      exact ⟨Set.mem_insert_of_mem _ hu,lt,step⟩
  have le := best _ extend
  rw [Set.ncard_insert_of_notMem miss] at le
  omega

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # The forest pivots span every column in tree coordinates -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open scoped Classical

theorem pivotRank :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {V E : Type} [Fintype V] [Fintype E] (T : Tree V) (a z : E → V) (P : Basis T a z)
      (r : V → ℚ) (x y : E → ℚ), Identity T a z P r x y →
      finrank ℚ (project (rows (chart T a z r x y)) (Set.range P.atEdge)) =
        finrank ℚ (rows (chart T a z r x y)) := by
  intro V E _ _ T a z P r x y piv
  rw [read_rows,← rank_columns,← rank_columns]
  let F := chart T a z r x y
  let B := fun e : Set.range P.atEdge ↦ F e.val
  suffices colSpan B = colSpan F by rw [this]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    exact Submodule.subset_span ⟨e.val,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨e,rfl⟩
  have expand : F e = ∑ t, F e t • (Pi.single t 1 : V → ℚ) := by
    funext v
    rw [Finset.sum_apply,Finset.sum_eq_single v]
    · simp
    · intro t _ ne
      simp [Ne.symm ne]
    simp
  rw [expand]
  apply Submodule.sum_mem
  intro t _
  by_cases ht : t ∈ live T
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨P.atEdge ⟨t,ht⟩,Set.mem_range_self _⟩,piv ⟨t,ht⟩⟩
  have off (v : V) : t ∉ T.P v := fun h ↦ ht (T.active h)
  have zero : F e t = 0 := by simp [F,chart,column,term,mark,off]
  rw [zero,zero_smul]
  exact Submodule.zero_mem _

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # The sector grown from the fourth deletion set -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open StarRepair
open scoped Classical

private theorem two_views {V : Type} {A : Fin 4 → Finset V}
    (disj : Pairwise fun i j ↦ Disjoint (A i) (A j)) (v : V)
    (R : View → Prop) (ok : ∀ i : View, v ∉ A i.castSucc → R i) : many R := by
  by_cases h : v ∈ A (0 : View).castSucc
  · exact Or.inr (Or.inr ⟨ok 1 (Finset.disjoint_left.mp (disj (by decide)) h),
      ok 2 (Finset.disjoint_left.mp (disj (by decide)) h)⟩)
  by_cases k : v ∈ A (1 : View).castSucc
  · exact Or.inr (Or.inl ⟨ok 0 h,ok 2 (Finset.disjoint_left.mp (disj (by decide)) k)⟩)
  exact Or.inl ⟨ok 0 h,ok 1 k⟩

theorem last_disjoint {V : Type} {A : Fin 4 → Finset V}
    (disj : Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    Disjoint (Finset.univ.biUnion fun i : View ↦ A i.castSucc) (A 3) := by
  apply Finset.disjoint_left.mpr
  intro v hv
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
  have ne : i.castSucc ≠ (3 : Fin 4) := (by decide : ∀ j : View, j.castSucc ≠ (3 : Fin 4)) i
  exact Finset.disjoint_left.mp (disj ne) hi

/-- The split works with any spanning forest meeting the growth conditions. -/
theorem sector_of_growth {V E : Type} [Fintype V] [Nonempty V] {a z : E → V}
    {A : Fin 4 → Finset V} (disj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (G : Growth a z (Finset.univ.biUnion fun i : View ↦ A i.castSucc) (A 3)) :
    ∃ T, Realizes T G.up G.ht ∧ Sector a z A T (edgeSet a z G.U) := by
  let F := Finset.univ.biUnion (fun i : View ↦ A i.castSucc)
  have earlier (v : V) (i : View) (h : v ∈ A i.castSucc) : v ∈ F :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  have removed_iff (v : V) : v ∈ removed A ↔ v ∈ F ∨ v ∈ A 3 := by
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
      by_cases h3 : i = 3
      · exact Or.inr (h3 ▸ hi)
      let j : View := ⟨i.val,by omega⟩
      have eq : j.castSucc = i := Fin.ext rfl
      exact Or.inl (earlier v j (eq.symm ▸ hi))
    rintro (h|h)
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨i.castSucc,Finset.mem_univ _,hi⟩
    exact Finset.mem_biUnion.mpr ⟨3,Finset.mem_univ _,h⟩
  have active (v : V) : G.up v ≠ v ↔ v ∈ G.U ∧ v ∉ A 3 := by
    constructor
    · exact fun ne ↦ ⟨by_contra fun h ↦ ne (G.zero v (Or.inl h)),
        fun h ↦ ne (G.zero v (Or.inr h))⟩
    exact fun h eq ↦ (ne_of_lt (G.back v h.1 h.2).2.1) (congrArg G.ht eq)
  have down (v : V) (ne : G.up v ≠ v) : G.ht (G.up v) < G.ht v := by
    obtain ⟨h,k⟩ := (active v).mp ne
    exact (G.back v h k).2.1
  obtain ⟨T,up,ht,self,root⟩ := paths G.up G.ht down
  have living (v : V) : v ∈ live T ↔ v ∈ G.U ∧ v ∉ A 3 := (self v).trans (active v)
  let P := edgeSet a z G.U
  have inP (v : V) (h : v ∈ G.U) (e : E) (hit : e ∈ star a z v) : e ∈ P := by
    refine ⟨hit.1,?_⟩
    rcases hit.2 with eq|eq
    · exact Or.inl (eq.symm ▸ h)
    exact Or.inr (eq.symm ▸ h)
  have reaches (e : E) (he : e ∈ P) (t : V) (endpt : t = a e ∨ t = z e)
      (out : t ∉ F) : t ∈ G.U := by
    rcases endpt with rfl|rfl
    · exact he.2.elim id fun hz ↦ G.closed e _ _ (Or.inr ⟨rfl,rfl⟩) hz out
    exact he.2.elim (fun ha ↦ G.closed e _ _ (Or.inl ⟨rfl,rfl⟩) ha out) id
  have covers (e : E) (i : View) (ha : a e ∉ A i.castSucc) (hz : z e ∉ A i.castSucc) :
      onDomain a z A e i := by
    intro v hv hit
    exact hit.2.elim (fun eq ↦ ha (eq.symm ▸ hv)) (fun eq ↦ hz (eq.symm ▸ hv))
  have outside (t : V) (h : t ∈ G.U) (i : View) : t ∉ A i.castSucc :=
    fun ht ↦ G.out t h (earlier t i ht)
  refine ⟨T,⟨up,ht,self,root⟩,⟨?_,?_,fun _ he ↦ he.1,?_,?_,?_,?_,?_,?_⟩⟩
  · constructor
    · intro v dead
      exact root v (by_contra fun ne ↦ dead ((self v).mpr ne))
    intro v hv
    rw [ht,up]
    exact down v ((self v).mp hv)
  · obtain ⟨o,_,least⟩ := Finset.exists_min_image Finset.univ G.ht Finset.univ_nonempty
    exact ⟨o,root o (by_contra fun ne ↦ (down o ne).not_ge (least _ (Finset.mem_univ _)))⟩
  · intro e he t endpt
    rw [living,removed_iff]
    exact ⟨fun h ↦ not_or_intro (G.out t h.1) h.2,
      fun h ↦ ⟨reaches e he t endpt (fun m ↦ h (Or.inl m)),fun m ↦ h (Or.inr m)⟩⟩
  · intro t ht
    have ne := (self t).mp ht
    obtain ⟨h,k⟩ := (living t).mp ht
    obtain ⟨hu,_,e,edge⟩ := G.back t h k
    rw [up]
    refine ⟨e,?_,edge,?_⟩
    · rcases edge with ⟨ha,hz⟩|⟨hz,ha⟩
      · exact ⟨by rw [ha,hz]; exact ne.symm,Or.inl (ha.symm ▸ h)⟩
      exact ⟨by rw [ha,hz]; exact ne,Or.inr (hz.symm ▸ h)⟩
    intro i
    apply covers
    · rcases edge with ⟨ha,_⟩|⟨_,ha⟩
      · exact outside _ (ha.symm ▸ h) i
      exact outside _ (ha.symm ▸ hu) i
    rcases edge with ⟨_,hz⟩|⟨hz,_⟩
    · exact outside _ (hz.symm ▸ hu) i
    exact outside _ (hz.symm ▸ h) i
  · intro e he
    rcases he.2 with h|h
    · exact two_views disj (z e) _ fun i hz ↦ covers e i (outside _ h i) hz
    exact two_views disj (a e) _ fun i ha ↦ covers e i ha (outside _ h i)
  · intro e _ ha hz i
    exact covers e i (outside _ ((living _).mp ha).1 i) (outside _ ((living _).mp hz).1 i)
  · intro t notRemoved
    by_cases h : t ∈ G.U
    · exact Or.inl (fun {e} he ↦ inP t h e he)
    right
    intro e he hp
    exact h (reaches e hp t (he.2.imp Eq.symm Eq.symm)
      (fun m ↦ notRemoved ((removed_iff t).mpr (Or.inl m))))
  intro e he v hv hit
  exact he (inP v (G.inU v hv) e hit)

theorem partition :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Subdivision in
    ∀ {V E : Type} [Fintype V] [Nonempty V] (a z : E → V)
      (A : Fin 4 → Finset V), (Pairwise fun i j ↦ Disjoint (A i) (A j)) →
      ∃ (T : Tree V) (P : Set E), Sector a z A T P := by
  intro V E _ _ a z A disj
  obtain ⟨G⟩ := grow a z _ _ (last_disjoint disj)
  obtain ⟨T,_,ok⟩ := sector_of_growth disj G
  exact ⟨T,_,ok⟩

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # Combining the rows on the two sides of a star separation -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open StarRepair Binary
open scoped Classical

private theorem section_of_rows {E V : Type} {P : Set E} {M : V → E → ℚ} {X : V → P → ℚ}
    (read : ∀ v, restrictCoords ℚ P (M v) = X v)
    (split : ∀ v, X v = 0 ∨ restrictCoords ℚ Pᶜ (M v) = 0) :
    generated X ≤ sectionSpace (generated M) P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  rcases split v with zero|off
  · rw [zero]
    exact Submodule.zero_mem _
  exact mem_sectionSpace.mpr ⟨M v,Submodule.subset_span ⟨v,rfl⟩,off,read v⟩

theorem patch_sides {V E : Type} {a z : E → V} {S : Finset V} {P : Set E}
    {X : V → P → ℚ} {Y : V → ↥(Pᶜ) → ℚ} (sep : Separate (star a z) S P)
    (left : Marked (a ∘ Subtype.val) (z ∘ Subtype.val) S X)
    (right : Marked (a ∘ Subtype.val) (z ∘ Subtype.val) S Y)
    (M : V → E → ℚ) (hl : ∀ v (e : P), M v e.val = X v e)
    (hr : ∀ v (e : ↥(Pᶜ)), M v e.val = Y v e) :
    Marked a z S M ∧ generated M = cutSum P (generated X) (generated Y) := by
  have l (v) : restrictCoords ℚ P (M v) = X v := by
    funext e
    exact hl v e
  have r (v) : restrictCoords ℚ Pᶜ (M v) = Y v := by
    funext e
    exact hr v e
  have mark : Marked a z S M := by
    intro v e
    by_cases h : e ∈ P
    · rw [show M v e = X v ⟨e,h⟩ from hl v ⟨e,h⟩]
      exact left v ⟨e,h⟩
    rw [show M v e = Y v ⟨e,h⟩ from hr v ⟨e,h⟩]
    exact right v ⟨e,h⟩
  have split (v) : X v = 0 ∨ Y v = 0 := by
    by_cases hv : v ∈ S
    · left
      funext e
      simpa [hv] using left v e
    rcases sep v hv with hl|hr
    · right
      funext e
      have off : e.val ∉ star a z v := fun hit ↦ e.property (hl hit)
      rw [← r]
      simpa [off] using mark v e.val
    left
    funext e
    have off : e.val ∉ star a z v := fun hit ↦ hr hit e.property
    rw [← l]
    simpa [off] using mark v e.val
  refine ⟨mark,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    apply mem_cutSum.mpr
    rw [l,r]
    exact ⟨Submodule.subset_span ⟨v,rfl⟩,Submodule.subset_span ⟨v,rfl⟩⟩
  have lx := section_of_rows l (fun v ↦ by rw [r]; exact split v)
  have ry := section_of_rows r (fun v ↦ by rw [compl_compl,l]; exact (split v).symm)
  intro w hw
  obtain ⟨x,y⟩ := mem_cutSum.mp hw
  exact cutSum_sectionSpace_le (generated M) P (mem_cutSum.mpr ⟨lx x,ry y⟩)

theorem patch :
    open Finset Matrix Module Function Cap Saturation in
    open Subdivision in
    ∀ {V E : Type} [Fintype V] [Fintype E] (a z : E → V)
      (S : Finset V) (P : Set E) (X : V → P → ℚ) (Y : V → ↥(Pᶜ) → ℚ),
      Separate (star a z) S P →
      Marked (a ∘ Subtype.val) (z ∘ Subtype.val) S X →
      Marked (a ∘ Subtype.val) (z ∘ Subtype.val) S Y →
      ∃ M, Marked a z S M ∧ generated M = cutSum P (generated X) (generated Y) := by
  intro V E _ _ a z S P X Y sep left right
  let M (v : V) (e : E) := if h : e ∈ P then X v ⟨e,h⟩ else Y v ⟨e,h⟩
  exact ⟨M,patch_sides sep left right M (fun _ e ↦ dite_eq_left e.property)
    (fun _ e ↦ dite_eq_right e.property)⟩

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # The rank cost of a separation through a bounded set of vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Binary Saturation StarRepair Subdivision
open scoped Classical

theorem thinCut :
    open Finset Matrix Module Function Cap in
    ∀ {V E : Type} [Fintype V] [Fintype E] {D k : ℕ}
      (a z : E → V) (L : Submodule ℚ (E → ℚ)), rho L ≤ D →
      distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
      ∀ (S : Finset V) (P : Set E), Separate (star a z) S P →
        cutOrder L P ≤ 2*S.card + 3*(k + Nat.log 2 D) := by
  intro V E _ _ D k a z L cap near S P sep
  let g (v : V) := if v ∈ S then 0 else diff (ZMod 2) a z (Pi.single v 1)
  let U := Submodule.span (ZMod 2) (Set.range g)
  have away (v : V) (e : E) (miss : v ∈ S ∨ e ∉ star a z v) : g v e = 0 := by
    by_cases hv : v ∈ S
    · simp [g,hv]
    rw [show g v = _ from ite_eq_right hv]
    change (Pi.single v 1 : V → ZMod 2) (z e) - (Pi.single v 1 : V → ZMod 2) (a e) = 0
    by_cases eq : a e = z e
    · rw [eq,sub_self]
    have off := miss.resolve_left hv
    have left : a e ≠ v := fun h ↦ off ⟨eq,Or.inl h⟩
    have right : z e ≠ v := fun h ↦ off ⟨eq,Or.inr h⟩
    simp [left,right]
  have zero : cutOrder U P = 0 := by
    apply (cutOrder_eq_zero_iff U P).mpr
    refine le_antisymm (sectionSpace_le_project _ _) ?_
    unfold U
    rw [project,Submodule.map_span,← Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    by_cases sub : v ∉ S ∧ star a z v ⊆ Pᶜ
    · have eq : restrictCoords (ZMod 2) P (g v) = 0 :=
        funext fun e ↦ away v e (Or.inr (fun h ↦ sub.2 h e.property))
      rw [Function.comp_apply,eq]
      exact Submodule.zero_mem _
    refine mem_sectionSpace.mpr ⟨g v,Submodule.subset_span ⟨v,rfl⟩,?_,rfl⟩
    funext e
    apply away
    by_cases hv : v ∈ S
    · exact Or.inl hv
    have onLeft := (sep v hv).resolve_right (fun h ↦ sub ⟨hv,h⟩)
    exact Or.inr (fun h ↦ e.property (onLeft h))
  have close : distance U (tension (ZMod 2) a z) ≤ S.card := parity a z S
  rw [distance_comm] at close
  have dist := (distance_triangle (modTwo L) _ U).trans (Nat.add_le_add near close)
  have binary := cutOrder_le_add_two_mul_distance (modTwo L) U P
  have lo := rank_loss_le_log_of_atMost (Cap.rho_le_iff.mp cap) P
  have hi := rank_loss_le_log_of_atMost (Cap.rho_le_iff.mp cap) Pᶜ
  have q := cutOrder_add_finrank L P
  have b := cutOrder_add_finrank (modTwo L) P
  rw [finrank_modTwo] at b
  omega

end GroupOptimization.DeltaModularIP.Shared.ForestLift
