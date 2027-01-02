import GroupOptimization.DeltaModularIP.Shared.Focus.ContactsWire
import GroupOptimization.DeltaModularIP.Shared.Prune.Axis

/-! # Many interchangeable representatives of every label in a minor -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

def expansion (X : Space I) (d : ℕ) : Space (I × Fin d) :=
  Replication.copies X Prod.fst

def Marking (U : Space E) (X : Space I) (p : E → C) :=
  ∃ (P : Set E) (f : I → E), Injective (p ∘ f) ∧ (∀ i, f i ∉ P) ∧ pinRead U P f = X

def Live (X : Space I) := ∀ i, ∃ x ∈ X, x i ≠ 0

def Free (U : Space E) (p : E → C) := ∀ c, project U (fiber p c) = ⊤

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end

/-! # Blocks of consecutive vertices along one grid axis -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic.Expand

open Grid Prune Relations Function Replication

variable {m d : ℕ}

def size (m d : ℕ) := m * (d + 101) + (d + 100)

def pt (i : Fin (m+1)) (a : Fin (d+101)) : Fin (size m d + 1) :=
  ⟨i.val * (d+101) + a.val, by
    have := Nat.mul_le_mul_right (d+101) (Nat.le_of_lt_succ i.isLt)
    unfold size
    omega⟩

theorem pt_inj {i j : Fin (m+1)} {a b : Fin (d+101)} (h : pt i a = pt j b) :
    i = j ∧ a = b := by
  have eq : i.val * (d+101) + a.val = j.val * (d+101) + b.val := congrArg Fin.val h
  have same : i = j := by
    rcases lt_trichotomy i.val j.val with lt | eq | lt
    · have := Nat.mul_le_mul_right (d+101) (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at this
      omega
    · exact Fin.ext eq
    have := Nat.mul_le_mul_right (d+101) (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at this
    omega
  subst j
  exact ⟨rfl, Fin.ext (Nat.add_left_cancel eq)⟩

def block : Fin (size m d + 1) → Fin (m+1) :=
  extend (fun x : Fin (m+1) × Fin (d+101) ↦ pt x.1 x.2) Prod.fst 0

@[simp] theorem block_pt (i : Fin (m+1)) (a : Fin (d+101)) : block (pt i a) = i := by
  have inj : Injective (fun x : Fin (m+1) × Fin (d+101) ↦ pt x.1 x.2) := by
    intro x y h
    exact Prod.ext (pt_inj h).1 (pt_inj h).2
  exact inj.extend_apply Prod.fst 0 (i,a)

/-- Last segment before the next block. -/
def seam (d : ℕ) (i : Fin m) : Fin (size m d) :=
  ⟨i.val * (d+101) + (d+100), by
    have := Nat.mul_le_mul_right (d+101) i.isLt
    change (i.val+1)*(d+101) ≤ _ at this
    rw [Nat.succ_mul] at this
    unfold size
    omega⟩

theorem left (i : Fin m) :
    (seam d i).castSucc = pt i.castSucc (Fin.last (d+100)) := rfl

theorem right (i : Fin m) : (seam d i).succ = pt i.succ 0 := by
  apply Fin.ext
  simp [pt,seam,Nat.succ_mul,Nat.add_assoc]

theorem seam_inj : Injective (seam (m := m) d) := by
  intro i j h
  have eq := congrArg Fin.castSucc h
  rw [left,left] at eq
  exact Fin.ext (congrArg (@Fin.val (m+1)) (pt_inj eq).1)

theorem seam_out (i : Fin m) :
    block (seam d i).castSucc ≠ block (seam d i).succ := by
  rw [left,right,block_pt,block_pt]
  intro h
  have : i.val = i.val+1 := congrArg (@Fin.val (m+1)) h
  omega

/-- Vanishing on every internal segment makes a potential constant
over each block, including both endpoints. -/
theorem flat (u : Bits (Fin (size m d+1)))
    (h : ∀ i : Fin (size m d), block i.castSucc = block i.succ → u i.castSucc = u i.succ)
    (i : Fin (m+1)) (a : Fin (d+101)) : u (pt i a) = u (pt i 0) := by
  induction a using Fin.induction with
  | zero => rfl
  | succ a ih =>
    let j : Fin (size m d) := ⟨i.val * (d+101) + a.val,by
      have := Nat.mul_le_mul_right (d+101) (Nat.le_of_lt_succ i.isLt)
      unfold size
      omega⟩
    have l : j.castSucc = pt i a.castSucc := rfl
    have r : j.succ = pt i a.succ := rfl
    have eq := h j (by rw [l,r,block_pt,block_pt])
    rw [l,r] at eq
    exact eq.symm.trans ih

end GroupOptimization.DeltaModularIP.Shared.Mosaic.Expand

end

/-! # Parallel edge and spoke representatives after contracting grid squares -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic.Expand

open Grid Prune Relations Function Replication

variable {m d : ℕ}

def pins (m d : ℕ) : Set (Edge (size m d)) :=
  {e | Sum.elim (fun x ↦ block x.1.castSucc = block x.1.succ)
    (fun x ↦ block x.2.castSucc = block x.2.succ) e}

def lane (a : Fin d) : Fin (d+101) := ⟨a.val,by omega⟩

def edge : Edge m × Fin d → Edge (size m d)
  | (.inl (i,j),a) => .inl (seam d i,pt j (lane a))
  | (.inr (i,j),a) => .inr (pt i (lane a),seam d j)

def spoke (t : Vertex m × Fin d) : Vertex (size m d) :=
  (pt t.1.1 (lane t.2),pt t.1.2 0)

theorem lane_inj : Injective (lane (d := d)) :=
  fun _ _ h ↦ Fin.ext (congrArg (@Fin.val (d+101)) h)

theorem edge_inj : Injective (edge (m := m) (d := d)) := by
  rintro ⟨⟨i,j⟩|⟨i,j⟩,a⟩ ⟨⟨k,l⟩|⟨k,l⟩,b⟩ eq
  · obtain ⟨h,g⟩ := Prod.mk.inj (Sum.inl.inj eq)
    exact Prod.ext (congrArg Sum.inl (Prod.ext (seam_inj h) (pt_inj g).1))
      (lane_inj (pt_inj g).2)
  · cases eq
  · cases eq
  obtain ⟨h,g⟩ := Prod.mk.inj (Sum.inr.inj eq)
  exact Prod.ext (congrArg Sum.inr (Prod.ext (pt_inj h).1 (seam_inj g)))
    (lane_inj (pt_inj h).2)

theorem spoke_inj : Injective (spoke (m := m) (d := d)) := by
  intro x y eq
  obtain ⟨h,g⟩ := Prod.mk.inj eq
  exact Prod.ext (Prod.ext (pt_inj h).1 (pt_inj g).1) (lane_inj (pt_inj h).2)

theorem edge_out (t : Edge m × Fin d) : edge t ∉ pins m d := by
  rcases t with ⟨⟨i,j⟩|⟨i,j⟩,a⟩
  · exact seam_out i
  exact seam_out j

def sample (u : Bits (Vertex (size m d))) : Bits (Vertex m) :=
  fun v ↦ u (pt v.1 0,pt v.2 0)

variable {u : Bits (Vertex (size m d))}

theorem constant (zero : ∀ e ∈ pins m d, difference _ u e = 0)
    (i j : Fin (m+1)) (a b : Fin (d+101)) :
    u (pt i a,pt j b) = sample u (i,j) := by
  have x := flat (fun t ↦ u (t,pt j b))
    (fun k hk ↦ sub_eq_zero.mp (zero (.inl (k,pt j b)) hk)) i a
  have y := flat (fun t ↦ u (pt i 0,t))
    (fun k hk ↦ sub_eq_zero.mp (zero (.inr (pt i 0,k)) hk)) j b
  exact x.trans y

theorem agree (zero : ∀ e ∈ pins m d, difference _ u e = 0) (e : Edge m) (a : Fin d) :
    difference _ u (edge (e,a)) = difference m (sample u) e := by
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · change u ((seam d i).castSucc,pt j (lane a)) - u ((seam d i).succ,pt j (lane a)) = _
    rw [left,right,constant zero,constant zero]
    rfl
  change u (pt i (lane a),(seam d j).castSucc) - u (pt i (lane a),(seam d j).succ) = _
  rw [left,right,constant zero,constant zero]
  rfl

theorem lift (d : ℕ) (z : Bits (Vertex m)) :
    ∃ u : Bits (Vertex (size m d)), (∀ e ∈ pins m d, difference _ u e = 0) ∧ sample u = z := by
  refine ⟨fun v ↦ z (block v.1,block v.2),?_,?_⟩
  · rintro (⟨i,j⟩|⟨i,j⟩) h
    · exact sub_eq_zero.mpr (congrArg (fun t ↦ z (t,block j))
        (show block i.castSucc = block i.succ from h))
    exact sub_eq_zero.mpr (congrArg (fun t ↦ z (block i,t))
      (show block j.castSucc = block j.succ from h))
  funext v
  simp [sample]

end GroupOptimization.DeltaModularIP.Shared.Mosaic.Expand

end

/-! # Edge incidence models on independent cells and their duals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

def Incidence (U : Space E) :=
  ∃ (V : Type) (_ : Fintype V) (g : Bits E →ₗ[ZMod 2] Bits V),
    Pair.EdgeMap g ∧ U = LinearMap.ker g

def GraphicProjection [Fintype E] (U : Space E) (X : Space I) :=
  ∃ S : Set E, HasMinor (project U S) X ∧
    (Clique.Graphical (project U S) ∨ Clique.Graphical (dual (project U S)))

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end

/-! # A nine-edge obstruction to the wrong polarity of a cone -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

abbrev Nine := Fin 3 × Fin 3

/-- The opposite potential set has one vertex fixed at zero. -/
def across : Bits (Fin 2 ⊕ Fin 3) →ₗ[ZMod 2] Bits Nine :=
  LinearMap.pi fun e ↦ (LinearMap.proj (Sum.inr e.2) : Bits (Fin 2 ⊕ Fin 3) →ₗ[ZMod 2] ZMod 2)
    - Fin.cases 0 (fun i ↦ LinearMap.proj (Sum.inl i)) e.1

def nine : Space Nine := LinearMap.range across

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end

/-! # Counting the nonzero vertex stars of a graphical space -/

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Binary Relations Function Module Finset
open scoped Classical

namespace Degree

variable {E V : Type} [Fintype E] [Fintype V] (a b : E → V)

noncomputable def star (i : V) := Clique.cuts a b (Pi.single i 1)

def live := {i | star a b i ≠ 0}

omit [Fintype E] in
theorem rank (pos : 0 < finrank (ZMod 2) (LinearMap.range (Clique.cuts a b))) :
    finrank (ZMod 2) (LinearMap.range (Clique.cuts a b)) + 1 ≤ Fintype.card (live a b) := by
  have hit (e : E) (ne : a e ≠ b e) : a e ∈ live a b ∧ b e ∈ live a b := by
    constructor <;> intro h <;> have bad := congrFun h e <;>
      simp [star,Clique.cuts,ne,Ne.symm ne] at bad
  let endpoint (v : V) : Bits (live a b) →ₗ[ZMod 2] ZMod 2 :=
    if hv : v ∈ live a b then LinearMap.proj (⟨v,hv⟩ : live a b) else 0
  let D : Bits (live a b) →ₗ[ZMod 2] Bits E :=
    LinearMap.pi fun e ↦ endpoint (a e) + endpoint (b e)
  have sub : LinearMap.range (Clique.cuts a b) ≤ LinearMap.range D := by
    rintro _ ⟨y,rfl⟩
    refine ⟨fun i ↦ y i.val,funext fun e ↦ ?_⟩
    by_cases eq : a e = b e
    · simp [D,Clique.cuts,eq,CharTwo.add_self_eq_zero]
    · simp [D,Clique.cuts,endpoint,(hit e eq).1,(hit e eq).2]
  have zero : D 1 = 0 := by
    funext e
    by_cases eq : a e = b e
    · simp [D,eq,CharTwo.add_self_eq_zero]
    · simp [D,endpoint,(hit e eq).1,(hit e eq).2,CharTwo.add_self_eq_zero]
  have dim := D.finrank_range_add_finrank_ker
  rw [finrank_pi] at dim
  have le := Submodule.finrank_mono sub
  have : Nonempty (live a b) := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial (LinearMap.ker D) :=
    ⟨⟨⟨1,LinearMap.mem_ker.mpr zero⟩,0,fun h ↦
      (one_ne_zero : (1 : Bits (live a b)) ≠ 0) (congrArg Subtype.val h)⟩⟩
  have : 0 < finrank (ZMod 2) (LinearMap.ker D) := Module.finrank_pos
  omega

theorem total : ∑ i : V, (support (star a b i)).ncard ≤ 2 * Fintype.card E := by
  have count (i : V) : (support (star a b i)).ncard =
      ∑ e : E, if e ∈ support (star a b i) then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card,sum_boole,Nat.cast_id]
    congr 1
    ext
    simp
  simp_rw [count]
  rw [sum_comm]
  calc
    _ ≤ ∑ _e : E, 2 := by
      refine sum_le_sum fun e _ ↦ ?_
      rw [sum_boole,Nat.cast_id]
      have sub : {i : V | e ∈ support (star a b i)}.toFinset ⊆ ({a e,b e} : Finset V) := by
        intro i hi
        have hz : star a b i e ≠ 0 := Set.mem_toFinset.mp hi
        by_contra bad
        simp only [mem_insert,mem_singleton,not_or] at bad
        exact hz (by simp [star,Clique.cuts,Ne.symm bad.1,Ne.symm bad.2])
      refine le_trans ?_ ((card_le_card sub).trans ?_)
      · exact card_le_card (fun i hi ↦ Set.mem_toFinset.mpr (mem_filter.mp hi).2)
      · exact (card_insert_le _ _).trans (by simp)
    _ = _ := by simp [Nat.mul_comm]

end Degree

theorem degreeBound :
    open Matrix Cap Saturation in
    open Block Grid Prune in
    ∀ {E : Type} [Fintype E] (U : Space E) (k : ℕ),
      Clique.Graphical U → 0 < finrank (ZMod 2) U → (∀ x ∈ U, x ≠ 0 → k ≤ (support x).ncard) →
        k * (finrank (ZMod 2) U + 1) ≤ 2 * Fintype.card E := by
  rintro E _ U k ⟨V,_,a,b,rfl⟩ pos lower
  calc
    _ ≤ k * (Degree.live a b).toFinset.card := by
      rw [Set.toFinset_card]
      exact Nat.mul_le_mul_left _ (Degree.rank a b pos)
    _ = ∑ _i ∈ (Degree.live a b).toFinset, k := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ (Degree.live a b).toFinset, (support (Degree.star a b i)).ncard :=
      sum_le_sum fun i hi ↦ lower _ ⟨Pi.single i 1,rfl⟩ (Set.mem_toFinset.mp hi)
    _ ≤ ∑ i : V, (support (Degree.star a b i)).ncard :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
    _ ≤ _ := Degree.total a b

end GroupOptimization.DeltaModularIP.Shared.Mosaic

/-! # A nonempty even edge set of the three-by-three bipartite graph -/

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Binary Relations Function Matrix Finset

/-- Shifting potentials at the fixed vertex allows arbitrary row and
column contributions. -/
private theorem lines (p q : Bits (Fin 3)) :
    (fun e : Nine ↦ p e.1 + q e.2) ∈ nine := by
  let z : Bits (Fin 2 ⊕ Fin 3) :=
    Sum.elim (fun i ↦ p 0 - p i.succ) (fun j ↦ p 0 + q j)
  refine ⟨z,?_⟩
  funext ⟨i,j⟩
  cases i using Fin.cases with
  | zero => exact sub_zero _
  | succ k =>
    change p 0 + q j - (p 0 - p k.succ) = p k.succ + q j
    abel

private theorem other {x : Bits Nine} (hx : x ∈ dual nine) {e : Nine}
    (nz : x e ≠ 0) (f : Nine → Fin 3)
    (line : (fun j ↦ if f j = f e then (1 : ZMod 2) else 0) ∈ nine) :
    ∃ j, f j = f e ∧ j ≠ e ∧ x j ≠ 0 := by
  by_contra! alone
  have h := mem_dual.mp hx _ line
  rw [dotProduct,sum_eq_single_of_mem e (mem_univ _)] at h
  · exact nz (by simpa using h)
  intro j _ ne
  by_cases eq : f j = f e
  · rw [alone j eq ne,mul_zero]
  simp [eq]

theorem fourWeight :
    open Module Cap Saturation in
    open scoped Classical in
    open Block Grid Prune in
    ∀ x ∈ dual nine, x ≠ 0 → 4 ≤ (support x).ncard := by
  intro x hx nz
  obtain ⟨⟨a,b⟩,hab⟩ := Function.ne_iff.mp nz
  obtain ⟨⟨a',c⟩,eq,ne,hac⟩ := other hx hab Prod.fst (by
    simpa using lines (fun i ↦ if i = a then 1 else 0) 0)
  change a' = a at eq
  subst a'
  have cb : c ≠ b := fun h ↦ ne (Prod.ext rfl h)
  have column (j : Fin 3) (hit : x (a,j) ≠ 0) : ∃ i, i ≠ a ∧ x (i,j) ≠ 0 := by
    obtain ⟨⟨i,k⟩,same,diff,live⟩ := other hx hit Prod.snd (by
      simpa using lines 0 (fun l ↦ if l = j then 1 else 0))
    change k = j at same
    subst k
    exact ⟨i,fun h ↦ diff (Prod.ext h rfl),live⟩
  obtain ⟨d,da,hdb⟩ := column b hab
  obtain ⟨e,ea,hec⟩ := column c hac
  have sub : {(a,b),(a,c),(d,b),(e,c)} ⊆ support x := by
    rintro _ (rfl|rfl|rfl|rfl)
    · exact hab
    · exact hac
    · exact hdb
    exact hec
  apply le_trans _ (Set.ncard_le_ncard sub)
  rw [Set.ncard_insert_of_notMem (by simp [cb.symm,da.symm]),
    Set.ncard_insert_of_notMem (by simp [cb,ea.symm]),Set.ncard_pair (by simp [cb.symm])]

end GroupOptimization.DeltaModularIP.Shared.Mosaic

/-! # Orienting cuts by the ordinary grid in a grid or cone -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

open GroupOptimization.DeltaModularIP.Shared.Flag

def small (f : Edge n → E) (S : Set E) := (f ⁻¹' S).ncard ≤ 1600

def Bounded [Fintype E] (U : Space E) (X : Space I) (b : ℕ) :=
  ∃ (P : Set E) (f : I → E) (C : Type) (_ : Fintype C) (p : E → C),
    Injective f ∧ (∀ i, f i ∉ P) ∧ pinRead U P f = X ∧
    (Focus.Model U p ∨ Focus.Model (dual U) p) ∧ ∀ c, (fiber (p ∘ f) c).ncard ≤ b

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end
