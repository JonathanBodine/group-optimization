import GroupOptimization.DeltaModularIP.Shared.RecoverGraph.Foundations
import TrimodularIP.BitCode.Collect

/-! # Separating vertices by a small set of binary coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

def point {m : ℕ} (i : Fin m) : Fin m → ZMod 2 := fun j ↦ if j = i then 1 else 0

def slice (u : ↥S → Fin m → ZMod 2) (i : ↥S) (v : Fin m) : ZMod 2 :=
  if ∀ j, u j v = point j.val i.val then 1 else 0

/-- A family of cuts in the graph. A vertex belongs to at most one cut side. -/
structure Slices (S : Finset (Fin m)) (h : ↥S → Fin m → ZMod 2) : Prop where
  unit : ∀ i j : ↥S, h i j = point i.val j.val
  unique : ∀ v i j, h i v ≠ 0 → h j v ≠ 0 → i = j

end GroupOptimization.DeltaModularIP.Shared.Envelope

end

/-! # Clearing a common coordinate basis in the images of vertex tags -/

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Matrix Module BinaryCode
open scoped Classical

private theorem coordinates {r : ℕ} (U : Submodule (ZMod 2) (Fin r → ZMod 2)) :
    ∃ K : Finset (Fin r), K.card = finrank (ZMod 2) U ∧
      ∀ y : Fin r → ZMod 2, ∃ z ∈ U, ∀ k ∈ K, z k = y k := by
  let b := finBasis (ZMod 2) U
  let A := Matrix.of (U.subtype ∘ b)
  have eq : space A = U := by
    change Submodule.span (ZMod 2) (Set.range (U.subtype ∘ b)) = U
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  refine ⟨keys A, ?_, ?_⟩
  · rw [(basisResult A).2.2.2, rank_eq_finrank_span_row]
    exact congrArg (fun V : Submodule (ZMod 2) (Fin r → ZMod 2) ↦ finrank (ZMod 2) V) eq
  intro y
  obtain ⟨z, hz⟩ := (SignTable.order_bijective A).2 (y ∘ order A)
  refine ⟨z.val, eq.le z.property, ?_⟩
  intro k hk
  obtain ⟨j,rfl⟩ : k ∈ Set.range (order A) := by
    rw [order, Finset.range_orderEmbOfFin]
    exact hk
  exact congrFun hz j

/-- The tag vectors restrict to the unit vectors on the specified set.
All tag vectors have image supported on the same small set. -/
theorem sparseTags :
    open Finset Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision PathTest in
    ∀ {m r : ℕ} (F : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
      (S : Finset (Fin m)), ∃ (L : Finset (Fin r)) (u : ↥S → Fin m → ZMod 2),
        L.card + finrank (ZMod 2) (LinearMap.range F) ≤ r + S.card ∧
        (∀ i j : ↥S, u i j = point i.val j.val) ∧
        ∀ i, nz (F (u i)) ⊆ L := by
  intro m r F S
  let read : (Fin m → ZMod 2) →ₗ[ZMod 2] (↥S → ZMod 2) :=
    { toFun := fun x i ↦ x i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let U := (LinearMap.ker read).map F
  obtain ⟨K, card, clear⟩ := coordinates U
  have lift (i : ↥S) : ∃ x ∈ LinearMap.ker read, ∀ k ∈ K, F x k = F (point i.val) k := by
    obtain ⟨z, ⟨x,hx,rfl⟩, hz⟩ := clear (F (point i.val))
    exact ⟨x, hx, hz⟩
  choose x zero hit using lift
  refine ⟨Kᶜ, fun i ↦ point i.val - x i, ?_, ?_, ?_⟩
  · have loss : finrank (ZMod 2) (LinearMap.range read) ≤ S.card := by
      simpa only [finrank_pi, Fintype.card_coe] using
        (Submodule.finrank_le (LinearMap.range read))
    have rank := Binary.finrank_map_add_finrank_inf_ker (LinearMap.ker read) F
    have ker := Submodule.finrank_mono
      (inf_le_right : LinearMap.ker read ⊓ LinearMap.ker F ≤ LinearMap.ker F)
    have := F.finrank_range_add_finrank_ker
    have := read.finrank_range_add_finrank_ker
    have total := Finset.card_add_card_compl K
    rw [Fintype.card_fin] at total
    unfold U at card
    omega
  · intro i j
    have h : x i j.val = 0 := congrFun (LinearMap.mem_ker.mp (zero i)) j
    simp [h]
  intro i k hk
  apply Finset.mem_compl.mpr
  intro kept
  apply (Finset.mem_filter.mp hk).2
  rw [map_sub, Pi.sub_apply, hit i k kept, sub_self]

end GroupOptimization.DeltaModularIP.Shared.Envelope

/-! # Discrepancies on all the original pivot columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

def takeKeys (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (keys A).card → ZMod 2) where
  toFun x := x ∘ order A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def delta (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    Module.End (ZMod 2) (Fin n → ZMod 2) where
  toFun x := x - takeKeys A x ᵥ* basis A
  map_add' x y := by simp only [map_add,add_vecMul]; abel
  map_smul' d x := by simp only [map_smul,smul_vecMul,smul_sub,RingHom.id_apply]

def miss (A : Matrix (Fin r) (Fin n) (ZMod 2)) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  W.map (delta A)

def bad (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m)
    (Q : Submodule (ZMod 2) (Fin n → ZMod 2)) : Finset (Fin m) :=
  {v | delta A (diff (ZMod 2) a c (point v)) ∉ Q}

end GroupOptimization.DeltaModularIP.Shared.Envelope

end

/-! # Rank and support of discrepancies on a binary coordinate basis -/

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Matrix Module BinaryCode

theorem errorSpace :
    open Finset Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision PathTest in
    open scoped Classical in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
      (W : Submodule (ZMod 2) (Fin n → ZMod 2)),
      LinearMap.ker (delta A) = space A ∧ miss A W ≤ space A ⊔ W ∧
      finrank (ZMod 2) (miss A W) = Binary.deficit W (space A) ∧
      (keys A).card ≤ finrank (ZMod 2) (W.map (takeKeys A)) + Binary.deficit (space A) W := by
  intro r n A W
  obtain ⟨span, pivot, _, card⟩ := basisResult A
  have read (c : Fin (keys A).card → ZMod 2) : takeKeys A (c ᵥ* basis A) = c := by
    change c ᵥ* (basis A).submatrix id (order A) = c
    rw [pivot, vecMul_one]
  have reconstruct (c : Fin (keys A).card → ZMod 2) : c ᵥ* basis A ∈ space A := by
    rw [← span, mem_space_iff]
    exact ⟨c, rfl⟩
  have ker : LinearMap.ker (delta A) = space A := by
    ext x
    rw [LinearMap.mem_ker]
    change x - takeKeys A x ᵥ* basis A = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro eq
      exact eq.symm ▸ reconstruct (takeKeys A x)
    intro hx
    rw [← span, mem_space_iff] at hx
    obtain ⟨c,rfl⟩ := hx
    rw [read]
  refine ⟨ker, ?_, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_right hx)
      (Submodule.mem_sup_left (reconstruct (takeKeys A x)))
  · have rank := Binary.finrank_map_add_finrank_inf_ker W (delta A)
    rw [ker] at rank
    unfold miss Binary.deficit
    omega
  have zero : (space A ⊓ W) ⊓ LinearMap.ker (takeKeys A) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have mem : x ∈ space A := hx.1.1
    have key : takeKeys A x = 0 := hx.2
    rw [← span, mem_space_iff] at mem
    obtain ⟨c,rfl⟩ := mem
    rw [read] at key
    rw [key, zero_vecMul]
    exact Submodule.zero_mem _
  have rank := Binary.finrank_map_add_finrank_inf_ker (space A ⊓ W) (takeKeys A)
  rw [zero, finrank_bot, add_zero] at rank
  have mono := Submodule.finrank_mono (Submodule.map_mono (f := takeKeys A)
    (inf_le_right : space A ⊓ W ≤ W))
  have dim : (keys A).card = finrank (ZMod 2) (space A) :=
    card.trans (rank_eq_finrank_span_row A)
  unfold Binary.deficit
  omega

end GroupOptimization.DeltaModularIP.Shared.Envelope

/-! # Majorities of five combinations of at most two chart rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

def majority (y : Fin 5 → Fin n → ZMod 2) (j : Fin n) : ZMod 2 :=
  if 3 ≤ #{i | y i j ≠ 0} then 1 else 0

def guess (A : Matrix (Fin r) (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) :=
  ∃ f : Fin 5 → Fin (keys A).card → ZMod 2,
    (∀ i, (nz (f i)).card ≤ 2) ∧ majority (fun i ↦ f i ᵥ* basis A) = v

def learned (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  Submodule.span (ZMod 2) {v | v ∈ miss A W ∧ guess A v}

def light (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m)
    {S : Finset (Fin m)} (h : ↥S → Fin m → ZMod 2) : Finset (↥S) :=
  {i : ↥S | (nz (takeKeys A (diff (ZMod 2) a c (h i)))).card ≤ 2}

end GroupOptimization.DeltaModularIP.Shared.Envelope

end

/-! # Turning exceptional vertices into a single ground vertex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

def merged (S : Finset (Fin m)) (v : Fin m) : Fin (m+1) :=
  if v ∈ S then 0 else v.succ

end GroupOptimization.DeltaModularIP.Shared.Envelope

end

/-! # Merging the exceptional vertices and bounding the dimension loss -/

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Module Subdivision

private theorem of_points {n m : ℕ} {a c : Fin n → Fin m}
    {U : Submodule (ZMod 2) (Fin n → ZMod 2)} (x : Fin m → ZMod 2)
    (h : ∀ v, x v ≠ 0 → diff (ZMod 2) a c (point v) ∈ U) :
    diff (ZMod 2) a c x ∈ U := by
  have expand : x = ∑ v, x v • point v := by
    funext v
    simp [Finset.sum_apply,point]
  rw [expand,map_sum]
  refine U.sum_mem fun v _ ↦ ?_
  rw [map_smul]
  by_cases hv : x v = 0
  · simp [hv]
  exact U.smul_mem _ (h v hv)

theorem collapse :
    open Finset Matrix Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode PathTest in
    open scoped Classical in
    ∀ {n m : ℕ} (a c : Fin n → Fin m) (S : Finset (Fin m))
      (U : Submodule (ZMod 2) (Fin n → ZMod 2)),
      (∀ v, v ∉ S → diff (ZMod 2) a c (point v) ∈ U) →
      let W := tension (ZMod 2) a c
      let Y := tension (ZMod 2) (merged S ∘ a) (merged S ∘ c)
      Y ≤ W ∧ Y ≤ U ∧ finrank (ZMod 2) W ≤ finrank (ZMod 2) Y + S.card := by
  intro n m a c S U good W Y
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨x ∘ merged S,rfl⟩
  · rintro _ ⟨x,rfl⟩
    let y := fun v ↦ x (merged S v) - x 0
    have shift : diff (ZMod 2) (merged S ∘ a) (merged S ∘ c) x = diff (ZMod 2) a c y := by
      funext e
      simp [diff,y]
    rw [shift]
    exact of_points y fun v hv ↦ good v fun vs ↦ hv (by simp [y,merged,vs])
  let D := Submodule.span (ZMod 2) ((fun v ↦ diff (ZMod 2) a c (point v)) '' (S : Set (Fin m)))
  have small : finrank (ZMod 2) D ≤ S.card := by
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans (le_trans Set.ncard_image_le ?_)
    rw [Set.ncard_coe_finset]
  have cover : W ≤ Y ⊔ D := by
    rintro _ ⟨x,rfl⟩
    refine of_points x fun v _ ↦ ?_
    by_cases vs : v ∈ S
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨v,vs,rfl⟩)
    have read : point v.succ ∘ merged S = point v := by
      funext u
      by_cases us : u ∈ S
      · have ne : u ≠ v := fun eq ↦ vs (eq ▸ us)
        simp [point,merged,us,ne,(Fin.succ_ne_zero v).symm]
      simp [point,merged,us]
    apply Submodule.mem_sup_left
    rw [← read]
    exact ⟨point v.succ,rfl⟩
  exact (Submodule.finrank_mono cover).trans (((Nat.le_add_right _ _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq Y D)).trans (Nat.add_le_add_left small _))

end GroupOptimization.DeltaModularIP.Shared.Envelope

/-! # A short list containing a near extension with a large graphic subspace -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

def contains (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (t : ℕ) :=
  ∃ Y, IsGraphic Y ∧ Y ≤ V ∧ finrank (ZMod 2) V ≤ finrank (ZMod 2) Y + t

def enlarge (A : Matrix (Fin r) (Fin n) (ZMod 2)) (B : Matrix (Fin b) (Fin n) (ZMod 2)) :=
  Matrix.of (Fin.append A.row B.row)

end GroupOptimization.DeltaModularIP.Shared.Envelope

end

/-! # Reducing approximate graph recovery to the case of a containing space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

def accepted (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (k : ℕ) (y : Value) :=
  ∃ (p : ℕ) (a c : Fin n → Fin p), Binary.codimSum V (tension (ZMod 2) a c) ≤ k ∧
    y = graph a c

def reply (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (t k : ℕ) (y : Value) :=
  (¬ contains V t ∧ y = noResult) ∨ ∃ z, accepted V k z ∧ y = withResult z

def SolveAt (t k : ℕ) :=
  ∃ (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Runs q d e (r+n) (SignTable.source A) (reply (space A) t k)

end GroupOptimization.DeltaModularIP.Shared.Envelope

end

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Module Subdivision BinaryCode
open scoped Classical

theorem sliceLoad :
    open Matrix Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest in
    ∀ {m n : ℕ} (a c : Fin n → Fin m) (S : Finset (Fin m))
      (h : ↥S → Fin m → ZMod 2), Slices S h →
      ∀ j, #{i | diff (ZMod 2) a c (h i) j ≠ 0} ≤ 2 := by
  intro m n a c S h good j
  let atV (v : Fin m) := univ.filter (fun i ↦ h i v ≠ 0)
  have one (v) : (atV v).card ≤ 1 := by
    exact card_le_one.mpr fun i hi k hk ↦
      good.unique v i k (mem_filter.mp hi).2 (mem_filter.mp hk).2
  have sub : univ.filter (fun i ↦ diff (ZMod 2) a c (h i) j ≠ 0) ⊆
      atV (a j) ∪ atV (c j) := by
    intro i hi
    by_contra off
    simp only [mem_union,atV,mem_filter,mem_univ,true_and,not_or,ne_eq,not_not] at off
    exact (mem_filter.mp hi).2 (by simp [diff,off.1,off.2])
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (one _) (one _)))

private theorem sliced {m : ℕ} {S : Finset (Fin m)} (u : ↥S → Fin m → ZMod 2)
    (id : ∀ i j : ↥S, u i j = point i.val j.val) : Slices S (slice u) := by
  have unique (i j : ↥S) (eq : ∀ k : ↥S, point k.val i.val = point k.val j.val) :
      i = j := by
    by_contra ne
    have h := eq j
    simp [point,show i.val ≠ j.val from fun e ↦ ne (Subtype.ext e)] at h
  constructor
  · intro i j
    by_cases e : i = j
    · subst j
      simp [slice,id,point]
    have ne : ¬ ∀ k : ↥S, u k j = point k.val i.val :=
      fun eq ↦ e (unique i j fun k ↦ (eq k).symm.trans (id k j))
    rw [slice,ite_eq_right ne,point,
      ite_eq_right (show j.val ≠ i.val from fun h ↦ e (Subtype.ext h.symm))]
  · intro v i j hi hj
    simp only [slice,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at hi hj
    exact unique i j fun k ↦ (hi k).symm.trans (hj k)

theorem sparseSlices_of (tags : (
    open Matrix Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest in
    ∀ {m r : ℕ} (F : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
      (S : Finset (Fin m)), ∃ (L : Finset (Fin r)) (u : ↥S → Fin m → ZMod 2),
        L.card + finrank (ZMod 2) (LinearMap.range F) ≤ r + S.card ∧
        (∀ i j : ↥S, u i j = point i.val j.val) ∧
        ∀ i, nz (F (u i)) ⊆ L)) :
    open Matrix Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest in
    ∀ {m r : ℕ} (a c : Fin r → Fin m) (S : Finset (Fin m)),
      ∃ h : ↥S → Fin m → ZMod 2, Slices S h ∧
        (∑ i, (nz (diff (ZMod 2) a c (h i))).card) +
          2 * finrank (ZMod 2) (tension (ZMod 2) a c) ≤ 2 * (r + S.card) := by
  intro m r a c S
  obtain ⟨L,u,size,id,support⟩ := tags (diff (ZMod 2) a c) S
  have good := sliced u id
  refine ⟨slice u,good,?_⟩
  let D := fun i ↦ diff (ZMod 2) a c (slice u i)
  have sub (i) : nz (D i) ⊆ L := by
    intro e he
    by_contra off
    have eq (k) : u k (c e) = u k (a e) := by
      apply sub_eq_zero.mp
      by_contra ne
      exact off (support k (mem_filter.mpr ⟨mem_univ _,ne⟩))
    apply (mem_filter.mp he).2
    change slice u i (c e) - slice u i (a e) = 0
    simp [slice,eq]
  have count (i) : (nz (D i)).card = ∑ e ∈ L, if D i e ≠ 0 then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    congr 1
    exact Finset.ext fun e ↦ ⟨fun he ↦ mem_filter.mpr ⟨sub i he,(mem_filter.mp he).2⟩,
      fun he ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩⟩
  have bound : (∑ i, (nz (D i)).card) ≤ 2 * L.card := by
    simp_rw [count]
    rw [sum_comm]
    calc
      _ ≤ ∑ _e ∈ L, 2 := by
        refine sum_le_sum fun e _ ↦ ?_
        rw [sum_boole,Nat.cast_id]
        exact sliceLoad a c S _ good e
      _ = _ := by simp [Nat.mul_comm]
  unfold tension
  exact (Nat.add_le_add_right bound _).trans (by omega)

end GroupOptimization.DeltaModularIP.Shared.Envelope

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Matrix Module Subdivision BinaryCode
open scoped Classical

theorem five :
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
      (v : Fin n → ZMod 2) (x : Fin 5 → Fin n → ZMod 2),
      (∀ i, delta A (x i) = v) →
      (∀ i, (nz (takeKeys A (x i))).card ≤ 2) →
      (∀ j, #{i | x i j ≠ 0} ≤ 2) → guess A v := by
  intro r n A v x agree small load
  refine ⟨fun i ↦ takeKeys A (x i),small,?_⟩
  funext j
  let y := fun i ↦ (takeKeys A (x i) ᵥ* basis A) j
  have same (i) (zero : x i j = 0) : y i = v j := by
    have eq : x i j - y i = v j := congrFun (agree i) j
    exact (by decide : ∀ a b d : ZMod 2, a - b = d → a = 0 → b = d) _ _ _ eq zero
  change (if 3 ≤ #{i | y i ≠ 0} then 1 else 0) = v j
  by_cases hv : v j = 0
  · have le : #{i | y i ≠ 0} ≤ 2 := by
      refine le_trans (card_le_card ?_) (load j)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,fun z ↦ (mem_filter.mp hi).2 ((same i z).trans hv)⟩
    rw [ite_eq_right (by omega),hv]
  · have count := card_filter_add_card_filter_not (s := univ) (fun i ↦ x i j ≠ 0)
    rw [card_univ,Fintype.card_fin] at count
    have le : 3 ≤ #{i | y i ≠ 0} := by
      refine le_trans ?_ (card_le_card (s := univ.filter (fun i ↦ ¬ x i j ≠ 0)) ?_)
      · have := load j
        omega
      · intro i hi
        have eq := same i (not_not.mp (mem_filter.mp hi).2)
        exact mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hv⟩
    rw [ite_eq_left le]
    exact (by decide : ∀ d : ZMod 2, d ≠ 0 → 1 = d) _ hv

theorem lightBound_of (out : (
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest in
    ∀ {r n m : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m)
      (Q : Submodule (ZMod 2) (Fin n → ZMod 2))
      (h : ↥(bad A a c Q) → Fin m → ZMod 2), Slices (bad A a c Q) h →
      ∀ i, delta A (diff (ZMod 2) a c (h i)) ∉ Q)) :
    open Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest in
    ∀ {r n m : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m),
      let W := tension (ZMod 2) a c
      let S := bad A a c (learned A W)
      ∀ h : ↥S → Fin m → ZMod 2, Slices S h →
        (light A a c h).card ≤ 4 * 2 ^ finrank (ZMod 2) (miss A W) := by
  intro r n m A a c W S h cuts
  let x := fun i ↦ diff (ZMod 2) a c (h i)
  let tag : ↥S → ↥(miss A W) := fun i ↦
    ⟨delta A (x i),x i,⟨h i,rfl⟩,rfl⟩
  by_contra! big
  have size : (univ : Finset ↥(miss A W)).card * 4 < (light A a c h).card := by
    rw [card_univ,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,mul_comm]
    exact big
  obtain ⟨v,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := tag) (fun _ _ ↦ mem_univ _) size
  obtain ⟨F,sub,num⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  let p := F.orderEmbOfFin num
  have mem (i : Fin 5) : p i ∈ light A a c h ∧ tag (p i) = v :=
    mem_filter.mp (sub (F.orderEmbOfFin_mem num i))
  have eq (i) : delta A (x (p i)) = v.val := congrArg Subtype.val (mem i).2
  have guessed : guess A v.val := by
    refine five A v.val (fun i ↦ x (p i)) eq (fun i ↦ (mem_filter.mp (mem i).1).2) ?_
    intro j
    refine le_trans ?_ (sliceLoad a c S h cuts j)
    exact card_le_card_of_injOn p (fun i hi ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
      p.injective.injOn
  have denied := out A a c (learned A W) h cuts (p 0)
  apply denied
  rw [show delta A (diff (ZMod 2) a c (h (p 0))) = v.val from eq 0]
  exact Submodule.subset_span ⟨v.property,guessed⟩

end GroupOptimization.DeltaModularIP.Shared.Envelope

/-! # Bounding the exceptional vertices by charging the non-light slices -/

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Module Subdivision BinaryCode
open scoped Classical

theorem sparseSlices :
    open Matrix Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest in
    ∀ {m r : ℕ} (a c : Fin r → Fin m) (S : Finset (Fin m)),
      ∃ h : ↥S → Fin m → ZMod 2, Slices S h ∧
        (∑ i, (nz (diff (ZMod 2) a c (h i))).card) +
          2 * finrank (ZMod 2) (tension (ZMod 2) a c) ≤ 2 * (r + S.card) := sparseSlices_of sparseTags

private theorem count {m : ℕ} {S : Finset (Fin m)} (f : ↥S → ℕ) :
    3 * S.card ≤ (∑ i, f i) + 3 * #{i | f i ≤ 2} := by
  calc
    _ = ∑ _i : ↥S, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ i, (f i + 3 * (if f i ≤ 2 then 1 else 0)) := by
      refine sum_le_sum fun i _ ↦ ?_
      split <;> omega
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id]

private theorem budget {d t b : ℕ} (h : t + d ≤ b) : 2^d + t ≤ 2^b := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  clear h
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_add, pow_succ]
    have pos : 0 < 2 ^ (t + d) := by positivity
    omega

theorem badBound_of (small : (
    open Matrix Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest in
    ∀ {r n m : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m),
      let W := tension (ZMod 2) a c
      let S := bad A a c (learned A W)
      ∀ h : ↥S → Fin m → ZMod 2, Slices S h →
        (light A a c h).card ≤ 4 * 2 ^ finrank (ZMod 2) (miss A W))) :
    open Matrix Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest in
    ∀ {r n m b : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m),
      let W := tension (ZMod 2) a c
      Binary.codimSum (space A) W ≤ b → (bad A a c (learned A W)).card ≤ 12 * 2^b := by
  intro r n m b A a c W cost
  let S := bad A a c (learned A W)
  obtain ⟨h, good, load⟩ := sparseSlices (a ∘ order A) (c ∘ order A) S
  have eq : tension (ZMod 2) (a ∘ order A) (c ∘ order A) = W.map (takeKeys A) := by
    unfold W tension
    rw [← LinearMap.range_comp]
    rfl
  rw [eq] at load
  let weight := fun i ↦ (nz (takeKeys A (diff (ZMod 2) a c (h i)))).card
  change (∑ i, weight i) + 2 * finrank (ZMod 2) (W.map (takeKeys A)) ≤
    2 * ((keys A).card + S.card) at load
  have lower : 3 * S.card ≤ (∑ i, weight i) + 3 * (light A a c h).card := count weight
  obtain ⟨_, _, dim, key⟩ := errorSpace A W
  have upper := small A a c h good
  change (light A a c h).card ≤ 4 * 2 ^ finrank (ZMod 2) (miss A W) at upper
  have pay : 2 ^ finrank (ZMod 2) (miss A W) + Binary.deficit (space A) W ≤ 2 ^ b := by
    rw [dim]
    exact budget cost
  change S.card ≤ _
  omega

end GroupOptimization.DeltaModularIP.Shared.Envelope

/-! # A padded basis consisting entirely of guessed discrepancies -/

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Function Module BinaryCode

private theorem guess_zero {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    guess A 0 := by
  refine ⟨fun _ ↦ 0,by simp [nz],?_⟩
  funext j
  simp [majority]

theorem learnedBasis :
    open Finset Matrix in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision PathTest in
    open scoped Classical in
    ∀ {r n b : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
      (W : Submodule (ZMod 2) (Fin n → ZMod 2)), Binary.codimSum (space A) W ≤ b →
      ∃ B : Matrix (Fin b) (Fin n) (ZMod 2), (∀ i, guess A (B i)) ∧ space B = learned A W := by
  classical
  intro r n b A W bound
  let D := {v | v ∈ miss A W ∧ guess A v}
  let x : D → Fin n → ZMod 2 := Subtype.val
  obtain ⟨K,g,inj,span,ind⟩ := exists_linearIndependent' (ZMod 2) x
  let _ : Finite K := Finite.of_injective g inj
  let _ := Fintype.ofFinite K
  have eq : Set.range x = D := Subtype.range_coe
  have sub : Submodule.span (ZMod 2) D ≤ miss A W :=
    Submodule.span_le.mpr fun _ hv ↦ hv.1
  obtain ⟨p⟩ : Nonempty (K ↪ Fin b) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← finrank_span_eq_card ind,span,eq]
    refine (Submodule.finrank_mono sub).trans ?_
    rw [(errorSpace A W).2.2.1]
    exact (Nat.le_add_left _ _).trans bound
  let y := extend p (x ∘ g) (0 : Fin b → Fin n → ZMod 2)
  have good (i) : y i ∈ D := by
    by_cases hit : i ∈ Set.range p
    · obtain ⟨j,rfl⟩ := hit
      rw [show y (p j) = x (g j) from p.injective.extend_apply _ _ _]
      exact (g j).property
    rw [show y i = 0 from extend_apply' _ _ _ hit]
    exact ⟨Submodule.zero_mem _,guess_zero A⟩
  refine ⟨Matrix.of y,fun i ↦ (good i).2,?_⟩
  change Submodule.span (ZMod 2) (Set.range y) = Submodule.span (ZMod 2) D
  apply le_antisymm
  · exact Submodule.span_mono (Set.range_subset_iff.mpr good)
  rw [← eq,← span]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨p i,p.injective.extend_apply _ _ _⟩

end GroupOptimization.DeltaModularIP.Shared.Envelope

/-! # Unit readings on the exceptional vertices retain their discrepancies -/

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Subdivision

theorem outside :
    open Finset Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode PathTest in
    open scoped Classical in
    ∀ {r n m : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m)
      (Q : Submodule (ZMod 2) (Fin n → ZMod 2))
      (h : ↥(bad A a c Q) → Fin m → ZMod 2), Slices (bad A a c Q) h →
      ∀ i, delta A (diff (ZMod 2) a c (h i)) ∉ Q := by
  classical
  intro r n m A a c Q h slices i
  let F := (delta A).comp (diff (ZMod 2) a c)
  let x := point i.val - h i
  have clear (v : Fin m) (hv : v ∈ bad A a c Q) : x v = 0 :=
    sub_eq_zero.mpr (slices.unit i ⟨v,hv⟩).symm
  have rest : F x ∈ Q := by
    have expand : x = ∑ v, x v • point v := by
      funext v
      simp [Finset.sum_apply,point]
    rw [expand,map_sum]
    refine Q.sum_mem fun v _ ↦ ?_
    rw [map_smul]
    by_cases hv : v ∈ bad A a c Q
    · simp [clear v hv]
    apply Q.smul_mem
    simpa [bad,F] using hv
  change F (point i.val - h i) ∈ Q at rest
  rw [map_sub] at rest
  intro hit
  have mem : F (point i.val) ∈ Q := (Q.sub_mem_iff_left hit).mp rest
  exact (Finset.mem_filter.mp i.property).2 mem

end GroupOptimization.DeltaModularIP.Shared.Envelope

/-! # Encoding the b rows by at most ten times b index triples -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

abbrev Slots (b k : ℕ) := Finset (Fin b × Fin 5 × Fin k)

def coefficients {b k : ℕ} (L : Slots b k) (i : Fin b) :
    Matrix (Fin 5) (Fin k) (ZMod 2) :=
  Matrix.of fun j t ↦ if (i,j,t) ∈ L then 1 else 0

def decoded (A : Matrix (Fin r) (Fin n) (ZMod 2)) {b : ℕ} (L : Slots b (keys A).card) :
    Matrix (Fin b) (Fin n) (ZMod 2) :=
  Matrix.of fun i ↦ majority (coefficients L i * basis A)

end GroupOptimization.DeltaModularIP.Shared.Envelope

end

/-! # Enumerating majority rows via bounded sets of coefficient indices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open GroupSFM GroupSFM.Machine BinaryCode Stable Graphic.Grid
open scoped Classical

theorem majorityCode :
    open Finset Matrix Module Function in
    open GroupConstrainedIP Subdivision PathTest in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
      {Y : ∀ i, Matrix (Fin 5) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (Y i)) →
      SP E (fun i ↦ vector (majority (Y i))) := by
  intro Ω E n Y width data
  have trans := transposeCode data width
  refine width.vec fun D l j ↦ ?_
  have col := (trans.pull l).get (i := fun i ↦ i.2) j
  have votes := (supportCode col).card
  refine ((Run.const D 3).le votes).iff fun i ↦ ?_
  change 3 ≤ (nz (fun k ↦ Y i.1 k i.2)).card ↔ majority (Y i.1) i.2 ≠ 0
  simp [nz, majority]

private def slots (b k : ℕ) : Stable.Numbering (Fin b × Fin 5 × Fin k) :=
  (Numbering.fin b).prod ((Numbering.fin 5).prod (Numbering.fin k))

private theorem prod_pack {X Y : Type} (M : Stable.Numbering X) (N : Stable.Numbering Y)
    (i : Fin M.n) (j : Fin N.n) : (M.prod N).e (pack i j) = (M.e i, N.e j) :=
  congrArg (Equiv.prodCongr M.e N.e) (finProdFinEquiv.symm_apply_apply (i,j))

private theorem slot_eq {b k : ℕ} (i : Fin b) (j : Fin 5) (t : Fin k) :
    (slots b k).e (pack i (pack j t)) = (i, j, t) := by
  exact (prod_pack (Numbering.fin b) ((Numbering.fin 5).prod (Numbering.fin k))
    i (pack j t)).trans (congrArg (Prod.mk i)
      (prod_pack (Numbering.fin 5) (Numbering.fin k) j t))

private theorem coefficientCode {Ω : Type} {E : Env Ω} {k : Ω → ℕ} {b : ℕ}
    {L : ∀ i, Slots b (k i)} {u : Ω → Fin b}
    (size : SP E (fun i ↦ .idx (k i))) (bits : SP E (fun i ↦ (slots b (k i)).bits (L i)))
    (row : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ matrix (coefficients (L i) (u i))) := by
  unfold Numbering.bits Numbering.table at bits
  have five := Run.const E 5
  refine five.vec fun _ l j ↦ (size.pull l).vec fun _ t v ↦ ?_
  have pos := (size.pull (t.trans l)).packIndex (j.pull t) v
  have key := ((five.mul size).pull (t.trans l)).packIndex (row.pull (t.trans l)) pos
  have answer := (bits.pull (t.trans l)).get
    (i := fun i ↦ pack (u i.1.1) (pack i.1.2 i.2)) key
  refine answer.congr fun i ↦ ?_
  apply congrArg Value.bit
  apply decide_eq_decide.mpr
  simp [slot_eq, coefficients]

private theorem decodeCode {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {b : ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {L : ∀ i, Slots b (keys (A i)).card}
    (width : SP E (fun i ↦ .idx (n i)))
    (mat : SP E (fun i ↦ matrix (basis (A i))))
    (bits : SP E (fun i ↦ (slots b (keys (A i)).card).bits (L i))) :
    SP E (fun i ↦ matrix (decoded (A i) (L i))) := by
  refine (Run.const E b).vec fun D l u ↦ ?_
  have entries := coefficientCode (Ω := Steps fun _ : Ω ↦ b) (E := D)
    (L := fun i ↦ L i.1) (u := fun i ↦ i.2)
    (mat.len.pull l) (bits.pull l) u
  exact majorityCode (width.pull l) (product entries (mat.pull l) (width.pull l))

theorem enumerate_of (encode : (
    open Finset Matrix Module Function in
    open GroupConstrainedIP Subdivision PathTest in
    ∀ {r n b : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
      (B : Matrix (Fin b) (Fin n) (ZMod 2)), (∀ i, guess A (B i)) →
      ∃ L : Slots b (keys A).card, L.card ≤ 10*b ∧ decoded A L = B)) :
    open Finset Matrix Module Function in
    open GroupConstrainedIP Subdivision PathTest in
    ∀ (b : ℕ) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
      ∃ (l : Ω → ℕ) (F : ∀ i, Fin (l i) → Matrix (Fin b) (Fin (n i)) (ZMod 2)),
        SP E (fun i ↦ .vec (l i) fun j ↦ matrix (F i j)) ∧
        ∀ i (B : Matrix (Fin b) (Fin (n i)) (ZMod 2)), (∀ t, guess (A i) (B t)) → ∃ j, F i j = B := by
  intro b Ω E r n A width data
  let M := fun i ↦ slots b (keys (A i)).card
  let count := fun i ↦ ((M i).n + 1) ^ (10*b)
  let F := fun i (j : Fin (count i)) ↦ decoded (A i) (smallSet (M i) (10*b) j)
  have mat := (basisCode width data).2.2
  have size : SP E (fun i ↦ .idx (M i).n) :=
    (Run.const E b).mul ((Run.const E 5).mul mat.len)
  refine ⟨count, F, ?_, ?_⟩
  · refine (smallCount (10*b) size).vec fun _ l j ↦ ?_
    have bits := smallCode (10*b) (L := fun i : Steps count ↦ M i.1)
      (a := fun i ↦ i.2) (size.pull l) j
    exact decodeCode (Ω := Steps count) (A := fun i ↦ A i.1) (b := b)
      (L := fun i ↦ smallSet (M i.1) (10*b) i.2) (width.pull l) (mat.pull l) bits
  intro i B guesses
  obtain ⟨L, bound, eq⟩ := encode (A i) B guesses
  obtain ⟨j, hj⟩ := smallSet_covers (M i) (10*b) L bound
  exact ⟨j, by unfold F; rw [hj, eq]⟩

end GroupOptimization.DeltaModularIP.Shared.Envelope

end

/-! # Increasing the input space by at most b dimensions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

theorem lightBound :
    ∀ {r n m : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m),
      let W := tension (ZMod 2) a c
      let S := bad A a c (learned A W)
      ∀ h : ↥S → Fin m → ZMod 2, Slices S h →
        (light A a c h).card ≤ 4 * 2 ^ finrank (ZMod 2) (miss A W) := lightBound_of outside

theorem badBound :
    ∀ {r n m b : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m),
      let W := tension (ZMod 2) a c
      Binary.codimSum (space A) W ≤ b → (bad A a c (learned A W)).card ≤ 12 * 2^b := badBound_of lightBound

theorem into_sup (A : Matrix (Fin r) (Fin n) (ZMod 2)) {x : Fin n → ZMod 2}
    (h : delta A x ∈ Q) : x ∈ space A ⊔ Q := by
  have recon : takeKeys A x ᵥ* basis A ∈ space A := by
    rw [← (basisResult A).1,mem_space_iff]
    exact ⟨_,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,recon,_,h,by change _ + (x - takeKeys A x ᵥ* basis A) = _; abel⟩

theorem learnedSpace :
    ∀ {r n m b : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (a c : Fin n → Fin m),
      let W := tension (ZMod 2) a c
      Binary.codimSum (space A) W ≤ b →
      contains (space A ⊔ learned A W) (b + 12 * 2^b) := by
  intro r n m b A a c W cost
  let S := bad A a c (learned A W)
  let U := space A ⊔ learned A W
  have few : S.card ≤ 12 * 2^b := badBound A a c cost
  have keep (v) (hv : v ∉ S) : diff (ZMod 2) a c (point v) ∈ U := by
    apply into_sup
    simpa only [S,bad,mem_filter,mem_univ,true_and,not_not] using hv
  obtain ⟨_,sub,loss⟩ := collapse a c S U keep
  refine ⟨_,⟨_,_,_,rfl⟩,sub,?_⟩
  have le : learned A W ≤ miss A W := Submodule.span_le.mpr fun _ h ↦ h.1
  have inc : U ≤ space A ⊔ W :=
    sup_le le_sup_left (le.trans (errorSpace A W).2.1)
  have rank := Submodule.finrank_mono inc
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (space A) W
  have gap : finrank (ZMod 2) ↥(space A ⊔ W) ≤ finrank (ZMod 2) W + b := by
    unfold Binary.codimSum Binary.deficit at cost
    omega
  exact rank.trans (gap.trans (by unfold W; omega))

theorem enlarge_space (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (B : Matrix (Fin b) (Fin n) (ZMod 2)) : space (enlarge A B) = space A ⊔ space B := by
  have eq : Set.range (enlarge A B).row = Set.range A.row ∪ Set.range B.row := by
    change Set.range (Fin.append A.row B.row) = _
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      cases j using Fin.addCases with
      | left j => exact Or.inl ⟨j,(Fin.append_left ..).symm⟩
      | right j => exact Or.inr ⟨j,(Fin.append_right ..).symm⟩
    rintro (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨j.castAdd b,Fin.append_left ..⟩
    exact ⟨j.natAdd r,Fin.append_right ..⟩
  rw [space,eq,Submodule.span_union]
  rfl

theorem enlarge_bound (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (B : Matrix (Fin b) (Fin n) (ZMod 2)) :
    space A ≤ space (enlarge A B) ∧ Binary.codimSum (space A) (space (enlarge A B)) ≤ b := by
  rw [enlarge_space]
  refine ⟨le_sup_left,?_⟩
  rw [Binary.codimSum_of_le le_sup_left]
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (space A) (space B)
  have bound : finrank (ZMod 2) (space B) ≤ b := by
    rw [rank_space]
    simpa using rank_le_card_height B
  omega

theorem extension :
    ∀ {r n b : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)), RecoverGraph.near (space A) b →
      ∃ B : Matrix (Fin b) (Fin n) (ZMod 2), (∀ i, guess A (B i)) ∧
        contains (space (enlarge A B)) (b + 12 * 2^b) := by
  rintro r n b A ⟨_,⟨m,a,c,rfl⟩,cost⟩
  obtain ⟨B,hg,eq⟩ := learnedBasis A _ cost
  refine ⟨B,hg,?_⟩
  rw [enlarge_space,eq]
  exact learnedSpace A a c cost

end GroupOptimization.DeltaModularIP.Shared.Envelope

end

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Matrix BinaryCode
open scoped Classical

theorem encodable :
    open Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision PathTest in
    ∀ {r n b : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
      (B : Matrix (Fin b) (Fin n) (ZMod 2)), (∀ i, guess A (B i)) →
      ∃ L : Slots b (keys A).card, L.card ≤ 10*b ∧ decoded A L = B := by
  intro r n b A B guesses
  unfold guess at guesses
  choose f sparse output using guesses
  let L : Slots b (keys A).card := univ.filter fun p ↦ f p.1 p.2.1 p.2.2 ≠ 0
  refine ⟨L,?_,?_⟩
  · have count : L.card = ∑ i, ∑ j, (nz (f i j)).card := by
      calc
        _ = ∑ p : Fin b × Fin 5 × Fin (keys A).card,
            if f p.1 p.2.1 p.2.2 ≠ 0 then 1 else 0 := by
          rw [sum_boole,Nat.cast_id]
        _ = _ := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [sum_boole,Nat.cast_id]
          rfl
    rw [count]
    calc
      _ ≤ ∑ _i : Fin b, ∑ _j : Fin 5, 2 :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sparse i j
      _ = 10 * b := by simp [Nat.mul_comm]
  · have coeff (i j) : coefficients L i j = f i j := by
      funext t
      simp only [coefficients,of_apply,L,mem_filter,mem_univ,true_and]
      exact (by decide : ∀ x : ZMod 2, (if x ≠ 0 then 1 else 0) = x) _
    ext i k
    have rows : (coefficients L i * basis A) = (fun j ↦ f i j ᵥ* basis A) := by
      funext j
      rw [← coeff i j]
      rfl
    change majority (coefficients L i * basis A) k = B i k
    rw [rows,output i]

end GroupOptimization.DeltaModularIP.Shared.Envelope

/-! # Choosing any successful child of a search -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Nearby.Node

variable {Ω : Type} {src : Ω → Value} {l : Ω → ℕ}
    {v : ∀ i, Fin (l i) → Value}

theorem collect {P : Ω → Value → Prop} {R : ∀ i, Fin (l i) → Prop}
    (unit : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ .vec (l i) (v i)))
    (ok : ∀ i j, (¬ R i j ∧ v i j = noResult) ∨
      ∃ z, P i (withResult z) ∧ v i j = withResult z)
    (empty : ∀ i, (∀ j, ¬ R i j) → P i noResult) :
    Procedure src P := by
  have shape (i) (j) : ∃ b z, v i j = .pair (.bit b) z ∧
      (b = true → P i (v i j)) ∧ (b = false → ¬ R i j) := by
    rcases ok i j with ⟨no,eq⟩ | ⟨z,hz,eq⟩
    · exact ⟨false,_,eq,fun h ↦ by contradiction,fun _ ↦ no⟩
    exact ⟨true,z,eq,fun _ ↦ eq.symm ▸ hz,fun h ↦ by contradiction⟩
  choose b z eq yes no using shape
  have marked : Binary src (fun i ↦ pack (b i) (z i)) :=
    data.congr fun i ↦ congrArg (Value.vec _) (funext (eq i))
  let C := fun i ↦ ∃ j, b i j = true
  have test : Binary src (fun i ↦ .bit (decide (C i))) :=
    Binary.map unit marked fun _ h ↦ anyCode h
  refine Procedure.branch test ?_ ?_
  · have hx (i : {i // C i}) : ∃ j, b i.val j = true := i.property
    have chosen : Binary (fun i : {i // C i} ↦ src i.val)
        (fun i ↦ v i.val (pick (hx i))) :=
      Binary.map (unit.pull Subtype.val) (marked.pull Subtype.val)
        fun _ h ↦ (pickCode h hx).congr fun i ↦ (eq i.val _).symm
    exact chosen.result fun i ↦ yes i.val _ (pick_spec (hx i))
  have miss : Binary src (fun _ ↦ noResult) :=
    Binary.map unit unit fun F _ ↦ (Run.no F).both (Run.no F)
  exact (miss.pull Subtype.val).result fun i ↦ empty i.val fun j ↦ no i.val j
    (Bool.eq_false_iff.mpr (fun he ↦ i.property ⟨j,he⟩))

end GroupOptimization.DeltaModularIP.Shared.Envelope

end

/-! # Computing the list of candidate extensions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

theorem enumerate :
    ∀ (b : ℕ) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
      ∃ (l : Ω → ℕ) (F : ∀ i, Fin (l i) → Matrix (Fin b) (Fin (n i)) (ZMod 2)),
        SP E (fun i ↦ .vec (l i) fun j ↦ matrix (F i j)) ∧
        ∀ i (B : Matrix (Fin b) (Fin (n i)) (ZMod 2)), (∀ t, guess (A i) (B t)) → ∃ j, F i j = B := enumerate_of encodable

theorem listCode :
    ∀ (b : ℕ) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
      {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)},
      SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
      ∃ (l : Ω → ℕ) (F : ∀ i, Fin (l i) → Matrix (Fin (r i+b)) (Fin (n i)) (ZMod 2)),
        SP E (fun i ↦ .vec (l i) fun j ↦ matrix (F i j)) ∧
        (∀ i j, space (A i) ≤ space (F i j) ∧ Binary.codimSum (space (A i)) (space (F i j)) ≤ b) ∧
        ∀ i, RecoverGraph.near (space (A i)) b →
          ∃ j, contains (space (F i j)) (b + 12 * 2^b) := by
  intro b Ω E r n A width data
  obtain ⟨l,F,code,covers⟩ := enumerate b width data
  refine ⟨l,fun i j ↦ enlarge (A i) (F i j),?_,fun _ _ ↦ enlarge_bound _ _,?_⟩
  · refine code.len.vec fun _ pull j ↦ ?_
    have child := (code.pull pull).get (i := fun u ↦ u.2) j
    exact Run.concat (U := fun u : Machine.Steps l ↦ Fin (n u.1) → ZMod 2) (encode := fun _ ↦ BinaryCode.vector)
      (x := fun i ↦ (A i.1).row) (y := fun i ↦ (F i.1 i.2).row) (data.pull pull) child
  intro i hi
  obtain ⟨B,guess,ok⟩ := extension (A i) hi
  obtain ⟨j,hj⟩ := covers i B guess
  exact ⟨j,by simpa only [hj] using ok⟩

end GroupOptimization.DeltaModularIP.Shared.Envelope

end
