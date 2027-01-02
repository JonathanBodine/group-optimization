import GroupOptimization.DeltaModularIP.Shared.Pair.CellOrder
import GroupOptimization.DeltaModularIP.Shared.Relations.GroupNested
import GroupOptimization.TU.NetworkMatrices

/-! # Regularity of binary edge kernels

Orient each edge, adding one root for singleton supports and a root loop
for the zero column. Deleting the root row gives a totally unimodular
lift of the equations, so their binary kernel is regular by duality.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Binary Matrix Function Polyhedra
open scoped Classical

private theorem realize {V : Type} [Fintype V] {n : ℕ} (e : Fin n ≃ V)
    (x : V → ZMod 2) (h : Nat.card (support x) ≤ 2) :
    ∃ a b : Fin (n+1), ∀ j : Fin n,
      (((if b = j.succ then 1 else 0) - (if a = j.succ then 1 else 0) : ℤ) : ZMod 2) =
        x (e j) := by
  rw [Nat.card_coe_set_eq] at h
  have read (j) : x j = if j ∈ support x then 1 else 0 := by
    have binary : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
    by_cases hz : x j = 0
    · simp [support,hz]
    simp [support,binary _ hz]
  have one : (-1 : ZMod 2) = 1 := by decide
  interval_cases hcard : (support x).ncard
  · refine ⟨0,0,fun j ↦ ?_⟩
    rw [read, ((Set.ncard_eq_zero).mp hcard)]
    simp
  · obtain ⟨u,hu⟩ := Set.ncard_eq_one.mp hcard
    refine ⟨0,(e.symm u).succ,fun j ↦ ?_⟩
    rw [read,hu]
    simp [Ne.symm (Fin.succ_ne_zero j),Equiv.symm_apply_eq]
    rw [show u = e j ↔ e j = u from eq_comm]
  obtain ⟨u,v,ne,hu⟩ := Set.ncard_eq_two.mp hcard
  refine ⟨(e.symm v).succ,(e.symm u).succ,fun j ↦ ?_⟩
  rw [read,hu]
  by_cases a : u = e j
  · have b : v ≠ e j := by rw [← a]; exact ne.symm
    simp [Equiv.symm_apply_eq,a,b]
  by_cases b : v = e j
  · simp [Equiv.symm_apply_eq,a,b,one]
  simp [Equiv.symm_apply_eq,a,b,Ne.symm a,Ne.symm b]

theorem graphicKernel :
    open Finset Module in
    ∀ {ι V : Type} [Fintype ι] [Fintype V]
      (M : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
      EdgeMap M → Regular (LinearMap.ker M) := by
  intro ι V _ _ M edge
  let e := (Fintype.equivFin V).symm
  let t := Fintype.equivFin ι
  choose a b arc using fun i ↦ realize e _ (edge i)
  let G : Digraph (Fintype.card V + 1) (Fintype.card ι) := ⟨a ∘ t.symm,b ∘ t.symm⟩
  let T := G.incidence.submatrix Fin.succ t
  have eq : T.map (Int.castRingHom (ZMod 2)) = (LinearMap.toMatrix' M).submatrix e id := by
    ext j i
    simp only [T,G,Digraph.incidence,map_apply,Int.coe_castRingHom,submatrix_apply,
      Function.comp_apply,Equiv.symm_apply_apply,id_eq,LinearMap.toMatrix'_apply]
    exact arc i j
  have ker : LinearMap.ker M = dual (rowSpace T) := by
    ext x
    rw [LinearMap.mem_ker, Triangular.cycle_iff,eq]
    change M x = 0 ↔ ((LinearMap.toMatrix' M *ᵥ x) ∘ e) = 0
    rw [LinearMap.toMatrix'_mulVec]
    exact ⟨fun h ↦ by rw [h]; rfl,fun h ↦ funext fun i ↦
      by simpa using congrFun h (e.symm i)⟩
  rw [ker]
  exact Regular.dual ⟨_,T,(incidence_tu G).submatrix _ _,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Pair

/-! # Combining the public readings and one private bit per cell

Each column contributes to only its own cell. The private bits enforce
the independent domains, on which summing the public outputs recovers
the prescribed public equation.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Binary Function Finset
open scoped Classical

namespace CellGraph

variable {ι V C : Type} [Fintype C]

theorem splitCells (tag : ι → C) (x : ι → ZMod 2) :
    ∑ c, (tag ⁻¹' {c}).indicator x = x := by
  funext i
  simp only [Finset.sum_apply]
  rw [sum_eq_single_of_mem (tag i) (mem_univ _) (fun c _ ne ↦
    Set.indicator_of_notMem (show i ∉ tag ⁻¹' {c} from Ne.symm ne) x)]
  exact Set.indicator_of_mem rfl x

def combine (r : C → (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (g : C → (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) :
    (ι → ZMod 2) →ₗ[ZMod 2] (V ⊕ C → ZMod 2) where
  toFun x := Sum.elim (∑ c, g c x) (fun c ↦ r c x)
  map_add' x y := by
    funext j
    cases j <;> simp [map_add,sum_add_distrib]
  map_smul' a x := by
    funext j
    cases j <;> simp [map_smul,Finset.mul_sum]

variable (r : C → (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (g : C → (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2))

theorem combine_zero (x : ι → ZMod 2) :
    combine r g x = 0 ↔ (∀ c, r c x = 0) ∧ ∑ c, g c x = 0 := by
  constructor
  · intro h
    exact ⟨fun c ↦ congrFun h (.inr c),funext fun v ↦ congrFun h (.inl v)⟩
  rintro ⟨hr,hg⟩
  funext j
  cases j with
  | inl v => exact congrFun hg v
  | inr c => exact hr c

theorem combine_card [Fintype V] (c : C) (x : ι → ZMod 2)
    (off : ∀ d, d ≠ c → r d x = 0 ∧ g d x = 0) :
    Nat.card (support (combine r g x)) ≤
      Nat.card (support (g c x)) + (if r c x = 0 then 0 else 1) := by
  let W : Set (V ⊕ C) := if r c x = 0 then ∅ else {Sum.inr c}
  have hw : W.ncard = (if r c x = 0 then 0 else 1) := by
    by_cases hz : r c x = 0 <;> simp [W,hz]
  have sub : support (combine r g x) ⊆ Sum.inl '' support (g c x) ∪ W := by
    rintro (v|d) hv
    · have eq : ∑ d, g d x = g c x :=
        sum_eq_single_of_mem c (mem_univ _) (fun d _ ne ↦ (off d ne).2)
      refine .inl ⟨v,?_,rfl⟩
      change (∑ d, g d x) v ≠ 0 at hv
      rwa [eq] at hv
    right
    change r d x ≠ 0 at hv
    by_cases he : d = c
    · subst d
      simp [W,hv]
    exact (hv (off d he).1).elim
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,← hw]
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_right (Set.ncard_image_le) _))

end CellGraph

open CellGraph

theorem cellGraph_of_local : (
    open Matrix Module in
    ∀ {ι V : Type} [Fintype ι] [Fintype V] (A : Submodule (ZMod 2) (ι → ZMod 2))
      (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)) (W : Set V),
      Fintype.card ι ≤ 3 → Fintype.card ι ≤ finrank (ZMod 2) A + 1 →
      Nat.card W ≤ 3 → (∀ x ∈ A, ∑ v, f x v = 0) → (∀ x ∈ A, support (f x) ⊆ W) →
      ∃ (r : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2))
        (g : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
        A = LinearMap.ker r ∧ (∀ x ∈ A, g x = f x) ∧
        ∀ i : ι, Nat.card (support (g (Pi.single i 1))) +
          (if r (Pi.single i 1) = 0 then 0 else 1) ≤ 2) → (
    open Matrix Module in
    ∀ {ι : Type} [Fintype ι] (J : Submodule (ZMod 2) (ι → ZMod 2)),
      SmallCells J 3 → InternalFour J → 6 ≤ Fintype.card ι →
      ∃ (V : Type) (_ : Fintype V) (M : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
        EdgeMap M ∧ J = LinearMap.ker M) := by
  rintro localEdges ι _ J ⟨C,V,_,_,tag,A,f,rfl,cells,size⟩ h big
  choose r g domain read off edge using fun c ↦ onCell localEdges cells h big c (size c)
  refine ⟨V ⊕ C,inferInstance,combine r g,fun i ↦ ?_,?_⟩
  · apply (combine_card r g (tag i) (Pi.single i 1) ?_).trans (edge _ i rfl)
    exact fun d ne ↦ off d i (Ne.symm ne)
  ext x
  rw [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,combine_zero]
  have eq (hx : x ∈ A) : ∑ c, g c x = f x := by
    simp_rw [fun c ↦ read c x hx]
    rw [← map_sum,splitCells]
  constructor
  · rintro ⟨hx,hf⟩
    exact ⟨fun c ↦ (domain c x).mpr (cells.1 {c} x hx),(eq hx).trans hf⟩
  rintro ⟨hr,hg⟩
  have hx : x ∈ A := by
    rw [← splitCells tag x]
    exact A.sum_mem fun c _ ↦ (domain c x).mp (hr c)
  exact ⟨hx,(eq hx).symm.trans hg⟩

end GroupOptimization.DeltaModularIP.Shared.Pair

end

/-! # An internally four-connected minor of a small-cell kernel -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Finset Matrix Module Binary Function
open scoped Classical

theorem cellGraph :
    ∀ {ι : Type} [Fintype ι] (J : Submodule (ZMod 2) (ι → ZMod 2)),
      SmallCells J 3 → InternalFour J → 6 ≤ Fintype.card ι →
      ∃ (V : Type) (_ : Fintype V) (M : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
        EdgeMap M ∧ J = LinearMap.ker M := cellGraph_of_local localEdges

/-- With the comparison in the dual polarity, this is the last small-cell
step of the proof of the large-clique case. -/
theorem cellBound :
    ∀ {ι : Type} [Fintype ι] (J : Submodule (ZMod 2) (ι → ZMod 2)) (d : ℕ),
      SmallCells J d → InternalFour J → regularDistance J ≤ d + 3 := by
  intro ι _ J d h hi
  have h₀ := regularDistance_le_finrank J
  have h₁ := regularDistance_le_corank J
  by_cases hι : 6 ≤ Fintype.card ι
  · by_cases ht : SmallCells J 3
    · obtain ⟨V,i,M,he,rfl⟩ := cellGraph J ht hi hι
      rw [(graphicKernel M he).zero]
      exact Nat.zero_le _
    obtain ⟨C,V,j,k,tag,A,f,rfl,hc,hd⟩ := h
    have hbad : ¬ (∀ c, Nat.card ↥(tag ⁻¹' {c}) ≤ 3) :=
      fun hh ↦ ht ⟨C,V,j,k,tag,A,f,rfl,hc,hh⟩
    obtain ⟨c,hc'⟩ := not_forall.mp hbad
    let X := tag ⁻¹' {c}
    have hsmall : Nat.card ↥(Xᶜ : Set ι) ≤ 3 := by
      by_contra! hh
      have := (hi.2 X).2 (by unfold X; omega) hh
      have ho : cutOrder (A ⊓ LinearMap.ker f) X ≤ 2 := hc.cutOrder_le c
      omega
    have he : Nat.card X + Nat.card ↥(Xᶜ : Set ι) = Fintype.card ι := by
      rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_add_ncard_compl]
      simp
    have : Nat.card X ≤ d := hd c
    omega
  omega

/-- The bound now holds simultaneously for all internally four-connected
minors, including the original space if it qualifies. -/
theorem SmallCells.internalTest {ι : Type} [Fintype ι]
    {J : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℕ} (h : SmallCells J d) :
    Flag.InternalTest J (d + 3) :=
  fun Y hm hi ↦ cellBound Y d (cellMinor J Y d h hm) hi

end GroupOptimization.DeltaModularIP.Shared.Pair

end

/-! # The direct sum of domains supported on complementary shores -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pair.Presentation

open Function Relations
open scoped Classical

variable {E : Type} {S : Set E} {A B : Space E} {x y : Bits E}

def mask (S : Set E) : Bits E →ₗ[ZMod 2] Bits E where
  toFun z := S.indicator z
  map_add' x y := by funext i; by_cases hi : i ∈ S <;> simp [hi]
  map_smul' c x := by funext i; by_cases hi : i ∈ S <;> simp [hi]

theorem split (sx : support x ⊆ S) (sy : support y ⊆ Sᶜ) :
    mask S (x+y) = x ∧ mask Sᶜ (x+y) = y := by
  have inside (i) (hi : i ∈ S) : y i = 0 := by_contra fun h ↦ sy h hi
  have outside (i) (hi : i ∉ S) : x i = 0 := by_contra fun h ↦ hi (sx h)
  constructor <;> funext i <;> by_cases hi : i ∈ S
  · simp [mask,hi,inside _ hi]
  · simp [mask,hi,outside _ hi]
  · simp [mask,hi,inside _ hi]
  · simp [mask,hi,outside _ hi]

theorem independent (sa : Supported A S) (sb : Supported B Sᶜ) :
    Clique.Independent (A ⊔ B) (shore S) := by
  intro T z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  have read : (shore S ⁻¹' T).indicator (x+y) =
      (if true ∈ T then x else 0) + (if false ∈ T then y else 0) := by
    funext i
    by_cases hi : i ∈ S
    · have off : y i = 0 := by_contra fun h ↦ sb y hy h hi
      by_cases h : true ∈ T <;> simp [Set.indicator,shore,hi,off,h,ite_apply]
    have off : x i = 0 := by_contra fun h ↦ hi (sa x hx h)
    by_cases h : false ∈ T <;> simp [Set.indicator,shore,hi,off,h,ite_apply]
  rw [read]
  apply Submodule.add_mem
  · split
    · exact Submodule.mem_sup_left hx
    exact Submodule.zero_mem _
  split
  · exact Submodule.mem_sup_right hy
  exact Submodule.zero_mem _

theorem elementary (sa : Supported A S) (sb : Supported B Sᶜ)
    {z : Bits E} (hz : Elementary (A ⊔ B) z) :
    Elementary A z ∨ Elementary B z := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz.1
  by_cases zero : x = 0
  · rw [zero,zero_add] at hz ⊢
    exact .inr ⟨hy,hz.2.1,fun u hu ↦ hz.2.2 u (Submodule.mem_sup_right hu)⟩
  have read := split (sa x hx) (sb y hy)
  have sub : support x ⊆ support (x+y) := by
    intro i hi
    have eq : x i + y i = x i := (Set.indicator_of_mem (sa x hx hi) (x+y)).symm.trans
      (congrFun read.1 i)
    exact fun h ↦ hi (eq.symm.trans h)
  have full := hz.2.2 x (Submodule.mem_sup_left hx) zero sub
  have eq : x+y = x := bits_equal (Set.Subset.antisymm full sub)
  rw [eq] at hz ⊢
  exact .inl ⟨hx,zero,fun u hu ↦ hz.2.2 u (Submodule.mem_sup_left hu)⟩

end GroupOptimization.DeltaModularIP.Shared.Pair.Presentation

end
