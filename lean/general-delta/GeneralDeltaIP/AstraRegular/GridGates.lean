import GeneralDeltaIP.AstraRegular.GridThinning

/-! # Local equations of normalized circuit readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E T : Type} [Fintype E] [Fintype T]

def Mode (common : Bool) (y : Bits 𝕜 T) : Prop :=
  if common then ∀ i j, y i = y j else ∑ i, y i = 0

def Allows (C K : Set E) (x : Bits 𝕜 E) : Prop :=
  response x C = 0 ∧ ∀ i ∈ C \ K, x i = 0

structure Gate (C K : Set E) (N : T → Bits 𝕜 E) (p : T → E) (common : Bool) : Prop where
  inside : K ⊆ C
  spot : ∀ i, p i ∈ K
  eval : ∀ i, ∃ z : 𝕜ˣ, ∀ x : Bits 𝕜 E, Allows C K x → response (x * N i) C = ↑z * x (p i)
  mode : ∀ x : Bits 𝕜 E, Allows C K x → Mode common (x ∘ p)
  realize : ∀ y, Mode common y → ∃ x : Bits 𝕜 E, Allows C K x ∧ ∀ i, x (p i) = y i

def LeftGate (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E T : Type} [Fintype E] [Fintype T] (C : Set E) (M : T → Bits 𝕜 E) (Q : Set T)
    (common : Bool) {k : ℕ} (d : Fin k → T), Uniform C M Q common →
    Injective d → (∀ i, d i ∈ Q) →
    ∃ (K : Set E) (p : Fin k → E), Gate C K (M ∘ d) p common

def RightGate (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (C : Set E) (S T : Bits 𝕜 E), splits C S → splits C T →
    ∃ K ⊆ C, ∃ x ∈ K, ∃ a b : 𝕜ˣ,
      (∀ w : Bits 𝕜 E, Allows C K w → response (w * S) C = ↑a * w x ∧
        response (w * T) C = ↑b * w x) ∧
      ∀ y : 𝕜, ∃ w, Allows C K w ∧ w x = y

def Patching (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] (U : Space 𝕜 E) (C K : I → Set E),
    Injective C → Direct U (Set.range C) → Normal U (Set.range C) → ∃ J : Set E,
    (∀ x ∈ center U J, ∀ i, Allows (C i) (K i) x) ∧
    (∀ data : I → Bits 𝕜 E, (∀ i, Allows (C i) (K i) (data i)) →
      ∃ x ∈ center U J, ∀ i, ∀ e ∈ C i, x e = data i e)

end

section

namespace Gates


variable {E : Type} [Fintype E] {C K S : Set E} {i j : E} {x : Bits 𝕜 E}

theorem restrict (sub : K ⊆ C) (zero : ∀ i ∈ C \ K, x i = 0) :
    response x C = response x K := by
  have h := Last.restrict x zero
  rwa [Set.inter_eq_right.mpr sub,eq_comm] at h

theorem read (hi : i ∈ C) (v : Bits 𝕜 E) (d : 𝕜) (ne : v i ≠ d)
    (only : ∀ j ∈ K, i ≠ j → v j = d) :
    ∃ z : 𝕜ˣ, ∀ x : Bits 𝕜 E, Allows C K x → response (x * v) C = ↑z * x i := by
  refine ⟨Units.mk0 _ (sub_ne_zero.mpr ne),fun x h ↦ ?_⟩
  have eq : response (x * v) C - response x C * d = (v i - d) * x i := by
    unfold response
    rw [sum_mul,← sum_sub_distrib,sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)]
    · rw [Pi.mul_apply]
      ring
    intro j hj diff
    rw [Pi.mul_apply]
    by_cases m : j ∈ K
    · rw [only j m diff.symm,sub_self]
    simp [h.2 j ⟨Set.mem_toFinset.mp hj,m⟩]
  rw [h.1,zero_mul,sub_zero] at eq
  exact eq

theorem pair_read (hi : i ∈ C) (v : Bits 𝕜 E) (ne : v i ≠ v j) :
    ∃ z : 𝕜ˣ, ∀ x : Bits 𝕜 E, Allows C {i,j} x → response (x * v) C = ↑z * x i := by
  refine read hi v (v j) ne ?_
  rintro k (rfl|h) diff
  · exact (diff rfl).elim
  exact congrArg v h


omit [Fintype E] in
theorem pair_inside (hi : i ∈ C) (hj : j ∈ C) : ({i,j} : Set E) ⊆ C :=
  Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)

theorem realize_pair (hi : i ∈ C) (hj : j ∈ C) (ne : i ≠ j) (b : 𝕜) :
    ∃ x : Bits 𝕜 E, Allows C {i,j} x ∧ x i = b := by
  let x := ({i,j} : Set E).indicator (fun k ↦ if k = i then b else -b)
  have off : ∀ k ∈ C \ {i,j}, x k = 0 := fun _ m ↦ Set.indicator_of_notMem m.2 _
  have xi : x i = b := by simp [x]
  have xj : x j = -b := by simp [x,ne.symm]
  refine ⟨x,⟨?_,off⟩,xi⟩
  rw [restrict (pair_inside hi hj) off]
  unfold response
  trans ∑ e ∈ ({i,j} : Finset E), x e
  · apply sum_congr _ (fun _ _ ↦ rfl)
    ext
    simp
  rw [sum_pair ne,xi,xj]
  exact add_neg_cancel _

end Gates

end

section

namespace Gates

variable {E : Type} [Fintype E] {C : Set E} {k : ℕ} {p : Fin k → E}

theorem sum_range (inj : Injective p) (x : Bits 𝕜 E) :
    response x (Set.range p) = ∑ i, x (p i) := by
  unfold response
  trans ∑ e ∈ univ.image p, x e
  · apply sum_congr _ (fun _ _ ↦ rfl)
    ext
    simp
  exact sum_image inj.injOn

theorem realize_range (sub : Set.range p ⊆ C) (inj : Injective p)
    (y : Bits 𝕜 (Fin k)) (zero : ∑ i, y i = 0) :
    ∃ x : Bits 𝕜 E, Allows C (Set.range p) x ∧ ∀ i, x (p i) = y i := by
  let x : Bits 𝕜 E := Function.extend p y 0
  have eq (i) : x (p i) = y i := inj.extend_apply _ _ _
  have off : ∀ e ∈ C \ Set.range p, x e = 0 := by
    intro e he
    exact Function.extend_apply' _ _ _ he.2
  refine ⟨x,⟨?_,off⟩,eq⟩
  rw [restrict sub off,sum_range inj]
  simp only [eq,zero]

theorem constant (y : Bits 𝕜 (Fin k)) (same : ∀ i j, y i = y j) :
    ∃ b, ∀ i, b = y i := by
  by_cases ne : Nonempty (Fin k)
  · exact ⟨y ne.some,same ne.some⟩
  exact ⟨0,fun i ↦ (ne ⟨i⟩).elim⟩

end Gates

theorem leftGate : LeftGate 𝕜 := by
  intro E T _ _ C M Q common k d uni inj mem
  cases common with
  | false =>
    have units : DistinctUnits C M Q := uni
    obtain ⟨p,into,unique,diff⟩ := units
    have sub : Set.range (p ∘ d) ⊆ C := Set.range_subset_iff.mpr fun i ↦ into (mem i)
    have one : Injective (p ∘ d) := fun i j eq ↦ inj (unique (mem i) (mem j) eq)
    refine ⟨_,p ∘ d,sub,fun i ↦ Set.mem_range_self i,?_,?_,?_⟩
    · intro i
      obtain ⟨b,hb,val⟩ := diff _ (mem i)
      apply Gates.read (into (mem i)) _ b hb
      rintro _ ⟨j,rfl⟩ ne
      exact val _ (mem j) (fun eq ↦ ne (congrArg p eq))
    · intro x allow
      change ∑ i, x ((p ∘ d) i) = 0
      rw [← Gates.sum_range one, ← Gates.restrict sub allow.2]
      exact allow.1
    exact fun y zero ↦ Gates.realize_range sub one y zero
  | true =>
    have pair : ConstantPair C M Q := uni
    obtain ⟨a,ha,b,hb,ne,diff⟩ := pair
    refine ⟨{a,b},fun _ ↦ a,Gates.pair_inside ha hb,fun _ ↦ Set.mem_insert _ _,?_,?_,?_⟩
    · exact fun i ↦ Gates.pair_read ha _ (diff _ (mem i))
    · exact fun _ _ _ _ ↦ rfl
    intro y same
    obtain ⟨v,eq⟩ := Gates.constant y same
    obtain ⟨x,allow,read⟩ := Gates.realize_pair ha hb ne v
    exact ⟨x,allow,fun i ↦ read.trans (eq i)⟩

theorem rightGate_of_twoMasks (h : TwoMasks 𝕜) : RightGate 𝕜 := by
  intro E _ C S T s t
  obtain ⟨a,ha,b,hb,ne,left,right⟩ := h C S T s t
  obtain ⟨k,l⟩ := Gates.pair_read ha S left
  obtain ⟨m,r⟩ := Gates.pair_read ha T right
  exact ⟨{a,b},Gates.pair_inside ha hb,a,Set.mem_insert _ _,k,m,
    fun x allow ↦ ⟨l x allow,r x allow⟩,Gates.realize_pair ha hb ne⟩

end

section

theorem rightGate : RightGate 𝕜 := rightGate_of_twoMasks twoMasks

end

section

variable {E I : Type} [Fintype E] {U : Space 𝕜 E}

/-- On a circuit the normalized sum constraint is sufficient. Prescribe all
positions but one independently and recover that last value by taking the sum. -/
theorem Circuit.realize {C : Set E} (c : Circuit U C) (norm : ∀ y ∈ U, response y C = 0) {x : Bits 𝕜 E} (even : response x C = 0) :
    restrictCoords 𝕜 C x ∈ project U C := by
  obtain ⟨e,he⟩ := c.nonempty
  have strict : C \ {e} ⊂ C := ⟨Set.sdiff_subset,fun sub ↦ (sub he).2 rfl⟩
  have full : project U (C \ {e}) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact c.minimal _ strict
  obtain ⟨y,hy,same⟩ := mem_project.mp
    (show restrictCoords 𝕜 (C \ {e}) x ∈ project U (C \ {e}) from full.ge Submodule.mem_top)
  have other (i : E) (hi : i ∈ C) (ne : i ≠ e) : y i = x i :=
    congrFun same ⟨i,hi,ne⟩
  have total : (∑ i ∈ C.toFinset, (y i - x i)) = 0 := by
    rw [sum_sub_distrib]
    change response y C - response x C = 0
    rw [norm y hy,even,sub_self]
  rw [sum_eq_single_of_mem e (Set.mem_toFinset.mpr he)
    (fun i hi ne ↦ sub_eq_zero.mpr (other i (Set.mem_toFinset.mp hi) ne))] at total
  refine mem_project.mpr ⟨y,hy,?_⟩
  funext i
  change y i.val = x i.val
  rcases eq_or_ne i.val e with eq|ne
  · rw [eq,sub_eq_zero.mp total]
  exact other i i.property ne

/-- Zero overlap lets each individual lift vanish on all other summands. -/
theorem Direct.patch [Fintype I] {C : I → Set E} (dir : Direct U (Set.range C))
    (normal : Normal U (Set.range C)) (inj : Injective C) (data : I → Bits 𝕜 E) (even : ∀ i, response (data i) (C i) = 0) :
    ∃ x ∈ U, ∀ i, ∀ e ∈ C i, x e = data i e := by
  let rest (i : I) := ⋃₀ (Set.range C \ {C i})
  have lift (i : I) : ∃ y ∈ center U (rest i),
      restrictCoords 𝕜 (C i) y = restrictCoords 𝕜 (C i) (data i) := by
    apply mem_project.mp
    rw [show project (center U (rest i)) (C i) = project U (C i) from
      project_center_of_overlap (dir.skew _ (Set.mem_range_self i))]
    exact (dir.circuit _ (Set.mem_range_self i)).realize (normal _ (Set.mem_range_self i)) (even i)
  choose y pin same using lift
  refine ⟨∑ i, y i,U.sum_mem fun i _ ↦ (pin i).1,?_⟩
  intro i e he
  rw [Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · exact congrFun (same i) ⟨e,he⟩
  intro j _ ne
  have mem : e ∈ rest j := ⟨C i,⟨Set.mem_range_self _,fun eq ↦ ne (inj eq).symm⟩,he⟩
  exact congrFun (LinearMap.mem_ker.mp (pin j).2) ⟨e,mem⟩

theorem patching : Patching 𝕜 := by
  intro I E _ _ U C K inj dir normal
  let J := ⋃ i, C i \ K i
  refine ⟨J,?_,?_⟩
  · intro x hx i
    refine ⟨normal _ (Set.mem_range_self i) x hx.1,fun e he ↦ ?_⟩
    exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨e,Set.mem_iUnion.mpr ⟨i,he⟩⟩
  intro data ok
  obtain ⟨x,hx,same⟩ := dir.patch normal inj data (fun i ↦ (ok i).1)
  refine ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,same⟩
  funext e
  obtain ⟨i,he⟩ := Set.mem_iUnion.mp e.property
  exact (same i e he.1).trans ((ok i).2 e he)

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
