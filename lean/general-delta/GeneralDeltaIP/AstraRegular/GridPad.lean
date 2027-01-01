import GeneralDeltaIP.AstraRegular.GridMax
import GeneralDeltaIP.GridRead.Results

/-! # Keeping labels under free extension and contraction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked sides readMinor mem_pinRead)

variable {𝕜 : Type} [Field 𝕜]

section

def OmitBoth {E : Type} [Fintype E] (n : ℕ) (U : Submodule 𝕜 (E → 𝕜)) : Prop :=
  ¬ ScaledMinor U (gradient 𝕜 n) ∧ ¬ ScaledMinor (dual U) (gradient 𝕜 n)

def DualGrid (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n : ℕ, ScaledMinor (dual (gradient 𝕜 (n+1))) (gradient 𝕜 n)

def BothPolarities (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Submodule 𝕜 (E → 𝕜)),
    ¬ ScaledMinor U (gradient 𝕜 n) → OmitBoth (n+1) U

def LinkedBound (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ (n : ℕ) (g : ℕ → ℕ), 4 ≤ n → Monotone g → (∀ t, 0 < g t) → ∃ b : ℕ,
    ∀ {E : Type} [Fintype E] (U : Submodule 𝕜 (E → 𝕜)) (T : Set E),
      OmitBoth n U → Controlled U g → FullyLinked U T → Nat.card T ≤ b

end

section

variable {E F : Type} [Fintype E] [Fintype F]
variable {n : ℕ} {U : Submodule 𝕜 (E → 𝕜)}
    {V : Submodule 𝕜 (F → 𝕜)}

theorem OmitBoth.dual (h : OmitBoth n U) : OmitBoth n (Binary.dual U) :=
  ⟨h.2,by rw [dual_dual]; exact h.1⟩

theorem OmitBoth.hasMinor (h : OmitBoth n U) (m : HasMinor U V) : OmitBoth n V :=
  ⟨fun g ↦ h.1 (g.pre m),fun g ↦ h.2 (g.pre m.dual)⟩

theorem OmitBoth.minor (h : OmitBoth n U) (m : Minor U V) : OmitBoth n V :=
  h.hasMinor m.has

end

section

variable {E : Type} [Fintype E]

/-- A deletion makes the removed positions free coordinates. The projection
off these labels is unchanged, and the operation is dual to pinning. -/
def free (U : Space 𝕜 E) (D : Set E) := dual (center (dual U) D)

def GridLive (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ n : ℕ, ∀ e : Edge n, (∃ x ∈ gradient 𝕜 n, x e ≠ 0) ∧ (∃ y ∈ dual (gradient 𝕜 n), y e ≠ 0)

def PaddedExclusion (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space 𝕜 E) (D : Set E), OmitBoth n U →
    OmitBoth n (center U D) ∧ OmitBoth n (free U D)

def FreeRank (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (D S : Set E),
    rk (free U D) S = rk U (S \ D) + (S ∩ D).ncard

def LinkLoss (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T D : Set E) (k : ℕ),
    Connects U S T k →
      Connects (center U D) S T (k - D.ncard) ∧ Connects (free U D) S T (k - D.ncard)

def Outward (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T D : Set E) (k : ℕ),
    Connects (free U D) S T k → Connects U S T k

end

section

private theorem adjacent {n : ℕ} (i : Fin n) (j : Fin (n+1)) :
    ∃ k : Fin n, j = k.castSucc ∨ j = k.succ := by
  cases j using Fin.cases with
  | zero => exact ⟨⟨0,Nat.zero_lt_of_lt i.isLt⟩,.inl rfl⟩
  | succ k => exact ⟨k,.inr rfl⟩

private theorem incident_face {n : ℕ} (e : Edge n) : ∃ i j, e ∈ sides (n := n) i j := by
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · obtain ⟨k,hk⟩ := adjacent i j
    exact ⟨i,k,by rcases hk with rfl|rfl <;> simp [sides]⟩
  obtain ⟨k,hk⟩ := adjacent j i
  exact ⟨k,j,by rcases hk with rfl|rfl <;> simp [sides]⟩

theorem gridLive : GridLive 𝕜 := by
  intro n e
  have diff (k : Fin n) : k.succ ≠ k.castSucc :=
    ne_of_gt (show k.castSucc < k.succ from Nat.lt_succ_self k.val)
  constructor
  · rcases e with ⟨i,j⟩|⟨i,j⟩
    · exact ⟨_,⟨Pi.single (i.castSucc,j) 1,rfl⟩,by
        simp [difference,diff]⟩
    exact ⟨_,⟨Pi.single (i,j.castSucc) 1,rfl⟩,by
      simp [difference,diff]⟩
  obtain ⟨i,j,side⟩ := incident_face e
  let y : Edge n → 𝕜 := Pi.single (.inl (i,j.castSucc)) 1 -
    Pi.single (.inl (i,j.succ)) 1 - Pi.single (.inr (i.castSucc,j)) 1 +
    Pi.single (.inr (i.succ,j)) 1
  refine ⟨y,mem_dual.mpr ?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    simp only [y,dotProduct_add,dotProduct_sub,dotProduct_single,mul_one]
    simp [difference]
    abel
  rcases side with rfl|rfl|rfl|rfl <;> simp [y,diff,(diff i).symm,(diff j).symm]

variable {E I : Type} {U : Space 𝕜 E} {V : Space 𝕜 I} {D : Set E}

theorem unpin_minor (live : ∀ i, ∃ x ∈ V, x i ≠ 0) (m : HasMinor (center U D) V) :
    HasMinor U V := by
  obtain ⟨P,f,inj,off,eq⟩ := (readMinor _ _).mp m
  have avoid (i : I) : f i ∉ D := by
    obtain ⟨x,hx,nz⟩ := live i
    rw [← eq] at hx
    obtain ⟨y,hy,_,rfl⟩ := mem_pinRead.mp hx
    exact fun hit ↦ nz (congrFun (LinearMap.mem_ker.mp hy.2) ⟨_,hit⟩)
  refine (readMinor _ _).mpr ⟨D ∪ P,f,inj,fun i h ↦ h.elim (avoid i) (off i),?_⟩
  rw [← eq]
  ext x
  rw [mem_pinRead,mem_pinRead]
  constructor
  · rintro ⟨y,hy,pin,rfl⟩
    exact ⟨y,⟨hy,LinearMap.mem_ker.mpr (funext fun i ↦ pin i (.inl i.property))⟩,
      fun i hi ↦ pin i (.inr hi),rfl⟩
  rintro ⟨y,hy,pin,rfl⟩
  exact ⟨y,hy.1,fun i hi ↦ hi.elim (fun h ↦
    congrFun (LinearMap.mem_ker.mp hy.2) ⟨i,h⟩) (pin i),rfl⟩

theorem unpin_scaled (live : ∀ i, ∃ x ∈ V, x i ≠ 0) (m : ScaledMinor (center U D) V) :
    ScaledMinor U V := by
  obtain ⟨a,m⟩ := m
  refine ⟨a,unpin_minor ?_ m⟩
  intro i
  obtain ⟨x,hx,nz⟩ := live i
  exact ⟨_,⟨x,hx,rfl⟩,mul_ne_zero (a i).ne_zero nz⟩

private theorem omit_center [Fintype E] {n : ℕ} (excluded : OmitBoth n U) (D : Set E) :
    OmitBoth n (center U D) := by
  refine ⟨fun m ↦ excluded.1 (unpin_scaled (fun e ↦ (gridLive n e).1) m),?_⟩
  intro m
  have d := m.dual
  rw [dual_dual] at d
  have lift := (unpin_scaled (fun e ↦ (gridLive n e).2) d).dual
  rw [dual_dual] at lift
  exact excluded.2 lift

theorem paddedExclusion : PaddedExclusion 𝕜 := by
  intro E _ n U D excluded
  exact ⟨omit_center excluded D,(omit_center excluded.dual D).dual⟩

end

section

namespace Padded

variable {E : Type} [Fintype E]

theorem dual_rank (U : Space 𝕜 E) (S : Set E) :
    rk (dual U) S + finrank 𝕜 U = S.ncard + rk U Sᶜ := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact finrank_project_dual_add_finrank U S

theorem dimension (U : Space 𝕜 E) (D : Set E) :
    rk U D + finrank 𝕜 (center U D) = finrank 𝕜 U :=
  finrank_map_add_finrank_inf_ker U (restrictCoords 𝕜 D)

theorem loss (U : Space 𝕜 E) (D S : Set E) :
    cutOrder U S ≤ cutOrder (center U D) S + D.ncard := by
  have cut (V : Space 𝕜 E) : cutOrder V S + finrank 𝕜 V = rk V S + rk V Sᶜ :=
    cutOrder_add_finrank V S
  have l := Linking.mono U (show S ⊆ S ∪ D from Set.subset_union_left)
  have r := Linking.mono U (show Sᶜ ⊆ Sᶜ ∪ D from Set.subset_union_left)
  rw [← Outside.pin_rank] at l r
  have dim := dimension U D
  have size := Capacity.card U D
  rw [← @Nat.add_le_add_iff_right _ _ (finrank 𝕜 U),cut U,← dim,
    add_comm (rk U D),← add_assoc,add_right_comm (cutOrder (center U D) S),
    cut (center U D)]
  omega

end Padded

theorem freeRank : FreeRank 𝕜 := by
  intro E _ U D S
  have read := Padded.dual_rank (center (dual U) D) S
  have dim := Padded.dimension (dual U) D
  have pin := Outside.pin_rank (dual U) D Sᶜ
  have eq : (S \ D)ᶜ = Sᶜ ∪ D := by ext; simp; tauto
  have dualRank := Padded.dual_rank (dual U) (S \ D)
  rw [dual_dual,eq] at dualRank
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard S D
  have total := congrArg (fun r ↦ r + rk (dual U) D) read
  rw [add_assoc,add_assoc,add_comm _ (rk (dual U) D),dim,pin] at total
  unfold free
  omega

theorem linkLoss : LinkLoss 𝕜 := by
  intro E _ U S T D k h
  constructor
  · intro A sub dis
    exact Nat.sub_le_iff_le_add.mpr ((h A sub dis).trans (Padded.loss U D A))
  intro A sub dis
  have bound := Padded.loss (dual U) D A
  rw [cutOrder_dual] at bound
  rw [free,cutOrder_dual]
  exact Nat.sub_le_iff_le_add.mpr ((h A sub dis).trans bound)

theorem outward : Outward 𝕜 := by
  intro E _ U S T D k h A sub dis
  have bound := h A sub dis
  rw [free,cutOrder_dual] at bound
  exact (bound.trans (Capacity.cut_pin (dual U) D A)).trans_eq (cutOrder_dual U A)

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T J H : Set E}

namespace Capacity

theorem sub_ind (hj : rk U J = J.ncard) (sub : H ⊆ J) : rk U H = H.ncard := by
  have h := subadd U H (J \ H)
  rw [Set.union_sdiff_cancel sub] at h
  have a := card U H
  have b := card U (J \ H)
  have c := Set.ncard_inter_add_ncard_sdiff_eq_ncard J H
  rw [Set.inter_eq_right.mpr sub] at c
  omega

theorem sub_skew (hj : rk U J = J.ncard) (add : rk U (S ∪ J) = rk U S + J.ncard)
    (sub : H ⊆ J) : rk U (S ∪ H) = rk U S + H.ncard := by
  have hi := sub_ind hj sub
  have le := mono_left U S sub
  unfold overlap at le
  rw [Set.union_comm H S, Set.union_comm J S] at le
  have := subadd U S H
  omega

end Capacity

theorem LinkingSet.subset (h : LinkingSet U S T J) (sub : H ⊆ J) : LinkingSet U S T H :=
  ⟨h.off.mono_right sub, Capacity.sub_ind h.ind sub,
    Capacity.sub_skew h.ind h.left sub, Capacity.sub_skew h.ind h.right sub⟩

theorem LinkingSet.formula (h : LinkingSet U S T H) :
    capacity U S T H = overlap U S T + nullity (center U (S ∪ T)) H := by
  have a := Outside.pin_rank U H S
  have b := Outside.pin_rank U H T
  have c := Outside.pin_rank U H (S ∪ T)
  have d := Outside.pin_rank U (S ∪ T) H
  rw [Set.union_comm H] at d
  have := Capacity.subadd U S T
  have := Capacity.card (center U (S ∪ T)) H
  have := h.ind
  have := h.left
  have := h.right
  unfold capacity overlap nullity
  omega

theorem linkCapacity : LinkCapacity 𝕜 := by
  intro E _ U S T J _ h H sub
  have small := h.subset sub
  exact ⟨small,small.formula,connects_capacity U S T H⟩

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
