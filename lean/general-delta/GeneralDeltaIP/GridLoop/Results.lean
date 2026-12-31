import GeneralDeltaChallenges.GridPadded
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.GridOpp.Dual

/-! # Grid exclusion with pinned or free labels

Each grid edge is detected both by a vertex potential and by a unit
square boundary. Thus a grid minor in either polarity cannot use a
pinned label as one of its retained coordinates.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Block Relations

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

theorem gridLive : GridLive := by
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
  let y : Edge n → ZMod 2 := Pi.single (.inl (i,j.castSucc)) 1 -
    Pi.single (.inl (i,j.succ)) 1 - Pi.single (.inr (i.castSucc,j)) 1 +
    Pi.single (.inr (i.succ,j)) 1
  refine ⟨y,mem_dual.mpr ?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    simp only [y,dotProduct_add,dotProduct_sub,dotProduct_single,mul_one]
    simp [difference]
    abel
  rcases side with rfl|rfl|rfl|rfl <;> simp [y,diff,(diff i).symm,(diff j).symm]

variable {E I : Type} {U : Space E} {V : Space I} {D : Set E}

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

private theorem omit_center [Fintype E] {n : ℕ} (excluded : OmitBoth n U) (D : Set E) :
    OmitBoth n (center U D) := by
  refine ⟨fun m ↦ excluded.1 (unpin_minor (fun e ↦ (gridLive n e).1) m),?_⟩
  intro m
  have d := m.dual
  rw [dual_dual] at d
  have lift := (unpin_minor (fun e ↦ (gridLive n e).2) d).dual
  rw [dual_dual] at lift
  exact excluded.2 lift

theorem paddedExclusion : PaddedExclusion := by
  intro E _ n U D excluded
  exact ⟨omit_center excluded D,(omit_center excluded.dual D).dual⟩

end GroupOptimization.GeneralDeltaIP.Grid
