import GeneralDeltaIP.Paper3.KpTighten

/-! # Removing the zero-score kernel by a bounded number of physical pins -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

variable {P : Set E} {d : ℕ}

/-- Pinning a coordinate chart of the physical kernel preserves all scores.
The extra pins specify a unique lift, even when the given lifts were not unique. -/
theorem gauge (pot : Potentials (center L P) B q)
    (small : finrank (ZMod 2) ↥(B ⊓ LinearMap.ker (marks E T)) ≤ d)
    (onto : ∀ v, ∃ x ∈ B, marks E T x = v) :
    ∃ (J : Set E) (C : Relations.Rel E T), J.ncard ≤ d ∧
      Potentials (center L (P ∪ J)) C q ∧
      (∀ x, x ∈ C ↔ x ∈ B ∧ ∀ i ∈ J, phys E T x i = 0) ∧
      (∀ v, ∃ x ∈ C, marks E T x = v) ∧
      ∀ x ∈ C, marks E T x = 0 → x = 0 := by
  let K := B ⊓ LinearMap.ker (marks E T)
  let D := K.map (phys E T)
  obtain ⟨J,_,ch,card⟩ := PairRepair.chartOn D Set.univ
    (fun w _ h ↦ funext fun i ↦ h i trivial)
  let C := B ⊓ (center (⊤ : Space E) J).comap (phys E T)
  have desc (x) : x ∈ C ↔ x ∈ B ∧ ∀ i ∈ J, phys E T x i = 0 := by
    change x ∈ B ∧ phys E T x ∈ center (⊤ : Space E) J ↔ _
    simp only [mem_center_iff,Submodule.mem_top,true_and]
  refine ⟨J,C,card.le.trans ((Submodule.finrank_map_le _ _).trans small),
    ⟨?_,(desc _).mpr ⟨pot.constant,fun _ _ ↦ rfl⟩,fun x hx ↦ pot.edges x hx.1⟩,
    desc,?_,?_⟩
  · ext x
    rw [mem_center_iff]
    constructor
    · rintro ⟨z,hz,rfl⟩
      have mem : phys E T z ∈ center L P := by rw [← pot.columns]; exact ⟨z,hz.1,rfl⟩
      exact ⟨mem.1,fun i hi ↦ hi.elim ((mem_center_iff ..).mp mem |>.2 i)
        (((desc _).mp hz).2 i)⟩
    rintro ⟨hx,van⟩
    have mem : x ∈ B.map (phys E T) := by
      rw [pot.columns]
      exact (mem_center_iff ..).mpr ⟨hx,fun i hi ↦ van i (.inl hi)⟩
    obtain ⟨z,hz,rfl⟩ := mem
    exact ⟨z,(desc _).mpr ⟨hz,fun i hi ↦ van i (.inr hi)⟩,rfl⟩
  · intro v
    obtain ⟨x,hx,rfl⟩ := onto v
    obtain ⟨_,⟨y,hy,rfl⟩,eq⟩ := ch.2 (phys E T x)
    refine ⟨x-y,(desc _).mpr ⟨B.sub_mem hx hy.1,fun i hi ↦ ?_⟩,?_⟩
    · rw [map_sub,Pi.sub_apply,eq i hi,sub_self]
    rw [map_sub,LinearMap.mem_ker.mp hy.2,sub_zero]
  intro x hx zero
  have van := ch.1 _ (show phys E T x ∈ D from ⟨x,⟨hx.1,LinearMap.mem_ker.mpr zero⟩,rfl⟩)
    ((desc _).mp hx).2
  funext i
  cases i with
  | inl e => exact congrFun van e
  | inr a => exact congrFun zero a

omit [Fintype T] in
theorem damage (A : Bits E →ₗ[ZMod 2] Bits T)
    (light : ∀ e, wt (A (Pi.single e 1)) ≤ 4) (J : Set E) :
    (⋃ e ∈ J, support (A (Pi.single e 1))).ncard ≤ 4 * J.ncard := by
  induction J, Set.toFinite J using Set.Finite.induction_on with
  | empty => simp
  | @insert e J he _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem he]
    exact (Set.ncard_union_le ..).trans ((Nat.add_le_add (light e) ih).trans
      (by rw [Nat.mul_add,mul_one,Nat.add_comm]))


/-- The prices read after pinning agree with the initial prices except on the
union of the supports of the pin columns. -/
theorem gauge_prices [DecidableEq T]
    (pot : Potentials (center L P) B q)
    (small : finrank (ZMod 2) ↥(B ⊓ LinearMap.ker (marks E T)) ≤ d)
    (A : Bits E →ₗ[ZMod 2] Bits T)
    (lift : ∀ v, ∃ x ∈ B, marks E T x = v ∧ ∀ h, h ⬝ᵥ phys E T x = A h ⬝ᵥ v)
    (light : ∀ e, wt (A (Pi.single e 1)) ≤ 4) :
    ∃ (J : Set E) (C : Relations.Rel E T) (p : Bits E →ₗ[ZMod 2] Bits T),
      Potentials (center L J) C q ∧ C.map (marks E T) = ⊤ ∧
      (∀ h, ∀ x ∈ C, h ⬝ᵥ phys E T x = p h ⬝ᵥ marks E T x) ∧
      ∀ h, wt (A h) ≤ wt (p h) + 4 * d := by
  obtain ⟨J,C,cost,shown,desc,onto,zero⟩ := gauge pot small fun v ↦ by
    obtain ⟨x,hx,e,_⟩ := lift v
    exact ⟨x,hx,e⟩
  choose z mem hit using fun i ↦ onto (Pi.single i 1)
  let p := traces fun i ↦ phys E T (z i)
  have val (h) : ∀ x ∈ C, h ⬝ᵥ phys E T x = p h ⬝ᵥ marks E T x := by
    refine unit_scores C _ z mem hit ((dotLeft h).comp (phys E T)) ?_
    intro x hx eq
    rw [zero _ hx eq,map_zero]
  refine ⟨P ∪ J,C,p,shown,eq_top_iff.mpr (fun v _ ↦ onto v),val,?_⟩
  intro h
  let D := ⋃ e ∈ J, support (A (Pi.single e 1))
  have sub : support (A h) ⊆ support (p h) ∪ D := by
    intro i hi
    by_cases bad : i ∈ D
    · exact .inr bad
    obtain ⟨x,hx,eq,pr⟩ := lift (Pi.single i 1)
    have hx' : x ∈ C := by
      apply (desc _).mpr
      refine ⟨hx,fun e he ↦ ?_⟩
      have van : A (Pi.single e 1) i = 0 :=
        by_contra fun ne ↦ bad (Set.mem_iUnion₂.mpr ⟨e,he,ne⟩)
      have a := pr (Pi.single e 1)
      rwa [single_dotProduct,one_mul,dotProduct_single,mul_one,van] at a
    have same := (val h x hx').symm.trans (pr h)
    rw [eq,dotProduct_single,dotProduct_single,mul_one,mul_one] at same
    exact .inl (show p h i ≠ 0 from same.symm ▸ hi)
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le ..).trans
    (Nat.add_le_add le_rfl ((damage A light J).trans (Nat.mul_le_mul_left 4 cost))))

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
