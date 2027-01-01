import GeneralDeltaIP.AstraRegular.GridBip

/-! # Thinning families of nonconstant functions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E T : Type}

def ConstantPair (C : Set E) (M : T → Bits 𝕜 E) (B : Set T) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∀ i ∈ B, M i x ≠ M i y

def DistinctUnits (C : Set E) (M : T → Bits 𝕜 E) (B : Set T) : Prop :=
  ∃ p : T → E, Set.MapsTo p B C ∧ Set.InjOn p B ∧
    ∀ i ∈ B, ∃ d, M i (p i) ≠ d ∧ ∀ j ∈ B, i ≠ j → M i (p j) = d

def Uniform (C : Set E) (M : T → Bits 𝕜 E) (B : Set T) (common : Bool) : Prop :=
  if common then ConstantPair C M B else DistinctUnits C M B

def OneSide (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E T : Type} [Fintype E] [Fintype T] (C : Set E) (M : T → Bits 𝕜 E) (B : Set T) (b : ℕ),
    3 ≤ b → b * Fintype.card 𝕜 ^ b ≤ B.ncard → (∀ i ∈ B, splits C (M i)) →
    ∃ Q ⊆ B, Q.ncard = b ∧ ∃ common, Uniform C M Q common

def BothSides (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ l b : ℕ, 1 ≤ l → 3 ≤ b → ∃ r : ℕ, 1 ≤ r ∧
    ∀ {E T : Type} [Fintype E] [Fintype T] (A : Set (Set E)) (B : Set T)
      (M : Set E → T → Bits 𝕜 E),
      A.ncard = 2*l → B.ncard = r → (∀ C ∈ A, ∀ i ∈ B, splits C (M C i)) →
      ∃ L ⊆ A, ∃ Q ⊆ B, L.ncard = l ∧ Q.ncard = b ∧
        ∃ common, ∀ C ∈ L, Uniform C (M C) Q common

def TwoMasks (𝕜 : Type) [Field 𝕜] : Prop :=
  ∀ {E : Type} (C : Set E) (S T : Bits 𝕜 E), splits C S → splits C T →
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ S x ≠ S y ∧ T x ≠ T y

end

section

variable {E T : Type} {C : Set E} {M : T → Bits 𝕜 E} {A B : Set T} {u : Bool}

omit [Field 𝕜] in
theorem Uniform.mono (h : Uniform C M B u) (sub : A ⊆ B) : Uniform C M A u := by
  cases u <;> simp only [Uniform,Bool.false_eq_true,↓reduceIte] at h ⊢
  · obtain ⟨p,mem,inj,diff⟩ := h
    refine ⟨p,fun _ i ↦ mem (sub i),inj.mono sub,?_⟩
    intro i hi
    obtain ⟨d,ne,eq⟩ := diff i (sub hi)
    exact ⟨d,ne,fun j hj ↦ eq j (sub hj)⟩
  obtain ⟨x,hx,y,hy,ne,diff⟩ := h
  exact ⟨x,hx,y,hy,ne,fun _ i ↦ diff _ (sub i)⟩

theorem twoMasks : TwoMasks 𝕜 := by
  rintro E C S T ⟨x,xc,y,yc,ne⟩ ⟨a,ac,b,bc,sep⟩
  have existsDiff : ∃ z ∈ C, T x ≠ T z := by
    by_cases h : T x = T a
    · exact ⟨b,bc,h.trans_ne sep⟩
    exact ⟨a,ac,h⟩
  obtain ⟨z,zc,diff⟩ := existsDiff
  by_cases h : T x = T y
  · by_cases eq : S x = S z
    · exact ⟨y,yc,z,zc,fun e ↦ ne (eq.trans (congrArg S e.symm)), (eq.symm.trans_ne ne).symm,
        h.symm.trans_ne diff⟩
    exact ⟨x,xc,z,zc,fun e ↦ eq (congrArg S e),eq,diff⟩
  exact ⟨x,xc,y,yc,fun e ↦ ne (congrArg S e),ne,h⟩

namespace Thinning

theorem common [Fintype T] {K : Type} [Fintype K] [Nonempty K] (B : Set T)
    (color : T → K) (b : ℕ) (many : Fintype.card K * b ≤ B.ncard) :
    ∃ Q ⊆ B, Q.ncard = b ∧ ∃ k, ∀ i ∈ Q, color i = k := by
  have size : (univ : Finset K).card * b ≤ B.toFinset.card := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card_univ]
    exact many
  obtain ⟨k,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := color) (fun _ _ ↦ mem_univ _) univ_nonempty size
  obtain ⟨Q,sub,num⟩ := exists_subset_card_eq large
  exact ⟨Q,fun _ hi ↦ Set.mem_toFinset.mp (mem_filter.mp (sub hi)).1,
    (Set.ncard_coe_finset _).trans num,k,fun _ hi ↦ (mem_filter.mp (sub hi)).2⟩

end Thinning

end

section

namespace Thinning

variable {E T : Type} [Fintype E] [Fintype T] {C S : Set E} {M : T → Bits 𝕜 E}
    {B : Set T} {b : ℕ}

theorem small [Fintype 𝕜] (sub : S ⊆ C) (all : ∀ i ∈ B, splits S (M i)) (pos : 3 ≤ b)
    (many : b * Fintype.card 𝕜 ^ b ≤ B.ncard) (few : S.ncard < b) :
    ∃ Q ⊆ B, Q.ncard = b ∧ ConstantPair C M Q := by
  let code (i : T) (x : S) := M i x
  have size : Fintype.card (S → 𝕜) * b ≤ B.ncard := by
    rw [Fintype.card_fun,← Nat.card_eq_fintype_card (α := S),Nat.card_coe_set_eq,mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos few.le)).trans many
  obtain ⟨Q,qb,count,k,color⟩ := common B code b size
  obtain ⟨i,hi⟩ := (Set.ncard_pos Q.toFinite).mp (by omega)
  obtain ⟨x,xs,y,ys,ne⟩ := all i (qb hi)
  refine ⟨Q,qb,count,x,sub xs,y,sub ys,fun eq ↦ ne (congrArg _ eq),?_⟩
  intro j hj
  have same := (color j hj).trans (color i hi).symm
  have sameAt (z : S) : M j z = M i z := congrFun same z
  exact (sameAt ⟨x,xs⟩).trans_ne (ne.trans_eq (sameAt ⟨y,ys⟩).symm)

omit [Fintype T] [Field 𝕜] in
theorem large (sub : S ⊆ C) (pos : 3 ≤ b) (big : b ≤ S.ncard)
    (unique : ∀ x : S, ∃ i ∈ B, ∃ d, M i x ≠ d ∧ ∀ y ∈ S, y ≠ x.val → M i y = d) :
    ∃ Q ⊆ B, Q.ncard = b ∧ DistinctUnits C M Q := by
  choose f fb t diff using unique
  have inj : Injective f := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    have outside : ¬ S ⊆ {x.val,y.val} := by
      intro le
      have count := (Set.ncard_le_ncard le).trans (Set.ncard_insert_le _ _)
      rw [Set.ncard_singleton] at count
      omega
    obtain ⟨z,zs,miss⟩ := Set.not_subset.mp outside
    have xy := (diff x).2 y.val y.property (fun h ↦ ne h.symm)
    have xz := (diff x).2 z zs (fun h ↦ miss (.inl h))
    have yz := (diff y).2 z zs (fun h ↦ miss (.inr h))
    rw [eq] at xy xz
    exact (diff y).1 (xy.trans (xz.symm.trans yz))
  have count : b ≤ (Set.range f).ncard := by
    rw [Set.ncard_range_of_injective inj,Nat.card_coe_set_eq]
    exact big
  obtain ⟨Q,inside,size⟩ := Set.exists_subset_card_eq count
  obtain ⟨x₀,hx⟩ := (Set.ncard_pos S.toFinite).mp (by omega)
  let p : T → E := extend f Subtype.val (fun _ ↦ x₀)
  have read (x : S) : p (f x) = x.val := inj.extend_apply _ _ x
  have qb : Q ⊆ B := by
    intro i hi
    obtain ⟨x,rfl⟩ := inside hi
    exact fb x
  refine ⟨Q,qb,size,p,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,rfl⟩ := inside hi
    rw [read]
    exact sub x.property
  · intro i hi j hj eq
    obtain ⟨x,rfl⟩ := inside hi
    obtain ⟨y,rfl⟩ := inside hj
    rw [read,read] at eq
    exact congrArg f (Subtype.ext eq)
  intro i hi
  obtain ⟨x,rfl⟩ := inside hi
  refine ⟨t x,by rw [read]; exact (diff x).1,?_⟩
  intro j hj ne
  obtain ⟨y,rfl⟩ := inside hj
  rw [read]
  exact (diff x).2 y.val y.property (fun eq ↦ ne (congrArg f (Subtype.ext eq.symm)))

end Thinning

end

section

theorem oneSide [Fintype 𝕜] : OneSide 𝕜 := by
  intro E T _ _ C M B b pos many proper
  let family := {S | S ⊆ C ∧ ∀ i ∈ B, splits S (M i)}
  have start : C ∈ family := ⟨Set.Subset.rfl,proper⟩
  obtain ⟨S,⟨sub,all⟩,least⟩ := Set.exists_min_image family Set.ncard family.toFinite ⟨_,start⟩
  rcases lt_or_ge S.ncard b with few|big
  · obtain ⟨Q,qb,num,pair⟩ := Thinning.small sub all pos many few
    exact ⟨Q,qb,num,true,pair⟩
  have unique (x : S) : ∃ i ∈ B, ∃ d, M i x ≠ d ∧ ∀ y ∈ S, y ≠ x.val → M i y = d := by
    have fail : ¬ ∀ i ∈ B, splits (S \ {x.val}) (M i) := by
      intro keep
      have strict : S \ {x.val} ⊂ S := ⟨Set.sdiff_subset,fun le ↦ (le x.property).2 rfl⟩
      exact (Set.ncard_lt_ncard strict).not_ge (least _ ⟨strict.1.trans sub,keep⟩)
    push Not at fail
    obtain ⟨i,hi,bad⟩ := fail
    obtain ⟨z,zs,ne⟩ := Set.not_subset.mp (show ¬ S ⊆ {x.val} by
      intro le
      have := Set.ncard_le_ncard le
      rw [Set.ncard_singleton] at this
      omega)
    have same (j : E) (js : j ∈ S) (diff : j ≠ x.val) : M i j = M i z :=
      by_contra fun h ↦ bad ⟨j,⟨js,diff⟩,z,⟨zs,ne⟩,h⟩
    refine ⟨i,hi,M i z,?_,same⟩
    intro eq
    have flat (j : E) (js : j ∈ S) : M i j = M i z := by
      by_cases h : j = x.val
      · rwa [h]
      exact same j js h
    obtain ⟨a,ha,b,hb,diff⟩ := all i hi
    exact diff ((flat a ha).trans (flat b hb).symm)
  obtain ⟨Q,qb,num,units⟩ := Thinning.large sub pos big unique
  exact ⟨Q,qb,num,false,units⟩

end

section

namespace Thinning

/-- Process a left circuit, then recurse on the remaining circuits.
The first circuit's outcome persists under all further restrictions. -/
theorem repeat_choice [Fintype 𝕜] (m b : ℕ) (pos : 3 ≤ b) :
    ∃ r : ℕ, b ≤ r ∧
      ∀ {E T : Type} [Fintype E] [Fintype T] (A : Set (Set E)) (B : Set T)
        (M : Set E → T → Bits 𝕜 E),
        A.ncard = m → B.ncard = r → (∀ C ∈ A, ∀ i ∈ B, splits C (M C i)) →
        ∃ Q ⊆ B, Q.ncard = b ∧ ∀ C ∈ A, ∃ u, Uniform C (M C) Q u := by
  induction m with
  | zero =>
    refine ⟨b,le_rfl,?_⟩
    intro E T _ _ A B M empty count _
    refine ⟨B,Set.Subset.rfl,count,?_⟩
    intro C c
    have := (Set.ncard_pos A.toFinite).mpr ⟨C,c⟩
    omega
  | succ m ih =>
    obtain ⟨r,br,more⟩ := ih
    refine ⟨r * Fintype.card 𝕜 ^ r,br.trans (Nat.le_mul_of_pos_right _ (by positivity)),?_⟩
    intro E T _ _ A B M size count proper
    obtain ⟨C,c⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
    obtain ⟨R,rb,num,u,uniform⟩ := oneSide C (M C) B r (pos.trans br) count.ge (proper C c)
    have left : (A \ {C}).ncard = m := by
      rw [Set.ncard_sdiff_singleton_of_mem c,size]
      omega
    obtain ⟨Q,qr,out,all⟩ := more (A \ {C}) R M left num
      (fun D d i hi ↦ proper D d.1 i (rb hi))
    refine ⟨Q,qr.trans rb,out,?_⟩
    intro D d
    by_cases eq : D = C
    · subst D
      exact ⟨u,uniform.mono qr⟩
    exact all D ⟨d,eq⟩

end Thinning

theorem bothSides [Fintype 𝕜] : BothSides 𝕜 := by
  intro l b _ pos
  obtain ⟨r,br,choose⟩ := Thinning.repeat_choice (𝕜 := 𝕜) (2*l) b pos
  refine ⟨r,by omega,?_⟩
  intro E T _ _ A B M size count proper
  obtain ⟨Q,qb,num,all⟩ := choose A B M size count proper
  choose! color good using all
  obtain ⟨L,la,n,u,same⟩ := Thinning.common A color l (by rw [Fintype.card_bool,size])
  refine ⟨L,la,Q,qb,n,num,u,?_⟩
  intro C c
  rw [← same C c]
  exact good C (la c)

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
