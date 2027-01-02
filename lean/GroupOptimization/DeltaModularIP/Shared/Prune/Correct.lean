import GroupOptimization.DeltaModularIP.Shared.Grid.Count
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Gap

/-! # A basis of the zero coordinates of a maximal active parameter -/

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Binary Relations Triangular Function Matrix
open scoped Classical

variable {E : Type} [Fintype E] {r : ℕ} {A : Matrix (Fin r) E ℤ}
    {x : Bits E} {t : Bits (Fin r)} {W : Set E}

namespace Pivots

/-- Choose an information set for the projection on S, on the original labels. -/
theorem coordinates (U : Space E) (S : Set E) :
    ∃ D ⊆ S, Identify U D ∧
      ∀ y ∈ U, Set.EqOn y 0 D → Set.EqOn y 0 S := by
  obtain ⟨I,_,priv⟩ := Block.choose_eq (project U S) Set.univ
  refine ⟨Subtype.val '' I,fun _ ⟨i,_,eq⟩ ↦ eq ▸ i.property,?_,?_⟩
  · intro z
    obtain ⟨w,hw,_,eq⟩ := (priv (z ∘ Subtype.val)).exists
    obtain ⟨y,hy,rfl⟩ := mem_project.mp hw
    refine ⟨y,hy,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact eq i ⟨Set.mem_univ _,hi⟩
  intro y hy off
  have zero : restrictCoords (ZMod 2) S y = 0 := (priv 0).unique
    ⟨mem_project.mpr ⟨y,hy,rfl⟩,Set.subset_univ _,fun i hi ↦ off ⟨i,hi.2,rfl⟩⟩
    ⟨Submodule.zero_mem _,Set.subset_univ _,fun _ _ ↦ rfl⟩
  exact fun i hi ↦ congrFun zero ⟨i,hi⟩

/-- Maximize the zero set inside W while keeping the cycle and the
nonzero pairing. A second parameter in the pairing kernel cannot
cancel an extra entry without losing one of these zeros. -/
theorem maximal (active : Active A x t) (inside : support x ⊆ W) :
    ∃ S ⊆ W, ∃ v, Active A x v ∧ Set.EqOn (cocycle A v) 0 S ∧
      ∀ u, Set.EqOn (cocycle A u) 0 S → pairing A x u = 0 →
        Set.EqOn (cocycle A u) 0 W := by
  let family := {S : Set E | S ⊆ W ∧ support x ⊆ S ∧
    ∃ v, pairing A x v ≠ 0 ∧ Set.EqOn (cocycle A v) 0 S}
  have first : support x ∈ family :=
    ⟨inside,Set.Subset.rfl,t,active.nonzero,fun i hi ↦ active.apart i hi⟩
  obtain ⟨S,⟨sub,cover,v,hit,off⟩,best⟩ :=
    Set.exists_max_image family Set.ncard family.toFinite ⟨_,first⟩
  refine ⟨S,sub,v,⟨active.cycle,fun i hi ↦ off (cover hi),hit⟩,off,?_⟩
  intro u zero kill i hi
  by_contra nz
  have out : i ∉ S := fun h ↦ nz (zero h)
  have forced (w) (pair : pairing A x w ≠ 0) (same : Set.EqOn (cocycle A w) 0 S) :
      cocycle A w i ≠ 0 := by
    intro dead
    have larger : insert i S ∈ family := by
      refine ⟨Set.insert_subset hi sub,cover.trans (Set.subset_insert ..),w,pair,?_⟩
      rintro j (rfl | hj)
      · exact dead
      exact same hj
    exact (Set.ncard_lt_ncard (Set.ssubset_insert out)).not_ge (best _ larger)
  have add : cocycle A (v+u) = cocycle A v + cocycle A u := add_vecMul _ _ _
  apply forced (v+u) (by rwa [pairing_add_right,kill,add_zero])
  · rw [add]
    intro j hj
    rw [Pi.add_apply,off hj,zero hj,Pi.zero_apply,zero_add]
  · rw [add,Pi.add_apply]
    exact (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a+b = 0) _ _ (forced v hit off) nz

end Pivots

theorem findPivot :
    open Finset Module Cap Saturation in
    ∀ {E : Type} [Fintype E] {r : ℕ} (U : Space E) (A : Matrix (Fin r) E ℤ),
      Lifts A U → ∀ W : Set E, ¬ Regular (project U W) → ∃ D x t, Pivot A W D x t := by
  intro E _ r U A hl W bad
  obtain ⟨x,t,active,inside⟩ := exists_active_of_nonregular_project hl W bad
  obtain ⟨S,sub,v,ha,off,all⟩ := Pivots.maximal active inside
  obtain ⟨D,ds,ident,det⟩ := Pivots.coordinates (Binary.rowSpace A) S
  exact ⟨D,x,v,ha.cycle,inside,ha.apart,ha.nonzero,ds.trans sub,ident,
    off.mono ds,fun u hu ↦ all u (det _ (cocycle_mem A u) hu)⟩

end GroupOptimization.DeltaModularIP.Shared.Prune

/-! # One of two independent copies can be cleared at zero pairing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Block

variable {E M I J : Type} {r k n m : ℕ}
    {U : Space E} {V : Space M} {W D S P : Set E}
    {A : Matrix (Fin r) E ℤ} {x y : Bits E} {t : Bits (Fin r)}

variable [Fintype E] {T : Set E}

def Flexible (A : Matrix (Fin r) E ℤ) (x : Bits E) (W S : Set E) :=
  ∀ y ∈ center (Binary.rowSpace A) W,
    ∃ u, Set.EqOn (cocycle A u) 0 W ∧ pairing A x u = 0 ∧ Set.EqOn (cocycle A u) y S

theorem choose_flexible (x : Bits E)
    (separate : ∀ y ∈ center (Binary.rowSpace A) W,
      ∃ z ∈ center (Binary.rowSpace A) W, Set.EqOn z 0 S ∧ Set.EqOn z y T) :
    Flexible A x W S ∨ Flexible A x W T := by
  by_cases all : ∀ u, Set.EqOn (cocycle A u) 0 W → Set.EqOn (cocycle A u) 0 S →
      pairing A x u = 0
  · right
    intro y hy
    obtain ⟨z,hz,zero,same⟩ := separate _ hy
    obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hz
    obtain ⟨u,rfl⟩ := Triangular.mem_rowSpace_iff.mp mem
    exact ⟨u,fun _ h ↦ pin _ h,all _ (fun _ h ↦ pin _ h) zero,same⟩
  push Not at all
  obtain ⟨v,off,zero,hit⟩ := all
  left
  intro y hy
  obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hy
  obtain ⟨u,rfl⟩ := Triangular.mem_rowSpace_iff.mp mem
  by_cases h : pairing A x u = 0
  · exact ⟨u,fun _ hi ↦ pin _ hi,h,Set.eqOn_refl ..⟩
  have sum : cocycle A (u+v) = cocycle A u + cocycle A v := add_vecMul _ _ _
  refine ⟨u+v,?_,?_,?_⟩
  · intro i hi
    rw [sum,Pi.add_apply,pin i hi,off hi,zero_add]
  · rw [pairing_add_right]
    exact (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a+b = 0) _ _ h hit
  intro i hi
  rw [sum,Pi.add_apply,zero hi,Pi.zero_apply,add_zero]

theorem Pivot.flex (h : Pivot A W D x t) (can : Flexible A x W S) {y : Bits E}
    (hy : y ∈ center (Binary.rowSpace A) W) (same : Set.EqOn y (cocycle A t) T)
    (sub : T ⊆ S) : ∃ v, Pivot A W D x v ∧ Set.EqOn (cocycle A v) 0 (D ∪ T) := by
  obtain ⟨hx,inside,apart,ne,dw,basis,pin,all⟩ := h
  obtain ⟨u,off,zero,agree⟩ := can y hy
  have sum : cocycle A (t+u) = cocycle A t + cocycle A u := add_vecMul _ _ _
  have still : Set.EqOn (cocycle A (t+u)) 0 D := by
    intro i hi
    rw [sum,Pi.add_apply,pin hi,off (dw hi),Pi.zero_apply,zero_add]
  refine ⟨t+u,⟨hx,inside,?_,?_,dw,basis,still,all⟩,still.union ?_⟩
  · intro i hi
    rw [sum,Pi.add_apply,apart i hi,off (inside hi),zero_add]
    rfl
  · rwa [pairing_add_right,zero,add_zero]
  intro i hi
  rw [sum,Pi.add_apply,agree (sub hi),same hi,CharTwo.add_self_eq_zero]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Prune

end

/-! # Recovering the pinned image with one test left out -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Block

variable {E M I J : Type} {r k n m : ℕ}
    {U : Space E} {V : Space M} {W D S P : Set E}
    {A : Matrix (Fin r) E ℤ} {x y : Bits E} {t : Bits (Fin r)}

variable [Fintype E] {T : Set E}

theorem Pivot.restore (h : Pivot A W D x t) (off : Set.EqOn (cocycle A t) 0 T) :
    project (center (Binary.rowSpace A) D) T = project (center (Binary.rowSpace A) W) T := by
  obtain ⟨_,_,_,ne,dw,_,pin,all⟩ := h
  apply le_antisymm
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_project.mp hz
    obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hy
    obtain ⟨u,rfl⟩ := Triangular.mem_rowSpace_iff.mp mem
    have kill : Set.EqOn (cocycle A u) 0 D := fun _ hi ↦ zero _ hi
    by_cases hit : pairing A x u = 0
    · exact mem_project.mpr ⟨_,Wing.mem_center_iff.mpr
        ⟨mem,fun _ hi ↦ all _ kill hit hi⟩,rfl⟩
    have sum : cocycle A (u+t) = cocycle A u + cocycle A t := add_vecMul _ _ _
    have dead : Set.EqOn (cocycle A (u+t)) 0 D := by
      intro i hi
      rw [sum,Pi.add_apply,kill hi,pin hi,Pi.zero_apply,zero_add]
    have val : pairing A x (u+t) = 0 := by
      rw [pairing_add_right]
      exact (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a+b = 0) _ _ hit ne
    refine mem_project.mpr ⟨_,Wing.mem_center_iff.mpr
      ⟨cocycle_mem A (u+t),fun _ hi ↦ all _ dead val hi⟩,?_⟩
    funext i
    change cocycle A (u+t) i.val = cocycle A u i.val
    rw [sum,Pi.add_apply,off i.property,Pi.zero_apply,add_zero]
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_project.mp hz
  obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hy
  exact mem_project.mpr ⟨y,Wing.mem_center_iff.mpr ⟨mem,fun _ hi ↦ zero _ (dw hi)⟩,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Prune

end

/-! # Lifting a thinned projection through a minor -/

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Binary Relations Function Grid
open scoped Classical

variable {E M I : Type} {U : Space E} {P D : Set E} {f : M → E}

/-- Retain a basis of the pins and just the selected positions. Pinning
the basis on this projection gives the desired projected minor. -/
theorem Thin.retain (U : Space E) (inj : Injective f) (off : ∀ i, f i ∉ P)
    (sub : D ⊆ P) (det : ∀ y ∈ U, Set.EqOn y 0 D → Set.EqOn y 0 P) (T : Set M) :
    HasMinor (project U (D ∪ f '' T)) (project (pinRead U P f) T) := by
  let S := D ∪ f '' T
  let g : T → S := fun i ↦ ⟨f i,.inr ⟨_,i.property,rfl⟩⟩
  have gi : Injective g := fun _ _ eq ↦ Subtype.ext (inj (congrArg Subtype.val eq))
  refine (readMinor _ _).mpr ⟨Subtype.val ⁻¹' D,g,gi,fun i h ↦ off i (sub h),?_⟩
  ext z
  rw [mem_pinRead,mem_project]
  constructor
  · rintro ⟨y,hy,zero,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
    have onD : Set.EqOn x 0 D := fun i hi ↦ zero ⟨i,.inl hi⟩ hi
    exact ⟨x ∘ f,mem_pinRead.mpr ⟨x,hx,fun _ hi ↦ det _ hx onD hi,rfl⟩,rfl⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨x,hx,zero,rfl⟩ := mem_pinRead.mp hy
  exact ⟨_,mem_project.mpr ⟨x,hx,rfl⟩,fun i hi ↦ zero _ (sub hi),rfl⟩

theorem thinMinor :
    open Finset Matrix Module Cap Saturation in
    open Triangular Block in
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (U : Space E) (V : Space M) (X : Space I), HasMinor U V → Thin V X → Thin U X := by
  intro E M I _ _ _ U V X minor thin z
  obtain ⟨P,f,inj,off,rfl⟩ := (readMinor _ _).mp minor
  obtain ⟨D,sub,identify,det⟩ := Pivots.coordinates U P
  obtain ⟨x,hx,matchD⟩ := identify z
  obtain ⟨T,⟨y,hy,matchT⟩,keep⟩ := thin ((z-x) ∘ f)
  obtain ⟨w,hw,zero,rfl⟩ := mem_pinRead.mp hy
  refine ⟨D ∪ f '' T,⟨w+x,U.add_mem hw hx,?_⟩,
    (Thin.retain U inj off sub det T).trans keep⟩
  rintro i (hi | ⟨j,hj,rfl⟩)
  · rw [Pi.add_apply,zero i (sub hi),zero_add,matchD hi]
  exact eq_sub_iff_add_eq.mp (show w (f j) = z (f j) - x (f j) from matchT hj)

theorem thinInside :
    open Finset Matrix Module Cap Saturation in
    open Triangular Block in
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (U : Space E) (V : Space M) (X : Space I) (S : Set E),
      HasMinor (project U S) V → Thin V X → ∀ z : Bits E,
        ∃ T ⊆ S, (∃ y ∈ U, Set.EqOn y z T) ∧ HasMinor (project U T) X := by
  intro E M I _ _ _ U V X S minor thin z
  obtain ⟨T,⟨y,hy,eq⟩,keep⟩ := thinMinor _ _ _ minor thin (z ∘ Subtype.val)
  obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
  let g : T → ↥(Subtype.val '' T) := fun i ↦ ⟨i.val.val,⟨i.val,i.property,rfl⟩⟩
  have gi : Injective g := by
    intro i j h
    have he : i.val.val = j.val.val := congrArg (fun k : ↥(Subtype.val '' T) ↦ k.val) h
    exact Subtype.ext (Subtype.ext he)
  refine ⟨Subtype.val '' T,fun _ ⟨i,_,he⟩ ↦ he ▸ i.property,⟨x,hx,?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact eq hi
  have same : Replication.copies (project U (Subtype.val '' T)) g =
      project (project U S) T := by
    rw [Replication.copies,project,project,project,← Submodule.map_comp,← Submodule.map_comp]
    rfl
  exact ((Minor.refl.has.read_inj gi).trans (same.symm ▸ keep))

end GroupOptimization.DeltaModularIP.Shared.Prune

/-! # Restoring pinned labels and iterating triangular descent -/

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Relations Binary Triangular Function Replication Block
open scoped Classical

theorem returnPins :
    open Finset Matrix Module Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M)
      (D T : Set E), Disjoint D T → HasMinor (project (center U D) T) V →
        HasMinor (project U (D ∪ T)) V := by
  intro E M _ _ U V D T dis minor
  suffices HasMinor (project U (D ∪ T)) (project (center U D) T) from this.trans minor
  let P := (Subtype.val : ↥(D ∪ T) → E) ⁻¹' D
  let f : T → ↥(D ∪ T) := fun i ↦ ⟨i.val,.inr i.property⟩
  apply (Grid.readMinor _ _).mpr
  refine ⟨P,f,fun _ _ eq ↦ Subtype.ext (congrArg (Subtype.val : ↥(D ∪ T) → E) eq),
    fun i ↦ Set.disjoint_right.mp dis i.property,?_⟩
  ext x
  rw [Grid.mem_pinRead,mem_project]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,zero,rfl⟩
    exact ⟨y,Wing.mem_center_iff.mpr ⟨hy,fun i hi ↦ zero ⟨i,.inl hi⟩ hi⟩,rfl⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hy
  exact ⟨_,mem_project.mpr ⟨y,mem,rfl⟩,fun i hi ↦ zero i.val hi,rfl⟩

private theorem retained_read {E M I : Type} {U : Space E} {V : Space M}
    {l : I → E} (inj : Injective l) (reg : Regular (copies U l))
    (minor : HasMinor (copies U l) V) :
    ∃ S : Set E, Regular (project U S) ∧ HasMinor (project U S) V := by
  let e := Equiv.ofInjective l inj
  have eq : copies (project U (Set.range l)) e = copies U l := by
    rw [copies,project,← Submodule.map_comp]
    rfl
  rw [← eq] at reg minor
  refine ⟨Set.range l,?_,(Minor.refl.has.relabel e).trans minor⟩
  have back := Replication.regular e.symm reg
  rwa [copies_leftInverse _ e.apply_symm_apply] at back

theorem retention_of_step (step : (
    open Finset Matrix Module Cap Saturation in
    ∀ {E M I J : Type} [Fintype E] [Fintype M] [Fintype I] [Fintype J]
      (U : Space E) (V : Space M) (X : Space I) (Y : Space J),
      HasMinor U (triples V) → Thin V X → Thin X Y →
      ∃ S : Set E, HasMinor (project U S) Y ∧ (Regular (project U S) ∨ tau (project U S) < tau U))) :
    open Finset Matrix Module Cap Saturation in
    ∀ (F : ℕ → Type) [∀ n, Fintype (F n)] (R : ∀ n, Space (F n)),
      (∀ m, ∃ n, HasMinor (R n) (triples (R m))) → (∀ m, ∃ n, Thin (R n) (R m)) →
      Retain F R := by
  intro F _ R replicate thin k m
  induction k with
  | zero =>
    refine ⟨m,?_⟩
    intro E _ U bound minor
    have reg := tau_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
    exact retained_read injective_id (by simpa using reg) (by simpa using minor)
  | succ k ih =>
    obtain ⟨j,prev⟩ := ih
    obtain ⟨i,right⟩ := thin j
    obtain ⟨l,left⟩ := thin i
    obtain ⟨n,many⟩ := replicate l
    refine ⟨n,?_⟩
    intro E _ U bound minor
    obtain ⟨S,hit,progress⟩ := step U _ _ _ (minor.trans many) left right
    have low : tau (project U S) ≤ k := by
      rcases progress with reg|less
      · rw [tau_eq_zero_iff.mpr reg]
        exact Nat.zero_le _
      omega
    obtain ⟨T,reg,found⟩ := prev (project U S) low hit
    let l : T → E := fun x ↦ x.val.val
    have inj : Injective l := Subtype.val_injective.comp Subtype.val_injective
    have eq : project (project U S) T = copies U l := by
      rw [project,project,← Submodule.map_comp]
      rfl
    rw [eq] at reg found
    exact retained_read inj reg found

end GroupOptimization.DeltaModularIP.Shared.Prune

/-! # A second thinning kills every half cost on the retained part -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Block

variable {E M I J : Type} {r k n m : ℕ}
    {U : Space E} {V : Space M} {W D S P : Set E}
    {A : Matrix (Fin r) E ℤ} {x y : Bits E} {t : Bits (Fin r)}

variable [Fintype E] [Fintype M] [Fintype I]
    {X : Space I} {T : Set E}

theorem Pivot.forget (hl : Lifts A (Binary.rowSpace A)) (h : Pivot A W D x t)
    (dis : Disjoint W S) (off : Set.EqOn (cocycle A t) 0 (D ∪ S))
    (large : HasMinor (project (center (Binary.rowSpace A) W) S) V) (trim : Thin V X) :
    ∃ R : Set E, HasMinor (project (Binary.rowSpace A) R) X ∧
      tau (project (Binary.rowSpace A) R) < maxLength A := by
  obtain ⟨q,cost⟩ := halfCosts A t _ off
  obtain ⟨v,hv,eq⟩ := h.2.2.2.2.2.1 q
  obtain ⟨T,sub,⟨y,hy,same⟩,minor⟩ :=
    thinInside _ _ _ _ large trim (q-v)
  have dt : Disjoint D T := dis.mono h.2.2.2.2.1 sub
  have bounded : D ∪ T ⊆ D ∪ S := Set.union_subset_union_right _ sub
  have dead : Set.EqOn (cocycle A t) 0 T := (off.mono bounded).mono Set.subset_union_right
  rw [← h.restore dead] at minor
  refine ⟨D ∪ T,returnPins _ _ _ _ dt minor,
    shorten _ _ hl x t h.1 h.2.2.1 h.2.2.2.1 _ (off.mono bounded) ?_⟩
  obtain ⟨mem,pin⟩ := Wing.mem_center_iff.mp hy
  have matchWord : Set.EqOn q (v+y) (D ∪ T) := by
    rintro i (hi|hi)
    · rw [Pi.add_apply,pin i (h.2.2.2.2.1 hi),add_zero,eq hi]
    rw [Pi.add_apply,same hi,Pi.sub_apply,add_sub_cancel]
  intro z hz small
  rw [cost _ hz (small.trans bounded)]
  have pair := mem_dual.mp hz _ ((Binary.rowSpace A).add_mem hv mem)
  rw [dotProduct_comm] at pair
  refine Eq.trans ?_ pair
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases zero : z i = 0
  · rw [zero,zero_mul,zero_mul]
  rw [matchWord (small zero)]

end GroupOptimization.DeltaModularIP.Shared.Prune

end

/-! # Reading a coordinate minor from a projection -/

namespace GroupOptimization.DeltaModularIP.Shared.Prune.LineRead

open Binary Grid Relations Function
open scoped Classical

variable {n m : ℕ} {r s : Fin (m+1) ↪o Fin (n+1)}
    {a b : Fin m → Fin n} {p q : Fin (n+1) → Fin (m+1)}

/-- Projection is harmless if all pins and output coordinates survive. -/
theorem retained {E I : Type} {U : Space E} {V : Space I} {P S : Set E}
    {f : I → E} (inj : Injective f) (sub : P ⊆ S) (inside : ∀ i, f i ∈ S)
    (off : ∀ i, f i ∉ P) (eq : pinRead U P f = V) :
    HasMinor (project U S) V := by
  let g : I → S := fun i ↦ ⟨_,inside i⟩
  have gi : Injective g := fun _ _ h ↦ inj (congrArg Subtype.val h)
  refine (readMinor _ _).mpr ⟨Subtype.val ⁻¹' P,g,gi,fun i ↦ off i,?_⟩
  rw [← eq]
  ext x
  rw [mem_pinRead,mem_pinRead]
  constructor
  · rintro ⟨y,hy,zero,rfl⟩
    obtain ⟨z,hz,rfl⟩ := mem_project.mp hy
    exact ⟨z,hz,fun i hi ↦ zero ⟨i,sub hi⟩ hi,rfl⟩
  rintro ⟨z,hz,zero,rfl⟩
  exact ⟨_,mem_project.mpr ⟨z,hz,rfl⟩,fun i hi ↦ zero _ hi,rfl⟩

def edge (r s : Fin (m+1) ↪o Fin (n+1)) (a b : Fin m → Fin n) : Edge m → Edge n :=
  Sum.map (Prod.map a s) (Prod.map r b)

def vertex (r s : Fin (m+1) ↪o Fin (n+1)) : Vertex m → Vertex n :=
  Prod.map r s

/-- Along each selected line pin every segment except the axis positions. -/
def pins (r s : Fin (m+1) ↪o Fin (n+1)) (a b : Fin m → Fin n) : Set (Edge n) :=
  {e | Sum.elim (fun i ↦ i.2 ∈ Set.range s ∧ i.1 ∉ Set.range a)
    (fun j ↦ j.1 ∈ Set.range r ∧ j.2 ∉ Set.range b) e}

theorem edge_inj (hr : Axis r a p) (hs : Axis s b q) : Injective (edge r s a b) := by
  rintro (x|x) (y|y) eq
  · obtain ⟨h,k⟩ := Prod.mk.inj (Sum.inl.inj eq)
    exact congrArg Sum.inl (Prod.ext (hr.inj h) (s.injective k))
  · cases eq
  · cases eq
  obtain ⟨h,k⟩ := Prod.mk.inj (Sum.inr.inj eq)
  exact congrArg Sum.inr (Prod.ext (r.injective h) (hs.inj k))

theorem vertex_inj : Injective (vertex r s) := by
  intro x y eq
  obtain ⟨h,k⟩ := Prod.mk.inj eq
  exact Prod.ext (r.injective h) (s.injective k)

theorem sub : pins r s a b ⊆ lines r s := by
  rintro (e|e) h <;> exact h.1

theorem inside (e : Edge m) : edge r s a b e ∈ lines r s := by
  cases e <;> exact ⟨_,rfl⟩

theorem off (e : Edge m) : edge r s a b e ∉ pins r s a b := by
  cases e <;> exact fun h ↦ h.2 ⟨_,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Prune.LineRead

/-! # The selected segments record differences at the sampled vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Prune.LineRead

open Binary Grid Relations Function
open scoped Classical

variable {n m : ℕ} {r s : Fin (m+1) ↪o Fin (n+1)}
    {a b : Fin m → Fin n} {p q : Fin (n+1) → Fin (m+1)}

theorem align (hr : Axis r a p) (hs : Axis s b q) (u : Bits (Vertex n))
    (zero : ∀ e ∈ pins r s a b, difference n u e = 0) :
    difference n u ∘ edge r s a b = difference m (u ∘ vertex r s) := by
  funext e
  rcases e with ⟨i,j⟩ | ⟨i,j⟩
  · have flat (k) (hk : k ∉ Set.range a) : u (k.castSucc,s j) = u (k.succ,s j) :=
      sub_eq_zero.mp (zero (.inl (k,s j)) ⟨⟨j,rfl⟩,hk⟩)
    obtain ⟨l,h⟩ := hr.force (fun v ↦ u (v,s j)) flat i
    exact congrArg₂ (· - ·) l h
  have flat (k) (hk : k ∉ Set.range b) : u (r i,k.castSucc) = u (r i,k.succ) :=
    sub_eq_zero.mp (zero (.inr (r i,k)) ⟨⟨i,rfl⟩,hk⟩)
  obtain ⟨l,h⟩ := hs.force (fun v ↦ u (r i,v)) flat j
  exact congrArg₂ (· - ·) l h

/-- Extend a potential as a constant on every interval contracted by
the axis maps, preserving all sampled values. -/
theorem lift (hr : Axis r a p) (hs : Axis s b q) (z : Bits (Vertex m)) :
    ∃ u : Bits (Vertex n), (∀ e ∈ pins r s a b, difference n u e = 0) ∧
      u ∘ vertex r s = z := by
  refine ⟨fun v ↦ z (p v.1,q v.2),?_,?_⟩
  · rintro (⟨i,j⟩|⟨i,j⟩) h
    · exact sub_eq_zero.mpr (congrArg (fun x ↦ z (x,q j)) (hr.flat i h.2))
    exact sub_eq_zero.mpr (congrArg (fun x ↦ z (p i,x)) (hs.flat j h.2))
  funext v
  simp [vertex,hr.back,hs.back]

theorem grid (hr : Axis r a p) (hs : Axis s b q) :
    HasMinor (project (gradient n) (lines r s)) (gradient m) := by
  refine retained (edge_inj hr hs) sub inside off ?_
  ext y
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,zero,rfl⟩
    exact ⟨_,(align hr hs u zero).symm⟩
  rintro ⟨z,rfl⟩
  obtain ⟨u,zero,rfl⟩ := lift hr hs z
  exact ⟨_,⟨u,rfl⟩,zero,align hr hs u zero⟩

end GroupOptimization.DeltaModularIP.Shared.Prune.LineRead

/-! # Reading the grid and the grounded cone on the sampled panel -/

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Binary Grid Relations Function

namespace LineRead

variable {n m : ℕ} {r s : Fin (m+1) ↪o Fin (n+1)}
    {a b : Fin m → Fin n} {p q : Fin (n+1) → Fin (m+1)}

def label (r s : Fin (m+1) ↪o Fin (n+1)) (a b : Fin m → Fin n) : Cone m → Cone n :=
  Sum.map (edge r s a b) (vertex r s)

theorem label_inj (hr : Axis r a p) (hs : Axis s b q) : Injective (label r s a b) := by
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (edge_inj hr hs (Sum.inl.inj eq))
  · cases eq
  · cases eq
  exact congrArg Sum.inr (vertex_inj (r := r) (s := s) (Sum.inr.inj eq))

theorem align_rays (hr : Axis r a p) (hs : Axis s b q) (u : Bits (Vertex n))
    (zero : ∀ e ∈ pins r s a b, difference n u e = 0) :
    rays n u ∘ label r s a b = rays m (u ∘ vertex r s) := by
  funext i
  cases i with
  | inl e => exact congrFun (align hr hs u zero) e
  | inr v => rfl

theorem grounded (hr : Axis r a p) (hs : Axis s b q) :
    HasMinor (project (cone n) (panel r s)) (cone m) := by
  refine retained (P := Sum.inl '' pins r s a b) (label_inj hr hs) ?_ ?_ ?_ ?_
  · rintro _ ⟨e,he,rfl⟩
    exact sub he
  · rintro (e|v)
    · exact inside e
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  · rintro (e|v) ⟨j,hj,eq⟩
    · exact off e ((Sum.inl.inj eq) ▸ hj)
    cases eq
  ext y
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,zero,rfl⟩
    exact ⟨_,(align_rays hr hs u (fun i hi ↦ zero _ ⟨i,hi,rfl⟩)).symm⟩
  rintro ⟨z,rfl⟩
  obtain ⟨u,zero,rfl⟩ := lift hr hs z
  refine ⟨_,⟨u,rfl⟩,?_,align_rays hr hs u zero⟩
  rintro _ ⟨e,he,rfl⟩
  exact zero e he

end LineRead

theorem readLines_of_axis (make : (
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    open Triangular Block in
    ∀ {n m : ℕ} (r : Fin (m+1) ↪o Fin (n+1)), ∃ a p, Axis r a p)) :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    open Triangular Block in
    ∀ {n m : ℕ} (r s : Fin (m+1) ↪o Fin (n+1)),
      HasMinor (project (gradient n) (lines r s)) (gradient m) ∧
      HasMinor (project (cone n) (panel r s)) (cone m) := by
  intro n m r s
  obtain ⟨a,p,hr⟩ := make r
  obtain ⟨b,q,hs⟩ := make s
  exact ⟨LineRead.grid hr hs,LineRead.grounded hr hs⟩

end GroupOptimization.DeltaModularIP.Shared.Prune

/-! # Separating three copies of a minor by pinning the first branch -/

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Function Binary Relations Block

private theorem project_minor {E M : Type} {U : Space E} {V : Space M}
    {W P : Set E} {f : M → E} (pin : P ⊆ W) (label : Set.range f ⊆ W)
    (inj : Injective f) (off : ∀ i, f i ∉ P)
    (read : ∀ x ∈ U, (∀ e ∈ P, x e = 0) → x ∘ f ∈ V)
    (write : ∀ z ∈ V, ∃ x ∈ U, (∀ e ∈ P, x e = 0) ∧ x ∘ f = z) :
    HasMinor (project U W) V := by
  let g : M → W := fun j ↦ ⟨f j,label (Set.mem_range_self _)⟩
  refine (Grid.readMinor _ _).mpr ⟨Subtype.val ⁻¹' P,g,
    fun _ _ eq ↦ inj (congrArg Subtype.val eq),off,?_⟩
  ext z
  rw [Grid.mem_pinRead]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,zero,rfl⟩
    exact read x hx (fun e he ↦ zero ⟨e,pin he⟩ he)
  intro hz
  obtain ⟨x,hx,zero,rfl⟩ := write z hz
  exact ⟨_,mem_project.mpr ⟨x,hx,rfl⟩,fun i hi ↦ zero i hi,rfl⟩

theorem branches :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    open Triangular in
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
      HasMinor U (triples V) → ∃ W S T : Set E,
        Disjoint W S ∧ Disjoint W T ∧ HasMinor (project U W) V ∧
        HasMinor (project (center U W) S) V ∧ HasMinor (project (center U W) T) V ∧
        ∀ y ∈ center U W, ∃ z ∈ center U W, Set.EqOn z 0 S ∧ Set.EqOn z y T := by
  intro E M _ _ U V minor
  obtain ⟨P,f,inj,off,eq⟩ := (Grid.readMinor _ _).mp minor
  let q (i : Fin 3) (j : M) := f (i,j)
  let W := P ∪ Set.range (q 0)
  have mono (i) : Injective (q i) := fun _ _ e ↦ (Prod.mk.inj (inj e)).2
  have dis (i) (hi : i ≠ 0) : Disjoint W (Set.range (q i)) := by
    apply Set.disjoint_right.mpr
    rintro _ ⟨j,rfl⟩ (hp|⟨k,same⟩)
    · exact off _ hp
    exact hi (Prod.mk.inj (inj same)).1.symm
  have read (x) (hx : x ∈ U) (zero : ∀ e ∈ P, x e = 0) (i) : x ∘ q i ∈ V := by
    have mem : x ∘ f ∈ triples V := eq ▸ Grid.mem_pinRead.mpr ⟨x,hx,zero,rfl⟩
    exact mem i
  have write (i) (z) (hz : z ∈ V) :
      ∃ x ∈ U, (∀ e ∈ P, x e = 0) ∧ x ∘ q i = z ∧ ∀ j, j ≠ i → x ∘ q j = 0 := by
    let y : Bits (Fin 3 × M) := fun a ↦ if a.1 = i then z a.2 else 0
    have mem : y ∈ triples V := by
      intro j
      by_cases same : j = i
      · simpa [y,same] using hz
      simp only [y,ite_eq_right same]
      exact V.zero_mem
    rw [← eq] at mem
    obtain ⟨x,hx,zero,same⟩ := Grid.mem_pinRead.mp mem
    refine ⟨x,hx,zero,funext fun k ↦ ?_,fun j ne ↦ funext fun k ↦ ?_⟩
    · exact (congrFun same (i,k)).trans (ite_eq_left rfl)
    exact (congrFun same (j,k)).trans (ite_eq_right ne)
  have free (i) (hi : i ≠ 0) (z) (hz : z ∈ V) :
      ∃ x ∈ center U W, x ∘ q i = z ∧ ∀ j, j ≠ i → x ∘ q j = 0 := by
    obtain ⟨x,hx,zero,val,other⟩ := write i z hz
    refine ⟨x,Wing.mem_center_iff.mpr ⟨hx,?_⟩,val,other⟩
    rintro e (hp|⟨k,rfl⟩)
    · exact zero e hp
    exact congrFun (other 0 hi.symm) k
  have restrict (x) (hx : x ∈ center U W) (i) : x ∘ q i ∈ V :=
    read x hx.1 (fun e he ↦ (Wing.mem_center_iff.mp hx).2 e (.inl he)) i
  have branch (i) (hi : i ≠ 0) : HasMinor (project (center U W) (Set.range (q i))) V := by
    apply project_minor (P := ∅) (Set.empty_subset _) Set.Subset.rfl (mono i)
      (fun _ ↦ Set.notMem_empty _) (fun x hx _ ↦ restrict x hx i)
    intro z hz
    obtain ⟨x,hx,val,_⟩ := free i hi z hz
    exact ⟨x,hx,by simp,val⟩
  refine ⟨W,_,_,dis 1 (by decide),dis 2 (by decide),?_,branch 1 (by decide),
    branch 2 (by decide),?_⟩
  · apply project_minor Set.subset_union_left Set.subset_union_right (mono 0)
      (fun j ↦ off (0,j)) (fun x hx zero ↦ read x hx zero 0)
    intro z hz
    obtain ⟨x,hx,zero,val,_⟩ := write 0 z hz
    exact ⟨x,hx,zero,val⟩
  intro y hy
  obtain ⟨x,hx,val,other⟩ := free 2 (by decide) _ (restrict y hy 2)
  refine ⟨x,hx,?_,?_⟩
  · rintro _ ⟨k,rfl⟩
    exact congrFun (other 1 (by decide)) k
  rintro _ ⟨k,rfl⟩
  exact congrFun val k

end GroupOptimization.DeltaModularIP.Shared.Prune

/-! # Strict triangular descent while retaining a prescribed minor -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Block

variable {E M I J : Type} {r k n m : ℕ}
    {U : Space E} {V : Space M} {W D S P : Set E}
    {A : Matrix (Fin r) E ℤ} {x y : Bits E} {t : Bits (Fin r)}

theorem Thin.minor (h : Thin U V) : HasMinor U V := by
  obtain ⟨S,_,small⟩ := h 0
  exact (Minor.refl.has.project S).trans small

theorem Pivot.descend [Fintype E] [Fintype M] [Fintype I] [Fintype J]
    {X : Space I} {Y : Space J}
    (hl : Lifts A (Binary.rowSpace A)) (h : Pivot A W D x t) (flex : Flexible A x W S)
    (dis : Disjoint W S) (minor : HasMinor (project (center (Binary.rowSpace A) W) S) V)
    (first : Thin V X) (second : Thin X Y) :
    ∃ R : Set E, HasMinor (project (Binary.rowSpace A) R) Y ∧
      tau (project (Binary.rowSpace A) R) < maxLength A := by
  obtain ⟨T,sub,⟨y,hy,same⟩,next⟩ := thinInside _ _ _ _ minor first (cocycle A t)
  obtain ⟨v,hv,off⟩ := h.flex flex hy same sub
  exact hv.forget hl (dis.mono_right sub) off next second

theorem stepDown :
    ∀ {E M I J : Type} [Fintype E] [Fintype M] [Fintype I] [Fintype J]
      (U : Space E) (V : Space M) (X : Space I) (Y : Space J),
      HasMinor U (triples V) → Thin V X → Thin X Y →
      ∃ S : Set E, HasMinor (project U S) Y ∧ (Regular (project U S) ∨ tau (project U S) < tau U) := by
  intro E M I J _ _ _ _ U V X Y large one two
  obtain ⟨W,S,T,ws,wt,minor,first,last,ind⟩ := branches U V large
  by_cases reg : Regular (project U W)
  · exact ⟨W,minor.trans (one.minor.trans two.minor),Or.inl reg⟩
  obtain ⟨r,A,hl,best⟩ := exists_optimal U
  obtain ⟨D,x,t,pivot⟩ := findPivot U A hl W reg
  obtain ⟨basis,rfl⟩ := hl
  have proof : Lifts A (Binary.rowSpace A) := ⟨basis,rfl⟩
  rcases choose_flexible x ind with left|right
  · obtain ⟨R,held,bound⟩ := pivot.descend proof left ws first one two
    exact ⟨R,held,Or.inr (by omega)⟩
  obtain ⟨R,held,bound⟩ := pivot.descend proof right wt last one two
  exact ⟨R,held,Or.inr (by omega)⟩

theorem retention :
    ∀ (F : ℕ → Type) [∀ n, Fintype (F n)] (R : ∀ n, Space (F n)),
      (∀ m, ∃ n, HasMinor (R n) (triples (R m))) → (∀ m, ∃ n, Thin (R n) (R m)) →
      Retain F R := retention_of_step stepDown

end GroupOptimization.DeltaModularIP.Shared.Prune

end

/-! # Three independent subgrids with or without a common ground -/

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Grid Grid.Packing Function Replication Relations

theorem threeGrids :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Triangular Block in
    ∀ m, ∃ n, HasMinor (gradient n) (triples (gradient m)) := by
  intro m
  obtain ⟨f,inj,eq⟩ := packing m 3 (by decide)
  have same : triples (gradient m) = repeated (gradient m) 3 := by
    ext x
    rw [repeated,Submodule.mem_iInf]
    rfl
  refine ⟨3*(m+1)-1,?_⟩
  rw [same,← eq]
  exact Minor.refl.has.read_inj inj

namespace Triple

variable {m : ℕ}

/-- Read the edges and all their vertex potentials on each of three
disjoint squares. Only the ground vertex is shared. -/
def label (x : Fin 3 × Cone m) : Cone (3*(m+1)-1) :=
  Sum.elim (fun e ↦ Sum.inl (edge (x.1,e))) (fun v ↦ Sum.inr (vertex (x.1,v))) x.2

theorem injective : Injective (label (m := m)) := by
  rintro ⟨i,e|v⟩ ⟨j,f|w⟩ eq
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (edge_inj (Sum.inl.inj eq))
    rfl
  · cases eq
  · cases eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (vertex_inj (Sum.inr.inj eq))
  rfl

theorem restrict (p : Bits (Vertex (3*(m+1)-1))) (i : Fin 3) (j : Cone m) :
    rays _ p (label (i,j)) = rays m (fun v ↦ p (vertex (i,v))) j := by
  cases j with
  | inl e => exact read_edge p i e
  | inr => rfl

theorem cone_eq (m : ℕ) : copies (cone (3*(m+1)-1)) label = triples (cone m) := by
  ext z
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    intro i
    exact ⟨fun v ↦ p (vertex (i,v)),funext fun j ↦ (restrict p i j).symm⟩
  intro hz
  have localRay (i : Fin 3) : ∃ p : Bits (Vertex m), rays m p = fun j ↦ z (i,j) := hz i
  choose p hp using localRay
  let q : Bits (Fin 3 × Vertex m) := fun x ↦ p x.1 x.2
  let P := Function.extend vertex q 0
  have agree (i : Fin 3) : (fun v ↦ P (vertex (i,v))) = p i :=
    funext fun v ↦ vertex_inj.extend_apply q 0 (i,v)
  refine ⟨rays _ P,⟨P,rfl⟩,?_⟩
  funext x
  obtain ⟨i,j⟩ := x
  rw [read_apply,restrict,agree,hp]

end Triple

theorem threeCones :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Triangular Block in
    ∀ m, ∃ n, HasMinor (cone n) (triples (cone m)) := by
  intro m
  refine ⟨3*(m+1)-1,?_⟩
  rw [← Triple.cone_eq]
  exact Minor.refl.has.read_inj Triple.injective

end GroupOptimization.DeltaModularIP.Shared.Prune

/-! # Grid and cone restrictions inside spaces of bounded triangular length -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Grid

theorem readLines :
    open Block in
    ∀ {n m : ℕ} (r s : Fin (m+1) ↪o Fin (n+1)),
      HasMinor (project (gradient n) (lines r s)) (gradient m) ∧
      HasMinor (project (cone n) (panel r s)) (cone m) := readLines_of_axis makeAxis

theorem thinGrids :
    open Block in
    ∀ m, ∃ n, Thin (gradient n) (gradient m) := by
  intro m
  obtain ⟨n,place⟩ := colourLines m
  refine ⟨n,fun z ↦ ?_⟩
  obtain ⟨r,s,u,agree⟩ := place (Sum.elim z 0)
  refine ⟨lines r s,⟨_,⟨u,rfl⟩,?_⟩,(readLines r s).1⟩
  intro i hi
  exact agree (show Sum.inl i ∈ panel r s from hi)

theorem thinCones :
    open Block in
    ∀ m, ∃ n, Thin (cone n) (cone m) := by
  intro m
  obtain ⟨n,place⟩ := colourLines m
  refine ⟨n,fun z ↦ ?_⟩
  obtain ⟨r,s,u,agree⟩ := place z
  exact ⟨panel r s,⟨_,⟨u,rfl⟩,agree⟩,(readLines r s).2⟩

theorem regularGrid :
    open Block in
    Retain Edge gradient := retention Edge gradient threeGrids thinGrids

theorem regularCone :
    open Block in
    Retain Cone cone := retention Cone cone threeCones thinCones

end GroupOptimization.DeltaModularIP.Shared.Prune

end
