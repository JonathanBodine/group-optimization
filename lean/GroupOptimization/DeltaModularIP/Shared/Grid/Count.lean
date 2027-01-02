import GroupOptimization.DeltaModularIP.Shared.Block.Replace
import GroupOptimization.DeltaModularIP.Shared.Grid.Extract

/-! # A single pin set and a coordinate injection describe any minor

A projection restricts the injection. A section also adds the images
of the discarded labels to the pin set. Conversely the pins are imposed
by one section before reading the surviving coordinates.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Function Replication

variable {K X I : Type} [Field K] {U : Submodule K (X → K)}
    {V : Submodule K (I → K)} {P : Set X} {f : I → X}

theorem mem_pinRead {x : I → K} : x ∈ pinRead U P f ↔
    ∃ y ∈ U, (∀ i ∈ P, y i = 0) ∧ y ∘ f = x := by
  constructor
  · rintro ⟨y,⟨hy,zero⟩,eq⟩
    exact ⟨y,hy,fun i hi ↦ congrFun (LinearMap.mem_ker.mp zero) ⟨i,hi⟩,eq⟩
  rintro ⟨y,hy,zero,eq⟩
  exact ⟨y,⟨hy,LinearMap.mem_ker.mpr (funext fun i ↦ zero i i.property)⟩,eq⟩

private theorem section_read (U : Submodule K (X → K)) (P : Set X) (f : I → X) (S : Set I) :
    pinRead U (P ∪ f '' Sᶜ) (f ∘ (Subtype.val : S → I)) = sectionSpace (pinRead U P f) S := by
  ext x
  rw [mem_pinRead,mem_sectionSpace]
  constructor
  · rintro ⟨y,hy,zero,rfl⟩
    refine ⟨y ∘ f,mem_pinRead.mpr ⟨y,hy,fun i hi ↦ zero i (.inl hi),rfl⟩,?_,rfl⟩
    exact funext fun i ↦ zero (f i) (.inr ⟨i,i.property,rfl⟩)
  rintro ⟨z,hz,zero,rfl⟩
  obtain ⟨y,hy,pin,rfl⟩ := mem_pinRead.mp hz
  refine ⟨y,hy,?_,rfl⟩
  rintro i (hi|⟨j,hj,rfl⟩)
  · exact pin i hi
  exact congrFun zero ⟨j,hj⟩

private theorem minor_read (m : Minor U V) :
    ∃ (P : Set X) (f : I → X), Injective f ∧ (∀ i, f i ∉ P) ∧ pinRead U P f = V := by
  induction m with
  | refl =>
    refine ⟨∅,id,injective_id,fun _ ↦ Set.notMem_empty _,?_⟩
    ext x
    simp [mem_pinRead]
  | project _ S ih =>
    obtain ⟨P,f,inj,off,rfl⟩ := ih
    refine ⟨P,f ∘ Subtype.val,inj.comp Subtype.val_injective,fun i ↦ off i,?_⟩
    rw [pinRead,pinRead,project,Replication.copies,Replication.copies,← Submodule.map_comp]
    rfl
  | sectionSpace _ S ih =>
    obtain ⟨P,f,inj,off,rfl⟩ := ih
    refine ⟨P ∪ f '' Sᶜ,f ∘ Subtype.val,inj.comp Subtype.val_injective,?_,section_read ..⟩
    rintro i (hit|⟨j,hj,same⟩)
    · exact off i hit
    exact hj ((inj same).symm ▸ i.property)

theorem readMinor :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    ∀ {K X I : Type} [Field K] (U : Submodule K (X → K)) (V : Submodule K (I → K)),
      HasMinor U V ↔ ∃ (P : Set X) (f : I → X),
        Injective f ∧ (∀ i, f i ∉ P) ∧ pinRead U P f = V := by
  intro K X I _ U V
  constructor
  · rintro ⟨J,W,m,e,rfl⟩
    obtain ⟨P,f,inj,off,rfl⟩ := minor_read m
    exact ⟨P,f ∘ e,inj.comp e.injective,fun i ↦ off (e i),(copies_comp _ f e).symm⟩
  rintro ⟨P,f,inj,off,rfl⟩
  let g : I → ↥(Pᶜ : Set X) := fun i ↦ ⟨f i,off i⟩
  have mono : Injective g := fun _ _ eq ↦ inj (congrArg Subtype.val eq)
  have eq : Replication.copies (sectionSpace U Pᶜ) g = pinRead U P f := by
    rw [sectionSpace,compl_compl,project,Replication.copies,← Submodule.map_comp]
    rfl
  rw [← eq]
  exact (Minor.refl.has.sectionSpace Pᶜ).read_inj mono

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Grid exclusion with pinned or free labels

Each grid edge is detected both by a vertex potential and by a unit
square boundary. Thus a grid minor in either polarity cannot use a
pinned label as one of its retained coordinates.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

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

theorem gridLive :
    open Finset Matrix Module Function Mark in
    open scoped Classical in
    ∀ n : ℕ, ∀ e : Edge n, (∃ x ∈ gradient n, x e ≠ 0) ∧ (∃ y ∈ dual (gradient n), y e ≠ 0) := by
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

theorem paddedExclusion :
    open Finset Matrix Module Function Mark in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (D : Set E), OmitBoth n U →
      OmitBoth n (center U D) ∧ OmitBoth n (free U D) := by
  intro E _ n U D excluded
  exact ⟨omit_center excluded D,(omit_center excluded.dual D).dual⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Point growth bounds the number of spanning layers

After normalizing the bottom rank, pin one label from the next layer.
The resulting ladder has the same bottom rank and one fewer step, but
its bottom contains at least one more point.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Mark Block Relations
open scoped Classical

namespace Height

theorem count (growth : (
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (P Q : Set E),
      OmitBoth n U → Layer U P Q → (n+1)^2 ≤ rk U Q →
      ∃ e ∈ Q \ P, pts U P < pts (center U {e}) Q)) {E : Type} [Fintype E] {n t : ℕ}
    {U : Space E} {F : ℕ → Set E} (excluded : OmitBoth n U) (lad : Ladder U F t)
    (dim : rk U (F 0) = (n+1)^2) : pts U (F 0) + t ≤ 2 ^ ((n+1)^2) := by
  induction t generalizing U F with
  | zero =>
    rw [add_zero,← dim]
    exact pts_le_pow U _
  | succ t ih =>
    have layer := lad.step 0 (Nat.succ_pos _)
    have rise : rk U (F 1) = (n+1)^2 + 1 := layer.rise.trans (by rw [dim])
    obtain ⟨e,he,more⟩ := growth n U (F 0) (F 1) excluded layer (by omega)
    have live : rk U {e} = 1 := rank_one_iff.mpr fun loop ↦
      he.2 (layer.low.contains_hull (Set.empty_subset _) loop)
    have hit : {e} ⊆ F 1 := Set.singleton_subset_iff.mpr he.1
    have rank := pinned_rank U hit
    have next : Ladder U (fun j ↦ F (1+j)) t := tail (i := 1) lad (by omega)
    have total := ih (paddedExclusion n U {e} excluded).1 (pinned next hit)
      (show rk (center U {e}) (F 1) = (n+1)^2 by omega)
    change pts (center U {e}) (F 1) + t ≤ _ at total
    omega

end Height

theorem layerBound_of_growth (h : (
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (P Q : Set E),
      OmitBoth n U → Layer U P Q → (n+1)^2 ≤ rk U Q →
      ∃ e ∈ Q \ P, pts U P < pts (center U {e}) Q)) :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (F : ℕ → Set E) (t : ℕ),
      OmitBoth n U → Ladder U F t → (n+1)^2 ≤ rk U (F 0) → t ≤ 2 ^ ((n+1)^2) := by
  intro E _ n U F t excluded lad low
  obtain ⟨D,sub,rank⟩ := Height.normalize U (F 0) low
  exact (Nat.le_add_left ..).trans (Height.count h (paddedExclusion n U D excluded).1
    (Height.pinned lad sub) rank)

theorem goodLimit_of_bound (h : (
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (F : ℕ → Set E) (t : ℕ),
      OmitBoth n U → Ladder U F t → (n+1)^2 ≤ rk U (F 0) → t ≤ 2 ^ ((n+1)^2))) :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (P : Set E),
      OmitBoth n U → Good U P → rk U P ≤ (n+1)^2 + 2 ^ ((n+1)^2) := by
  rintro E _ n U P excluded ⟨F,t,lad,start,rfl⟩
  have dim := (Height.at_index lad le_rfl).2.2
  let b := (n+1)^2
  by_cases le : b-1 ≤ t
  · have low := (Height.at_index lad le).2.2
    have limit := h n U _ _ excluded (Height.tail lad le)
      (show b ≤ rk U (F (b-1)) by omega)
    have pos : 0 < (n+1)^2 := by positivity
    unfold b at limit le
    omega
  unfold b at le
  rw [dim, start]
  exact (show 1 + t ≤ (n+1)^2 by omega).trans (Nat.le_add_right ..)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Iterating the heavy hyperplane step

The recursive pins lie inside the hyperplane, so they preserve the
spanning layer connecting that hyperplane to the original flat.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block

private theorem append_top {E : Type} {U : Space E} {G : ℕ → Set E} {t b : ℕ}
    {F : Set E} (lad : Ladder U G t) (low : b ≤ rk U (G 0)) (top : Layer U (G t) F) :
    ∃ G' : ℕ → Set E, Ladder U G' (t+1) ∧ b ≤ rk U (G' 0) ∧ G' (t+1) = F := by
  let G' (i : ℕ) := if i ≤ t then G i else F
  have eq (i : ℕ) (hi : i ≤ t) : G' i = G i := ite_eq_left hi
  have last : G' (t+1) = F := ite_eq_right (by omega)
  refine ⟨G',⟨?_,?_⟩,?_,last⟩
  · rw [eq 0 (Nat.zero_le _)]
    exact lad.start
  · intro i hi
    rw [eq i (by omega)]
    by_cases old : i < t
    · rw [eq (i+1) old]
      exact lad.step i old
    have : i = t := by omega
    rw [this,last]
    exact top
  · rw [eq 0 (Nat.zero_le _)]
    exact low

theorem tall_of_layer (h : (
    open Finset Matrix Module Binary Function in
    open scoped Classical in
    ∀ (n a k : ℕ), 4 ≤ n → 2 ≤ k →
      ∀ {E : Type} [Fintype E] (U : Space E) (F : Set E),
        OmitBoth n U → Flat U F → pts U F ≤ a * rk U F →
        0 < rk U F → Heavy U F k →
        ∃ (J H : Set E), J ⊆ H ∧ Layer (center U J) H F ∧ Heavy (center U J) H k ∧
          rk U F ≤ k * (1 + 2 ^ (2*a*k) * rk (center U J) H))) :
    open Finset Matrix Module Binary Function in
    open scoped Classical in
    ∀ n k a t : ℕ, 4 ≤ n → 2 ≤ k →
      (∀ {E : Type} [Fintype E] (U : Space E), OmitBoth n U →
        ∀ H, pts U H ≤ a * rk U H) →
      ∃ r : ℕ, ∀ {E : Type} [Fintype E] (U : Space E) (F : Set E),
        OmitBoth n U → Flat U F → Heavy U F k → r ≤ rk U F →
        ∃ J ⊆ F, ∃ G : ℕ → Set E, Ladder (center U J) G t ∧
          (n+1)^2 ≤ rk (center U J) (G 0) ∧ G t = F := by
  intro n k a t hn hk sparse
  induction t with
  | zero =>
    refine ⟨(n+1)^2,?_⟩
    intro E _ U F _ flat _ rank
    refine ⟨∅,Set.empty_subset _,fun _ ↦ F,?_⟩
    have eq : center U ∅ = U := by ext; simp [Wing.mem_center_iff]
    rw [eq]
    exact ⟨⟨flat,fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩,rank,rfl⟩
  | succ t ih =>
    obtain ⟨r,ih⟩ := ih
    refine ⟨k * (1 + 2 ^ (2*a*k) * r) + 1,?_⟩
    intro E _ U F omitBoth flat heavy rank
    obtain ⟨J,H,sub,step,next,estimate⟩ := h n a k hn hk U F omitBoth flat
      (sparse U omitBoth F) (by omega) heavy
    have large : r ≤ rk (center U J) H := by
      by_contra! small
      have le := Nat.mul_le_mul_left k
        (Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ (2*a*k)) small.le) 1)
      exact (Nat.not_succ_le_self _) (rank.trans (estimate.trans le))
    obtain ⟨I,inside,G,lad,low,top⟩ := ih (center U J) H
      (paddedExclusion n U J omitBoth).1 step.low next large
    have eq : center U (J ∪ I) = center (center U J) I := by
      ext x
      simp only [Wing.mem_center_iff, Set.mem_union]
      grind
    refine ⟨J ∪ I,(Set.union_subset sub inside).trans step.sub,?_⟩
    rw [eq]
    exact append_top lad low (by rw [top]; exact Height.pinned_layer step inside)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Lifting a minor across a change of shore

Partition the output labels by the shore supplying their coordinates.
The two lists of outputs can be joined precisely when their boundary
traces agree. Replacing the first list therefore preserves the minor.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Function
open scoped Classical

namespace Lift

variable {K X Y Z I : Type} [Field K] {H : Set I} {f : I → X ⊕ Y}
    {g : H → X} {h : ↥(Hᶜ : Set I) → Y}

theorem read_iff (A : Trace.Side K X Z) (B : Trace.Side K Y Z) (P : Set (X ⊕ Y))
    (left : ∀ i : H, f i = .inl (g i)) (right : ∀ i : ↥(Hᶜ : Set I), f i = .inr (h i))
    (x : I → K) : x ∈ pinRead (Trace.glue A B) P f ↔
      ∃ z, (x ∘ Subtype.val, z) ∈ outputs A (Sum.inl ⁻¹' P) g ∧
        (x ∘ Subtype.val, z) ∈ outputs B (Sum.inr ⁻¹' P) h := by
  rw [mem_pinRead]
  constructor
  · rintro ⟨w,hw,pin,rfl⟩
    obtain ⟨ha,hb,eq⟩ := Trace.mem_glue.mp hw
    refine ⟨_,⟨_,ha,fun i hi ↦ pin (.inl i) hi,?_,rfl⟩,
      ⟨_,hb,fun i hi ↦ pin (.inr i) hi,?_,eq.symm⟩⟩
    · exact funext fun i ↦ congrArg w (left i).symm
    exact funext fun i ↦ congrArg w (right i).symm
  rintro ⟨z,⟨a,ha,za,ra,ta⟩,⟨b,hb,zb,rb,tb⟩⟩
  refine ⟨Sum.elim a b,Trace.mem_glue_elim.mpr ⟨ha,hb,ta.trans tb.symm⟩,?_,?_⟩
  · rintro (i|i) hi
    · exact za i hi
    exact zb i hi
  funext i
  by_cases hi : i ∈ H
  · rw [comp_apply,left ⟨i,hi⟩]
    exact congrFun ra ⟨i,hi⟩
  rw [comp_apply,right ⟨i,hi⟩]
  exact congrFun rb ⟨i,hi⟩

theorem join (g : H → X) (h : ↥(Hᶜ : Set I) → Y) (ig : Injective g) (ih : Injective h) :
    ∃ f : I → X ⊕ Y, Injective f ∧ (∀ i : H, f i = .inl (g i)) ∧
      ∀ i : ↥(Hᶜ : Set I), f i = .inr (h i) := by
  let f (i : I) : X ⊕ Y := if hi : i ∈ H then .inl (g ⟨i,hi⟩) else .inr (h ⟨i,hi⟩)
  have left (i : H) : f i = .inl (g i) := dite_eq_left i.property
  have right (i : ↥(Hᶜ : Set I)) : f i = .inr (h i) := dite_eq_right i.property
  refine ⟨f,?_,left,right⟩
  intro i j eq
  by_cases hi : i ∈ H <;> by_cases hj : j ∈ H
  · rw [left ⟨i,hi⟩,left ⟨j,hj⟩] at eq
    exact congrArg Subtype.val (ig (Sum.inl.inj eq))
  · rw [left ⟨i,hi⟩,right ⟨j,hj⟩] at eq
    contradiction
  · rw [right ⟨i,hi⟩,left ⟨j,hj⟩] at eq
    contradiction
  rw [right ⟨i,hi⟩,right ⟨j,hj⟩] at eq
  exact congrArg Subtype.val (ih (Sum.inr.inj eq))

end Lift

theorem liftMinor :
    open Finset Matrix Module Binary Cap Saturation in
    ∀ {K X X' Y Z I : Type} [Field K]
      (A : Trace.Side K X Z) (A' : Trace.Side K X' Z) (B : Trace.Side K Y Z)
      (V : Submodule K (I → K)), (∀ H, minorData I A' H ⊆ minorData I A H) →
        HasMinor (Trace.glue A' B) V → HasMinor (Trace.glue A B) V := by
  intro K X X' Y Z I _ A A' B V sub minor
  obtain ⟨P,f,inj,off,rfl⟩ := (readMinor _ _).mp minor
  let H := f ⁻¹' Set.range (Sum.inl : X' → X' ⊕ Y)
  have l (i : H) : ∃ x, f i = .inl x := by
    obtain ⟨x,eq⟩ := i.property
    exact ⟨x,eq.symm⟩
  have r (i : ↥(Hᶜ : Set I)) : ∃ y, f i = .inr y := by
    cases eq : f i with
    | inl x => exact (i.property ⟨x,eq.symm⟩).elim
    | inr y => exact ⟨y,rfl⟩
  choose g' left using l
  choose h right using r
  have ig' : Injective g' := by
    intro i j eq
    exact Subtype.ext (inj (by rw [left,left,eq]))
  have ih : Injective h := by
    intro i j eq
    exact Subtype.ext (inj (by rw [right,right,eq]))
  have data : outputs A' (Sum.inl ⁻¹' P) g' ∈ minorData I A' H :=
    ⟨_,g',ig',fun i ↦ show Sum.inl (g' i) ∉ P by rw [← left i]; exact off i,rfl⟩
  obtain ⟨R,g,ig,avoid,eq⟩ := sub H data
  obtain ⟨k,ik,lk,rk⟩ := Lift.join g h ig ih
  let Q : Set (X ⊕ Y) := {i | Sum.elim (· ∈ R) (fun y ↦ Sum.inr y ∈ P) i}
  refine (readMinor _ _).mpr ⟨Q,k,ik,?_,?_⟩
  · intro i
    by_cases hi : i ∈ H
    · rw [lk ⟨i,hi⟩]
      exact avoid ⟨i,hi⟩
    rw [rk ⟨i,hi⟩]
    change Sum.inr (h ⟨i,hi⟩) ∉ P
    rw [← right ⟨i,hi⟩]
    exact off i
  ext x
  rw [Lift.read_iff A B Q lk rk,Lift.read_iff A' B P left right,
    show Sum.inl ⁻¹' Q = R from rfl,eq]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Extending a tight cut by a single element

Take a smallest proper tight extension. Intersect a paired cut with
this extension and take the union with the starting cut. Both resulting
cuts are tight. By minimality they must be the two ends of the interval.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Chain

open Binary Relations
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T A B : Set E} {k : ℕ}

theorem uncross (con : Connects U S T k) (ha : Tight U S T k A) (hb : Tight U S T k B) :
    Tight U S T k (A ∪ B) ∧ Tight U S T k (A ∩ B) := by
  have su := ha.1.trans (Set.subset_union_left (t := B))
  have si := Set.subset_inter ha.1 hb.1
  have du : Disjoint (A ∪ B) T := Set.disjoint_union_left.mpr ⟨ha.2.1,hb.2.1⟩
  have di : Disjoint (A ∩ B) T := ha.2.1.mono_left Set.inter_subset_left
  have low := con _ su du
  have low' := con _ si di
  have sum := cutOrder_submodular U A B
  rw [ha.2.2,hb.2.2] at sum
  exact ⟨⟨su,du,by omega⟩,⟨si,di,by omega⟩⟩

theorem start (con : Connects U S T k) (ne : (S ∪ T)ᶜ.Nonempty)
    (pairs : ∀ e ∉ S ∪ T, PairedCuts U S T k e) : Tight U S T k S := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨X,_,tight,_⟩ := pairs x hx
  let F := {B | Tight U S T k B}
  obtain ⟨A,ha,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨X,tight⟩
  change Tight U S T k A at ha
  have sub : A ⊆ S := by
    intro e he
    by_contra no
    have out : e ∉ S ∪ T := fun h ↦ h.elim no (Set.disjoint_left.mp ha.2.1 he)
    obtain ⟨B,miss,hb,_⟩ := pairs e out
    have eq := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (least (A ∩ B) (uncross con ha hb).2)
    exact miss (eq.symm.subset he).2
  exact Set.Subset.antisymm sub ha.1 ▸ ha

theorem advance (con : Connects U S T k) (pairs : ∀ e ∉ S ∪ T, PairedCuts U S T k e)
    (ha : Tight U S T k A) (ne : (A ∪ T)ᶜ.Nonempty) :
    ∃ e ∉ A ∪ T, Tight U S T k (insert e A) := by
  have out (e) (he : e ∉ A ∪ T) : e ∉ S ∪ T :=
    fun h ↦ he (h.imp_left (fun hx ↦ ha.1 hx))
  let F := {B : Set E | Tight U S T k B ∧ A ⊆ B ∧ ¬ B ⊆ A}
  have some : F.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨X,_,_,endX⟩ := pairs x (out x hx)
    exact ⟨_,(uncross con ha endX).1,Set.subset_union_left,
      fun sub ↦ hx (.inl (sub (.inr (Set.mem_insert _ _))))⟩
  obtain ⟨B,⟨hb,ab,strict⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite some
  obtain ⟨e,eb,ea⟩ := Set.not_subset.mp strict
  have ext : e ∉ A ∪ T := fun h ↦ h.elim ea (Set.disjoint_left.mp hb.2.1 eb)
  obtain ⟨C,off,hc,plus⟩ := pairs e (out e ext)
  have before : B ∩ C ⊆ A := by
    by_contra no
    have mem : A ∪ (B ∩ C) ∈ F :=
      ⟨(uncross con ha (uncross con hb hc).2).1,Set.subset_union_left,
        fun sub ↦ no (Set.subset_union_right.trans sub)⟩
    have eq := Set.eq_of_subset_of_ncard_le
      (Set.union_subset ab Set.inter_subset_left) (least _ mem)
    exact off (((eq.symm.subset eb).resolve_left ea).2)
  have after : A ∪ (B ∩ insert e C) = insert e A := by
    apply Set.Subset.antisymm
    · rintro x (xa|⟨xb,hx|xc⟩)
      · exact .inr xa
      · exact .inl hx
      exact .inr (before ⟨xb,xc⟩)
    exact Set.insert_subset (.inr ⟨eb,.inl rfl⟩) Set.subset_union_left
  exact ⟨e,ext,after ▸ (uncross con ha (uncross con hb plus).2).1⟩

end GroupOptimization.DeltaModularIP.Shared.Grid.Chain

/-! # Numbering the exterior along a chain of tight cuts -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations
open scoped Classical

namespace Chain

variable {E : Type} {U : Space E} {S T A : Set E} {k : ℕ}

private theorem prepend {e : E} (f : E → ℕ) (inj : Set.InjOn f (insert e A ∪ T)ᶜ)
    (cuts : ∀ i, Tight U S T k (prefixSet (insert e A) T f i)) (ha : Tight U S T k A)
    (out : e ∉ A ∪ T) :
    ∃ g : E → ℕ, Set.InjOn g (A ∪ T)ᶜ ∧ ∀ i, Tight U S T k (prefixSet A T g i) := by
  let g (x) := if x = e then 0 else f x + 1
  have later {x} (hx : x ∉ A ∪ T) (ne : x ≠ e) : x ∉ insert e A ∪ T := by
    rintro ((eq|xa)|xt)
    · exact ne eq
    · exact hx (.inl xa)
    exact hx (.inr xt)
  refine ⟨g,?_,?_⟩
  · intro x hx y hy eq
    by_cases xe : x = e <;> by_cases ye : y = e
    · exact xe.trans ye.symm
    · simp [g,xe,ye] at eq
    · simp [g,xe,ye] at eq
    exact inj (later hx xe) (later hy ye) (by simpa [g,xe,ye] using eq)
  rintro (_|i)
  · simpa [prefixSet] using ha
  have eq : prefixSet A T g (i+1) = prefixSet (insert e A) T f i := by
    ext x
    by_cases xe : x = e
    · subst x
      simp [prefixSet,g]
      exact .inr ⟨fun h ↦ out (.inl h),fun h ↦ out (.inr h)⟩
    simp [prefixSet,g,xe]
  rw [eq]
  exact cuts i

private theorem number [Fintype E] (con : Connects U S T k)
    (pairs : ∀ e ∉ S ∪ T, PairedCuts U S T k e) (A : Set E) (ha : Tight U S T k A) :
    ∃ g : E → ℕ, Set.InjOn g (A ∪ T)ᶜ ∧ ∀ i, Tight U S T k (prefixSet A T g i) := by
  rcases (A ∪ T)ᶜ.eq_empty_or_nonempty with empty|ne
  · refine ⟨fun _ ↦ 0,by simp [empty],fun i ↦ ?_⟩
    have eq : prefixSet A T (fun _ ↦ 0) i = A := by
      apply Set.union_eq_self_of_subset_right
      exact fun x hx ↦ (Set.notMem_empty x (empty.subset hx.1)).elim
    rwa [eq]
  obtain ⟨e,off,step⟩ := advance con pairs ha ne
  have less : (insert e A ∪ T)ᶜ.ncard < (A ∪ T)ᶜ.ncard := by
    refine Set.ncard_lt_ncard ?_
    refine ⟨Set.compl_subset_compl.mpr (Set.union_subset_union_left T (Set.subset_insert e A)),?_⟩
    exact fun sub ↦ sub off (.inl (Set.mem_insert _ _))
  obtain ⟨f,inj,cuts⟩ := number con pairs (insert e A) step
  exact prepend f inj cuts ha off
termination_by (A ∪ T)ᶜ.ncard
decreasing_by assumption

end Chain

theorem chainCuts :
    open Finset Matrix Module Binary Function Mark Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (k : ℕ),
      Disjoint S T → Connects U S T k →
      (S ∪ T)ᶜ.Nonempty → (∀ e ∉ S ∪ T, PairedCuts U S T k e) → OrderedCuts U S T k := by
  intro E _ U S T k _ con ne pairs
  exact Chain.number con pairs S (Chain.start con ne pairs)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Selecting labels to represent a shore

Choose as many labels in a shore as possible subject to the cut order
of each subset bounding the number chosen there. Each label lies in a
tight subset, since otherwise it could be added. Tight subsets are
closed under union, so the shore itself is tight.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Many

open Binary
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {U : Submodule K (E → K)}
    {X Z : Set E}

theorem order_le (U : Submodule K (E → K)) (X : Set E) : cutOrder U X ≤ X.ncard := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact cutOrder_le_card U X

def Fits (U : Submodule K (E → K)) (X Z : Set E) :=
  ∀ A ⊆ X, (Z ∩ A).ncard ≤ cutOrder U A

private theorem tight_union (fit : Fits U X Z) {A B : Set E} (ha : A ⊆ X) (hb : B ⊆ X)
    (ta : (Z ∩ A).ncard = cutOrder U A) (tb : (Z ∩ B).ncard = cutOrder U B) :
    (Z ∩ (A ∪ B)).ncard = cutOrder U (A ∪ B) := by
  have le := fit (A ∩ B) (Set.inter_subset_left.trans ha)
  have sum := Set.ncard_union_add_ncard_inter (Z ∩ A) (Z ∩ B)
  rw [← Set.inter_union_distrib_left,
    show (Z ∩ A) ∩ (Z ∩ B) = Z ∩ (A ∩ B) by ext; simp; tauto] at sum
  have sub := cutOrder_submodular U A B
  exact le_antisymm (fit _ (Set.union_subset ha hb)) (by omega)

private theorem tight_cover (fit : Fits U X Z)
    (maximal : ∀ x ∈ X, x ∉ Z → ¬ Fits U X (insert x Z)) (x : E) (hx : x ∈ X) :
    ∃ A ⊆ X, x ∈ A ∧ (Z ∩ A).ncard = cutOrder U A := by
  by_cases hit : x ∈ Z
  · have sub := Set.singleton_subset_iff.mpr hx
    refine ⟨{x},sub,rfl,le_antisymm (fit _ sub) ?_⟩
    rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hit)]
    exact order_le U _
  have bad := maximal x hx hit
  unfold Fits at bad
  push Not at bad
  obtain ⟨A,sub,lt⟩ := bad
  have inside : x ∈ A := by
    by_contra off
    have eq : insert x Z ∩ A = Z ∩ A := by
      ext y
      simp only [Set.mem_inter_iff,Set.mem_insert_iff]
      grind
    rw [eq] at lt
    exact lt.not_ge (fit A sub)
  have eq : insert x Z ∩ A = insert x (Z ∩ A) := by
    ext y
    simp only [Set.mem_inter_iff,Set.mem_insert_iff]
    grind
  rw [eq] at lt
  have bound := Set.ncard_insert_le x (Z ∩ A)
  exact ⟨A,sub,inside,le_antisymm (fit A sub) (by omega)⟩

theorem representatives (U : Submodule K (E → K)) (X : Set E) :
    ∃ Z ⊆ X, Z.ncard = cutOrder U X ∧ Fits U X Z := by
  let F := {Z : Set E | Z ⊆ X ∧ Fits U X Z}
  have empty : ∅ ∈ F := ⟨Set.empty_subset _,fun _ _ ↦ by simp⟩
  obtain ⟨Z,⟨sub,fit⟩,best⟩ := Set.exists_max_image F Set.ncard F.toFinite ⟨_,empty⟩
  have maximal (x) (hx : x ∈ X) (off : x ∉ Z) : ¬ Fits U X (insert x Z) := by
    intro ok
    have le := best _ ⟨Set.insert_subset hx sub,ok⟩
    rw [Set.ncard_insert_of_notMem off] at le
    omega
  let G := {A : Set E | A ⊆ X ∧ (Z ∩ A).ncard = cutOrder U A}
  have zero : ∅ ∈ G := ⟨Set.empty_subset _,by simp⟩
  obtain ⟨A,⟨ax,ta⟩,big⟩ := Set.exists_max_image G Set.ncard G.toFinite ⟨_,zero⟩
  have full : X ⊆ A := by
    intro x hx
    obtain ⟨B,bx,hit,tb⟩ := tight_cover fit maximal x hx
    have le := big _ ⟨Set.union_subset ax bx,tight_union fit ax bx ta tb⟩
    exact (Set.eq_of_subset_of_ncard_le Set.subset_union_left le).symm.subset (.inr hit)
  rw [Set.Subset.antisymm ax full,Set.inter_eq_self_of_subset_left sub] at ta
  exact ⟨Z,sub,ta,fit⟩

end GroupOptimization.DeltaModularIP.Shared.Grid.Many

/-! # Restricting a deficient terminal cut to a shore

Fill the remaining terminal slots with labels inside the shore. The
outside representatives pay for the part of the order lost by restricting
the cut. A deficient cut must meet the shore on both sides.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Many

open Binary
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {U : Submodule K (E → K)}
    {X Z Y P : Set E} {m : ℕ}

private theorem child (zx : Z ⊆ Xᶜ) (size : Z.ncard = cutOrder U X) (fit : Fits U Xᶜ Z)
    (yx : Y ⊆ X) (count : (Z ∪ Y).ncard = m)
    (left : cutOrder U P < ((Z ∪ Y) ∩ P).ncard)
    (right : cutOrder U P < ((Z ∪ Y) \ P).ncard) :
    (X ∩ P).Nonempty ∧ cutOrder U (X ∩ P) ≤ m := by
  constructor
  · by_contra empty
    have sub : P ⊆ Xᶜ := fun x hx hit ↦ empty ⟨x,hit,hx⟩
    have small : (Z ∪ Y) ∩ P ⊆ Z ∩ P := by
      rintro x ⟨hz|hy,hp⟩
      · exact ⟨hz,hp⟩
      exact (sub hp (yx hy)).elim
    exact left.not_ge ((Set.ncard_le_ncard small).trans (fit P sub))
  have rem : Z \ P ⊆ Z ∩ (X ∪ P)ᶜ := by
    rintro x ⟨hz,hp⟩
    exact ⟨hz,fun h ↦ h.elim (zx hz) hp⟩
  have low := (Set.ncard_le_ncard rem).trans (fit _ (Set.compl_subset_compl.mpr Set.subset_union_left))
  rw [cutOrder_compl] at low
  have high : (Z ∩ P).ncard ≤ ((Z ∪ Y) ∩ P).ncard :=
    Set.ncard_le_ncard (fun _ h ↦ ⟨.inl h.1,h.2⟩)
  have zsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard Z P
  have tsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Z ∪ Y) P
  have submod := cutOrder_submodular U X P
  omega

theorem split (no : ∀ T : Set E, Nat.card T = m → ¬ FullyLinked U T)
    (large : m < X.ncard) (small : cutOrder U X ≤ m) :
    ∃ P : Set E, (X ∩ P).Nonempty ∧ (X ∩ Pᶜ).Nonempty ∧
      cutOrder U (X ∩ P) ≤ m ∧ cutOrder U (X ∩ Pᶜ) ≤ m := by
  obtain ⟨Z,zx,size,fit⟩ := representatives U Xᶜ
  rw [cutOrder_compl] at size
  obtain ⟨Y,yx,card⟩ := Set.exists_subset_card_eq
    (show m - Z.ncard ≤ X.ncard by omega)
  have dis : Disjoint Z Y := Set.disjoint_left.mpr fun _ hz hy ↦ zx hz (yx hy)
  have count : (Z ∪ Y).ncard = m := by rw [Set.ncard_union_eq dis,card]; omega
  have bad := no (Z ∪ Y) (by rw [Nat.card_coe_set_eq,count])
  unfold FullyLinked at bad
  push Not at bad
  obtain ⟨P,lt⟩ := bad
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,lt_min_iff] at lt
  obtain ⟨l,lc⟩ := child zx size fit yx count lt.1 lt.2
  have other : (Z ∪ Y) \ Pᶜ = (Z ∪ Y) ∩ P := by
    ext x
    simp
  obtain ⟨r,rc⟩ := child (P := Pᶜ) zx size fit yx count
    (by rw [cutOrder_compl]; exact lt.2) (by rw [cutOrder_compl,other]; exact lt.1)
  exact ⟨P,l,r,lc,rc⟩

end GroupOptimization.DeltaModularIP.Shared.Grid.Many

/-! # Fully linked sets at unbounded width

In the absence of a fully linked set, recursively split every large
shore while keeping the order bound. Small shores can be split freely.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary
open scoped Classical

namespace Many

variable {E K : Type} [Field K] [Fintype E] {U : Submodule K (E → K)} {m : ℕ}

private theorem small (U : Submodule K (E → K)) (X : Set E) (size : X.ncard ≤ m) :
    Layout U m X := by
  induction X, Set.toFinite X using Set.Finite.induction_on with
  | empty => exact .leaf (by simp) (by simp)
  | @insert x X hx _ ih =>
    have left := (order_le U {x}).trans ((Set.ncard_le_ncard
      (Set.singleton_subset_iff.mpr (Set.mem_insert x X))).trans size)
    have right := ih ((Set.ncard_le_ncard (Set.subset_insert x X)).trans size)
    have top := (order_le U _).trans size
    rw [← Set.singleton_union] at top ⊢
    exact .fork (Set.disjoint_singleton_left.mpr hx) (.leaf (by simp) left) right top

theorem layout (no : ∀ T : Set E, Nat.card T = m → ¬ FullyLinked U T)
    (X : Set E) (bound : cutOrder U X ≤ m) : Layout U m X := by
  by_cases size : X.ncard ≤ m
  · exact small U X size
  obtain ⟨P,⟨a,ax,ap⟩,⟨b,bx,bp⟩,lc,rc⟩ := split no (lt_of_not_ge size) bound
  have smallerL : (X ∩ P).ncard < X.ncard :=
    Set.ncard_lt_ncard ⟨Set.inter_subset_left,fun le ↦ bp (le bx).2⟩
  have smallerR : (X ∩ Pᶜ).ncard < X.ncard :=
    Set.ncard_lt_ncard ⟨Set.inter_subset_left,fun le ↦ (le ax).2 ap⟩
  have left := layout no _ lc
  have right := layout no _ rc
  have dis : Disjoint (X ∩ P) (X ∩ Pᶜ) :=
    Set.disjoint_left.mpr fun _ h k ↦ k.2 h.2
  have eq : (X ∩ P) ∪ (X ∩ Pᶜ) = X := by
    rw [← Set.inter_union_distrib_left,Set.union_compl_self,Set.inter_univ]
  exact eq ▸ Layout.fork dis left right (by rw [eq]; exact bound)
termination_by X.ncard
decreasing_by all_goals assumption

end Many

theorem manyTerminals :
    open Finset Matrix Module Function Cap Saturation in
    ∀ {K E : Type} [Field K] [Fintype E] (U : Submodule K (E → K)) (m : ℕ),
      4 ≤ m → m < branchWidth U → ∃ T : Set E, Nat.card T = m ∧ FullyLinked U T := by
  intro K E _ _ U m _ high
  by_contra! no
  exact high.not_ge (branchWidth_le_of_layout (Many.layout no Set.univ (by simp)))

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # A tight ordering, allowing isolated labels when the terminal sets are bases of the cut -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

theorem paddedOrder :
    ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (k : ℕ),
      Disjoint S T → Connects U S T k → S.ncard = k → T.ncard = k →
      (∀ e ∉ S ∪ T, cutOrder U {e} = 0 ∨
        ¬ Connects (center U {e}) S T k ∨ ¬ Connects (free U {e}) S T k) →
        OrderedCuts U S T k := by
  intro E _ U S T k off con size _ critical
  have eq : cutOrder U S = k :=
    le_antisymm ((Many.order_le U S).trans_eq size) (con S Set.Subset.rfl off)
  have tight : Tight U S T k S := ⟨Set.Subset.rfl,off,eq⟩
  rcases (S ∪ T)ᶜ.eq_empty_or_nonempty with empty|ext
  · refine ⟨fun _ ↦ 0,by simp [empty],fun i ↦ ?_⟩
    have eq' : prefixSet S T (fun _ ↦ 0) i = S :=
      Set.union_eq_self_of_subset_right fun x hx ↦ (Set.notMem_empty x (empty.subset hx.1)).elim
    rwa [eq']
  apply chainCuts U S T k off con ext
  intro e he
  rcases critical e he with zero|bad
  · have dis : Disjoint (insert e S) T :=
      Set.disjoint_insert_left.mpr ⟨fun h ↦ he (.inr h),off⟩
    refine ⟨S,fun h ↦ he (.inl h),tight,Set.subset_insert _ _,dis,?_⟩
    have lo := con _ (Set.subset_insert e S) dis
    have hi := cutOrder_union_le U {e} S
    rw [Set.singleton_union] at hi
    omega
  exact tightStep U S T k e off con he bad

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # The common basis extension of a prepared bundle -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y C : Set E} {P : Set (Set E)} {t : ℕ}

/-- Contracting a common basis extension leaves the two terminals spanning
the same space of dimension equal to the terminal size. -/
theorem common_capacity (off : Disjoint (X ∪ Y) C)
    (first : IsBasis U (X ∪ C)) (last : IsBasis U (Y ∪ C)) :
    capacity U X Y C = X.ncard := by
  have ind := Capacity.sub_ind first.1 (show C ⊆ X ∪ C from Set.subset_union_right)
  have left := first.1
  rw [Set.ncard_union_eq (off.mono_left Set.subset_union_left)] at left
  have span : rk U (Y ∪ C) = rk U Set.univ := last.2
  have both := Linking.mono U (show Y ∪ C ⊆ X ∪ Y ∪ C from
    Set.union_subset_union_left _ Set.subset_union_right)
  have bound := Linking.mono U (Set.subset_univ (X ∪ Y ∪ C))
  have := Outside.pin_rank U C X
  have := Outside.pin_rank U C Y
  have := Outside.pin_rank U C (X ∪ Y)
  unfold capacity overlap
  omega

/-- Each extension label can be pinned. Every exterior nonmember can be
deleted and leaves a whole basis. Preparedness therefore fixes the extension. -/
theorem Prepared.extension_eq (p : Prepared U X Y P t) (off : Disjoint (X ∪ Y) C)
    (first : IsBasis U (X ∪ C)) (last : IsBasis U (Y ∪ C)) :
    C = ordinary X Y P := by
  have cap := (common_capacity off first last).trans p.left
  apply Set.Subset.antisymm
  · intro e he
    rintro (xy|strand)
    · exact Set.disjoint_left.mp off xy he
    apply p.pin e strand
    have con := Capacity.connects_overlap (center U C) X Y
    rw [show overlap (center U C) X Y = t from cap] at con
    have same : center (center U {e}) C = center U C := by
      rw [← center_union,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr he)]
    exact Connects.unpin (J := C) (by rwa [same])
  intro e he
  by_contra miss
  have absent : e ∉ X ∪ Y ∪ C := fun m ↦ m.elim (fun xy ↦ he (.inl xy)) miss
  have dis : Disjoint (X ∪ Y ∪ C) {e} := Set.disjoint_singleton_right.mpr absent
  have con := connects_capacity (free U {e}) X Y C
  rw [Sample.retained_capacity U dis,cap] at con
  have sub : X ∪ C ⊆ {e}ᶜ := fun _ h ↦ Set.disjoint_left.mp dis
    (Set.union_subset_union_left _ Set.subset_union_left h)
  exact (p.drop e he con).not_ge ((show rk U (X ∪ C) = rk U Set.univ from first.2).symm.trans_le
    (Linking.mono U sub))

theorem Prepared.bases (p : Prepared U X Y P t) :
    IsBasis U (X ∪ ordinary X Y P) ∧ IsBasis U (Y ∪ ordinary X Y P) := by
  obtain ⟨C,off,ix,iy,sx,sy⟩ := commonBasis U X Y p.sep (p.left.trans p.right.symm)
    (by rw [p.left]; exact p.link)
  have first : IsBasis U (X ∪ C) := ⟨ix,by rw [Spans,rank_univ,sx]⟩
  have last : IsBasis U (Y ∪ C) := ⟨iy,by rw [Spans,rank_univ,sy]⟩
  rw [← p.extension_eq off first last]
  exact ⟨first,last⟩

theorem prepareOrder :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ),
      Prepared U X Y P t → ∃ f, BasisOrder U X Y P t f := by
  intro E _ U X Y P t p
  obtain ⟨first,last⟩ := p.bases
  suffices OrderedCuts U X Y t by
    obtain ⟨f,inj,tight⟩ := this
    exact ⟨f,p.toLinkedBundle,first,last,inj,tight⟩
  apply paddedOrder U X Y t p.sep p.link p.left p.right
  intro e he
  by_cases mem : e ∈ ⋃₀ P
  · exact Or.inr (Or.inl (p.pin e mem))
  by_cases con : Connects (free U {e}) X Y t
  · left
    have low := p.drop e (fun h ↦ h.elim he mem) con
    have one := Capacity.card U {e}
    rw [Set.ncard_singleton] at one
    have eq : cutOrder U {e} + rk U Set.univ = rk U {e} + rk U {e}ᶜ := by
      rw [rank_univ]
      exact cutOrder_add_finrank U _
    omega
  exact Or.inr (Or.inr con)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Spanning both shores of a tight prefix by the corresponding basis labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y S R : Set E}
    {P : Set (Set E)} {t : ℕ} {f : E → ℕ}

/-- The two independent sets on a tight cut have total size equal to the
sum of the two ranks. Thus both lower bounds are attained. -/
theorem BasisOrder.rank_split (b : BasisOrder U X Y P t f) (tight : Tight U X Y t S) :
    let R := ordinary X Y P
    rk U (X ∪ (R ∩ S)) = rk U S ∧ rk U (Y ∪ (R \ S)) = rk U Sᶜ := by
  let R := ordinary X Y P
  have left : Disjoint X R := Set.disjoint_left.mpr fun _ x r ↦ r (.inl (.inl x))
  have right : Disjoint Y R := Set.disjoint_left.mpr fun _ y r ↦ r (.inl (.inr y))
  have first : rk U (X ∪ R) = (X ∪ R).ncard := b.first.1
  have total : rk U (X ∪ R) = rk U Set.univ := b.first.2
  have last : rk U (Y ∪ R) = (Y ∪ R).ncard := b.last.1
  have l := Capacity.sub_ind first (Set.union_subset_union_right X
    (show R ∩ S ⊆ R from Set.inter_subset_left))
  have r := Capacity.sub_ind last (Set.union_subset_union_right Y
    (show R \ S ⊆ R from Set.sdiff_subset))
  have lsub : X ∪ (R ∩ S) ⊆ S := Set.union_subset tight.1 Set.inter_subset_right
  have rsub : Y ∪ (R \ S) ⊆ Sᶜ :=
    Set.union_subset (fun _ y ↦ Set.disjoint_left.mp tight.2.1.symm y) (fun _ h ↦ h.2)
  have cut : cutOrder U S + rk U Set.univ = rk U S + rk U Sᶜ := by
    rw [rank_univ]
    exact cutOrder_add_finrank U _
  rw [tight.2.2] at cut
  rw [Set.ncard_union_eq left,b.left] at first
  rw [Set.ncard_union_eq (left.mono_right Set.inter_subset_left),b.left] at l
  rw [Set.ncard_union_eq (right.mono_right Set.sdiff_subset),b.right] at r
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard R S
  have := Linking.mono U lsub
  have := Linking.mono U rsub
  change rk U (X ∪ (R ∩ S)) = rk U S ∧ rk U (Y ∪ (R \ S)) = rk U Sᶜ
  omega

theorem spanPrefix :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) (f : E → ℕ),
      BasisOrder U X Y P t f → ∀ i,
      let S := prefixSet X Y f i
      let R := ordinary X Y P
      S ⊆ hull U (X ∪ (R ∩ S)) ∧ Sᶜ ⊆ hull U (Y ∪ (R \ S)) := by
  intro E _ U X Y P t f b i
  have tight := b.tight i
  obtain ⟨left,right⟩ := b.rank_split tight
  have span {A B : Set E} (eq : rk U A = rk U B) (inc : A ⊆ B) : B ⊆ hull U A := by
    intro e he
    exact le_antisymm ((Linking.mono U (Set.insert_subset he inc)).trans_eq eq.symm)
      (Linking.mono U (Set.subset_insert _ _))
  exact ⟨span left (Set.union_subset tight.1 Set.inter_subset_right),
    span right (Set.union_subset (fun _ y ↦ Set.disjoint_left.mp tight.2.1.symm y)
      (fun _ h ↦ h.2))⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Reading words on a coordinate basis -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {B : Set E} {w : E → Bits E}

theorem IsBasis.unique (h : IsBasis U B) {x y : Bits E} (hx : x ∈ U) (hy : y ∈ U)
    (same : ∀ i ∈ B, x i = y i) : x = y := by
  have pin : x - y ∈ center U B := by
    refine ⟨U.sub_mem hx hy,LinearMap.mem_ker.mpr ?_⟩
    funext i
    exact sub_eq_zero.mpr (same i i.property)
  funext e
  have mem : e ∈ hull U B := by
    have top : rk U B = rk U Set.univ := h.2
    exact le_antisymm ((Linking.mono U (Set.subset_univ (insert e B))).trans_eq top.symm)
      (Linking.mono U (Set.subset_insert e B))
  exact sub_eq_zero.mp ((mem_hull U B e).mp mem _ pin)

theorem IsBasis.axes (h : IsBasis U B) : ∃ w, Axes U B w := by
  have full : project U B = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact h.1
  have lift (r : E) : ∃ x ∈ U, restrictCoords (ZMod 2) B x =
      fun i ↦ if i.val = r then 1 else 0 :=
    mem_project.mp (full.ge Submodule.mem_top)
  choose w mem eval using lift
  exact ⟨w,fun r _ ↦ ⟨mem r,fun i hi ↦ congrFun (eval r) ⟨i,hi⟩⟩⟩

theorem IsBasis.expand (h : IsBasis U B) (axes : Axes U B w) {x : Bits E} (hx : x ∈ U) :
    x = ∑ r ∈ B.toFinset, x r • w r := by
  apply h.unique hx (U.sum_mem fun r hr ↦ U.smul_mem _ (axes r (Set.mem_toFinset.mp hr)).1)
  intro i hi
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)]
  · simp [Pi.smul_apply,(axes i hi).2 i hi]
  intro r hr diff
  rw [Pi.smul_apply,(axes r (Set.mem_toFinset.mp hr)).2 i hi,ite_eq_right diff.symm,smul_zero]

theorem Axes.zero_of_hull (axes : Axes U B w) {S : Set E} {r e : E}
    (hr : r ∈ B) (sub : S ⊆ B) (off : r ∉ S) (mem : e ∈ hull U S) : w r e = 0 := by
  apply (mem_hull U S e).mp mem
  refine ⟨(axes r hr).1,LinearMap.mem_ker.mpr ?_⟩
  funext i
  change w r i = 0
  rw [(axes r hr).2 i (sub i.property),ite_eq_right (show i.val ≠ r from fun eq ↦ off (eq ▸ i.property))]

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Row types and their entries in the ordered basis -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y : Set E} {P : Set (Set E)}
    {t : ℕ} {w v : E → Bits E} {r s e : E} {f : E → ℕ}

namespace Rows

/-- Two ordinary rows agreeing on the last terminal have identical
differences from their corresponding axes in the last basis. -/
theorem difference (b : BasisOrder U X Y P t f)
    (a : Axes U (X ∪ ordinary X Y P) w) (c : Axes U (Y ∪ ordinary X Y P) v)
    (hr : r ∈ ordinary X Y P) (hs : s ∈ ordinary X Y P)
    (agree : ∀ i ∈ Y, w r i = w s i) : w r - v r = w s - v s := by
  have wr := a r (.inr hr)
  have ws := a s (.inr hs)
  have vr := c r (.inr hr)
  have vs := c s (.inr hs)
  apply b.last.unique (U.sub_mem wr.1 vr.1) (U.sub_mem ws.1 vs.1)
  rintro i (iy|io)
  · have nr : i ≠ r := fun eq ↦ hr (.inl (.inr (eq ▸ iy)))
    have ns : i ≠ s := fun eq ↦ hs (.inl (.inr (eq ▸ iy)))
    rw [Pi.sub_apply,Pi.sub_apply,agree i iy,vr.2 i (.inl iy),vs.2 i (.inl iy),
      ite_eq_right nr,ite_eq_right ns]
  rw [Pi.sub_apply,Pi.sub_apply,wr.2 i (.inr io),ws.2 i (.inr io),
    vr.2 i (.inr io),vs.2 i (.inr io),sub_self,sub_self]

theorem entry (b : BasisOrder U X Y P t f)
    (a : Axes U (X ∪ ordinary X Y P) w) (c : Axes U (Y ∪ ordinary X Y P) v)
    (hr : r ∈ ordinary X Y P) (he : e ∈ ⋃₀ P) :
    w r e = if f r < f e then (w r - v r) e else 0 := by
  have outside : e ∉ X ∪ Y := fun h ↦ Set.disjoint_left.mp b.off h he
  have regular : r ∉ X ∪ Y := fun h ↦ hr (.inl h)
  have ne : f r ≠ f e := by
    intro same
    have eq := b.inj regular outside same
    exact hr (.inr (eq.symm ▸ he))
  rcases lt_or_gt_of_ne ne with lt | gt
  · have after : e ∈ (prefixSet X Y f (f e))ᶜ :=
      fun h ↦ h.elim (fun x ↦ outside (.inl x)) (fun z ↦ (lt_irrefl _) z.2)
    have before : r ∈ prefixSet X Y f (f e) := .inr ⟨regular,lt⟩
    have mem := (spanPrefix U X Y P t f b (f e)).2 after
    have zero := c.zero_of_hull (.inr hr) (Set.union_subset_union_right _ Set.sdiff_subset)
      (fun h ↦ h.elim (fun y ↦ regular (.inr y)) (fun z ↦ z.2 before)) mem
    rw [ite_eq_left lt,Pi.sub_apply,zero,sub_zero]
  have before : e ∈ prefixSet X Y f (f r) := .inr ⟨outside,gt⟩
  have after : r ∉ prefixSet X Y f (f r) :=
    fun h ↦ h.elim (fun x ↦ regular (.inl x)) (fun z ↦ (lt_irrefl _) z.2)
  rw [ite_eq_right gt.not_gt]
  exact a.zero_of_hull (.inr hr) (Set.union_subset_union_right _ Set.inter_subset_left)
    (fun h ↦ h.elim (fun x ↦ regular (.inl x)) (fun z ↦ after z.2))
    ((spanPrefix U X Y P t f b (f r)).1 before)

end Rows

theorem readRows :
    open Finset Matrix Module Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) (f : E → ℕ),
      BasisOrder U X Y P t f →
      ∃ w z H, RowTable U X Y P t f w z H := by
  intro E _ U X Y P t f b
  obtain ⟨w,a⟩ := b.first.axes
  obtain ⟨v,c⟩ := b.last.axes
  let code : (Y → ZMod 2) ≃ RowType t := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun,ZMod.card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,b.right])
  let z (r : E) := code (fun i ↦ w r i)
  let H (e : E) := {q | ∃ r ∈ ordinary X Y P, z r = q ∧ (w r - v r) e = 1}
  have tag (r s : E) : z r = z s ↔ ∀ i ∈ Y, w r i = w s i := by
    unfold z
    rw [code.injective.eq_iff]
    exact ⟨fun eq i hi ↦ congrFun eq ⟨i,hi⟩,fun same ↦ funext fun i ↦ same i i.property⟩
  refine ⟨w,z,H,b,a,fun r _ s _ ↦ tag r s,?_⟩
  intro r hr e he
  have mem : z r ∈ H e ↔ (w r - v r) e = 1 := by
    constructor
    · rintro ⟨s,hs,same,bit⟩
      rwa [Rows.difference b a c hr hs ((tag r s).mp same.symm)]
    exact fun bit ↦ ⟨r,hr,rfl,bit⟩
  rw [Rows.entry b a c hr he,mem]
  by_cases lt : f r < f e
  · simp only [lt,ite_true,true_and]
    exact (by decide : ∀ x : ZMod 2, x = if x = 1 then 1 else 0) _
  simp [lt]

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Separating cuts and terminals shared by two linkages -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations

variable {E : Type} {U : Space E} {S T X Y : Set E} {g : ℕ}

theorem Connects.symm (h : Connects U S T g) : Connects U T S g := by
  intro A sub dis
  rw [← cutOrder_compl]
  exact h Aᶜ (fun _ hx hit ↦ Set.disjoint_left.mp dis hit hx)
    (Set.disjoint_left.mpr fun _ off ht ↦ off (sub ht))

theorem Connects.mono (h : Connects U S T g) (left : S ⊆ X) (right : T ⊆ Y) :
    Connects U X Y g :=
  fun A sub dis ↦ h A (left.trans sub) (dis.mono_right right)

variable [Fintype E]

/-- Moving the terminals on the near side to the far side bounds how
many were already on the far side. -/
private theorem far (h : Connects U S X X.ncard) (sep : Disjoint S X)
    {A : Set E} (sub : S ⊆ A) : (X \ A).ncard ≤ cutOrder U A := by
  have low := h (A \ (X ∩ A))
    (fun _ hs ↦ ⟨sub hs,fun hit ↦ Set.disjoint_left.mp sep hs hit.1⟩)
    (Set.disjoint_left.mpr fun _ hx hit ↦ hx.2 ⟨hit,hx.1⟩)
  have upper := (cutOrder_diff_le U A (X ∩ A)).trans
    (Nat.add_le_add_left (Many.order_le U _) _)
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard X A
  omega

theorem sharedTerminal :
    open Finset Matrix Module Function Mark Block in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (U : Space E) (S T X : Set E) (g : ℕ),
      Disjoint S T → Disjoint (S ∪ T) X → 2*g ≤ X.ncard + 1 →
      Connects U S X X.ncard → Connects U T X X.ncard → Connects U S T g := by
  intro E _ U S T X g _ sep size left right A sub dis
  obtain ⟨sx,tx⟩ := Set.disjoint_union_left.mp sep
  have l := far left sx sub
  have r := far right tx (show T ⊆ Aᶜ from fun _ ht ha ↦ Set.disjoint_left.mp dis ha ht)
  rw [cutOrder_compl,Set.sdiff_compl] at r
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard X A
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Shrinking one terminal set to the connectivity bound

A terminal subset linked at its own cardinality has a largest tight
separating shore, since tight shores are closed under union. Every
terminal outside this shore can be added while retaining linkage at
the new cardinality.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations
open scoped Classical

private theorem enlarge {E : Type} [Fintype E] {U : Space E} {S T X : Set E} {g : ℕ}
    (sep : Disjoint S T) (linked : Connects U S T g) (sub : X ⊆ S)
    (ok : Connects U X T X.ncard) (small : X.ncard < g) :
    ∃ x ∈ S, x ∉ X ∧ Connects U (insert x X) T (X.ncard + 1) := by
  let cuts := {A : Set E | X ⊆ A ∧ Disjoint A T ∧ cutOrder U A ≤ X.ncard}
  have start : X ∈ cuts := ⟨Set.Subset.rfl,sep.mono_left sub,Many.order_le _ _⟩
  obtain ⟨A,⟨xa,at',low⟩,big⟩ := Set.exists_max_image cuts Set.ncard cuts.toFinite ⟨_,start⟩
  have missing : ¬ S ⊆ A := fun sa ↦ small.not_ge ((linked _ sa at').trans low)
  obtain ⟨x,hx,off⟩ := Set.not_subset.mp missing
  refine ⟨x,hx,fun h ↦ off (xa h),?_⟩
  intro B incl bt
  by_contra! fail
  have xb := (Set.subset_insert x X).trans incl
  have inter := ok (A ∩ B) (Set.subset_inter xa xb) (at'.mono_left Set.inter_subset_left)
  have sm := cutOrder_submodular U A B
  have good : A ∪ B ∈ cuts := ⟨xa.trans Set.subset_union_left,
    Set.disjoint_union_left.mpr ⟨at',bt⟩,by omega⟩
  have eq := Set.eq_of_subset_of_ncard_le Set.subset_union_left (big _ good)
  exact off (eq.ge (.inr (incl (Set.mem_insert x X))))

theorem shrink :
    open Finset Matrix Module Function Mark Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (S T : Set E) (g : ℕ),
      Disjoint S T → Connects U S T g → ∃ X ⊆ S, X.ncard = g ∧ Connects U X T g := by
  intro E _ U S T g sep linked
  let choices := {X : Set E | X ⊆ S ∧ X.ncard ≤ g ∧ Connects U X T X.ncard}
  have empty : ∅ ∈ choices := ⟨Set.empty_subset _,by simp,fun _ _ _ ↦ by simp⟩
  obtain ⟨X,⟨sub,le,ok⟩,best⟩ :=
    Set.exists_max_image choices Set.ncard choices.toFinite ⟨_,empty⟩
  rcases le.eq_or_lt with eq|lt
  · exact ⟨X,sub,eq,eq ▸ ok⟩
  obtain ⟨x,hx,off,more⟩ := enlarge sep linked sub ok lt
  have count := Set.ncard_insert_of_notMem off
  have good : insert x X ∈ choices :=
    ⟨Set.insert_subset hx sub,count.trans_le lt,by rwa [count]⟩
  have := best _ good
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Undoing a subset of the contractions in a linkage test -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y A B C D R : Set E}
    {P Q : Set (Set E)} {k : ℕ}

theorem Connects.fewer (h : Connects (center U B) X Y k) (sub : A ⊆ B) :
    Connects (center U A) X Y k := by
  have eq : center (center U A) B = center U B := by
    rw [← center_union,Set.union_eq_self_of_subset_left sub]
  rw [← eq] at h
  exact h.unpin

theorem selectionStep_of_whole (whole : WholeStrands) :
    ∀ n b d : ℕ, 4 ≤ n → 1 ≤ b → 3 ≤ d →
      ∃ t r : ℕ, b ≤ t ∧ d ≤ r ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (C A : Set E) (P : Set (Set E)),
        OmitBoth n U → Disjoint C A → A.ncard = t → Connects U C A t →
        Bundle U P → Disjoint (C ∪ A) (⋃₀ P) → r ≤ P.ncard →
        ∃ Q ⊆ P, ∃ B ⊆ A, Q.ncard = d ∧ B.ncard = b ∧
          Connects (center U (⋃₀ Q)) C B B.ncard := by
  intro n b d hn hb hd
  obtain ⟨t,bt,next⟩ := whole n b hn hb
  obtain ⟨r,dr,use⟩ := next d hd
  refine ⟨t,r,bt,dr,?_⟩
  intro E _ U C A P exc dis _ link bundle off many
  obtain ⟨Q,sub,count,after⟩ := use U C A P exc dis link bundle off many
  obtain ⟨B,inside,size,good⟩ := shrink _ _ _ b dis.symm after.symm
  exact ⟨Q,sub,B,inside,count,size,by rw [size]; exact good.symm⟩

theorem pairSelection :
    ∀ {E : Type} [Fintype E] (U : Space E) (A : Set E) (P : Set (Set E)) (h : ℕ),
      Direct U P → AllLinks U P A → 2*h ≤ A.ncard → PairLinks U P h := by
  intro E _ U A P h dir link size C c D d ne
  let Q := P \ {C,D}
  have off : Disjoint (C ∪ D) A := link.1.mono_left
    (Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem d))
  refine sharedTerminal _ C D A h (dir.apart C c D d ne) off (by omega) ?_ ?_
  · exact (link.2 C c).fewer (Set.sUnion_mono (show Q ⊆ P \ {C} from
      fun _ hx ↦ ⟨hx.1,fun eq ↦ hx.2 (.inl eq)⟩))
  · exact (link.2 D d).fewer (Set.sUnion_mono (show Q ⊆ P \ {D} from
      fun _ hx ↦ ⟨hx.1,fun eq ↦ hx.2 (.inr eq)⟩))

theorem SerialLinks.append (h : SerialLinks U P A) (new : C ∉ P) (dis : Disjoint C A)
    (ready : Connects (center U (⋃₀ P)) C A A.ncard) :
    SerialLinks U (insert C P) A := by
  obtain ⟨off,f,inj,links⟩ := h
  let k := Finset.univ.sup f + 1
  let g (D : Set E) := if D = C then k else f D
  have lt (D : Set E) : f D < k :=
    Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ D))
  have old (D : Set E) (d : D ∈ P) : g D = f D :=
    by simp [g,show D ≠ C from fun eq ↦ new (eq ▸ d)]
  have top : g C = k := by simp [g]
  refine ⟨by rw [Set.sUnion_insert]; exact Set.disjoint_union_left.mpr ⟨dis,off⟩,g,?_,?_⟩
  · rintro D (rfl|d) F (rfl|a) eq
    · rfl
    · rw [top,old F a] at eq
      exact ((lt F).ne eq.symm).elim
    · rw [top,old D d] at eq
      exact ((lt D).ne eq).elim
    · rw [old D d,old F a] at eq
      exact inj d a eq
  rintro D (rfl|d)
  · refine ready.fewer (Set.sUnion_mono ?_)
    rintro F ⟨(rfl|a),small⟩
    · exact (lt_irrefl _ small).elim
    exact a
  refine (links D d).fewer (Set.sUnion_mono ?_)
  rintro F ⟨(rfl|a),small⟩
  · rw [top,old D d] at small
    exact (lt_asymm small (lt D)).elim
  rw [old D d,old F a] at small
  exact ⟨a,small⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Selecting strands fully linked to a common terminal set -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Finset
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X A B : Set E}

theorem Connects.restrict_full (link : Connects U X A A.ncard) (dis : Disjoint X A)
    (sub : B ⊆ A) : Connects U X B B.ncard := by
  intro S xs off
  have low := link (S \ (A \ B))
    (fun _ hx ↦ ⟨xs hx,fun hit ↦ Set.disjoint_left.mp dis hx hit.1⟩)
    (Set.disjoint_left.mpr fun _ hs ha ↦ hs.2 ⟨ha,Set.disjoint_left.mp off hs.1⟩)
  have high := (cutOrder_diff_le U S (A \ B)).trans
    (Nat.add_le_add_left (Many.order_le U _) _)
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B
  rw [Set.inter_eq_right.mpr sub] at count
  omega

namespace Beginning

theorem large {g : ℕ → ℕ} {a : ℕ} (mono : Monotone g) (control : Minimum.Controlled U g)
    (x : g a < X.ncard) (y : g a < A.ncard) : Connects U X A a := by
  intro S sub dis
  by_contra! small
  have limit := (control S).trans (mono small.le)
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at limit
  have l := x.trans_le (Set.ncard_le_ncard sub)
  have r := y.trans_le (Set.ncard_le_ncard (show A ⊆ Sᶜ from
    fun _ ha hs ↦ Set.disjoint_left.mp dis hs ha))
  exact limit.not_gt (lt_min l r)

/-- There are at most two to the power of the reserve size possible targets. -/
theorem common {P : Set (Set E)} {d a : ℕ} (off : Disjoint (⋃₀ P) A)
    (enough : 2^A.ncard * d ≤ P.ncard) (pos : 1 ≤ d)
    (links : ∀ C ∈ P, Connects U A C a) :
    ∃ Q ⊆ P, ∃ B : Set E, Q.ncard = d ∧ B.ncard = a ∧ CommonLinks U Q B := by
  have choices (C : Set E) : ∃ B ⊆ A, C ∈ P → B.ncard = a ∧ Connects U C B a := by
    by_cases c : C ∈ P
    · obtain ⟨B,ba,size,ok⟩ := shrink U A C a
        (off.symm.mono_right (Set.subset_sUnion_of_mem c)) (links C c)
      exact ⟨B,ba,fun _ ↦ ⟨size,ok.symm⟩⟩
    exact ⟨∅,Set.empty_subset _,fun h ↦ (c h).elim⟩
  choose B inside good using choices
  let color := fun C ↦ (B C).toFinset
  have many : A.toFinset.powerset.card * d ≤ P.toFinset.card := by
    rw [card_powerset]
    simpa only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using enough
  obtain ⟨T,ht,high⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := color) (fun C _ ↦ mem_powerset.mpr (Set.toFinset_subset_toFinset.mpr (inside C)))
    (powerset_nonempty _) many
  obtain ⟨Q,sub,num⟩ := exists_subset_card_eq high
  have qp : (Q : Set (Set E)) ⊆ P := fun _ hc ↦ Set.mem_toFinset.mp (mem_filter.mp (sub hc)).1
  have ta : (T : Set E) ⊆ A := fun _ hi ↦ Set.mem_toFinset.mp (mem_powerset.mp ht hi)
  have ok (C : Set E) (hc : C ∈ Q) : (T : Set E).ncard = a ∧ Connects U C T a := by
    have eq : (B C).toFinset = T := (mem_filter.mp (sub hc)).2
    rw [← eq,Set.coe_toFinset]
    exact good C (qp hc)
  obtain ⟨C,hc⟩ := card_pos.mp (show 0 < Q.card by omega)
  have size := (ok C hc).1
  refine ⟨Q,qp,T,by rw [Set.ncard_coe_finset,num],size,off.mono (Set.sUnion_mono qp) ta,?_⟩
  intro D hd
  rw [size]
  exact (ok D hd).2

end Beginning

theorem beginSelection :
    open Matrix Module Function Mark Block in
    ∀ (g : ℕ → ℕ) (a d : ℕ), Monotone g → 1 ≤ a → 1 ≤ d →
      ∃ l h : ℕ, 1 ≤ l ∧ 1 ≤ h ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)),
        Minimum.Controlled U g → Bundle U P → P.ncard = l → (∀ C ∈ P, h ≤ C.ncard) →
        ∃ Q ⊆ P, ∃ A : Set E, Q.ncard = d ∧ A.ncard = a ∧ CommonLinks U Q A := by
  intro g a d mono apos dpos
  let h := max a (g a + 1)
  have gt : g a < h := le_max_right a (g a + 1)
  refine ⟨2^h * d + 1,h,by omega,by omega,?_⟩
  intro E _ U P control bundle count long
  obtain ⟨R,r⟩ := (Set.ncard_pos P.toFinite).mp (by omega)
  obtain ⟨A,ar,size⟩ := Set.exists_subset_card_eq (long R r)
  have off := (bundle.toPieces.rest r).symm.mono_right ar
  have many : 2^A.ncard * d ≤ (P \ {R}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem r,size,count]
    omega
  have links (C : Set E) (c : C ∈ P \ {R}) : Connects U A C a :=
    Beginning.large mono control (by omega) (gt.trans_le (long _ c.1))
  obtain ⟨Q,sub,rest⟩ := Beginning.common off many dpos links
  exact ⟨Q,sub.trans Set.sdiff_subset,rest⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Counting distinct nonzero columns and rows of a basis table -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block Finset
open scoped Classical

/-- The dependency with a prescribed unit coordinate outside the basis. -/
theorem Axes.fundamental {E : Type} [Fintype E] {U : Space E} {B : Set E} {w : E → Bits E}
    (axes : Axes U B w) (basis : IsBasis U B) (e : E) (off : e ∉ B) :
    ∃ y ∈ dual U, (∀ r ∈ B, y r = w r e) ∧ ∀ i ∉ B, y i = if i = e then 1 else 0 := by
  let v := B.indicator (fun r ↦ w r e)
  refine ⟨v + Pi.single e 1,mem_dual.mpr ?_,?_,?_⟩
  · intro x hx
    have read : x ⬝ᵥ v = x e := by
      have eq := congrFun (basis.expand axes hx) e
      rw [Finset.sum_apply] at eq
      refine Eq.trans ?_ eq.symm
      rw [dotProduct,← sum_subset (subset_univ B.toFinset) ?_]
      · apply sum_congr rfl
        intro r hr
        rw [Pi.smul_apply,smul_eq_mul,show v r = w r e from
          Set.indicator_of_mem (Set.mem_toFinset.mp hr) _]
      intro r _ out
      have miss : r ∉ B := fun mem ↦ out (Set.mem_toFinset.mpr mem)
      simp [v,miss]
    rw [dotProduct_add,dotProduct_single,mul_one,read]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  · intro r hr
    have ne : r ≠ e := fun eq ↦ off (eq ▸ hr)
    simp [v,hr,ne]
  intro i hi
  by_cases same : i = e <;> simp [v,hi,same,off]

theorem labelDensity :
    open Matrix Module Function in
    ∀ (n a : ℕ), Sparse n a → ∀ {E : Type} [Fintype E] (U : Space E) (D : Set E),
      OmitBoth n U → (∀ e ∈ D, ∃ x ∈ U, x e ≠ 0) →
      (∀ e ∈ D, ∀ i ∈ D, (∀ x ∈ U, x e = x i) → e = i) →
      D.ncard ≤ a * rk U D := by
  intro n a sparse E _ U D excluded live separate
  let point := fun e : E ↦ hull U {e}
  have inj : Set.InjOn point D := fun e he i hi eq ↦
    separate e he i hi (Growth.same_column eq)
  have sub : point '' D ⊆ Points U D := by
    rintro _ ⟨e,he,rfl⟩
    obtain ⟨x,hx,nz⟩ := live e he
    apply singleton_point (sub_hull U D he)
    intro loop
    apply nz
    exact (mem_hull U ∅ e).mp loop x ⟨hx,LinearMap.mem_ker.mpr
      (funext fun i ↦ (Set.notMem_empty _ i.property).elim)⟩
  rw [← inj.ncard_image]
  exact (Set.ncard_le_ncard sub).trans (sparse U excluded D)

theorem columnDensity :
    open Matrix Module Function in
    ∀ (n a : ℕ), Sparse n a → ∀ {E : Type} [Fintype E] (U : Space E)
      (B D : Set E) (w : E → Bits E),
      OmitBoth n U → IsBasis U B → Axes U B w → Distinct w B D →
      D.ncard ≤ a * B.ncard := by
  intro n a sparse E _ U B D w excluded basis axes diff
  have rank : rk U D ≤ B.ncard := (Linking.mono U (Set.subset_univ D)).trans_eq
    ((show rk U B = rk U Set.univ from basis.2).symm.trans basis.1)
  refine le_trans (labelDensity n a sparse U D excluded ?_ ?_) (Nat.mul_le_mul_left _ rank)
  · intro e he
    obtain ⟨r,hr,nz⟩ := diff.1 e he
    exact ⟨w r,(axes r hr).1,nz⟩
  intro e he i hi eq
  exact diff.2 e he i hi (fun r hr ↦ eq _ (axes r hr).1)

/-- Pinning the dual off the basis and the test labels retains the
fundamental dependencies of the test labels, in dimension at most |L|. -/
theorem rowDensity :
    open Matrix Module Function in
    ∀ (n a : ℕ), Sparse n a → ∀ {E : Type} [Fintype E] (U : Space E)
      (B D L : Set E) (w : E → Bits E),
      OmitBoth n U → IsBasis U B → Axes U B w → D ⊆ B → Disjoint B L →
      Distinct (fun i r ↦ w r i) L D → D.ncard ≤ a * L.ncard := by
  intro n a sparse E _ U B D L w excluded basis axes db off diff
  let W := center (dual U) (B ∪ L)ᶜ
  have exc : OmitBoth n W := (paddedExclusion n _ _ excluded.dual).1
  have rank : rk W D ≤ L.ncard := by
    refine (Linking.mono W (Set.subset_univ D)).trans ?_
    have dim := Outside.pin_rank (dual U) (B ∪ L)ᶜ Set.univ
    rw [Set.univ_union,← nullity_add_dual_rank U (B ∪ L)] at dim
    have bound := Linking.mono U (show B ⊆ B ∪ L from Set.subset_union_left)
    rw [basis.1] at bound
    rw [nullity,Set.ncard_union_eq off] at dim
    unfold W
    omega
  have read (e : E) (he : e ∈ L) : ∃ y ∈ W, ∀ r ∈ B, y r = w r e := by
    obtain ⟨y,hy,onB,other⟩ := axes.fundamental basis e (Set.disjoint_right.mp off he)
    refine ⟨y,⟨hy,LinearMap.mem_ker.mpr ?_⟩,onB⟩
    funext i
    have miss : i.val ∉ B := fun mem ↦ i.property (.inl mem)
    have ne : i.val ≠ e := fun eq ↦ i.property (.inr (eq.symm ▸ he))
    exact (other _ miss).trans (ite_eq_right ne)
  refine le_trans (labelDensity n a sparse W D exc ?_ ?_) (Nat.mul_le_mul_left _ rank)
  · intro r hr
    obtain ⟨e,he,nz⟩ := diff.1 r hr
    obtain ⟨y,hy,eq⟩ := read e he
    exact ⟨y,hy,by rw [eq r (db hr)]; exact nz⟩
  intro r hr s hs same
  apply diff.2 r hr s hs
  intro e he
  obtain ⟨y,hy,eq⟩ := read e he
  exact (eq r (db hr)).symm.trans ((same y hy).trans (eq s (db hs)))

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Assigning columns to a new ordered pair

We keep the reserved labels in the space. New links skip the reserved
labels before the tests for other pairs. Contractions independent of the
circuit span then preserve all previous component ranks.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {Y D S B J L : Set E}
    {P : Set (Set E)} {K : Set (Set E × Set E)} {p : Set E × Set E}
    {M : Set E × Set E → Set E} {n b c h t s : ℕ}

theorem avoid_nullity (U : Space E) (J D : Set E) :
    nullity U J ≤ nullity U (J \ D) + D.ncard := by
  have rank := Linking.mono U (show J \ D ⊆ J from Set.sdiff_subset)
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard J D
  have small := Set.ncard_le_ncard (Set.inter_subset_right (s := J) (t := D))
  unfold nullity
  omega

omit [Fintype E] in
theorem Assigned.insert (rest : Assigned U Y (K \ {p}) M c)
    (new : PairColumns U Y p.1 p.2 L) (num : L.ncard = c) (sep : Disjoint L D)
    (avoid : ∀ q ∈ K \ {p}, Disjoint (M q) (D ∪ L)) :
    ∃ N, Assigned U Y K N c ∧ ∀ q ∈ K, Disjoint (N q) D := by
  let N := fun q ↦ if q = p then L else M q
  have value : N p = L := by simp [N]
  have other (q) (ne : q ≠ p) : N q = M q := by simp [N,ne]
  refine ⟨N,⟨?_,?_,?_⟩,?_⟩
  · intro q mem
    by_cases eq : q = p
    · rwa [eq,value]
    rw [other _ eq]
    exact rest.cols _ ⟨mem,eq⟩
  · intro q mem
    by_cases eq : q = p
    · rwa [eq,value]
    rw [other _ eq]
    exact rest.size _ ⟨mem,eq⟩
  · intro q mem r inside ne
    by_cases e : q = p
    · have diff := ne.symm.trans_eq e
      rw [e,value,other _ diff]
      exact ((avoid r ⟨inside,diff⟩).mono_right Set.subset_union_right).symm
    rw [other _ e]
    by_cases f : r = p
    · rw [f,value]
      exact (avoid q ⟨mem,e⟩).mono_right Set.subset_union_right
    rw [other _ f]
    exact rest.apart q ⟨mem,e⟩ r ⟨inside,f⟩ ne
  intro q mem
  by_cases eq : q = p
  · rwa [eq,value]
  rw [other _ eq]
  exact (avoid q ⟨mem,eq⟩).mono_right Set.subset_union_left

omit [Fintype E] in
theorem PairTest.lower {C F : Set E} (h : PairTest U Y C F t) (le : b ≤ t) :
    PairTest U Y C F b := fun _ x y ↦ le.trans (h _ x y)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # The row and column stars of a complete bipartite graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Code

open Binary Relations Mark Module Finset
open scoped Classical

variable {k : ℕ}

def sums (k : ℕ) : (Bits (Fin k) × Bits (Fin k)) →ₗ[ZMod 2] Bits (Board k) where
  toFun p z := p.1 z.1 + p.2 z.2
  map_add' _ _ := by ext; simp [add_add_add_comm]
  map_smul' _ _ := by ext; simp [mul_add]

def stars (k : ℕ) : Space (Board k) := LinearMap.range (sums k)

theorem eval (x y : Bits (Fin k)) (z : Board k) :
    sums k (x,y) z = x z.1 + y z.2 := rfl

theorem dot (x y : Bits (Fin k)) (u : Bits (Board k)) :
    sums k (x,y) ⬝ᵥ u = x ⬝ᵥ (fun i ↦ ∑ j, u (i,j)) + y ⬝ᵥ (fun j ↦ ∑ i, u (i,j)) := by
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  simp only [eval,add_mul,sum_add_distrib,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_comm)

theorem mem_dual_stars (u : Bits (Board k)) : u ∈ dual (stars k) ↔ Fits false u u := by
  rw [mem_dual]
  simp only [Fits,Mode,Bool.false_eq_true,↓reduceIte]
  constructor
  · intro orth
    constructor
    · intro i
      have h := orth _ (show sums k (Pi.single i 1,0) ∈ stars k from ⟨_,rfl⟩)
      simpa only [dot,single_dotProduct,one_mul,zero_dotProduct,add_zero] using h
    intro j
    have h := orth _ (show sums k (0,Pi.single j 1) ∈ stars k from ⟨_,rfl⟩)
    simpa only [dot,single_dotProduct,one_mul,zero_dotProduct,zero_add] using h
  rintro ⟨rows,cols⟩ _ ⟨⟨x,y⟩,rfl⟩
  rw [dot]
  simp [rows,cols,dotProduct]

theorem bound {n a : ℕ} (sparse : Sparse n a) (exc : OmitBoth n (stars k)) :
    k * k ≤ a * (2*k) := by
  have rank : rk (stars k) Set.univ ≤ 2*k := by
    rw [rank_univ,stars,two_mul]
    have h := LinearMap.finrank_range_le (sums k)
    rw [finrank_prod,finrank_pi,Fintype.card_fin] at h
    exact h
  have live (z : Board k) (_ : z ∈ Set.univ) : ∃ u ∈ stars k, u z ≠ 0 :=
    ⟨sums k (Pi.single z.1 1,0),⟨_,rfl⟩,by simp [eval]⟩
  have sep (z : Board k) (_ : z ∈ Set.univ) (w : Board k) (_ : w ∈ Set.univ)
      (same : ∀ u ∈ stars k, u z = u w) : z = w := by
    apply Prod.ext
    · by_contra ne
      have h := same (sums k (Pi.single w.1 1,0)) ⟨_,rfl⟩
      simp [eval,ne] at h
    by_contra ne
    have h := same (sums k (0,Pi.single w.2 1)) ⟨_,rfl⟩
    simp [eval,ne] at h
  have h := labelDensity n a sparse _ _ exc live sep
  rw [Set.ncard_univ,Nat.card_prod,Nat.card_fin] at h
  exact h.trans (Nat.mul_le_mul_left _ rank)

end GroupOptimization.DeltaModularIP.Shared.Grid.Code

end

/-! # Reading the star space or its dual from the edge equations -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Block Function Replication
open scoped Classical

namespace Code

variable {E : Type} [Fintype E] {U : Space E} {n k : ℕ}

private theorem twice (a : ZMod 2) : a + a = 0 :=
  (by decide : ∀ x : ZMod 2, x + x = 0) a

private theorem equal (a b : ZMod 2) (eq : a + b = 0) : a = b :=
  (by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) a b eq

theorem read_omit (exc : OmitBoth n U) (J : Set E) (f : Board k → E)
    (free : ∀ u : Bits (Board k), ∃ x ∈ U, ∀ z, x (f z) = u z) :
    OmitBoth n (Replication.copies (center U J) f) := by
  have inj : Injective f := by
    intro z w eq
    obtain ⟨x,_,hx⟩ := free (Pi.single w 1)
    by_contra ne
    have bad := hx z
    rw [eq,hx w] at bad
    simp [ne] at bad
  have pin := (paddedExclusion n U J exc).1
  exact pin.hasMinor ((Minor.refl (U := center U J)).has.read_inj inj)

/-- In the common case the free bit is pinned to the left endpoint,
so the remaining label reads the sum of the two endpoint bits. -/
theorem common (exc : OmitBoth n U) (code : HasCode U k true) : OmitBoth n (stars k) := by
  obtain ⟨r,p,q,readout,lift⟩ := code
  have omitQ := read_omit exc (Set.range p) q (by
    intro u
    obtain ⟨x,hx,eq⟩ := lift 0 0 u (by simp [Fits,Mode])
    exact ⟨x,hx,fun z ↦ by simpa using (eq z).2.2⟩)
  have image : Replication.copies (center U (Set.range p)) q = stars k := by
    ext u
    constructor
    · intro mem
      obtain ⟨x,hx,rfl⟩ := mem_copies.mp mem
      obtain ⟨a,b,fit,eq⟩ := readout x hx.1
      simp only [Fits,Mode,↓reduceIte] at fit
      have pin (z : Board k) : a z = x (r z) := by
        apply equal
        rw [← (eq z).1]
        exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨p z,Set.mem_range_self _⟩
      refine ⟨(fun i ↦ a (i,i),fun j ↦ b (j,j)),?_⟩
      funext z
      obtain ⟨i,j⟩ := z
      rw [eval,read_apply,(eq _).2,← pin]
      change a (i,i) + b (j,j) = b (i,j) + a (i,j)
      rw [fit.1 i i j,fit.2 j j i,add_comm]
    rintro ⟨⟨a,b⟩,rfl⟩
    obtain ⟨x,hx,eq⟩ := lift (fun z ↦ a z.1) (fun z ↦ b z.2) (fun z ↦ a z.1)
      (by simp [Fits,Mode])
    refine mem_copies.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · funext i
      obtain ⟨i,⟨z,rfl⟩⟩ := i
      exact (eq z).2.1.trans (twice _)
    funext z
    exact (eq z).2.2.trans (add_comm _ _)
  exact image ▸ omitQ

/-- In the distinct case both endpoint readings are pinned to the
same free bit. The surviving bits have even sum on every row and column. -/
theorem distinct (exc : OmitBoth n U) (code : HasCode U k false) : OmitBoth n (stars k) := by
  obtain ⟨r,p,q,readout,lift⟩ := code
  let J := Set.range p ∪ Set.range q
  have omitR := read_omit exc J r (by
    intro u
    obtain ⟨x,hx,eq⟩ := lift 0 0 u (by simp [Fits,Mode])
    exact ⟨x,hx,fun z ↦ (eq z).1⟩)
  have image : Replication.copies (center U J) r = dual (stars k) := by
    ext u
    rw [mem_dual_stars]
    constructor
    · intro mem
      obtain ⟨x,hx,rfl⟩ := mem_copies.mp mem
      obtain ⟨a,b,fit,eq⟩ := readout x hx.1
      have pin (i : E) (h : i ∈ J) : x i = 0 :=
        congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,h⟩
      have left : a = read (ZMod 2) r x := funext fun z ↦ equal _ _
        ((eq z).1.symm.trans (pin _ (.inl (Set.mem_range_self z))))
      have right : b = read (ZMod 2) r x := funext fun z ↦ equal _ _
        ((eq z).2.symm.trans (pin _ (.inr (Set.mem_range_self z))))
      rwa [left,right] at fit
    intro fit
    obtain ⟨x,hx,eq⟩ := lift u u u fit
    refine mem_copies.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,funext fun z ↦ (eq z).1⟩
    funext i
    obtain ⟨i,⟨z,rfl⟩|⟨z,rfl⟩⟩ := i
    · exact (eq z).2.1.trans (twice _)
    exact (eq z).2.2.trans (twice _)
  rw [image] at omitR
  simpa only [dual_dual] using omitR.dual

end Code

theorem codeDensity :
    open Finset Matrix Module Mark in
    ∀ n a k : ℕ, Sparse n a → ∀ {E : Type} [Fintype E] (U : Space E) (common : Bool),
      OmitBoth n U → HasCode U k common → k * k ≤ a * (2*k) := by
  intro n a k sparse E _ U mode exc code
  apply Code.bound sparse
  cases mode with
  | false => exact Code.distinct exc code
  | true => exact Code.common exc code

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # A grid restriction from independent labels and their pair sums

Choose one independent label per vertex. Arbitrary potentials extend to
ambient words by full projection rank, so two distinct edges cannot use
the same witness for their sum.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open GridBasis Relations Mark Binary Replication Function
open scoped Classical

theorem gridBasis :
    open Finset Matrix Module Block in
    ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (J : Set E),
      rk U J = J.ncard → (n+1)^2 ≤ J.ncard →
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∃ e : E, ∀ x ∈ U, x e = x i + x j) →
        HasMinor U (gradient n) := by
  intro E _ n U J rank size pairSum
  have enough : Nonempty (Vertex n ↪ J) := by
    apply Embedding.nonempty_of_card_le
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at size
    simpa [Vertex,pow_two] using size
  obtain ⟨v⟩ := enough
  have full : project U J = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact rank
  let pot (x : Bits E) (i : Vertex n) := x (v i)
  have lift (p : Vertex n → ZMod 2) : ∃ x ∈ U, pot x = p := by
    have mem : extend v p 0 ∈ project U J := full.ge Submodule.mem_top
    obtain ⟨x,hx,h⟩ := mem_project.mp mem
    exact ⟨x,hx,funext fun i ↦ (congrFun h (v i)).trans (v.injective.extend_apply p 0 i)⟩
  have edge (e : Edge n) : ∃ a : E, ∀ x ∈ U, x a = difference n (pot x) e := by
    have ne : (v (start e)).val ≠ (v (finish e)).val :=
      fun eq ↦ different e (v.injective (Subtype.ext eq))
    obtain ⟨a,ha⟩ := pairSum _ (v (start e)).property _ (v (finish e)).property ne
    exact ⟨a,fun x hx ↦ (ha x hx).trans (value (pot x) e).symm⟩
  choose f hf using edge
  have inj : Injective f := by
    intro e d eq
    apply distinguish
    intro p
    obtain ⟨x,hx,rfl⟩ := lift p
    rw [← hf _ _ hx,← hf _ _ hx,eq]
  have eq : Replication.copies U f = gradient n := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨pot x,funext fun i ↦ (hf i x hx).symm⟩
    rintro ⟨p,rfl⟩
    obtain ⟨x,hx,rfl⟩ := lift p
    exact ⟨x,hx,funext fun i ↦ hf i x hx⟩
  rw [← eq]
  exact (Minor.refl (U := U)).has.read_inj inj

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # An excluded grid forces a point gain in each spanning layer -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem layerGrowth :
    ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (P Q : Set E),
      OmitBoth n U → Layer U P Q → (n+1)^2 ≤ rk U Q →
      ∃ e ∈ Q \ P, pts U P < pts (center U {e}) Q := by
  intro E _ n U P Q excluded layer big
  obtain ⟨J,sub,_,same,add⟩ := rank_extend U ∅ (Q \ P)
  rw [Set.empty_union,Set.empty_union,layer.span] at same
  rw [Set.empty_union,rank_empty,zero_add] at add
  by_contra! small
  apply excluded.1
  refine gridBasis n U J add (big.trans (same.symm.trans add).le) ?_
  intro i hi j hj ne
  let V := center U {i}
  have old := Growth.all_old layer.low layer.sub (sub hi).2 (small i (sub hi))
  have hit := singleton_point (sub_hull V Q (sub hj).1) (Growth.live_pair add hi hj ne)
  rw [old] at hit
  obtain ⟨R,point,eq⟩ := hit
  obtain ⟨e,he,live,_⟩ := point_generator point
  have inside : R ⊆ P := point.2.2.trans (show hull U P = P from layer.low).subset
  have ht : e ∉ hull V ∅ := fun h ↦ live
    ((layer.low.mem_project (sub hi).2 (Set.empty_subset P) (inside he)).mp h)
  have image : hull V {e} = hull V {j} :=
    point_eq_hull (singleton_point (sub_hull V Q (sub hj).1) (Growth.live_pair add hi hj ne))
      (eq ▸ sub_hull V R he) ht
  exact ⟨e,Growth.lift_sum layer.low (sub hi).2 (sub hj).2 (inside he)
    (Growth.same_column image.symm)⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Summing strict losses at a minimum-rank failure -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {D : Set E} {e : E}
    {F G : Set (Set E)} {n j c : ℕ}

theorem layerBound :
    ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (F : ℕ → Set E) (t : ℕ),
      OmitBoth n U → Ladder U F t → (n+1)^2 ≤ rk U (F 0) → t ≤ 2 ^ ((n+1)^2) := layerBound_of_growth layerGrowth

theorem goodLimit :
    ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (P : Set E),
      OmitBoth n U → Good U P → rk U P ≤ (n+1)^2 + 2 ^ ((n+1)^2) := goodLimit_of_bound layerBound

theorem representatives (U : Space E) : ∃ D, Simplifies U D := by
  obtain ⟨D,h⟩ := (Block.simplify_eq U ∅).1
  have eq : center U ∅ = U := by
    refine inf_eq_left.mpr (fun x _ ↦ LinearMap.mem_ker.mpr ?_)
    exact funext fun i ↦ i.property.elim
  exact ⟨D,eq ▸ h⟩

namespace Averaging

theorem small_pin (U : Space E) (live : e ∉ hull U ∅) :
    finrank (ZMod 2) (center U {e}) < finrank (ZMod 2) U := by
  have eq := Padded.dimension U {e}
  rw [rank_one_iff.mpr live] at eq
  omega

theorem projected_le (U : Space E) (F : Set (Set E)) (e : E) :
    (reduceAt U F e).ncard ≤ F.ncard := by
  unfold reduceAt
  exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (fun _ h ↦ h.1))

theorem strict (U : Space E) (nonempty : D.Nonempty) (fail : c * F.ncard < G.ncard)
    (small : ∀ e ∈ D, (reduceAt U G e).ncard ≤ c * (reduceAt U F e).ncard) :
    c * totalLoss U F D < totalLoss U G D := by
  unfold totalLoss
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum_of_nonempty (Set.toFinset_nonempty.mpr nonempty)
  intro e he
  have bound := small e (Set.mem_toFinset.mp he)
  have le := Nat.mul_le_mul_left c (projected_le U F e)
  rw [Nat.mul_sub]
  omega

theorem upper (loss : (
    ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)) (D : Set E),
      Level U j F → Simplifies U D →
        (above U j F).ncard ≤ totalLoss U F D ∧
        totalLoss U F D ≤ 2 ^ j * F.ncard + flatCost (j+1) * (above U j F).ncard)) (rep : Simplifies U D) (lvl : Level U j F)
    (next : (above U j F).ncard ≤ c * F.ncard) :
    totalLoss U F D ≤ (2 ^ j + flatCost (j+1) * c) * F.ncard := by
  refine (loss U j F D lvl rep).2.trans ?_
  rw [add_mul,mul_assoc]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ next)

end Averaging

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Descending through the ranks of families of good flats -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {D : Set E} {e : E}
    {F G : Set (Set E)} {n j c : ℕ}

namespace Averaging

def GrowthAt (n j c : ℕ) :=
  ∀ {E : Type} [Fintype E] (U : Space E) (F : Set (Set E)),
    OmitBoth n U → Quality U j F → (above U j F).ncard ≤ c * F.ncard

theorem lower (loss : (
    ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)) (D : Set E),
      Level U j F → Simplifies U D →
        (above U j F).ncard ≤ totalLoss U F D ∧
        totalLoss U F D ≤ 2 ^ j * F.ncard + flatCost (j+1) * (above U j F).ncard)) (next : GrowthAt n (j+1) c) {U : Space E} {F : Set (Set E)}
    (excluded : OmitBoth n U)
    (family : Quality U j F) :
    (above U j F).ncard ≤ (2 ^ (j+1) + flatCost (j+2) * c) * F.ncard := by
  obtain ⟨D,rep⟩ := representatives U
  obtain ⟨up,small⟩ := upperQuality U j F family
  have bound := upper loss rep up.1 (next U _ excluded up)
  have large := (loss U j F D family.1 rep).1
  by_contra! fail
  have ne : D.Nonempty := by
    by_contra! empty
    have none : totalLoss U F D = 0 := by simp [totalLoss,empty]
    omega
  have bad := strict U ne fail (fun e he ↦ (Set.ncard_le_ncard (small e).2).trans
    (lower loss next (paddedExclusion n U {e} excluded).1 (small e).1))
  exact bad.not_ge (bound.trans (Nat.mul_le_mul_left _ large))
termination_by finrank (ZMod 2) U
decreasing_by exact small_pin U (rep_live rep he)

theorem descend (loss : (
    ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)) (D : Set E),
      Level U j F → Simplifies U D →
        (above U j F).ncard ≤ totalLoss U F D ∧
        totalLoss U F D ≤ 2 ^ j * F.ncard + flatCost (j+1) * (above U j F).ncard)) (n j : ℕ) : ∃ c, GrowthAt n j c := by
  let K := (n+1)^2 + 2 ^ ((n+1)^2)
  by_cases high : K ≤ j
  · refine ⟨0,?_⟩
    intro E _ U F excluded family
    have empty : above U j F = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro Q h
      have le := goodLimit n U Q excluded ((upperQuality U j F family).1.2 Q h)
      rw [h.2.1] at le
      exact (not_lt.mpr high) le
    simp [empty]
  obtain ⟨c,next⟩ := descend loss n (j+1)
  exact ⟨_,fun _ _ excl fam ↦ lower loss next excl fam⟩
termination_by ((n+1)^2 + 2 ^ ((n+1)^2)) - j
decreasing_by unfold K at high; omega

end Averaging

theorem growthBound_of_loss (loss : (
    ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)) (D : Set E),
      Level U j F → Simplifies U D →
        (above U j F).ncard ≤ totalLoss U F D ∧
        totalLoss U F D ≤ 2 ^ j * F.ncard + flatCost (j+1) * (above U j F).ncard)) :
    ∀ n : ℕ, 4 ≤ n → ∀ j : ℕ, 1 ≤ j → ∃ c : ℕ,
      ∀ {E : Type} [Fintype E] (U : Space E) (F : Set (Set E)),
        OmitBoth n U → Quality U j F → (above U j F).ncard ≤ c * F.ncard := by
  intro n _ j _
  exact Averaging.descend loss n j

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Averaging over one representative of each point in a flat -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {D : Set E} {e : E}
    {F G : Set (Set E)} {n j c : ℕ}

theorem lossBounds :
    ∀ {E : Type} [Fintype E] (U : Space E) (j : ℕ) (F : Set (Set E)) (D : Set E),
      Level U j F → Simplifies U D →
        (above U j F).ncard ≤ totalLoss U F D ∧
        totalLoss U F D ≤ 2 ^ j * F.ncard + flatCost (j+1) * (above U j F).ncard := lossBounds_of_formula collide lossFormula

theorem growthBound :
    ∀ n : ℕ, 4 ≤ n → ∀ j : ℕ, 1 ≤ j → ∃ c : ℕ,
      ∀ {E : Type} [Fintype E] (U : Space E) (F : Set (Set E)),
        OmitBoth n U → Quality U j F → (above U j F).ncard ≤ c * F.ncard := growthBound_of_loss lossBounds

namespace Averaging

omit [Fintype E] in
theorem quality_points (U : Space E) (X : Set E) : Quality U 1 (Points U X) :=
  ⟨fun _ h ↦ ⟨h.1,h.2.1⟩,fun _ h ↦ Good.one h.1 h.2.1⟩

theorem pick {X : Set E} {a : ℕ} (pos : 0 < pts U X) (flat : Flat U X)
    (rep : Simplifies U D) (bound : totalLoss U (Points U X) D ≤ a * pts U X) :
    ∃ e ∈ D ∩ X, pts U X ≤ a + (reduceAt U (Points U X) e).ncard := by
  have count := reps_in_flat rep flat
  generalize eq : D ∩ X = R at count ⊢
  have nonempty : R.toFinset.Nonempty := by
    rw [← count,← Loss.card] at pos
    exact Finset.card_pos.mp pos
  have inc : R.toFinset ⊆ D.toFinset :=
    fun _ h ↦ Set.mem_toFinset.mpr (eq.symm.subset (Set.mem_toFinset.mp h)).1
  have sum : totalLoss U (Points U X) R ≤ totalLoss U (Points U X) D :=
    Finset.sum_le_sum_of_subset inc
  by_contra! bad
  have lt : (∑ _e ∈ R.toFinset, a) < totalLoss U (Points U X) R := by
    apply Finset.sum_lt_sum_of_nonempty nonempty
    intro e he
    exact Nat.lt_sub_iff_add_lt.mpr (bad e (Set.mem_toFinset.mp he))
  rw [Finset.sum_const,smul_eq_mul,Loss.card,count,mul_comm] at lt
  exact lt.not_ge (sum.trans bound)

theorem flat_density (bound : GrowthAt n 1 c) {U : Space E} {X : Set E}
    (excluded : OmitBoth n U) (flat : Flat U X) :
    pts U X ≤ (2^1 + flatCost 2 * c) * rk U X := by
  by_cases pos : 0 < pts U X
  · obtain ⟨D,rep⟩ := representatives U
    have level := quality_points U X
    obtain ⟨e,⟨hd,hx⟩,le⟩ := pick pos flat rep
      (upper lossBounds rep level.1 (bound U _ excluded level))
    have preserve : Flat (center U {e}) X := by
      rw [Flat,hull_center,Set.union_singleton,Set.insert_eq_of_mem hx]
      exact flat
    have subset : reduceAt U (Points U X) e ⊆ Points (center U {e}) X := by
      intro P hp
      obtain ⟨f,r⟩ := (level.reduced e).1 _ hp
      refine ⟨f,r,?_⟩
      obtain ⟨R,⟨hr,_⟩,rfl⟩ := hp
      exact hull_mono _ (hr.2.2.trans (show hull U X = X from flat).subset)
    have small := flat_density bound (paddedExclusion n U {e} excluded).1 preserve
    have dim := Outside.pin_rank U {e} X
    rw [rank_one_iff.mpr (rep_live rep hd),Set.union_singleton,Set.insert_eq_of_mem hx] at dim
    have count := (Set.ncard_le_ncard subset).trans small
    rw [← dim,mul_add,mul_one,add_comm]
    exact le.trans (Nat.add_le_add le_rfl count)
  exact (Nat.eq_zero_of_not_pos pos).trans_le (Nat.zero_le _)
termination_by finrank (ZMod 2) U
decreasing_by exact small_pin U (rep_live rep hd)

end Averaging

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Linear density in both polarities of the binary grid class -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem density :
    ∀ n : ℕ, 4 ≤ n → ∃ a : ℕ, 1 ≤ a ∧ ∀ {E : Type} [Fintype E] (U : Space E),
      OmitBoth n U → ∀ F : Set E, pts U F ≤ a * rk U F := by
  intro n hn
  obtain ⟨c,bound⟩ := growthBound n hn 1 le_rfl
  refine ⟨2^1 + flatCost 2 * c, by omega,?_⟩
  intro E _ U excluded F
  have h := Averaging.flat_density (n := n) (c := c) bound excluded (flat_hull U F)
  rw [rank_hull] at h
  exact (pts_mono U (sub_hull U F)).trans h

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Heavy cocircuits would give an arbitrarily tall ladder -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem coLayer :
    ∀ (n a k : ℕ), 4 ≤ n → 2 ≤ k →
      ∀ {E : Type} [Fintype E] (U : Space E) (F : Set E),
        OmitBoth n U → Flat U F → pts U F ≤ a * rk U F →
        0 < rk U F → Heavy U F k →
        ∃ (J H : Set E), J ⊆ H ∧ Layer (center U J) H F ∧ Heavy (center U J) H k ∧
          rk U F ≤ k * (1 + 2 ^ (2*a*k) * rk (center U J) H) := by
  intro n a k _ hk E _ U F _ flat dens pos heavy
  obtain ⟨D,rep⟩ := representatives U
  obtain ⟨C,hC,minimal⟩ := Set.exists_min_image {C | Cocut U F C}
    (fun C ↦ (D ∩ C).ncard) (Set.toFinite _) ((coSupport U F flat).1 pos)
  have best : Lightest U F C D := ⟨hC,minimal⟩
  let H := F \ C
  obtain ⟨rank,J,sub,layer,base⟩ := coStart U F C D k flat rep best heavy
  have high := heavy C hC
  have large (B) (cut : Cocut U H B) : rk U F < 2 * k * (D ∩ B).ncard := by
    refine high.trans_le ?_
    rw [mul_comm 2 k,mul_assoc]
    exact Nat.mul_le_mul_left _ (rank.trans (coHalf U F C D flat best B cut))
  have budget : 2*k * (D ∩ (H \ J)).ncard ≤ 2*a*k * rk U F := by
    have count := Set.ncard_le_ncard (show D ∩ (H \ J) ⊆ D ∩ F from fun _ h ↦ ⟨h.1,h.2.1.1⟩)
    rw [reps_in_flat rep flat] at count
    refine (Nat.mul_le_mul_left _ (count.trans dens)).trans_eq ?_
    ring
  obtain ⟨A,hA,step,highA,bound⟩ := coPrune U F H J D k _ _ hk sub layer large budget
  refine ⟨A,H,hA,step,highA,high.le.trans (Nat.mul_le_mul_left k ?_)⟩
  rw [← base,layer.rise,add_comm]
  exact Nat.add_le_add le_rfl bound

theorem tall :
    ∀ n k a t : ℕ, 4 ≤ n → 2 ≤ k →
      (∀ {E : Type} [Fintype E] (U : Space E), OmitBoth n U →
        ∀ H, pts U H ≤ a * rk U H) →
      ∃ r : ℕ, ∀ {E : Type} [Fintype E] (U : Space E) (F : Set E),
        OmitBoth n U → Flat U F → Heavy U F k → r ≤ rk U F →
        ∃ J ⊆ F, ∃ G : ℕ → Set E, Ladder (center U J) G t ∧
          (n+1)^2 ≤ rk (center U J) (G 0) ∧ G t = F := tall_of_layer coLayer

theorem smallCocircuit :
    ∀ n k : ℕ, 4 ≤ n → 2 ≤ k → ∃ r : ℕ,
      ∀ {E : Type} [Fintype E] (U : Space E) (F : Set E),
        OmitBoth n U → Flat U F → r ≤ rk U F →
        ∃ C, Cocut U F C ∧ k * rk U C ≤ rk U F := by
  intro n k hn hk
  obtain ⟨a,_,bound⟩ := density n hn
  obtain ⟨r,step⟩ := tall n k a (2 ^ ((n+1)^2) + 1) hn hk bound
  refine ⟨r,?_⟩
  intro E _ U F excluded flat big
  by_contra! heavy
  obtain ⟨J,_,G,lad,h,_⟩ := step U F excluded flat heavy big
  exact (Nat.not_succ_le_self _) (layerBound n _ G _ (paddedExclusion n U J excluded).1 lad h)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # A large-nullity suffix meeting a prescribed set in at most one rank -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Relations Mark Block
open scoped Classical

namespace Sparse

variable {E : Type} [Fintype E]

/-- Cover the labels by the rank-one flats and one additional flat for loops. -/
theorem group (V : Space E) (D : Set E) (a : ℕ)
    (many : (pts V D + 1) * a < D.ncard) :
    ∃ S ⊆ D, a < S.ncard ∧ rk V S ≤ 1 := by
  let G := insert (hull V ∅) (Points V D)
  let part := fun P : Set E ↦ (D ∩ P).toFinset
  have cover : D.toFinset ⊆ G.toFinset.biUnion part := by
    intro i hi
    have id := Set.mem_toFinset.mp hi
    by_cases loop : i ∈ hull V ∅
    · exact mem_biUnion.mpr ⟨_,Set.mem_toFinset.mpr (Set.mem_insert _ _),
        Set.mem_toFinset.mpr ⟨id,loop⟩⟩
    exact mem_biUnion.mpr ⟨_,Set.mem_toFinset.mpr (Set.mem_insert_of_mem _
      (singleton_point (sub_hull V D id) loop)),Set.mem_toFinset.mpr ⟨id,sub_hull V {i} rfl⟩⟩
  by_contra! small
  have limit (P : Set E) (hp : P ∈ G.toFinset) : (part P).card ≤ a := by
    have low : rk V P ≤ 1 := by
      rcases Set.mem_toFinset.mp hp with rfl | point
      · rw [rank_hull,rank_empty]
        omega
      exact point.2.1.le
    change (D ∩ P).toFinset.card ≤ a
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact le_of_not_gt (fun gt ↦ (small _ Set.inter_subset_left gt).not_ge
      ((Linking.mono V Set.inter_subset_right).trans low))
  have bound := (card_le_card cover).trans (card_biUnion_le_card_mul G.toFinset part a limit)
  simp only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at bound
  have size : G.ncard ≤ pts V D + 1 := Set.ncard_insert_le _ _
  exact many.not_ge (bound.trans (Nat.mul_le_mul_right _ size))

theorem enough {a α p r u d : ℕ} (big : 4 * (a+1) ≤ u) (small : 4 * α * (a+1) * r ≤ u)
    (bound : p ≤ α * r) (count : u ≤ d + 2) :
    (p+1)*a < d := by
  have scaled : 4 * (α*r*(a+1)) ≤ u := by
    rw [show 4 * (α*r*(a+1)) = 4 * α * (a+1) * r by ring]
    exact small
  have le := Nat.mul_le_mul_right (a+1) bound
  rw [Nat.mul_succ p] at le
  rw [Nat.add_mul,one_mul]
  omega

end Sparse

theorem sparseSuffix :
    open Matrix Module Binary Function in
    ∀ n a : ℕ, 4 ≤ n → ∃ k : ℕ, 2 ≤ k ∧
      ∀ {E : Type} [Fintype E] (U : Space E) (A : Set E), OmitBoth n U →
        4 * (a+1) ≤ nullity U Set.univ → nullity U A ≤ 2 →
        k * overlap U A Aᶜ ≤ nullity U Set.univ →
        ∃ B : Set E, Disjoint A B ∧ a ≤ nullity U B ∧ overlap U A B ≤ 1 := by
  intro n a hn
  obtain ⟨α,pos,linear⟩ := density n hn
  refine ⟨4*α*(a+1),?_,?_⟩
  · have := Nat.mul_le_mul_left (4*α) (show 1 ≤ a+1 by omega)
    omega
  intro E _ U A excluded big few small
  obtain ⟨J,sub,off,full,ind⟩ := rank_extend U A Aᶜ
  rw [Set.union_compl_self] at full
  have jr : rk U J = J.ncard := by
    have := Capacity.card U J
    have := Capacity.subadd U A J
    omega
  let D := (A ∪ J)ᶜ
  have count : nullity U Set.univ ≤ D.ncard + 2 := by
    have c := Set.ncard_add_ncard_compl (A ∪ J)
    rw [Set.ncard_union_eq off] at c
    unfold nullity at few ⊢
    rw [Set.ncard_univ]
    unfold D
    omega
  have rank : rk (center U J) D ≤ overlap U A Aᶜ := by
    have ds : D ⊆ Aᶜ := fun _ hi ha ↦ hi (Or.inl ha)
    have := Linking.mono (center U J) ds
    have eq := Outside.pin_rank U J Aᶜ
    rw [Set.union_eq_self_of_subset_right sub] at eq
    rw [overlap,Set.union_compl_self]
    omega
  have bound := (linear (center U J) (paddedExclusion n U J excluded).1 D).trans
    (Nat.mul_le_mul_left α rank)
  obtain ⟨S,inside,many,low⟩ := Sparse.group _ _ _ (Sparse.enough big small bound count)
  have dis : Disjoint (A ∪ J) S := Set.disjoint_left.mpr (fun _ h hs ↦ inside hs h)
  obtain ⟨asub,jsub⟩ := Set.disjoint_union_left.mp dis
  refine ⟨J ∪ S,Set.disjoint_union_right.mpr ⟨off,asub⟩,?_⟩
  have pin := Outside.pin_rank U J S
  rw [Set.union_comm] at pin
  have lo := Linking.mono U (show A ∪ J ⊆ A ∪ J ∪ S from Set.subset_union_left)
  rw [nullity,Set.ncard_union_eq jsub,overlap,← Set.union_assoc]
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Selecting a circuit away from the marked label -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Binary Relations Mark Block
open scoped Classical

/-- The circuit already accounts for at least one unit of nullity, offsetting
the possible rank lost by pinning the marked coordinate in the dual. -/
theorem Circuit.overlap_insert {E : Type} [Fintype E] {U : Space E} {C : Set E}
    (h : Circuit U C) (e : E) :
    overlap U (insert e C) (insert e C)ᶜ ≤ rk (center (dual U) {e}) C := by
  have pin := Outside.pin_rank (dual U) {e} C
  rw [Set.union_comm,Set.singleton_union] at pin
  have one := Capacity.card (dual U) {e}
  rw [Set.ncard_singleton] at one
  have := overlap_add_nullity U (insert e C)
  have := (h.nullity_insert e).1
  omega

theorem selectCircuit :
    open Finset Matrix Module Function in
    ∀ n k : ℕ, 4 ≤ n → 2 ≤ k → ∃ r : ℕ,
      ∀ {E : Type} [Fintype E] (U : Space E) (e : E),
        OmitBoth n U → r ≤ nullity U Set.univ →
        ∃ C : Set E, Circuit U C ∧ e ∉ C ∧ nullity U (insert e C) ≤ 2 ∧
          k * overlap U (insert e C) (insert e C)ᶜ ≤ nullity U Set.univ := by
  intro n k hn hk
  obtain ⟨r,small⟩ := smallCocircuit n k hn hk
  refine ⟨r+1,?_⟩
  intro E _ U e excluded big
  let V := center (dual U) {e}
  have total : rk V Set.univ + rk (dual U) {e} = nullity U Set.univ := by
    rw [nullity_univ]
    exact Height.pinned_rank _ (Set.subset_univ _)
  have one := Capacity.card (dual U) {e}
  rw [Set.ncard_singleton] at one
  have flat : Flat V Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (sub_hull V Set.univ)
  obtain ⟨C,cut,le⟩ := small V Set.univ
    (paddedExclusion n (dual U) {e} excluded.dual).1 flat (by omega)
  obtain ⟨lift,off⟩ := cut.unpin (Set.subset_univ _)
  have h := (circuitDual U C).mpr lift
  refine ⟨C,h,fun hit ↦ (off hit).2 rfl,(h.nullity_insert e).2,?_⟩
  exact (Nat.mul_le_mul_left k (h.overlap_insert e)).trans (le.trans (by omega))

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Pairing circuits of positive overlap

The two parts have additive ranks after pinning. In the original space
a full block gains one rank, enough to make every proper subset of the
pair independent but insufficient to make their union independent.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Blocks

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A C D : Set E} {P : Set (Set E)}

private theorem restore (U : Space E) (A S : Set E) :
    rk U S = rk (center U A) S + overlap U A S := by
  have pin := Outside.pin_rank U A S
  rw [Set.union_comm] at pin
  have := Capacity.subadd U A S
  unfold overlap
  omega

private theorem additive (h : Blocks U A P) (c : C ∈ P) (d : D ∈ P) (ne : C ≠ D)
    {X Y : Set E} (sx : X ⊆ C) (sy : Y ⊆ D) :
    rk (center U A) (X ∪ Y) = rk (center U A) X + rk (center U A) Y := by
  apply (overlap_zero_iff _ _ _).mp
  have sub : D ⊆ ⋃₀ (P \ {C}) := Set.subset_sUnion_of_mem ⟨d,ne.symm⟩
  exact Nat.eq_zero_of_le_zero ((overlap_mono _ sx (sy.trans sub)).trans_eq (h.skew C c))

/-- If the second block is incomplete, the union is independent. -/
private theorem partial_rank (h : Blocks U A P) (c : C ∈ P) (d : D ∈ P) (ne : C ≠ D)
    (hc : overlap U A C = 1) {S : Set E} (sub : S ⊆ C ∪ D) (miss : ¬ D ⊆ S) :
    rk U S = S.ncard := by
  have left : rk U (S ∩ C) = (S ∩ C).ncard := by
    rcases eq_or_ne (S ∩ C) C with eq | neq
    · rw [eq, restore U A C, hc, (h.circuit C c).card_eq]
    have strict : S ∩ C ⊂ C := Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_right,neq⟩
    have := (h.circuit C c).minimal _ strict
    have := restore U A (S ∩ C)
    have := Capacity.card U (S ∩ C)
    omega
  have right := (h.circuit D d).minimal (S ∩ D)
    ⟨Set.inter_subset_right,fun le ↦ miss (le.trans Set.inter_subset_left)⟩
  have dis : Disjoint (S ∩ C) (S ∩ D) :=
    (h.apart C c D d ne).mono Set.inter_subset_right Set.inter_subset_right
  have split : S ∩ C ∪ S ∩ D = S := by
    rw [← Set.inter_union_distrib_left,Set.inter_eq_self_of_subset_left sub]
  have sum := h.additive c d ne (X := S ∩ C) (Y := S ∩ D)
    Set.inter_subset_right Set.inter_subset_right
  have count := Set.ncard_union_eq dis
  rw [split] at sum count
  have := restore U A (S ∩ C)
  have := restore U A S
  have := overlap_mono U (Set.Subset.rfl (s := A)) (Set.inter_subset_left (s := S) (t := C))
  have := Capacity.card U S
  omega

theorem pair_pos (h : Blocks U A P) (c : C ∈ P) (d : D ∈ P) (ne : C ≠ D)
    (hc : overlap U A C = 1) (hd : overlap U A D = 1) : Circuit U (C ∪ D) := by
  constructor
  · have sub : C ∪ D ⊆ ⋃₀ P :=
      Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem d)
    have cost := (overlap_mono U Set.Subset.rfl sub).trans h.price
    rw [restore U A, h.additive c d ne Set.Subset.rfl Set.Subset.rfl,
      Set.ncard_union_eq (h.apart C c D d ne), (h.circuit C c).card_eq, (h.circuit D d).card_eq]
    omega
  intro S ss
  by_cases full : D ⊆ S
  · exact h.partial_rank d c ne.symm hd (ss.1.trans (Set.union_comm _ _).subset)
      (fun le ↦ ss.2 (Set.union_subset le full))
  exact h.partial_rank c d ne hc ss.1 full

end GroupOptimization.DeltaModularIP.Shared.Grid.Blocks

/-! # Extracting blocks with a common overlap

Every block overlaps the pinned shore by either zero or one. Restricting
to a subfamily preserves skewness and the total overlap bound.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A : Set E} {P Q : Set (Set E)}

theorem Blocks.subset (h : Blocks U A P) (sub : Q ⊆ P) : Blocks U A Q := by
  have incl := Set.sUnion_mono sub
  refine ⟨⟨fun C c ↦ h.nonempty C (sub c),
    fun C c D d ↦ h.apart C (sub c) D (sub d)⟩, h.outside.mono_right incl,
    fun C c ↦ h.circuit C (sub c), ?_, (overlap_mono _ Set.Subset.rfl incl).trans h.price⟩
  intro C c
  have le : ⋃₀ (Q \ {C}) ⊆ ⋃₀ (P \ {C}) :=
    Set.sUnion_mono (fun _ m ↦ ⟨sub m.1,m.2⟩)
  exact Nat.eq_zero_of_le_zero ((overlap_mono _ Set.Subset.rfl le).trans_eq (h.skew C (sub c)))

theorem levelBlocks :
    open Finset Matrix Module Binary Function in
    ∀ {E : Type} [Fintype E] (U : Space E) (A : Set E) (P : Set (Set E)) (d : ℕ),
      Blocks U A P → 2*d ≤ P.ncard + 1 →
      ∃ Q ⊆ P, Q.ncard = d ∧ Blocks U A Q ∧
        ∃ ε : ℕ, ε ≤ 1 ∧ ∀ C ∈ Q, overlap U A C = ε := by
  intro E _ U A P d h many
  let Z := {C : Set E | overlap U A C = 0}
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard P Z
  by_cases enough : d ≤ (P ∩ Z).ncard
  · obtain ⟨Q,sub,card⟩ := Set.exists_subset_card_eq enough
    have inside := sub.trans Set.inter_subset_left
    exact ⟨Q,inside,card,h.subset inside,0,by decide,fun _ m ↦ (sub m).2⟩
  obtain ⟨Q,sub,card⟩ := Set.exists_subset_card_eq (show d ≤ (P \ Z).ncard by omega)
  have inside := sub.trans Set.sdiff_subset
  refine ⟨Q,inside,card,h.subset inside,1,le_rfl,?_⟩
  intro C c
  have pos : overlap U A C ≠ 0 := (sub c).2
  have le := (overlap_mono U Set.Subset.rfl (Set.subset_sUnion_of_mem (inside c))).trans h.price
  omega

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Compressing the interface by pinning

Extend the second shore by independent labels in the first. The overlap
bound implies that at most one additional label is needed to span the
first shore.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Compression

open Mark Relations Block

variable {E : Type} [Fintype E] {U : Space E} {A B I : Set E} {f : E}

theorem choose_mark (ne : A.Nonempty) (small : overlap U A B ≤ 1) :
    ∃ I ⊆ A, ∃ f ∈ A, rk U (B ∪ I) = rk U B + rk U I ∧ rk U (insert f I) = rk U A := by
  obtain ⟨I,sub,_,eq,ind⟩ := rank_extend U B A
  have free := Capacity.card U I
  have bd := Capacity.subadd U B I
  rw [Set.union_comm B A] at eq
  unfold overlap at small
  obtain ⟨J,js,_,span,dim⟩ := rank_extend U I A
  rw [Set.union_eq_self_of_subset_left sub] at span
  have one : J.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨f,hf,only⟩ : ∃ f ∈ A, J ⊆ {f} := by
    rcases J.eq_empty_or_nonempty with rfl | ⟨f,hf⟩
    · exact ⟨ne.choose,ne.choose_spec,Set.empty_subset _⟩
    exact ⟨f,js hf,fun _ hi ↦ one hi hf⟩
  refine ⟨I,sub,f,hf,by omega,le_antisymm (Linking.mono U (Set.insert_subset hf sub)) ?_⟩
  rw [← span]
  exact Linking.mono U (Set.union_subset (Set.subset_insert _ _)
    (only.trans (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))

theorem pin_keep (ind : rk U (B ∪ I) = rk U B + rk U I) {X : Set E} (sub : X ⊆ B) :
    rk (center U I) X = rk U X := by
  have := rank_gain U I sub
  have := Capacity.subadd U X I
  have := Outside.pin_rank U I X
  omega

theorem pin_read (sub : I ⊆ A) (hf : f ∈ A) (span : rk U (insert f I) = rk U A)
    (Y : Set E) : rk (center U I) (insert f Y) + rk U I = rk U (A ∪ Y) := by
  rw [Outside.pin_rank, Set.insert_union, Set.union_comm Y, ← Set.insert_union]
  have incl := Set.insert_subset hf sub
  have := rank_gain U Y incl
  exact le_antisymm (Linking.mono U (Set.union_subset_union_left Y incl)) (by omega)

end GroupOptimization.DeltaModularIP.Shared.Grid.Compression

/-! # Compression to a single marked label

After pinning, free all positions outside the marked restriction.
Such positions belong to no circuit, and the retained ranks determine
both the desired overlaps and the lower bound on nullity.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Mark Relations Block

namespace Compression

variable {E : Type} [Fintype E] {U : Space E} {S T C : Set E}

theorem retained (U : Space E) (sub : S ⊆ T) : rk (free U Tᶜ) S = rk U S := by
  have diff : S \ Tᶜ = S := by ext i; simp; exact fun h ↦ sub h
  have empty : S ∩ Tᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.2 (sub h.1)
  rw [freeRank,diff,empty,Set.ncard_empty,add_zero]

theorem circuit_sub (h : Circuit (free U Tᶜ) C) : C ⊆ T := by
  by_contra miss
  obtain ⟨i,hi,out⟩ := Set.not_subset.mp miss
  have ss : C \ Tᶜ ⊂ C := ⟨Set.sdiff_subset,fun inc ↦ (inc hi).2 out⟩
  have dep := h.dep
  have ind := h.minimal _ ss
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard C Tᶜ
  rw [freeRank] at dep
  have keep : C \ Tᶜ ⊆ T := fun _ h ↦ not_not.mp h.2
  rw [retained U keep] at ind
  omega

theorem nullity_univ (U : Space E) (B : Set E) :
    nullity U B ≤ nullity U Set.univ := by
  have rank := Capacity.subadd U B (Set.univ \ B)
  rw [Set.union_sdiff_cancel (Set.subset_univ B)] at rank
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard Set.univ B
  rw [Set.univ_inter] at count
  have := Capacity.card U (Set.univ \ B)
  unfold nullity
  omega

end Compression

open Compression

theorem compressMark :
    open Finset Matrix Module Binary Function in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (A B : Set E),
      OmitBoth n U → A.Nonempty → Disjoint A B → overlap U A B ≤ 1 →
      ∃ V : Space E, ∃ f : E, OmitBoth n V ∧ Compresses U V A B f ∧
        nullity U B ≤ nullity V Set.univ := by
  intro E _ n U A B omitBoth ne _ small
  obtain ⟨I,sub,f,hf,ind,span⟩ := choose_mark ne small
  let V := free (center U I) (insert f B)ᶜ
  have keep (X : Set E) (sx : X ⊆ B) : rk V X = rk U X :=
    (retained _ (sx.trans (Set.subset_insert f B))).trans (pin_keep ind sx)
  have read (Y : Set E) (sy : Y ⊆ B) :
      rk V (insert f Y) + rk U I = rk U (A ∪ Y) := by
    rw [show rk V (insert f Y) = rk (center U I) (insert f Y) from
      retained _ (Set.insert_subset_insert sy)]
    exact pin_read sub hf span Y
  refine ⟨V,f,(paddedExclusion n _ _ (paddedExclusion n U I omitBoth).1).2,
    ⟨hf,keep,?_,?_⟩,?_⟩
  · intro X sx Y sy
    have l := read Y sy
    have r := read (X ∪ Y) (Set.union_subset sx sy)
    have comm : X ∪ (A ∪ Y) = A ∪ (X ∪ Y) := Set.union_left_comm _ _ _
    unfold overlap
    rw [keep X sx, Set.union_insert, comm]
    omega
  · intro C circuit avoid i hi
    exact (Set.mem_insert_iff.mp (circuit_sub circuit hi)).resolve_left
      (fun eq ↦ avoid (eq ▸ hi))
  · have eq : nullity U B = nullity V B := by
      unfold nullity
      rw [keep B Set.Subset.rfl]
    exact eq.trans_le (Compression.nullity_univ V B)

end GroupOptimization.DeltaModularIP.Shared.Grid
