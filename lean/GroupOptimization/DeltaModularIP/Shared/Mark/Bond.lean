import GroupOptimization.DeltaModularIP.Shared.Mark.Pool
import GroupOptimization.DeltaModularIP.Shared.Pair.CellGraph
import GroupOptimization.DeltaModularIP.Shared.Wing.Merge
import Mathlib.Combinatorics.Hall.Basic

/-! # Duality on panels of distinct surviving labels

Extend a test word by zero along the panel injection. Orthogonality to
the pinned space means this extension differs from an original dual word
only on the pins. The original dual word therefore vanishes at all
the coordinates required by the complementary pinning operation.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Block Replication Wing Function
open scoped Classical

namespace PanelDuality

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule (ZMod 2) (ι → ZMod 2)}
    {H : Set ι} {f : κ → ι}

theorem dual_center {x : ι → ZMod 2} :
    x ∈ dual (center V H) ↔ ∃ z ∈ dual V, ∀ i ∉ H, z i = x i := by
  rw [center,dual_inf]
  constructor
  · intro hx
    obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨z,hz,fun i hi ↦ ?_⟩
    have mem : (Pi.single i 1 : ι → ZMod 2) ∈ LinearMap.ker (restrictCoords (ZMod 2) H) := by
      apply LinearMap.mem_ker.mpr
      funext j
      have ne : j.val ≠ i := fun h ↦ hi (h ▸ j.property)
      simp [ne]
    have zero := mem_dual.mp hw _ mem
    rw [single_dotProduct,one_mul] at zero
    simp [zero]
  rintro ⟨z,hz,eq⟩
  refine Submodule.mem_sup.mpr ⟨z,hz,x-z,mem_dual.mpr ?_,add_sub_cancel ..⟩
  intro y hy
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ H
  · have zero : y i = 0 := congrFun (LinearMap.mem_ker.mp hy) ⟨i,hi⟩
    rw [zero,zero_mul]
  simp [eq i hi]

theorem dual_copies (inj : Injective f) (off : ∀ i, f i ∉ H) :
    dual (copies (center V H) f) = copies (center (dual V) (H ∪ Set.range f)ᶜ) f := by
  ext x
  let w : ι → ZMod 2 := ∑ j, Pi.single (f j) (x j)
  have atLabel (i : κ) : w (f i) = x i := by
    simp [w,Pi.single_apply,inj.eq_iff]
  have elsewhere (i : ι) (h : i ∉ Set.range f) : w i = 0 := by
    have ne (j : κ) : i ≠ f j := fun eq ↦ h ⟨j,eq.symm⟩
    simp [w,ne]
  have pair (y : ι → ZMod 2) : y ⬝ᵥ w = read (ZMod 2) f y ⬝ᵥ x := by
    simp only [w,dotProduct,Finset.sum_apply,Finset.mul_sum,read_apply]
    rw [Finset.sum_comm]
    simp [Pi.single_apply]
  have test : x ∈ dual (copies (center V H) f) ↔ w ∈ dual (center V H) := by
    constructor
    · intro hx
      exact mem_dual.mpr fun y hy ↦ (pair y).trans
        (mem_dual.mp hx _ (mem_copies.mpr ⟨y,hy,rfl⟩))
    intro hw
    apply mem_dual.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact (pair y).symm.trans (mem_dual.mp hw _ hy)
  rw [test,dual_center,mem_copies]
  constructor
  · rintro ⟨z,hz,eq⟩
    refine ⟨z,mem_center_iff.mpr ⟨hz,?_⟩,funext fun i ↦ (eq _ (off i)).trans (atLabel i)⟩
    intro i hi
    exact (eq i (fun mem ↦ hi (.inl mem))).trans (elsewhere i (fun mem ↦ hi (.inr mem)))
  rintro ⟨z,hz,eq⟩
  obtain ⟨mem,zero⟩ := mem_center_iff.mp hz
  refine ⟨z,mem,fun i hi ↦ ?_⟩
  by_cases label : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := label
    exact (congrFun eq j).trans (atLabel j).symm
  exact (zero i (fun hit ↦ label (hit.resolve_left hi))).trans (elsewhere i label).symm

end PanelDuality

theorem dualPanel :
    open Finset Matrix Module in
    ∀ {ι : Type} [Fintype ι] {n : ℕ} (V : Submodule (ZMod 2) (ι → ZMod 2))
      (H : Set ι) (r f : Fin n → Fin 3 → ι),
      Injective (labels r f) → (∀ x, labels r f x ∉ H) →
        dual (panel V H r f) = panel (dual V) (H ∪ Set.range (labels r f))ᶜ r f := by
  intro ι _ n V H r f inj off
  exact PanelDuality.dual_copies inj off

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Distinct unpinned labels from independent group potentials -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Replication Wing Block Finset

namespace Paint

variable {ι : Type} {n : ℕ} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {H : Set ι} {r f : Fin n → Fin 3 → ι} {cog : Bool} {b : Fin n → Bool}

theorem nonzero (s : Bool) (j : Fin 3) : ∃ a : Triple, voltage s a 0 j ≠ 0 := by
  have h : ∀ (t : Bool) (k : Fin 3), ∃ x y z : ZMod 2,
      voltage t ![x,y,z] 0 k ≠ 0 := by decide
  obtain ⟨x,y,z,hz⟩ := h s j
  exact ⟨_,hz⟩

theorem separate (s : Bool) (j l : Fin 3)
    (h : ∀ a : Triple, voltage s a 0 j = voltage s a 0 l) : j = l := by
  have test : ∀ (t : Bool) (j l : Fin 3),
      (∀ x y z : ZMod 2, voltage t ![x,y,z] 0 j = voltage t ![x,y,z] 0 l) →
        j = l := by decide
  exact test s j l fun _ _ _ ↦ h _

theorem distinct (s : Fin n → Bool) (g : Fin n → Fin 3 → ι)
    (h : ∀ a : Fin n → Triple, ∃ y ∈ center U H,
      ∀ i j, y (g i j) = voltage (s i) (a i) 0 j) :
    (∀ i j, g i j ∉ H) ∧ (∀ i j k l, g i j = g k l → i = k ∧ j = l) := by
  constructor
  · intro i j hi
    obtain ⟨v,hv⟩ := nonzero (s i) j
    obtain ⟨y,hy,eq⟩ := h fun _ ↦ v
    exact hv ((eq i j).symm.trans ((mem_center_iff.mp hy).2 _ hi))
  intro i j k l he
  have test (a : Fin n → Triple) :
      voltage (s i) (a i) 0 j = voltage (s k) (a k) 0 l := by
    obtain ⟨y,_,eq⟩ := h a
    rw [← eq,← eq,he]
  have same : i = k := by
    by_contra ne
    obtain ⟨v,hv⟩ := nonzero (s i) j
    have eq := test fun t ↦ if t = i then v else 0
    apply hv
    cases hk : s k <;> simpa [Ne.symm ne,hk,voltage] using eq
  subst k
  exact ⟨rfl,separate (s i) j l fun v ↦ test fun _ ↦ v⟩

theorem surviving (h : Paints cog b (panel U H r f))
    (cross : ∀ i j k l, r i j ≠ f k l) :
    Function.Injective (labels r f) ∧ ∀ x, labels r f x ∉ H := by
  have lift (a : Fin n → Triple) : ∃ y ∈ center U H,
      (∀ i j, y (r i j) = voltage cog (a i) 0 j) ∧
      (∀ i j, y (f i j) = voltage (b i) (a i) 0 j) := by
    let x : Panel n → ZMod 2 := fun z ↦ Sum.elim (voltage cog (a z.1) 0)
      (voltage (b z.1) (a z.1) 0) z.2
    have hx := (h x).mpr fun i ↦ ⟨a i,0,0,fun _ ↦ rfl,fun _ ↦ rfl⟩
    obtain ⟨y,hy,eq⟩ := mem_copies.mp hx
    exact ⟨y,hy,fun i j ↦ congrFun eq (i,.inl j),fun i j ↦ congrFun eq (i,.inr j)⟩
  obtain ⟨offL,injL⟩ := distinct (U := U) (H := H) (fun _ ↦ cog) r (by
    intro a
    obtain ⟨y,hy,eq,_⟩ := lift a
    exact ⟨y,hy,eq⟩)
  obtain ⟨offR,injR⟩ := distinct (U := U) (H := H) b f (by
    intro a
    obtain ⟨y,hy,_,eq⟩ := lift a
    exact ⟨y,hy,eq⟩)
  constructor
  · rintro ⟨i,j|j⟩ ⟨k,l|l⟩ eq
    · obtain ⟨rfl,rfl⟩ := injL i j k l eq
      rfl
    · exact (cross i j k l eq).elim
    · exact (cross k l i j eq.symm).elim
    obtain ⟨rfl,rfl⟩ := injR i j k l eq
    rfl
  rintro ⟨i,j|j⟩
  · exact offL i j
  exact offR i j

end Paint

theorem exhibitPaint :
    open Matrix Module Binary Function in
    open scoped Classical in
    ∀ {ι C V : Type} [Fintype ι] [Fintype C] {n : ℕ} (G : Ends ι V)
      (e : C → Fin 3 → ι) (τ : Fin n → C) (f : Fin n → Fin 3 → ι)
      (cog : Bool) (b : Fin n → Bool) (H : Set ι), Injective τ →
      (∀ i j k l, e (τ i) j ≠ f k l) → Paints cog b (panel (tension G) H (e ∘ τ) f) →
        Exhibits (model G cog) e univ n := by
  intro ι C V _ _ n G e τ f cog b H inj cross h
  obtain ⟨unique,off⟩ := Paint.surviving h cross
  have eq := readPaint cog b _ h
  cases cog
  · exact ⟨τ,f,H,_,inj,fun _ ↦ mem_univ _,unique,off,eq⟩
  let Z := (H ∪ Set.range (labels (e ∘ τ) f))ᶜ
  refine ⟨τ,f,Z,fun i ↦ xor true (b i),inj,fun _ ↦ mem_univ _,unique,
    fun x hx ↦ hx (.inr ⟨x,rfl⟩),?_⟩
  exact (dualPanel (tension G) H _ _ unique off).symm.trans eq

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Assigning entire blocks to shores of the original center -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Majorities

open Module Binary Block Wing Finset
open scoped Classical

variable {ι C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {S D : Set ι}

/-- Vanishing on the shore forces vanishing on the block. -/
def Knows (U : Submodule (ZMod 2) (ι → ZMod 2)) (S D : Set ι) : Prop :=
  ∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∀ j ∈ D, x j = 0

theorem Knows.rank [Fintype ι] (h : Knows U S D) :
    finrank (ZMod 2) (project U D) ≤ finrank (ZMod 2) (project U S) := by
  have sub : U ⊓ LinearMap.ker (restrictCoords (ZMod 2) S) ≤
      U ⊓ LinearMap.ker (restrictCoords (ZMod 2) D) := by
    rintro x ⟨hx,hx'⟩
    refine ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ h x hx ?_ i i.property)⟩
    exact fun j hj ↦ congrFun (LinearMap.mem_ker.mp hx') ⟨j,hj⟩
  have h₁ := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) S)
  have h₂ := finrank_map_add_finrank_inf_ker U (restrictCoords (ZMod 2) D)
  have h₃ := Submodule.finrank_mono sub
  unfold project
  omega

theorem opposite (e : Fin 3 → ι) (S : Set ι) : votes e Sᶜ ↔ ¬ votes e S := by
  simp only [votes, Set.mem_compl_iff]
  tauto

/-- Any two coordinates determine the whole marked block. -/
theorem marked {e : Fin 3 → ι} (reads : ReadsAll U D e) (h : votes e S) :
    Knows U S D := by
  intro x hx zero
  apply reads.2.2 x hx
  have sum : x (e 2) = x (e 0) + x (e 1) :=
    (reads.2.1.2 _ _ _).mp ⟨x,hx,rfl,rfl,rfl⟩
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · intro i
    fin_cases i <;> simp [sum, zero _ a, zero _ b]
  · have eq : x (e 1) = 0 := by simpa [zero _ a,zero _ b] using sum.symm
    intro i
    fin_cases i <;> simp [eq, zero _ a, zero _ b]
  · have eq : x (e 0) = 0 := by simpa [zero _ a,zero _ b] using sum.symm
    intro i
    fin_cases i <;> simp [eq, zero _ a, zero _ b]

/-- Witnesses to both failures would give a represented sum nonzero on
two words of disjoint support. -/
theorem either [Fintype ι] {P : Set ι → Prop} {p : ι → C} {I : Set ι}
    (sys : System U P p I) (c : C) (S : Set ι) :
    Knows (center U I) S (fiber p c) ∨ Knows (center U I) Sᶜ (fiber p c) := by
  by_contra bad
  unfold Knows at bad
  push Not at bad
  obtain ⟨⟨x,hx,left,i,hi,ni⟩,⟨y,hy,right,j,hj,nj⟩⟩ := bad
  have yi := right i (fun h ↦ ni (left i h))
  have xj := left j (by by_contra h; exact nj (right j h))
  have ne : i ≠ j := fun eq ↦ ni (eq.symm ▸ xj)
  have two : 2 ≤ Nat.card (fiber p c) := by
    rw [Nat.card_coe_set_eq]
    have sub : ({i,j} : Set ι) ⊆ fiber p c := Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)
    simpa [ne] using Set.ncard_le_ncard sub
  have sums := (sys.wings c two).2.1.sums
  obtain ⟨k,_,eq⟩ := sums i hi j hj ⟨x,hx,fun he ↦ ni (he.trans xj)⟩
  have xk : x k ≠ 0 := by rwa [eq x hx,xj,add_zero]
  have yk := right k (fun h ↦ xk (left k h))
  rw [eq y hy,yi,zero_add] at yk
  exact nj yk

end GroupOptimization.DeltaModularIP.Shared.Mark.Majorities

/-! # Transferring linkedness to the center

Assign each marked block by majority and each other block to any
determining shore. Clearing leaves the order of this whole-block cut
unchanged, and each of its two projected ranks is bounded separately.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Module Binary Block Wing Finset
open scoped Classical

namespace Majorities

theorem assign {ι C : Type} [Fintype ι] [Fintype C]
    {B : Submodule (ZMod 2) (ι → ZMod 2)} {P : Set ι → Prop}
    {p : ι → C} {I : Set ι} {M : Finset C} {e : ↥M → Fin 3 → ι}
    (sys : System B P p I)
    (reads : ∀ c : ↥M, ReadsAll (center B I) (fiber p c.val) (e c)) (S : Set ι) :
    ∃ T : Finset C, (∀ c : ↥M, c.val ∈ T ↔ votes (e c) S) ∧
      Knows (center B I) S (region p T) ∧ Knows (center B I) Sᶜ (region p T)ᶜ := by
  let T := univ.filter fun c : C ↦ if hc : c ∈ M then votes (e ⟨c,hc⟩) S
    else Knows (center B I) S (fiber p c)
  have mark (c : ↥M) : c.val ∈ T ↔ votes (e c) S := by simp [T,c.property]
  refine ⟨T,mark,?_,?_⟩
  · intro x hx zero i hi
    change p i ∈ T at hi
    by_cases hm : p i ∈ M
    · exact marked (reads ⟨p i,hm⟩) ((mark ⟨p i,hm⟩).mp hi) x hx zero i rfl
    have ok : Knows (center B I) S (fiber p (p i)) := by simpa [T,hm] using hi
    exact ok x hx zero i rfl
  intro x hx zero i hi
  change p i ∉ T at hi
  by_cases hm : p i ∈ M
  · have vote := (opposite _ _).mpr (mt (mark ⟨p i,hm⟩).mpr hi)
    exact marked (reads ⟨p i,hm⟩) vote x hx zero i rfl
  have bad : ¬ Knows (center B I) S (fiber p (p i)) := by simpa [T,hm] using hi
  exact ((either sys (p i) S).resolve_left bad) x hx zero i rfl

end Majorities

theorem transfer :
    open Matrix Function in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (P : Set ι → Prop) (p : ι → C) (I : Set ι) (M : Finset C) (e : ↥M → Fin 3 → ι),
      System B P p I → Linked (order B p) M →
      (∀ c : ↥M, ReadsAll (center B I) (fiber p c.val) (e c)) →
        Links (center B I) e univ 0 := by
  intro ι C _ _ B P p I M e sys linked reads S
  obtain ⟨T,mark,left,right⟩ := Majorities.assign sys reads S
  have a : (side e univ S).card ≤ (M ∩ T).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro c hc
    exact mem_inter.mpr ⟨c.property,(mark c).mpr (mem_filter.mp hc).2⟩
  have b : (side e univ Sᶜ).card ≤ (M \ T).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro c hc
    have no := (Majorities.opposite _ _).mp (mem_filter.mp hc).2
    exact mem_sdiff.mpr ⟨c.property,mt (mark c).mp no⟩
  rw [add_zero]
  refine (Nat.mul_le_mul_left 2 (min_le_min a b)).trans ((linked T).trans ?_)
  unfold Wing.order
  rw [← (clear_eq B p I (region p T) sys.pins (region_whole p T)).2]
  exact Nat.sub_le_sub_right (Nat.add_le_add left.rank right.rank) _

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Assigning the retained positions to a shore of a clean cut -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Stopping

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

open Majorities

variable {ι C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {X Q H : Set ι} {e : C → Fin 3 → ι}

theorem either (s : Sums B Q Set.univ) (T : Set ι) :
    Knows B T Q ∨ Knows B Tᶜ Q := by
  by_contra bad
  unfold Knows at bad
  push Not at bad
  obtain ⟨⟨x,hx,left,i,hi,ni⟩,⟨y,hy,right,j,hj,nj⟩⟩ := bad
  have yi := right i (fun h ↦ ni (left i h))
  have xj := left j (by by_contra h; exact nj (right j h))
  obtain ⟨k,_,eq⟩ := s i hi j hj ⟨x,hx,fun h ↦ ni (h.trans xj)⟩
  have xk : x k ≠ 0 := by rwa [eq x hx,xj,add_zero]
  have yk := right k (fun h ↦ xk (left k h))
  rw [eq y hy,yi,zero_add] at yk
  exact nj yk

theorem sums_project {R : Set ι} (s : Sums B Q R) :
    Sums (project B R) (Subtype.val ⁻¹' Q) Set.univ := by
  rintro i hi j hj ⟨_,⟨x,hx,rfl⟩,ne⟩
  obtain ⟨k,hk,eq⟩ := s i hi j hj ⟨x,hx,ne⟩
  refine ⟨⟨k,hk⟩,Set.mem_univ _,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact eq y hy

def Fits (U : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    (A S : Set ι) : Prop :=
  Knows U Sᶜ A ∧ ∀ c j, e c j ∈ S → e c j ∉ A

theorem select [Fintype C] {r : C → Fin 3 → ↥(Q ∪ Xᶜ)}
    (tag : ∀ c j, (r c j).val = e c j) (h : Movable B e X Q H)
    (S : Set ↥(Q ∪ Xᶜ)) (clean : Clean r univ S) :
    let W := project (center B H) (Q ∪ Xᶜ)
    Fits W r (Subtype.val ⁻¹' Q) S ∨ Fits W r (Subtype.val ⁻¹' Q) Sᶜ := by
  intro W
  rcases h with ⟨c,hq⟩ | ⟨bare,sums⟩
  · have eq (x : ↥(Q ∪ Xᶜ)) (hx : x.val ∈ Q) : x ∈ S ↔ votes (r c) S := by
      obtain ⟨j,hj⟩ := hq hx
      have ex : x = r c j := Subtype.ext (hj.symm.trans (tag c j).symm)
      rw [ex]
      exact clean c (mem_univ _) j
    by_cases m : votes (r c) S
    · right
      rw [Fits,compl_compl]
      exact ⟨fun _ _ z x hx ↦ z x ((eq x hx).mpr m),
        fun _ _ out hx ↦ out ((eq _ hx).mpr m)⟩
    exact .inl ⟨fun _ _ z x hx ↦ z x (fun a ↦ m ((eq x hx).mp a)),
      fun _ _ inside hx ↦ m ((eq _ hx).mp inside)⟩
  have none (c) (j) : (r c j).val ∉ Q := by rw [tag]; exact bare c j
  rcases either (sums_project sums) S with a | b
  · right
    rw [Fits,compl_compl]
    exact ⟨a,fun c j _ ↦ none c j⟩
  exact .inl ⟨b,fun c j _ ↦ none c j⟩

end GroupOptimization.DeltaModularIP.Shared.Mark.Stopping

end

/-! # Moving a compressed set without changing the vote -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Stopping

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

open Majorities Thinning

variable {ι C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {X Q H : Set ι} {e : C → Fin 3 → ι}

variable [Fintype ι] [Fintype C] {r : C → Fin 3 → ↥(Q ∪ Xᶜ)}

theorem Fits.bound
    (h : Frame B e) (tag : ∀ c j, (r c j).val = e c j)
    (q : Q ⊆ X) (pins : H ⊆ X \ Q) (ord : Holds B X Q H (cutOrder B X))
    {S : Set ↥(Q ∪ Xᶜ)}
    (fit : Fits (project (center B H) (Q ∪ Xᶜ)) r (Subtype.val ⁻¹' Q) S) :
    2 * min (side r univ S).card (side r univ Sᶜ).card ≤
      cutOrder (project (center B H) (Q ∪ Xᶜ)) S := by
  let D := Q ∪ Xᶜ
  let W := project (center B H) D
  let A := (Subtype.val '' S) ∩ Xᶜ
  let T : Set D := Subtype.val ⁻¹' A
  have mem (i : D) : i ∈ T ↔ i ∈ S ∧ i.val ∈ Xᶜ := by
    change (i.val ∈ Subtype.val '' S ∧ i.val ∈ Xᶜ) ↔ _
    refine and_congr_left' ⟨?_,fun hi ↦ ⟨i,hi,rfl⟩⟩
    rintro ⟨j,hj,eq⟩
    exact (Subtype.ext eq : j = i) ▸ hj
  have left : Knows W S T := fun _ _ z i hi ↦ z i ((mem i).mp hi).1
  have right : Knows W Sᶜ Tᶜ := by
    intro x hx z i hi
    by_cases a : i ∈ S
    · have out : i.val ∉ Xᶜ := fun b ↦ hi ((mem i).mpr ⟨a,b⟩)
      exact fit.1 x hx z i (i.property.resolve_right out)
    exact z i a
  have order : cutOrder B A ≤ cutOrder W S := by
    apply (exteriorOrder B X Q H A q pins ord Set.inter_subset_right).trans
    exact Nat.sub_le_sub_right (Nat.add_le_add left.rank right.rank) _
  have pos (c j) : e c j ∈ A ↔ r c j ∈ S := by
    rw [← tag]
    change r c j ∈ T ↔ _
    rw [mem]
    exact ⟨And.left,fun a ↦ ⟨a,(r c j).property.resolve_left (fit.2 c j a)⟩⟩
  have same : side e univ A = side r univ S := by
    exact filter_congr fun c _ ↦ by simp only [votes,pos]
  have opp : side e univ Aᶜ = side r univ Sᶜ := by
    exact filter_congr fun c _ ↦ by simp only [votes,Set.mem_compl_iff,pos]
  have := h.links A
  rw [same,opp,Nat.add_zero] at this
  exact this.trans order

end GroupOptimization.DeltaModularIP.Shared.Mark.Stopping

end

/-! # A minimal labelled minor admits no proper movable replacement -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

open Stopping Thinning

theorem stop :
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (e : C → Fin 3 → ι) (X Q H : Set ι), Smallest B e → Q ⊆ X → H ⊆ X \ Q →
      Bare e (X \ Q) → Movable B e X Q H → Holds B X Q H (cutOrder B X) → X ⊆ Q := by
  intro ι C _ _ B e X Q H h q pins bare move ord
  let D := Q ∪ Xᶜ
  have onD (c j) : e c j ∈ D := or_iff_not_imp_right.mpr fun y ↦
    by_contra fun z ↦ bare c j ⟨by_contra y,z⟩
  let r : C → Fin 3 → ↥D := fun c j ↦ ⟨e c j,onD c j⟩
  let W := project (center B H) D
  have minor : Tagged B e W r := by
    refine ⟨Subtype.val,H,Subtype.val_injective,?_,fun _ _ ↦ rfl,rfl⟩
    intro i hi
    exact i.property.elim (pins hi).2 (fun a ↦ a (pins hi).1)
  have sep : Separated r univ := fun c hc d hd ne i j eq ↦
    h.separate c hc d hd ne i j (congrArg Subtype.val eq)
  have sums (c) (_ : c ∈ univ) : SumLaw W (r c) := by
    rintro _ ⟨x,hx,rfl⟩
    exact h.sums c x hx.1
  have good : Links W r univ 0 := by
    intro S
    obtain ⟨T,clean,same,le⟩ := Mark.round W r univ S sep sums
    have ha := partition r univ S
    have hb := partition r univ T
    rw [same] at hb
    have opp : (side r univ Sᶜ).card = (side r univ Tᶜ).card := by omega
    rw [Nat.add_zero,opp,← same]
    apply le_trans _ le
    have tag : ∀ c j, (r c j).val = e c j := fun _ _ ↦ rfl
    rcases Stopping.select tag move T clean with a|b
    · exact Fits.bound h.toFrame tag q pins ord a
    have b' := Fits.bound h.toFrame tag q pins ord b
    rw [compl_compl,cutOrder_compl,min_comm] at b'
    exact b'
  have size := h.least W r minor good
  intro i hi
  by_contra hn
  have absent : i ∉ D := fun x ↦ x.elim hn (fun n ↦ n hi)
  exact (not_lt_of_ge size) (Fintype.card_subtype_lt absent)

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Rank preservation when donating labels to a shore

If the receiving shore already determines all the donated coordinates,
its rank stays fixed. Removing them one at a time would have to pass
through rank k on the losing shore before going below it. The lower
bound on cut order rules out even the first rank drop.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Rounding

open Binary Module Majorities

variable {ι : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {X T : Set ι} {k : ℕ}

theorem size (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) :
    rk B X ≤ Nat.card X := by
  classical
  simpa [rk, Nat.card_eq_fintype_card, finrank_pi] using (project B X).finrank_le

theorem donate (eq : cutOrder B X = k) (left : k < rk B X) (right : k < rk B Xᶜ)
    (lower : ∀ S : Set ι, k ≤ Nat.card S → k ≤ Nat.card ↥(Sᶜ : Set ι) → k ≤ cutOrder B S)
    (U : Set ι) (bound : rk B (Xᶜ ∪ U) ≤ rk B Xᶜ) : rk B (X \ U) = rk B X := by
  induction U, Set.toFinite U using Set.Finite.induction_on with
  | empty => simp
  | @insert a U _ _ ih =>
    have old := ih ((Linking.mono B (Set.union_subset_union_right Xᶜ
      (Set.subset_insert a U))).trans bound)
    let Y := X \ insert a U
    have loses : k ≤ rk B Y := by
      have sub : X \ U ⊆ insert a Y := by
        intro x hx
        by_cases h : x = a
        · exact .inl h
        exact .inr ⟨hx.1,fun mem ↦ hx.2 (mem.resolve_left h)⟩
      have le : rk B (X \ U) ≤ rk B Y + 1 :=
        (Linking.mono B sub).trans (Saturation.finrank_project_insert_le B Y a)
      omega
    have opp : rk B Yᶜ = rk B Xᶜ := by
      have h : Yᶜ = Xᶜ ∪ insert a U := by ext; simp [Y]; tauto
      rw [h]
      exact le_antisymm bound (Linking.mono B Set.subset_union_left)
    have ord := lower Y (loses.trans (size B _))
      ((right.le.trans_eq opp.symm).trans (size B _))
    have dim (S) : cutOrder B S + finrank (ZMod 2) B = rk B S + rk B Sᶜ :=
      cutOrder_add_finrank B S
    have := dim X
    have := dim Y
    change rk B Y = _
    exact le_antisymm (Linking.mono B Set.sdiff_subset) (by omega)

/-- Equal rank on a subset makes the vanishing kernels identical. -/
theorem knows_of_eq {Y : Set ι} (sub : Y ⊆ X) (eq : rk B Y = rk B X) :
    Knows B Y X := by
  let Z := fun S ↦ B ⊓ LinearMap.ker (restrictCoords (ZMod 2) S)
  have dim (S) : rk B S + finrank (ZMod 2) (Z S) = finrank (ZMod 2) B :=
    finrank_map_add_finrank_inf_ker B (restrictCoords (ZMod 2) S)
  have ker : Z X = Z Y := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro x ⟨hx,hz⟩
      exact ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦
        congrFun (LinearMap.mem_ker.mp hz) ⟨i,sub i.property⟩)⟩
    have := dim X
    have := dim Y
    omega
  intro x hx zero j hj
  have pin : x ∈ Z Y := ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ zero _ i.property)⟩
  rw [← ker] at pin
  exact congrFun (LinearMap.mem_ker.mp pin.2) ⟨j,hj⟩

theorem preserve (eq : cutOrder B X = k) (left : k < rk B X) (right : k < rk B Xᶜ)
    (lower : ∀ S : Set ι, k ≤ Nat.card S → k ≤ Nat.card ↥(Sᶜ : Set ι) → k ≤ cutOrder B S)
    (a : Knows B X T) (b : Knows B Xᶜ Tᶜ) :
    rk B T = rk B X ∧ (Nat.card X ≤ Nat.card T ∨ ∃ i, Witness B T i) := by
  have keep : Knows B Xᶜ (Xᶜ ∪ Tᶜ) := by
    rintro x hx zero i (h|h)
    · exact zero i h
    exact b x hx zero i h
  have same := donate eq left right lower Tᶜ keep.rank
  have sub : X \ Tᶜ ⊆ T := fun _ h ↦ not_not.mp h.2
  refine ⟨le_antisymm a.rank (same.symm.trans_le (Linking.mono B sub)),?_⟩
  by_cases h : X ⊆ T
  · left
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard h
  obtain ⟨i,hi,out⟩ := Set.not_subset.mp h
  exact .inr ⟨i,out,fun x hx zero ↦ knows_of_eq Set.sdiff_subset same x hx
    (fun j hj ↦ zero _ (sub hj)) i hi⟩

end GroupOptimization.DeltaModularIP.Shared.Mark.Rounding

/-! # Exact majority rounding at a cut of minimum order -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Finset Majorities
open scoped Classical

namespace Rounding

variable {ι C : Type} [Fintype C] {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {e : C → Fin 3 → ι} {X T : Set ι}

/-- Only a label of a triple voting for X may enter X. -/
theorem determined (h : Frame B e)
    (marks : ∀ c j, e c j ∈ T ↔ votes (e c) X)
    (rest : ∀ a, (¬ ∃ c, a ∈ Set.range (e c)) → (a ∈ T ↔ a ∈ X)) : Knows B X T := by
  intro x hx zero a ha
  by_cases mem : ∃ c, a ∈ Set.range (e c)
  · obtain ⟨c,j,rfl⟩ := mem
    have sum := h.sums c x hx
    have all : x (e c 0) = 0 ∧ x (e c 1) = 0 ∧ x (e c 2) = 0 := by
      rcases (marks c j).mp ha with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
      · exact ⟨zero _ p,zero _ q,by rw [sum,zero _ p,zero _ q,zero_add]⟩
      · rw [zero _ p,zero _ q,zero_add] at sum
        exact ⟨zero _ p,sum.symm,zero _ q⟩
      rw [zero _ p,zero _ q,add_zero] at sum
      exact ⟨sum.symm,zero _ p,zero _ q⟩
    fin_cases j
    · exact all.1
    · exact all.2.1
    · exact all.2.2
  exact zero a ((rest _ mem).mp ha)

theorem choose (h : Frame B e) (X : Set ι) :
    ∃ T, Clean e univ T ∧ Knows B X T ∧ Knows B Xᶜ Tᶜ := by
  let T := {a | if ha : ∃ c, a ∈ Set.range (e c) then votes (e ha.choose) X else a ∈ X}
  have marks (c j) : e c j ∈ T ↔ votes (e c) X := by
    have ha : ∃ d, e c j ∈ Set.range (e d) := ⟨c,j,rfl⟩
    obtain ⟨i,eq⟩ := ha.choose_spec
    have same : ha.choose = c := by
      by_contra ne
      exact h.separate _ (mem_univ _) _ (mem_univ _) ne i j eq
    simp only [T,Set.mem_ofPred_eq,dite_eq_left ha,same]
  have rest (a) (off : ¬ ∃ c, a ∈ Set.range (e c)) : a ∈ T ↔ a ∈ X := by
    simp only [T,Set.mem_ofPred_eq,dite_eq_right off]
  refine ⟨T,fun c _ j ↦ (marks c j).trans (Thinning.votes_iff (marks c)).symm,
    determined h marks rest,determined h ?_ ?_⟩
  · intro c j
    rw [Set.mem_compl_iff,marks,Thinning.votes_compl]
  exact fun a off ↦ not_congr (rest a off)

end Rounding

theorem exactRound :
    open Matrix Module Function Block Wing in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (e : C → Fin 3 → ι) (X : Set ι) (k : ℕ), Frame B e →
      cutOrder B X = k → k < rk B X → k < rk B Xᶜ →
      (∀ S : Set ι, k ≤ Nat.card S → k ≤ Nat.card ↥(Sᶜ : Set ι) → k ≤ cutOrder B S) →
      ∃ T, Clean e univ T ∧ cutOrder B T = k ∧ rk B T = rk B X ∧ rk B Tᶜ = rk B Xᶜ ∧
        (Nat.card X ≤ Nat.card T ∨ ∃ a, Witness B T a) ∧
        (Nat.card ↥(Xᶜ : Set ι) ≤ Nat.card ↥(Tᶜ : Set ι) ∨ ∃ a, Witness B Tᶜ a) := by
  intro ι C _ _ B e X k frame eq left right lower
  obtain ⟨T,clean,a,b⟩ := Rounding.choose frame X
  obtain ⟨r,h⟩ := Rounding.preserve eq left right lower a b
  obtain ⟨s,g⟩ := Rounding.preserve ((cutOrder_compl B X).trans eq) right
    (by simpa using left) lower b (by simpa using a : Knows B Xᶜᶜ Tᶜᶜ)
  refine ⟨T,clean,?_,r,s,h,g⟩
  unfold rk at r s
  rw [cutOrder,r,s]
  exact eq

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Size and simplicity of linked frames -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset

theorem Frame.size {ι C : Type} [Fintype ι] [Fintype C]
    {B : Submodule (ZMod 2) (ι → ZMod 2)} {e : C → Fin 3 → ι} (h : Frame B e) :
    18 ≤ Fintype.card ι := by
  let f := fun z : C × Fin 3 ↦ e z.1 z.2
  have inj : Function.Injective f := by
    rintro ⟨c,i⟩ ⟨d,j⟩ eq
    have same : c = d := by_contra fun ne ↦
      h.separate c (mem_univ _) d (mem_univ _) ne i j eq
    subst d
    exact Prod.ext rfl (h.inj c eq)
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fin] at bound
  have := h.many
  omega

theorem simpleFrame :
    open Matrix Module Binary Function Block Wing in
    open scoped Classical in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (e : C → Fin 3 → ι), Smallest B e → Simple B := simple_of_stop stop

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Three-connectivity of a smallest linked frame

At order zero or one, exact rounding produces a clean cut with a bare
shore. If the order is k, linking retains any k labels on that shore.
These labels are movable, so minimality rules out a larger shore.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Finset Block
open scoped Classical

namespace Connected

variable {ι C : Type} [Fintype ι] [Fintype C] {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {e : C → Fin 3 → ι} {k : ℕ} {X : Set ι}

def Lower (B : Submodule (ZMod 2) (ι → ZMod 2)) (k : ℕ) : Prop :=
  ∀ S : Set ι, k ≤ Nat.card S → k ≤ Nat.card ↥(Sᶜ : Set ι) → k ≤ cutOrder B S

theorem exclude (h : Smallest B e) (low : Lower B k) (few : k ≤ 1)
    (eq : cutOrder B X = k) (left : k < rk B X) (right : k < rk B Xᶜ)
    (clean : Clean e univ X) (none : (side e univ X).card = 0) : False := by
  have bare : Bare e X := by
    intro c j hit
    have vote : c ∈ side e univ X :=
      mem_filter.mpr ⟨mem_univ _,(clean c (mem_univ _) j).mp hit⟩
    rw [card_eq_zero.mp none] at vote
    exact notMem_empty _ vote
  have size := left.trans_le (Rounding.size B X)
  rw [Nat.card_coe_set_eq] at size
  obtain ⟨Q,sub,card⟩ := Set.exists_subset_card_eq size.le
  have small : Q.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (card.trans_le few)
  have bound (S : Set ι) (qs : Q ⊆ S) (sx : S ⊆ X) : k ≤ cutOrder B S := by
    apply low
    · rw [Nat.card_coe_set_eq]
      exact card.symm.trans_le (Set.ncard_le_ncard qs)
    apply (right.le.trans (Rounding.size B Xᶜ)).trans
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (Set.compl_subset_compl.mpr sx)
  obtain ⟨H,inside,holds⟩ := link B X Q k sub bound
  have move : Movable B e X Q H := by
    refine Or.inr ⟨fun c j hit ↦ bare c j (sub hit),?_⟩
    rintro i hi j hj ⟨x,_,ne⟩
    exact (ne (congrArg x (small hi hj))).elim
  have keep := stop B e X Q H h sub inside (fun c j hit ↦ bare c j hit.1) move
    (by rw [eq]; exact holds)
  exact size.not_ge ((Set.ncard_le_ncard keep).trans_eq card)

theorem raise (h : Smallest B e) (low : Lower B k) (few : k ≤ 1) : Lower B (k + 1) := by
  intro S size opp
  have ord := low S (by omega) (by omega)
  by_contra! fail
  have eq : cutOrder B S = k := by omega
  have power : 2 ^ k = k + 1 := by interval_cases k <;> decide
  have simple := simpleFrame B e h
  have left : k < rk B S := by
    rw [← eq]
    exact simple.rank_gap (by rw [eq,power]; exact size)
  have right : k < rk B Sᶜ := by
    rw [← eq,← cutOrder_compl B S]
    exact simple.rank_gap (by rw [cutOrder_compl,eq,power]; exact opp)
  obtain ⟨T,clean,order,l,r,_,_⟩ := exactRound B e S k h.toFrame eq left right low
  have link := h.links T
  have lt : k < rk B T := l.symm ▸ left
  have rt : k < rk B Tᶜ := r.symm ▸ right
  by_cases empty : (side e univ T).card = 0
  · exact exclude h low few order lt rt clean empty
  exact exclude h low few ((cutOrder_compl B T).trans order) rt (by simpa using lt)
    (Thinning.clean_compl clean) (by omega)

end Connected

theorem three :
    open Matrix Module Function Wing in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (e : C → Fin 3 → ι), Smallest B e → ThreeConnected B := by
  intro ι C _ _ B e h
  have one := Connected.raise (k := 0) h (fun _ _ _ ↦ Nat.zero_le _) (by decide)
  have two := Connected.raise h one (by decide)
  refine ⟨(by have := h.toFrame.size; omega),fun S ↦ ?_⟩
  by_cases a : 1 ≤ Nat.card S ∧ 1 ≤ Nat.card ↥(Sᶜ : Set ι)
  · have := one S a.1 a.2
    by_cases b : 2 ≤ Nat.card S ∧ 2 ≤ Nat.card ↥(Sᶜ : Set ι)
    · exact (min_le_left _ _).trans (two S b.1 b.2)
    omega
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # The cut defined by a dual triangle

The triangle indicator is a tension. The two constant-potential shores
admit independent readings on their internal edges. The indicator itself
lies in the kernel of this joint reading, saving one dimension.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Bond

open Binary Module
open scoped Classical

variable {ι V : Type} [Fintype ι] {G : Ends ι V} {e : Fin 3 → ι}

theorem potential (tri : Triangle (dual (tension G)) e) :
    ∃ p : V → ZMod 2, ∀ j, j ∈ Set.range e ↔ p (G.head j) ≠ p (G.tail j) := by
  let w : ι → ZMod 2 := Pi.single (e 0) 1 + Pi.single (e 1) 1 + Pi.single (e 2) 1
  have mem : w ∈ tension G := by
    rw [← dual_dual (tension G),mem_dual]
    intro x hx
    simp only [w,dotProduct_add,dotProduct_single,mul_one,tri.relation hx]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨p,hp⟩ := mem
  refine ⟨p,fun j ↦ ?_⟩
  rw [← sub_ne_zero]
  change j ∈ Set.range e ↔ G.diff p j ≠ 0
  rw [hp]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [w,tri.1.eq_iff]
  intro ne
  by_contra off
  have miss (i) : j ≠ e i := fun eq ↦ off ⟨i,eq.symm⟩
  exact ne (by simp [w,miss])

def interior (G : Ends ι V) (p : V → ZMod 2) (d : ZMod 2) : Set ι :=
  {j | p (G.head j) = d ∧ p (G.tail j) = d}

theorem split_rank (G : Ends ι V) (p : V → ZMod 2) (nz : G.diff p ≠ 0) :
    finrank (ZMod 2) (project (tension G) (interior G p 0)) +
      finrank (ZMod 2) (project (tension G) (interior G p 1)) <
      finrank (ZMod 2) (tension G) := by
  let X := interior G p 0
  let Y := interior G p 1
  let U := tension G
  let f := (restrictCoords (ZMod 2) X).prod (restrictCoords (ZMod 2) Y)
  have sub : (project U X).prod (project U Y) ≤ U.map f := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨_,⟨a,rfl⟩,rfl⟩ := mem_project.mp hx
    obtain ⟨_,⟨b,rfl⟩,rfl⟩ := mem_project.mp hy
    let c := fun v ↦ if p v = 0 then a v else b v
    refine ⟨G.diff c,⟨c,rfl⟩,Prod.ext ?_ ?_⟩
    · funext i
      change G.diff c i.val = G.diff a i.val
      simp [Ends.diff,c,i.property.1,i.property.2]
    funext i
    change G.diff c i.val = G.diff b i.val
    simp [Ends.diff,c,i.property.1,i.property.2]
  have mem : G.diff p ∈ U ⊓ LinearMap.ker f := by
    refine ⟨⟨p,rfl⟩,LinearMap.mem_ker.mpr (Prod.ext ?_ ?_)⟩
    · funext i
      change G.diff p i.val = 0
      simp [Ends.diff,i.property.1,i.property.2]
    funext i
    change G.diff p i.val = 0
    simp [Ends.diff,i.property.1,i.property.2]
  have pos : 0 < finrank (ZMod 2) ↥(U ⊓ LinearMap.ker f) := by
    by_contra! h
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h),Submodule.mem_bot] at mem
    exact nz mem
  have le := Submodule.finrank_mono sub
  rw [((project U X).prodEquiv (project U Y)).finrank_eq,Module.finrank_prod] at le
  exact le.trans_lt ((Nat.lt_add_of_pos_right pos).trans_eq
    (finrank_map_add_finrank_inf_ker U f))

theorem order_le {U : Submodule (ZMod 2) (ι → ZMod 2)} {X Y Q : Set ι}
    (rank : finrank (ZMod 2) (project U X) + finrank (ZMod 2) (project U Y) <
      finrank (ZMod 2) U) (three : Q.ncard = 3) (eq : Xᶜ = Y ∪ Q) :
    cutOrder U X ≤ 2 := by
  have upper := (project U Q).finrank_le
  rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at upper
  have := finrank_project_submodular U Y Q
  have cut := cutOrder_add_finrank U X
  rw [eq] at cut
  omega

/-- A shore with no internal edge supplies a vertex whose entire star
is contained in the marked triple. -/
theorem empty_shore (hc : InternalFour (tension G)) (large : 11 ≤ Fintype.card ι)
    (inj : Function.Injective e) {p : V → ZMod 2}
    (cut : ∀ j, j ∈ Set.range e ↔ p (G.head j) ≠ p (G.tail j)) :
    ∃ d, interior G p d = ∅ := by
  let Q := Set.range e
  let X := interior G p 0
  let Y := interior G p 1
  have size : Q.ncard = 3 := by rw [Set.ncard_range_of_injective inj,Nat.card_fin]
  have exact_cut (a b : ZMod 2) (ne : a ≠ b) :
      (interior G p a)ᶜ = interior G p b ∪ Q := by
    ext j
    simp only [Set.mem_compl_iff,Set.mem_union,Q,cut,interior,Set.mem_ofPred_eq]
    exact (by decide : ∀ a b x y : ZMod 2, a ≠ b →
      (¬ (x = a ∧ y = a) ↔ (x = b ∧ y = b) ∨ x ≠ y)) _ _ _ _ ne
  have apart (d) : Disjoint (interior G p d) Q :=
    Set.disjoint_left.mpr fun j hj hq ↦ (cut j).mp hq (hj.1.trans hj.2.symm)
  have nz : G.diff p ≠ 0 := fun h ↦ (cut (e 0)).mp ⟨0,rfl⟩
    (sub_eq_zero.mp (congrFun h (e 0)))
  have rank := split_rank G p nz
  have x : Xᶜ = Y ∪ Q := exact_cut 0 1 zero_ne_one
  have y : Yᶜ = X ∪ Q := exact_cut 1 0 one_ne_zero
  have lx := order_le rank size x
  rw [add_comm] at rank
  have ly := order_le rank size y
  have ux := (hc.2 X).2
  have uy := (hc.2 Y).2
  have total := Set.ncard_add_ncard_compl X
  simp only [Nat.card_coe_set_eq] at ux uy
  rw [Nat.card_eq_fintype_card] at total
  rw [x,Set.ncard_union_eq (apart 1)] at ux total
  rw [y,Set.ncard_union_eq (apart 0)] at uy
  by_contra! h
  have px : 0 < X.ncard := (Set.ncard_pos X.toFinite).mpr (h 0)
  have py : 0 < Y.ncard := (Set.ncard_pos Y.toFinite).mpr (h 1)
  dsimp only [X,Y] at ux uy total px py
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark.Bond

/-! # A dual triangle is a vertex star

On the shore without internal edges, choose one endpoint of the first
marked edge. Its vertex indicator gives a nonzero tension supported on
the triple. Three-connectivity forces it to use all three edges and
excludes parallel edges to the same neighbor.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Function
open scoped Classical

namespace Bond

variable {ι V : Type} {G : Ends ι V} {e : Fin 3 → ι}

theorem endpoint {p : V → ZMod 2} {d : ZMod 2}
    (cut : ∀ j, j ∈ Set.range e ↔ p (G.head j) ≠ p (G.tail j))
    (empty : interior G p d = ∅) :
    ∃ u, Incident G (e 0) u ∧ ∀ j, Incident G j u → j ∈ Set.range e := by
  have diff := (cut (e 0)).mp ⟨0,rfl⟩
  have pick : ∃ u, Incident G (e 0) u ∧ p u = d := by
    rcases (by decide : ∀ a b c : ZMod 2, a ≠ b → a = c ∨ b = c) _ _ d diff with h | h
    · exact ⟨G.head (e 0),.inr rfl,h⟩
    exact ⟨G.tail (e 0),.inl rfl,h⟩
  obtain ⟨u,hu,eq⟩ := pick
  refine ⟨u,hu,fun j hj ↦ (cut j).mpr fun same ↦ ?_⟩
  have mem : j ∈ interior G p d := by
    rcases hj with h | h
    · exact ⟨same.trans ((congrArg p h).trans eq),(congrArg p h).trans eq⟩
    exact ⟨(congrArg p h).trans eq,same.symm.trans ((congrArg p h).trans eq)⟩
  rw [empty] at mem
  exact mem

variable [Fintype ι]

theorem all_incident (hc : ThreeConnected (tension G)) (inj : Injective e) {u : V}
    (hu : Incident G (e 0) u) (outside : ∀ j, Incident G j u → j ∈ Set.range e)
    (distinct : ∀ i, G.head (e i) ≠ G.tail (e i)) :
    ∀ i, Incident G (e i) u := by
  let x := G.diff (Pi.single u 1)
  have nz : x (e 0) ≠ 0 := by
    have ne := distinct 0
    rcases hu with h | h
    · rw [h] at ne
      simp [x,Ends.diff,h,ne]
    rw [h] at ne
    simp [x,Ends.diff,h,ne.symm]
  intro i
  by_contra miss
  have size : Nat.card ↥(Set.range e \ {e i}) = 2 := by
    rw [Nat.card_coe_set_eq,Set.ncard_sdiff_singleton_of_mem (Set.mem_range_self i),
      Set.ncard_range_of_injective inj,Nat.card_fin]
  have supp : support x ⊆ Set.range e \ {e i} := by
    intro j hj
    have hit : Incident G j u := by
      by_contra h
      exact hj (by simp [x,Ends.diff,not_or.mp h |>.1,not_or.mp h |>.2])
    exact ⟨outside j hit,fun eq ↦ miss ((show j = e i from eq) ▸ hit)⟩
  exact nz (congrFun (Wing.Triple.no_pair hc size ⟨_,rfl⟩ supp) (e 0))

theorem neighbors (hc : ThreeConnected (tension G)) (inj : Injective e) {u : V}
    (hit : ∀ i, Incident G (e i) u) (distinct : ∀ i, G.head (e i) ≠ G.tail (e i)) :
    ∃ a : Fin 3 → V, Injective a ∧ (∀ i, a i ≠ u) ∧ ∀ i, Meets G (e i) u (a i) := by
  have pick (i) : ∃ a, a ≠ u ∧ Meets G (e i) u a := by
    rcases hit i with h | h
    · exact ⟨_,fun eq ↦ distinct i (eq.trans h.symm),.inl ⟨h,rfl⟩⟩
    exact ⟨_,fun eq ↦ distinct i (h.trans eq.symm),.inr ⟨rfl,h⟩⟩
  choose a ne meets using pick
  have value (v : V → ZMod 2) (i) : G.diff v (e i) = v (a i) - v u := by
    change v (G.head (e i)) - v (G.tail (e i)) = _
    rcases meets i with h | h
    · rw [h.1,h.2]
    rw [h.1,h.2]
    exact (by decide : ∀ x y : ZMod 2, x - y = y - x) _ _
  refine ⟨a,?_,ne,meets⟩
  intro i j eq
  apply inj
  apply (Wing.simple_connected hc).distinct _ (Set.mem_univ _) _ (Set.mem_univ _)
  rintro _ ⟨v,rfl⟩
  rw [value,value,eq]

end Bond

theorem star :
    open Finset Matrix Module Block Wing in
    ∀ {ι V : Type} [Fintype ι] [Fintype V] (G : Ends ι V) (e : Fin 3 → ι),
      InternalFour (tension G) → 11 ≤ Fintype.card ι →
      Triangle (dual (tension G)) e → ∃ u a, IsStar G e u a := by
  intro ι V _ _ G e internal large tri
  have hc : ThreeConnected (tension G) := ⟨internal.1,fun S ↦ (internal.2 S).1⟩
  obtain ⟨p,cut⟩ := Bond.potential tri
  obtain ⟨d,empty⟩ := Bond.empty_shore internal large tri.1 cut
  obtain ⟨u,hu,outside⟩ := Bond.endpoint cut empty
  have ne (i) : G.head (e i) ≠ G.tail (e i) := fun h ↦
    (cut (e i)).mp ⟨i,rfl⟩ (congrArg p h)
  have hit := Bond.all_incident hc tri.1 hu outside ne
  obtain ⟨a,inj,apart,edges⟩ := Bond.neighbors hc tri.1 hit ne
  exact ⟨u,a,inj,apart,edges,outside⟩

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # The six-coordinate graphic gadget for a star

The left coordinates read the three pair sums of the right coordinates.
Each defining equation is a vertex of the reduced incidence matrix of K₄.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Star

open Binary Replication

def equations : (Fin 3 ⊕ Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  read (ZMod 2) Sum.inl - differences.comp (read (ZMod 2) Sum.inr)

def gadget := LinearMap.ker equations

theorem mem_gadget {x : Fin 3 ⊕ Fin 3 → ZMod 2} :
    x ∈ gadget ↔ x ∘ Sum.inl = differences (x ∘ Sum.inr) := by
  rw [gadget, LinearMap.mem_ker, equations, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- Each column has a missing incidence among the three rows. -/
theorem graphic : Regular gadget := by
  apply Pair.graphicKernel equations
  intro i
  have zero : ∃ k, equations (Pi.single i 1) k = 0 := by
    cases i with
    | inl j =>
      refine ⟨j + 1, ?_⟩
      fin_cases j <;> decide
    | inr j =>
      refine ⟨j.rev, ?_⟩
      fin_cases j <;> decide
  obtain ⟨k,hk⟩ := zero
  have small : ({k}ᶜ : Set (Fin 3)).ncard ≤ 2 := by
    rw [Set.ncard_compl]
    simp
  rw [Nat.card_coe_set_eq]
  refine (Set.ncard_le_ncard ?_).trans small
  intro j hj h
  apply hj
  rw [show j = k from h]
  convert hk using 3

theorem triangle : Triangle gadget Sum.inl := by
  refine ⟨Sum.inl_injective,fun a b c ↦ ?_⟩
  constructor
  · rintro ⟨x,hx,rfl,rfl,rfl⟩
    have eq (i) : x (.inl i) = differences (x ∘ Sum.inr) i :=
      congrFun (mem_gadget.mp hx) i
    rw [eq,eq,eq]
    exact (by decide : ∀ u v w : ZMod 2, v + w = (u + v) + (u + w))
      (x (.inr 0)) (x (.inr 1)) (x (.inr 2))
  rintro rfl
  let z : Fin 3 → ZMod 2 := ![0,a,b]
  refine ⟨Sum.elim (differences z) z,mem_gadget.mpr rfl,zero_add a,zero_add b,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Mark.Star

end

/-! # A free star can be replaced by its triangle of differences

The star map is symmetric. In the dual the extra equations are therefore
realized by matching the three pair sums in the graphic gadget and then
retaining its three inputs. The free star word guarantees compatibility.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Replication

namespace Star

variable {ι : Type}

def output (ι : Type) : ι ⊕ Fin 3 → (Fin 3 ⊕ Fin 3) ⊕ (ι ⊕ Fin 3) :=
  Sum.elim (fun i ↦ .inr (.inl i)) (fun j ↦ .inl (.inr j))

theorem read_iff (W : Submodule (ZMod 2) (ι ⊕ Fin 3 → ZMod 2))
    (x : ι ⊕ Fin 3 → ZMod 2) :
    x ∈ copies (matching gadget W Sum.inl Sum.inr) (output ι) ↔ deltaMap ι x ∈ W := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨words,eq⟩ := mem_matching.mp hy
    obtain ⟨a,b⟩ := mem_directSum.mp words
    have recov : deltaMap ι (read (ZMod 2) (output ι) y) = y ∘ Sum.inr := by
      funext i
      cases i with
      | inl i => rfl
      | inr j => exact (congrFun (mem_gadget.mp a) j).symm.trans (eq j)
    rw [recov]
    exact b
  intro hx
  let z := x ∘ Sum.inr
  let y := Sum.elim (Sum.elim (differences z) z) (deltaMap ι x)
  refine ⟨y,mem_matching.mpr ⟨mem_directSum.mpr ⟨mem_gadget.mpr rfl,hx⟩,fun j ↦ rfl⟩,?_⟩
  funext i
  cases i <;> rfl

variable [Fintype ι] (V : Submodule (ZMod 2) (ι ⊕ Fin 3 → ZMod 2))

theorem symmetric (x y : ι ⊕ Fin 3 → ZMod 2) :
    deltaMap ι x ⬝ᵥ y = x ⬝ᵥ deltaMap ι y := by
  simp [dotProduct, Fintype.sum_sum_type, deltaMap, differences, Fin.sum_univ_succ]
  ring

theorem dual_map : dual (V.map (deltaMap ι)) =
    copies (matching gadget (dual V) Sum.inl Sum.inr) (output ι) := by
  ext x
  rw [read_iff,mem_dual,mem_dual]
  constructor
  · intro h y hy
    rw [← symmetric]
    exact h _ ⟨y,hy,rfl⟩
  rintro h _ ⟨y,hy,rfl⟩
  rw [symmetric]
  exact h y hy

theorem relation (free : Sum.elim (0 : ι → ZMod 2) (1 : Fin 3 → ZMod 2) ∈ V)
    (x : ι ⊕ Fin 3 → ZMod 2) (hx : x ∈ dual V) :
    x (.inr 2) = x (.inr 0) + x (.inr 1) := by
  have h := mem_dual.mp hx _ free
  simp [dotProduct,Fintype.sum_sum_type,Fin.sum_univ_succ] at h
  exact (by decide : ∀ a b c : ZMod 2, a + (b + c) = 0 → c = a + b) _ _ _ h

end Star

/-- The freedom to change the star center means toggling the last three
coordinates together is a word. Their readings need not be independent. -/
theorem starToTriangle :
    open Finset Matrix Module Function Block Wing in
    open scoped Classical in
    ∀ {ι : Type} [Fintype ι] (V : Submodule (ZMod 2) (ι ⊕ Fin 3 → ZMod 2)),
      Regular V → Sum.elim (0 : ι → ZMod 2) (1 : Fin 3 → ZMod 2) ∈ V →
        Regular (V.map (deltaMap ι)) := by
  intro ι _ V reg free
  have h : Regular (dual (V.map (deltaMap ι))) := by
    rw [Star.dual_map]
    exact regular _ (Star.graphic.matching_triangle_weak reg.dual Star.triangle
      (Star.relation V free))
  simpa using h.dual

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Decoding the exterior of one block

In the star case a simultaneous toggle of all exterior values is free.
Decoding then recovers the augmented projection by a star-to-triangle move.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Layers

open Binary Wing

variable {ι : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
  {D : Set ι} {g : Ports ι} {b : Bool}

/-- The interior readings come from a word of B, and the exterior
decodes to its boundary. -/
def Describes (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι) (g : Ports ι)
    (b : Bool) (W : Submodule (ZMod 2) (D ⊕ Fin 3 → ZMod 2)) : Prop :=
  ∀ x, x ∈ W ↔ ∃ y ∈ B, (∀ j : D, y j = x (.inl j)) ∧
    ∀ j, g j y = decode b (x ∘ Sum.inr) j

theorem parity (bd : Boundary B D g) {y : ι → ZMod 2} (hy : y ∈ B) :
    g 2 y = g 0 y + g 1 y :=
  bd.triangle.relation (x := mark D g y) ⟨y,hy,rfl⟩

theorem Describes.augment [Fintype ι] (bd : Boundary B D g)
    {W : Submodule (ZMod 2) (D ⊕ Fin 3 → ZMod 2)} (h : Describes B D g b W)
    (reg : Regular W) : Augments B D := by
  classical
  refine ⟨g,bd,?_⟩
  cases b with
  | false =>
    have eq : B.map (mark D g) = W := by
      ext x
      rw [h x]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y,hy,fun _ ↦ rfl,fun _ ↦ rfl⟩
      rintro ⟨y,hy,a,z⟩
      exact ⟨y,hy,funext (Sum.rec a z)⟩
    rwa [eq]
  | true =>
    have free : Sum.elim (0 : D → ZMod 2) (1 : Fin 3 → ZMod 2) ∈ W := by
      refine (h _).mpr ⟨0,B.zero_mem,fun _ ↦ rfl,fun j ↦ ?_⟩
      rw [map_zero]
      change 0 = differences 1 j
      fin_cases j <;> decide
    have eq : B.map (mark D g) = W.map (deltaMap D) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        let z : Fin 3 → ZMod 2 := ![0,g 0 y,g 1 y]
        let w := Sum.elim (restrictCoords (ZMod 2) D y) z
        have read (j) : g j y = decode true (w ∘ Sum.inr) j := by
          fin_cases j
          · exact (zero_add _).symm
          · exact (zero_add _).symm
          · exact parity bd hy
        refine ⟨w,(h _).mpr ⟨y,hy,fun _ ↦ rfl,read⟩,?_⟩
        funext i
        cases i with
        | inl i => rfl
        | inr j => exact (read j).symm
      rintro ⟨w,hw,rfl⟩
      obtain ⟨y,hy,a,z⟩ := (h _).mp hw
      exact ⟨y,hy,funext (Sum.rec a z)⟩
    rw [eq]
    exact starToTriangle W reg free

end GroupOptimization.DeltaModularIP.Shared.Mark.Layers

end

/-! # Extending one block to a word supported on its pad -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Layers

open Binary Wing
open scoped Classical

variable {ι : Type} {n : ℕ} {B : Submodule (ZMod 2) (ι → ZMod 2)}
  {D : Fin n → Set ι} {g : Fin n → Ports ι} {f : Fin n → Fin 3 → ι}
  {b : Fin n → Bool} {i : Fin n}

theorem assemble (lay : Layout D f)
    (ports : ∀ j, Boundary B (D j) (g j) ∧ Local (D j) (g j))
    {y : ι → ZMod 2} (hy : y ∈ B) {z : Fin 3 → ZMod 2}
    (eq : ∀ j, g i j y = decode (b i) z j) :
    ∃ u ∈ assembly B D f g (shape b), (∀ a ∉ pad D f i, u a = 0) ∧
      (∀ a ∈ D i, u a = y a) ∧ ∀ j, u (f i j) = z j := by
  let u := fun a ↦ if ha : a ∈ Set.range (f i) then z ha.choose else (D i).indicator y a
  have off (a) (ha : a ∉ pad D f i) : u a = 0 := by
    have h : a ∉ Set.range (f i) := fun h ↦ ha (.inr h)
    exact (dite_eq_right h).trans (Set.indicator_of_notMem (fun h ↦ ha (.inl h)) y)
  have block (a) (ha : a ∈ D i) : u a = y a := by
    have h := Set.disjoint_left.mp (lay.apart i) ha
    exact (dite_eq_right h).trans (Set.indicator_of_mem ha y)
  have extval (j) : u (f i j) = z j := by
    have h : f i j ∈ Set.range (f i) := ⟨_,rfl⟩
    exact (dite_eq_left h).trans (congrArg z (lay.inj i h.choose_spec))
  have away (k) (ne : k ≠ i) (a) (ha : a ∈ pad D f k) : u a = 0 :=
    off a (Set.disjoint_left.mp (lay.separate k i ne) ha)
  refine ⟨u,mem_assembly.mpr ⟨fun a ha ↦ off a (fun h ↦ ha (Set.mem_iUnion.mpr ⟨i,h⟩)),?_,?_⟩,
    off,block,extval⟩
  · intro k
    by_cases h : k = i
    · subst k
      exact mem_project.mpr ⟨y,hy,funext fun a ↦ (block _ a.property).symm⟩
    exact mem_project.mpr ⟨0,B.zero_mem,funext fun a ↦ (away k h _ (.inl a.property)).symm⟩
  intro k
  change g k 2 u = g k 0 u + g k 1 u ∧
    ∀ j, g k j u = decode (b k) (u ∘ f k) j
  by_cases h : k = i
  · subst k
    have read := (ports i).2 _ _ block
    have vals : u ∘ f i = z := funext extval
    rw [read,read,read,vals]
    exact ⟨parity (ports i).1 hy,fun j ↦ (read j).trans (eq j)⟩
  have zero (j) : g k j u = 0 :=
    ((ports k).2 u 0 (fun a ha ↦ away k h a (.inl ha)) j).trans (map_zero _)
  have vals : u ∘ f k = 0 := funext fun j ↦ away k h _ (.inr ⟨j,rfl⟩)
  simp [zero, vals]

end GroupOptimization.DeltaModularIP.Shared.Mark.Layers

end

/-! # One nonregular layer per disjoint bad wing

A flag adds the pads in order. The reading of each graded minor on its
new pad decodes to the augmented block, so no such layer is regular.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Wing Replication
open scoped Classical

namespace Layers

variable {ι : Type} {n : ℕ} {B : Submodule (ZMod 2) (ι → ZMod 2)}
  {D : Fin n → Set ι} {g : Fin n → Ports ι} {f : Fin n → Fin 3 → ι}

def stages (D : Fin n → Set ι) (f : Fin n → Fin 3 → ι) (k : ℕ) : Set ι :=
  {a | ∃ i : Fin n, i.val < k ∧ a ∈ pad D f i}

theorem mono (D : Fin n → Set ι) (f : Fin n → Fin 3 → ι) : Monotone (stages D f) := by
  rintro j k le a ⟨i,hi,ha⟩
  exact ⟨i,hi.trans_le le,ha⟩

theorem fresh (lay : Layout D f) (i : Fin n) {a : ι} (ha : a ∈ pad D f i) :
    a ∈ stages D f (i.val+1) \ stages D f i.val := by
  refine ⟨⟨i,Nat.lt_succ_self _,ha⟩,?_⟩
  rintro ⟨j,lt,hj⟩
  exact Set.disjoint_left.mp (lay.separate j i (Fin.ne_of_lt lt)) hj ha

def index (lay : Layout D f) (i : Fin n) :
    D i ⊕ Fin 3 → ↥(stages D f (i.val+1) \ stages D f i.val) :=
  Sum.elim (fun a ↦ ⟨a.val,fresh lay i (.inl a.property)⟩)
    (fun j ↦ ⟨f i j,fresh lay i (.inr ⟨j,rfl⟩)⟩)

theorem describes (lay : Layout D f)
    (ports : ∀ j, Boundary B (D j) (g j) ∧ Local (D j) (g j))
    (b : Fin n → Bool) (i : Fin n) :
    Describes B (D i) (g i) (b i) (copies (Flag.grade (assembly B D f g (shape b))
      (stages D f i.val) (stages D f (i.val+1))) (index lay i)) := by
  intro x
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨u,hu,_,val⟩ := Flag.mem_grade.mp hw
    obtain ⟨_,proj,law⟩ := mem_assembly.mp hu
    obtain ⟨y,hy,eq⟩ := mem_project.mp (proj i)
    have same (a) (ha : a ∈ D i) : y a = u a := congrFun eq ⟨a,ha⟩
    refine ⟨y,hy,fun a ↦ (same _ a.property).trans (val (index lay i (.inl a))),fun j ↦ ?_⟩
    have extval : u ∘ f i = read (ZMod 2) (index lay i) w ∘ Sum.inr :=
      funext fun k ↦ val (index lay i (.inr k))
    rw [(ports i).2 _ _ same,← extval]
    exact (law i).2 j
  rintro ⟨y,hy,block,eq⟩
  obtain ⟨u,hu,off,inside,extval⟩ := assemble lay ports hy eq
  refine mem_copies.mpr ⟨restrictCoords (ZMod 2) _ u,Flag.mem_grade.mpr
    ⟨u,hu,fun a ha ↦ off a (fun h ↦ (fresh lay i h).2 ha),fun _ ↦ rfl⟩,?_⟩
  funext j
  cases j with
  | inl a => exact (inside _ a.property).trans (block a)
  | inr k => exact extval k

end Layers

theorem manyFlags :
    open Finset Matrix Module Function Block in
    ∀ {ι : Type} [Fintype ι] {n : ℕ} (B : Submodule (ZMod 2) (ι → ZMod 2))
      (D : Fin n → Set ι) (f : Fin n → Fin 3 → ι) (g : Fin n → Ports ι)
      (b : Fin n → Bool),
      Layout D f → (∀ i, BadWing B (D i)) →
      (∀ i, Boundary B (D i) (g i) ∧ Local (D i) (g i)) →
        n ≤ Flag.nonregularity (assembly B D f g (shape b)) := by
  intro ι _ n B D f g b lay bad ports
  apply Flag.chain_le _ _ n (Layers.mono D f)
  intro k hk reg
  let i : Fin n := ⟨k,hk⟩
  exact (bad i).2 ((Layers.describes lay ports b i).augment (ports i).1
    (regular (Layers.index lay i) reg))

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Clearing and restoring private words on disjoint target blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Actual

open Binary Block Wing Function
open scoped Classical

variable {ι : Type} {n : ℕ} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {D : Fin n → Set ι} {e f : Fin n → Fin 3 → ι} {g : Fin n → Ports ι}
    {I H : Set ι} {x : ι → ZMod 2}

theorem exterior (layout : Layout D f) (i : Fin n) (j : Fin 3) :
    f i j ∉ ⋃ t, D t := by
  intro mem
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp mem
  by_cases same : t = i
  · subst t
    exact Set.disjoint_left.mp (layout.apart i) ht (Set.mem_range_self j)
  exact Set.disjoint_left.mp (layout.separate t i same) (.inl ht) (.inr (Set.mem_range_self j))

theorem off_H (apart : ∀ i, Disjoint H (D i)) {a : ι} (ha : a ∈ H) :
    a ∉ ⋃ i, D i := by
  intro mem
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp mem
  exact Set.disjoint_left.mp (apart i) ha hi

theorem merge (layout : Layout D f) {z : Fin n → ι → ZMod 2}
    (mem : ∀ i, z i ∈ B) (sub : ∀ i, support (z i) ⊆ D i) :
    ∃ y ∈ B, (∀ a, a ∉ ⋃ i, D i → y a = 0) ∧ ∀ i, ∀ a ∈ D i, y a = z i a := by
  refine ⟨∑ i, z i,B.sum_mem fun i _ ↦ mem i,?_,?_⟩
  · intro a ha
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by_contra fun live ↦
      ha (Set.mem_iUnion.mpr ⟨i,sub i live⟩)
  intro i a ha
  rw [Finset.sum_apply]
  exact Fintype.sum_eq_single i fun t ne ↦ by_contra fun live ↦
    Set.disjoint_left.mp (layout.separate t i ne) (.inl (sub t live)) (.inl ha)

theorem panel_iff (ad : ∀ i, Adapts B (D i) I (e i) (g i)) :
    collect g f x ∈ panel (center B I) H e f ↔
      ∃ y ∈ center B I, (∀ a ∈ H, y a = 0) ∧
        (∀ i j, g i j x = g i j y) ∧ ∀ i j, x (f i j) = y (f i j) := by
  constructor
  · rintro ⟨y,⟨hy,pin⟩,eq⟩
    refine ⟨y,hy,fun a ha ↦ congrFun (LinearMap.mem_ker.mp pin) ⟨a,ha⟩,?_,?_⟩
    · intro i j
      rw [(ad i).2.2 y hy j]
      exact (congrFun eq (i,.inl j)).symm
    exact fun i j ↦ (congrFun eq (i,.inr j)).symm
  rintro ⟨y,hy,pin,inside,outside⟩
  refine ⟨y,⟨hy,LinearMap.mem_ker.mpr (funext fun a ↦ pin _ a.property)⟩,?_⟩
  funext ⟨i,j⟩
  cases j with
  | inl k => exact ((inside i k).trans ((ad i).2.2 y hy k)).symm
  | inr k => exact (outside i k).symm

theorem chop_iff {A Z : Set ι} :
    x ∈ chop B Aᶜ Z ↔ (∀ a, a ∉ A → x a = 0) ∧
      ∃ w ∈ B, (∀ a ∈ Z, w a = 0) ∧ ∀ a ∈ A, x a = w a := by
  rw [mem_chop,compl_compl]
  constructor
  · rintro ⟨w,hw,pin,rfl⟩
    exact ⟨fun _ ha ↦ Set.indicator_of_notMem ha _,w,hw,pin,fun _ ha ↦ Set.indicator_of_mem ha _⟩
  rintro ⟨off,w,hw,pin,onA⟩
  refine ⟨w,hw,pin,?_⟩
  funext a
  by_cases ha : a ∈ A
  · rw [Set.indicator_of_mem ha,onA a ha]
  rw [Set.indicator_of_notMem ha,off a ha]

theorem correction {S : Set ι} {u : Ports ι} {y : ι → ZMod 2}
    (b : Boundary B S u) (loc : Local S u) (hy : y ∈ B)
    (proj : restrictCoords (ZMod 2) S x ∈ project B S) (same : ∀ j, u j x = u j y) :
    ∃ z ∈ B, support z ⊆ S ∧ ∀ a ∈ S, z a = x a - y a := by
  obtain ⟨v,hv,eq⟩ := mem_project.mp proj
  have read (a) (ha : a ∈ S) : v a = x a := congrFun eq ⟨a,ha⟩
  have sec := (b.kernel _ (B.sub_mem hv hy)).mp fun j ↦ by
    rw [map_sub,loc v x read j,same,sub_self]
  obtain ⟨z,hz,pin,val⟩ := mem_sectionSpace.mp sec
  refine ⟨z,hz,fun a ne ↦ by_contra fun out ↦ ne (congrFun pin ⟨a,out⟩),?_⟩
  intro a ha
  rw [← read a ha]
  exact congrFun val ⟨a,ha⟩

end GroupOptimization.DeltaModularIP.Shared.Mark.Actual

/-! # Restoring the original target blocks

A panel witness in the center already has the correct exterior readings.
On each target the discrepancy belongs to the private section, so the sum
of supported corrections completes the witness. Conversely, clearing just
the target slots produces a panel witness without changing any exterior.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Block Wing Function
open scoped Classical

namespace Actual

variable {ι : Type} {n : ℕ} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {D : Fin n → Set ι} {e f : Fin n → Fin 3 → ι} {g : Fin n → Ports ι}
    {I H : Set ι}

theorem restore (layout : Layout D f) (ad : ∀ i, Adapts B (D i) I (e i) (g i))
    (apart : ∀ i, Disjoint H (D i)) :
    assembly B D f g (panel (center B I) H e f) ≤
      chop B (⋃ i, pad D f i)ᶜ ((I \ ⋃ i, D i) ∪ H) := by
  intro x hx
  obtain ⟨off,proj,mem⟩ := mem_assembly.mp hx
  obtain ⟨y,hy,pin,inside,outside⟩ := (panel_iff ad).mp mem
  choose z hz sub eq using fun i ↦ correction (ad i).1 (ad i).2.1 hy.1 (proj i) (inside i)
  obtain ⟨v,hv,zero,agree⟩ := merge layout hz sub
  refine chop_iff.mpr ⟨off,v + y,B.add_mem hv hy.1,?_,?_⟩
  · rintro a (⟨ha,out⟩ | ha)
    · have ya : y a = 0 := congrFun (LinearMap.mem_ker.mp hy.2) ⟨a,ha⟩
      simp [zero a out,ya]
    simp [zero a (off_H apart ha),pin a ha]
  intro a ha
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
  rcases hi with target | ⟨j,rfl⟩
  · simp [agree i a target,eq i a target]
  simp [zero _ (exterior layout i j),outside i j]

theorem clear (priv : ∀ i, Private B (D i) I)
    (layout : Layout D f) (ad : ∀ i, Adapts B (D i) I (e i) (g i))
    (apart : ∀ i, Disjoint H (D i)) :
    chop B (⋃ i, pad D f i)ᶜ ((I \ ⋃ i, D i) ∪ H) ≤
      assembly B D f g (panel (center B I) H e f) := by
  intro x hx
  obtain ⟨off,w,hw,pin,read⟩ := chop_iff.mp hx
  have target (i) (a) (ha : a ∈ D i) : x a = w a :=
    read a (Set.mem_iUnion.mpr ⟨i,.inl ha⟩)
  refine mem_assembly.mpr ⟨off,fun i ↦ mem_project.mpr
    ⟨w,hw,funext fun a ↦ (target i a a.property).symm⟩,?_⟩
  choose z hz sub eq using fun i ↦ (priv i w).exists
  obtain ⟨v,hv,zero,agree⟩ := merge layout hz sub
  have centered : w - v ∈ center B I := by
    refine ⟨B.sub_mem hw hv,LinearMap.mem_ker.mpr ?_⟩
    funext a
    apply sub_eq_zero.mpr
    by_cases ha : a.val ∈ ⋃ i, D i
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
      exact ((agree i _ hi).trans (eq i _ ⟨hi,a.property⟩)).symm
    exact (pin _ (.inl ⟨a.property,ha⟩)).trans (zero _ ha).symm
  refine (panel_iff ad).mpr ⟨w - v,centered,?_,?_,?_⟩
  · intro a ha
    simp [pin a (.inr ha),zero a (off_H apart ha)]
  · intro i j
    have sec : restrictCoords (ZMod 2) (D i) (z i) ∈ sectionSpace B (D i) :=
      mem_sectionSpace.mpr ⟨z i,hz i,funext fun a ↦ show z i a = 0 from
        by_contra fun ne ↦ a.property (sub i ne),rfl⟩
    have vanish := ((ad i).1.kernel _ (hz i)).mpr sec j
    rw [map_sub,(ad i).2.1 x w (target i) j,(ad i).2.1 v (z i) (agree i) j,vanish,sub_zero]
  intro i j
  have h := read (f i j) (Set.mem_iUnion.mpr ⟨i,.inr (Set.mem_range_self j)⟩)
  simp [h,zero _ (exterior layout i j)]

end Actual

theorem original :
    open Finset Matrix Module in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] {n : ℕ}
      (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (I : Set ι) (c : Fin n → C)
      (e f : Fin n → Fin 3 → ι) (g : Fin n → Ports ι) (H : Set ι),
      let D := fun i ↦ fiber p (c i)
      Pivots B p I → Layout D f → (∀ i, Adapts B (D i) I (e i) (g i)) →
      (∀ i, Disjoint H (D i)) →
        assembly B D f g (panel (center B I) H e f) =
          chop B (⋃ i, pad D f i)ᶜ ((I \ ⋃ i, D i) ∪ H) := by
  intro ι C _ _ n B p I c e f g H D hp layout ad apart
  exact le_antisymm (Actual.restore layout ad apart)
    (Actual.clear (fun i ↦ hp (c i)) layout ad apart)

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # The exterior edge shore reached from the doors -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.OuterCut

open Finset Mass
open scoped Classical

variable {ι V C : Type} {G : Ends ι V} {D Y : Set ι} {X R : Set V}

/-- At a reached edge, an endpoint on the old boundary would also
belong to the sample boundary. -/
theorem closed (sub : Y ⊆ D) (step : ∀ u ∈ R \ ∅, ∀ v,
    Near G Dᶜ u v → v ∉ border G Y ∪ X → v ∈ R) :
    Mass.Closed G D (border G D ∪ X) R := by
  intro u hu v hv adj
  apply step u ⟨hu,by simp⟩ v adj
  rintro (⟨⟨i,hi,hit⟩,_⟩|x)
  · obtain ⟨j,hj,h⟩ := adj
    exact hv (.inl ⟨⟨i,sub hi,hit⟩,j,hj,h.elim (fun z ↦ .inr z.2) (fun z ↦ .inl z.1)⟩)
  exact hv (.inr x)

theorem boundary (start : doors G Y D \ X ⊆ R)
    (step : ∀ u ∈ R \ ∅, ∀ v, Near G Dᶜ u v → v ∉ border G Y ∪ X → v ∈ R) :
    border G (D ∪ edges G D R) ⊆ border G Y ∪ X := by
  rintro v ⟨⟨i,hi,hit⟩,j,hj,other⟩
  by_contra hv
  have off : j ∉ D := fun h ↦ hj (.inl h)
  have reach : v ∈ R := by
    rcases hi with a|b
    · exact start ⟨⟨⟨⟨i,a,hit⟩,j,off,other⟩,fun h ↦ hv (.inl h)⟩,fun h ↦ hv (.inr h)⟩
    exact propagate (G := G) (D := D) (K := R) (Z := border G Y ∪ X)
      (fun u hu w hw adj ↦ step u ⟨hu,by simp⟩ w adj hw) hv b hit
  exact hj (.inr ⟨off,v,reach,other⟩)

variable [Fintype C] {e : C → Fin 3 → ι} {p : C → V}

theorem few {m : ℕ} {l : Fin m → V} {K : Set V}
    (anc : Anchors G e p) (clean : Clean e univ D) (line : Spine G e p D l)
    (closed : Mass.Closed G D (border G D ∪ X) R) (stop : Disjoint R (Set.range l))
    (safe : Disjoint K (border G D ∪ X)) (joined : Joined G Dᶜ K) (big : Big e p D K) :
    minority e (D ∪ edges G D R) := by
  obtain ⟨j,hj⟩ := line.hits K (safe.mono_right Set.subset_union_left) joined big
  have away (v) (hv : v ∈ K) : v ∉ border G D ∪ X := Set.disjoint_left.mp safe hv
  have miss (v) (hv : v ∈ K) : v ∉ R := by
    intro h
    have reach := joined (fun u ↦ u ∈ R)
      (fun u _ w hw adj hu ↦ closed u hu w (away w hw) adj) v hv h _ hj
    exact Set.disjoint_left.mp stop reach ⟨j,rfl⟩
  have sub : tally e p D K ⊆ side e univ (D ∪ edges G D R)ᶜ := by
    intro c hc
    obtain ⟨mem,inside⟩ := mem_tally.mp hc
    apply voting anc
    intro i inc
    have off := (Thinning.clean_compl clean c (mem_univ _) i).mpr (mem_filter.mp mem).2
    exact fun h ↦ miss _ inside (propagate closed (away _ inside) (h.resolve_left off) inc)
  have := card_le_card sub
  have part := Thinning.partition e univ (D ∪ edges G D R)
  rw [card_univ] at part
  change Fintype.card C < 2 * (tally e p D K).card at big
  unfold minority
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark.OuterCut

/-! # Routing all the sample doors to the spine

If the separator were too small, a connected majority of anchors would
still meet the spine. The shore reached from the doors therefore has a
minority vote. After rounding, it still contains the entire sample and
violates the pool's protected width.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset ExitSelection Mass
open scoped Classical

theorem outerTest :
    open Matrix Module Binary Function Block Wing in
    ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
      (s d : ℕ) (Y : Set ι) (F T A : Finset C) (L : C → Set ι)
      (p : C → V) (m : ℕ) (l : Fin m → V), 3 ≤ s → plenty s ≤ Fintype.card C →
      Network G cog e a → Anchors G e p → Pool G e s d Y F L → Exits G s d Y T L →
      T ⊆ F → A ⊆ T → A.card = s → Spine G e p (sample Y L A) l →
      Escape G (sample Y L A)ᶜ (border G Y) (doors G Y (sample Y L A)) (Set.range l) ∅ (d * s) := by
  intro ι C V _ _ _ G cog e a s d Y F T A L p m l _ plentyC net anc pool exits
    sub sel size line X R drop cost start _ stop _ step
  let D := sample Y L A
  have chosen := sel.trans sub
  obtain ⟨clean,vote⟩ := sample_votes pool chosen
  have enough : 8 * ((border G D ∪ X).ncard + (side e univ D).card + 1) ≤ Fintype.card C := by
    have marks := sample_card pool chosen
    have widthD := sample_upper (A := A) (fun c hc ↦ exits.count c (sel hc))
    rw [size] at marks widthD
    have degree : d * s ≤ 3 * s := Nat.mul_le_mul_right _ (by rcases pool.degree with h|h <;> omega)
    have bound : (border G D ∪ X).ncard ≤ width G D + X.ncard := Set.ncard_union_le _ _
    have := pool.width_le
    unfold plenty at plentyC
    unfold D at bound ⊢
    omega
  obtain ⟨K,safe,joined,big⟩ := largeSet G cog e a p D (border G D ∪ X)
    net anc clean Set.subset_union_left enough
  have closed := OuterCut.closed (subset_sample Y L A) step
  have small := OuterCut.few anc clean line closed stop safe joined big
  let S := D ∪ edges G D R
  have upper : width G S ≤ width G Y + X.ncard :=
    (Set.ncard_le_ncard (OuterCut.boundary start step)).trans (Set.ncard_union_le ..)
  obtain ⟨whole,same,le,keep⟩ := roundBoundary G cog e a S net
  have minor : minority e (rounded e univ S) := by
    unfold minority
    rw [same]
    exact small
  have contain := keep D Set.subset_union_left clean
  have left : A ⊆ side e univ (rounded e univ S) := by
    apply Subset.trans _ (Selection.mono e contain)
    change A ⊆ side e univ (sample Y L A)
    rw [vote]
    exact subset_union_right
  have gain := pool.protect _ ((subset_sample Y L A).trans contain) whole minor s le_rfl
    (size.symm.trans_le (card_le_card (subset_inter chosen left)))
  exact (show X.ncard < d * s from (Nat.le_add_right ..).trans_lt cost).not_ge
    (Nat.le_of_add_le_add_left (gain.trans (le.trans upper)))

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Minimizing labelled minors and transporting exterior panels

The pins of a second operation lift through the first label injection.
This both composes tagged minors and transports a panel with its selected
exterior coordinates. A strict reduction of the label count terminates
the search for a smallest linked minor.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Binary Block Wing Function Replication
open scoped Classical

variable {ι κ η C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {V : Submodule (ZMod 2) (κ → ZMod 2)} {W : Submodule (ZMod 2) (η → ZMod 2)}
    {e : C → Fin 3 → ι} {r : C → Fin 3 → κ} {s : C → Fin 3 → η}

namespace Tagged

theorem refl (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι) :
    Tagged B e B e := by
  refine ⟨id,∅,injective_id,fun _ ↦ Set.notMem_empty _,fun _ _ ↦ rfl,?_⟩
  rw [copies_id]
  ext x
  simp [mem_center_iff]

theorem lift (h : Tagged B e V r) (J : Set κ) :
    ∃ (f : κ → ι) (H : Set ι), Injective f ∧ (∀ i, i ∉ J → f i ∉ H) ∧
      (∀ c j, f (r c j) = e c j) ∧ center V J = copies (center B H) f := by
  obtain ⟨f,H,inj,off,eq,rfl⟩ := h
  refine ⟨f,H ∪ f '' J,inj,?_,eq,?_⟩
  · rintro i hi (bad | ⟨j,hj,same⟩)
    · exact off i bad
    exact hi (inj same ▸ hj)
  ext x
  rw [mem_center_iff,mem_copies]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,pin⟩
    obtain ⟨mem,zero⟩ := mem_center_iff.mp hy
    refine ⟨y,mem_center_iff.mpr ⟨mem,?_⟩,rfl⟩
    rintro i (hi | ⟨j,hj,rfl⟩)
    · exact zero _ hi
    exact pin j hj
  rintro ⟨y,hy,rfl⟩
  obtain ⟨mem,zero⟩ := mem_center_iff.mp hy
  refine ⟨⟨y,mem_center_iff.mpr ⟨mem,fun i hi ↦ zero i (.inl hi)⟩,rfl⟩,?_⟩
  exact fun i hi ↦ zero _ (.inr (Set.mem_image_of_mem _ hi))

theorem trans (h : Tagged B e V r) (k : Tagged V r W s) : Tagged B e W s := by
  obtain ⟨g,J,ig,off,eq,rfl⟩ := k
  obtain ⟨f,H,inj,avoid,tag,pin⟩ := h.lift J
  refine ⟨f ∘ g,H,inj.comp ig,fun i ↦ avoid _ (off i),?_,?_⟩
  · exact fun c j ↦ (congrArg f (eq c j)).trans (tag c j)
  rw [pin,copies_comp]

theorem regular [Fintype ι] (h : Tagged B e V r) (reg : Regular B) : Regular V := by
  obtain ⟨f,H,_,_,_,rfl⟩ := h
  apply Replication.regular f
  simpa using Cost.center_regular (reg.sectionSpace Hᶜ)

theorem frame [Fintype C] (h : Tagged B e V r) (fr : Frame B e)
    (links : Links V r univ 0) : Frame V r := by
  obtain ⟨f,H,_,_,eq,rfl⟩ := h
  refine ⟨fr.many,?_,?_,?_,links⟩
  · intro c hc d hd ne i j same
    apply fr.separate c hc d hd ne i j
    rw [← eq,← eq,same]
  · intro c i j same
    apply fr.inj c
    rw [← eq,← eq,same]
  rintro c _ ⟨x,hx,rfl⟩
  simpa only [read_apply,eq] using fr.sums c x hx.1

end Tagged

theorem transport :
    open Matrix Module in
    ∀ {ι κ C : Type} (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
      (V : Submodule (ZMod 2) (κ → ZMod 2)) (r : C → Fin 3 → κ) (L : Finset C) (n : ℕ),
      Tagged B e V r → Exhibits V r L n → Exhibits B e L n := by
  rintro ι κ C B e V r L n h ⟨τ,g,J,b,distinct,inside,inj,off,shape⟩
  obtain ⟨f,H,fi,avoid,tag,pin⟩ := h.lift J
  let u := fun i j ↦ f (g i j)
  have eq : labels (e ∘ τ) u = f ∘ labels (r ∘ τ) g := by
    funext ⟨i,j⟩
    cases j with
    | inl j => exact (tag (τ i) j).symm
    | inr => rfl
  refine ⟨τ,u,H,b,distinct,inside,?_,?_,?_⟩
  · rw [eq]
    exact fi.comp inj
  · rw [eq]
    exact fun x ↦ avoid _ (off x)
  rw [panel,eq,← copies_comp,← pin]
  exact shape

private theorem smallest [Fintype C] {ι : Type} [Fintype ι]
    {B : Submodule (ZMod 2) (ι → ZMod 2)} {e : C → Fin 3 → ι}
    (reg : Regular B) (fr : Frame B e) :
    ∃ (κ : Type) (_ : Fintype κ) (V : Submodule (ZMod 2) (κ → ZMod 2))
      (r : C → Fin 3 → κ), Regular V ∧ Tagged B e V r ∧ Smallest V r := by
  by_cases done : ∀ {κ : Type} [Fintype κ] (V : Submodule (ZMod 2) (κ → ZMod 2))
      (r : C → Fin 3 → κ), Tagged B e V r → Links V r univ 0 → Fintype.card ι ≤ Fintype.card κ
  · exact ⟨ι,_,B,e,reg,Tagged.refl B e,⟨fr,done⟩⟩
  push Not at done
  obtain ⟨κ,inst,V,r,h,links,lt⟩ := done
  obtain ⟨η,fη,W,s,regW,k,least⟩ := smallest (h.regular reg) (h.frame fr links)
  exact ⟨η,fη,W,s,regW,h.trans k,least⟩
termination_by Fintype.card ι

theorem minimize :
    open Matrix Module in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (e : C → Fin 3 → ι), Regular B → Frame B e →
      ∃ (κ : Type) (_ : Fintype κ) (V : Submodule (ZMod 2) (κ → ZMod 2))
        (r : C → Fin 3 → κ), Regular V ∧ Tagged B e V r ∧ Smallest V r := by
  intro ι C _ _ B e reg fr
  exact smallest reg fr

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Choosing one distinct majority vertex per triangle or star

In the graphic case every corner witnesses a vote. Hall's inequality
follows by applying the boundary condition to at most half the marks.
In the cographic case the centers are already distinct.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

namespace Choice

variable {ι C V : Type} [Fintype ι] [Fintype V] [Fintype C]
    {G : Ends ι V} {e : C → Fin 3 → ι} {a : C → Fin 3 → V} {cog : Bool}
    {s d : ℕ} {Y : Set ι} {F T A : Finset C} {L : C → Set ι}

private theorem bound (net : Network G cog e a) (S : Finset C) :
    2 * min S.card (Fintype.card C - S.card) ≤
      (S.biUnion (fun c ↦ univ.image (a c))).card - 1 := by
  let D := {i | ∃ c ∈ S, i ∈ Set.range (e c)}
  have eq : side e univ D = S := by
    ext c
    have all (j) : e c j ∈ D ↔ c ∈ S := by
      constructor
      · rintro ⟨d,h,ℓ,he⟩
        have cd : d = c := by_contra fun ne ↦
          net.separate _ (mem_univ _) _ (mem_univ _) ne ℓ j he
        exact cd ▸ h
      exact fun h ↦ ⟨c,h,Set.mem_range_self _⟩
    simp [side,Thinning.votes_iff all]
  have subset : border G D ⊆ (↑(S.biUnion fun c ↦ univ.image (a c)) : Set V) := by
    rintro v ⟨⟨i,⟨c,hc,mem⟩,inc⟩,j,hj,hj'⟩
    have b : v ∈ border G (Set.range (e c)) :=
      ⟨⟨i,mem,inc⟩,j,fun h ↦ hj ⟨c,hc,h⟩,hj'⟩
    obtain ⟨k,hk⟩ := Selection.boundary (net.form c) b
    exact mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨k,mem_univ _,hk⟩⟩
  have size := Set.ncard_le_ncard subset
  rw [Set.ncard_coe_finset] at size
  have both := Thinning.partition e univ D
  rw [eq,card_univ] at both
  have cut := net.lower D
  rw [eq, show (side e univ Dᶜ).card = Fintype.card C - S.card by omega] at cut
  exact cut.trans (Nat.sub_le_sub_right size _)

private theorem hall (net : Network G cog e a) (S : Finset C) :
    S.card ≤ (S.biUnion (fun c ↦ univ.image (a c))).card := by
  have total := net.many
  have full := S.card_le_univ
  rcases le_total (2 * S.card) (Fintype.card C) with small | large
  · have := bound net S
    omega
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq (show Fintype.card C / 2 ≤ S.card by omega)
  have low := bound net T
  have le : (T.biUnion fun c ↦ univ.image (a c)) ⊆ S.biUnion (fun c ↦ univ.image (a c)) := by
    intro v hv
    obtain ⟨c,hc,hit⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨c,sub hc,hit⟩
  have := card_le_card le
  omega

theorem graphic (net : Network G false e a) : ∃ p, Anchors G e p := by
  obtain ⟨p,inj,hit⟩ := (all_card_le_biUnion_card_iff_exists_injective
    (fun c ↦ univ.image (a c))).mp (hall net)
  refine ⟨p,inj,fun c ↦ ?_⟩
  obtain ⟨j,_,eq⟩ := mem_image.mp (hit c)
  obtain ⟨_,x,y,z⟩ := (show IsCycle G (e c) (a c) from net.form c)
  rw [← eq]
  fin_cases j
  · exact .inl ⟨x.incident.1,y.incident.1⟩
  · exact .inr (.inl ⟨x.incident.2,z.incident.1⟩)
  exact .inr (.inr ⟨y.incident.2,z.incident.2⟩)

omit [Fintype V] in
theorem cographic (net : Network G true e a) : ∃ p, Anchors G e p := by
  choose p star using (show ∀ c, ∃ u, IsStar G (e c) u (a c) from net.form)
  refine ⟨p,?_,fun c ↦ .inl ⟨((star c).2.2.1 0).incident.1,
    ((star c).2.2.1 1).incident.1⟩⟩
  intro c d eq
  have h := ((star c).2.2.1 0).incident.1
  rw [eq] at h
  obtain ⟨j,hj⟩ := (star d).2.2.2 _ h
  exact by_contra fun ne ↦ net.separate c (mem_univ _) d (mem_univ _) ne _ _ hj.symm

end Choice

theorem assign :
    ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V),
      Network G cog e a → ∃ p, Anchors G e p := by
  intro ι C V _ _ _ G cog e a net
  cases cog
  · exact Choice.graphic net
  exact Choice.cographic net

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Rooms consisting of arms, line intervals and auxiliary star centers -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Assembling

open Finset Function
open scoped Classical

variable {ι C V : Type} [Fintype ι] [Fintype C]
    {G : Ends ι V} {cog : Bool} {e : C → Fin 3 → ι} {a : C → Fin 3 → V}
    {s d m n : ℕ} {q : Fin s → C} {π : Fin s → Equiv.Perm (Fin 3)}
    {l : Fin m → V} {W : Set V} {K : Fin s → Fin 3 → Set V} {f : Fin s → Fin 3 → ℕ}
    {r : Fin n → Fin 3 → Fin s} {Z : Fin n → Fin 3 → Set ℕ}
    {i k : Fin n} {t : Fin s} {u : V}

def room (G : Ends ι V) (e : C → Fin 3 → ι) (a : C → Fin 3 → V) (q : Fin s → C)
    (l : Fin m → V) (K : Fin s → Fin 3 → Set V) (r : Fin n → Fin 3 → Fin s)
    (Z : Fin n → Fin 3 → Set ℕ) (i : Fin n) : Set V :=
  {x | (∃ j h, x ∈ K (r i j) h) ∨ (∃ j, x ∈ track l (Z i j)) ∨
    ∃ j, j ≠ 1 ∧ IsStar G (e (q (r i j))) x (a (q (r i j)))}

theorem exclude (net : Network G cog e a) (fan : Fan G e a s d m q π l W K f)
    (star : IsStar G (e (q t)) u (a (q t))) (ne : ∀ j, j ≠ 1 → t ≠ r i j) :
    u ∉ room G e a q l K r Z i := by
  rintro (⟨j,h,hit⟩|⟨j,hit⟩|⟨j,aux,other⟩)
  · exact no_arm net fan star _ _ hit
  · exact no_line fan star (track_range _ _ hit)
  exact different net fan star (ne j aux) 0 (other.2.2.1 0).incident.1

omit [Fintype ι] [Fintype C] in
theorem apart (zones : Zones f d m n r Z) (ne : i ≠ k) (a b : Fin 3) :
    r i a ≠ r k b := by
  intro eq
  exact ne (congrArg Prod.fst (zones.inj (a₁ := (i,a)) (a₂ := (k,b)) eq))

theorem share (net : Network G cog e a) (fan : Fan G e a s d m q π l W K f)
    (zones : Zones f d m n r Z) (ne : i ≠ k) :
    room G e a q l K r Z i ∩ room G e a q l K r Z k ⊆ W := by
  rintro x ⟨hx,hy⟩
  have noHelper (b) (star : IsStar G (e (q (r k b))) x (a (q (r k b)))) : False :=
    exclude net fan star (fun _ _ ↦ apart zones ne.symm _ _) hx
  rcases hx with ⟨j,h,left⟩|⟨j,left⟩|⟨j,_,star⟩
  · rcases hy with ⟨b,c,right⟩|⟨b,right⟩|⟨b,_,star⟩
    · exact fan.sep _ _ _ _ (fun eq ↦ apart zones ne _ _ (congrArg Prod.fst eq)) ⟨left,right⟩
    · exact (Set.disjoint_left.mp (fan.free _ _) left (track_range _ _ right)).elim
    exact (noHelper b star).elim
  · rcases hy with ⟨b,c,right⟩|⟨b,right⟩|⟨b,_,star⟩
    · exact (Set.disjoint_left.mp (fan.free _ _) right (track_range _ _ left)).elim
    · have dis := fan.line.disjoint (zones.sep i j k b (by simp [ne]))
      exact (Set.disjoint_left.mp dis left right).elim
    exact (noHelper b star).elim
  exact (exclude net fan star (fun _ _ ↦ apart zones ne _ _) hy).elim

end GroupOptimization.DeltaModularIP.Shared.Mark.Assembling

/-! # The two auxiliary marks complete each stage -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Assembling

open Finset Function
open scoped Classical

variable {ι C V : Type} [Fintype ι] [Fintype C]
    {G : Ends ι V} {cog : Bool} {e : C → Fin 3 → ι} {a : C → Fin 3 → V}
    {s d m n : ℕ} {q : Fin s → C} {π : Fin s → Equiv.Perm (Fin 3)}
    {l : Fin m → V} {W : Set V} {K : Fin s → Fin 3 → Set V} {f : Fin s → Fin 3 → ℕ}
    {r : Fin n → Fin 3 → Fin s} {Z : Fin n → Fin 3 → Set ℕ}
    {i k : Fin n} {t : Fin s} {u : V}

def targets (q : Fin s → C) (r : Fin n → Fin 3 → Fin s) (i : Fin n) := q (r i 1)

omit [Fintype ι] [Fintype C] in
theorem sub : off e q ⊆ off e (targets q r) := fun _ h i j ↦ h (r i 1) j

theorem helper (net : Network G cog e a) (fan : Fan G e a s d m q π l W K f)
    (zones : Zones f d m n r Z) {j : Fin 3} (aux : j ≠ 1) (h : Fin 3) :
    e (q (r i j)) h ∈ off e (targets q r) := by
  intro k b
  apply net.separate _ (mem_univ _) _ (mem_univ _)
  apply fan.inj.ne
  intro eq
  exact aux (congrArg Prod.snd (zones.inj (a₁ := (i,j)) (a₂ := (k,1)) eq))

omit [Fintype ι] [Fintype C] in
theorem clique {v : Fin 3 → V} {b : Fin 3 → ι} {E : Set ι}
    (cyc : IsCycle G b v) (ok : ∀ j, b j ∈ E) (j k : Fin 3) (ne : j ≠ k) :
    Near G E (v j) (v k) := by
  have ab : Near G E (v 0) (v 1) := ⟨_,ok 0,cyc.2.1⟩
  have ac : Near G E (v 0) (v 2) := ⟨_,ok 1,cyc.2.2.1⟩
  have bc : Near G E (v 1) (v 2) := ⟨_,ok 2,cyc.2.2.2⟩
  fin_cases j <;> fin_cases k <;>
    first | exact (ne rfl).elim | exact ab | exact ac | exact bc |
          exact ab.symm | exact ac.symm | exact bc.symm

omit [Fintype ι] [Fintype C] in
theorem row_inj (zones : Zones f d m n r Z) (i : Fin n) : Injective (r i) := by
  intro j k eq
  exact congrArg Prod.snd (zones.inj (a₁ := (i,j)) (a₂ := (i,k)) eq)

theorem stage (net : Network G cog e a) (fan : Fan G e a s d m q π l W K f)
    (zones : Zones f d m n r Z) (i : Fin n) :
    Stage G (off e (targets q r)) d m l W (room G e a q l K r Z i)
      (K ∘ r i) (f ∘ r i) (Z i) := by
  have inj := row_inj zones i
  have cancel (j h k b : Fin 3) (eq : (r i j,h) = (r i k,b)) : (j,h) = (k,b) :=
    Prod.ext (inj (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
  have pos : Positions 3 d m (f ∘ r i) := by
    exact ⟨fan.pos.degree,fun _ ↦ fan.pos.sorted _,fun _ ↦ fan.pos.onLine _,
      fun _ ↦ fan.pos.hub _,fun _ _ _ _ lt eq ↦ cancel _ _ _ _ (fan.pos.unique _ _ _ _ lt eq)⟩
  refine ⟨pos,fan.line.mono sub,fan.small,zones.interval i,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun j k ne ↦ zones.sep i j i k (by simp [ne])
  · exact fun j _ hit ↦ .inr (.inl ⟨j,hit⟩)
  · exact fun j h _ hit ↦ .inl ⟨j,h,hit⟩
  · exact fun j h ↦ (fan.joined (r i j) h).mono sub
  · exact fun j h ↦ fan.free (r i j) h
  · exact fun j h k b ne ↦ fan.sep _ _ _ _ (mt (cancel j h k b) ne)
  · exact fun j h ↦ fan.clear (r i j) h
  · exact fun j h ↦ fan.common (r i j) h
  · intro j h lt
    obtain ⟨v,hv,edge⟩ := fan.endEdge (r i j) h lt
    exact ⟨v,hv,edge.mono sub⟩
  intro j aux
  have ok := helper (i := i) net fan zones aux
  have form := net.form (q (r i j))
  unfold Form at form
  split at form
  · obtain ⟨v,star⟩ := form
    refine .inr ⟨{v},Set.singleton_subset_iff.mpr (.inr (.inr ⟨j,aux,star⟩)),
      Joined.single G _ v,Set.disjoint_singleton_left.mpr (no_line fan star),
      fun k h ↦ Set.disjoint_singleton_left.mpr (no_arm net fan star (r i k) h),?_⟩
    intro h
    exact ⟨_,fan.corner _ h,v,rfl,_,ok _,(star.2.2.1 _).symm⟩
  exact .inl fun h k ne ↦ ⟨_,fan.corner _ h,_,fan.corner _ k,
    clique form ok _ _ ((π _).injective.ne ne)⟩

end GroupOptimization.DeltaModularIP.Shared.Mark.Assembling

/-! # Combining the three interval patterns into disjoint rooms

Each room uses the two neighboring marks for links and keeps its middle
mark untouched. The order of the arms is undone on the three final sites.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Assembling
open scoped Classical

namespace Assembling

theorem restore {ι V : Type} {G : Ends ι V} {E : Set ι} {R : Set V}
    {A : Fin 3 → Set V} {b : Fin 3 → V} (p : Equiv.Perm (Fin 3))
    (touch : ∀ j, b (p j) ∈ A j) (config : Configuration G E R A) :
    Configuration G E R (fun j ↦ {b j}) := by
  obtain ⟨X,sites,apart,form⟩ := config
  refine ⟨X ∘ p.symm,fun j ↦ ⟨Set.singleton_subset_iff.mpr ?_,(sites _).2⟩,
    fun j k ne ↦ apart _ _ (p.symm.injective.ne ne),?_⟩
  · apply (sites _).1
    simpa using touch (p.symm j)
  rcases form with clique | ⟨U,sub,joined,dis,center⟩
  · exact .inl fun j k ne ↦ clique _ _ (p.symm.injective.ne ne)
  exact .inr ⟨U,sub,joined,fun _ ↦ dis _,fun _ ↦ center _⟩

end Assembling

theorem assemble : (
    open Matrix Module Binary Function Block Wing in
    ∀ {ι V : Type} (G : Ends ι V) (E : Set ι) (d m : ℕ) (l : Fin m → V)
      (W R : Set V) (A : Fin 3 → Fin 3 → Set V) (g : Fin 3 → Fin 3 → ℕ)
      (Z : Fin 3 → Set ℕ), Stage G E d m l W R A g Z → Tripod d g Z →
        Configuration G E R (A 1)) → (
    open Matrix Module Binary Function Block Wing in
    ∀ {ι V : Type} (G : Ends ι V) (E : Set ι) (d m : ℕ) (l : Fin m → V)
      (W R : Set V) (A : Fin 3 → Fin 3 → Set V) (g : Fin 3 → Fin 3 → ℕ)
      (Z : Fin 3 → Set ℕ), Stage G E d m l W R A g Z → Parallel d g Z →
        Configuration G E R (A 1)) → (
    open Matrix Module Binary Function Block Wing in
    ∀ {ι V : Type} (G : Ends ι V) (E : Set ι) (d m : ℕ) (l : Fin m → V)
      (W R : Set V) (A : Fin 3 → Fin 3 → Set V) (g : Fin 3 → Fin 3 → ℕ)
      (Z : Fin 3 → Set ℕ), Stage G E d m l W R A g Z → Flanked d g Z →
        Configuration G E R (A 1)) → (
    open Matrix Module Binary Function Block Wing in
    ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V] {s d m n : ℕ}
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
      (q : Fin s → C) (π : Fin s → Equiv.Perm (Fin 3)) (l : Fin m → V)
      (W : Set V) (K : Fin s → Fin 3 → Set V) (f : Fin s → Fin 3 → ℕ)
      (r : Fin n → Fin 3 → Fin s) (Z : Fin n → Fin 3 → Set ℕ),
      Network G cog e a → Fan G e a s d m q π l W K f → Zones f d m n r Z →
        ∃ R, Rooms G e a (fun i ↦ q (r i 1)) W R) := by
  intro tripod parallel flanked ι C V _ _ _ s d m n G cog e a q π l W K f r Z net fan zones
  refine ⟨room G e a q l K r Z,?_,fan.small,fun _ _ ne ↦ share net fan zones ne,?_,?_⟩
  · intro i j eq
    exact congrArg Prod.fst (zones.inj (a₁ := (i,1)) (a₂ := (j,1)) (fan.inj eq))
  · intro i u star j
    apply exclude net fan star
    intro k ne eq
    exact ne (congrArg Prod.snd (zones.inj (a₁ := (j,k)) (a₂ := (i,1)) eq.symm))
  intro i
  apply restore (A := K (r i 1)) (π (r i 1)) (fan.corner (r i 1))
  have st := stage net fan zones i
  rcases zones.plan i with h|h|h
  · exact tripod _ _ _ _ _ _ _ _ _ _ st h
  · exact parallel _ _ _ _ _ _ _ _ _ _ st h
  exact flanked _ _ _ _ _ _ _ _ _ _ st h

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Appending the exterior routes at the sampled doors -/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Mark.Fans

open Function
open scoped Classical

variable {ι V : Type} {G : Ends ι V} {Y D E : Set ι}
    {m : ℕ} {l : Fin m → V} {f : ↥(doors G Y D) → Fin m} {J : ↥(doors G Y D) → Set V}
    {W P Q : Set V} {u v : V}

def append {H : Set V} (J : ↥H → Set V) (P : Set V) (u : V) : Set V :=
  P ∪ {x | ∃ h : u ∈ H, x ∈ J ⟨u,h⟩}

theorem connected (paths : Routes G Y D l f J) (sub : Dᶜ ⊆ E)
    (p : Joined G E P) (hu : u ∈ P) : Joined G E (append J P u) := by
  by_cases h : u ∈ doors G Y D
  · have eq : append J P u = P ∪ J ⟨u,h⟩ := by ext; simp [append,h]
    rw [eq]
    exact p.union ((paths.each ⟨u,h⟩).1.mono sub) ⟨u,hu,(paths.each ⟨u,h⟩).2.1⟩
  simpa [append,h] using p

theorem free (paths : Routes G Y D l f J) (inside : P ⊆ touches G D) (u : V) :
    Disjoint (append J P u) (Set.range l) := by
  apply Set.disjoint_left.mpr
  rintro x (h|⟨hu,h⟩) hit
  · exact Set.disjoint_left.mp paths.avoid hit (inside h)
  exact Set.disjoint_left.mp (paths.each ⟨u,hu⟩).2.2.2.1 h hit

theorem back (paths : Routes G Y D l f J) (hu : u ∈ P) {x : V}
    (h : x ∈ append J P u) (onD : x ∈ touches G D) : x ∈ P := by
  rcases h with p|⟨d,hit⟩
  · exact p
  have eq : x = u := (paths.each ⟨u,d⟩).2.2.1 ⟨hit,onD⟩
  exact eq.symm ▸ hu

theorem separate (paths : Routes G Y D l f J) (p : P ⊆ touches G D)
    (q : Q ⊆ touches G D) (hu : u ∈ P) (hv : v ∈ Q) (avoid : Disjoint W (doors G Y D))
    (sep : P ∩ Q ⊆ W) : append J P u ∩ append J Q v ⊆ W := by
  rintro x ⟨h,k⟩
  by_cases hit : x ∈ touches G D
  · exact sep ⟨back paths hu h hit,back paths hv k hit⟩
  obtain ⟨du,pu⟩ := h.resolve_left (fun a ↦ hit (p a))
  obtain ⟨dv,qv⟩ := k.resolve_left (fun a ↦ hit (q a))
  have ne : (⟨u,du⟩ : ↥(doors G Y D)) ≠ ⟨v,dv⟩ := by
    intro eq
    have same : u = v := congrArg Subtype.val eq
    exact Set.disjoint_left.mp avoid (sep ⟨hu,same.symm ▸ hv⟩) du
  exact (Set.disjoint_left.mp (paths.apart _ _ ne) pu qv).elim

theorem endEdge (paths : Routes G Y D l f J) (sub : Dᶜ ⊆ E)
    (P : Set V) (u : V) (lt : foot f u < m) :
    ∃ x ∈ append J P u, Near G E x (l ⟨foot f u,lt⟩) := by
  have h := foot_lt.mp lt
  obtain ⟨x,hx,edge⟩ := (paths.each ⟨u,h⟩).2.2.2.2
  have eq : (⟨foot f u,lt⟩ : Fin m) = f ⟨u,h⟩ := Fin.ext (dite_eq_left h)
  rw [eq]
  exact ⟨x,.inr ⟨h,hx⟩,edge.mono sub⟩

end GroupOptimization.DeltaModularIP.Shared.Mark.Fans

end

/-! # Reading a fan from ordered endpoints on the exterior path -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Fans

open Finset Function
open scoped Classical

variable {ι V C : Type} {G : Ends ι V} {Y D : Set ι} {L : C → Set ι}
    {m d s : ℕ} {l : Fin m → V} {f : ↥(doors G Y D) → Fin m} {J : ↥(doors G Y D) → Set V}
    {W : Set V} {P : C → Fin 3 → Set V} {y a : C → Fin 3 → V} {e : C → Fin 3 → ι}
    {A : Finset C} {q : Fin s → C}

theorem build (hub : Hub G e a Y A L W y P) (paths : Routes G Y D l f J)
    (inj : Injective q) (mem : ∀ i, q i ∈ A) (deg : d = 2 ∨ d = 3)
    (old : border G Y ⊆ touches G D) (inc : ∀ i, L (q i) ⊆ D)
    (ext : Dᶜ ⊆ off e q) (inside : ∀ i, interior (L (q i)) (e (q i)) ⊆ off e q)
    (emit : ∀ i, exits G Y (L (q i)) ⊆ doors G Y D)
    (π : Fin s → Equiv.Perm (Fin 3))
    (ord : ∀ i, StrictMono (fun j ↦ foot f (y (q i) (π i j))))
    (live : ∀ i j, j.val < d ↔ y (q i) (π i j) ∈ doors G Y D) :
    ∃ K t, Fan G e a s d m q π l W K t := by
  let z i j := y (q i) (π i j)
  let U i j := P (q i) (π i j)
  let t i j := foot f (z i j)
  have arms (i) := hub.arms (q i) (mem i)
  have reach (i j) : z i j ∈ U i j := ((arms i).each _).finish
  have touch (i j) : U i j ⊆ touches G D := by
    intro x hx
    obtain ⟨b,hb,h⟩ := (arms i).inside (π i j) hx
    exact ⟨b,inc i hb,h⟩
  have avoid : Disjoint W (doors G Y D) := Set.disjoint_left.mpr fun _ h k ↦ k.2 (hub.old h)
  have sep (i j k r) (ne : (i,j) ≠ (k,r)) : U i j ∩ U k r ⊆ W := by
    apply hub.apart _ (mem i) _ (mem k)
    intro same
    have eq := inj (congrArg Prod.fst same)
    subst k
    exact ne (Prod.ext rfl ((π i).injective (congrArg Prod.snd same)))
  have pos : Positions s d m t := by
    refine ⟨deg,ord,fun i j h ↦ foot_lt.mpr ((live i j).mp h),?_,?_⟩
    · intro i j h
      exact le_antisymm (foot_le _ _) (not_lt.mp (fun lt ↦
        (not_lt.mpr h) ((live i j).mpr (foot_lt.mp lt))))
    intro i j k r lt eq
    have hit : z i j ∈ doors G Y D := foot_lt.mp lt
    have same : z i j = z k r := equal paths.inj hit eq
    by_contra ne
    exact Set.disjoint_left.mp avoid (sep i j k r ne ⟨reach i j,same.symm ▸ reach k r⟩) hit
  refine ⟨fun i j ↦ append J (U i j) (z i j),t,inj,pos,paths.line.mono ext,hub.small,
    (paths.avoid.mono_right (hub.old.trans old)).symm,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i j ↦ connected paths ext (((arms i).each _).full.mono (inside i)) (reach i j)
  · exact fun i j ↦ .inl ((arms i).each _).start
  · exact fun i j ↦ free paths (touch i j) _
  · exact fun i j k r ne ↦ separate paths (touch i j) (touch k r)
      (reach i j) (reach k r) avoid (sep i j k r ne)
  · intro i j lt
    apply Set.disjoint_left.mpr
    intro x hx hw
    have h := back paths (reach i j) hx (old (hub.old hw))
    have eq : x = z i j := (arms i).stop (π i j) x h (.inr (hub.old hw))
    exact Set.disjoint_left.mp avoid hw (eq.symm ▸ (show z i j ∈ doors G Y D from (live i j).mp lt))
  · intro i j ge
    have endpt : z i j ∈ exits G Y (L (q i)) ∪ W := by
      rw [← hub.ends _ (mem i)]
      exact ⟨π i j,rfl⟩
    have w : z i j ∈ W := endpt.resolve_left fun h ↦
      (not_lt.mpr ge) ((live i j).mpr (emit i h))
    exact ⟨⟨_,w⟩,fun x hx ↦ .inl ((hub.small hx w).symm ▸ reach i j)⟩
  exact fun i j h ↦ endEdge paths ext (U i j) (z i j) (pos.onLine i j h)

end GroupOptimization.DeltaModularIP.Shared.Mark.Fans

/-! # Lifting a panel from a projection

Each target block retains just its three designated readings. Distinct
exterior labels and pins therefore lift outside every target block.
Pinning the lifted coordinates commutes with projection, so both sides
of the comparison undergo the same pinning and coordinate reading.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Block Function Replication
open scoped Classical

namespace Lifting

variable {ι C : Type} {n : ℕ} {p : ι → C} {M : Finset C} {X : Set ι}
  {e : ↥M → Fin 3 → ι} {r : ↥M → Fin 3 → ↥X} {τ : Fin n → ↥M}
  {f : Fin n → Fin 3 → ↥X}

theorem retained (comp : Compression p M X e r) (inside : ∀ c j, e c j ∈ fiber p c.val)
    (c : ↥M) (x : ↥X) (hx : x.val ∈ fiber p c.val) : ∃ j, x = r c j := by
  change p x.val = c.val at hx
  rcases (comp.2 _).mp x.property with miss | ⟨d,j,eq⟩
  · exact (miss (hx.symm ▸ c.property)).elim
  have same : c = d := Subtype.ext
    (hx.symm.trans ((congrArg p eq).trans (inside d j)))
  subst d
  exact ⟨j,Subtype.ext (eq.trans (comp.1 c j).symm)⟩

theorem layout (comp : Compression p M X e r) (inside : ∀ c j, e c j ∈ fiber p c.val)
    (distinct : Injective τ) (inj : Injective (labels (r ∘ τ) f)) :
    Layout (fun i ↦ fiber p (τ i).val) (fun i j ↦ (f i j).val) := by
  have unique (i j) (a b) (eq : (f i a).val = (f j b).val) :
      ((i, Sum.inr a) : Panel n) = (j, Sum.inr b) :=
    inj (Subtype.ext eq)
  have outside (i j) (a) : (f i a).val ∉ fiber p (τ j).val := by
    intro h
    obtain ⟨b,hb⟩ := retained comp inside (τ j) (f i a) h
    have eq : ((i, Sum.inr a) : Panel n) = (j, Sum.inl b) := inj hb
    cases eq
  constructor
  · intro i a b eq
    exact Sum.inr.inj (congrArg Prod.snd (unique i i a b eq))
  · intro i
    apply Set.disjoint_left.mpr
    rintro _ hi ⟨a,rfl⟩
    exact outside i i a hi
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro x (hi|⟨a,rfl⟩) (hj|⟨b,he⟩)
  · exact ne (distinct (Subtype.ext ((show p x = (τ i).val from hi).symm.trans hj)))
  · subst x
    exact outside j i b hi
  · exact outside i j a hj
  exact ne (congrArg Prod.fst (unique i j a b he.symm))

theorem pins (A : Submodule (ZMod 2) (ι → ZMod 2)) (H : Set ↥X) :
    center (project A X) H = copies (center A (Subtype.val '' H)) Subtype.val := by
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hz⟩
    refine mem_copies.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    funext i
    obtain ⟨j,hj,eq⟩ := i.property
    change x i.val = 0
    rw [← eq]
    exact congrFun (LinearMap.mem_ker.mp hz) ⟨j,hj⟩
  rintro ⟨x,⟨hx,hz⟩,rfl⟩
  exact ⟨mem_project.mpr ⟨x,hx,rfl⟩,LinearMap.mem_ker.mpr
    (funext fun i ↦ congrFun (LinearMap.mem_ker.mp hz) ⟨i.val,Set.mem_image_of_mem _ i.property⟩)⟩

theorem panel_eq (comp : Compression p M X e r) (A : Submodule (ZMod 2) (ι → ZMod 2))
    (H : Set ↥X) (τ : Fin n → ↥M) (f : Fin n → Fin 3 → ↥X) :
    panel A (Subtype.val '' H) (e ∘ τ) (fun i j ↦ (f i j).val) =
      panel (project A X) H (r ∘ τ) f := by
  rw [panel,panel,pins,copies_comp]
  congr 1
  funext z
  rcases z with ⟨i,j|j⟩
  · exact (comp.1 (τ i) j).symm
  rfl

end Lifting

/-- All operations on non-target labels can be performed on both
sides, with target indices still pointing to the original blocks. -/
theorem liftPanel :
    open Finset Matrix Module Wing in
    ∀ {ι C : Type} [Fintype ι] {n : ℕ} (A : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (M : Finset C) (X : Set ι) (e : ↥M → Fin 3 → ι) (r : ↥M → Fin 3 → ↥X)
      (V : Submodule (ZMod 2) (↥X → ZMod 2)) (L : Finset ↥M),
      Compression p M X e r → (∀ c j, e c j ∈ fiber p c.val) → Exhibits V r L n →
      ∃ (τ : Fin n → ↥M) (f : Fin n → Fin 3 → ι) (H : Set ι) (b : Fin n → Bool),
        Layout (fun i ↦ fiber p (τ i).val) f ∧ (∀ i, Disjoint H (fiber p (τ i).val)) ∧
          distance (panel A H (e ∘ τ) f) (shape b) ≤ distance (project A X) V := by
  intro ι C _ n A p M X e r V L comp inside exhibit
  obtain ⟨τ,f,H,b,distinct,_,inj,miss,eq⟩ := exhibit
  refine ⟨τ,fun i j ↦ (f i j).val,Subtype.val '' H,b,
    Lifting.layout comp inside distinct inj,?_,?_⟩
  · intro i
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hi
    obtain ⟨j,rfl⟩ := Lifting.retained comp inside (τ i) x hi
    exact miss (i,.inl j) hx
  rw [Lifting.panel_eq comp,← eq]
  exact (distance_map_le (center (project A X) H) (center V H)
    (read (ZMod 2) (labels (r ∘ τ) f))).trans
      (distance_inf_le (project A X) V (LinearMap.ker (restrictCoords (ZMod 2) H)))

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Counting disjoint nonregular groups on a comparison -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

theorem count :
    ∀ {ι C : Type} [Fintype ι] [Fintype C] {n : ℕ}
      (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (I : Set ι) (M : Finset C)
      (X : Set ι) (e : ↥M → Fin 3 → ι) (r : ↥M → Fin 3 → ↥X)
      (V : Submodule (ZMod 2) (↥X → ZMod 2)) (L : Finset ↥M),
      Pivots B p I → (∀ c ∈ M, BadWing B (fiber p c)) →
      (∀ c : ↥M, ReadsAll (center B I) (fiber p c.val) (e c)) → Compression p M X e r →
      Exhibits V r L n → n ≤ Flag.nonregularity B + 2 * distance (project (center B I) X) V := by
  intro ι C _ _ n B p I M X e r V L hp bad reads comp exhibit
  obtain ⟨τ,f,H,b,layout,apart,cost⟩ := liftPanel (center B I) p M X e r V L comp
    (fun c ↦ (reads c).1) exhibit
  let c := fun i ↦ (τ i).val
  let D := fun i ↦ fiber p (c i)
  choose g hg using fun i ↦ adapt B p I (c i) (e (τ i)) hp (reads (τ i))
  let T := panel (center B I) H (e ∘ τ) f
  let W := assembly B D f g T
  let U := assembly B D f g (shape b)
  have high : n ≤ Flag.nonregularity U := manyFlags B D f g b layout
    (fun i ↦ bad _ (τ i).property) (fun i ↦ ⟨(hg i).1,(hg i).2.1⟩)
  have low : Flag.nonregularity W ≤ Flag.nonregularity B := by
    unfold W T D
    rw [original B p I c (e ∘ τ) f g H hp layout hg apart]
    exact chopFlags _ _ _
  have close : distance W U ≤ distance (project (center B I) X) V :=
    (assemblyCost B D f g T (shape b)).trans cost
  have h₁ := Flag.lipschitz U W
  have h₂ := codimSum_le_twice_distance U W
  rw [distance_comm] at h₂
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Trimming the final line vertex from each of the exterior arms -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Outer

open Finset Function
open scoped Classical

variable {ι V : Type} {G : Ends ι V} {D Y : Set ι} {m : ℕ} {l : Fin m → V}

theorem off (line : Line G Dᶜ l) (safe : Disjoint (Set.range l) (border G D))
    (size : 2 ≤ m) : Disjoint (Set.range l) (touches G D) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ h
  refine Set.disjoint_left.mp safe ⟨i,rfl⟩ ⟨h,?_⟩
  by_cases step : i.val + 1 < m
  · exact (line.2 i ⟨_,step⟩ rfl).touches.1
  exact (line.2 ⟨i.val - 1,by omega⟩ i (by simp; omega)).touches.2

theorem routes [Fintype V] (line : Line G Dᶜ l) (safe : Disjoint (Set.range l) (border G D))
    (many : 2 ≤ Fintype.card ↥(doors G Y D))
    (esc : Escape G Dᶜ (border G Y) (doors G Y D) (Set.range l) ∅
      (Fintype.card ↥(doors G Y D))) :
    ∃ f J, Routes G Y D l f J := by
  have val : Set.range (Subtype.val : ↥(doors G Y D) → V) = doors G Y D :=
    Subtype.range_coe
  have away : Disjoint (doors G Y D) (border G Y) :=
    Set.disjoint_left.mpr fun _ h ↦ h.2
  obtain ⟨y,A,path,apart,_⟩ := arms G Dᶜ (border G Y) (Set.range l) ∅
    (Subtype.val : ↥(doors G Y D) → V) Subtype.val_injective (by simp)
    (by rwa [val]) (by rwa [val])
  have hitLine (i) : ∃ j, l j = y i := by
    change y i ∈ Set.range l
    simpa using (path i).2.2.1
  choose f eq using hitLine
  have inj : Injective f := by
    intro i j same
    by_contra ne
    have h : y i = y j := (eq i).symm.trans ((congrArg l same).trans (eq j))
    exact Set.disjoint_left.mp (apart i j ne) (path i).1.finish (h.symm ▸ (path j).1.finish)
  have long := many.trans (Fintype.card_le_of_injective f inj)
  rw [Fintype.card_fin] at long
  refine ⟨f,fun i ↦ A i \ {y i},line,off line safe long,inj,?_,?_⟩
  · intro i
    obtain ⟨arm,avoid,_,last⟩ := path i
    have ne : i.val ≠ y i := fun h ↦ Set.disjoint_left.mp safe ⟨_,eq i⟩ (h ▸ i.property.1)
    refine ⟨arm.short,⟨arm.start,ne⟩,?_,?_,?_⟩
    · rintro v ⟨hv,hit⟩
      have b : v ∈ border G D :=
        ⟨hit,arm.inside Set.Subset.rfl i.property.1.2 hv.1⟩
      let j : ↥(doors G Y D) := ⟨v,b,Set.disjoint_left.mp avoid hv.1⟩
      have same : i = j := by
        by_contra diff
        exact Set.disjoint_left.mp (apart i j diff) hv.1 (path j).1.start
      exact congrArg Subtype.val same.symm
    · exact Set.disjoint_left.mpr fun v hv hit ↦ hv.2 (last v hv.1 (.inl hit))
    rw [eq]
    exact arm.last ne
  exact fun i j ne ↦ (apart i j ne).mono Set.sdiff_subset Set.sdiff_subset

end GroupOptimization.DeltaModularIP.Shared.Mark.Outer

/-! # Selecting arms with a common boundary contact

Each piece has three distinct endpoints and at least two exits. Record
the remaining boundary vertex, if any, and select a common value. Arms
from different pieces can meet only there.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset
open scoped Classical

namespace HubSelection

variable {ι V : Type} {G : Ends ι V} {Y L : Set ι} {r : Fin 3 → ι}
    {a y : Fin 3 → V} {P : Fin 3 → Set V}

def contact {D : Set V} : Option ↥D → Set V
  | none => ∅
  | some u => {u.val}

theorem valid {D : Set V} (t : Option ↥D) : (contact t).Subsingleton ∧ contact t ⊆ D := by
  cases t with
  | none => exact ⟨Set.subsingleton_empty,Set.empty_subset _⟩
  | some u => exact ⟨Set.subsingleton_singleton,Set.singleton_subset_iff.mpr u.property⟩

theorem record [Fintype V] (pieces : Pieces G Y L r a y P) (two : 2 ≤ (exits G Y L).ncard) :
    ∃ t : Option ↥(border G Y), Set.range y = exits G Y L ∪ contact t := by
  let W := Set.range y \ exits G Y L
  have old : W ⊆ border G Y := by
    rintro _ ⟨⟨i,rfl⟩,off⟩
    exact (pieces.ends i).resolve_left off
  have small : W.Subsingleton := by
    have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.range y) (exits G Y L)
    rw [Set.inter_eq_right.mpr pieces.all,Set.ncard_range_of_injective pieces.inj,
      Nat.card_fin] at eq
    apply Set.ncard_le_one_iff_subsingleton.mp
    unfold W
    omega
  have repr : ∃ t : Option ↥(border G Y), W = contact t := by
    rcases W.eq_empty_or_nonempty with empty | ⟨u,hu⟩
    · exact ⟨none,empty⟩
    exact ⟨some ⟨u,old hu⟩,small.eq_singleton_of_mem hu⟩
  obtain ⟨t,eq⟩ := repr
  exact ⟨t,by rw [← eq]; exact (Set.union_sdiff_cancel pieces.all).symm⟩

end HubSelection

open HubSelection

theorem chooseHub :
    open Matrix Module Binary Function Block Wing in
    ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
      (s d : ℕ) (Y : Set ι) (F T : Finset C) (L : C → Set ι), 3 ≤ s →
      2 * (allowance s + s) ≤ Fintype.card C → Network G cog e a →
      Pool G e s d Y F L → Exits G s d Y T L → T ⊆ F →
      ∃ A ⊆ T, A.card = s ∧ ∃ W y P, Hub G e a Y A L W y P := by
  intro ι C V _ _ _ G cog e a s d Y F T L hs large net pool ex sub
  have choices (c : C) : ∃ (y : Fin 3 → V) (P : Fin 3 → Set V) (t : Option ↥(border G Y)),
      c ∈ T → Pieces G Y (L c) (e c) (a c) y P ∧
        Set.range y = exits G Y (L c) ∪ contact t := by
    by_cases hc : c ∈ T
    · obtain ⟨y,P,pieces⟩ := innerArms G cog e a s d Y F T L c hs large net pool ex sub hc
      have two : 2 ≤ (exits G Y (L c)).ncard := by rw [ex.count c hc]; have := pool.degree; omega
      obtain ⟨t,eq⟩ := record pieces two
      exact ⟨y,P,t,fun _ ↦ ⟨pieces,eq⟩⟩
    exact ⟨a c,fun _ ↦ ∅,none,fun h ↦ (hc h).elim⟩
  choose y P color ok using choices
  obtain ⟨t,_,many⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := T) (t := univ) (f := color) (n := s) (fun _ _ ↦ mem_univ _) univ_nonempty (by
      rw [card_univ,Fintype.card_option,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,mul_comm]
      exact ex.many)
  obtain ⟨A,chosen,size⟩ := exists_subset_card_eq many
  have inT : A ⊆ T := chosen.trans (filter_subset _ _)
  have arms (c) (hc : c ∈ A) := (ok c (inT hc)).1
  have ends (c) (hc : c ∈ A) : Set.range (y c) = exits G Y (L c) ∪ contact t := by
    rw [(ok c (inT hc)).2,(mem_filter.mp (chosen hc)).2]
  refine ⟨A,inT,size,contact t,y,P,(valid t).1,(valid t).2,arms,ends,?_⟩
  rintro c hc b hb i j ne v ⟨vi,vj⟩
  by_cases same : c = b
  · subst b
    have ij : i ≠ j := fun h ↦ ne (by rw [h])
    exact (Set.disjoint_left.mp ((arms c hc).disjoint i j ij) vi vj).elim
  have old := ex.apart c (inT hc) b (inT hb) same
    ⟨(arms c hc).inside i vi,(arms b hb).inside j vj⟩
  have mem : v ∈ Set.range (y c) := ⟨i,((arms c hc).stop i v vi (.inr old)).symm⟩
  rw [ends c hc] at mem
  exact mem.resolve_left fun h ↦ h.2 old

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Preserving the marked sums by a single sparse repair -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

theorem repair :
    ∀ {ι C : Type} [Fintype ι] (V : Submodule (ZMod 2) (ι → ZMod 2))
      (e : C → Fin 3 → ι) (M : Finset C) (a : ℕ),
      regularDistance V ≤ a → (∀ c ∈ M, SumLaw V (e c)) → Links V e M 0 →
      ∃ R, Regular R ∧ distance V R ≤ 4 * a ∧
        (∀ c ∈ M, SumLaw R (e c)) ∧ Links R e M (8 * a) := by
  intro ι C _ V e M a ha sums link
  obtain ⟨U,hU,ha⟩ := regularDistance_le_iff.mp ha
  let F := {f | SparseEquation 3 f ∧ V ≤ LinearMap.ker f}
  obtain ⟨S,_,hR,_,equations,h₁,h₂⟩ := sparseRepair V U 3 F hU fun _ hf ↦ hf
  have cov : Covers 3 V (pin U S) := fun f s h ↦ equations f ⟨s,h⟩
  have cost : distance V (pin U S) ≤ 4 * a := by
    rw [distance_eq_max_deficit] at ha ⊢
    omega
  refine ⟨pin U S,hR,cost,fun c hc ↦ cov.triangle (sums c hc),?_⟩
  intro T
  have := link T
  have := cutOrder_le_add_two_mul_distance V (pin U S) T
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark

end
