import GroupOptimization.DeltaModularIP.Shared.Clique.Spokes
import GroupOptimization.DeltaModularIP.Shared.Relations.GroupExposure

/-! # Restricting vertex potentials to repair all physical sections -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Binary Relations Module

theorem repair_of_enlarge : (
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    ∀ D : ℕ, 2 ≤ D → ∃ b : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M]
      (L : Submodule ℚ (E → ℚ)) (B : Relations.Rel E M) (q : Arc M → E),
      rho L ≤ D → Potentials (modTwo L) B q →
      ∀ X, Section (dual B) X → Clean X → (active X).ncard ≤ b) → Relations.Enlarge → Repair := by
  intro clean enlarge D hd
  obtain ⟨b,bound⟩ := clean D hd
  refine ⟨3*b,?_⟩
  intro E M _ _ L B q cap pot _
  let c := Sum.elim (0 : Bits E) (1 : Bits M)
  have dot (x : Bits (E ⊕ M)) : c ⬝ᵥ x = ∑ i, x (.inr i) := by
    simp [c,dotProduct,Fintype.sum_sum_type]
  have even : EvenMarks (dual B) := by
    intro x hx
    rw [← dot]
    exact mem_dual.mp hx _ pot.constant
  obtain ⟨s,r,maximal⟩ := Relations.maximum (dual B)
  obtain ⟨X,sec,hx,_,size⟩ := maximal.1
  have rb : r ≤ b := size ▸ bound L B q cap pot X sec hx
  obtain ⟨W,le,rank,gen⟩ := enlarge (dual B) s r even maximal
  -- Retain the constant potential by imposing one parity equation on W.
  let R := Parity.evenPart W
  have lower : dual B ≤ R :=
    fun x hx ↦ ⟨le hx,LinearMap.mem_ker.mpr (even x hx)⟩
  have upper : R ≤ W := inf_le_left
  refine ⟨dual R,?_,?_,?_,?_⟩
  · simpa using dual_antitone lower
  · have eq : finrank (ZMod 2) B + finrank (ZMod 2) (dual B) =
        finrank (ZMod 2) R + finrank (ZMod 2) (dual R) :=
      (finrank_add_finrank_dual B).trans (finrank_add_finrank_dual R).symm
    have h : finrank (ZMod 2) R ≤ finrank (ZMod 2) (dual B) + 3*r :=
      (Submodule.finrank_mono upper).trans rank
    change finrank (ZMod 2) B ≤ finrank (ZMod 2) (dual R) + 3*b
    omega
  · apply mem_dual.mpr
    intro x hx
    change x ⬝ᵥ c = 0
    rw [dotProduct_comm,dot]
    exact LinearMap.mem_ker.mp hx.2
  · rw [dual_dual]
    exact Parity.pairGen gen

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # The remaining enlargement problem for clique repair -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem restriction :
    Relations.FullEnlarge → Repair :=
  fun full ↦ repair_of_enlarge cleanBound (Relations.reduction full)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Repair of a clique restriction with arbitrary physical pins -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem repair : Repair := restriction Relations.fullEnlarge

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Singleton cells when the clique spans -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations

theorem toGraph :
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] [Nonempty M] (B : Relations.Rel E M),
      Determined B → Sum.elim (0 : Bits E) (1 : Bits M) ∈ B → PairGen (dual B) →
      Graphical (B.map (phys E M)) := toGraph_of_vertices allPairs freeVertices

theorem startWithBudget :
    open Block in
    ∀ D b, RepairAt D b → StartAt D b := by
  intro D b repairAt E _ U n q cap pos full
  have : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  obtain ⟨L,hl,rfl⟩ := cap
  obtain ⟨B,a,pot,top,det⟩ := completePotentials _ n q full
  obtain ⟨W,le,dim,const,pair⟩ := repairAt L B a hl pot top
  have d : distance B W ≤ b := by
    rw [distance_comm,distance_of_le le]
    omega
  have dw := (distance_map_le B W (phys E (Fin n))).trans d
  rw [pot.columns] at dw
  exact singletons _ _ _ b ((Submodule.map_mono le).trans_eq pot.columns) dw
    (toGraph W (fun x hx ↦ det x (le hx)) const pair)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # From cost improvement for a pinned complete list to the cover theorem -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E V M : Type} {U W : Space E} {B : Relations.Rel E M} {Q P : Set E}
    {n D b l : ℕ} {q : Edge n → E}

theorem edge_count (n : ℕ) : n ≤ Nat.card (Edge (n+1)) := by
  let a (i : Fin n) : Edge (n+1) := ⟨(0,i.succ),Fin.succ_pos i⟩
  have inj : Injective a := fun _ _ eq ↦ Fin.succ_injective _
    (congrArg (fun e : Edge (n+1) ↦ e.val.2) eq)
  exact (Nat.card_fin n).symm.trans_le (Nat.card_le_card_of_injective a inj)

theorem restore :
    Reconstruction → Covers := by
  intro step D hd
  obtain ⟨b,budget⟩ := repair D hd
  obtain ⟨l,N,hl,improve⟩ := step D b hd budget
  refine ⟨b,l,N,?_⟩
  intro n hn E _ L cap minor
  obtain ⟨q,P,spec⟩ := locate _ _ minor
  obtain ⟨C,M,i,j,t,A,W,f,le,cost,ker,cells,marked⟩ := undo D b l N hl
    (startWithBudget D b budget) improve (modTwo L) (n+1) q P (Nat.succ_pos _)
    (hn.trans (Nat.le_succ _)) ⟨L,cap,rfl⟩ spec
  refine ⟨C,M,i,j,t,A,W,f,Set.range q,le,cost,ker,cells,marked,?_⟩
  rw [Nat.card_coe_set_eq,Set.ncard_range_of_injective spec.1]
  exact edge_count n

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # A dual description of the allowed public potentials -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

variable [Fintype E] [Fintype M] {f : Bits E →ₗ[ZMod 2] Bits M}
    {tag : E → C} {p : M → M} {x : Bits E}

theorem on_pins (h : x ∈ center W P) {z : Bits E} (sub : support z ⊆ P) :
    z ⬝ᵥ x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hz : z i = 0
  · rw [hz,zero_mul]
  rw [(Wing.mem_center_iff.mp h).2 i (sub hz),mul_zero]

theorem readPins :
    ∀ {E M : Type} [Fintype E] [Fintype M] (A W : Space E) (P : Set E)
      (f : Bits E →ₗ[ZMod 2] Bits M), dual W = A ⊓ LinearMap.ker f →
      (∀ x ∈ center W P, ∃ y ∈ dual (pinTrace A P f), Reads A f x y) ∧
      (∀ y ∈ dual (pinTrace A P f), ∃ x ∈ center W P, Reads A f x y) := by
  intro E M _ _ A W P f duality
  constructor
  · intro x hx
    let g := dotProductBilin (ZMod 2) (ZMod 2) x
    have kill (z) (hz : z ∈ A) (zero : f z = 0) : g z = 0 := by
      have mem : z ∈ dual W := duality.ge ⟨hz,LinearMap.mem_ker.mpr zero⟩
      exact mem_dual.mp mem _ hx.1
    obtain ⟨y,hy⟩ := Scalar.potential kill
    have reads : Reads A f x y := fun z hz ↦ (dotProduct_comm z x).trans (hy z hz)
    refine ⟨y,mem_dual.mpr ?_,reads⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [← reads z hz.1]
    exact on_pins hx (Pair.mem_onSet.mp hz).2
  intro y hy
  let cut : Bits E →ₗ[ZMod 2] Bits E :=
    { toFun := fun v ↦ Pᶜ.indicator v
      map_add' := fun v w ↦ by ext i; by_cases hi : i ∈ P <;> simp [hi]
      map_smul' := fun a v ↦ by ext i; by_cases hi : i ∈ P <;> simp [hi] }
  let g := (dotProductBilin (ZMod 2) (ZMod 2) y).comp f
  have kill (v) (hv : v ∈ A) (zero : cut v = 0) : g v = 0 := by
    have sub : support v ⊆ P := by
      intro i hi
      by_contra out
      exact hi (by simpa [cut,out] using congrFun zero i)
    exact (dotProduct_comm y (f v)).trans
      (mem_dual.mp hy _ ⟨v,Pair.mem_onSet.mpr ⟨hv,sub⟩,rfl⟩)
  obtain ⟨x,hx⟩ := Scalar.potential kill
  have reads : Reads A f (cut x) y := by
    intro v hv
    rw [dotProduct_comm (f v) y,show y ⬝ᵥ f v = cut v ⬝ᵥ x from hx v hv]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ P <;> simp [cut,hi]
  refine ⟨cut x,Wing.mem_center_iff.mpr ⟨?_,fun i hi ↦ by simp [cut,hi]⟩,reads⟩
  rw [← dual_dual W,duality]
  apply mem_dual.mpr
  intro z hz
  rw [reads z hz.1,LinearMap.mem_ker.mp hz.2,zero_dotProduct]

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Actual edge readings in the quotient by the pin pairs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

variable [Fintype E] [Fintype M] {f : Bits E →ₗ[ZMod 2] Bits M}
    {tag : E → C} {p : M → M} {x : Bits E}

omit [Fintype E] in
theorem Classes.evaluate (cls : Classes A P tag f p)
    (y : Bits M) (hy : y ∈ dual (pinTrace A P f)) :
    ∃ σ : Bits M, ∀ z, z ⬝ᵥ y = collapse p z ⬝ᵥ σ := by
  let g := dotProductBilin (ZMod 2) (ZMod 2) y
  have kill (z : Bits M) (_ : z ∈ (⊤ : Space M)) (h : collapse p z = 0) : g z = 0 :=
    (dotProduct_comm y z).trans (mem_dual.mp hy _ (cls.ker.le (LinearMap.mem_ker.mpr h)))
  obtain ⟨σ,ok⟩ := Scalar.potential kill
  exact ⟨σ,fun z ↦ (dotProduct_comm _ _).trans (ok z Submodule.mem_top)⟩

omit [Fintype E] in
theorem Classes.lift (cls : Classes A P tag f p) (σ : Bits M) :
    ∃ y ∈ dual (pinTrace A P f), ∀ z, z ⬝ᵥ y = collapse p z ⬝ᵥ σ := by
  let g := (dotProductBilin (ZMod 2) (ZMod 2) σ).comp (collapse p)
  have kill (z : Bits M) (_ : z ∈ (⊤ : Space M)) (h : (LinearMap.id : Bits M →ₗ[ZMod 2] Bits M) z = (0 : Bits M)) :
      g z = 0 := by rw [show z = 0 from h,map_zero]
  obtain ⟨y,ok⟩ := Scalar.potential kill
  have val (z) : z ⬝ᵥ y = collapse p z ⬝ᵥ σ :=
    (ok z Submodule.mem_top).symm.trans (dotProduct_comm _ _)
  refine ⟨y,mem_dual.mpr ?_,val⟩
  intro z hz
  rw [val z,LinearMap.mem_ker.mp (cls.ker.ge hz),zero_dotProduct]

omit [Fintype M] in
theorem LocalWord.dot {w : Bits E} {e : E} (word : LocalWord A P tag e w)
    (hx : x ∈ center W P) : w ⬝ᵥ x = x e := by
  rw [dotProduct,Finset.sum_eq_single e]
  · rw [word.2.1,one_mul]
  · intro i _ ne
    by_cases eq : w i = 0
    · rw [eq,zero_mul]
    have mem : i ∈ P := (word.2.2 eq).1.resolve_left ne
    rw [(Wing.mem_center_iff.mp hx).2 _ mem,mul_zero]
  simp

theorem classGraph :
    ∀ {E M C : Type} [Fintype E] [Fintype M] (A W : Space E) (P : Set E)
      (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M) (p : M → M)
      (n : ℕ) (q : Edge n → E) (w : Edge n → Bits E) (a b : Edge n → M),
      dual W = A ⊓ LinearMap.ker f → Classes A P tag f p → Specified W q P →
      (∀ e, LocalWord A P tag (q e) (w e) ∧ a e ≠ b e ∧ f (w e) = pair (a e) (b e)) →
      LinearMap.range (cuts (p ∘ a) (p ∘ b)) = gradient n := by
  intro E M C _ _ A W P tag f p n q w a b duality cls spec words
  have eq (x : Bits E) (hx : x ∈ center W P) (y : Bits M) (h : Reads A f x y)
      (σ : Bits M) (val : ∀ z, z ⬝ᵥ y = collapse p z ⬝ᵥ σ) :
      Replication.read (ZMod 2) q x = cuts (p ∘ a) (p ∘ b) σ := by
    funext e
    obtain ⟨loc,_,fw⟩ := words e
    rw [Replication.read_apply,← loc.dot hx,h _ loc.1,val,fw,collapse_pair,ScalarChoices.pair_dot]
    rfl
  obtain ⟨find,lift⟩ := readPins A W P f duality
  rw [← spec.2.2]
  apply le_antisymm
  · rintro _ ⟨σ,rfl⟩
    obtain ⟨y,hy,val⟩ := cls.lift σ
    obtain ⟨x,hx,h⟩ := lift y hy
    exact ⟨x,hx,eq x hx y h σ val⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,h⟩ := find x hx
  obtain ⟨σ,val⟩ := cls.evaluate y hy
  exact ⟨σ,(eq x hx y h σ val).symm⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Independent pins impose no restriction on the two potentials -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Block Binary Matrix Function
open scoped Classical

theorem tracePins :
    open Finset Module Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k : ℕ} (U A : Space E) (J : Set E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k)),
      dual U = A ⊓ LinearMap.ker f ⊓ LinearMap.ker g →
      (∀ x ∈ A, support x ⊆ J → x = 0) →
      (∀ x ∈ center U J, ∃ p u, Traced A f g x p u) ∧
      (∀ p u, ∃ x ∈ center U J, Traced A f g x p u) := by
  intro E M _ _ k U A J f g duality indep
  let h : Bits E →ₗ[ZMod 2] Bits (M ⊕ Fin k) :=
    { toFun := fun x ↦ Sum.elim (f x) (g x)
      map_add' := fun x y ↦ by funext i; cases i <;> simp
      map_smul' := fun a x ↦ by funext i; cases i <;> simp }
  have joint : dual U = A ⊓ LinearMap.ker h := by
    rw [duality]
    ext z
    simp only [Submodule.mem_inf,LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨hz,hf⟩,hg⟩
      exact ⟨hz,by funext i; cases i <;> simp [h,hf,hg]⟩
    · rintro ⟨hz,zero⟩
      exact ⟨⟨hz,funext fun i ↦ congrFun zero (.inl i)⟩,
        funext fun i ↦ congrFun zero (.inr i)⟩
  obtain ⟨read,realize⟩ := readPins A U J h joint
  constructor
  · intro x hx
    obtain ⟨y,_,eq⟩ := read x hx
    refine ⟨y ∘ Sum.inl,y ∘ Sum.inr,?_⟩
    intro z hz
    rw [eq z hz,dotProduct,Fintype.sum_sum_type]
    rfl
  intro p u
  have allowed : Sum.elim p u ∈ dual (pinTrace A J h) := by
    apply mem_dual.mpr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨mem,sub⟩ := Pair.mem_onSet.mp hz
    rw [indep z mem sub,map_zero,zero_dotProduct]
  obtain ⟨x,hx,eq⟩ := realize _ allowed
  refine ⟨x,hx,?_⟩
  intro z hz
  rw [eq z hz,dotProduct,Fintype.sum_sum_type]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Simultaneous pins for a family of private link readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Block Binary Matrix Function
open scoped Classical

variable {E M C : Type} {k : ℕ} {A : Space E} {tag : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {r : C → M} {h : C → Reading M k} {J : C → Set E} {slot : C → M → E}

private theorem independent_pins (split : Independent A tag)
    (rel : ∀ i, Released (privateSpace A tag i) (tag ⁻¹' {i}) f g (r i) (h i) (J i) (slot i))
    (x : Bits E) (hx : x ∈ A) (sub : support x ⊆ {e | e ∈ J (tag e)}) : x = 0 := by
  funext e
  let S := tag ⁻¹' {tag e}
  have mem : S.indicator x ∈ privateSpace A tag (tag e) :=
    Wing.mem_center_iff.mpr ⟨split {tag e} x hx,fun _ hi ↦ Set.indicator_of_notMem hi x⟩
  have small : support (S.indicator x) ⊆ J (tag e) := by
    intro v hv
    have inside : v ∈ S := by
      by_contra out
      exact hv (Set.indicator_of_notMem out x)
    have nz : x v ≠ 0 := fun zero ↦ hv ((Set.indicator_of_mem inside x).trans zero)
    have eq : tag v = tag e := inside
    exact eq ▸ (show v ∈ J (tag v) from sub nz)
  have zero := (rel (tag e)).indep _ mem small
  exact (Set.indicator_of_mem (show e ∈ S from rfl) x).symm.trans (congrFun zero e)

private theorem slot_word
    (rel : ∀ i, Released (privateSpace A tag i) (tag ⁻¹' {i}) f g (r i) (h i) (J i) (slot i))
    (z : Wire (boundary A tag f) r) :
    ∃ w, LocalWord A {e | e ∈ J (tag e)} tag (slot z.val.1 z.target) w ∧
      f w = pair z.source z.target ∧ g w = Wire.gain h z := by
  obtain ⟨inSlot,_,w,hw,sub,one,fw,gw⟩ :=
    (rel z.val.1).link z.target z.property.1 z.property.2
  refine ⟨w,⟨hw.1,one,?_⟩,fw,gw⟩
  intro e he
  rcases sub he with eq|mem
  · subst e
    exact ⟨.inl rfl,rfl⟩
  have cell : tag e = z.val.1 := (rel z.val.1).inside mem
  have same : tag (slot z.val.1 z.target) = z.val.1 := inSlot
  exact ⟨.inr (show e ∈ J (tag e) by rwa [cell]),cell.trans same.symm⟩

theorem wireMinor :
    open Finset Module Cap Saturation in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] {k : ℕ}
      (A U : Space E) (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (r : C → M) (h : C → Reading M k),
      dual U = A ⊓ LinearMap.ker f ⊓ LinearMap.ker g → Independent A tag →
      (∀ i, ∃ J slot, Released (privateSpace A tag i) (tag ⁻¹' {i}) f g (r i) (h i) J slot) →
      ∃ J, GraphList (center U J) (Wire.source (T := boundary A tag f) (r := r))
        Wire.target (Wire.gain h) := by
  intro E M C _ _ _ k A U tag f g r h duality split release
  choose J slot rel using release
  let P := {e | e ∈ J (tag e)}
  obtain ⟨read,realize⟩ := tracePins U A P f g duality (independent_pins split rel)
  let q (z : Wire (boundary A tag f) r) := slot z.val.1 z.target
  have value (x) (hx : x ∈ center U P) (p u) (tr : Traced A f g x p u)
      (z : Wire (boundary A tag f) r) :
      x (q z) = p z.source + p z.target + Wire.gain h z ⬝ᵥ u := by
    obtain ⟨w,loc,fw,gw⟩ := slot_word rel z
    exact (loc.dot hx).symm.trans ((tr w loc.1).trans (by rw [fw,gw,ScalarChoices.pair_dot]))
  refine ⟨P,q,?_,?_⟩
  · intro x hx
    obtain ⟨p,u,tr⟩ := read x hx
    exact ⟨p,u,value x hx p u tr⟩
  intro p u
  obtain ⟨x,hx,tr⟩ := realize p u
  exact ⟨x,hx,value x hx p u tr⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Three exact lists of wires agreeing with all prescribed bits -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Binary

theorem wireTriple_of_minor (h : (
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] {k : ℕ}
      (A U : Space E) (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (r : C → M) (h : C → Reading M k),
      dual U = A ⊓ LinearMap.ker f ⊓ LinearMap.ker g → Independent A tag →
      (∀ i, ∃ J slot, Released (privateSpace A tag i) (tag ⁻¹' {i}) f g (r i) (h i) J slot) →
      ∃ J, GraphList (center U J) (Wire.source (T := boundary A tag f) (r := r))
        Wire.target (Wire.gain h))) :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] {k l : ℕ} (U A W : Space E)
      (Q : Set E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (β : Fin k)
      (a : E → Bits M →ₗ[ZMod 2] ZMod 2) (r : E → M),
      SplitDisplay U Q l tag A W f g →
      (∀ i, (boundary A tag f i).Nonempty → r i ∈ boundary A tag f i) →
      (∀ i, LiftsBit (privateSpace A tag i) f g β (a i)) →
      ∃ (J : Fin 3 → Set E) (h : Fin 3 → E → Reading M k),
        (∀ t, GraphList (center U (J t)) (Wire.source (T := boundary A tag f) (r := r))
          Wire.target (Wire.gain (h t))) ∧
        ∀ i, ∀ y ∈ (privateSpace A tag i).map f, ∑ t, h t i y β = a i y := by
  intro E M _ _ _ k l U A W Q tag f g β a r disp roots lifts
  choose q spec using fun i ↦
    WireTriple.local_release disp i (r i) (roots i) β (a i) (lifts i)
  have eq : dual U = A ⊓ LinearMap.ker f ⊓ LinearMap.ker g := by
    rw [disp.extra,disp.visible]
  choose J lists using fun t ↦
    h A U tag f g r (fun i ↦ q i t) eq disp.cells.1 (fun i ↦ (spec i).1 t)
  exact ⟨J,fun t i ↦ q i t,lists,fun i ↦ (spec i).2⟩

theorem wireTriple :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] {k l : ℕ} (U A W : Space E)
      (Q : Set E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (β : Fin k)
      (a : E → Bits M →ₗ[ZMod 2] ZMod 2) (r : E → M),
      SplitDisplay U Q l tag A W f g →
      (∀ i, (boundary A tag f i).Nonempty → r i ∈ boundary A tag f i) →
      (∀ i, LiftsBit (privateSpace A tag i) f g β (a i)) →
      ∃ (J : Fin 3 → Set E) (h : Fin 3 → E → Reading M k),
        (∀ t, GraphList (center U (J t)) (Wire.source (T := boundary A tag f) (r := r))
          Wire.target (Wire.gain (h t))) ∧
        ∀ i, ∀ y ∈ (privateSpace A tag i).map f, ∑ t, h t i y β = a i y := wireTriple_of_minor wireMinor

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Three wire lists realizing the chosen arm bits -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function

namespace ArmLists

variable {E M : Type} [Fintype E] [Fintype M] {k l : ℕ}
    {U A W : Space E} {Q : Set E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {σ w : E → Bits M} {F : E → Set M}

omit [Fintype E] in
/-- Every pair of distinct contacts realizes the sum of the two selected arm bits. -/
theorem carries (sys : ScalarSystem A tag f g β σ F)
    (choice : Allowed (boundary A tag f) (offer σ F) w)
    {i : E} {u v : M} (hu : u ∈ boundary A tag f i) (hv : v ∈ boundary A tag f i)
    (ne : u ≠ v) :
    Carries (privateSpace A tag i) f ((LinearMap.proj β).comp g) u v (w i u + w i v) := by
  apply (sys.exactBits i u hu v hv ne _).mpr
  rcases choice i u hu with eq | hit
  · rcases choice i v hv with eq' | hit
    · exact .inl (by rw [eq,eq'])
    exact .inr (.inr hit)
  exact .inr (.inl hit)

theorem lift (disp : SplitDisplay U Q l tag A W f g) (sys : ScalarSystem A tag f g β σ F)
    (choice : Allowed (boundary A tag f) (offer σ F) w) (i : E) :
    LiftsBit (privateSpace A tag i) f g β (dotProductBilin (ZMod 2) (ZMod 2) (w i)) := by
  rintro _ ⟨x,hx,rfl⟩ nz
  obtain ⟨v,hv⟩ := Function.ne_iff.mp nz
  have active : (boundary A tag f i).Nonempty := ⟨v,_,⟨x,hx,rfl⟩,hv⟩
  obtain ⟨comp,small,even⟩ := disp.local_data i (boundary_fiber active)
  obtain ⟨u,hu,j,hj,ne,eq⟩ := (contactPairs A _ comp f even small).2.1 x hx nz
  obtain ⟨z,elem,read,val⟩ := carries sys choice hu hj ne
  rw [eq]
  exact ⟨z,elem,read,val.trans ((ScalarChoices.pair_dot u j (w i)).symm.trans
    (dotProduct_comm _ _))⟩

end ArmLists

theorem armLists :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Signed in
    ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] {k l : ℕ}
      (U A W : Space E) (Q : Set E) (tag : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
      (β : Fin k) (σ : E → Bits M) (F : E → Set M) (w : E → Bits M) (r : E → M),
      SplitDisplay U Q l tag A W f g → ScalarSystem A tag f g β σ F →
      Allowed (boundary A tag f) (offer σ F) w → RootChoice (boundary A tag f) r →
      ∃ (J : Fin 3 → Set E) (h : Fin 3 → Wire (boundary A tag f) r → Bits (Fin k)),
        (∀ t, GraphList (center U (J t)) Wire.source Wire.target (h t)) ∧
        ∀ e, ∑ t, h t e β = Wire.bit w e := by
  intro E M _ _ _ k l U A W Q tag f g β σ F w r disp sys choice roots
  obtain ⟨J,h,lists,eq⟩ := wireTriple U A W Q tag f g β _ r disp roots
    (ArmLists.lift disp sys choice)
  refine ⟨J,fun t ↦ Wire.gain (h t),lists,?_⟩
  intro e
  have hu := roots e.val.1 ⟨_,e.property.1⟩
  obtain ⟨x,hx,read,_⟩ := ArmLists.carries sys choice hu e.property.1 e.property.2.symm
  exact (eq e.val.1 (pair e.source e.target) ⟨x,hx.1,read⟩).trans
    ((dotProduct_comm (w e.val.1) _).trans (ScalarChoices.pair_dot e.source e.target _))

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Each specified clique vertex has its own identification class -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

theorem orient_pair {a b x y : M} (ne : x ≠ y) (eq : pair a b = pair x y) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have mem := ScalarChoices.ends ne eq.symm
  rcases mem with ⟨(ha|hb),(hc|hd)⟩
  · exact (ne (ha.trans hc.symm)).elim
  · exact .inl ⟨ha.symm,Eq.symm hd⟩
  · exact .inr ⟨hc.symm,Eq.symm hb⟩
  exact (ne ((show x = b from hb).trans (Eq.symm hd))).elim

theorem representatives {p : M → M} {a b : Edge n → M} {s : Fin n → M}
    (hn : 5 ≤ n) (inj : Injective s)
    (eq : ∀ e, pair (p (a e)) (p (b e)) = pair (s e.val.1) (s e.val.2)) :
    ∃ r : Fin n → M, p ∘ r = s := by
  have all (e : Edge n) : s e.val.1 ∈ Set.range p ∧ s e.val.2 ∈ Set.range p := by
    rcases orient_pair (inj.ne e.property.ne) (eq e) with ⟨u,v⟩|⟨u,v⟩
    · exact ⟨⟨_,u⟩,⟨_,v⟩⟩
    exact ⟨⟨_,v⟩,⟨_,u⟩⟩
  have vertex (i : Fin n) : ∃ r, p r = s i := by
    by_cases h : i.val = 0
    · exact (all ⟨(i,⟨1,by omega⟩),show i.val < 1 by omega⟩).1
    exact (all ⟨(⟨0,by omega⟩,i),show 0 < i.val by omega⟩).2
  choose r good using vertex
  exact ⟨r,funext good⟩

theorem pinModel_of_edges (identify : (
    ∀ {M : Type} [Fintype M] (n : ℕ) (a b : Edge n → M), 5 ≤ n →
      LinearMap.range (cuts a b) = gradient n →
      ∃ r : Fin n → M, Injective r ∧ ∀ e, pair (a e) (b e) = pair (r e.val.1) (r e.val.2))) (words : (
    ∀ {E M C : Type} [Fintype E] [Fintype M] (W A : Space E) (P : Set E)
      (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M) (n : ℕ) (q : Edge n → E),
      3 ≤ n → dual W = A ⊓ LinearMap.ker f → Pair.Cells A tag f →
      Specified W q P → Injective (tag ∘ q) →
      ∃ (w : Edge n → Bits E) (a b : Edge n → M), ∀ e,
        LocalWord A P tag (q e) (w e) ∧ a e ≠ b e ∧ f (w e) = pair (a e) (b e))) (pins : (
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (A : Space E) (P : Set E)
      (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      Pair.Cells A tag f → ∃ p, Classes A P tag f p)) :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (A W : Space E) (P : Set E)
      (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M) (n : ℕ) (q : Edge n → E),
      5 ≤ n → dual W = A ⊓ LinearMap.ker f → Pair.Cells A tag f → Specified W q P →
      Injective (tag ∘ q) → ∃ p r, ClassModel A P tag f q p r := by
  intro E M C _ _ _ A W P t f n q hn duality cells spec distinct
  obtain ⟨p,cls⟩ := pins A P t f cells
  obtain ⟨w,a,b,val⟩ := words W A P t f n q (by omega) duality cells spec distinct
  have rangeEq := classGraph A W P t f p n q w a b duality cls spec val
  obtain ⟨s,inj,eq⟩ := identify n _ _ hn rangeEq
  obtain ⟨r,rfl⟩ := representatives (p := p) (a := a) (b := b) hn inj eq
  refine ⟨p,r,cls,inj,distinct,?_⟩
  intro e
  obtain ⟨loc,_,read⟩ := val e
  rcases orient_pair (inj.ne e.property.ne) (eq e) with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨_,_,_,loc,read,u,v⟩
  exact ⟨_,b e,a e,loc,read.trans (add_comm ..),v,u⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Reading the interior links after folding and pinning -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Block Binary Matrix Function
open scoped Classical

theorem foldList :
    open Finset Module Cap Saturation in
    open Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k : ℕ}
      (U A : Space E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R O : Set M) (r : E → M)
      (h : E → M → Bits (Fin k)),
      dual U = A ⊓ LinearMap.ker f ⊓ LinearMap.ker g → Independent A tag →
      SeparateEnds (boundary A tag f) R O →
      (∀ i, ∃ J slot, Slots (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g
        (inners (boundary A tag f) R i) (r i) (h i) J slot) →
      ∃ J, GraphList (center U J)
        (Wire.source (T := inners (boundary A tag f) R) (r := r))
        Wire.target (fun z ↦ h z.val.1 z.target) := by
  intro E M _ _ k U A tag f g R O r h duality split sep release
  choose J slot rel using release
  let P := {e | e ∈ J (tag e)}
  let T := inners (boundary A tag f) R
  let q (z : Wire T r) := slot z.val.1 z.target
  have duality' : dual U = fold A f O ⊓ LinearMap.ker f ⊓ LinearMap.ker g := by
    rwa [FoldList.kernels]
  obtain ⟨read,realize⟩ := tracePins U (fold A f O) P f g duality'
    (FoldList.independent split sep rel)
  have value (x) (hx : x ∈ center U P) (p u) (tr : Traced (fold A f O) f g x p u)
      (z : Wire T r) :
      x (q z) = p z.source + p z.target + h z.val.1 z.target ⬝ᵥ u := by
    obtain ⟨here,_,w,hw,sub,one,fw,gw⟩ :=
      (rel z.val.1).link z.target z.property.1 z.property.2
    have loc : LocalWord (fold A f O) P tag (q z) w := by
      refine ⟨hw.1,one,?_⟩
      intro e he
      rcases sub he with eq|mem
      · subst e
        exact ⟨.inl rfl,rfl⟩
      have cell : tag e = z.val.1 := (rel z.val.1).inside mem
      have same : tag (q z) = z.val.1 := here
      exact ⟨.inr (show e ∈ J (tag e) by rwa [cell]),cell.trans same.symm⟩
    exact (loc.dot hx).symm.trans ((tr w loc.1).trans (by rw [fw,gw,ScalarChoices.pair_dot]; rfl))
  refine ⟨P,q,?_,?_⟩
  · intro x hx
    obtain ⟨p,u,tr⟩ := read x hx
    exact ⟨p,u,value x hx p u tr⟩
  intro p u
  obtain ⟨x,hx,tr⟩ := realize p u
  exact ⟨x,hx,value x hx p u tr⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Cut order under retaining a clique and enlarging a cell kernel -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Binary Block Replication
open scoped Classical

theorem minorOrder :
    open Finset Matrix Module Function Cap Saturation in
    open Relations in
    ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E) (P : Set E),
      Specified U q P → ∀ S, cutOrder (gradient n) (q ⁻¹' S) ≤ cutOrder U S := by
  rintro E _ U n q P ⟨inj,disj,eq⟩ S
  let f : Edge n → ↥(Pᶜ : Set E) := fun j ↦
    ⟨q j, Set.disjoint_left.mp disj (Set.mem_range_self j)⟩
  have hf : Function.Injective f := fun _ _ h ↦ inj (congrArg Subtype.val h)
  let e := Equiv.ofInjective f hf
  let X : Set ↥(Pᶜ : Set E) := Subtype.val ⁻¹' S
  have he : copies (project (sectionSpace U Pᶜ) (Set.range f)) e = gradient n := by
    rw [← eq, copies, project, sectionSpace, project, compl_compl, copies, center,
      ← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  rw [← he]
  exact (cutOrder_equiv e _ (Subtype.val ⁻¹' X)).le.trans
    ((cutOrder_project_le _ (Set.range f) X).trans (cutOrder_section_le U Pᶜ S))

theorem cellOrder :
    open Finset Matrix Module Function Cap Saturation in
    open Relations in
    ∀ {E C V : Type} [Fintype E] [Fintype V] (U W A : Space E)
      (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits V) (b : ℕ), W ≤ U → distance U W ≤ b →
      dual W = A ⊓ LinearMap.ker f → Pair.Cells A tag f →
      ∀ c, cutOrder U (tag ⁻¹' {c}) ≤ b+2 := by
  intro E C V _ _ U W A tag f b sub dist eq cells c
  let S := tag ⁻¹' {c}
  have hw : cutOrder W S ≤ 2 := by
    rw [← cutOrder_dual, eq]
    exact cells.cutOrder_le c
  have hp := (distance_project_le U W S).trans dist
  rw [distance_comm, distance_of_le (project_mono sub S)] at hp
  have hs := Submodule.finrank_mono (sectionSpace_mono sub S)
  have hu := cutOrder_add_finrank_sectionSpace U S
  have hw' := cutOrder_add_finrank_sectionSpace W S
  change cutOrder U S ≤ b + 2
  omega

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # A uniform cell limit independent of the order of the clique -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations

theorem limitEdges :
    open Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E) (P : Set E),
      Specified U q P → ∀ S b, cutOrder U S ≤ b+2 → b+2 < edgeRank (q ⁻¹' S)ᶜ →
        (Set.range q ∩ S).ncard ≤ limit b := by
  intro E _ U n q P spec S b order other
  have minor := (minorOrder U n q P spec S).trans order
  have rank := cutOrder_add_finrank (gradient n) (q ⁻¹' S)
  change _ + _ = edgeRank (q ⁻¹' S) + edgeRank (q ⁻¹' S)ᶜ at rank
  have le : edgeRank (q ⁻¹' S) ≤ b+2 := by
    rcases eitherSpans n (q ⁻¹' S) with left|right <;> omega
  have eq : Set.range q ∩ S = q '' (q ⁻¹' S) := by
    ext e
    constructor
    · rintro ⟨⟨a,rfl⟩,h⟩
      exact ⟨a,h,rfl⟩
    rintro ⟨a,h,rfl⟩
    exact ⟨⟨a,rfl⟩,h⟩
  rw [eq,Set.ncard_image_of_injective _ spec.1]
  exact (countEdges n _).trans (Nat.pow_le_pow_right (by decide) le)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Controlling the number of marked positions in a refinement -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations

theorem parentLimit :
    open Block in
    Triangle → ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E)
      (P : Set E) (b : ℕ), Specified U q P → Parents U q b →
        Display U (Set.range q) b (limit b) := by
  intro refineCells E _ U n q P b spec parents
  obtain ⟨C,M,ic,im,tag,A,W,f,le,cost,ker,four,ind,map,other⟩ := parents
  obtain ⟨J,V,ij,iv,t,B,h,refine',eq,cells⟩ := refineCells tag A f four ind map
  have exact' := ker.trans eq
  refine ⟨J,V,ij,iv,t,B,W,h,le,cost,exact',cells,?_⟩
  intro j
  rw [Nat.card_coe_set_eq]
  rcases (t ⁻¹' {j}).eq_empty_or_nonempty with empty | ⟨a,ha⟩
  · rw [empty,Set.inter_empty,Set.ncard_empty]
    exact Nat.zero_le _
  have sub : (q ⁻¹' (tag ⁻¹' {tag a}))ᶜ ⊆ (q ⁻¹' (t ⁻¹' {j}))ᶜ := by
    intro i hi h
    exact hi (refine' _ _ ((show t (q i) = j from h).trans (show t a = j from ha).symm))
  exact limitEdges U n q P spec _ b (cellOrder U W B t h b le cost exact' cells j)
    ((other _).trans_le (Mark.Linking.mono (gradient n) sub))

theorem parentRoute :
    open Block in
    Triangle → Recover → Covers := by
  intro triangle recover
  apply restore
  intro D b hd budget
  obtain ⟨N,step⟩ := recover D b hd budget
  refine ⟨limit b,N,Nat.one_le_iff_ne_zero.mpr (by unfold limit; positivity),?_⟩
  intro E _ U n q P large cap spec disp
  exact parentLimit triangle U n q P b spec (step U n q P large cap spec disp)

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # A rainbow subclique for a coloring with bounded fibers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Function
open scoped Classical

namespace Coloring

variable {n s l : ℕ} {C : Type}

def internal (S : Set (Fin n)) := {e : Edge n | e.val.1 ∈ S ∧ e.val.2 ∈ S}

def ends (e : Edge n) : Finset (Fin n) := {e.val.1,e.val.2}

/-- A forbidden vertex is an endpoint of an edge of the same color as
some edge internal to the remaining vertices. -/
def forbidden (tag : Edge n → C) (S : Set (Fin n)) : Set (Fin n) :=
  (internal S).toFinset.biUnion fun e ↦ (tag ⁻¹' {tag e}).toFinset.biUnion ends

theorem count (tag : Edge n → C) (few : ∀ c, (tag ⁻¹' {c}).ncard ≤ l)
    (S : Set (Fin n)) (size : S.ncard ≤ s) : (forbidden tag S).ncard ≤ s*s*(l*2) := by
  have pairs : (internal S).ncard ≤ s*s := by
    have sub : Subtype.val '' internal S ⊆ S ×ˢ S := by
      rintro _ ⟨e,h,rfl⟩
      exact h
    have le := Set.ncard_le_ncard sub
    rw [Subtype.val_injective.injOn.ncard_image,Set.ncard_prod] at le
    exact le.trans (Nat.mul_le_mul size size)
  have cost (e : Edge n) (_ : e ∈ (internal S).toFinset) :
      ((tag ⁻¹' {tag e}).toFinset.biUnion ends).card ≤ l*2 := by
    refine (card_biUnion_le_card_mul _ _ 2 ?_).trans (Nat.mul_le_mul_right 2 ?_)
    · intro d _
      exact (card_insert_le _ _).trans (by simp)
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact few _
  rw [forbidden,Set.ncard_coe_finset]
  refine (card_biUnion_le_card_mul _ _ _ cost).trans (Nat.mul_le_mul_right _ ?_)
  rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  exact pairs

theorem unique (tag : Edge n → C) {Q : Set (Fin n)}
    (ok : ∀ x ∈ Q, x ∉ forbidden tag (Q \ {x}))
    (e d : Edge n) (he : e ∈ internal Q) (hd : d ∈ internal Q)
    (same : tag e = tag d) : e = d := by
  have hit (x : Fin n) (hx : x ∈ Q) (endpt : x ∈ ends e) :
      d.val.1 = x ∨ d.val.2 = x := by
    by_contra! ne
    have inside : d ∈ internal (Q \ {x}) := ⟨⟨hd.1,ne.1⟩,hd.2,ne.2⟩
    apply ok x hx
    exact mem_biUnion.mpr ⟨d,Set.mem_toFinset.mpr inside,
      mem_biUnion.mpr ⟨e,Set.mem_toFinset.mpr same,endpt⟩⟩
  have first := hit _ he.1 (by simp [ends])
  have second := hit _ he.2 (by simp [ends])
  have ed := e.property
  have dd := d.property
  exact Subtype.ext (Prod.ext (by omega) (by omega))

end Coloring

theorem rainbow :
    open Matrix Module Binary Cap Saturation in
    open Relations Block in
    ∀ s l : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {C : Type} (tag : Edge n → C),
      (∀ c, (tag ⁻¹' {c}).ncard ≤ l) → ∃ a : Fin s ↪o Fin n, Injective (tag ∘ onEdges a) := by
  intro s l
  let d := s*s*(l*2)
  refine ⟨s*(s+d)+1,?_⟩
  intro n size C tag few
  have many : s*(s+d) < (Set.univ : Set (Fin n)).ncard := by
    rw [Set.ncard_univ,Nat.card_fin]
    exact size
  obtain ⟨Q,_,count,ok⟩ := Grid.avoidChoice Set.univ (Coloring.forbidden tag) s d
    (fun S _ le ↦ Coloring.count tag few S le) many
  have num : Q.toFinset.card = s := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,count]
  let a := Q.toFinset.orderEmbOfFin num
  have inside (i : Fin s) : a i ∈ Q := Set.mem_toFinset.mp (Q.toFinset.orderEmbOfFin_mem num i)
  have edge (e : Edge s) : onEdges a e ∈ Coloring.internal Q := ⟨inside _,inside _⟩
  refine ⟨a,?_⟩
  intro e f same
  have eq := Coloring.unique tag ok _ _ (edge e) (edge f) same
  exact Subtype.ext (Prod.ext
    (a.injective (congrArg (fun d ↦ d.val.1) eq))
    (a.injective (congrArg (fun d ↦ d.val.2) eq)))

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Forests as independent coordinates of a cut space -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Block Binary Mark Module
open scoped Classical

theorem findForest :
    open Finset Matrix Function Cap Saturation in
    ∀ {I M : Type} [Fintype I] [Fintype M] (a b : I → M) (J : Set I), ∃ F, Forest a b J F := by
  intro I M _ _ a b J
  let V := LinearMap.range (cuts a b)
  obtain ⟨F,sub,span,free⟩ := Grid.Maximum.basis V ∅ J
  simp only [Set.empty_union,Grid.rank_empty,zero_add] at span free
  refine ⟨F,sub,?_,?_⟩
  · have full : project V F = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact free
    intro d
    obtain ⟨_,⟨p,rfl⟩,eq⟩ := mem_project.mp
      (show restrictCoords (ZMod 2) F d ∈ project V F from full.ge Submodule.mem_top)
    exact ⟨p,fun e he ↦ (congrFun eq ⟨e,he⟩).symm⟩
  intro p agree e he
  have mem : e ∈ Grid.hull V F :=
    le_antisymm ((Linking.mono V (Set.insert_subset he sub)).trans_eq span.symm)
      (Linking.mono V (Set.subset_insert _ _))
  have pin : cuts a b p ∈ center V F := by
    refine Wing.mem_center_iff.mpr ⟨⟨p,rfl⟩,?_⟩
    intro i hi
    change p (a i) + p (b i) = 0
    rw [agree i hi,CharTwo.add_self_eq_zero]
  have zero : p (a e) + p (b e) = 0 := (Grid.mem_hull V F e).mp mem _ pin
  exact add_right_cancel (zero.trans (CharTwo.add_self_eq_zero _).symm)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Switching gains and contracting zero-gain forests -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Block Matrix
open scoped Classical

variable {E M I : Type} {U : Space E} {k n : ℕ} {a b : I → M}
    {C : Node n → Set M} {J F : Set I} {q : Link n → I} {h : I → Bits (Fin k)}

/-- Absorb a vertex shift of the gain into the vertex potential. -/
theorem GraphList.shift (graph : GraphList U a b h) (θ : M → Bits (Fin k)) :
    GraphList U a b (fun e ↦ h e + θ (a e) + θ (b e)) := by
  obtain ⟨r,read,lift⟩ := graph
  have eq (p : Bits M) (u : Bits (Fin k)) (e : I) :
      p (a e) + θ (a e) ⬝ᵥ u + (p (b e) + θ (b e) ⬝ᵥ u) =
        p (a e) + p (b e) + (θ (a e) ⬝ᵥ u + θ (b e) ⬝ᵥ u) := add_add_add_comm ..
  refine ⟨r,?_,?_⟩
  · intro x hx
    obtain ⟨p,u,val⟩ := read x hx
    refine ⟨fun i ↦ p i + θ i ⬝ᵥ u,u,?_⟩
    intro e
    rw [val,eq,add_dotProduct,add_dotProduct,add_assoc (h e ⬝ᵥ u),
      add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
  intro p u
  obtain ⟨x,hx,val⟩ := lift (fun i ↦ p i + θ i ⬝ᵥ u) u
  refine ⟨x,hx,?_⟩
  intro e
  rw [val,eq,add_dotProduct,add_dotProduct]
  ac_rfl

theorem Shape.extend (shape : Shape a b C J q) (p : Bits (Node n)) :
    ∃ y : Bits M, ∀ i, ∀ m ∈ C i, y m = p i := by
  refine ⟨fun m ↦ if h : ∃ i, m ∈ C i then p h.choose else 0,?_⟩
  intro i m hm
  have hit : ∃ j, m ∈ C j := ⟨i,hm⟩
  simp only [dite_eq_left hit]
  exact congrArg p (by
    by_contra ne
    exact Set.disjoint_left.mp (shape.apart ne) hit.choose_spec hm)

theorem Shape.read_link (shape : Shape a b C J q) {p : Bits (Node n)} {y : Bits M}
    (eq : ∀ i, ∀ m ∈ C i, y m = p i) (j : Link n) :
    y (a (q j)) + y (b (q j)) = p (src j) + p (dst j) := by
  rcases shape.cross j with ⟨ha,hb⟩|⟨hb,ha⟩
  · rw [eq _ _ ha,eq _ _ hb]
  rw [eq _ _ hb,eq _ _ ha,add_comm]

/-- For a zero-gain forest, pinning its labels imposes exactly constancy
on each branch. The unused vertices may be given arbitrary potentials. -/
theorem Forest.contract (forest : Forest a b J F) (shape : Shape a b C J q)
    (graph : GraphList U a b h) (zero : ∀ e ∈ F, h e = 0) :
    ∃ P, GraphList (center U P) src dst (fun j ↦ h (q j)) := by
  obtain ⟨r,read,lift⟩ := graph
  refine ⟨r '' F,r ∘ q,?_,?_⟩
  · intro x hx
    obtain ⟨y,u,val⟩ := read x hx.1
    have agree (e) (he : e ∈ F) : y (a e) = y (b e) := by
      have bit := (Wing.mem_center_iff.mp hx).2 _ (Set.mem_image_of_mem r he)
      rw [val,zero e he,zero_dotProduct,add_zero] at bit
      exact add_right_cancel (bit.trans (CharTwo.add_self_eq_zero _).symm)
    choose v hv using shape.active
    have same := shape.connected y (forest.span y agree)
    refine ⟨fun i ↦ y (v i),u,?_⟩
    intro j
    rw [Function.comp_apply,val,shape.read_link (p := fun i ↦ y (v i))
      (fun i m hm ↦ same i m hm _ (hv i))]
  intro p u
  obtain ⟨y,eq⟩ := shape.extend p
  obtain ⟨x,hx,val⟩ := lift y u
  refine ⟨x,Wing.mem_center_iff.mpr ⟨hx,?_⟩,?_⟩
  · rintro _ ⟨e,he,rfl⟩
    obtain ⟨i,ha,hb⟩ := shape.within e (forest.sub he)
    rw [val,eq i _ ha,eq i _ hb,zero e he,zero_dotProduct,add_zero,CharTwo.add_self_eq_zero]
  intro j
  rw [Function.comp_apply,val,shape.read_link eq]

theorem contractForest :
    open Finset Module Binary Function Cap Saturation in
    ∀ {E I M : Type} [Fintype E] [Fintype I] [Fintype M] {k n : ℕ} (U : Space E)
      (a b : I → M) (h : I → Bits (Fin k)) (C : Node n → Set M) (J F : Set I)
      (q : Link n → I) (θ : M → Bits (Fin k)), GraphList U a b h → Shape a b C J q →
      Forest a b J F → (∀ e ∈ F, h e = θ (a e) + θ (b e)) →
      ∃ P, GraphList (center U P) src dst (shifted a b q h θ) := by
  intro E I M _ _ _ k n U a b h C J F q θ graph shape forest gains
  apply forest.contract shape (graph.shift θ)
  intro e he
  rw [gains e he,add_assoc]
  funext t
  exact CharTwo.add_self_eq_zero ((θ (a e) + θ (b e)) t)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # A doubled minor in one of three vector gain lists -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

theorem tripleMinor_of_forest : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ {I M : Type} [Fintype I] [Fintype M] (a b : I → M) (J : Set I), ∃ F, Forest a b J F) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ {E I M : Type} [Fintype E] [Fintype I] [Fintype M] {k n : ℕ} (U : Space E)
      (a b : I → M) (h : I → Bits (Fin k)) (C : Node n → Set M) (J F : Set I)
      (q : Link n → I) (θ : M → Bits (Fin k)), GraphList U a b h → Shape a b C J q →
      Forest a b J F → (∀ e ∈ F, h e = θ (a e) + θ (b e)) →
      ∃ P, GraphList (center U P) src dst (shifted a b q h θ)) → (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ {E I M : Type} [Fintype E] [Fintype I] [Fintype M] {k n : ℕ}
      (U : Fin 3 → Space E) (a b : I → M) (h : Fin 3 → I → Bits (Fin k))
      (β : Fin k) (d : Bits I) (C : Node (3*n) → Set M) (J : Set I)
      (q : Link (3*n) → I) (p : Bits M),
      (∀ t, GraphList (U t) a b (h t)) → (∀ e, ∑ t, h t e β = d e) →
      Pattern a b d C J q p → ∃ t P, Doubled (center (U t) P) k n) := by
  intro find contract E I M _ _ _ k n U a b h β d C J q p lists sum pat
  obtain ⟨F,forest⟩ := find a b J
  choose θ fit using fun t ↦ TripleMinor.potentials forest (h t)
  choose P graphs using fun t ↦
    contract (U t) a b (h t) C J F q (θ t) (lists t) pat.toShape forest (fit t)
  obtain ⟨t,doubled⟩ := selectDoubles (n := n) _ _ graphs
    (TripleMinor.mismatch pat forest h β sum θ fit)
  exact ⟨t,P t,doubled⟩

theorem tripleMinor :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ {E I M : Type} [Fintype E] [Fintype I] [Fintype M] {k n : ℕ}
      (U : Fin 3 → Space E) (a b : I → M) (h : Fin 3 → I → Bits (Fin k))
      (β : Fin k) (d : Bits I) (C : Node (3*n) → Set M) (J : Set I)
      (q : Link (3*n) → I) (p : Bits M),
      (∀ t, GraphList (U t) a b (h t)) → (∀ e, ∑ t, h t e β = d e) →
      Pattern a b d C J q p → ∃ t P, Doubled (center (U t) P) k n := tripleMinor_of_forest findForest contractForest

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Selecting independent vertex potentials -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ} {s : ℕ} {q : Edge n → E}

open Replication

theorem onEdges_injective (a : Fin s ↪o Fin n) : Injective (onEdges a) := by
  intro i j eq
  exact Subtype.ext (Prod.ext (a.injective (congrArg (fun v ↦ v.val.1) eq))
    (a.injective (congrArg (fun v ↦ v.val.2) eq)))

theorem selectCoords (V : Space (Fin n)) (size : s ≤ finrank (ZMod 2) V) :
    ∃ a : Fin s ↪o Fin n, ∀ y : Bits (Fin s), ∃ x ∈ V, ∀ i, x (a i) = y i := by
  obtain ⟨B,_,rank,ind⟩ := Grid.Maximum.basis V ∅ Set.univ
  rw [Set.empty_union,Set.empty_union,Grid.rank_univ] at rank
  rw [Set.empty_union,Grid.rank_empty,zero_add] at ind
  have top : project V B = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact ind
  have many : s ≤ B.ncard := size.trans_eq (rank.symm.trans ind)
  obtain ⟨T,sub,card⟩ := Set.exists_subset_card_eq many
  have h : T.toFinset.card = s := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card]
  let a := T.toFinset.orderEmbOfFin h
  refine ⟨a,?_⟩
  intro y
  let u := extend a y 0
  obtain ⟨x,hx,same⟩ := mem_project.mp (top.ge
    (show (fun i : B ↦ u i.val) ∈ (⊤ : Space B) from Submodule.mem_top))
  refine ⟨x,hx,fun i ↦ ?_⟩
  have mem : a i ∈ B := sub (Set.mem_toFinset.mp (T.toFinset.orderEmbOfFin_mem h i))
  exact (congrFun same ⟨a i,mem⟩).trans (a.injective.extend_apply y 0 i)

theorem Specified.restrict_of_potentials (spec : Specified U q P) (sub : W ≤ U)
    (a : Fin s ↪o Fin n)
    (pot : ∀ y : Bits (Fin s), ∃ x ∈ (copies (center W P) q).comap (difference n),
      ∀ i, x (a i) = y i) : Specified W (q ∘ onEdges a) P := by
  refine ⟨spec.1.comp (onEdges_injective a),spec.2.1.mono_left (Set.range_comp_subset_range _ _),?_⟩
  rw [← copies_comp]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have mem : x ∈ gradient n := spec.2.2.le (Submodule.map_mono
      (show center W P ≤ center U P from inf_le_inf sub le_rfl) hx)
    obtain ⟨z,rfl⟩ := mem
    exact ⟨z ∘ a,rfl⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,hx,val⟩ := pot y
  refine ⟨difference n x,hx,?_⟩
  funext e
  change x (a e.val.1) - x (a e.val.2) = _
  rw [val,val]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Keeping a large subclique with one distinguished edge per cell -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ} {s : ℕ} {q : Edge n → E}

open Replication

theorem survives :
    ∀ {E : Type} [Fintype E] (U W : Space E) (n s k : ℕ) (q : Edge n → E) (P : Set E),
      s + k ≤ n → Specified U q P → W ≤ U → distance U W ≤ k →
        ∃ a : Fin s ↪o Fin n, Specified W (q ∘ onEdges a) P := by
  intro E _ U W n s k q P enough spec le dw
  let V := (copies (center W P) q).comap (difference n)
  have bd : distance (⊤ : Space (Fin n)) V ≤ k := by
    have dist : distance (center U P) (center W P) ≤ k :=
      (distance_inf_le U W _).trans dw
    have images : distance (copies (center U P) q) (copies (center W P) q) ≤ k :=
      (distance_map_le (center U P) (center W P) (Replication.read (ZMod 2) q)).trans dist
    have top : (copies (center U P) q).comap (difference n) = ⊤ := by
      rw [spec.2.2]
      exact top_unique (fun x _ ↦ ⟨x,rfl⟩)
    rw [← top]
    exact (Mark.distance_comap (difference n) (copies (center U P) q) (copies (center W P) q)).trans images
  rw [distance_comm,distance_of_le le_top,finrank_top,finrank_pi,Fintype.card_fin] at bd
  obtain ⟨a,ok⟩ := selectCoords V (s := s) (by omega)
  exact ⟨a,spec.restrict_of_potentials le a ok⟩

theorem Specified.thin (spec : Specified U q P) (a : Fin s ↪o Fin n) :
    Specified U (q ∘ onEdges a) P := by
  apply spec.restrict_of_potentials le_rfl
  intro y
  rw [spec.2.2]
  exact ⟨extend a y 0,⟨_,rfl⟩,a.injective.extend_apply y 0⟩

theorem markedSurvival :
    ∀ s l k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E C : Type} [Fintype E]
      (U W : Space E) (q : Edge n → E) (P : Set E) (tag : E → C),
      Specified U q P → W ≤ U → distance U W ≤ k → Pair.Marked tag (Set.range q) l →
      ∃ a : Fin s ↪o Fin n, Specified W (q ∘ onEdges a) P ∧ Injective (tag ∘ q ∘ onEdges a) := by
  intro s l k
  obtain ⟨r,get⟩ := rainbow s l
  refine ⟨r+k,?_⟩
  intro n hn E C _ U W q P t spec le dw mark
  obtain ⟨a,sub⟩ := survives U W n r k q P hn spec le dw
  let f := q ∘ onEdges a
  have few (c : C) : ((t ∘ f) ⁻¹' {c}).ncard ≤ l := by
    have bound := mark c
    rw [Nat.card_coe_set_eq] at bound
    refine (Set.ncard_le_ncard_of_injOn f ?_ sub.1.injOn).trans bound
    exact fun i hi ↦ ⟨⟨onEdges a i,rfl⟩,hi⟩
  obtain ⟨b,good⟩ := get r le_rfl (t ∘ f) few
  exact ⟨b.trans a,sub.thin b,good⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Preserving the specified labels when the representatives move -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {L : Fin n → Set (M ⊕ E)} {D H : Set (M ⊕ E)}

variable [Fintype M]

theorem ClassModel.reselect (model : ClassModel A P tag f q p r)
    (a : Fin s ↪o Fin n) (v : Fin s → M) (eq : ∀ i, p (v i) = p (r (a i))) :
    ClassModel A P tag f (q ∘ onEdges a) p v := by
  refine ⟨model.classes,?_,model.labels.comp (onEdges_injective a),?_⟩
  · have same : p ∘ v = (p ∘ r) ∘ a := funext eq
    rw [same]
    exact model.sep.comp a.injective
  intro e
  obtain ⟨w,u,z,word,val,left,right⟩ := model.pairs (onEdges a e)
  exact ⟨w,u,z,word,val,left.trans (eq _).symm,right.trans (eq _).symm⟩

theorem region_of_model [Fintype E] (model : ClassModel A P tag f q p r)
    (small : ∀ i, (boundary A tag f i).ncard ≤ 3) (hn : 5 ≤ n)
    (inside : B ⊆ retained Y) (cl : Closed (stars (boundary A tag f)) (retained Y) B)
    (avoid : ∀ i x, p x = p (r i) → x ∉ Y)
    (full : Full (stars (boundary A tag f)) L) (sub : ∀ i, L i ⊆ B)
    (ordinary : ∀ i x, Sum.inl x ∈ L i ↔ x ∈ publicPart B ∧ p x = p (r i)) :
    ∃ v, Region A P tag f q p v Y B := by
  choose v mem using touchesOrdinary _ _ small hn full
  have eq (i) := ((ordinary i _).mp (mem i)).2
  have rep : ClassModel A P tag f q p v := model.reselect (OrderIso.refl _).toOrderEmbedding v eq
  exact ⟨v,rep,inside,cl,fun i x h ↦ avoid i x (h.trans (eq i)),
    fun i ↦ ((ordinary i _).mp (mem i)).1,L,full,sub,fun i x ↦ by rw [eq]; exact ordinary i x⟩

omit [Fintype M] in
theorem stars_parallel {T : C → Set M} {R : C → M → ZMod 2 → Prop}
    (existsBit : ∀ i, ∀ x ∈ T i, ∃ a, R i x a) : Parallel (stars T) (arms T R) := by
  rintro (x|i) (y|j)
  · exact Iff.rfl
  · constructor
    · rintro ⟨_,hx,_⟩
      obtain ⟨a,ha⟩ := existsBit j x hx
      exact ⟨a,hx,ha⟩
    rintro ⟨_,hx,_⟩
    exact ⟨0,hx,trivial⟩
  · constructor
    · rintro ⟨_,hy,_⟩
      obtain ⟨a,ha⟩ := existsBit i y hy
      exact ⟨a,hy,ha⟩
    rintro ⟨_,hy,_⟩
    exact ⟨0,hy,trivial⟩
  exact Iff.rfl

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # A triangle dependency through each specified label

For either orientation of an edge the binary difference is the sum
of its endpoint values. Use a third vertex to express a given label
as a sum of two others, then lift the relation through the pins.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.EdgeLift

open Matrix Binary Function Relations Block Replication
open scoped Classical

variable {E : Type} [Fintype E] {W : Space E} {P : Set E} {n : ℕ} {q : Edge n → E}

private theorem join (e : Edge n) {v : Fin n} (left : v ≠ e.val.1) (right : v ≠ e.val.2)
    (a : Fin n) (ne : v ≠ a) :
    ∃ d : Edge n, d ≠ e ∧ ∀ y : Bits (Fin n), difference n y d = y v + y a := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · refine ⟨⟨(v,a),lt⟩,fun eq ↦ left (congrArg (fun b : Edge n ↦ b.val.1) eq),?_⟩
    intro y
    simp [difference,sub_eq_add_neg,CharTwo.neg_eq]
  refine ⟨⟨(a,v),gt⟩,fun eq ↦ right (congrArg (fun b : Edge n ↦ b.val.2) eq),?_⟩
  intro y
  simp [difference,sub_eq_add_neg,CharTwo.neg_eq,add_comm]

omit [Fintype E] in
theorem triangle (spec : Specified W q P) (large : 3 ≤ n) (e : Edge n) :
    ∃ a b : Edge n, a ≠ e ∧ b ≠ e ∧
      ∀ x ∈ center W P, x (q e) + x (q a) + x (q b) = 0 := by
  have outside : ¬ (Set.univ : Set (Fin n)) ⊆ {e.val.1,e.val.2} := by
    intro sub
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_univ,Nat.card_fin,Set.ncard_pair e.property.ne] at this
    omega
  obtain ⟨v,_,out⟩ := Set.not_subset.mp outside
  have left : v ≠ e.val.1 := fun eq ↦ out (.inl eq)
  have right : v ≠ e.val.2 := fun eq ↦ out (.inr eq)
  obtain ⟨a,ne,ha⟩ := join e left right _ left
  obtain ⟨b,diff,hb⟩ := join e left right _ right
  refine ⟨a,b,ne,diff,?_⟩
  intro x hx
  have mem : x ∘ q ∈ gradient n := spec.2.2.le (mem_copies.mpr ⟨x,hx,rfl⟩)
  obtain ⟨y,eq⟩ := mem
  change (x ∘ q) e + (x ∘ q) a + (x ∘ q) b = 0
  rw [← eq,ha,hb]
  change y e.val.1 - y e.val.2 + _ + _ = 0
  exact (by decide : ∀ t u w : ZMod 2, t - u + (w+t) + (w+u) = 0) _ _ _

theorem lift (spec : Specified W q P) (large : 3 ≤ n) (e : Edge n) :
    ∃ x ∈ dual W, x (q e) = 1 ∧ support x ⊆ Set.range q ∪ P := by
  obtain ⟨a,b,ne,diff,sum⟩ := triangle spec large e
  let y : Bits E := Pi.single (q e) 1 + Pi.single (q a) 1 + Pi.single (q b) 1
  have dep : y ∈ dual (center W P) := by
    refine mem_dual.mpr fun x hx ↦ ?_
    simpa only [y,dotProduct_add,dotProduct_single,mul_one] using sum x hx
  obtain ⟨x,hx,same⟩ := Mark.PanelDuality.dual_center.mp dep
  refine ⟨x,hx,?_,?_⟩
  · rw [same _ (Set.disjoint_left.mp spec.2.1 (Set.mem_range_self e))]
    simp [y,spec.1.eq_iff,Ne.symm ne,Ne.symm diff]
  intro i hi
  by_contra miss
  have out (d : Edge n) : i ≠ q d := fun eq ↦ miss (.inl ⟨d,eq.symm⟩)
  apply hi
  rw [same _ (fun h ↦ miss (.inr h))]
  simp [y,out]

end GroupOptimization.DeltaModularIP.Shared.Clique.EdgeLift

/-! # Local words for the edges of a specified clique

Restrict the lifted relation to the cell of the chosen edge. This
removes all other clique labels. The public trace cannot vanish, since
that would express the chosen edge solely in terms of the pins.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Matrix Binary Function Relations Block Replication
open scoped Classical

namespace EdgeLift

variable {E M C : Type} [Fintype E] [Fintype M] {W A : Space E} {P : Set E}
    {n : ℕ} {q : Edge n → E} {tag : E → C} {f : Bits E →ₗ[ZMod 2] Bits M}

theorem choose_word (spec : Specified W q P) (large : 3 ≤ n) (inj : Injective (tag ∘ q))
    (eq : dual W = A ⊓ LinearMap.ker f) (cells : Pair.Cells A tag f) (e : Edge n) :
    ∃ w, LocalWord A P tag (q e) w := by
  obtain ⟨x,hx,one,sub⟩ := lift spec large e
  have mem : x ∈ A := (show x ∈ A ⊓ LinearMap.ker f from eq ▸ hx).1
  let S := tag ⁻¹' {tag (q e)}
  refine ⟨S.indicator x,cells.1 _ _ mem,(Set.indicator_of_mem (show q e ∈ S from rfl) x).trans one,?_⟩
  intro i hi
  have cell : i ∈ S := by_contra fun out ↦ hi (Set.indicator_of_notMem out _)
  refine ⟨?_,cell⟩
  have hit : i ∈ support x := fun zero ↦ hi ((Set.indicator_of_mem cell x).trans zero)
  rcases sub hit with ⟨d,rfl⟩ | pin
  · exact .inl (congrArg q (inj cell))
  exact .inr pin

omit [Fintype M] in
theorem visible (spec : Specified W q P) (eq : dual W = A ⊓ LinearMap.ker f)
    (e : Edge n) {w : Bits E} (word : LocalWord A P tag (q e) w) : f w ≠ 0 := by
  intro zero
  have mem : w ∈ dual W := by
    rw [eq]
    exact ⟨word.1,LinearMap.mem_ker.mpr zero⟩
  have dep : (Pi.single (q e) 1 : Bits E) ∈ dual (center W P) := by
    refine Mark.PanelDuality.dual_center.mpr ⟨w,mem,?_⟩
    intro i out
    by_cases hit : i = q e
    · subst i
      simpa using word.2.1
    rw [Pi.single_eq_of_ne hit]
    exact by_contra fun nz ↦ (word.2.2 nz).1.elim hit out
  let y : Bits (Fin n) := Pi.single e.val.1 1
  have live : difference n y ∈ copies (center W P) q := spec.2.2.ge ⟨y,rfl⟩
  obtain ⟨x,hx,read⟩ := mem_copies.mp live
  have bit := mem_dual.mp dep x hx
  rw [dotProduct_single,mul_one] at bit
  have bad : difference n y e = 0 := (congrFun read e).symm.trans bit
  simp [difference,y,e.property.ne.symm] at bad

end EdgeLift

theorem edgeWords :
    open Finset Module Cap Saturation in
    ∀ {E M C : Type} [Fintype E] [Fintype M] (W A : Space E) (P : Set E)
      (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M) (n : ℕ) (q : Edge n → E),
      3 ≤ n → dual W = A ⊓ LinearMap.ker f → Pair.Cells A tag f →
      Specified W q P → Injective (tag ∘ q) →
      ∃ (w : Edge n → Bits E) (a b : Edge n → M), ∀ e,
        LocalWord A P tag (q e) (w e) ∧ a e ≠ b e ∧ f (w e) = pair (a e) (b e) := by
  intro E M C _ _ W A P tag f n q large eq cells spec inj
  choose w words using EdgeLift.choose_word spec large inj eq cells
  have ends (e : Edge n) : ∃ a b, a ≠ b ∧ f (w e) = pair a b := by
    obtain ⟨b,hb⟩ := Function.ne_iff.mp (EdgeLift.visible spec eq e (words e))
    have even := cells.2.1 _ (words e).1
    obtain ⟨T,small,inside⟩ := cells.2.2 (tag (q e))
    have inc := inside _ (words e).1 ((words e).2.2.trans Set.inter_subset_right)
    have bound : Nat.card (support (f (w e))) ≤ 3 := by
      rw [Nat.card_coe_set_eq] at small ⊢
      exact (Set.ncard_le_ncard inc).trans small
    have light : wt (f (w e)) ≤ 2 := by
      rw [wt,← Nat.card_coe_set_eq]
      exact Pair.support_le_two even bound
    obtain ⟨a,ne,same⟩ := light_pair even light hb
    exact ⟨a,b,ne,same⟩
  choose a b pairwise using ends
  exact ⟨w,a,b,fun e ↦ ⟨words e,pairwise e⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Free terminal coordinates for the pasted relation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Pasting

open Relations Matrix Binary Replication
open scoped Classical

variable {E T V : Type} [Fintype E] {U X : Space E} {I : Set E}
    {B H : Relations.Rel E T} {a c : Bits E → T ⊕ V} {p : T → T}

/-- The old marks read the free coordinates at their representatives.
The new marks are the exterior potentials themselves. -/
def rows (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
    (H : Relations.Rel E T) (p : T → T) : Relations.Rel E (T ⊕ V) where
  carrier := {w | ∃ z ∈ H, Set.EqOn (phys E T z) (phys E (T ⊕ V) w) I ∧
    (∀ i, z (.inr i) = w (.inr (.inl (p i)))) ∧
    ∀ y, Pair.Elementary X y → y ⬝ᵥ phys E (T ⊕ V) w =
      w (.inr (Sum.map p id (a y))) + w (.inr (Sum.map p id (c y)))}
  zero_mem' := by
    refine ⟨0,H.zero_mem,fun _ _ ↦ rfl,fun _ ↦ rfl,?_⟩
    intro y _
    rw [map_zero,dotProduct_zero]
    simp
  add_mem' := by
    rintro w w' ⟨z,hz,s,m,h⟩ ⟨z',hz',s',m',h'⟩
    refine ⟨z+z',H.add_mem hz hz',?_,?_,?_⟩
    · intro i hi
      rw [map_add,map_add,Pi.add_apply,Pi.add_apply,s hi,s' hi]
    · intro i
      rw [Pi.add_apply,Pi.add_apply,m,m']
    intro y hy
    rw [map_add,dotProduct_add,h y hy,h' y hy,Pi.add_apply,Pi.add_apply,add_add_add_comm]
  smul_mem' := by
    rintro r w ⟨z,hz,s,m,h⟩
    refine ⟨r • z,H.smul_mem _ hz,?_,?_,?_⟩
    · intro i hi
      rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,s hi]
    · intro i
      rw [Pi.smul_apply,Pi.smul_apply,m]
    intro y hy
    rw [map_smul,dotProduct_smul,h y hy,Pi.smul_apply,Pi.smul_apply,smul_add]

theorem build {x : Bits E} {z : Bits (E ⊕ T)} {m : Bits T} {v : Bits V}
    (hz : z ∈ H) (eq : read (ZMod 2) p m = marks E T z) (fit : Fits I X a c x z v) :
    Sum.elim x (Sum.elim m v) ∈ rows I X a c H p := by
  have eval (i : T ⊕ V) :
      Sum.elim (marks E T z) v i = Sum.elim m v (Sum.map p id i) := by
    cases i with
    | inl u => exact (congrFun eq u).symm
    | inr => rfl
  refine ⟨z,hz,fit.1,fun i ↦ (congrFun eq i).symm,?_⟩
  intro y hy
  exact (fit.2 y hy).trans (congrArg₂ (· + ·) (eval _) (eval _))

variable [Fintype T]

theorem projection (key : Keyed H p) (I : Set E) (X : Space E)
    (a c : Bits E → T ⊕ V) (x : Bits E) :
    x ∈ (rows I X a c H p).map (phys E (T ⊕ V)) ↔ Stitched I X a c H x := by
  constructor
  · rintro ⟨w,⟨z,hz,s,m,h⟩,rfl⟩
    let v := fun j ↦ w (.inr (.inr j))
    have eval (i : T ⊕ V) : w (.inr (Sum.map p id i)) = Sum.elim (marks E T z) v i := by
      cases i with
      | inl u => exact (m u).symm
      | inr => rfl
    exact ⟨z,hz,v,s,fun y hy ↦ (h y hy).trans (congrArg₂ (· + ·) (eval _) (eval _))⟩
  rintro ⟨z,hz,v,fit⟩
  obtain ⟨m,_,eq⟩ := mem_copies.mp (key.1.le (Submodule.mem_map_of_mem hz))
  exact ⟨_,build hz eq fit,rfl⟩

theorem free (seam : Seam U I X a c B) (sub : H ≤ B) (key : Keyed H p) :
    (rows I X a c H p).map (marks E (T ⊕ V)) = ⊤ := by
  apply top_unique
  intro w _
  let m := w ∘ Sum.inl
  let v := w ∘ Sum.inr
  obtain ⟨z,hz,eq⟩ := key.1.ge (mem_copies.mpr
    (show ∃ y ∈ (⊤ : Space T), read (ZMod 2) p y = read (ZMod 2) p m from
      ⟨m,Submodule.mem_top,rfl⟩))
  obtain ⟨x,fit⟩ := seam.extend z (sub hz) v
  refine ⟨_,build hz eq.symm fit,?_⟩
  funext i
  cases i <;> rfl

end GroupOptimization.DeltaModularIP.Shared.Clique.Pasting

end

/-! # The physical annihilator on each side of the seam -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Pasting

open Relations Matrix Binary Function Block
open scoped Classical

variable {E T V : Type} [Fintype E] {X : Space E} {I : Set E}
    {H : Relations.Rel E T} {a c : Bits E → T ⊕ V} {p : T → T}
    {x y : Bits E}

theorem dot_eq {z : Bits E} (sub : support y ⊆ I) (eq : Set.EqOn x z I) :
    y ⬝ᵥ x = y ⬝ᵥ z := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : y i = 0
  · rw [h,zero_mul,zero_mul]
  rw [eq (sub h)]

theorem dot_cut (I : Set E) (y x : Bits E) :
    I.indicator y ⬝ᵥ x = y ⬝ᵥ I.indicator x := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ I <;> simp [hi]

theorem zero_row {z : Bits (E ⊕ T)} (hz : z ∈ H) (zero : marks E T z = 0)
    (same : Set.EqOn (phys E T z) x I) (ann : x ∈ dual X) :
    Sum.elim x (0 : Bits (T ⊕ V)) ∈ rows I X a c H p := by
  refine ⟨z,hz,same,fun i ↦ congrFun zero i,?_⟩
  intro w hw
  change w ⬝ᵥ x = 0 + 0
  rw [add_zero]
  exact mem_dual.mp ann _ hw.1

variable [Fintype T] [Fintype V]

theorem parts (ext : Pair.Supported X Iᶜ) (hy : y ∈ insideWords (rows I X a c H p)) :
    I.indicator y ∈ center (insideWords H) Iᶜ ∧ Iᶜ.indicator y ∈ X := by
  have cap := (mem_insideWords _ _).mp hy
  constructor
  · refine Wing.mem_center_iff.mpr ⟨(mem_insideWords _ _).mpr ?_,
      fun _ out ↦ Set.indicator_of_notMem out y⟩
    intro z hz zero
    let w := I.indicator (phys E T z)
    have ann : w ∈ dual X := by
      apply mem_dual.mpr
      intro u hu
      exact (dot_eq (ext u hu) (show Set.EqOn w 0 Iᶜ from
        fun _ out ↦ Set.indicator_of_notMem out _)).trans (dotProduct_zero _)
    have same : Set.EqOn (phys E T z) w I := fun _ hi ↦ (Set.indicator_of_mem hi _).symm
    rw [dot_cut]
    exact cap _ (zero_row hz zero same ann) rfl
  rw [← dual_dual X]
  apply mem_dual.mpr
  intro u hu
  let w := Iᶜ.indicator u
  have ann : w ∈ dual X := by
    apply mem_dual.mpr
    intro z hz
    exact (dot_eq (ext z hz) (show Set.EqOn w u Iᶜ from
      fun _ hi ↦ Set.indicator_of_mem hi _)).trans (mem_dual.mp hu _ hz)
  have same : Set.EqOn (phys E T (0 : Bits (E ⊕ T))) w I := by
    intro i hi
    exact (Set.indicator_of_notMem (show i ∉ Iᶜ from fun out ↦ out hi) u).symm
  rw [dotProduct_comm,dot_cut]
  exact cap _ (zero_row (H.zero_mem) (map_zero _) same ann) rfl

theorem include_parts (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
    (H : Relations.Rel E T) (p : T → T) :
    center (insideWords H) Iᶜ ⊔ X ≤ insideWords (rows I X a c H p) := by
  apply sup_le
  · intro w hw
    apply (mem_insideWords _ _).mpr
    rintro u ⟨z,hz,s,m,_⟩ zero
    have old : marks E T z = 0 := funext fun i ↦ (m i).trans (congrFun zero (.inl (p i)))
    rw [← dot_eq (Pair.mem_onSet.mp hw).2 s]
    exact (mem_insideWords _ _).mp hw.1 _ hz old
  apply (span_elementary X).trans
  apply Submodule.span_le.mpr
  intro y hy
  apply (mem_insideWords _ _).mpr
  rintro w ⟨_,_,_,_,check⟩ zero
  have off (i : T ⊕ V) : w (.inr i) = 0 := congrFun zero i
  rw [check _ hy,off,off,add_zero]

theorem words (ext : Pair.Supported X Iᶜ) :
    insideWords (rows I X a c H p) = center (insideWords H) Iᶜ ⊔ X := by
  refine le_antisymm ?_ (include_parts _ _ _ _ _ _)
  intro y hy
  obtain ⟨inside,outside⟩ := parts ext hy
  refine Submodule.mem_sup.mpr ⟨_,inside,_,outside,?_⟩
  funext i
  by_cases h : i ∈ I <;> simp [h]

end GroupOptimization.DeltaModularIP.Shared.Clique.Pasting

/-! # Elementary readings on the two sides of a pasted relation -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Matrix Binary Function Block
open scoped Classical

namespace Pasting

variable {E T V : Type} [Fintype E] [Fintype T] [Fintype V]
    {I : Set E} {X : Space E} {H : Relations.Rel E T} {p : T → T}
    {a c : Bits E → T ⊕ V} {y : Bits E}

private theorem split (ext : Pair.Supported X Iᶜ)
    (elem : Pair.Elementary (insideWords (rows I X a c H p)) y) :
    Pair.Elementary (center (insideWords H) Iᶜ) y ∨ Pair.Elementary X y := by
  obtain ⟨inside,outside⟩ := parts ext elem.1
  rw [words ext] at elem
  by_cases zero : I.indicator y = 0
  · have eq : Iᶜ.indicator y = y := by
      funext i
      by_cases hi : i ∈ I
      · have off := congrFun zero i
        rw [Set.indicator_of_mem hi] at off
        exact (Set.indicator_of_notMem (show i ∉ Iᶜ from fun h ↦ h hi) _).trans off.symm
      exact Set.indicator_of_mem hi _
    rw [eq] at outside
    exact .inr ⟨outside,elem.2.1,fun z hz ↦ elem.2.2 z (Submodule.mem_sup_right hz)⟩
  have sub : support (I.indicator y) ⊆ support y := by
    intro i h zero
    by_cases hi : i ∈ I
    · exact h ((Set.indicator_of_mem hi y).trans zero)
    exact h (Set.indicator_of_notMem hi y)
  have back := elem.2.2 _ (Submodule.mem_sup_left inside) zero sub
  rw [bits_equal (Set.Subset.antisymm sub back)] at inside
  exact .inl ⟨inside,elem.2.1,fun z hz ↦ elem.2.2 z (Submodule.mem_sup_left hz)⟩

theorem simple (ext : Pair.Supported X Iᶜ) (key : Keyed H p) :
    SimpleWords (rows I X a c H p) := by
  intro y elem
  rcases split ext elem with inside|outside
  · obtain ⟨i,j,eval⟩ := key.2 y (Generation.unpin inside)
    refine ⟨.inl (p i),.inl (p j),?_⟩
    rintro w ⟨z,hz,s,m,_⟩
    rw [← dot_eq (Pair.mem_onSet.mp inside.1).2 s,eval z hz,m,m]
  refine ⟨Sum.map p id (a y),Sum.map p id (c y),?_⟩
  rintro w ⟨_,_,_,_,check⟩
  exact check _ outside

end Pasting

theorem seamRelation :
    open Finset Module Cap Saturation in
    ∀ {E T V : Type} [Fintype E] [Fintype T] [Fintype V]
      (U : Space E) (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
      (B H : Relations.Rel E T) (p : T → T),
      Seam U I X a c B → H ≤ B → Keyed H p →
      ∃ L : Relations.Rel E (T ⊕ V),
        (∀ x, x ∈ L.map (phys E (T ⊕ V)) ↔ Stitched I X a c H x) ∧
        L.map (marks E (T ⊕ V)) = ⊤ ∧
        insideWords L = center (insideWords H) Iᶜ ⊔ X ∧ SimpleWords L := by
  intro E T V _ _ _ U I X a c B H p seam sub key
  exact ⟨Pasting.rows I X a c H p,Pasting.projection key I X a c,
    Pasting.free seam sub key,Pasting.words seam.exterior,Pasting.simple seam.exterior key⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Paths of identified contacts and the collapse kernel -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.Pins

open Relations Block Function Relation
open scoped Classical

variable {E M C : Type} {A : Space E} {P : Set E} {tag : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} {i j : M}

theorem reverse (h : ReflTransGen (Identifies A P tag f) i j) :
    ReflTransGen (Identifies A P tag f) j i := by
  induction h with
  | refl => exact .refl
  | tail _ link ih =>
    obtain ⟨c,x,hx,sub,eq⟩ := link
    exact (ReflTransGen.single ⟨c,x,hx,sub,eq.trans (add_comm ..)⟩).trans ih

theorem representatives (A : Space E) (P : Set E) (tag : E → C)
    (f : Bits E →ₗ[ZMod 2] Bits M) :
    ∃ p : M → M, (∀ i, ReflTransGen (Identifies A P tag f) i (p i)) ∧
      ∀ i j, p i = p j ↔ ReflTransGen (Identifies A P tag f) i j := by
  let R := ReflTransGen (Identifies A P tag f)
  let s : Setoid M := ⟨R,⟨fun _ ↦ .refl,reverse,fun h k ↦ h.trans k⟩⟩
  let q : M → Quotient s := Quotient.mk s
  let p := fun a ↦ (q a).out
  have mem (a) : R a (p a) := Quotient.exact (show q a = q (p a) from (q a).out_eq.symm)
  refine ⟨p,mem,fun a b ↦ ⟨fun eq ↦ ?_,fun h ↦ ?_⟩⟩
  · exact (mem a).trans (eq.symm ▸ reverse (mem b))
  exact congrArg Quotient.out (show q a = q b from Quotient.sound h)

theorem loop (a : M) : pair a a = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero ((Pi.single a 1 : Bits M) i)

theorem chain (a b c : M) : pair a b + pair b c = pair a c := by
  have twice : (Pi.single b 1 : Bits M) + Pi.single b 1 = 0 := loop b
  unfold pair
  rw [← add_assoc,add_assoc _ (Pi.single b 1 : Bits M) (Pi.single b 1),twice,add_zero]

theorem trace (h : ReflTransGen (Identifies A P tag f) i j) : pair i j ∈ pinTrace A P f := by
  induction h with
  | refl => rw [loop]; exact Submodule.zero_mem _
  | @tail a b _ link ih =>
    obtain ⟨c,x,hx,sub,eq⟩ := link
    have step : pair a b ∈ pinTrace A P f := by
      refine ⟨x,Wing.mem_center_iff.mpr ⟨hx,?_⟩,eq⟩
      intro e he
      exact by_contra fun nz ↦ he (sub (show e ∈ support x from nz)).1
    rw [← chain i a b]
    exact Submodule.add_mem _ ih step

variable [Fintype M]

/-- A zero collapse is a sum of pairs joining each label to its representative. -/
theorem kernel (p : M → M) (mem : ∀ i, ReflTransGen (Identifies A P tag f) i (p i)) :
    LinearMap.ker (collapse p) ≤ pinTrace A P f := by
  intro x hx
  have zero := LinearMap.mem_ker.mp hx
  have sum : (∑ i, x i • (Pi.single i 1 : Bits M)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have total : (∑ i, x i • pair i (p i)) = x := by
    have other := congrArg (collapse p) sum
    simp only [map_sum,map_smul,collapse_single,zero] at other
    simp only [pair,smul_add,Finset.sum_add_distrib,sum,other,add_zero]
  rw [← total]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (trace (mem i))

end GroupOptimization.DeltaModularIP.Shared.Clique.Pins

/-! # The pinned trace consists of the sums within identified classes -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Block Function Relation
open scoped Classical

namespace Pins

variable {E M C : Type} [Fintype M] {A : Space E} {P : Set E} {tag : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M}

/-- A word from one cell has at most three public coordinates and even
parity, so every nonzero trace identifies a pair of contacts. -/
theorem local_pair (cells : Pair.Cells A tag f) {c : C} {x : Bits E} (hx : x ∈ A)
    (sub : support x ⊆ tag ⁻¹' {c}) (nz : f x ≠ 0) : ∃ a b, a ≠ b ∧ f x = pair a b := by
  obtain ⟨W,small,bound⟩ := cells.2.2 c
  have even := cells.2.1 x hx
  have size : Nat.card (support (f x)) ≤ 3 :=
    (Nat.card_le_card_of_injective (Set.inclusion (bound x hx sub))
      (Set.inclusion_injective _)).trans small
  have light := Pair.support_le_two even size
  rw [Nat.card_coe_set_eq] at light
  obtain ⟨b,hit⟩ := Function.ne_iff.mp nz
  obtain ⟨a,ne,eq⟩ := light_pair even light hit
  exact ⟨a,b,ne,eq⟩

theorem vanish [Fintype C] (cells : Pair.Cells A tag f) (p : M → M)
    (link : ∀ i j, Identifies A P tag f i j → p i = p j) :
    pinTrace A P f ≤ LinearMap.ker (collapse p) := by
  rintro _ ⟨x,hx,rfl⟩
  let part := fun c ↦ (tag ⁻¹' {c}).indicator x
  have sum : (∑ c, part c) = x := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (tag i) (Finset.mem_univ _)]
    · exact Set.indicator_of_mem (show i ∈ tag ⁻¹' {tag i} from rfl) _
    intro c _ ne
    exact Set.indicator_of_notMem (show i ∉ tag ⁻¹' {c} from Ne.symm ne) _
  rw [LinearMap.mem_ker,← sum,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro c _
  by_cases zero : f (part c) = 0
  · rw [zero,map_zero]
  have mem : part c ∈ A := cells.1 {c} x hx.1
  have sub : support (part c) ⊆ tag ⁻¹' {c} := Set.support_indicator_subset ..
  obtain ⟨i,j,_,eq⟩ := local_pair cells mem sub zero
  have pinned : support (part c) ⊆ P := by
    intro e he
    by_contra miss
    apply he
    exact (Set.indicator_of_mem (sub he) x).trans ((Wing.mem_center_iff.mp hx).2 e miss)
  rw [eq,collapse_pair,link i j ⟨c,_,mem,Set.subset_inter pinned sub,eq⟩,loop]

end Pins

theorem pinClasses :
    open Finset Matrix Module Binary Cap Saturation in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (A : Space E) (P : Set E)
      (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      Pair.Cells A tag f → ∃ p, Classes A P tag f p := by
  intro E M C _ _ _ A P tag f cells
  obtain ⟨p,mem,same⟩ := Pins.representatives A P tag f
  have ker := le_antisymm (Pins.kernel p mem)
    (Pins.vanish cells p fun i j link ↦ (same i j).mpr (.single link))
  refine ⟨p,ker,fun i j ↦ ⟨fun eq ↦ Pins.trace ((same i j).mp eq),?_⟩,fun i j ↦ (same i j).mp⟩
  rw [← ker,LinearMap.mem_ker,collapse_pair]
  intro zero
  by_contra ne
  have live : p i ∈ support (pair (p i) (p j)) := mem_pair.mpr (.inl ⟨rfl,ne⟩)
  exact live (congrFun zero _)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Connecting the pin classes and realizing every clique edge -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Function Relations Signed
open scoped Classical

namespace Branches

variable {M E C : Type} {n : ℕ} {A : Space E} {P : Set E} {tag : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} {q : Edge n → E} {p : M → M} {r : Fin n → M}

theorem contact_pair {w : Bits E} {a b : M} {c : C} (hw : w ∈ A)
    (sub : support w ⊆ tag ⁻¹' {c}) (fw : f w = pair a b) (ne : a ≠ b) :
    a ∈ boundary A tag f c ∧ b ∈ boundary A tag f c := by
  have mem : w ∈ privateSpace A tag c := Wing.mem_center_iff.mpr
    ⟨hw,fun _ he ↦ by_contra fun nz ↦ he (sub nz)⟩
  have hit : pair a b ∈ (privateSpace A tag c).map f := ⟨w,mem,fw⟩
  exact ⟨⟨_,hit,mem_pair.mpr (.inl ⟨rfl,ne⟩)⟩,⟨_,hit,mem_pair.mpr (.inr ⟨rfl,ne⟩)⟩⟩

variable [Fintype M]

/-- Identifications supply walks through reserved centers. Every intermediate
ordinary vertex is in the same class by the pin trace criterion. -/
theorem follow (cl : Classes A P tag f p) (r : Fin n → M) (t : Edge n → C)
    (i : Fin n) {x : M} (path : Relation.ReflTransGen (Identifies A P tag f) (r i) x) :
    Joined (stars (boundary A tag f)) (branch (boundary A tag f) p (p ∘ r) t i)
      (.inl (r i)) (.inl x) := by
  induction path with
  | refl => exact Signed.Joined.refl rfl
  | @tail a b earlier edge ih =>
    by_cases same : a = b
    · exact same ▸ ih
    have pa : p a = p (r i) := ((cl.same _ _).mpr (Pins.trace earlier)).symm
    have pb : p b = p (r i) := ((cl.same _ _).mpr (Pins.trace (earlier.tail edge))).symm
    obtain ⟨c,w,hw,sub,fw⟩ := edge
    obtain ⟨ha,hb⟩ := contact_pair hw (sub.trans Set.inter_subset_right) fw same
    have owner : Own (boundary A tag f) p (p ∘ r) t i c :=
      .inl ⟨a,ha,b,hb,same,pa,pb⟩
    have first := ih.extend (z := Sum.inr c) (b := 0)
      (show (stars (boundary A tag f)).adj (.inl a) (.inr c) 0 from ⟨ha,trivial⟩) owner
    exact first.extend (z := Sum.inl b) (b := 0) ⟨hb,trivial⟩ pb

theorem connected (cl : Classes A P tag f p) (r : Fin n → M)
    (t : Edge n → C) (i : Fin n) :
    Connected (stars (boundary A tag f)) (branch (boundary A tag f) p (p ∘ r) t i) := by
  have reach (v) (hv : v ∈ branch (boundary A tag f) p (p ∘ r) t i) :
      Joined (stars (boundary A tag f)) (branch (boundary A tag f) p (p ∘ r) t i)
        (.inl (r i)) v := by
    cases v with
    | inl x => exact follow cl r t i (cl.connected _ _ (show p x = p (r i) from hv).symm)
    | inr c =>
      obtain ⟨x,hx,px⟩ := Own.hit (show Own (boundary A tag f) p (p ∘ r) t i c from hv)
      exact (follow cl r t i (cl.connected _ x px.symm)).extend (b := 0) ⟨hx,trivial⟩ hv
  exact fun x hx y hy ↦ (reach x hx).symm.trans (reach y hy)

theorem cross (m : ClassModel A P tag f q p r) (size : ∀ c, (boundary A tag f c).ncard ≤ 3)
    (e : Edge n) :
    Joins (stars (boundary A tag f))
      (branch (boundary A tag f) p (p ∘ r) (tag ∘ q) e.val.1)
      (branch (boundary A tag f) p (p ∘ r) (tag ∘ q) e.val.2) 0 := by
  obtain ⟨w,a,b,hw,fw,pa,pb⟩ := m.pairs e
  have ne : a ≠ b := fun eq ↦ e.property.ne (m.sep (pa.symm.trans (eq.symm ▸ pb)))
  obtain ⟨ha,hb⟩ := contact_pair hw.1 (hw.2.2.trans Set.inter_subset_right) fw ne
  rcases covers (t := tag ∘ q) (p := p) (T := boundary A tag f) m.sep e (size _) ha hb pa pb
      with owner|owner
  · exact ⟨.inr (tag (q e)),owner,.inl b,pb,hb,trivial⟩
  exact ⟨.inl a,pa,.inr (tag (q e)),owner,ha,trivial⟩

end Branches

theorem classBranches :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] {n : ℕ}
      (A : Space E) (P : Set E) (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M)
      (q : Edge n → E) (p : M → M) (r : Fin n → M), ClassModel A P tag f q p r →
      (∀ i, (boundary A tag f i).ncard ≤ 3) →
      ∃ L : Fin n → Set (M ⊕ C), Full (stars (boundary A tag f)) L ∧
        ∀ i x, Sum.inl x ∈ L i ↔ p x = p (r i) := by
  intro E M C _ _ _ n A P tag f q p r m size
  refine ⟨Branches.branch (boundary A tag f) p (p ∘ r) (tag ∘ q),
    ⟨fun i ↦ ⟨.inl (r i),rfl⟩,Branches.apart size m.sep m.labels,
      Branches.connected m.classes r (tag ∘ q),?_⟩,fun _ _ ↦ Iff.rfl⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨0,Branches.cross m size ⟨(i,j),lt⟩⟩
  obtain ⟨x,hx,y,hy,adj⟩ := Branches.cross m size ⟨(j,i),gt⟩
  exact ⟨0,y,hy,x,hx,(stars _).symm adj⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Moving the public ends of a specified label to their representatives -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Function Relations Block

theorem foldWitness :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Signed in
    ∀ {E M : Type} [Fintype M] {n : ℕ} (A : Space E) (P : Set E)
      (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M) (q : Edge n → E)
      (p : M → M) (r : Fin n → M) (O : Set M),
      ClassModel A P tag f q p r → (∀ i, r i ∉ O) →
      Witnesses (fold A f O) f P q p r := by
  intro E M _ n A P tag f q p r O model away
  refine ⟨model.sep,?_,?_⟩
  · intro x hx sub
    apply LinearMap.mem_ker.mp
    rw [model.classes.ker]
    exact ⟨x,Section.mem.mpr ⟨hx.1,sub⟩,rfl⟩
  intro e
  obtain ⟨w,a,b,word,pairing,left,right⟩ := model.pairs e
  obtain ⟨u,hu,fu⟩ := (model.classes.same _ _).mp left.symm
  obtain ⟨v,hv,fv⟩ := (model.classes.same _ _).mp right
  let z := u + w + v
  have value : f z = pair (r e.val.1) (r e.val.2) := by
    rw [show z = u + w + v from rfl,map_add,map_add,fu,pairing,fv,Pins.chain,Pins.chain]
  refine ⟨z,⟨A.add_mem (A.add_mem hu.1 word.1) hv.1,LinearMap.mem_ker.mpr ?_⟩,?_,value⟩
  · funext j
    change f z j = 0
    rw [value]
    by_contra nz
    rcases mem_pair.mp (show j.val ∈ support (pair (r e.val.1) (r e.val.2)) from nz) with h|h
    · exact away _ (h.1 ▸ j.property)
    exact away _ (h.1 ▸ j.property)
  · intro i hi
    rcases support_add (u+w) v hi with h|h
    · rcases support_add u w h with h|h
      · exact .inr ((Section.mem.mp hu).2 h)
      exact (word.2.2 h).1
    exact .inr ((Section.mem.mp hv).2 h)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Recovering a vertex labelling from the space of cuts -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Matrix Module Function Relations
open scoped Classical

namespace Identify

variable {M : Type} [Fintype M] {n : ℕ} {a b : Edge n → M}

omit [Fintype M] in
/-- Lift each singleton potential and normalize the lifts at one vertex.
The sum of the two endpoint vectors then records the given pair. -/
theorem labels (eq : LinearMap.range (cuts a b) = gradient n) (o : Fin n) :
    ∃ v : Fin n → Bits M, v o = 0 ∧
      ∀ e, v e.val.1 + v e.val.2 = pair (a e) (b e) := by
  have lift (m : M) : ∃ x, difference n x = cuts a b (Pi.single m 1) :=
    eq.le (show cuts a b (Pi.single m 1) ∈ LinearMap.range (cuts a b) from ⟨_,rfl⟩)
  choose x read using lift
  refine ⟨fun i m ↦ x m i + x m o,funext fun _ ↦ double_zero _,?_⟩
  intro e
  funext m
  have h := congrFun (read m) e
  change x m e.val.1 - x m e.val.2 =
    (Pi.single m 1 : Bits M) (a e) + (Pi.single m 1 : Bits M) (b e) at h
  have bit (u : M) : (Pi.single m 1 : Bits M) u = (Pi.single u 1 : Bits M) m := by
    by_cases same : u = m
    · simp [same]
    simp [same,Ne.symm same]
  have cancel : ∀ i j k : ZMod 2, (i+k)+(j+k) = i-j := by decide
  rw [bit,bit] at h
  exact (cancel _ _ _).trans h

theorem nonzero (eq : LinearMap.range (cuts a b) = gradient n) (e : Edge n) :
    pair (a e) (b e) ≠ 0 := by
  obtain ⟨x,read⟩ := eq.ge
    (show difference n (Pi.single e.val.1 1) ∈ gradient n from ⟨_,rfl⟩)
  have h := congrFun read e
  change x (a e) + x (b e) = (Pi.single e.val.1 1 : Bits (Fin n)) e.val.1 -
    (Pi.single e.val.1 1 : Bits (Fin n)) e.val.2 at h
  rw [Pi.single_eq_same,Pi.single_eq_of_ne e.property.ne.symm,sub_zero] at h
  intro zero
  have bad : pair (a e) (b e) ⬝ᵥ x = 0 := by rw [zero,zero_dotProduct]
  rw [pair,add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul,h] at bad
  exact one_ne_zero bad

theorem rank {v : Fin n → Bits M} (inj : Injective v) (big : 5 ≤ n) :
    3 ≤ finrank (ZMod 2) (Terminal.lin (Set.range v)) := by
  let f (i : Fin n) : Terminal.lin (Set.range v) :=
    ⟨v i,Submodule.subset_span (Set.mem_range_self i)⟩
  have le := Fintype.card_le_of_injective f
    (fun _ _ h ↦ inj (congrArg Subtype.val h))
  rw [Fintype.card_fin,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at le
  by_contra! small
  have upper := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_lt_succ small)
  omega

end Identify

theorem identifyClique :
    open Finset Binary Cap Saturation in
    open Block in
    ∀ {M : Type} [Fintype M] (n : ℕ) (a b : Edge n → M), 5 ≤ n →
      LinearMap.range (cuts a b) = gradient n →
      ∃ r : Fin n → M, Injective r ∧ ∀ e, pair (a e) (b e) = pair (r e.val.1) (r e.val.2) := by
  intro M _ n a b big eq
  let o : Fin n := ⟨0,by omega⟩
  obtain ⟨v,zero,edge⟩ := Identify.labels eq o
  have both (i j : Fin n) (lt : i < j) :
      v i + v j ≠ 0 ∧ Terminal.Simple (v i + v j) := by
    let e : Edge n := ⟨(i,j),lt⟩
    have read : v i + v j = pair (a e) (b e) := edge e
    rw [read]
    exact ⟨Identify.nonzero eq e,.inr ⟨_,_,rfl⟩⟩
  have twice (i : Fin n) : v i + v i = 0 := funext fun _ ↦ double_zero _
  have inj : Injective v := by
    intro i j same
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact ((both i j lt).1 (by rw [same,twice])).elim
    · rfl
    exact ((both j i gt).1 (by rw [same,twice])).elim
  have sums (i j : Fin n) : Terminal.Simple (v i + v j) := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (both i j lt).2
    · exact .inl (twice _)
    rw [add_comm]
    exact (both j i gt).2
  have one : ∀ x ∈ Set.range v, Terminal.Simple x := by
    rintro _ ⟨i,rfl⟩
    simpa only [zero,add_zero] using sums i o
  have two : ∀ x ∈ Set.range v, ∀ y ∈ Set.range v, Terminal.Simple (x+y) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact sums i j
  obtain ⟨c,star⟩ := Terminal.star _ one two (Identify.rank inj big)
  choose r label using fun i ↦ star _ (Set.mem_range_self i)
  refine ⟨r,fun i j same ↦ inj (by rw [label,label,same]),?_⟩
  intro e
  rw [← edge,label,label,pair,pair,add_add_add_comm]
  exact (congrArg (fun x ↦ pair (r e.val.1) (r e.val.2) + x) (self_pair c)).trans (add_zero _)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # A model with one connected class per named vertex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem pinModel :
    open Relations Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] (A W : Space E) (P : Set E)
      (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M) (n : ℕ) (q : Edge n → E),
      5 ≤ n → dual W = A ⊓ LinearMap.ker f → Pair.Cells A tag f → Specified W q P →
      Injective (tag ∘ q) → ∃ p r, ClassModel A P tag f q p r := pinModel_of_edges identifyClique edgeWords pinClasses

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Uniform gains along a cycle of doubled and connecting edges -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Function Relations
open scoped Classical

theorem doubleToCycle :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ k m : ℕ, 1 ≤ m → Even m → ∃ n : ℕ, 3 ≤ n ∧
      ∀ {E : Type} [Fintype E] (U : Space E), Doubled U k n →
        ∃ P, DoubledCycle (center U P) m := by
  intro k m pos even
  let W := Bits (Fin k)
  obtain ⟨n,select⟩ :=
    Signed.Normalizing.select (W × W × W × W × W) (Fin m ⊕ Fin 3)
  refine ⟨n,?_,?_⟩
  · obtain ⟨A,_⟩ := select (fun _ _ ↦ 0)
    have le := Fintype.card_le_of_injective A A.injective
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at le
    omega
  intro E _ U doubled
  obtain ⟨h,list,distinct⟩ := doubled
  let color (i j : Fin n) :=
    (h (.inl (i,i)),h (.inr i),h (.inl (j,j)),h (.inl (i,j)),h (.inl (j,i)))
  obtain ⟨l,r,⟨a,d,b,c,e⟩,dis,same⟩ := select color
  let A : Fin m ↪ Fin n := ⟨fun i ↦ l (.inl i),l.injective.comp Sum.inl_injective⟩
  let B : Fin m ↪ Fin n := ⟨fun i ↦ r (.inl i),r.injective.comp Sum.inl_injective⟩
  have values (i j : Fin m) :
      h (.inl (A i,A i)) = a ∧ h (.inr (A i)) = d ∧ h (.inl (B j,B j)) = b ∧
      h (.inl (A i,B j)) = c ∧ h (.inl (B j,A i)) = e := by
    simpa only [color,Prod.mk.injEq] using! same (.inl i) (.inl j)
  have ne : a ≠ d := by
    let i : Fin m := ⟨0,pos⟩
    rw [← (values i i).1,← (values i i).2.1]
    exact distinct _
  exact Doubling.pin pos even A B (fun i j ↦ dis (.inl i) (.inl j)) list a d b c e ne
    (fun i ↦ (values i i).1) (fun i ↦ (values i i).2.1) (fun i ↦ (values i i).2.2.1)
    (fun i j ↦ (values i j).2.2.2.1) (fun i j ↦ (values i j).2.2.2.2)

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # From a matching of additional odd edges to a pattern on the links -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

theorem extraPattern :
    ∀ {M C : Type} [Nonempty M] (T : C → Set M) (R : C → M → ZMod 2 → Prop) (n : ℕ),
      (∀ i, ∀ x ∈ T i, ∃ a, R i x a) → Extra (arms T R) (n+n) →
      ∃ w r, Allowed T R w ∧ RootChoice T r ∧ ∃ (D : Node n → Set M), ∃ J q p,
        Pattern (Wire.source (T := T) (r := r)) Wire.target (Wire.bit w) D J q p := by
  intro M C _ T R n all large
  obtain ⟨p,H,B,sub,simple⟩ := thinExtra _ n large
  obtain ⟨w,r,hw,data⟩ := chooseArms T R all p H B sub simple
  obtain ⟨J,q,pat⟩ := armPattern T H p B w r simple data
  exact ⟨w,r,hw,data.roots,_,J,q,_,pat⟩

theorem noDoubles :
    ∀ D k : ℕ, 2 ≤ D → ∃ n : ℕ, 3 ≤ n ∧
      ∀ {E : Type} [Fintype E] (U : Space E), WithCap D U → Doubled U k n → False := noDoubles_of_cycle doubleToCycle

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Every scalar arm network excludes large extra matchings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

theorem exclusion :
    ∀ D k : ℕ, 2 ≤ D → ∃ s : ℕ, 1 ≤ s ∧
      ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] [Nonempty M] {l : ℕ}
        (U A W : Space E) (Q : Set E) (tag : E → E)
        (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
        (β : Fin k) (σ : E → Bits M) (F : E → Set M),
      WithCap D U → SplitDisplay U Q l tag A W f g → ScalarSystem A tag f g β σ F →
      ¬ Extra (arms (boundary A tag f) (offer σ F)) s := by
  intro D k two
  obtain ⟨n,large,impossible⟩ := noDoubles D k two
  refine ⟨3*n+3*n,by omega,?_⟩
  intro E M _ _ _ _ l U A W Q tag f g β σ F cap disp sys extra
  obtain ⟨w,r,allowed,root,C,J,q,p,pat⟩ :=
    extraPattern _ _ (3*n) (fun i x _ ↦ ⟨σ i x,Or.inl rfl⟩) extra
  obtain ⟨P,h,lists,bits⟩ :=
    armLists U A W Q tag f g β σ F w r disp sys allowed root
  obtain ⟨t,X,double⟩ := tripleMinor _ _ _ h β _ C J q p lists bits pat
  exact impossible _ (pinCap _ D X (pinCap _ D (P t) cap)) double

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # The first common switching in the public display -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

theorem balancedRegion_of_selection (select : (
    ∀ k t s : ℕ, 1 ≤ k → ∃ n : ℕ, 5 ≤ n ∧
      ∀ {M C : Type} [Fintype M] [Fintype C] (T : C → Set M) (R : Set M)
        (H : Fin k → Net (M ⊕ C)) (L : Fin n → Set (M ⊕ C)),
      (∀ i, (T i).ncard ≤ 3) → (∀ i, T i ⊆ R) → (∀ β, Parallel (stars T) (H β)) →
      Full (stars T) L → (∀ β, ¬ Extra (H β) t) →
      ∃ (Y : Set M) (B : Set (M ⊕ C)) (a : Fin s ↪o Fin n),
        Y ⊆ R ∧ Y.ncard ≤ 3*(k*(8*t)) ∧ B ⊆ retained Y ∧ Closed (stars T) (retained Y) B ∧
        (∀ β, ∃ p, Balanced (H β) B p) ∧ (∀ i, L (a i) ⊆ retained Y) ∧
        Full (stars T) (fun i ↦ L (a i) ∩ B))) :
    ∀ D k : ℕ, 2 ≤ D → 1 ≤ k → ∃ z : ℕ, ∀ l s : ℕ, 5 ≤ s → ∃ N : ℕ,
      ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
        (U A W : Space E) (q : Edge n → E) (P : Set E) (tag : E → E)
        (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k)),
      N ≤ n → WithCap D U → Specified U q P → SplitDisplay U (Set.range q) l tag A W f g →
      ∃ (Y : Set M) (B : Set (M ⊕ E)) (a : Fin s ↪o Fin n) (p : M → M) (r : Fin s → M)
        (d : Reading M k), Y.ncard ≤ z ∧ Region A P tag f (q ∘ onEdges a) p r Y B ∧
        SplitDisplay U (Set.range q) l tag A W f (g + d.comp f) ∧
        Cleared A tag f (g + d.comp f) (publicPart B) := by
  intro D k hd hk
  obtain ⟨t,_,no⟩ := exclusion D k hd
  refine ⟨3*(k*(8*t)),?_⟩
  intro l s hs
  obtain ⟨m,hm,pick⟩ := select k t s hk
  obtain ⟨N,thin⟩ := markedSurvival m l k
  refine ⟨N,?_⟩
  intro E M _ _ n U A W q P tag f g hn cap spec disp
  obtain ⟨a,visible,distinct⟩ := thin n hn U W q P tag spec disp.le disp.dist disp.marked
  obtain ⟨p,r,model⟩ :=
    pinModel A W P tag f m _ hm disp.visible disp.cells visible distinct
  let _ : Nonempty M := ⟨r ⟨0,by omega⟩⟩
  let _ : Nonempty E := ⟨q (onEdges a ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩)⟩
  let T := boundary A tag f
  choose σ F sys using scalarSystems U A W _ tag f g disp
  let H (β : Fin k) := arms T (offer (σ β) (F β))
  have parallel (β : Fin k) : Parallel (stars T) (H β) :=
    stars_parallel (fun i x _ ↦ ⟨σ β i x,Or.inl rfl⟩)
  obtain ⟨L,full,align⟩ := classBranches A P tag f _ p r model disp.boundary_small
  obtain ⟨Y,B,b,_,size,sub,cl,bal,safe,cut⟩ :=
    pick T Set.univ H L disp.boundary_small (fun _ ↦ Set.subset_univ _) parallel full
      (fun β ↦ no U A W _ tag f g β _ _ cap disp (sys β))
  have away (i : Fin s) (x : M) (eq : p x = p (r (b i))) : x ∉ Y :=
    fun hit ↦ safe i ((align _ _).mpr eq) ⟨x,hit,rfl⟩
  have ordinary (i : Fin s) (x : M) :
      Sum.inl x ∈ L (b i) ∩ B ↔ x ∈ publicPart B ∧ p x = p (r (b i)) :=
    and_comm.trans (and_congr_right fun _ ↦ align _ _)
  obtain ⟨v,reg⟩ := region_of_model (model.reselect b (r ∘ b) (fun _ ↦ rfl))
    disp.boundary_small hs sub cl away cut (fun _ ↦ Set.inter_subset_right) ordinary
  obtain ⟨d,split,clear⟩ := clearRegion U A W _ tag f g Y B σ F disp sub cl sys bal
  exact ⟨Y,B,b.trans a,p,v,d,size,reg,split,clear⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # A bounded matching also for optional through gains

A two-contact cell now needs just one elementary folded word.
There is no need to combine three different sections. We give the
same list three times to the common forest theorem.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

theorem throughExclusion :
    ∀ D k : ℕ, 2 ≤ D → ∃ s : ℕ, 1 ≤ s ∧
      ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] [Nonempty M] {l : ℕ}
        (U A W : Space E) (Q : Set E) (tag : E → E)
        (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
        (R O : Set M) (β : Fin k),
      WithCap D U → SplitDisplay U Q l tag A W f g → Cleared A tag f g R →
      Disjoint R O → SeparateEnds (boundary A tag f) R O →
      ¬ Extra (arms (inners (boundary A tag f) R) (ThroughBit A tag f g R O β)) s := by
  intro D k two
  obtain ⟨n,large,impossible⟩ := noDoubles D k two
  refine ⟨3*n+3*n,by omega,?_⟩
  intro E M _ _ _ _ l U A W Q tag f g R O β cap disp clear dis sep extra
  obtain ⟨w,r,allowed,root,C,J,q,p,pat⟩ :=
    extraPattern _ _ (3*n) (fun _ _ _ ↦ ⟨0,Or.inl rfl⟩) extra
  choose h P slot rel bits using throughSlots U A W Q tag f g R O β r w disp clear dis root allowed
  have eq : dual U = A ⊓ LinearMap.ker f ⊓ LinearMap.ker g := by rw [disp.extra,disp.visible]
  obtain ⟨X,list⟩ := foldList U A tag f g R O r h eq disp.cells.1 sep
    (fun i ↦ ⟨_,_,rel i⟩)
  let c (z : Wire (inners (boundary A tag f) R) r) := h z.val.1 z.target
  have sum (z) : ∑ _ : Fin 3, c z β = Wire.bit w z := by
    rw [Fin.sum_univ_three,CharTwo.add_self_eq_zero,zero_add]
    exact bits _ _ z.property.1 z.property.2
  obtain ⟨_,V,double⟩ := tripleMinor (fun _ ↦ center U X) _ _ (fun _ ↦ c) β _ C J q p
    (fun _ ↦ list) sum pat
  exact impossible _ (pinCap _ D V (pinCap _ D X cap)) double

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Stability of zero through gains on smaller regions -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function

variable {E M : Type} {k : ℕ} {A : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R R' Y Y' : Set M} {i : E}

theorem Cleared.mono (clear : Cleared A tag f g R) (sub : R' ⊆ R) :
    Cleared A tag f g R' :=
  ⟨fun i u hu v hv ↦ clear.through i u (sub hu) v (sub hv),
    fun i hit inside ↦ clear.whole i hit (inside.trans sub)⟩

/-- With a contact outside the old region, two surviving contacts exhaust
the portion of the boundary in the old region. -/
private theorem retained_pair [Fintype M] {T : Set M} {u v : M}
    (small : T.ncard ≤ 3) (outside : ¬ T ⊆ R) (sub : R' ⊆ R)
    (hu : u ∈ R') (hv : v ∈ R') (ne : u ≠ v) (tu : u ∈ T) (tv : v ∈ T) :
    T ∩ R ⊆ R' := by
  have lt := Set.ncard_lt_ncard (show T ∩ R ⊂ T from
    ⟨Set.inter_subset_left,fun h ↦ outside (fun _ hx ↦ (h hx).2)⟩)
  have pair : ({u,v} : Set M) ⊆ T ∩ R :=
    Set.insert_subset ⟨tu,sub hu⟩ (Set.singleton_subset_iff.mpr ⟨tv,sub hv⟩)
  have eq := Set.eq_of_subset_of_ncard_le pair (by rw [Set.ncard_pair ne]; omega)
  exact eq.symm.subset.trans (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv))

/-- No new equation excludes a word of this folded private space. -/
private theorem include_fold (keep : boundary A tag f i ∩ R ⊆ R') (grow : Y ⊆ Y') :
    privateSpace (fold A f (R ∪ Y)ᶜ) tag i ≤ privateSpace (fold A f (R' ∪ Y')ᶜ) tag i := by
  intro x hx
  refine ⟨⟨hx.1.1,LinearMap.mem_ker.mpr ?_⟩,hx.2⟩
  funext v
  change f x v = 0
  by_contra nz
  have live : v.val ∈ boundary A tag f i := ⟨_,⟨x,ThroughSlots.old hx,rfl⟩,nz⟩
  have out : v.val ∈ (R ∪ Y)ᶜ := by
    rintro (hr | hy)
    · exact v.property (.inl (keep ⟨live,hr⟩))
    exact v.property (.inr (grow hy))
  exact nz (congrFun (LinearMap.mem_ker.mp hx.1.2) ⟨v.val,out⟩)

theorem stableThrough :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k : ℕ}
      (A : Space E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y R' Y' : Set M),
      (∀ i, (boundary A tag f i).ncard ≤ 3) → Cleared A tag f g R →
      R' ⊆ R → Y ⊆ Y' → (∀ i, ∀ u ∈ R', ∀ v ∈ R', u ≠ v → ∀ x,
        Pair.Elementary (privateSpace (fold A f (R ∪ Y)ᶜ) tag i) x → f x = pair u v →
          g x = 0) → NoThroughGain A tag f g R' Y' := by
  intro E M _ _ k A tag f g R Y R' Y' small clear sub grow test i u hu v hv ne x elem eq
  obtain ⟨tu,tv⟩ := ThroughSlots.ends elem.1 eq ne
  have hx := ThroughSlots.old elem.1
  by_cases inside : boundary A tag f i ⊆ R
  · exact clear.whole i ⟨u,tu⟩ inside x hx
  have keep := retained_pair (small i) inside sub hu hv ne tu tv
  have dis : Disjoint R (R ∪ Y)ᶜ :=
    Set.disjoint_left.mpr fun _ hr ho ↦ ho (.inl hr)
  exact test i u hu v hv ne x
    ⟨ThroughSlots.keep hx eq dis (sub hu) (sub hv),elem.2.1,
      fun y hy ↦ elem.2.2 y (include_fold keep grow hy)⟩ eq

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # An unrestricted mark space gives a pair map on physical words -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Matrix Module Binary Function Relations
open scoped Classical

namespace FreeRead

variable {E T : Type} [Fintype E] [Fintype T]

/-- Evaluate a physical word on a chosen lift of each unit mark. -/
def reading (r : T → Bits (E ⊕ T)) : Bits E →ₗ[ZMod 2] Bits T where
  toFun w i := w ⬝ᵥ phys E T (r i)
  map_add' _ _ := funext fun _ ↦ add_dotProduct _ _ _
  map_smul' _ _ := funext fun _ ↦ smul_dotProduct _ _ _

theorem mapping (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits T)
    (simple : ∀ x, Pair.Elementary X x → ∃ i j, f x = pair i j) :
    Pair.Mapping X f := by
  constructor
  · let g := (parity (Set.univ : Set T)).comp f
    have sub : X ≤ LinearMap.ker g := by
      refine (span_elementary X).trans (Submodule.span_le.mpr ?_)
      intro x hx
      obtain ⟨i,j,eq⟩ := simple _ hx
      apply LinearMap.mem_ker.mpr
      change parity Set.univ (f x) = 0
      rw [eq,pair,map_add,parity_single,parity_single]
      simp [double_zero]
    intro x hx
    simpa [g,parity] using LinearMap.mem_ker.mp (sub hx)
  intro x hx
  obtain ⟨i,j,eq⟩ := simple _ hx
  rw [eq,Nat.card_coe_set_eq]
  by_cases ne : i = j
  · simp [ne,self_pair]
  rw [support_pair ne,Set.ncard_pair ne]

end FreeRead

theorem freeMap :
    open Finset Cap Saturation in
    open Block in
    ∀ {E T : Type} [Fintype E] [Fintype T] (B : Relations.Rel E T),
      B.map (marks E T) = ⊤ → SimpleWords B →
      ∃ f : Bits E →ₗ[ZMod 2] Bits T, Pair.Mapping (insideWords B) f ∧
        dual (B.map (phys E T)) = insideWords B ⊓ LinearMap.ker f := by
  intro E T _ _ B full simple
  have lift (i : T) : ∃ z ∈ B, marks E T z = Pi.single i 1 := by
    have h : Pi.single i 1 ∈ B.map (marks E T) := by rw [full]; trivial
    exact h
  choose r mem value using lift
  let f := FreeRead.reading r
  have read (w) (i) : f w i = w ⬝ᵥ phys E T (r i) := rfl
  refine ⟨f,FreeRead.mapping _ _ ?_,?_⟩
  · intro w hw
    obtain ⟨i,j,eq⟩ := simple w hw
    refine ⟨i,j,?_⟩
    funext t
    rw [read,eq _ (mem t)]
    change marks E T (r t) i + marks E T (r t) j = pair i j t
    rw [value]
    simp only [pair,Pi.add_apply,Pi.single_apply,eq_comm]
  ext w
  constructor
  · intro hw
    have zero (z) (hz : z ∈ B) : w ⬝ᵥ phys E T z = 0 :=
      (dotProduct_comm _ _).trans (mem_dual.mp hw _ ⟨z,hz,rfl⟩)
    exact ⟨(mem_insideWords _ _).mpr (fun z hz _ ↦ zero z hz),
      LinearMap.mem_ker.mpr (funext fun i ↦ zero _ (mem i))⟩
  rintro ⟨⟨y,hy,rfl⟩,kill⟩
  have mark : marks E T y = 0 := by
    funext i
    have eq := mem_dual.mp hy _ (mem i)
    have zero := congrFun (LinearMap.mem_ker.mp kill) i
    rw [read,Pi.zero_apply] at zero
    rw [Vertices.split,dotProduct_comm (phys E T (r i)),zero,zero_add,value,
      single_dotProduct,one_mul] at eq
    exact eq
  apply mem_dual.mpr
  rintro _ ⟨z,hz,rfl⟩
  have eq := mem_dual.mp hy z hz
  rwa [Vertices.split,mark,dotProduct_zero,add_zero] at eq

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Bounding the cost of changing the interior relation -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Matrix Module Binary Relations
open scoped Classical

namespace Stitch

variable {E T V : Type} [Fintype E]

abbrev Triple (E T V : Type) := Bits (E ⊕ T) × Bits E × Bits V

def output (E T V : Type) : Triple E T V →ₗ[ZMod 2] Bits E :=
  (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)

private theorem zero (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V) :
    Fits I X a c 0 0 0 := by
  refine ⟨fun _ _ ↦ rfl,fun y _ ↦ ?_⟩
  have empty (j : T ⊕ V) : Sum.elim (marks E T 0) (0 : Bits V) j = 0 := by
    cases j <;> rfl
  rw [empty,empty,dotProduct_zero,add_zero]

/-- The fitting conditions form a fixed subspace, independent of which
interior relation is imposed on the first coordinate. -/
def constraints (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V) :
    Submodule (ZMod 2) (Triple E T V) where
  carrier := {u | Fits I X a c u.2.1 u.1 u.2.2}
  zero_mem' := zero I X a c
  add_mem' := by
    rintro ⟨z,x,v⟩ ⟨w,y,u⟩ ⟨eq,check⟩ ⟨eq',check'⟩
    change Fits I X a c (x+y) (z+w) (v+u)
    refine ⟨fun i hi ↦ congrArg₂ (· + ·) (eq hi) (eq' hi),?_⟩
    have add (j : T ⊕ V) : Sum.elim (marks E T (z+w)) (v+u) j =
        Sum.elim (marks E T z) v j + Sum.elim (marks E T w) u j := by
      cases j <;> rfl
    intro r hr
    rw [dotProduct_add,check r hr,check' r hr,add,add,add_add_add_comm]
  smul_mem' := by
    intro b u hu
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) b with rfl|rfl
    · rw [zero_smul]
      exact zero I X a c
    rw [one_smul]
    exact hu

theorem projected (W : Space E) (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
    (B : Relations.Rel E T) (rows : ∀ x, x ∈ W ↔ Stitched I X a c B x) :
    W = ((B.prod ⊤) ⊓ constraints I X a c).map (output E T V) := by
  ext x
  rw [rows]
  constructor
  · rintro ⟨z,hz,v,fit⟩
    exact ⟨(z,x,v),⟨⟨hz,trivial⟩,fit⟩,rfl⟩
  rintro ⟨⟨z,y,v⟩,⟨⟨hz,_⟩,fit⟩,rfl⟩
  exact ⟨z,hz,v,fit⟩

end Stitch

theorem seamCost :
    open Finset Function Cap Saturation in
    open Block in
    ∀ {E T V : Type} [Fintype E] [Fintype T] [Fintype V] {b : ℕ}
      (U W : Space E) (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
      (B H : Relations.Rel E T), Seam U I X a c B → H ≤ B →
      finrank (ZMod 2) B ≤ finrank (ZMod 2) H + b →
      (∀ x, x ∈ W ↔ Stitched I X a c H x) → W ≤ U ∧ distance U W ≤ b := by
  intro E T V _ _ _ b U W I X a c B H seam le cost rows
  constructor
  · intro x hx
    obtain ⟨z,hz,v,fit⟩ := (rows x).mp hx
    exact (seam.rows x).mpr ⟨z,le hz,v,fit⟩
  rw [Stitch.projected U I X a c B seam.rows,Stitch.projected W I X a c H rows]
  refine (distance_map_le _ _ _).trans ((distance_inf_le _ _ _).trans ?_)
  rw [distance_prod_right,distance_comm,distance_of_le le]
  omega

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # The repaired parents with fresh exterior potentials -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

theorem pasteRepair :
    ∀ {E T V : Type} [Fintype E] [Fintype T] [Fintype V] {b : ℕ}
      (U : Space E) (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
      (B H : Relations.Rel E T) (p : T → T),
      Seam U I X a c B → H ≤ B → Keyed H p →
      finrank (ZMod 2) B ≤ finrank (ZMod 2) H + b →
      ∃ (W : Space E) (f : Bits E →ₗ[ZMod 2] Bits (T ⊕ V)),
        W ≤ U ∧ distance U W ≤ b ∧
        let A := center (insideWords H) Iᶜ ⊔ X
        dual W = A ⊓ LinearMap.ker f ∧ Pair.Mapping A f := by
  intro E T V _ _ _ b U I X a c B H p seam sub keyed loss
  obtain ⟨L,eq,top,words,pairs⟩ := seamRelation U I X a c B H p seam sub keyed
  obtain ⟨le,near⟩ := seamCost U _ I X a c B H seam sub loss eq
  obtain ⟨f,map,dual⟩ := freeMap L top pairs
  rw [words] at map dual
  exact ⟨_,f,le,near,dual,map⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

end
