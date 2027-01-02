import GroupOptimization.DeltaModularIP.Shared.Clique.Spokes
import GroupOptimization.DeltaModularIP.Shared.Minimum.ShoreAndMinimumAssembly

/-! # Separating the two clique cases of the distance theorem -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Binary Cap Saturation

theorem cases_iff :
    open Triangular in
    BoundedDistance ↔ Present ∧ Excluded := by
  constructor
  · intro h
    constructor
    · intro D g hD _ _
      obtain ⟨a,ha⟩ := h D (by omega)
      exact ⟨5,a,le_rfl,fun L hL _ _ ↦ ha L (rho_le_iff.mp hL)⟩
    · intro D p g hD _ _ _
      obtain ⟨a,ha⟩ := h D (by omega)
      exact ⟨a,fun L hL _ _ _ ↦ ha L (rho_le_iff.mp hL)⟩
  · rintro ⟨present,excluded⟩
    by_contra h
    obtain ⟨D,g,hD,hg,hp,hf⟩ := Minimum.obstructionFamily h
    obtain ⟨p,a,hp',ha⟩ := present D g hD hg hp
    obtain ⟨b,hb⟩ := excluded D p g hD hp' hg hp
    obtain ⟨ι,i,L,hL,hU⟩ := hf (a+b+1)
    obtain ⟨hd,_,hc⟩ := hU (modTwo L) (by simp)
    change a + b + 1 ≤ d₂ L at hd
    have h₁ : ¬ HasMinor (modTwo L) (gradient p) :=
      fun hm ↦ absurd (ha L hL.1 hc hm) (by omega)
    have h₂ : ¬ HasMinor (dual (modTwo L)) (gradient p) := by
      intro hm
      have := ha (dual L) (by rw [rho_dual]; exact hL.1)
        (by rw [modTwo_dual]; exact hc.dual) (by rwa [modTwo_dual])
      rw [d₂_dual] at this
      omega
    have := hb L hL.1 hc h₁ h₂
    omega

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # A folded elementary word with two visible contacts is an old-cell traversal -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.VisibleComponents

open Relations Function

variable {E M : Type} {k l : ℕ} {A U W : Space E} {Q : Set E} {tag t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y : Set M} {i j : E} {x : Bits E} {u v : M}

theorem project (split : Independent A tag) (j : E) (hx : x ∈ A) :
    (tag ⁻¹' {j}).indicator x ∈ privateSpace A tag j :=
  Pair.mem_onSet.mpr ⟨split {j} x hx,Set.support_indicator_subset ..⟩

variable [Fintype E] [Fintype M]

/-- Any two distinct nonzero entries already specify the trace of a private word. -/
theorem trace (disp : SplitDisplay U Q l tag A W f g) (hx : x ∈ privateSpace A tag j)
    (ne : u ≠ v) (hu : f x u ≠ 0) (hv : f x v ≠ 0) : f x = pair u v := by
  have hit : (boundary A tag f j).Nonempty := ⟨u,_,⟨x,hx,rfl⟩,hu⟩
  obtain ⟨comp,small,even⟩ := disp.local_data j (boundary_fiber hit)
  obtain ⟨a,_,b,_,ab,eq⟩ := (contactPairs A _ comp f even small).2.1 x hx
    (fun zero ↦ hu (congrFun zero u))
  have sub : {u,v} ⊆ support (f x) := Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
  apply bits_equal
  rw [support_pair ne]
  exact (Set.eq_of_subset_of_ncard_le sub
    (by rw [eq,support_pair ab,Set.ncard_pair ab,Set.ncard_pair ne])).symm

theorem traversal (disp : SplitDisplay U Q l tag A W f g)
    (focus : Focused (boundary A tag f) tag t R)
    (through : NoThroughGain A tag f g R Y)
    (elem : Pair.Elementary (privateSpace (fold A f (R ∪ Y)ᶜ) t i) x)
    (hu : u ∈ R) (hv : v ∈ R) (ne : u ≠ v) (nu : f x u ≠ 0) (nv : f x v ≠ 0) :
    f x = pair u v ∧ g x = 0 := by
  let X := fold A f (R ∪ Y)ᶜ
  have many : (sees X t f R i).Nontrivial :=
    ⟨u,⟨⟨_,⟨x,elem.1,rfl⟩,nu⟩,hu⟩,v,⟨⟨_,⟨x,elem.1,rfl⟩,nv⟩,hv⟩,ne⟩
  obtain ⟨j,_,_,same⟩ := findPrimary A X tag t f R inf_le_left disp.cells.1 focus i many
  let y := (tag ⁻¹' {j}).indicator x
  have hy : y ∈ privateSpace A tag j := project disp.cells.1 j elem.1.1.1
  have eq : f y = pair u v := trace disp hy ne
    (fun h ↦ nu ((same x elem.1 u hu).trans h)) (fun h ↦ nv ((same x elem.1 v hv).trans h))
  have dis : Disjoint R (R ∪ Y)ᶜ := Set.disjoint_left.mpr fun _ hr out ↦ out (.inl hr)
  have keep : y ∈ privateSpace X tag j := ThroughSlots.keep hy eq dis hu hv
  have whole : Pair.Elementary X x := Pair.elementary_of_onSet (S := t ⁻¹' {i}) elem
  have sub : support y ⊆ support x := by
    intro e he
    have inside := (Pair.mem_onSet.mp hy).2 he
    exact fun zero ↦ he ((Set.indicator_of_mem inside x).trans zero)
  have nz : y ≠ 0 := fun zero ↦ ScalarChoices.nonzero ne (by rw [← eq,zero,map_zero])
  have iden : x = y := bits_equal (Set.Subset.antisymm (whole.2.2 _ keep.1 nz sub) sub)
  have old : Pair.Elementary (privateSpace X tag j) x :=
    ⟨iden.symm ▸ keep,whole.2.1,fun z hz ↦ whole.2.2 z hz.1⟩
  have read := (congrArg f iden).trans eq
  exact ⟨read,through j u hu v hv ne x old read⟩

end GroupOptimization.DeltaModularIP.Shared.Clique.VisibleComponents

/-! # Visibility of the folded components -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Function

namespace VisibleComponents

variable {E M : Type} {A : Space E} {tag t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {R Y : Set M} {i j : E}

/-- The indicator of an old cell that has no exterior contact preserves the fold.
By minimality, a component meeting this cell stays inside it. -/
theorem contained (split : Independent A tag) (sub : boundary A tag f j ⊆ R)
    (pieces : Pieces (fold A f (R ∪ Y)ᶜ) t) (hit : ∃ e, t e = i ∧ tag e = j) :
    t ⁻¹' {i} ⊆ tag ⁻¹' {j} := by
  obtain ⟨e,rfl,rfl⟩ := hit
  let X := fold A f (R ∪ Y)ᶜ
  let D := tag ⁻¹' {tag e}
  let S := t ⁻¹' {t e}
  have closed : ClosedOn X D := by
    intro y hy
    have old := project split (tag e) hy.1
    refine ⟨old.1,LinearMap.mem_ker.mpr ?_⟩
    funext u
    change f (D.indicator y) u = 0
    by_contra nz
    exact u.property (.inl (sub ⟨_,⟨_,old,rfl⟩,nz⟩))
  have both : ClosedOn X (S ∩ D) := by
    intro y hy
    have eq : (S ∩ D).indicator y = S.indicator (D.indicator y) := by
      funext z
      by_cases hz : z ∈ S <;> by_cases hd : z ∈ D <;> simp [hz,hd]
    rw [eq]
    exact pieces.1 {t e} _ (closed y hy)
  have eq := (pieces.2 e).2.2 (S ∩ D) Set.inter_subset_left ⟨e,rfl,rfl⟩ both
  exact eq.symm.subset.trans Set.inter_subset_right

end VisibleComponents

open VisibleComponents in
theorem visibleComponents :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k l : ℕ}
      (U A W : Space E) (Q : Set E) (tag t : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
      (R Y : Set M), SplitDisplay U Q l tag A W f g → Disjoint R Y →
      Cleared A tag f g R → NoThroughGain A tag f g R Y →
      Pieces (fold A f (R ∪ Y)ᶜ) t → Focused (boundary A tag f) tag t R →
      Visible (fold A f (R ∪ Y)ᶜ) t f g R Y := by
  intro E M _ _ k l U A W Q tag t f g R Y disp dis clear through pieces focus
  let X := fold A f (R ∪ Y)ᶜ
  refine ⟨pieces,dis,?_,fun x hx ↦ disp.cells.2.1 x hx.1,?_,?_,?_⟩
  · intro x hx u hu
    by_contra out
    exact hu (congrFun (LinearMap.mem_ker.mp hx.2) ⟨u,out⟩)
  · intro i
    rcases (sees X t f R i).subsingleton_or_nontrivial with small | many
    · exact (Set.ncard_le_one_iff_subsingleton.mpr small).trans (by decide)
    obtain ⟨j,_,sub,_⟩ := findPrimary A X tag t f R inf_le_left disp.cells.1 focus i many
    exact (Set.ncard_le_ncard (sub.trans Set.inter_subset_left)).trans (disp.boundary_small j)
  · intro i x elem u hu v hv ne nu nv
    exact traversal disp focus through elem hu hv ne nu nv
  intro i many x hx
  have rich : (sees X t f R i).Nontrivial :=
    (sees X t f R i).subsingleton_or_nontrivial.resolve_left
      (fun h ↦ (show 1 < 3 by decide).not_ge (many.trans (Set.ncard_le_one_iff_subsingleton.mpr h)))
  obtain ⟨j,parent,sub,_⟩ := findPrimary A X tag t f R inf_le_left disp.cells.1 focus i rich
  have eq := Set.eq_of_subset_of_ncard_le (sub.trans Set.inter_subset_left)
    ((disp.boundary_small j).trans many)
  have inside : boundary A tag f j ⊆ R := eq.symm.subset.trans Set.inter_subset_right
  have inc := contained disp.cells.1 inside pieces parent.1
  have old : x ∈ privateSpace A tag j :=
    Pair.mem_onSet.mpr ⟨hx.1.1,(Pair.mem_onSet.mp hx).2.trans inc⟩
  exact ⟨fun _ h ↦ inside ⟨_,⟨_,old,rfl⟩,h⟩,
    clear.whole j (eq ▸ rich.nonempty) inside x old⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Locating the surviving contacts of one old cell -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.OldCenters

open Relations Function
open scoped Classical

variable {E M : Type} {A : Space E} {tag t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {O R : Set M} {i e : E}

/-- If all contacts survive, the old cell remains a single piece of any
independent partition of the folded space. -/
theorem whole (comp : Component A (tag ⁻¹' {i})) (sub : boundary A tag f i ⊆ R)
    (dis : Disjoint R O) (pieces : Pieces (fold A f O) t) (he : tag e = i) :
    boundary A tag f i ⊆ boundary (fold A f O) t f (t e) := by
  let S := tag ⁻¹' {i}
  let D := t ⁻¹' {t e}
  have keep (x) (hx : x ∈ privateSpace A tag i) : x ∈ fold A f O := by
    refine ⟨hx.1,LinearMap.mem_ker.mpr ?_⟩
    funext v
    change f x v = 0
    by_contra nz
    exact Set.disjoint_left.mp dis (sub ⟨_,⟨x,hx,rfl⟩,nz⟩) v.property
  have closed : ClosedOn A (S ∩ D) := by
    intro x hx
    have cut : S.indicator x ∈ privateSpace A tag i :=
      Wing.mem_center_iff.mpr ⟨comp.2.1 _ hx,fun _ out ↦ Set.indicator_of_notMem out x⟩
    have eq : (S ∩ D).indicator x = D.indicator (S.indicator x) := by
      funext j
      by_cases hj : j ∈ D <;> simp [Set.indicator,hj]
    rw [eq]
    exact (pieces.1 {t e} _ (keep _ cut)).1
  have eq := comp.2.2 _ Set.inter_subset_left ⟨e,he,rfl⟩ closed
  have inside : S ⊆ D := eq.symm.subset.trans Set.inter_subset_right
  rintro v ⟨y,⟨x,hx,fx⟩,nz⟩
  have mem : x ∈ privateSpace (fold A f O) t (t e) :=
    Pair.mem_onSet.mpr ⟨keep _ hx,(Pair.mem_onSet.mp hx).2.trans inside⟩
  exact ⟨y,⟨x,mem,fx⟩,nz⟩

theorem locate [Fintype E] [Fintype M] {U W : Space E} {k l : ℕ}
    {Q : Set E} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    (disp : SplitDisplay U Q l tag A W f g) (dis : Disjoint R O)
    (pieces : Pieces (fold A f O) t) (active : (boundary A tag f i ∩ R).Nontrivial) :
    ∃ e, tag e = i ∧ boundary A tag f i ∩ R ⊆ sees (fold A f O) t f R (t e) := by
  obtain ⟨u,hu,v,hv,ne⟩ := active
  have some := boundary_fiber (show (boundary A tag f i).Nonempty from ⟨u,hu.1⟩)
  obtain ⟨comp,small,even⟩ := disp.local_data i some
  by_cases sub : boundary A tag f i ⊆ R
  · obtain ⟨e,he⟩ := some
    exact ⟨e,he,Set.inter_subset_inter (whole comp sub dis pieces he) Set.Subset.rfl⟩
  have lt := Set.ncard_lt_ncard (show boundary A tag f i ∩ R ⊂ boundary A tag f i from
    ⟨Set.inter_subset_left,fun back ↦ sub (fun _ hx ↦ (back hx).2)⟩)
  have pairSub : ({u,v} : Set M) ⊆ boundary A tag f i ∩ R :=
    Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
  have eq := Set.eq_of_subset_of_ncard_le pairSub (by rw [Set.ncard_pair ne]; omega)
  obtain ⟨x,elem,fx⟩ := (contactPairs A _ comp f even small).2.2 u hu.1 v hv.1 ne
  have keep := ThroughSlots.keep (tag := tag) (i := i) elem.1 fx dis hu.2 hv.2
  have old : Pair.Elementary A x := Pair.elementary_of_onSet elem
  have new : Pair.Elementary (fold A f O) x :=
    ⟨keep.1,old.2.1,fun y hy ↦ old.2.2 y hy.1⟩
  obtain ⟨j,supp⟩ := new.one_cell pieces.1
  obtain ⟨e,hit⟩ := Function.ne_iff.mp new.2.1
  have mem : x ∈ privateSpace (fold A f O) t j := Pair.mem_onSet.mpr ⟨keep.1,supp⟩
  refine ⟨e,(Pair.mem_onSet.mp elem.1).2 hit,?_⟩
  rw [show t e = j from supp hit]
  intro a ha
  exact ⟨⟨_,⟨x,mem,fx⟩,show a ∈ support (pair u v) by rw [support_pair ne,eq]; exact ha⟩,ha.2⟩

end GroupOptimization.DeltaModularIP.Shared.Clique.OldCenters

/-! # Distinct representatives for active old centers -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

theorem oldCenters :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block Signed in
    ∀ {E M : Type} [Fintype E] [Fintype M] {k l : ℕ}
      (U A W : Space E) (Q : Set E) (tag t : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
      (R O : Set M), SplitDisplay U Q l tag A W f g → Disjoint R O →
      Pieces (fold A f O) t → Focused (boundary A tag f) tag t R →
      Represents (inners (boundary A tag f) R) (sees (fold A f O) t f R) := by
  classical
  intro E M _ _ k l U A W Q tag t f g R O disp dis pieces focus
  let T := boundary A tag f
  let H := sees (fold A f O) t f R
  have each (i : E) : ∃ e, (T i ∩ R).Nontrivial → tag e = i ∧ T i ∩ R ⊆ H (t e) := by
    by_cases active : (T i ∩ R).Nontrivial
    · obtain ⟨e,he,sub⟩ := OldCenters.locate disp dis pieces active
      exact ⟨e,fun _ ↦ ⟨he,sub⟩⟩
    exact ⟨i,fun h ↦ (active h).elim⟩
  choose e spec using each
  let φ (i : E) := if (T i ∩ R).Nontrivial then t (e i) else i
  have active (i) (h : (inners T R i).Nonempty) : (T i ∩ R).Nontrivial := by
    by_contra no
    simp [inners,no] at h
  refine ⟨φ,?_,?_⟩
  · intro i hi j hj eq
    have ai := active i hi
    have aj := active j hj
    have same : t (e i) = t (e j) := by simpa [φ,ai,aj] using eq
    obtain ⟨u,hu⟩ := ai.nonempty
    obtain ⟨v,hv,ne⟩ := aj.exists_ne u
    rw [← (spec i ai).1,← (spec j aj).1]
    exact focus _ _ same u (by rw [(spec i ai).1]; exact hu)
      v (by rw [(spec j aj).1]; exact hv) ne.symm
  intro i hi
  have a := active i hi
  change inners T R i ⊆ H (φ i)
  rw [inners,ite_eq_left a,show φ i = t (e i) from ite_eq_left a]
  exact (spec i a).2

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Representing individual terminal evaluations on the sample -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique.RestoreTerminals

open Relations Replication Function
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {a : Set M} {p : a → a}
    {H : Relations.Rel E M}

/-- The physical unit word of a terminal pair already has minimal support. -/
theorem unit {i j : M} {e : E}
    (edge : ∀ x ∈ H, x (.inl e) = x (.inr i) + x (.inr j)) :
    Pair.Elementary (insideWords H) (Pi.single e 1) := by
  have live : (Pi.single e 1 : Bits E) e ≠ 0 := by simp
  refine ⟨(mem_insideWords _ _).mpr ?_,fun eq ↦ live (congrFun eq e),?_⟩
  · intro x hx zero
    have left : x (.inr i) = 0 := congrFun zero i
    have right : x (.inr j) = 0 := congrFun zero j
    rw [single_dotProduct,one_mul]
    exact (edge x hx).trans (by rw [left,right,zero_add])
  · intro y _ ne sub
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
    have only (u : E) (hu : u ∈ support (Pi.single e (1 : ZMod 2))) : u = e :=
      by_contra fun diff ↦ hu (Pi.single_eq_of_ne diff _)
    intro u hu
    rw [only u hu,← only k (sub hk)]
    exact hk

theorem lift (sampled : Sampled H a p) (v : Bits a) :
    ∃ x ∈ H, sample E a x = read (ZMod 2) p v := by
  have mem : read (ZMod 2) p v ∈ copies ⊤ p := ⟨v,Submodule.mem_top,rfl⟩
  rw [← sampled.1] at mem
  exact mem

/-- After composing with the replication map, each terminal is a linear
functional of freely chosen potentials on the sample. -/
theorem represent (sampled : Sampled H a p) (pairs : SamplePairs H a)
    (complete : ∀ i j : M, i ≠ j → ∃ e : E, ∀ x ∈ H, x (.inl e) = x (.inr i) + x (.inr j))
    (i : M) : ∃ j : a, ∀ x ∈ H, x (.inr i) = x (.inr j.val) := by
  by_cases mem : i ∈ a
  · exact ⟨⟨i,mem⟩,fun _ _ ↦ rfl⟩
  let eval : Bits (E ⊕ M) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj (.inr i)
  have kill (x) (hx : x ∈ H) (zero : sample E a x = 0) : eval x = 0 :=
    congrFun (sampled.2.1 x hx zero) i
  obtain ⟨σ,dot⟩ := Scalar.potential kill
  let h := (dotProductBilin (ZMod 2) (ZMod 2) σ).comp (read (ZMod 2) p)
  have value (v : Bits a) (x) (hx : x ∈ H) (eq : sample E a x = read (ZMod 2) p v) :
      h v = x (.inr i) := by
    change σ ⬝ᵥ read (ZMod 2) p v = eval x
    rw [dot x hx,eq,dotProduct_comm]
  have test (j : a) : ∃ b c, ∀ v, h v + v (p j) = v (p b) + v (p c) := by
    obtain ⟨e,edge⟩ := complete i j.val (fun eq ↦ mem (eq.symm ▸ j.property))
    obtain ⟨b,c,hbc⟩ := pairs _ (unit edge)
    refine ⟨b,c,fun v ↦ ?_⟩
    obtain ⟨x,hx,eq⟩ := lift sampled v
    have atSample (u : a) : v (p u) = x (.inr u.val) := congrFun eq.symm u
    rw [value v x hx eq,atSample,atSample,atSample,← hbc x hx,single_dotProduct,one_mul]
    exact (edge x hx).symm
  obtain ⟨j,rep⟩ := anchor p h sampled.2.2 test
  refine ⟨j,fun x hx ↦ ?_⟩
  have image : sample E a x ∈ copies ⊤ p :=
    sampled.1 ▸ (show sample E a x ∈ H.map (sample E a) from ⟨x,hx,rfl⟩)
  obtain ⟨v,_,eq⟩ := image
  exact (value v x hx eq.symm).symm.trans ((rep v).trans (congrFun eq j))

end GroupOptimization.DeltaModularIP.Shared.Clique.RestoreTerminals

/-! # Restoring all terminal labels after repairing a sample -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Relations Replication Function
open scoped Classical

theorem restoreTerminals :
    open Finset Matrix Module Binary Cap Saturation in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (H : Relations.Rel E M)
      (a : Set M) (p : a → a), Sampled H a p → SamplePairs H a →
      (∀ i j : M, i ≠ j → ∃ e : E, ∀ x ∈ H, x (.inl e) = x (.inr i) + x (.inr j)) →
      ∃ r : M → M, Keyed H r := by
  intro E M _ _ H a p sampled pairs complete
  choose j rep using RestoreTerminals.represent sampled pairs complete
  let r : M → M := fun i ↦ (p (j i)).val
  refine ⟨r,le_antisymm ?_ ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have image : sample E a x ∈ copies ⊤ p := by
      rw [← sampled.1]
      exact ⟨x,hx,rfl⟩
    obtain ⟨v,_,eq⟩ := image
    refine ⟨extend Subtype.val v 0,Submodule.mem_top,funext fun i ↦ ?_⟩
    change extend Subtype.val v 0 (p (j i)).val = x (.inr i)
    rw [Subtype.val_injective.extend_apply,rep i x hx]
    exact congrFun eq (j i)
  · rintro _ ⟨v,_,rfl⟩
    obtain ⟨x,hx,eq⟩ := RestoreTerminals.lift sampled (v ∘ Subtype.val)
    exact ⟨x,hx,funext fun i ↦ (rep i x hx).trans (congrFun eq (j i))⟩
  intro w elem
  obtain ⟨u,v,readPair⟩ := pairs w elem
  exact ⟨u.val,v.val,readPair⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

/-! # Repair an independent sample and restore every terminal -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem terminalRepair :
    open Relations Block in
    ∀ D b, RepairAt D b → ∀ {E M : Type} [Fintype E] [Fintype M]
      (U : Space E) (B : Relations.Rel E M) (q : Arc M → E),
      WithCap D U → Potentials U B q → b+4 ≤ finrank (ZMod 2) (B.map (marks E M)) →
      ∃ H : Relations.Rel E M, H ≤ B ∧ finrank (ZMod 2) B ≤ finrank (ZMod 2) H + b ∧
        Sum.elim (0 : Bits E) (1 : Bits M) ∈ H ∧ ∃ p, Keyed H p := by
  intro D b repairAt E M _ _ U B q cap pot large
  obtain ⟨H,sub,loss,one,a,p,sample,pairs⟩ :=
    repairSample D b repairAt U B q cap pot large
  refine ⟨H,sub,loss,one,restoreTerminals H a p sample pairs ?_⟩
  intro i j ne
  exact ⟨q ⟨(i,j),ne⟩,fun x hx ↦ pot.edges x (sub hx) _⟩

end GroupOptimization.DeltaModularIP.Shared.Clique

end

/-! # Relabelling active centers in a clique model -/

namespace GroupOptimization.DeltaModularIP.Shared.Clique

open Signed

private theorem image_connected {V W : Type} {G : Net V} {H : Net W} {S : Set V}
    (f : V → W) (edge : ∀ ⦃x y a⦄, G.adj x y a → H.adj (f x) (f y) a)
    (conn : Connected G S) : Connected H (f '' S) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have reach := (conn x hx y hy).reaches
  clear hy
  induction reach with
  | refl => exact Signed.Joined.refl (Set.mem_image_of_mem f hx)
  | tail _ step ih =>
    obtain ⟨⟨_,adj⟩,mem⟩ := step
    exact ih.extend (edge adj) (Set.mem_image_of_mem f mem)

theorem transferBranches :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block in
    ∀ {E M : Type} {n : ℕ} (T H : E → Set M) (L : Fin n → Set (M ⊕ E)),
      Represents T H → Full (stars T) L → (∀ i, ∃ x, Sum.inl x ∈ L i) →
      ∃ P : Fin n → Set (M ⊕ E), Full (stars H) P ∧
        ∀ i x, Sum.inl x ∈ P i ↔ Sum.inl x ∈ L i := by
  intro E M n T H L rep full ordinary
  obtain ⟨φ,inj,includeT⟩ := rep
  let f : M ⊕ E → M ⊕ E := Sum.map id φ
  have edge : ∀ ⦃x y a⦄, (stars T).adj x y a → (stars H).adj (f x) (f y) a := by
    rintro (x|i) (y|j) a h
    · exact False.elim h
    · exact ⟨includeT j ⟨x,h.1⟩ h.1,trivial⟩
    · exact ⟨includeT i ⟨y,h.1⟩ h.1,trivial⟩
    exact False.elim h
  have active (i : Fin n) (u : E) (mem : Sum.inr u ∈ L i) : (T u).Nonempty := by
    obtain ⟨x,hx⟩ := ordinary i
    obtain ⟨_,_,_,path⟩ := full.2.2.1 i _ mem _ hx
    obtain ⟨v,hv,_⟩ := Interior.contact path Sum.inr_ne_inl
    exact ⟨v,hv⟩
  have unique (i j : Fin n) (x y : M ⊕ E) (hx : x ∈ L i) (hy : y ∈ L j)
      (same : f x = f y) : x = y := by
    cases x with
    | inl u =>
      cases y with
      | inl => simpa [f] using same
      | inr => simp [f] at same
    | inr u =>
      cases y with
      | inl => simp [f] at same
      | inr v =>
        exact congrArg Sum.inr (inj (active i u hx) (active j v hy) (Sum.inr.inj same))
  refine ⟨fun i ↦ f '' L i,⟨fun i ↦ (full.1 i).image f,?_,
    fun i ↦ image_connected f edge (full.2.2.1 i),?_⟩,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,same⟩
    exact Set.disjoint_left.mp (full.2.1 ne) hx ((unique j i y x hy hx same) ▸ hy)
  · intro i j ne
    obtain ⟨a,x,hx,y,hy,adj⟩ := full.2.2.2 i j ne
    exact ⟨a,_,Set.mem_image_of_mem f hx,_,Set.mem_image_of_mem f hy,edge adj⟩
  intro i x
  constructor
  · rintro ⟨y|u,mem,eq⟩
    · exact (show y = x from Sum.inl.inj eq) ▸ mem
    exact False.elim (Sum.inr_ne_inl eq)
  exact fun hx ↦ ⟨_,hx,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Clique
