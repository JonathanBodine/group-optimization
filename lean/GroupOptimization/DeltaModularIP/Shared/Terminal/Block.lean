import GroupOptimization.DeltaModularIP.Shared.Clique.Clean

/-! # Transferring pair generation to every column trace

The trace on any column subset consists precisely of the readings of
relation words supported on the corresponding labels. Elementary words
of this restriction generate the trace by readings of weight at most two.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Function Relations
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {E M : Type} [Fintype E]
    {A : Space E} {f : Bits E →ₗ[ZMod 2] Bits M} {Q : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {m : Bits E →ₗ[ZMod 2] K}

theorem Encodes.trace (enc : Encodes A f Q t m) (S : Set E) :
    (lin ((fun e ↦ m (Pi.single e 1)) '' S) ⊓ Q).map t = (Pair.onSet A S).map f := by
  rw [lin_columns]
  ext z
  constructor
  · rintro ⟨u,⟨⟨x,hx,rfl⟩,mem⟩,rfl⟩
    have ha := (enc.mem x).mp mem
    exact ⟨x,Pair.mem_onSet.mpr ⟨ha,mem_only.mp hx⟩,(enc.read _ ha).symm⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨ha,sub⟩ := Pair.mem_onSet.mp hx
  exact ⟨m x,⟨⟨x,mem_only.mpr sub,rfl⟩,(enc.mem _).mpr ha⟩,enc.read _ ha⟩

theorem traceTransfer :
    open Finset Matrix Module Binary Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {E M : Type}
      [Fintype E] [Fintype M] (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
      (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (m : Bits E →ₗ[ZMod 2] K),
      Encodes A f Q t m → Pair.Mapping A f → Traces (columns m) Q t := by
  intro K _ _ _ E M _ _ A f Q t m enc pair X sub
  let col : E → K := fun e ↦ m (Pi.single e 1)
  let S := col ⁻¹' X
  have eq : col '' S = X := Set.image_preimage_eq_of_subset sub
  rw [← eq,enc.trace]
  unfold Generated
  apply Submodule.map_le_iff_le_comap.mpr
  refine (span_elementary _).trans (Submodule.span_le.mpr ?_)
  intro x hx
  have small := (pair.onSet S).2 x hx
  rw [Nat.card_coe_set_eq] at small
  exact Submodule.subset_span ⟨⟨x,hx.1,rfl⟩,small⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Transferring the column drawing back to the given presentation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

theorem Simple.mem_even [Fintype M] {z : Bits M} (s : Simple z) : z ∈ even M := by
  rcases s with rfl | ⟨a,b,rfl⟩
  · exact (even M).zero_mem
  exact LinearMap.mem_ker.mpr (parity_pair_zero.mpr (by simp))

theorem terminal_inj (M V : Type) : Injective (terminal M V) :=
  fun _ _ eq ↦ funext fun i ↦ congrFun eq (.inl i)

theorem terminal_even [Fintype M] [Fintype V] {z : Bits M} :
    terminal M V z ∈ even (M ⊕ V) ↔ z ∈ even M := by
  simp [even,parity,Fintype.sum_sum_type,terminal]

theorem Public.read_back [Fintype M] [Fintype V] (pub : Public Q t)
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} (inj : Set.InjOn h (whole S Q : Set K))
    (acts : ∀ x ∈ Q, h x = terminal M V (t x)) (simplicity : ∀ x ∈ S, Simple (h x))
    (hx : x ∈ lin S) (z : Bits M) (eq : h x = terminal M V z) :
    x ∈ Q ∧ t x = z := by
  have sub : lin S ≤ (even (M ⊕ V)).comap h :=
    Submodule.span_le.mpr fun u hu ↦ (simplicity u hu).mem_even
  have hz : z ∈ Q.map t := by
    rw [pub.full,← terminal_even (V := V),← eq]
    exact sub hx
  obtain ⟨y,hy,rfl⟩ := hz
  have same : x = y := inj (le_sup_right (a := Q) hx) ((show Q ≤ whole S Q from le_sup_left) hy)
    (eq.trans (acts _ hy).symm)
  exact same.symm ▸ ⟨hy,rfl⟩

theorem mem_lin_columns [Fintype E] (m : Bits E →ₗ[ZMod 2] K) (x : Bits E) :
    m x ∈ lin (columns m) := by
  unfold columns
  rw [← Set.image_univ,lin_columns]
  exact ⟨x,mem_only.mpr (Set.subset_univ _),rfl⟩

theorem translate :
    Ambient → GraphicCore := by
  intro ambient E M R _ _ _ A f g size pairs ker rigid
  obtain ⟨K,ia,im,ik,Q,t,m,pub,enc⟩ := encode A f size pairs
  obtain ⟨V,iv,h,inj,acts,simplicity⟩ := ambient (columns m) Q t pub
    (traceTransfer A f Q t m enc pairs) (orderTransfer A f Q t m enc g ker rigid)
  refine ⟨V,iv,h.comp m,?_,fun e ↦ simplicity _ ⟨e,rfl⟩⟩
  intro x z
  change h (m x) = _ ↔ _
  constructor
  · intro eq
    obtain ⟨mem,read⟩ := pub.read_back inj acts simplicity (mem_lin_columns m x) z eq
    have hx := (enc.mem x).mp mem
    exact ⟨hx,(enc.read x hx).symm.trans read⟩
  rintro ⟨hx,rfl⟩
  rw [acts _ ((enc.mem x).mpr hx),enc.read x hx]

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # The boundary of a cut is supported on its common vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module Function Relations

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {M V : Type} {S X : Set K} {Q : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {x : K}

theorem support_lin {f : K →ₗ[ZMod 2] Bits V} (hx : x ∈ lin X) :
    support (f x) ⊆ covered X f := by
  intro v hv
  by_contra miss
  let read : K →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj v).comp f
  have sub : lin X ≤ LinearMap.ker read := by
    apply Submodule.span_le.mpr
    intro y hy
    exact LinearMap.mem_ker.mpr (by_contra fun ne ↦ miss ⟨y,hy,ne⟩)
  exact hv (LinearMap.mem_ker.mp (sub hx))

private theorem support_side (d : Sketch S Q t h) (hx : x ∈ whole X Q) :
    support (h x) ⊆ covered X h ∪ roots M V := by
  obtain ⟨q,hq,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,d.acts q hq]
  rintro (i|v) hi
  · exact .inr ⟨i,rfl⟩
  refine .inl (support_lin hy ?_)
  change 0 + h y (.inr v) ≠ 0 at hi
  rwa [zero_add] at hi

theorem support_whole (d : Sketch S Q t h) (hx : x ∈ whole S Q) :
    support (h x) ⊆ covered S h ∪ roots M V :=
  support_side d hx

theorem boundarySupport :
    open Finset Matrix Binary Clique Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
      (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Sketch S Q t h → ∀ X ⊆ S, ∀ Z : Set (M ⊕ V), covered X h ∩
        (covered (S \ X) h ∪ roots M V) ⊆ Z →
        rk (boundary X (S \ X) Q) ≤ Z.ncard - 1 := by
  intro K _ _ _ M V _ _ S Q t h d X sub Z cover
  let B := boundary X (S \ X) Q
  have inj : Injective (h.domRestrict B) := by
    have le : B ≤ whole S Q := inf_le_left.trans ((Submodule.span_mono sub).trans le_sup_right)
    exact fun x y eq ↦ Subtype.ext (d.inj (le x.property) (le y.property) eq)
  have rank := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict] at rank
  have supp : Pair.Supported (B.map h) Z := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Set.subset_inter (support_lin hx.1) (support_side d hx.2)).trans cover
  have ev : lin X ≤ (even (M ⊕ V)).comap h :=
    Submodule.span_le.mpr fun y hy ↦ (d.edges y (sub hy)).mem_even
  change finrank (ZMod 2) B ≤ _
  rw [← rank,← Nat.card_coe_set_eq]
  apply supp.finrank_even_le
  rintro _ ⟨x,hx,rfl⟩
  have eq : parity Set.univ (h x) = 0 := LinearMap.mem_ker.mp (ev hx.1)
  simpa [parity] using eq

theorem neighbors :
    open Finset Matrix Binary Clique Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
      (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Sketch S Q t h → Strong S Q → ∀ U ⊆ free S h, U.Nonempty → 4 ≤ (gate S h U).ncard := by
  intro K _ _ _ M V _ _ S Q t h d strong U sub ne
  let X := incident S h U
  have xs : X ⊆ S := fun _ hx ↦ hx.1
  have exclude (u) (hu : u ∈ U) : u ∉ covered (S \ X) h ∪ roots M V := by
    rintro (⟨x,hx,hit⟩ | root)
    · exact hx.2 ⟨hx.1,u,hu,hit⟩
    exact (sub hu).2 root
  have proper : whole (S \ X) Q ≠ whole S Q := by
    intro eq
    obtain ⟨u,hu⟩ := ne
    obtain ⟨x,hx,hit⟩ := (sub hu).1
    have mem : x ∈ whole (S \ X) Q := by
      rw [eq]
      exact Submodule.mem_sup_right (Submodule.subset_span hx)
    exact exclude u hu (support_side d mem hit)
  have bound := boundarySupport S Q t h d X xs (gate S h U)
    (fun u hu ↦ ⟨hu.1, fun hit ↦ exclude u hit hu.2⟩)
  have low : 3 ≤ rk (boundary X (S \ X) Q) := strong X xs proper
  omega

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Terminal-supported words, parity and restriction of a sketch -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}

theorem Sketch.restrict (d : Sketch S Q t h) (sub : X ⊆ S) : Sketch X Q t h :=
  ⟨d.inj.mono (show whole X Q ≤ whole S Q from sup_le_sup le_rfl (Submodule.span_mono sub)),
    d.acts,fun _ hx ↦ d.edges _ (sub hx)⟩

theorem terminal_support (z : Bits M) : support (terminal M V z) ⊆ roots M V := by
  rintro (i|i) hi
  · exact ⟨i,rfl⟩
  exact (hi rfl).elim

theorem on_roots {z : Bits (M ⊕ V)} (sub : support z ⊆ roots M V) :
    z = terminal M V (fun i ↦ z (.inl i)) := by
  funext i
  rcases i with i | i
  · rfl
  exact by_contra fun nz ↦ by obtain ⟨j,eq⟩ := sub (show Sum.inr i ∈ support z from nz); cases eq

theorem Simple.terminal_map {z : Bits M} (s : Simple z) (V : Type) :
    Simple (terminal M V z) := by
  rcases s with rfl|⟨a,b,rfl⟩
  · exact .inl (map_zero _)
  exact .inr ⟨.inl a,.inl b,by funext i; cases i <;> simp [terminal,pair,Pi.single_apply]⟩

theorem Simple.light {z : Bits V} (s : Simple z) : wt z ≤ 2 := by
  unfold wt
  rcases s with rfl|⟨a,b,rfl⟩
  · simp
  by_cases ne : a = b
  · simp [ne,self_pair]
  rw [support_pair ne,Set.ncard_pair ne]

variable [Fintype M] [Fintype V]

theorem of_light_even {z : Bits V} (ev : z ∈ even V) (small : wt z ≤ 2) : Simple z := by
  by_cases zero : z = 0
  · exact .inl zero
  obtain ⟨b,hb⟩ := Function.ne_iff.mp zero
  have sum : ∑ i, z i = 0 := by
    have eq : parity Set.univ z = 0 := LinearMap.mem_ker.mp ev
    simpa [parity] using eq
  obtain ⟨a,_,eq⟩ := light_pair sum small hb
  exact .inr ⟨a,b,eq⟩

theorem Sketch.parity (d : Sketch S Q t h) (pub : Public Q t) (hx : x ∈ whole S Q) :
    h x ∈ even (M ⊕ V) := by
  have incl : whole S Q ≤ (even (M ⊕ V)).comap h := by
    refine sup_le ?_ (Submodule.span_le.mpr fun y hy ↦ (d.edges y hy).mem_even)
    intro y hy
    change h y ∈ even (M ⊕ V)
    rw [d.acts _ hy,terminal_even,← pub.full]
    exact ⟨y,hy,rfl⟩
  exact incl hx

theorem Sketch.roots_iff (d : Sketch S Q t h) (pub : Public Q t) (hx : x ∈ whole S Q) :
    support (h x) ⊆ roots M V ↔ x ∈ Q := by
  refine ⟨fun sub ↦ ?_,fun hq ↦ by rw [d.acts _ hq]; exact terminal_support _⟩
  have eq := on_roots sub
  have mem := d.parity pub hx
  rw [eq,terminal_even,← pub.full] at mem
  obtain ⟨y,hy,read⟩ := mem
  have same : x = y := d.inj hx ((show Q ≤ whole S Q from le_sup_left) hy)
    (by rw [d.acts _ hy,read]; exact eq)
  exact same.symm ▸ hy

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Identifying public vertices while keeping the remaining vertices separate -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.Gluing

open Function Relations

variable {M N V W : Type}

def right : M ⊕ V → M ⊕ (V ⊕ W) := Sum.map id Sum.inl

def left (f : N → M ⊕ V) : N ⊕ W → M ⊕ (V ⊕ W) :=
  Sum.elim (right ∘ f) (Sum.inr ∘ Sum.inr)

theorem right_inj : Injective (right (M := M) (V := V) (W := W)) := by
  rintro (a|a) (b|b) <;> simp [right]

theorem apart (x : M ⊕ V) (w : W) : right x ≠ .inr (.inr w) := by
  cases x <;> simp [right]

variable {f : N → M ⊕ V}

theorem left_inj (inj : Injective f) : Injective (left (W := W) f) := by
  rintro (a|a) (b|b) eq
  · exact congrArg Sum.inl (inj (right_inj eq))
  · exact (apart (f a) b eq).elim
  · exact (apart (f b) a eq.symm).elim
  exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj eq))

variable [Fintype M] [Fintype N] [Fintype V]

theorem include_eq (V : Type) (z : Bits M) :
    terminal M V z = collapse (Sum.inl : M → M ⊕ V) z := by
  funext x
  cases x with
  | inl m => exact (rename_at Sum.inl_injective z m).symm
  | inr v => exact (rename_unused (fun _ ↦ Sum.inl_ne_inr) z).symm

theorem right_terminal (z : Bits M) :
    collapse right (terminal M V z) = terminal M (V ⊕ W) z := by
  rw [include_eq,include_eq,← send_comp]
  rfl

variable [Fintype W]

theorem left_terminal (z : Bits N) :
    collapse (left f) (terminal N W z) = collapse right (collapse f z) := by
  rw [include_eq,← send_comp,← send_comp]
  rfl

theorem shared (inj : Injective f) {z : Bits (N ⊕ W)} {y : Bits (M ⊕ V)}
    (eq : collapse (left f) z = collapse right y) : support z ⊆ roots N W := by
  rintro (i|w) hi
  · exact ⟨i,rfl⟩
  apply (hi : z (.inr w) ≠ 0).elim
  rw [← rename_at (left_inj inj) z (.inr w),eq]
  exact rename_unused (fun x ↦ apart x w) y

end GroupOptimization.DeltaModularIP.Shared.Terminal.Gluing

end

/-! # Combining two drawings at the common terminal subspace

The left drawing has no vector supported exclusively on its public vertices
except for the boundary words. Thus its intersection with the right drawing
after renaming is exactly the common image of the boundary.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Gluing

theorem glue_of_align (align : (
    open Finset Matrix Module Binary Function Clique Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {N W : Type} [Fintype N] [Fintype W] (B : Submodule (ZMod 2) K)
      (v : K →ₗ[ZMod 2] Bits N) (h : K →ₗ[ZMod 2] Bits W),
      Public B v → Set.InjOn h (B : Set K) → (∀ x ∈ B, Simple (v x) → Simple (h x)) →
        ∃ f : N → W, Injective f ∧ ∀ x ∈ B, collapse f (v x) = h x)) (amalgamate : (
    open Finset Matrix Module Binary Function Clique Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {W : Type}
      (P R : Submodule (ZMod 2) K) (f g : K →ₗ[ZMod 2] Bits W),
      Set.InjOn f (P : Set K) → Set.InjOn g (R : Set K) →
      (∀ x ∈ P, x ∈ R → f x = g x) → (∀ x ∈ P, ∀ y ∈ R, f x = g y → x ∈ R) →
        ∃ h : K →ₗ[ZMod 2] Bits W, Set.InjOn h ((P ⊔ R : Submodule (ZMod 2) K) : Set K) ∧
          (∀ x ∈ P, h x = f x) ∧ (∀ x ∈ R, h x = g x))) : Glue := by
  rintro K _ _ _ M N _ _ S X Y Q B t v cut pub ⟨W,inst,l,injL,actsL,edgesL⟩ V _ h sk cond
  have draw : Sketch X B v l := ⟨injL,actsL,edgesL⟩
  have sub : B ≤ whole Y Q := cut.meet.le.trans inf_le_right
  have left_eq : whole X B = lin X := sup_eq_right.mpr (cut.meet.le.trans inf_le_left)
  obtain ⟨f,inj,agree⟩ := align B v h pub (sk.inj.mono sub) cond
  let L := (collapse (left f)).comp l
  let R := (collapse (right (W := W))).comp h
  have il : Set.InjOn L (whole X B : Set K) :=
    fun _ hx _ hy eq ↦ injL hx hy (rename_inj (left_inj inj) eq)
  have ir : Set.InjOn R (whole Y Q : Set K) :=
    fun _ hx _ hy eq ↦ sk.inj hx hy (rename_inj right_inj eq)
  have common (x) (hx : x ∈ whole X B) (hy : x ∈ whole Y Q) : L x = R x := by
    rw [left_eq] at hx
    have hb : x ∈ B := cut.meet.ge ⟨hx,hy⟩
    rw [show L x = collapse (left f) (l x) from rfl,actsL x hb,left_terminal,agree _ hb]
    rfl
  have overlap (x) (hx : x ∈ whole X B) (y) (_ : y ∈ whole Y Q) (eq : L x = R y) :
      x ∈ whole Y Q :=
    sub ((draw.roots_iff pub hx).mp (shared inj (y := h y) eq))
  obtain ⟨g,ig,onL,onR⟩ := amalgamate _ _ _ _ il ir common overlap
  have cover (x) (hx : x ∈ S) : x ∈ X ∨ x ∈ Y := by
    by_cases hit : x ∈ X
    · exact .inl hit
    exact .inr (cut.rest.symm ▸ (show x ∈ S \ X from ⟨hx,hit⟩))
  have total : whole S Q ≤ whole X B ⊔ whole Y Q := by
    refine sup_le (le_sup_left.trans le_sup_right) (Submodule.span_le.mpr ?_)
    intro x hx
    rcases cover x hx with hit|hit
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span hit))
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span hit))
  refine ⟨V ⊕ W,inferInstance,g,ig.mono total,?_,?_⟩
  · intro x hx
    rw [onR x (Submodule.mem_sup_left hx)]
    exact (congrArg (collapse right) (sk.acts _ hx)).trans (right_terminal _)
  intro x hx
  rcases cover x hx with hit|hit
  · rw [onL x (Submodule.mem_sup_right (Submodule.subset_span hit))]
    exact (edgesL x hit).rename (left f)
  rw [onR x (Submodule.mem_sup_right (Submodule.subset_span hit))]
  exact (sk.edges x hit).rename right

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # A component whose supported words realize the entire boundary -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module Relations Clique Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E : Type} [Fintype E] {m : Bits E →ₗ[ZMod 2] K} {B : Submodule (ZMod 2) K}

private theorem component_boundary {C : Set E} (cl : ClosedOn (B.comap m) C) :
    let T := (fun i ↦ m (Pi.single i 1)) '' C
    boundary T (columns m \ T) B ≤ (center (B.comap m) Cᶜ).map m := by
  intro T
  have outside : lin (columns m \ T) ≤ (only Cᶜ).map m := by
    rw [← lin_columns]
    apply Submodule.span_mono
    rintro _ ⟨⟨i, rfl⟩, out⟩
    exact ⟨i, fun hi ↦ out ⟨i, hi, rfl⟩, rfl⟩
  intro z hz
  have loc : z ∈ (only C).map m := by rw [← lin_columns]; exact hz.1
  obtain ⟨u, hu, eu⟩ := loc
  obtain ⟨b, hb, w, hw, eq⟩ := Submodule.mem_sup.mp hz.2
  obtain ⟨v, hv, ev⟩ := outside hw
  have mem : u - v ∈ B.comap m := by
    rw [Submodule.mem_comap, map_sub, eu, ev, ← eq, add_sub_cancel_right]
    exact hb
  have same : C.indicator (u - v) = u := by
    funext i
    by_cases hi : i ∈ C
    · have zero : v i = 0 := by_contra fun ne ↦ (mem_only.mp hv ne) hi
      rw [Set.indicator_of_mem hi, Pi.sub_apply, zero, sub_zero]
    have zero : u i = 0 := by_contra fun ne ↦ hi (mem_only.mp hu ne)
    rw [Set.indicator_of_notMem hi, zero]
  exact ⟨u, ⟨same ▸ cl _ mem, hu.2⟩, eu⟩

theorem fullComponent :
    open Finset Matrix Binary Function in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {E : Type} [Fintype E] (m : Bits E →ₗ[ZMod 2] K) (B : Submodule (ZMod 2) K),
      finrank (ZMod 2) B = 3 → Strong (columns m) B → ¬ lin (columns m) ≤ B →
        ∃ C : Set E, Component (B.comap m) C ∧ (center (B.comap m) Cᶜ).map m = B := by
  intro K _ _ _ E _ m B rank strong outside
  obtain ⟨tag, _, comp⟩ := splitComponents (B.comap m)
  obtain ⟨i, hi⟩ : ∃ i, m (Pi.single i 1) ∉ B := by
    by_contra! all
    apply outside
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact all i
  let C := tag ⁻¹' {tag i}
  let T := (fun j ↦ m (Pi.single j 1)) '' C
  have sub : T ⊆ columns m := Set.image_subset_range _ _
  have le : (center (B.comap m) Cᶜ).map m ≤ B := by
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1
  have inside : boundary T (columns m \ T) B ≤ (center (B.comap m) Cᶜ).map m :=
    component_boundary (comp i).2.1
  have proper : whole (columns m \ T) B ≠ whole (columns m) B := by
    intro eq
    have hit : m (Pi.single i 1) ∈ T := ⟨i, rfl, rfl⟩
    apply hi
    apply le
    apply inside
    refine ⟨Submodule.subset_span hit, ?_⟩
    rw [eq]
    exact Submodule.mem_sup_right (Submodule.subset_span (sub hit))
  exact ⟨C, comp i, Submodule.eq_of_le_of_finrank_le le
    (rank.trans_le ((strong T sub proper).trans (Submodule.finrank_mono inside)))⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # A component witness exposes a line, without choosing a row basis -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

def combination [Fintype E] (a : E → K) : Bits E →ₗ[ZMod 2] K :=
  ∑ i, (LinearMap.proj i : Bits E →ₗ[ZMod 2] ZMod 2).smulRight (a i)

theorem combination_single [Fintype E] (a : E → K) (i : E) :
    combination a (Pi.single i 1) = a i := by
  simp only [combination,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,one_smul]
  · exact fun _ _ h ↦ by rw [Pi.single_eq_of_ne h,zero_smul]
  simp

theorem combination_columns [Fintype K] (X : Set K) :
    columns (combination (Subtype.val : X → K)) = X := by
  simp [columns,combination_single]

theorem elementary_line [Fintype E] {C : Set E} {m : Bits E →ₗ[ZMod 2] K}
    {z : Bits E} (hz : Pair.Elementary (center (B.comap m) Cᶜ) z) :
    IsLine (columns m) B (m z) := by
  refine ⟨(fun e ↦ m (Pi.single e 1)) '' support z,Set.image_subset_range _ _,?_⟩
  rw [lin_columns]
  obtain ⟨hb,hs⟩ := Pair.mem_onSet.mp hz.1
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    ⟨⟨z,mem_only.mpr Set.Subset.rfl,rfl⟩,hb⟩))
  rintro _ ⟨⟨v,hv,rfl⟩,h⟩
  by_cases zero : v = 0
  · rw [zero,map_zero]
    exact Submodule.zero_mem _
  have ss := mem_only.mp hv
  have same := hz.2.2 v (Pair.mem_onSet.mpr ⟨h,ss.trans hs⟩) zero ss
  rw [bits_equal (Set.Subset.antisymm ss same)]
  exact Submodule.mem_span_singleton_self _

theorem witness :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (X : Set K) (B : Submodule (ZMod 2) K),
      finrank (ZMod 2) B = 3 → Strong X B → ¬ lin X ≤ B →
      ∀ f g : K →ₗ[ZMod 2] ZMod 2, (∃ x ∈ B, f x ≠ 0) → (∃ y ∈ B, g y ≠ 0) →
        ∃ z ∈ B, IsLine X B z ∧ f z ≠ 0 ∧ g z ≠ 0 := by
  intro K _ _ _ X B rank strong outside f g hf hg
  let m := combination (Subtype.val : X → K)
  have hX : columns m = X := combination_columns X
  obtain ⟨C,comp,full⟩ := fullComponent m B rank (hX.symm ▸ strong : Strong (columns m) B)
    (by rw [hX]; exact outside)
  rw [← full] at hf hg
  obtain ⟨_,⟨x,hx,rfl⟩,fx⟩ := hf
  obtain ⟨_,⟨y,hy,rfl⟩,gy⟩ := hg
  obtain ⟨z,hz,fz,gz⟩ := together _ _ comp (f.comp m) (g.comp m)
    ⟨x,hx,fx⟩ ⟨y,hy,gy⟩
  exact ⟨m z,(Pair.mem_onSet.mp hz.1).1,by simpa only [hX] using elementary_line hz,fz,gz⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # A line exposing each pair of active coordinates

The witness sees both requested bits. Its trace is a generated line,
so the weight bound leaves no room for a third bit.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Function

theorem seePairs :
    open Finset Matrix Module Binary Clique Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (X : Set K) (B : Submodule (ZMod 2) K) (u : K →ₗ[ZMod 2] Bits M),
      finrank (ZMod 2) B = 3 → Strong X B → ¬ lin X ≤ B →
      Set.InjOn u (B : Set K) → B.map u ≤ even M → Traces X B u →
        ∀ a ∈ liveBits (B.map u), ∀ b ∈ liveBits (B.map u), a ≠ b →
          ∃ z ∈ B, IsLine X B z ∧ u z = pair a b := by
  intro K _ _ _ M _ X B u rank strong out _ _ tr a ha b hb ne
  obtain ⟨_,⟨x,hx,rfl⟩,ax⟩ := ha
  obtain ⟨_,⟨y,hy,rfl⟩,by'⟩ := hb
  obtain ⟨z,hz,line,az,bz⟩ := witness X B rank strong out
    ((LinearMap.proj a).comp u) ((LinearMap.proj b).comp u)
    ⟨x,hx,ax⟩ ⟨y,hy,by'⟩
  refine ⟨z,hz,line,?_⟩
  obtain ⟨D,sub,eq⟩ := line
  have gen := tr D sub
  rw [eq] at gen
  have small : wt (u z) ≤ 2 := by
    refine SignalSplit.line_light gen ⟨z,Submodule.mem_span_singleton_self _,rfl⟩ ?_
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl|rfl
    · exact .inl (by rw [zero_smul,map_zero])
    exact .inr (by rw [one_smul])
  have inside : ({a,b} : Set M) ⊆ support (u z) := by
    rintro i (rfl|rfl)
    · exact az
    exact bz
  apply bits_equal
  rw [support_pair ne]
  exact (Set.eq_of_subset_of_ncard_le inside (by rw [Set.ncard_pair ne]; exact small)).symm

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Inheriting order and linking the boundary across a separation -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]

private theorem restrict_sum {U V W B : Submodule (ZMod 2) K} {x : K} (eq : B = V ⊓ U)
    (sub : W ≤ V) (hx : x ∈ V) (hs : x ∈ U ⊔ W) : x ∈ B ⊔ W := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hs
  rw [eq]
  exact Submodule.mem_sup.mpr ⟨a, ⟨(V.add_mem_iff_left (sub hb)).mp hx, ha⟩, b, hb, rfl⟩

theorem inheritCut :
    open Finset Matrix Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S X Y : Set K) (Q B : Submodule (ZMod 2) K), Split S X Y Q B → Strong S Q → Strong X B := by
  intro K _ _ _ S X Y Q B cut strong Z sub gap
  have decomp : S \ Z = Y ∪ (X \ Z) := by
    rw [cut.rest]
    ext x
    simp only [Set.mem_sdiff, Set.mem_union]
    have h₁ : x ∈ X → x ∈ S := @cut.sub x
    have h₂ : x ∈ Z → x ∈ X := @sub x
    tauto
  have transfer (x : K) (hx : x ∈ lin X) (hs : x ∈ whole (S \ Z) Q) :
      x ∈ whole (X \ Z) B := by
    rw [decomp, whole, lin, Submodule.span_union, ← sup_assoc] at hs
    exact restrict_sum cut.meet (Submodule.span_mono Set.sdiff_subset) hx hs
  have proper : whole (S \ Z) Q ≠ whole S Q := by
    intro full
    apply gap
    refine le_antisymm (sup_le_sup le_rfl (Submodule.span_mono Set.sdiff_subset))
      (sup_le le_sup_left ?_)
    intro x hx
    apply transfer x hx
    rw [full]
    exact Submodule.mem_sup_right (Submodule.span_mono cut.sub hx)
  refine (strong Z (sub.trans cut.sub) proper).trans (Submodule.finrank_mono ?_)
  exact fun x hx ↦ ⟨hx.1, transfer x (Submodule.span_mono sub hx.1) hx.2⟩

theorem findLink :
    open Finset Matrix Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S X Y : Set K) (Q B : Submodule (ZMod 2) K), Split S X Y Q B → Strong S Q →
        ∃ I ⊆ Y, Disjoint (lin I) B ∧ Disjoint (lin I) Q ∧ whole I Q = whole Y Q := by
  intro K _ _ _ S X Y Q B cut strong
  have bq : B ≤ whole Y Q := cut.meet.le.trans inf_le_right
  refine link Y B Q bq ?_
  intro U sub
  have decomp : S \ (X ∪ U) = Y \ U := by
    rw [cut.rest]
    ext
    simp only [Set.mem_sdiff, Set.mem_union]
    tauto
  have all : X ∪ U ⊆ S :=
    Set.union_subset cut.sub (sub.trans (by rw [cut.rest]; exact Set.sdiff_subset))
  by_cases full : whole (S \ (X ∪ U)) Q = whole S Q
  · rw [← decomp, full]
    have ys : Y ⊆ S := by rw [cut.rest]; exact Set.sdiff_subset
    exact Submodule.finrank_mono (le_inf le_sup_left
      (bq.trans (sup_le_sup le_rfl (Submodule.span_mono ys))))
  have lower := strong (X ∪ U) all full
  rw [decomp] at lower
  rw [cut.rank]
  refine lower.trans (Submodule.finrank_mono ?_)
  have eq : B = whole Y Q ⊓ lin X := cut.meet.trans (inf_comm ..)
  have le : lin U ≤ whole Y Q := (Submodule.span_mono sub).trans le_sup_right
  intro x hx
  have hx' := hx.1
  rw [lin, Submodule.span_union] at hx'
  exact ⟨restrict_sum eq le ((show whole (Y \ U) Q ≤ whole Y Q from
    sup_le_sup le_rfl (Submodule.span_mono Set.sdiff_subset)) hx.2) hx', hx.2⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # A projection that also reads all physical points of the boundary -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

theorem Split.outside [Fintype K] (cut : Split S X Y Q B) : ¬ lin X ≤ B := by
  intro sub
  apply cut.right
  refine le_antisymm (sup_le_sup le_rfl (Submodule.span_mono
    (by rw [cut.rest]; exact Set.sdiff_subset))) (sup_le le_sup_left (Submodule.span_le.mpr ?_))
  intro x hx
  by_cases mem : x ∈ X
  · exact (cut.meet.le.trans inf_le_right) (sub (Submodule.subset_span mem))
  exact Submodule.mem_sup_right (Submodule.subset_span (show x ∈ Y from
    by rw [cut.rest]; exact ⟨hx,mem⟩))

theorem projectCut :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S X Y : Set K) (Q B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
      Public Q t → Traces S Q t → Strong S Q → Split S X Y Q B →
        ∃ u : K →ₗ[ZMod 2] Bits M, Set.InjOn u (B : Set K) ∧ B.map u ≤ even M ∧
          Traces X B u ∧ Strong X B ∧ (∀ x ∈ Q, u x = t x) := by
  intro K _ _ _ M _ S X Y Q B t pub tr st cut
  obtain ⟨I,sub,hb,hq,full⟩ := findLink S X Y Q B cut st
  have subS := sub.trans (show Y ⊆ S by rw [cut.rest]; exact Set.sdiff_subset)
  have same : B = boundary X I Q := by rw [boundary,full]; exact cut.meet
  obtain ⟨u,inj,ev,tu,fixes,_⟩ := projectTraces S X I Q B t pub tr cut.sub subS same hb hq
  exact ⟨u,inj,ev,tu,inheritCut S X Y Q B cut st,fixes⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Terminal readings on a one-dimensional trace

A nonzero reading spanning a generated trace must itself have weight at
most two. Public readings have even weight, so they are pairs or zero.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Function

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {M : Type} [Fintype M]
    {S X : Set K} {Q : Submodule (ZMod 2) K} {t : K →ₗ[ZMod 2] Bits M} {x y : K}

theorem Traces.line (tr : Traces S Q t) (pub : Public Q t)
    (sub : X ⊆ S) (hx : x ∈ lin X) (h : x ∈ Q)
    (unique : ∀ z ∈ lin X, z ∈ Q → z = 0 ∨ z = x) : Simple (t x) := by
  by_cases zero : t x = 0
  · exact .inl zero
  have small : wt (t x) ≤ 2 := by
    by_contra bad
    let U := (lin X ⊓ Q).map t
    have bot : Submodule.span (ZMod 2) (light U) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨z,⟨mem,hit⟩,rfl⟩,le⟩
      rcases unique z mem hit with rfl|rfl
      · exact map_zero t
      exact (bad le).elim
    exact zero (bot (tr X sub (show t x ∈ U from ⟨x,⟨hx,h⟩,rfl⟩)))
  have mem : t x ∈ even M := pub.full ▸ (show t x ∈ Q.map t from ⟨x,h,rfl⟩)
  have sum : ∑ i, t x i = 0 := by
    have eq : parity Set.univ (t x) = 0 := LinearMap.mem_ker.mp mem
    simpa [parity] using eq
  obtain ⟨b,hb⟩ := Function.ne_iff.mp zero
  obtain ⟨a,_,eq⟩ := light_pair sum small hb
  exact .inr ⟨a,b,eq⟩

private theorem single_cases {z : K} (hz : z ∈ lin {x}) : z = 0 ∨ z = x := by
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) a with rfl|rfl
  · exact .inl (zero_smul _ _)
  exact .inr (one_smul _ _)

theorem Traces.single (tr : Traces S Q t) (pub : Public Q t)
    (hx : x ∈ S) (h : x ∈ Q) : Simple (t x) :=
  tr.line pub (Set.singleton_subset_iff.mpr hx) (Submodule.mem_span_singleton_self _) h
    (fun _ hz _ ↦ single_cases hz)

theorem Traces.two (tr : Traces S Q t) (pub : Public Q t) (hx : x ∈ S)
    (hy : y ∈ S) (nx : x ∉ Q) (h : x + y ∈ Q) : Simple (t (x+y)) := by
  have sub : ({x} ∪ {y} : Set K) ⊆ S :=
    Set.union_subset (Set.singleton_subset_iff.mpr hx) (Set.singleton_subset_iff.mpr hy)
  refine tr.line pub sub (Submodule.add_mem _ (Submodule.subset_span (.inl rfl))
    (Submodule.subset_span (.inr rfl))) h ?_
  intro z hz hit
  rw [lin,Submodule.span_union] at hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  rcases single_cases hu with rfl|rfl <;> rcases single_cases hv with rfl|rfl
  · exact .inl (zero_add _)
  · rw [zero_add] at hit
    exact (nx ((Q.add_mem_iff_left hit).mp h)).elim
  · rw [add_zero] at hit
    exact (nx hit).elim
  exact .inr rfl

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Drawing a translated star with one additional vertex -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.Near

open Relations Function Module
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {M : Type}
    {S : Set K} {Q : Submodule (ZMod 2) K} {t : K →ₗ[ZMod 2] Bits M}

private theorem embed_pair (a b : M) :
    terminal M Unit (pair a b) = pair (.inl a) (.inl b) := by
  funext i
  rcases i with i | i <;> simp [terminal,pair,Pi.single_apply]

private theorem attach (a c : M) :
    terminal M Unit (pair a c) + pair (.inl c) (.inr ()) = pair (.inl a) (.inr ()) := by
  rw [embed_pair,pair,pair,pair]
  funext i
  simp only [Pi.add_apply]
  exact (by decide : ∀ x y z : ZMod 2, (x+y) + (y+z) = x+z) _ _ _

theorem draw [Fintype M] (pub : Public Q t) (tr : Traces S Q t)
    (χ : K →ₗ[ZMod 2] ZMod 2) (ker : ∀ x ∈ whole S Q, χ x = 0 ↔ x ∈ Q)
    (r : K →ₗ[ZMod 2] Bits M) (agree : ∀ x ∈ Q, r x = t x)
    (c : M) (outside : ∀ x ∈ S, x ∉ Q → ∃ b, r x = pair b c) :
    Drawing S Q t := by
  let h := (terminal M Unit).comp r + χ.smulRight (pair (.inl c) (.inr ()))
  have val (x) : h x = terminal M Unit (r x) + χ x • pair (.inl c) (.inr ()) := rfl
  have read (x) (hx : x ∈ Q) : h x = terminal M Unit (t x) := by
    have incl : Q ≤ whole S Q := le_sup_left
    rw [val,agree x hx,(ker x (incl hx)).mpr hx,zero_smul,add_zero]
  refine ⟨Unit,inferInstance,h,?_,read,?_⟩
  · have kill (x) (hx : x ∈ whole S Q) (zero : h x = 0) : x = 0 := by
      have qx : x ∈ Q := by
        apply (ker x hx).mp
        simpa [val,terminal,pair] using congrFun zero (.inr ())
      rw [read x qx] at zero
      apply pub.inj qx Q.zero_mem
      rw [map_zero]
      exact funext fun i ↦ congrFun zero (.inl i)
    intro x hx y hy eq
    exact sub_eq_zero.mp (kill _ ((whole S Q).sub_mem hx hy)
      (by rw [map_sub,eq,sub_self]))
  intro x hx
  by_cases inQ : x ∈ Q
  · rw [read x inQ]
    rcases tr.single pub hx inQ with zero|⟨a,b,eq⟩
    · exact .inl (by rw [zero,map_zero])
    exact .inr ⟨.inl a,.inl b,by rw [eq,embed_pair]⟩
  obtain ⟨b,eq⟩ := outside x hx inQ
  have bit := nz_one (mt (ker x (member hx)).mp inQ)
  exact .inr ⟨.inl b,.inr (),by rw [val,bit,one_smul,eq,attach]⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal.Near

/-! # Drawing columns at most one dimension above the public subspace -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Near
open scoped Classical

theorem nearBase :
    open Finset Matrix Module Binary Function Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
      Public Q t → Traces S Q t → Strong S Q →
      finrank (ZMod 2) (whole S Q) ≤ finrank (ZMod 2) Q + 1 → Drawing S Q t := by
  intro K _ _ _ M _ S Q t pub tr str dim
  by_cases inside : S ⊆ (Q : Set K)
  · have eq : whole S Q = Q := sup_eq_left.mpr (Submodule.span_le.mpr inside)
    obtain ⟨c⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 4) pub.large)
    refine draw pub tr 0 ?_ t (fun _ _ ↦ rfl) c (fun _ hx out ↦ (out (inside hx)).elim)
    intro x hx
    rw [eq] at hx
    exact iff_of_true rfl hx
  obtain ⟨a,ha,out⟩ := Set.not_subset.mp inside
  obtain ⟨χ,ker⟩ := functional ha out dim
  let X := S \ (Q : Set K)
  let r := t + χ.smulRight (t a)
  have val (x) : r x = t x + χ x • t a := rfl
  have agree (x) (hx : x ∈ Q) : r x = t x := by
    have incl : Q ≤ whole S Q := le_sup_left
    rw [val,(ker x (incl hx)).mpr hx,zero_smul,add_zero]
  have bit (x) (hx : x ∈ X) : χ x = 1 := nz_one (mt (ker x (member hx.1)).mp hx.2)
  have sum (x y) (hx : x ∈ X) (hy : y ∈ X) : x+y ∈ Q := by
    apply (ker _ ((whole S Q).add_mem (member hx.1) (member hy.1))).mp
    rw [map_add,bit x hx,bit y hy,double_zero]
  have one : ∀ z ∈ r '' X, Simple z := by
    rintro _ ⟨x,hx,rfl⟩
    rw [val,bit _ hx,one_smul,← map_add]
    exact tr.two pub hx.1 ha hx.2 (sum x a hx ⟨ha,out⟩)
  have two : ∀ z ∈ r '' X, ∀ w ∈ r '' X, Simple (z+w) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← map_add,agree _ (sum x y hx hy)]
    exact tr.two pub hx.1 hy.1 hx.2 (sum x y hx hy)
  obtain ⟨c,center⟩ := star _ one two (Near.rank pub str ha out r agree)
  exact draw pub tr χ ker r agree c fun x hx nx ↦ center _ ⟨x,⟨hx,nx⟩,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # The line exposed by an assignment of vertices to terminals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}
variable {g : M ⊕ V → M ⊕ V} [Fintype M] [Fintype V]

theorem Rooted.restrictTo (d : Sketch S Q t h) (r : Rooted S h g) (hx : x ∈ whole S Q) :
    Sends S h (support (h x)) (roots M V) g := by
  refine ⟨r.fixes,?_,?_⟩
  · intro v hv
    by_cases mem : v ∈ roots M V
    · rwa [r.fixes _ mem]
    exact r.sends v ⟨(support_whole d hx hv).resolve_right mem,mem⟩
  intro v hv
  by_cases mem : v ∈ roots M V
  · rw [r.fixes _ mem,self_pair]
    exact Submodule.zero_mem _
  exact r.path v ⟨(support_whole d hx hv).resolve_right mem,mem⟩

theorem Sends.expose (d : Sketch S Q t h) (pub : Public Q t)
    (hx : x ∈ whole S Q) (s : Sends S h (support (h x)) (roots M V) g) :
    ∃ y ∈ Q, y ∈ lin (insert x (internal S h g)) ∧ h y = collapse g (h x) := by
  have delta := send_delta _ s.path
  obtain ⟨a,ha,eq⟩ := delta
  have inside : a ∈ whole S Q :=
    Submodule.mem_sup_right (Submodule.span_mono (show internal S h g ⊆ S from fun _ i ↦ i.1) ha)
  have read : h (x+a) = collapse g (h x) := by rw [map_add,eq,← add_assoc,twice,zero_add]
  refine ⟨x+a,(d.roots_iff pub ((whole S Q).add_mem hx inside)).mp ?_,?_,read⟩
  · rw [read]
    intro v hv
    obtain ⟨w,hw,rfl⟩ := send_support _ _ hv
    exact s.sends _ hw
  exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
    (Submodule.span_mono (Set.subset_insert _ _) ha)

theorem Sends.only (d : Sketch S Q t h) (s : Sends S h (support (h x)) (roots M V) g)
    {w : K} (hw : w ∈ lin (insert x (internal S h g))) (hq : w ∈ Q) :
    h w = 0 ∨ h w = collapse g (h x) := by
  let c := (collapse g).comp h
  have fixes : c w = h w := by
    refine send_same (fun i hi ↦ s.fixes i ?_)
    rw [d.acts _ hq] at hi
    exact terminal_support _ hi
  have kills : lin (internal S h g) ≤ LinearMap.ker c :=
    Submodule.span_le.mpr fun _ hi ↦ LinearMap.mem_ker.mpr hi.2
  rw [lin,Submodule.span_insert] at hw
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
  rw [← fixes,map_add,LinearMap.mem_ker.mp (kills hv),add_zero]
  rcases one_point hu with rfl|rfl
  · exact .inl (map_zero _)
  exact .inr rfl

theorem obstruct :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
      (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Sketch S Q t h → Public Q t → ∀ x ∈ whole S Q,
      ∀ g : M ⊕ V → M ⊕ V, Inner S h x g → ¬ Traces (insert x (internal S h g)) Q t := by
  rintro K _ _ _ M V _ _ S Q t h d pub x hx g ⟨s,high⟩ tr
  obtain ⟨y,hy,incl,eq⟩ := s.expose d pub hx
  have le : Q ≤ whole S Q := le_sup_left
  have simple := tr.line pub Set.Subset.rfl incl hy (by
    intro w hw hq
    rcases s.only d hw hq with zero|read
    · exact .inl (d.inj (le hq) (le Q.zero_mem) (zero.trans (map_zero h).symm))
    exact .inr (d.inj (le hq) (le hy) (read.trans eq.symm)))
  have low := (simple.terminal_map V).light
  rw [← d.acts _ hy,eq] at low
  omega

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Labelling the points outside the rank-three boundary -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.Spokes

open Module Relations Function Near
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M : Type} [Fintype M] {X : Set K} {B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M}

theorem span_eq (str : Strong X B) (rank : finrank (ZMod 2) B = 3)
    (a : outside X B) : lin (outside X B) = lin X := by
  have diff : whole (X \ outside X B) B = B := Near.complement ..
  have low := str (outside X B) Set.sdiff_subset (by
    rw [diff]
    intro h
    have mem : a.val ∈ whole X B := member a.property.1
    rw [← h] at mem
    exact a.property.2 mem)
  rw [boundary,diff,← rank] at low
  have incl : B ≤ lin (outside X B) :=
    inf_eq_right.mp (Submodule.eq_of_le_of_finrank_le inf_le_right low)
  apply le_antisymm (Submodule.span_mono Set.sdiff_subset)
  apply Submodule.span_le.mpr
  intro x hx
  by_cases mem : x ∈ B
  · exact incl mem
  exact Submodule.subset_span ⟨hx,mem⟩

omit [Fintype M] in
private theorem cancel_center (i j c : M) :
    pair i c + pair j c = pair i j := by
  rw [pair,pair,pair,add_add_add_comm]
  change _ + pair c c = _
  rw [self_pair,add_zero]

/-- Translation sends the chosen outside point to zero, and sends every other
outside point to a pair with the same center. The other endpoints distinguish
the points because the translation is injective on their coset. -/
theorem label (h : Interface X B t) (a : outside X B)
    (dim : finrank (ZMod 2) (whole X B) ≤ finrank (ZMod 2) B + 1) :
    ∃ f : outside X B → M, Injective f ∧ ∀ x y : outside X B,
      x.val + y.val ∈ B ∧ t (x.val + y.val) = pair (f x) (f y) := by
  obtain ⟨χ,ker⟩ := Near.functional a.property.1 a.property.2 dim
  let r := t + χ.smulRight (t a.val)
  have val (x) : r x = t x + χ x • t a.val := rfl
  have agree (x) (hx : x ∈ B) : r x = t x := by
    have incl : B ≤ whole X B := le_sup_left
    rw [val,(ker x (incl hx)).mpr hx,zero_smul,add_zero]
  have bit (x) (hx : x ∈ outside X B) : χ x = 1 := nz_one (mt (ker x (member hx.1)).mp hx.2)
  have sum (x y) (hx : x ∈ outside X B) (hy : y ∈ outside X B) : x+y ∈ B := by
    apply (ker _ ((whole X B).add_mem (member hx.1) (member hy.1))).mp
    rw [map_add,bit x hx,bit y hy,double_zero]
  have translate (x) (hx : x ∈ outside X B) : r x = t (x+a.val) := by
    rw [val,bit _ hx,one_smul,map_add]
  have one : ∀ z ∈ r '' outside X B, Simple z := by
    rintro _ ⟨x,hx,rfl⟩
    rw [translate x hx]
    exact h.traces.two h.pub hx.1 a.property.1 hx.2 (sum _ _ hx a.property)
  have two : ∀ z ∈ r '' outside X B, ∀ w ∈ r '' outside X B, Simple (z+w) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← map_add,agree _ (sum x y hx hy)]
    exact h.traces.two h.pub hx.1 hy.1 hx.2 (sum x y hx hy)
  obtain ⟨c,center⟩ := star _ one two
    (Near.rank h.pub h.strong a.property.1 a.property.2 r agree)
  choose f read using fun x : outside X B ↦ center _ ⟨x.val,x.property,rfl⟩
  refine ⟨f,?_,fun x y ↦ ⟨sum _ _ x.property y.property,?_⟩⟩
  · intro x y eq
    apply Subtype.ext
    apply add_right_cancel (b := a.val)
    apply h.pub.inj (sum _ _ x.property a.property) (sum _ _ y.property a.property)
    rw [← translate _ x.property,← translate _ y.property,read x,read y,eq]
  rw [← agree _ (sum _ _ x.property y.property),map_add,read x,read y,cancel_center]

end GroupOptimization.DeltaModularIP.Shared.Terminal.Spokes

/-! # The four labels account for all outside points -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module Relations
open scoped Classical

theorem fourSpokes :
    open Finset Matrix Binary Function Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (X : Set K) (B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
      Interface X B t → finrank (ZMod 2) B = 3 → B ≤ lin X → finrank (ZMod 2) (lin X) = 4 →
        (outside X B).ncard = 4 ∧ lin (outside X B) = lin X ∧
          ∀ z ∈ B, Simple (t z) → Sums (outside X B) z := by
  intro K _ _ _ M _ X B t h rank incl dim
  have out : ¬ X ⊆ (B : Set K) := by
    intro sub
    have bound := Submodule.finrank_mono (show lin X ≤ B from Submodule.span_le.mpr sub)
    omega
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp out
  let a : outside X B := ⟨x,hx,nx⟩
  have span := Spokes.span_eq h.strong rank a
  obtain ⟨f,inj,read⟩ := Spokes.label h a (by rw [whole,sup_eq_right.mpr incl,dim,rank])
  have count : (outside X B).ncard = Fintype.card ↥(outside X B) := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  have card : (outside X B).ncard = 4 := by
    apply le_antisymm
    · rw [count,← h.card]
      exact Fintype.card_le_of_injective f inj
    rw [← dim,← span]
    exact finrank_span_le_ncard _ (Set.toFinite _)
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [← count,card,h.card]⟩).2
  refine ⟨card,span,?_⟩
  intro z hz simple
  obtain ⟨i,j,eq⟩ : ∃ i j, t z = pair i j := by
    rcases simple with zero|pair
    · exact ⟨f a,f a,zero.trans (self_pair _).symm⟩
    exact pair
  obtain ⟨u,rfl⟩ := onto i
  obtain ⟨v,rfl⟩ := onto j
  exact ⟨u.val,u.property,v.val,v.property,h.pub.inj hz (read u v).1
    (eq.trans (read u v).2.symm)⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Reducing parity boards to marked sources

Identification removes a source. Deletion leaves the source set unchanged
and reduces the number of arcs. Both steps preserve the marks and admit
a lift of the resulting placement.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations ParityBoard
open scoped Classical

private theorem place {V : Type} [Fintype V]
    {U T J : Set V} {N : V → Set V} {z : Bits V} (b : Board U T J N z) :
    ∃ g, Placed U T J N z g := by
  by_cases done : U ⊆ J
  · exact lastAssign U N T J z b done
  obtain ⟨u,hu,nj⟩ := Set.not_subset.mp done
  obtain ⟨v,hv,ne⟩ := neighbor b hu
  rcases cutFuse U N u v b.slack hu (b.loops u hu nj) hv ne with del|merge
  · obtain ⟨g,p⟩ := place (cut b ne del)
    exact ⟨g,restore p⟩
  obtain ⟨g,p⟩ := place (fuse b hu nj hv ne merge)
  exact ⟨_,unfuse U N T J z u v g b hu hv ne p⟩
termination_by (U.ncard, ∑ x, (N x).ncard)
decreasing_by
  · exact Prod.Lex.right _ (fewer hv)
  · exact Prod.Lex.left _ _ (Set.ncard_lt_ncard ⟨Set.sdiff_subset,fun le ↦ (le hu).2 rfl⟩)

theorem parityCells :
    open Finset Matrix Module Binary Function Clique Block in
    ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (T J : Set V) (z : Bits V),
      Board U T J N z → ∃ g, Placed U T J N z g := by
  intro V _ U N T J z board
  exact place board

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Sending three marked bits to roots

The closed neighborhood of a free set includes the set and its gate.
Removing three marks leaves strict slack. Each nontrivial bond inside an
assignment fiber is realized by a column that vanishes under the assignment.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Function
open scoped Classical

theorem makeBoard :
    open Finset Matrix Module Binary Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
      (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Sketch S Q t h → (∀ U ⊆ free S h, U.Nonempty → 4 ≤ (gate S h U).ncard) →
      ∀ (z : Bits (M ⊕ V)) (J : Set (M ⊕ V)), J ⊆ support z → J.ncard = 3 →
      support z ⊆ free S h ∪ roots M V →
        Board (free S h) (roots M V) J (moves S h J) z := by
  intro K _ _ _ M V _ _ S Q t h _ bound z J marks size bits
  refine ⟨Set.disjoint_sdiff_left,marks,bits,?_,?_,?_⟩
  · rintro u hu v ⟨hit,off⟩
    refine ⟨?_,off⟩
    rcases hit with rfl|⟨⟨x,hx,hv⟩,_⟩
    · exact .inl hu
    by_cases root : v ∈ roots M V
    · exact .inr root
    exact .inl ⟨⟨x,hx.1,hv⟩,root⟩
  · exact fun u _ off ↦ ⟨.inl rfl,off⟩
  intro U sub ne
  have cover : U ∪ gate S h U ⊆ hood (moves S h J) U ∪ J := by
    intro v hv
    by_cases mark : v ∈ J
    · exact .inr mark
    left
    rcases hv with hv|⟨⟨x,⟨hx,u,hu,hit⟩,mem⟩,out⟩
    · exact ⟨v,hv,.inl rfl,mark⟩
    have diff : v ≠ u := by rintro rfl; exact out hu
    exact ⟨u,hu,.inr ⟨⟨x,⟨hx,u,rfl,hit⟩,mem⟩,diff⟩,mark⟩
  have high := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
  have dis : Disjoint U (gate S h U) := Set.disjoint_sdiff_right
  rw [Set.ncard_union_eq dis] at high
  have low := bound U sub ne
  omega

theorem toRoots :
    open Finset Matrix Module Binary Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
      (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Sketch S Q t h → ∀ (z : Bits (M ⊕ V)) (J : Set (M ⊕ V)) (g : M ⊕ V → M ⊕ V),
      Placed (free S h) (roots M V) J (moves S h J) z g → Rooted S h g := by
  intro K _ _ _ M V _ _ S Q t h d z J g p
  have incl : Bonds (free S h) (moves S h J) g ≤ (lin (internal S h g)).map h := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,_,v,⟨hit,_⟩,same,rfl⟩
    rcases hit with rfl|⟨⟨x,⟨hx,w,wu,hw⟩,hv⟩,ne⟩
    · rw [self_pair]
      exact Submodule.zero_mem _
    change w = u at wu
    subst w
    obtain ⟨a,eq⟩ := Star.end_at (d.edges x hx) hv
    rw [eq] at hw
    have ua : u = a := (mem_pair.mp hw).elim And.left (fun e ↦ (ne e.1.symm).elim)
    subst a
    exact ⟨x,Submodule.subset_span ⟨hx,by rw [eq,collapse_pair,same,self_pair]⟩,eq⟩
  exact ⟨p.fixes,p.sends,fun u hu ↦ incl (p.paths u hu)⟩

theorem parityMove :
    open Finset Matrix Module Binary Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
      (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Sketch S Q t h → Strong S Q → ∀ x ∈ whole S Q, 3 ≤ wt (h x) → CanSend S h (h x) := by
  intro K _ _ _ M V _ _ S Q t h d strong x hx large
  obtain ⟨J,marks,size⟩ := Set.exists_subset_card_eq (show 3 ≤ (support (h x)).ncard from large)
  have bits : support (h x) ⊆ free S h ∪ roots M V := by
    intro v hv
    by_cases root : v ∈ roots M V
    · exact .inr root
    exact .inl ⟨(support_whole d hx hv).resolve_right root,root⟩
  have board := makeBoard S Q t h d (neighbors S Q t h d strong) (h x) J marks size bits
  obtain ⟨g,p⟩ := parityCells _ _ _ _ _ board
  exact ⟨g,toRoots S Q t h d (h x) J g p,size.symm.trans_le p.odd⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Extending a spanning drawing by one column -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}

theorem Traces.mono [Fintype M] (tr : Traces S Q t) (sub : X ⊆ S) :
    Traces X Q t := fun D hd ↦ tr D (hd.trans sub)

theorem addColumn :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
      (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Sketch S Q t h → Public Q t → Strong S Q → ∀ x ∈ whole S Q,
      Traces (insert x S) Q t → Simple (h x) := by
  intro K _ _ _ M V _ _ S Q t h d pub strong x hx tr
  apply of_light_even (d.parity pub hx)
  by_contra! high
  obtain ⟨g,root,many⟩ := parityMove S Q t h d strong x hx high
  exact obstruct S Q t h d pub x hx g ⟨root.restrictTo d hx,many⟩
    (tr.mono (Set.insert_subset_insert (fun _ hu ↦ hu.1)))

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Restricting the public reading to its live coordinates

On the image of the boundary the restriction is injective and preserves
weight. In particular, the same light generators work for each trace.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Binary Relations Function
open scoped Classical

private theorem simple_iff_pair_weight {M : Type} (x : Bits M) :
    Simple x ↔ x = 0 ∨ wt x = 2 := by
  constructor
  · rintro (eq|⟨a,b,rfl⟩)
    · exact .inl eq
    by_cases eq : a = b
    · exact .inl (by rw [eq,self_pair])
    exact .inr (Set.ncard_eq_two.mpr ⟨a,b,eq,support_pair eq⟩)
  rintro (eq|two)
  · exact .inl eq
  obtain ⟨a,b,ne,eq⟩ := Set.ncard_eq_two.mp two
  exact .inr ⟨a,b,bits_equal (eq.trans (support_pair ne).symm)⟩

theorem restrictPublic :
    open Finset Matrix Module Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (X : Set K) (B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
      Set.InjOn t (B : Set K) → Traces X B t →
      let D := liveBits (B.map t)
      let u := (restrictCoords (ZMod 2) D).comp t
      D.ncard = 4 → (B.map t).map (restrictCoords (ZMod 2) D) = even ↥D →
        Public B u ∧ Traces X B u ∧ ∀ x ∈ B, Simple (u x) ↔ Simple (t x) := by
  intro K _ _ _ M _ X B t inj tr D u card full
  have inject : Set.InjOn u (B : Set K) := by
    intro x hx y hy eq
    apply inj hx hy
    funext i
    by_cases hi : i ∈ D
    · exact congrFun eq ⟨i,hi⟩
    have zero (z : K) (hz : z ∈ B) : t z i = 0 :=
      by_contra fun nz ↦ hi ⟨t z,⟨z,hz,rfl⟩,nz⟩
    rw [zero x hx,zero y hy]
  have weight (x : K) (hx : x ∈ B) : wt (u x) = wt (t x) := by
    have image : Subtype.val '' support (u x) = support (t x) := by
      ext i
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ha
      intro hi
      exact ⟨⟨i,t x,⟨x,hx,rfl⟩,hi⟩,hi,rfl⟩
    rw [wt,wt,← image,Set.ncard_image_of_injective _ Subtype.val_injective]
  refine ⟨⟨?_,inject,?_⟩,?_,?_⟩
  · rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact card.ge
  · rw [← Submodule.map_comp] at full
    exact full
  · intro S sub
    dsimp only [u]
    rw [Submodule.map_comp]
    apply (Submodule.map_mono (f := restrictCoords (ZMod 2) D) (tr S sub)).trans
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨⟨x,hx,rfl⟩,le⟩,rfl⟩
    exact ⟨⟨_,⟨x,hx,rfl⟩,rfl⟩,(weight x hx.2).le.trans le⟩
  intro x hx
  rw [simple_iff_pair_weight,simple_iff_pair_weight,weight x hx]
  apply or_congr_left
  constructor
  · intro h
    rw [inject hx B.zero_mem (h.trans (map_zero _).symm),map_zero]
  intro h
  rw [inj hx B.zero_mem (h.trans (map_zero _).symm),map_zero]

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Reusing the four active terminals as a new public clique -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

theorem makeInterface :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (X : Set K) (B : Submodule (ZMod 2) K) (u : K →ₗ[ZMod 2] Bits M),
      finrank (ZMod 2) B = 3 → Strong X B → ¬ lin X ≤ B →
      Set.InjOn u (B : Set K) → B.map u ≤ even M → Traces X B u →
        ∃ (N : Type) (_ : Fintype N) (v : K →ₗ[ZMod 2] Bits N), Interface X B v := by
  intro K _ _ _ M _ X B u rk st out inj ev tr
  have see := seePairs X B u rk st out inj ev tr
  have imrk : finrank (ZMod 2) (B.map u) = 3 := by
    have mono : Injective (u.domRestrict B) :=
      fun x y eq ↦ Subtype.ext (inj x.property y.property eq)
    have dim := LinearMap.finrank_range_of_inj mono
    rwa [LinearMap.range_domRestrict,rk] at dim
  have all (a) (ha : a ∈ liveBits (B.map u)) (b) (hb : b ∈ liveBits (B.map u)) :
      pair a b ∈ B.map u := by
    by_cases eq : a = b
    · rw [eq,self_pair]
      exact Submodule.zero_mem _
    obtain ⟨z,hz,_,h⟩ := see a ha b hb eq
    exact ⟨z,hz,h⟩
  obtain ⟨size,full⟩ := fourActive _ ev imrk all
  obtain ⟨pub,small,same⟩ := restrictPublic X B u inj tr size full
  let D := liveBits (B.map u)
  have card : Fintype.card D = 4 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact size
  refine ⟨↥D,inferInstance,_,card,pub,small,st,?_⟩
  intro x hx simple
  by_cases zero : u x = 0
  · have eq : x = 0 := inj hx B.zero_mem (zero.trans (map_zero u).symm)
    exact ⟨∅,Set.empty_subset _,by simp [eq,lin]⟩
  obtain ⟨a,b,eq⟩ := ((same x hx).mp simple).resolve_left zero
  have ne : a ≠ b := by rintro rfl; exact zero (eq.trans (self_pair a))
  have hit : support (u x) = {a,b} := by rw [eq,support_pair ne]
  have active (i) (hi : i ∈ ({a,b} : Set M)) : i ∈ liveBits (B.map u) :=
    ⟨u x,⟨x,hx,rfl⟩,show i ∈ support (u x) by rwa [hit]⟩
  obtain ⟨z,hz,line,read⟩ := see a (active _ (by simp)) b (active _ (by simp)) ne
  exact (show z = x from inj hz hx (read.trans eq.symm)) ▸ line

theorem cutInterface :
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S X Y : Set K) (Q B : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
      Public Q t → Traces S Q t → Strong S Q → Split S X Y Q B →
        ∃ (N : Type) (_ : Fintype N) (v : K →ₗ[ZMod 2] Bits N), Interface X B v := by
  intro K _ _ _ M _ S X Y Q B t pub tr st cut
  obtain ⟨u,inj,ev,tu,small,_⟩ := projectCut S X Y Q B t pub tr st cut
  exact makeInterface X B u cut.rank small cut.outside inj ev tu

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Rank induction and removable columns for a modular clique -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

def Stuck (S : Set K) (Q : Submodule (ZMod 2) K) :=
  ∀ x ∈ S, ¬ Strong (S \ {x}) Q

def LargeSide : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → Strong S Q → Disjoint S (Q : Set K) →
    5 ≤ rk (whole S Q) → DrawThrough (rk (whole S Q) - 1) →
    ¬ Short S Q → Drawing S Q t

def SmallSides : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → Strong S Q → Disjoint S (Q : Set K) →
    5 ≤ rk (whole S Q) → DrawThrough (rk (whole S Q) - 1) →
    Short S Q → Stuck S Q → Drawing S Q t

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Restoring public and individually removable columns -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

private theorem whole_outside {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    (S : Set K) (Q : Submodule (ZMod 2) K) : whole (outside S Q) Q = whole S Q := by
  refine le_antisymm (sup_le_sup le_rfl (Submodule.span_mono Set.sdiff_subset))
    (sup_le le_sup_left (Submodule.span_le.mpr ?_))
  intro x hx
  by_cases pub : x ∈ Q
  · exact Submodule.mem_sup_left pub
  exact Near.member (show x ∈ outside S Q from ⟨hx,pub⟩)

theorem strip :
    open Finset Matrix Module Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M), Strong S Q → Strong (outside S Q) Q ∧
      whole (outside S Q) Q = whole S Q ∧
      (Public Q t → Traces S Q t → Drawing (outside S Q) Q t → Drawing S Q t) := by
  intro K _ _ _ M _ S Q t strong
  have same := whole_outside S Q
  refine ⟨?_, same, ?_⟩
  · intro X sub gap
    have rest : whole (outside S Q \ X) Q = whole (S \ X) Q := by
      rw [← whole_outside (S \ X) Q]
      congr 1
      ext x
      simp only [outside, Set.mem_sdiff]
      tauto
    rw [rest, same] at gap
    rw [boundary, rest]
    exact strong X (sub.trans Set.sdiff_subset) gap
  rintro pub tr ⟨V, inst, h, inj, acts, edges⟩
  rw [same] at inj
  refine ⟨V, inst, h, inj, acts, ?_⟩
  intro x hx
  by_cases hit : x ∈ Q
  · rw [acts x hit]
    exact (tr.single pub hx hit).terminal_map V
  exact edges x ⟨hx, hit⟩

theorem oneLess :
    open Finset Matrix Module Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (x : K),
      Public Q t → Traces S Q t → Strong S Q → x ∈ S → Strong (S \ {x}) Q →
        Drawing (S \ {x}) Q t → Drawing S Q t := by
  rintro K _ _ _ M _ S Q t x pub tr strong hx smaller ⟨V, inst, h, inj, acts, edges⟩
  have same := deleteRank S Q x strong hx
  have mem : x ∈ whole (S \ {x}) Q := by rw [same]; exact Near.member hx
  have simple := addColumn _ Q t h ⟨inj, acts, edges⟩ pub smaller x mem
    (tr.mono (Set.insert_subset hx Set.sdiff_subset))
  rw [same] at inj
  refine ⟨V, inst, h, inj, acts, ?_⟩
  intro y hy
  by_cases eq : y = x
  · rwa [eq]
  exact edges y ⟨hy,eq⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Choosing and drawing the projection of four spokes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}
    {a b c : K} {h : K →ₗ[ZMod 2] Bits (M ⊕ V)}

structure Fan [Fintype K] (S : Set K) (Q H : Submodule (ZMod 2) K) (e : K)
    (p : K →ₗ[ZMod 2] K) : Prop where
  spokes : Spokes S Q H
  pivot : Pivot S Q H e p
  keep : TwoSum S H → ∃ a ∈ outside S H \ {e}, ∃ b ∈ outside S H \ {e}, a ≠ b ∧ a+b ∈ S

structure Crossing (S : Set K) (H : Submodule (ZMod 2) K) (e : K)
    (h : K →ₗ[ZMod 2] Bits V) (a b c : K) : Prop where
  triple : outside S H \ {e} = {a,b,c}
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  four : wt (h (a+b)) = 4

def CrossDraw : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
    (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
    (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Public Q t → Traces S Q t → Strong S Q → Disjoint S (Q : Set K) →
    5 ≤ rk (whole S Q) → DrawThrough (rk (whole S Q) - 1) →
    Short S Q → Fan S Q H e p → Sketch (drop S e p) Q t h →
    ∀ a b c, Crossing S H e h a b c → Drawing S Q t

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Choosing a spoke and bounding the rank after projection -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module Relations Binary
open scoped Classical

theorem chooseFan :
    open Finset Matrix Function Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      (S : Set K) (Q H : Submodule (ZMod 2) K),
      Spokes S Q H → ∃ e p, Fan S Q H e p := by
  intro K _ _ _ S Q H sp
  have hyp : Hyper S Q H := ⟨sp.public_le,sp.sub,sp.hyper⟩
  by_cases pair : TwoSum S H
  · obtain ⟨_,hit,nz,a,ha,b,hb,rfl⟩ := pair
    have ab : a ≠ b := by rintro rfl; exact nz (twice _)
    have more : ¬ outside S H ⊆ {a,b} := by
      intro sub
      have bad := Set.ncard_le_ncard sub
      rw [sp.card,Set.ncard_pair ab] at bad
      omega
    obtain ⟨e,he,off⟩ := Set.not_subset.mp more
    obtain ⟨p,piv⟩ := choosePivot S Q H e hyp he
    have ea : e ≠ a := fun eq ↦ off (.inl eq)
    have eb : e ≠ b := fun eq ↦ off (.inr eq)
    exact ⟨e,p,sp,piv,fun _ ↦ ⟨a,⟨ha,ea.symm⟩,b,⟨hb,eb.symm⟩,ab,hit⟩⟩
  obtain ⟨e,he⟩ := (Set.ncard_pos (outside S H).toFinite).mp (by rw [sp.card]; decide)
  obtain ⟨p,piv⟩ := choosePivot S Q H e hyp he
  exact ⟨e,p,sp,piv,fun h ↦ (pair h).elim⟩

namespace Fan

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} {S : Set K} {Q H : Submodule (ZMod 2) K}
    {e : K} {p : K →ₗ[ZMod 2] K} {t : K →ₗ[ZMod 2] Bits M}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)}

theorem projected_rank (f : Fan S Q H e p) (sk : Sketch (drop S e p) Q t h) :
    3 ≤ finrank (ZMod 2) (lin ((h.comp p) '' outside S H)) := by
  have sub : lin (outside S H) ≤ whole S Q :=
    (Submodule.span_mono Set.sdiff_subset).trans le_sup_right
  have inj := sk.inj
  rw [projectSpan S Q H e p f.pivot] at inj
  have ker : lin (outside S H) ⊓ LinearMap.ker (h.comp p) ≤ lin {e} := by
    intro x hx
    have px : p x ∈ H := f.pivot.onto.le ⟨x,sub hx.1,rfl⟩
    have zero : h (p x) = 0 := LinearMap.mem_ker.mp hx.2
    exact f.pivot.ker.le ⟨sub hx.1,LinearMap.mem_ker.mpr
      (inj px H.zero_mem (zero.trans (map_zero h).symm))⟩
  have dim := Submodule.finrank_mono ker
  rw [show finrank (ZMod 2) (lin {e}) = 1 from finrank_span_singleton f.pivot.nz] at dim
  have rank := finrank_map_add_finrank_inf_ker (lin (outside S H)) (h.comp p)
  rw [f.spokes.rank,lin,Submodule.map_span] at rank
  unfold lin at *
  omega

theorem third (f : Fan S Q H e p) {a b : K} (ha : a ∈ outside S H \ {e})
    (hb : b ∈ outside S H \ {e}) (ab : a ≠ b) :
    ∃ c, outside S H \ {e} = {a,b,c} ∧ a ≠ c ∧ b ≠ c := by
  have card : (outside S H \ {e}).ncard = 3 := by
    rw [Set.ncard_sdiff_singleton_of_mem f.pivot.mem,f.spokes.card]
  have more : ¬ outside S H \ {e} ⊆ {a,b} := by
    intro sub
    have bad := Set.ncard_le_ncard sub
    rw [card,Set.ncard_pair ab] at bad
    omega
  obtain ⟨c,hc,off⟩ := Set.not_subset.mp more
  have ac : a ≠ c := fun eq ↦ off (.inl eq.symm)
  have bc : b ≠ c := fun eq ↦ off (.inr eq.symm)
  refine ⟨c,?_,ac,bc⟩
  have sub : ({a,b,c} : Set K) ⊆ outside S H \ {e} := by
    rintro _ (rfl|rfl|rfl) <;> assumption
  have size := Set.ncard_eq_three.mpr ⟨a,b,c,ab,ac,bc,(rfl : ({a,b,c} : Set K) = _)⟩
  exact (Set.eq_of_subset_of_ncard_le sub (card.trans_le size.ge)).symm

end Fan

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # The projected spokes form a star or include two disjoint edges -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Function
open scoped Classical

private theorem four_of_not_simple {V : Type} [Fintype V] {x y : Bits V}
    (sx : Simple x) (sy : Simple y) (bad : ¬ Simple (x+y)) : wt (x+y) = 4 := by
  have dis : Disjoint (support x) (support y) := by
    apply Set.disjoint_left.mpr
    intro i hx hy
    obtain ⟨a,xa⟩ := Star.end_at sx hx
    obtain ⟨b,yb⟩ := Star.end_at sy hy
    exact bad (.inr ⟨a,b,by rw [xa,yb,show pair b i = pair i b from add_comm ..,pair_chain]⟩)
  have eq : support (x+y) = support x ∪ support y := by
    ext v
    by_cases hit : x v = 0
    · simp [mem_support,hit]
    have zero : y v = 0 := not_ne_iff.mp (Set.disjoint_left.mp dis
      (show v ∈ support x from hit))
    simp [mem_support,zero]
  have two {z : Bits V} (s : Simple z) (nz : z ≠ 0) : (support z).ncard = 2 := by
    obtain ⟨a,b,rfl⟩ := s.resolve_left nz
    have ne : a ≠ b := by rintro rfl; exact nz (self_pair _)
    rw [support_pair ne,Set.ncard_pair ne]
  have nx : x ≠ 0 := by rintro rfl; exact bad (by rwa [zero_add])
  have ny : y ≠ 0 := by rintro rfl; exact bad (by rwa [add_zero])
  rw [wt,eq,Set.ncard_union_eq dis,two sx nx,two sy ny]

theorem fanOrCross :
    open Finset Matrix Module Binary Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q H : Submodule (ZMod 2) K)
      (e : K) (p : K →ₗ[ZMod 2] K) (t : K →ₗ[ZMod 2] Bits M)
      (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Fan S Q H e p → Sketch (drop S e p) Q t h →
        Centered S H e h ∨ ∃ a b c, Crossing S H e h a b c := by
  intro K _ _ _ M V _ _ S Q H e p t h f sk
  let D := (h.comp p) '' outside S H
  have one : ∀ z ∈ D, Simple z := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases eq : x = e
    · exact .inl (by rw [eq,LinearMap.comp_apply,f.pivot.zero,map_zero])
    exact sk.edges _ ⟨x,⟨hx.1,eq⟩,rfl⟩
  by_cases two : ∀ z ∈ D, ∀ w ∈ D, Simple (z+w)
  · obtain ⟨c,center⟩ := star D one two (f.projected_rank sk)
    refine .inl ⟨c,fun x hx ↦ ?_⟩
    rw [← f.pivot.shifts _ hx]
    exact center _ ⟨x,hx,rfl⟩
  push Not at two
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,bad⟩ := two
  have sa := one _ ⟨a,ha,rfl⟩
  have sb := one _ ⟨b,hb,rfl⟩
  have ae : a ≠ e := by
    intro eq
    exact bad (by rw [eq,LinearMap.comp_apply,f.pivot.zero,map_zero,zero_add]; exact sb)
  have be : b ≠ e := by
    intro eq
    exact bad (by rw [eq,LinearMap.comp_apply _ _ e,f.pivot.zero,map_zero,add_zero]; exact sa)
  have ab : a ≠ b := by
    rintro rfl
    exact bad (.inl (twice _))
  obtain ⟨c,shape,ac,bc⟩ := f.third ⟨ha,ae⟩ ⟨hb,be⟩ ab
  refine .inr ⟨a,b,c,shape,ab,ac,bc,?_⟩
  have four := four_of_not_simple sa sb bad
  rw [← map_add,LinearMap.comp_apply,f.pivot.fixes _ (f.pivot.cross hb ha)] at four
  exact four

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # A terminal with just one physical column -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

def Tip (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M)
    (c : K) (m : M) (χ : K →ₗ[ZMod 2] ZMod 2) :=
  c ∈ outside S Q ∧ (∀ x ∈ Q, χ x = t x m) ∧ χ c = 1 ∧ ∀ x ∈ S \ {c}, χ x = 0

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Projection along a tip fixes the complementary columns -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.Tip

open Binary Module

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {S X : Set K} {Q : Submodule (ZMod 2) K} {p : K →ₗ[ZMod 2] K} {c : K}

theorem map_insert (zero : p c = 0) (fix : ∀ x ∈ X, p x = x) :
    (lin (insert c X)).map p = lin X := by
  have eq : p '' X = X := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rwa [fix x hx]
    exact fun x hx ↦ ⟨x,hx,fix x hx⟩
  rw [lin, Submodule.map_span, Set.image_insert_eq, zero, Submodule.span_insert_zero, eq]

theorem map_whole (Q : Submodule (ZMod 2) K) (hc : c ∈ S) (zero : p c = 0)
    (fix : ∀ x ∈ S \ {c}, p x = x) :
    (whole S Q).map p = whole (S \ {c}) (Q.map p) := by
  have eq : insert c (S \ {c}) = S := by
    ext x
    by_cases h : x = c <;> simp [h,hc]
  have col := map_insert zero fix
  rw [eq] at col
  rw [whole, Submodule.map_sup, col]
  rfl

theorem rank [Fintype K] (hc : c ∈ outside S Q) (zero : p c = 0)
    (fix : ∀ x ∈ S \ {c}, p x = x) (ker : LinearMap.ker p ≤ lin {c}) :
    rk (whole (S \ {c}) (Q.map p)) + 1 = rk (whole S Q) := by
  have ne : c ≠ 0 := fun eq ↦ hc.2 (eq.symm ▸ Q.zero_mem)
  have eq : whole S Q ⊓ LinearMap.ker p = lin {c} := by
    refine le_antisymm (inf_le_right.trans ker) (Submodule.span_le.mpr ?_)
    exact Set.singleton_subset_iff.mpr ⟨Near.member hc.1, LinearMap.mem_ker.mpr zero⟩
  have dim := finrank_map_add_finrank_inf_ker (whole S Q) p
  rw [map_whole Q hc.1 zero fix, eq, lin, finrank_span_singleton ne] at dim
  exact dim

theorem strong [Fintype K] (hc : c ∈ S) (st : Strong S Q) (zero : p c = 0)
    (fix : ∀ x ∈ S \ {c}, p x = x) : Strong (S \ {c}) (Q.map p) := by
  intro X sub gap
  have cx : c ∈ S \ X := ⟨hc, fun h ↦ (sub h).2 rfl⟩
  have rest : (whole (S \ X) Q).map p = whole ((S \ {c}) \ X) (Q.map p) := by
    rw [map_whole Q cx zero (fun x hx ↦ fix x ⟨hx.1.1,hx.2⟩)]
    rw [show (S \ X) \ {c} = (S \ {c}) \ X by ext; simp; tauto]
  have proper : whole (S \ X) Q ≠ whole S Q := by
    intro eq
    rw [eq, map_whole Q hc zero fix] at rest
    exact gap rest.symm
  have fixes : lin X ≤ LinearMap.ker (p - LinearMap.id) := by
    refine Submodule.span_le.mpr fun x hx ↦ LinearMap.mem_ker.mpr ?_
    exact sub_eq_zero.mpr (fix x (sub hx))
  refine (st X (sub.trans Set.sdiff_subset) proper).trans (Submodule.finrank_mono ?_)
  intro x hx
  refine ⟨hx.1, ?_⟩
  rw [← rest]
  exact ⟨x,hx.2,sub_eq_zero.mp (LinearMap.mem_ker.mp (fixes hx.1))⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal.Tip

/-! # Transporting the public readings and traces through a tip projection -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations

theorem tipProject :
    open Finset Matrix Module Binary Function Clique Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (c : K) (m : M) (χ : K →ₗ[ZMod 2] ZMod 2),
      Public Q t → Traces S Q t → Strong S Q → Tip S Q t c m χ →
      let p := (LinearMap.id : K →ₗ[ZMod 2] K) + χ.smulRight c
      let D := S \ {c}
      let B := Q.map p
      rk (whole D B) + 1 = rk (whole S Q) ∧ Strong D B ∧
      ∃ u : K →ₗ[ZMod 2] Bits M, Public B u ∧ Traces D B u ∧ ∀ x ∈ Q, u (p x) = t x := by
  rintro K _ _ _ M _ S Q t c m χ pub tr st ⟨hc, _, one, vanish⟩ p D B
  have val (x) : p x = x + χ x • c := rfl
  have zero : p c = 0 := by rw [val, one, one_smul, twice]
  have fix (x) (hx : x ∈ D) : p x = x := by rw [val, vanish x hx, zero_smul, add_zero]
  have ker : LinearMap.ker p ≤ lin {c} := by
    intro x hx
    have eq := LinearMap.mem_ker.mp hx
    rw [val] at eq
    rw [eq_neg_of_add_eq_zero_left eq, minus_eq]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  refine ⟨Tip.rank hc zero fix ker, Tip.strong hc.1 st zero fix, ?_⟩
  have dis : Disjoint (lin {c}) Q := by
    apply disjoint_iff.mpr
    apply eq_bot_iff.mpr
    intro x hx
    exact (one_point hx.1).resolve_right fun eq ↦ hc.2 (eq ▸ hx.2)
  obtain ⟨u,read,off⟩ := Projection.extend t dis
  have agree (x) (hx : x ∈ Q) : u (p x) = t x := by
    have uc := LinearMap.mem_ker.mp (off (Submodule.mem_span_singleton_self _))
    rw [val, map_add, map_smul, uc, smul_zero, add_zero, read x hx]
  refine ⟨u, ⟨pub.large, ?_, ?_⟩, ?_, agree⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    rw [agree x hx, agree y hy] at eq
    exact congrArg p (pub.inj hx hy eq)
  · rw [← pub.full]
    apply le_antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,(agree x hx).symm⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,agree x hx⟩
  intro X sub
  have image : (lin (insert c X)).map p = lin X :=
    Tip.map_insert zero fun x hx ↦ fix x (sub hx)
  have eq : (lin X ⊓ B).map u = (lin (insert c X) ⊓ Q).map t := by
    apply le_antisymm
    · rintro _ ⟨_,⟨mem,⟨q,hq,rfl⟩⟩,rfl⟩
      rw [← image] at mem
      obtain ⟨y,hy,same⟩ := mem
      have diff : q - y ∈ lin {c} :=
        ker (LinearMap.mem_ker.mpr (by rw [map_sub, same, sub_self]))
      have incl : lin {c} ≤ lin (insert c X) :=
        Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      exact ⟨q,⟨(Submodule.sub_mem_iff_left _ hy).mp (incl diff), hq⟩,(agree q hq).symm⟩
    rintro _ ⟨q,⟨mem,hq⟩,rfl⟩
    have hit : p q ∈ lin X := by rw [← image]; exact ⟨q,mem,rfl⟩
    exact ⟨p q,⟨hit,⟨q,hq,rfl⟩⟩,agree q hq⟩
  rw [eq]
  exact tr _ (Set.insert_subset hc.1 (sub.trans Set.sdiff_subset))

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Moving a terminal to a fresh vertex

Renaming frees up the public label. Adding the edge back with coefficient
equal to that terminal bit restores the prescribed public vector.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.NewTip

open Function Relations
open scoped Classical

variable {M V : Type}

def move (m : M) (x : M ⊕ V) : M ⊕ (V ⊕ Unit) :=
  if x = .inl m then .inr (.inr ()) else older x

theorem inj (m : M) : Injective (move (V := V) m) := by
  intro x y eq
  unfold move at eq
  split_ifs at eq with hx hy hy
  · exact hx.trans hy.symm
  · exact (older_misses _ eq.symm).elim
  · exact (older_misses _ eq).elim
  exact older_inj eq

theorem misses (m : M) (x : M ⊕ V) : move m x ≠ .inl m := by
  unfold move
  split
  · simp
  exact fun eq ↦ ‹x ≠ .inl m› (older_inj (show older x = older (.inl m) from eq))

def edge (m : M) : Bits (M ⊕ (V ⊕ Unit)) := pair (.inl m) (.inr (.inr ()))

theorem recover [Fintype M] [Fintype V] (m : M) (z : Bits (M ⊕ V)) (a : ZMod 2) :
    (collapse (move m) z + a • edge (V := V) m) (.inl m) = a := by
  simp [rename_unused (misses m),edge,pair]

theorem restore [Fintype M] [Fintype V] (m : M) (z : Bits M) :
    collapse (move m) (terminal M V z) + z m • edge m = terminal M (V ⊕ Unit) z := by
  funext x
  have read := rename_at (inj (V := V) m) (terminal M V z)
  rcases x with i | (i|i)
  · by_cases hi : i = m
    · subst i
      exact recover m (terminal M V z) (z m)
    have eq : move (V := V) m (.inl i) = .inl i := by simp [move,hi,older]
    rw [Pi.add_apply,← eq,read,eq]
    simp [edge,pair,hi,terminal]
  · have eq : move m (.inr i) = .inr (.inl i) := by simp [move,older]
    rw [Pi.add_apply,← eq,read,eq]
    simp [edge,pair,terminal]
  cases i
  have eq : move (V := V) m (.inl m) = .inr (.inr ()) := by simp [move]
  rw [Pi.add_apply,← eq,read,eq]
  simp [edge,pair,terminal,double_zero]

end GroupOptimization.DeltaModularIP.Shared.Terminal.NewTip

end

/-! # Restoring a single column at a terminal after rank induction -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open NewTip Relations
open scoped Classical

theorem tipDraw_of_project (project : (
    open Finset Matrix Module Binary Function Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (c : K) (m : M) (χ : K →ₗ[ZMod 2] ZMod 2),
      Public Q t → Traces S Q t → Strong S Q → Tip S Q t c m χ →
      let p := (LinearMap.id : K →ₗ[ZMod 2] K) + χ.smulRight c
      let D := S \ {c}
      let B := Q.map p
      rk (whole D B) + 1 = rk (whole S Q) ∧ Strong D B ∧
      ∃ u : K →ₗ[ZMod 2] Bits M, Public B u ∧ Traces D B u ∧ ∀ x ∈ Q, u (p x) = t x)) :
    open Finset Matrix Module Binary Function Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (c : K) (m : M) (χ : K →ₗ[ZMod 2] ZMod 2),
      Public Q t → Traces S Q t → Strong S Q → Tip S Q t c m χ →
      DrawThrough (rk (whole S Q) - 1) → Drawing S Q t := by
  intro K _ _ _ M _ S Q t c m χ pub tr strong tip ih
  let p := (LinearMap.id : K →ₗ[ZMod 2] K) + χ.smulRight c
  let D := S \ {c}
  let B := Q.map p
  have val (x) : p x = x + χ x • c := rfl
  obtain ⟨rank,connected,u,publicU,traces,acts⟩ := project S Q t c m χ pub tr strong tip
  have le : rk (whole D B) ≤ rk (whole S Q) - 1 := by
    change rk (whole D B) + 1 = _ at rank
    omega
  obtain ⟨V,inst,h,injH,publicH,simple⟩ := ih D B u le publicU traces connected
  have zero : p c = 0 := by rw [val,tip.2.2.1,one_smul,twice]
  have stay (x) (hx : x ∈ D) : p x = x := by
    rw [val,tip.2.2.2 x hx,zero_smul,add_zero]
  have image : whole S Q ≤ (whole D B).comap p := by
    apply sup_le
    · exact fun x hx ↦ Submodule.mem_sup_left (show p x ∈ B from ⟨x,hx,rfl⟩)
    apply Submodule.span_le.mpr
    intro x hx
    change p x ∈ whole D B
    by_cases eq : x = c
    · rw [eq,zero]
      exact Submodule.zero_mem _
    have hit : x ∈ D := ⟨hx,eq⟩
    rw [stay x hit]
    exact Submodule.mem_sup_right (Submodule.subset_span hit)
  let f := (collapse (move m)).comp (h.comp p) + χ.smulRight (edge (V := V) m)
  have read (x) : f x = collapse (move m) (h (p x)) + χ x • edge m := rfl
  refine ⟨V ⊕ Unit,inferInstance,f,?_,?_,?_⟩
  · intro x hx y hy eq
    rw [read,read] at eq
    have same := congrFun eq (.inl m)
    rw [recover,recover] at same
    rw [same] at eq
    have px : p x = p y := injH (image hx) (image hy)
      (rename_inj (NewTip.inj m) (add_right_cancel eq))
    rw [val,val,same] at px
    exact add_right_cancel px
  · intro x hx
    rw [read,publicH _ ⟨x,hx,rfl⟩,acts x hx,tip.2.1 x hx,restore]
  intro x hx
  by_cases eq : x = c
  · rw [eq,read,zero,map_zero,map_zero,zero_add,tip.2.2.1,one_smul]
    exact .inr ⟨_,_,rfl⟩
  have hit : x ∈ D := ⟨hx,eq⟩
  rw [read,stay x hit,tip.2.2.2 x hit,zero_smul,add_zero]
  exact (simple _ hit).rename _

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Drawing a configuration with a terminal tip -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

theorem tipDraw :
    open Finset Matrix Module Binary Function Clique Relations Block in
    open scoped Classical in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
      (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (c : K) (m : M) (χ : K →ₗ[ZMod 2] ZMod 2),
      Public Q t → Traces S Q t → Strong S Q → Tip S Q t c m χ →
      DrawThrough (rk (whole S Q) - 1) → Drawing S Q t := tipDraw_of_project tipProject

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # The complete representation theorem with and without unused vertices -/


/-! # Disjoint connections by a matching of unmarked closed neighbors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {V : Type} {U T J S X Y : Set V} {N L : V → Set V} {u v : V}

def Choices (U : Set V) (N : V → Set V) (p : V → V) :=
  Set.InjOn p U ∧ ∀ x ∈ U, p x ∈ N x

def Separate (U D : Set V) (N : V → Set V) :=
  ∃ X ⊆ U, X.Nonempty ∧ (hood N X \ X).ncard < (D ∩ (X ∪ hood N X)).ncard

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # In every forward closed region the matching injects nonterminals
into unmarked vertices. -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal.Following

open scoped Classical

variable {V : Type} {U T D : Set V} {N : V → Set V} {p : V → V}

inductive Reaches (U T : Set V) (p : V → V) : V → V → Prop
  | stop {t} (ht : t ∈ T) : Reaches U T p t t
  | step {x t} (hx : x ∈ U) (path : Reaches U T p (p x) t) : Reaches U T p x t

theorem Reaches.target {x t : V} (h : Reaches U T p x t) : t ∈ T := by
  induction h with
  | stop ht => exact ht
  | step _ _ ih => exact ih

theorem Reaches.unique (apart : Disjoint U T) {x t : V} (h : Reaches U T p x t)
    {s : V} (k : Reaches U T p x s) : t = s := by
  induction h with
  | stop ht =>
    cases k with
    | stop => rfl
    | step hx _ => exact (Set.disjoint_left.mp apart hx ht).elim
  | step hx _ ih =>
    cases k with
    | stop ht => exact (Set.disjoint_left.mp apart hx ht).elim
    | step _ path => exact ih path

theorem count [Fintype V] (choices : Choices U N p)
    (next : ∀ x ∈ U, p x ∈ (U ∪ T) \ D)
    (X : Set V) (sub : X ⊆ U ∪ T) (closed : ∀ x ∈ X, x ∈ U → p x ∈ X) :
    (X ∩ D).ncard ≤ (X ∩ T).ncard := by
  have inU (x : ↥(X \ T)) : x.val ∈ U := (sub x.property.1).resolve_right x.property.2
  let f : ↥(X \ T) → ↥(X \ D) := fun x ↦
    ⟨p x.val, closed _ x.property.1 (inU x), (next _ (inU x)).2⟩
  have inj : Function.Injective f := fun x y eq ↦
    Subtype.ext (choices.1 (inU x) (inU y) (congrArg Subtype.val eq))
  have le := Fintype.card_le_of_injective f inj
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq] at le
  have a := Set.ncard_inter_add_ncard_sdiff_eq_ncard X T
  have b := Set.ncard_inter_add_ncard_sdiff_eq_ncard X D
  omega

theorem arrive [Fintype V] (choices : Choices U N p)
    (next : ∀ x ∈ U, p x ∈ (U ∪ T) \ D) (sub : D ⊆ U ∪ T) :
    ∀ x ∈ D, ∃ t, Reaches U T p x t := by
  let X := {x ∈ U ∪ T | ¬ ∃ t, Reaches U T p x t}
  have closed : ∀ x ∈ X, x ∈ U → p x ∈ X := by
    intro x hx hu
    exact ⟨(next x hu).1, fun ⟨t,h⟩ ↦ hx.2 ⟨t,.step hu h⟩⟩
  have le := count choices next X (fun _ h ↦ h.1) closed
  have zero : X ∩ T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦
    ht.1.2 ⟨t,.stop ht.2⟩
  rw [zero, Set.ncard_empty] at le
  intro x hx
  by_contra h
  exact ((Set.ncard_pos (X ∩ D).toFinite).mpr ⟨x,⟨sub hx,h⟩,hx⟩).not_ge le

end GroupOptimization.DeltaModularIP.Shared.Terminal.Following

/-! # Following matching arcs to distinct terminals -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Following
open scoped Classical

theorem follow :
    open Finset Matrix Module Binary Function Clique Block in
    ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (T D : Set V) (p : V → V),
      Disjoint U T → D ⊆ U ∪ T → Choices U N p →
      (∀ x ∈ U, p x ∈ (U ∪ T) \ D) →
      ∃ g : V → V, (∀ x ∈ T, g x = x) ∧ (∀ x ∈ D, g x ∈ T) ∧ Set.InjOn g D ∧
        ∀ x ∈ D, pair x (g x) ∈ Bonds U N g := by
  intro V _ U N T D p apart sub choices next
  let g : V → V := fun x ↦ if h : ∃ t, Reaches U T p x t then h.choose else x
  have eq {x t} (path : Reaches U T p x t) : g x = t := by
    have h : ∃ t, Reaches U T p x t := ⟨t,path⟩
    rw [show g x = h.choose from dite_eq_left h]
    exact h.choose_spec.unique apart path
  have path {x} (hx : x ∈ D) : Reaches U T p x (g x) := by
    obtain ⟨t, ht⟩ := arrive choices next sub x hx
    rwa [eq ht]
  refine ⟨g, fun _ ht ↦ eq (.stop ht), fun _ hx ↦ (path hx).target, ?_, ?_⟩
  · intro x hx y hy same
    let X := {u ∈ U ∪ T | Reaches U T p u (g x)}
    have closed : ∀ u ∈ X, u ∈ U → p u ∈ X := by
      intro u hu um
      refine ⟨(next _ um).1, ?_⟩
      have route := hu.2
      change Reaches U T p (p u) (g x)
      generalize g x = t at route ⊢
      cases route with
      | stop ht => exact (Set.disjoint_left.mp apart um ht).elim
      | step _ h => exact h
    have only : X ∩ T ⊆ {g x} := fun _ h ↦ (eq (.stop h.2)).symm.trans (eq h.1.2)
    have le := (count choices next X (fun _ h ↦ h.1) closed).trans (Set.ncard_le_ncard only)
    rw [Set.ncard_singleton] at le
    exact Set.ncard_le_one_iff_subsingleton.mp le ⟨⟨sub hx,path hx⟩,hx⟩
      ⟨⟨sub hy,same.symm ▸ path hy⟩,hy⟩
  have connected {x t} (route : Reaches U T p x t) : pair x t ∈ Bonds U N g := by
    induction route with
    | stop => rw [self_pair]; exact Submodule.zero_mem _
    | step hu r ih =>
      exact through _ (bond hu (choices.2 _ hu) ((eq (.step hu r)).trans (eq r).symm)) ih
  exact fun _ hx ↦ connected (path hx)

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Disjoint connections or a set with too few outside neighbors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}

def Blocked (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (D T : Set V) :=
  ∃ U ⊆ covered S f \ T, U.Nonempty ∧
    (gate S f U).ncard < (D ∩ (U ∪ gate S f U)).ncard

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # Closed neighborhoods and disjoint paths to prescribed terminals -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Relations Function
open scoped Classical

namespace Connections

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {V : Type} {S : Set K} {f : K →ₗ[ZMod 2] Bits V}

/-- The external part of the closed neighborhood is exactly the gate. -/
theorem gate_eq (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (X : Set V) :
    gate S f X = hood (moves S f ∅) X \ X := by
  ext v
  constructor
  · rintro ⟨⟨x,⟨hx,u,hu,hit⟩,hv⟩,off⟩
    have ne : v ≠ u := by rintro rfl; exact off hu
    exact ⟨⟨u,hu,.inr ⟨⟨x,⟨hx,u,rfl,hit⟩,hv⟩,ne⟩,Set.notMem_empty _⟩,off⟩
  rintro ⟨⟨u,hu,hit,_⟩,off⟩
  rcases hit with rfl | ⟨⟨x,⟨hx,w,hw,mem⟩,hv⟩,_⟩
  · exact (off hu).elim
  change w = u at hw
  subst w
  exact ⟨⟨x,⟨hx,u,hu,mem⟩,hv⟩,off⟩

/-- Every nontrivial adjacent pair inside a fiber comes from an internal column. -/
theorem lift_bonds [Fintype V] (edges : ∀ x ∈ S, Simple (f x)) (U : Set V) (g : V → V) :
    Bonds U (moves S f ∅) g ≤ (lin (internal S f g)).map f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,_,v,⟨hit,_⟩,same,rfl⟩
  rcases hit with rfl|⟨⟨x,⟨hx,w,wu,hw⟩,hv⟩,ne⟩
  · rw [self_pair]
    exact Submodule.zero_mem _
  change w = u at wu
  subst w
  obtain ⟨a,eq⟩ := Star.end_at (edges x hx) hv
  rw [eq] at hw
  have ua : u = a := (mem_pair.mp hw).elim And.left (fun e ↦ (ne e.1.symm).elim)
  subst a
  exact ⟨x,Submodule.subset_span ⟨hx,by rw [eq,collapse_pair,same,self_pair]⟩,eq⟩

theorem paths_of_link (link : (
    open Finset Matrix Module Binary Clique Block in
    ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (T D : Set V),
      Disjoint U T → D ⊆ U ∪ T → (∀ u ∈ U, u ∈ N u) → (∀ u ∈ U, N u ⊆ U ∪ T) →
      Separate U D N ∨
      ∃ g : V → V, (∀ x ∈ T, g x = x) ∧ (∀ x ∈ D, g x ∈ T) ∧ Set.InjOn g D ∧
        ∀ x ∈ D, pair x (g x) ∈ Bonds U N g)) :
    open Finset Matrix Module Binary Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {V : Type} [Fintype V] (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (D T : Set V),
      (∀ x ∈ S, Simple (f x)) → D ⊆ covered S f ∪ T →
      Blocked S f D T ∨ ∃ g, Sends S f D T g ∧ Set.InjOn g D := by
  intro K _ _ _ V _ S f D T edges sub
  let U := covered S f \ T
  let N := moves S f ∅
  have incl : covered S f ∪ T ⊆ U ∪ T := by
    intro v hv
    by_cases root : v ∈ T
    · exact .inr root
    exact .inl ⟨hv.resolve_right root,root⟩
  have self : ∀ u ∈ U, u ∈ N u := fun _ _ ↦ ⟨.inl rfl,Set.notMem_empty _⟩
  have target : ∀ u ∈ U, N u ⊆ U ∪ T := by
    rintro u hu v ⟨hit,_⟩
    rcases hit with rfl|⟨⟨x,hx,hv⟩,_⟩
    · exact .inl hu
    exact incl (.inl ⟨x,hx.1,hv⟩)
  rcases link U N T D Set.disjoint_sdiff_left (sub.trans incl) self target with
    ⟨X,xs,ne,low⟩ | ⟨g,fixes,sends,inj,paths⟩
  · left
    refine ⟨X,xs,ne,?_⟩
    have eq : X ∪ (hood N X \ X) = X ∪ hood N X := by
      ext v
      rw [Set.mem_union,Set.mem_sdiff,Set.mem_union]
      tauto
    rw [gate_eq,eq]
    exact low
  exact .inr ⟨g,⟨fixes,sends,fun x hx ↦ lift_bonds edges U g (paths x hx)⟩,inj⟩

theorem preserve [Fintype V] {g : V → V} {z : Bits V} (inj : Set.InjOn g (support z)) :
    wt z ≤ wt (collapse g z) := by
  have hit (u : support z) : g u ∈ support (collapse g z) := by
    change collapse g z (g u) ≠ 0
    rw [collapse_apply,Finset.sum_eq_single_of_mem u.val (Set.mem_toFinset.mpr rfl)]
    · exact u.property
    exact fun v hv ne ↦ by_contra fun nz ↦ ne (inj nz u.property (Set.mem_toFinset.mp hv))
  rw [wt,wt,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective (fun u : support z ↦
    (⟨g u,hit u⟩ : support (collapse g z))) fun u v eq ↦
      Subtype.ext (inj u.property v.property (congrArg Subtype.val eq))

theorem four_of_paths (paths : (
    open Finset Matrix Module Binary Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {V : Type} [Fintype V] (S : Set K) (f : K →ₗ[ZMod 2] Bits V) (D T : Set V),
      (∀ x ∈ S, Simple (f x)) → D ⊆ covered S f ∪ T →
      Blocked S f D T ∨ ∃ g, Sends S f D T g ∧ Set.InjOn g D)) :
    open Finset Matrix Module Binary Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
      (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
      Sketch S Q t h → ∀ x ∈ whole S Q, wt (h x) = 4 →
      Blocked S h (support (h x)) (roots M V) ∨ ∃ g, Inner S h x g := by
  intro K _ _ _ M V _ _ S Q t h sk x hx size
  rcases paths S h (support (h x)) (roots M V) sk.edges (support_whole sk hx) with
    blocked|⟨g,send,inj⟩
  · exact .inl blocked
  exact .inr ⟨g,send,(show 3 ≤ wt (h x) by omega).trans (preserve inj)⟩

end Connections

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # The blocked four-point word and the last projected spoke -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}
    {a b c : K} {h : K →ₗ[ZMod 2] Bits (M ⊕ V)}

def window (S : Set K) (H : Submodule (ZMod 2) K) (p : K →ₗ[ZMod 2] K) (a b : K) :=
  (S ∩ (H : Set K)) ∪ {p a,p b}

structure Corner (S : Set K) (H : Submodule (ZMod 2) K) (p : K →ₗ[ZMod 2] K)
    (h : K →ₗ[ZMod 2] Bits V) (a b c : K) (U Z : Set V) : Prop where
  used : U ⊆ covered (window S H p a b) h
  some : U.Nonempty
  small : Z.ncard ≤ 3
  gate_le : gate (window S H p a b) h U ⊆ Z
  ends : support (h (a+b)) ⊆ U ∪ Z
  extra : (support (h (p c)) \ (U ∪ Z)).ncard ≤ 1

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # The projected spokes and the hyperplane columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}
    {a b c : K} {h : K →ₗ[ZMod 2] Bits (M ⊕ V)}
variable [Fintype K]

omit [Fintype K] in
theorem Crossing.on {W : Type} {f : K →ₗ[ZMod 2] Bits W}
    (cross : Crossing S H e f a b c) :
    a ∈ outside S H \ {e} ∧ b ∈ outside S H \ {e} ∧ c ∈ outside S H \ {e} := by
  rw [cross.triple]
  simp

theorem Fan.in_drop (_fan : Fan S Q H e p) (hx : x ∈ outside S H \ {e}) :
    p x ∈ drop S e p := ⟨x,⟨hx.1.1,hx.2⟩,rfl⟩

theorem Fan.inside (fan : Fan S Q H e p) (hx : x ∈ S) (mem : x ∈ H) :
    x ∈ drop S e p := by
  have ne : x ≠ e := fun eq ↦ fan.pivot.mem.2 (eq ▸ mem)
  exact ⟨x,⟨hx,ne⟩,fan.pivot.fixes _ mem⟩

theorem Fan.window_sub (fan : Fan S Q H e p) (cross : Crossing S H e h a b c) :
    window S H p a b ⊆ drop S e p := by
  rintro x (⟨hx,mem⟩|eq|eq)
  · exact fan.inside hx mem
  · exact eq.symm ▸ fan.in_drop cross.on.1
  exact eq.symm ▸ fan.in_drop cross.on.2.1

theorem Fan.all_drop (fan : Fan S Q H e p) (cross : Crossing S H e h a b c) :
    drop S e p = insert (p c) (window S H p a b) := by
  refine Set.Subset.antisymm ?_ (Set.insert_subset (fan.in_drop cross.on.2.2)
    (fan.window_sub cross))
  rintro _ ⟨x,hx,rfl⟩
  by_cases mem : x ∈ H
  · rw [fan.pivot.fixes _ mem]
    exact .inr (.inl ⟨hx.1,mem⟩)
  have hit : x ∈ outside S H \ {e} := ⟨⟨hx.1,mem⟩,hx.2⟩
  rw [cross.triple] at hit
  rcases hit with hx|hx|hx <;> simp [window,show x = _ from hx]

theorem Fan.add (fan : Fan S Q H e p) (hx : x ∈ outside S H) (hy : y ∈ outside S H) :
    p x + p y = x + y := by
  rw [← map_add,fan.pivot.fixes _ (fan.pivot.toHyper.cross hy hx)]

theorem Fan.only_window (fan : Fan S Q H e p) (cross : Crossing S H e h a b c) :
    a+b ∈ lin (window S H p a b) := by
  rw [← fan.add cross.on.1.1 cross.on.2.1.1]
  exact Submodule.add_mem _ (Submodule.subset_span (.inr (.inl rfl)))
    (Submodule.subset_span (.inr (.inr rfl)))

variable [Fintype M] [Fintype V]

theorem Fan.supports (fan : Fan S Q H e p) (cross : Crossing S H e h a b c)
    (d : Sketch (drop S e p) Q t h) :
    support (h (a+b)) = support (h (p a)) ∪ support (h (p b)) := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rw [← fan.add cross.on.1.1 cross.on.2.1.1,map_add]
    exact Function.support_add _ _
  have lo : (support (h (a+b))).ncard = 4 := cross.four
  have l : (support (h (p a))).ncard ≤ 2 := (d.edges _ (fan.in_drop cross.on.1)).light
  have r : (support (h (p b))).ncard ≤ 2 := (d.edges _ (fan.in_drop cross.on.2.1)).light
  exact (Set.ncard_union_le _ _).trans (by omega)

end GroupOptimization.DeltaModularIP.Shared.Terminal

end

/-! # The unique nonsimple even word on four vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Function Relations
open scoped Classical

theorem Simple.two {M : Type} {x : Bits M} (s : Simple x) (nz : x ≠ 0) :
    wt x = 2 := by
  obtain ⟨a,b,rfl⟩ := s.resolve_left nz
  have ne : a ≠ b := by rintro rfl; exact nz (self_pair _)
  exact Set.ncard_eq_two.mpr ⟨a,b,ne,support_pair ne⟩

theorem fourWord :
    open Finset Matrix Module Binary Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {N : Type} [Fintype N] (X : Set K) (B : Submodule (ZMod 2) K)
      (v : K →ₗ[ZMod 2] Bits N), Interface X B v → ∃ w, special B v w := by
  intro K _ _ _ N _ X B v intf
  let u : Bits N := fun _ ↦ 1
  have card : wt u = 4 := by
    rw [wt,show support u = Set.univ by ext; simp [u,mem_support],
      Set.ncard_univ,Nat.card_eq_fintype_card,intf.card]
  have even_u : u ∈ even N := by
    apply LinearMap.mem_ker.mpr
    simp [parity,u,intf.card]
    decide
  obtain ⟨w,hw,eq⟩ := intf.pub.full.ge even_u
  have nz : w ≠ 0 := by
    intro zero
    rw [← eq,zero,map_zero] at card
    simp [wt] at card
  refine ⟨w,hw,nz,eq,fun x hx ↦ ⟨?_,?_⟩⟩
  · rintro s rfl
    rw [eq] at s
    have low := s.light
    omega
  intro ne
  have ev := intf.pub.full.le (show v x ∈ B.map v from ⟨x,hx,rfl⟩)
  apply of_light_even ev
  have off : Disjoint (support (v x)) (support (v x + u)) := by
    refine Set.disjoint_left.mpr fun i hi hit ↦ hit ?_
    exact sum_zero.mpr (nz_one hi)
  have total : wt (v x) + wt (v x + u) ≤ 4 := by
    unfold wt
    rw [← Set.ncard_union_eq off,← intf.card,← Nat.card_eq_fintype_card,← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  by_contra! high
  have s := of_light_even ((even N).add_mem ev even_u) (by omega)
  have n : v x + u ≠ 0 := fun zero ↦ ne (intf.pub.inj hx hw
    (((eq_neg_of_add_eq_zero_left zero).trans (minus_eq _)).trans eq.symm))
  have two := s.two n
  omega

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # The plane traced by a matching between complementary pairs of roots

The two paths together read the four-bit word. Either path alone gives
a second independent word, while the original pair has distinct images
and cannot lie in the span of internal columns.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Module Function Relations
open scoped Classical

namespace MatchingPlane

theorem count {M : Type} [Fintype M] {x : Bits M} {g : M → M}
    (simple : Simple x) (nz : x ≠ 0) (inj : Set.InjOn g (support x))
    (off : ∀ a ∈ support x, g a ∉ support x) :
    collapse g x ≠ 0 ∧ wt (x + collapse g x) = 4 := by
  have two := simple.two nz
  have second : wt (collapse g x) = 2 := by
    obtain ⟨a,b,rfl⟩ := simple.resolve_left nz
    have ne : a ≠ b := by rintro rfl; exact nz (self_pair _)
    have diff : g a ≠ g b := by
      rw [support_pair ne] at inj
      exact fun eq ↦ ne (inj (.inl rfl) (.inr rfl) eq)
    rw [collapse_pair,wt,support_pair diff,Set.ncard_pair diff]
  have dis : Disjoint (support x) (support (collapse g x)) := by
    apply Set.disjoint_left.mpr
    intro i hi hit
    obtain ⟨a,ha,rfl⟩ := send_support _ _ hit
    exact off _ ha hi
  have union : support (x + collapse g x) = support x ∪ support (collapse g x) := by
    ext i
    by_cases zero : x i = 0
    · simp [mem_support,zero]
    have other : collapse g x i = 0 :=
      not_ne_iff.mp (Set.disjoint_left.mp dis (show i ∈ support x from zero))
    simp [mem_support,other]
  constructor
  · intro bad
    simp [bad,wt] at second
  rw [wt,union,Set.ncard_union_eq dis]
  exact congrArg₂ (· + ·) two second

theorem rank {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {P B : Submodule (ZMod 2) K} {w y x : K} (dim : rk B = 3) (sub : P ≤ B)
    (hw : w ∈ P) (nw : w ≠ 0) (hy : y ∈ P) (ny : y ≠ 0) (diff : y ≠ w)
    (hx : x ∈ B) (out : x ∉ P) : rk P = 2 := by
  have miss : y ∉ lin {w} := fun h ↦ (one_point h).elim ny diff
  have lo : lin {w} ⊔ lin {y} ≤ P := sup_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy))
  have hi : P ⊔ lin {x} ≤ B := sup_le sub (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have lower := Submodule.finrank_mono lo
  have upper := Submodule.finrank_mono hi
  rw [Submodule.finrank_sup_span_singleton miss,
    show finrank (ZMod 2) (lin {w}) = 1 from finrank_span_singleton nw] at lower
  rw [Submodule.finrank_sup_span_singleton out] at upper
  unfold rk at dim ⊢
  omega

end MatchingPlane

theorem traceMatching :
    open Finset Matrix Binary Clique Block in
    ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
      {N W : Type} [Fintype N] [Fintype W] (X : Set K) (B : Submodule (ZMod 2) K)
      (v : K →ₗ[ZMod 2] Bits N) (h : K →ₗ[ZMod 2] Bits (N ⊕ W)),
      Interface X B v → Sketch X B v h → rk B = 3 → B ≤ lin X →
      ∀ w, special B v w → ∀ x ∈ B, x ≠ 0 → x ≠ w →
      let D := support (h x)
      ∀ g, Sends X h D (roots N W \ D) g → Set.InjOn g D →
        ∃ P, Plane X B w P ∧ x ∉ P := by
  intro K _ _ _ N W _ _ X B v h intf d dim _ w special x hx nz diff D g sends inj
  have sub : B ≤ whole X B := le_sup_left
  have simple : Simple (h x) := by
    rw [d.acts _ hx]
    exact ((special.2.2.2 x hx).mpr diff).terminal_map W
  have nonzero : h x ≠ 0 := fun eq ↦
    nz (d.inj (sub hx) (sub B.zero_mem) (eq.trans (map_zero h).symm))
  obtain ⟨live,four⟩ := MatchingPlane.count simple nonzero inj fun a ha ↦ (sends.sends _ ha).2
  let A := internal X h g
  let P := lin A ⊓ B
  have inside : A ⊆ X := fun _ i ↦ i.1
  have upper : lin A ≤ whole X B := (Submodule.span_mono inside).trans le_sup_right
  have outside : x ∉ P := by
    have kill : lin A ≤ LinearMap.ker ((collapse g).comp h) :=
      Submodule.span_le.mpr fun _ i ↦ LinearMap.mem_ker.mpr i.2
    exact fun hit ↦ live (LinearMap.mem_ker.mp (kill hit.1))
  have roots_x := (d.roots_iff intf.pub (sub hx)).mpr hx
  obtain ⟨u,hu,eq⟩ := send_delta _ sends.path
  have ub : u ∈ B := by
    apply (d.roots_iff intf.pub (upper hu)).mp
    rw [eq]
    apply (support_add _ _).trans
    refine Set.union_subset roots_x ?_
    intro i hi
    obtain ⟨a,ha,rfl⟩ := send_support _ _ hi
    exact (sends.sends _ ha).1
  rw [← eq] at four
  have uw : u = w := by
    by_contra no
    have low := (((special.2.2.2 u ub).mpr no).terminal_map W).light
    rw [← d.acts _ ub] at low
    omega
  subst u
  have hw : w ∈ P := ⟨hu,special.1⟩
  obtain ⟨a,ha⟩ := Function.ne_iff.mp nonzero
  obtain ⟨y,hy,read⟩ := sends.path a ha
  have ne : a ≠ g a := fun same ↦ (sends.sends a ha).2 (same ▸ (show a ∈ D from ha))
  have two : wt (h y) = 2 := by rw [read,wt,support_pair ne,Set.ncard_pair ne]
  have yb : y ∈ B := by
    apply (d.roots_iff intf.pub (upper hy)).mp
    rw [read,support_pair ne]
    exact Set.insert_subset (roots_x ha) (Set.singleton_subset_iff.mpr (sends.sends a ha).1)
  have ny : y ≠ 0 := by intro zero; simp [zero,wt] at two
  have yw : y ≠ w := by intro same; rw [same,four] at two; contradiction
  have rank := MatchingPlane.rank dim inf_le_right hw special.2.1 ⟨hy,yb⟩ ny yw hx outside
  exact ⟨P,⟨inf_le_right,rank,hw,A,inside,rfl⟩,outside⟩

end GroupOptimization.DeltaModularIP.Shared.Terminal

/-! # Grouping the four spokes with every column incident to the blocked set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}
    {a b c : K} {h : K →ₗ[ZMod 2] Bits (M ⊕ V)}

structure Encloses (S : Set K) (H : Submodule (ZMod 2) K) (p : K →ₗ[ZMod 2] K)
    (h : K →ₗ[ZMod 2] Bits V) (X : Set K) (U Z : Set V) (c : K) : Prop where
  sub : X ⊆ S
  outer : outside S H ⊆ X
  last : c ∈ X
  size : Z.ncard ≤ 3
  ends : ∀ x ∈ X, x ≠ c → support (h (p x)) ⊆ U ∪ Z
  extra : (support (h (p c)) \ (U ∪ Z)).ncard ≤ 1
  meets : ∃ x ∈ X, ∃ v ∈ U, v ∈ support (h (p x))
  misses : ∀ x ∈ S \ X, Disjoint (support (h x)) U

end GroupOptimization.DeltaModularIP.Shared.Terminal

end
