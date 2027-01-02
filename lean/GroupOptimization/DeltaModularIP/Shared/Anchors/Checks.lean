import GroupOptimization.DeltaModularIP.Shared.Signal.Route

/-! # Sparse representatives for equality tests at the ends of a path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Anchors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def masked (D : Set I) (w : Bits I) := fun i ↦ if i ∈ D then w i else 0

def distinguished (H : Bits I ≃ₗ[ZMod 2] Bits I) (c : I → C) (p : Bits C → I) :=
  ∀ v : Bits C, (∀ i, H.symm (v ∘ c) (p i) = 0) → v ∘ c = 0

abbrev Colors (T : Type) := Bits T → ZMod 2

def color [Fintype T] (P : Road n S T) (i : Label n) : Colors T := fun z ↦ ends P 0 z i

end GroupOptimization.DeltaModularIP.Shared.Anchors

end

/-! # Selecting checks that determine the totals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Anchors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

abbrev cap (S C : Type) [Fintype S] [Fintype C] :=
  Fintype.card C * Fintype.card (Bits (Bits C) × Bits S)

def control [Fintype I] (H : Bits I ≃ₗ[ZMod 2] Bits I) (p : Bits C → I)
    (Y : I → Bits S) (y : Bits I) :=
  ((H.symm y) ∘ p,evaluate Y (H.symm y))

def works [Fintype I] (H : Bits I ≃ₗ[ZMod 2] Bits I) (c : I → C)
    (p : Bits C → I) (Y : I → Bits S) (D : Set I) :=
  ∀ v : Bits C, control H p Y (masked D (v ∘ c)) = control H p Y (v ∘ c)

end GroupOptimization.DeltaModularIP.Shared.Anchors

end

/-! # Distinguishing lifted words and preserving their control values -/

namespace GroupOptimization.DeltaModularIP.Shared.Anchors

open Relations Border

theorem tests :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Timed Signal in
    ∀ {I C : Type} [Nonempty I] (H : Bits I ≃ₗ[ZMod 2] Bits I) (c : I → C),
      ∃ p, distinguished H c p := by
  intro I C _ H c
  have pick (v : Bits C) : ∃ i, H.symm (v ∘ c) i = 0 → v ∘ c = 0 := by
    by_cases h : v ∘ c = 0
    · exact ⟨Classical.arbitrary I, fun _ ↦ h⟩
    have ne : H.symm (v ∘ c) ≠ 0 := fun eq ↦ h (H.symm.injective (eq.trans (map_zero _).symm))
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext ne)
    exact ⟨i,fun zero ↦ (hi zero).elim⟩
  choose p hp using pick
  exact ⟨p,fun v zero ↦ hp v (zero v)⟩

theorem selectOf (few : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Timed Signal in
    ∀ {I C E : Type} [Fintype I] [Fintype C] [Fintype E] [AddCommGroup E]
      (c : I → C) (f : Bits I → E), (∀ x y, f (x+y) = f x + f y) →
      ∃ D : Set I, D.ncard ≤ Fintype.card C * Fintype.card E ∧
        ∀ v : Bits C, f (masked D (v ∘ c)) = f (v ∘ c))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Timed Signal in
    ∀ {I C S : Type} [Fintype I] [Nonempty I] [Fintype C] [Fintype S]
      (H : Bits I ≃ₗ[ZMod 2] Bits I) (c : I → C) (Y : I → Bits S),
      ∃ (p : Bits C → I) (D : Set I), D.ncard ≤ cap S C ∧ distinguished H c p ∧
        works H c p Y D := by
  classical
  intro I C S _ _ _ _ H c Y
  obtain ⟨p,dist⟩ := tests H c
  have add (x y : Bits I) : control H p Y (x+y) = control H p Y x + control H p Y y := by
    apply Prod.ext
    · funext i
      simp [control]
    · funext s
      simp [control, evaluate, add_mul, Finset.sum_add_distrib]
  obtain ⟨D,small,keep⟩ := few c (control H p Y) add
  exact ⟨p,D,small,dist,keep⟩

theorem respond :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Timed Signal in
    ∀ {I C S : Type} [Fintype I] (H : Bits I ≃ₗ[ZMod 2] Bits I) (c : I → C)
      (p : Bits C → I) (Y : I → Bits S) (D : Set I), works H c p Y D →
      ∀ v : Bits C, ∃ x, H x + (v ∘ c) = masked D (v ∘ c) ∧
        (∀ u, x (p u) = 0) ∧ evaluate Y x = 0 := by
  intro I C S _ H c p Y D keep v
  have check := keep v
  unfold control at check
  obtain ⟨pins,totals⟩ := Prod.mk.inj check
  refine ⟨H.symm (masked D (v ∘ c)) - H.symm (v ∘ c), ?_, ?_, ?_⟩
  · rw [map_sub, H.apply_symm_apply, H.apply_symm_apply, sub_add_cancel]
  · intro u
    exact sub_eq_zero.mpr (congrFun pins u)
  · funext s
    simp only [evaluate, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    exact sub_eq_zero.mpr (congrFun totals s)

theorem determine :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Timed Signal in
    ∀ {I C S : Type} [Fintype I] (H : Bits I ≃ₗ[ZMod 2] Bits I) (c : I → C)
      (p : Bits C → I) (Y : I → Bits S) (D : Set I), distinguished H c p → works H c p Y D →
      ∀ x, (∀ u, x (p u) = 0) → (∃ v : Bits C, H x = masked D (v ∘ c)) → x = 0 := by
  rintro I C S _ H c p Y D dist keep x zero ⟨v,hx⟩
  have check := keep v
  unfold control at check
  rw [← hx, H.symm_apply_apply] at check
  have van : v ∘ c = 0 := by
    apply dist v
    intro u
    exact (congrFun (Prod.mk.inj check).1 u).symm.trans (zero u)
  apply H.injective
  rw [hx, van, map_zero]
  funext i
  simp [masked]

end GroupOptimization.DeltaModularIP.Shared.Anchors

/-! # Endpoint equations with one large equality class -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Anchors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

structure Panel (n : ℕ) where
  bulk : Set (Label n)
  pins : Set (Label n)
  tie : Label n → Label n → Prop
  uses : ∀ i j, tie i j → i ∈ pins ∧ j ∈ pins

def agrees (D : Panel n) (v : Bits (Label n)) :=
  (∀ i ∈ D.bulk, ∀ j ∈ D.bulk, v i = v j) ∧ ∀ i j, D.tie i j → v i = v j

def solves [Fintype T] (P : Road n S T) (D : Panel n) :=
  (∀ z, ∃ x, agrees D (ends P x z) ∧ evaluate P.out x = 0) ∧
    ∀ x, agrees D (ends P x 0) → x = 0

def tally (S C : Type) [Fintype S] [Fintype C] :=
  cap S C + 2*Fintype.card (Bits C)

abbrev budget (S T : Type) [Fintype S] [Fintype T] :=
  tally S (Colors T)

def testPanel (r : Fin (n+1) → Label n) (c : Fin (n+1) → C)
    (p : Bits C → Fin (n+1)) (D : Set (Fin (n+1))) : Panel n where
  bulk := insert (0,false) (r '' Dᶜ)
  pins := r '' D ∪ Set.range (fun u : Bits C × Bool ↦ (p u.1,u.2))
  tie i j :=
    (∃ a ∈ D, ∃ b ∈ D, c a = c b ∧ i = r a ∧ j = r b) ∨
    ∃ u, i = (p u,false) ∧ j = (p u,true)
  uses := by
    rintro i j (⟨a,ha,b,hb,_,rfl,rfl⟩|⟨u,rfl,rfl⟩)
    · exact ⟨Or.inl ⟨_,ha,rfl⟩,Or.inl ⟨_,hb,rfl⟩⟩
    exact ⟨Or.inr ⟨(u,false),rfl⟩,Or.inr ⟨(u,true),rfl⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Anchors

end

/-! # The size and equations of the endpoint test panel -/

namespace GroupOptimization.DeltaModularIP.Shared.Anchors

open Relations Signal

theorem panelSize :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Border Timed in
    ∀ {n : ℕ} {C : Type} [Fintype C] (r : Fin (n+1) → Label n) (c : Fin (n+1) → C)
      (p : Bits C → Fin (n+1)) (D : Set (Fin (n+1))),
      (testPanel r c p D).pins.ncard ≤ D.ncard + 2*Fintype.card (Bits C) := by
  classical
  intro n C _ r c p D
  simp only [testPanel]
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add Set.ncard_image_le ?_)
  rw [← Set.image_univ]
  apply le_trans Set.ncard_image_le
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_bool, mul_comm]

theorem panelEquations :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Border Timed in
    ∀ {n : ℕ} {S T C : Type} [Fintype T] (P : Road n S T)
      (r : Fin (n+1) → Label n) (c : Fin (n+1) → C)
      (p : Bits C → Fin (n+1)) (D : Set (Fin (n+1))) x z,
      agrees (testPanel r c p D) (ends P x z) ↔
        (∀ u, x (p u) = 0) ∧ ∃ v : Bits C, ends P x z ∘ r = masked D (v ∘ c) := by
  classical
  intro n S T C _ P r c p D x z
  obtain ⟨_,through,zero,_⟩ := endRules P
  have pair (u) : ends P x z (p u,false) = ends P x z (p u,true) ↔ x (p u) = 0 := by
    rw [← through x z (p u)]
    exact (by decide : ∀ a b : ZMod 2, a = b ↔ a + b = 0) _ _
  constructor
  · rintro ⟨bulk,ties⟩
    refine ⟨fun u ↦ (pair u).mp (ties _ _ (.inr ⟨u,rfl,rfl⟩)), ?_⟩
    have common (s : C) : ∃ value, ∀ i ∈ D, c i = s → ends P x z (r i) = value := by
      by_cases used : ∃ j ∈ D, c j = s
      · obtain ⟨j,hj,eq⟩ := used
        exact ⟨ends P x z (r j),fun i hi e ↦ ties _ _
          (.inl ⟨i,hi,j,hj,e.trans eq.symm,rfl,rfl⟩)⟩
      exact ⟨0,fun i hi e ↦ (used ⟨i,hi,e⟩).elim⟩
    choose v hv using common
    refine ⟨v, ?_⟩
    funext i
    by_cases hi : i ∈ D
    · exact (hv _ i hi rfl).trans (ite_eq_left hi).symm
    have eq := bulk (r i) (.inr ⟨i,hi,rfl⟩) (0,false) (.inl rfl)
    exact (eq.trans (zero x z)).trans (ite_eq_right hi).symm
  · rintro ⟨pins,v,eq⟩
    have read (i) : ends P x z (r i) = if i ∈ D then v (c i) else 0 := congrFun eq i
    have van : ∀ i ∈ (testPanel r c p D).bulk, ends P x z i = 0 := by
      rintro i (rfl | ⟨a,ha,rfl⟩)
      · exact zero x z
      · exact (read a).trans (ite_eq_right ha)
    refine ⟨fun i hi j hj ↦ (van i hi).trans (van j hj).symm, ?_⟩
    rintro i j (⟨a,ha,b,hb,same,rfl,rfl⟩ | ⟨u,rfl,rfl⟩)
    · rw [read,read,ite_eq_left ha,ite_eq_left hb,same]
    exact (pair u).mpr (pins u)

end GroupOptimization.DeltaModularIP.Shared.Anchors

/-! # Cancelling duplicate contributions to an additive test -/

namespace GroupOptimization.DeltaModularIP.Shared.Anchors

open Relations
open scoped Classical

theorem sparse :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Border Timed Signal in
    ∀ {I C E : Type} [Fintype I] [Fintype C] [Fintype E] [AddCommGroup E]
      (c : I → C) (f : Bits I → E), (∀ x y, f (x+y) = f x + f y) →
      ∃ D : Set I, D.ncard ≤ Fintype.card C * Fintype.card E ∧
        ∀ v : Bits C, f (masked D (v ∘ c)) = f (v ∘ c) := by
  intro I C E _ _ _ _ c f add
  let good := {D : Set I | ∀ v : Bits C, f (masked D (v ∘ c)) = f (v ∘ c)}
  have full : Set.univ ∈ good := by
    intro v
    apply congrArg f
    funext i
    simp [masked]
  obtain ⟨D,ok,least⟩ := Set.exists_min_image good Set.ncard good.toFinite ⟨_,full⟩
  refine ⟨D,?_,ok⟩
  let key (i : D) := (c i.val, f (Pi.single i.val 1))
  have inj : Function.Injective key := by
    intro i j eq
    have eqc : c i.val = c j.val := congrArg Prod.fst eq
    have eqf : f (Pi.single i.val 1) = f (Pi.single j.val 1) := congrArg Prod.snd eq
    apply Subtype.ext
    by_contra ne
    let D' := D \ {i.val,j.val}
    have sub : D' ⊂ D :=
      ⟨Set.sdiff_subset, fun h ↦ (h i.property).2 (by simp)⟩
    apply (Set.ncard_lt_ncard sub).not_ge
    apply least
    intro v
    rw [← ok v]
    have agree : f (Pi.single i.val (v (c i.val))) = f (Pi.single j.val (v (c j.val))) := by
      rw [eqc]
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (v (c j.val)) with e | e
      · simp [e]
      · rw [e,eqf]
    have swap : masked D' (v ∘ c) + Pi.single j.val (v (c j.val)) =
        masked D (v ∘ c) + Pi.single i.val (v (c i.val)) := by
      funext x
      by_cases xi : x = i.val
      · subst x
        simp [masked,D',i.property,ne,show ∀ y : ZMod 2, y + y = 0 by decide]
      by_cases xj : x = j.val
      · subst x
        simp [masked,D',j.property,xi]
      simp [masked,D',xi,xj]
    have image := congrArg f swap
    rw [add,add,agree] at image
    exact add_right_cancel image
  simpa [Fintype.card_prod, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
    Fintype.card_le_of_injective key inj

end GroupOptimization.DeltaModularIP.Shared.Anchors

/-! # A basis of endpoint readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Anchors

open Relations Border Signal

theorem basis :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Timed in
    ∀ {n : ℕ} {S T : Type} [Fintype T] (P : Road n S T),
      ∃ (r : Fin (n+1) → Label n) (H : Bits (Fin (n+1)) ≃ₗ[ZMod 2] Bits (Fin (n+1))),
        ∀ x z i, ends P x z (r i) = H x i + color P (r i) z := by
  intro n S T _ P
  obtain ⟨add, through, _, _⟩ := endRules P
  have zero : ends P 0 0 = 0 := by
    have eq := add 0 0 0 0
    simp only [add_zero] at eq
    exact add_left_cancel (eq.symm.trans (add_zero _).symm)
  let f : Bits (Fin (n+1)) →ₗ[ZMod 2] Bits (Label n) :=
    { toFun := fun x ↦ ends P x 0
      map_add' := fun x y ↦ by simpa using add x y 0 0
      map_smul' := by
        intro a x
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;> simp [zero] }
  let rows := fun i ↦ f (Pi.single i 1)
  have eval (x : Bits (Fin (n+1))) : evaluate rows x = f x := by
    have sum : (∑ i, x i • (Pi.single i 1 : Bits (Fin (n+1)))) = x := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv => rhs; rw [← sum, map_sum]
    funext j
    simp [evaluate, rows, Finset.sum_apply]
  have det : detects rows := by
    intro x eq
    rw [eval] at eq
    change ends P x 0 = 0 at eq
    funext i
    rw [← through x 0 i, eq]
    simp
  obtain ⟨r, _, full⟩ := extractSquare rows det
  let H := (Replication.read (ZMod 2) r).comp f
  have inj : Function.Injective H := by
    intro x y eq
    apply sub_eq_zero.mp
    apply full
    have vanish : H (x-y) = 0 := by rw [map_sub, eq, sub_self]
    funext i
    change evaluate rows (x-y) (r i) = 0
    rw [eval]
    exact congrFun vanish i
  refine ⟨r, LinearEquiv.ofBijective H (Finite.injective_iff_bijective.mp inj), ?_⟩
  intro x z i
  have eq := add x 0 0 z
  rw [add_zero, zero_add] at eq
  exact congrFun eq (r i)

end GroupOptimization.DeltaModularIP.Shared.Anchors

/-! # A bounded set of exceptional endpoints suffices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Anchors

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

theorem selectTests :
    ∀ {I C S : Type} [Fintype I] [Nonempty I] [Fintype C] [Fintype S]
      (H : Bits I ≃ₗ[ZMod 2] Bits I) (c : I → C) (Y : I → Bits S),
      ∃ (p : Bits C → I) (D : Set I), D.ncard ≤ cap S C ∧ distinguished H c p ∧
        works H c p Y D := selectOf sparse

private theorem panelFromColors [Fintype S] [Fintype T] [Fintype C] (P : Road n S T)
    (r : Fin (n+1) → Label n) (H : Bits (Fin (n+1)) ≃ₗ[ZMod 2] Bits (Fin (n+1)))
    (c : Fin (n+1) → C) (u : Bits T → Bits C)
    (read : ∀ x z i, ends P x z (r i) = H x i + u z (c i)) :
    ∃ D : Panel n, D.pins.ncard ≤ tally S C ∧ solves P D := by
  obtain ⟨p,D,small,dist,good⟩ := selectTests H c P.out
  refine ⟨testPanel r c p D,(panelSize r c p D).trans (Nat.add_le_add_right small _),?_,?_⟩
  · intro z
    obtain ⟨x,eq,pins,out⟩ := respond H c p P.out D good (u z)
    refine ⟨x,(panelEquations _ _ _ _ _ _ _).mpr ⟨pins,u z,?_⟩,out⟩
    exact (funext (read x z)).trans eq
  intro x checks
  obtain ⟨pins,v,eq⟩ := (panelEquations _ _ _ _ _ _ _).mp checks
  apply determine H c p P.out D dist good _ pins
  refine ⟨v,Eq.trans ?_ eq⟩
  have zero := (endRules P).1 0 0 0 0
  rw [zero_add,zero_add,CharTwo.add_self_eq_zero] at zero
  funext i
  have h := read 0 0 i
  rw [zero,map_zero,Pi.zero_apply,Pi.zero_apply,zero_add] at h
  simp only [Function.comp_apply,read x 0 i,← h,add_zero]

theorem endTests :
    ∀ {n : ℕ} {S T : Type} [Fintype S] [Fintype T] (P : Road n S T), ∃ D : Panel n,
      D.pins.ncard ≤ budget S T ∧ solves P D := by
  intro n S T _ _ P
  obtain ⟨r,H,read⟩ := basis P
  exact panelFromColors P r H (color P ∘ r) (fun z w ↦ w z) read

end GroupOptimization.DeltaModularIP.Shared.Anchors

end
