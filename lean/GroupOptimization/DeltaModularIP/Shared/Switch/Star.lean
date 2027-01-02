import GroupOptimization.DeltaModularIP.Shared.Mark.Bond
import GroupOptimization.DeltaModularIP.Shared.PotentialTable.TableRecovery
import GroupOptimization.DeltaModularIP.Shared.Switch.Templates
import GroupOptimization.DeltaModularIP.Shared.TableCut.TableAvailable

/-! # Contracting a grounded star in a system of vertex readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Grid Function Relations Matrix BoxGrid Subdivision
open scoped Classical

namespace Ground

variable {E V I J : Type} {a z : E → V} {t : V → Option J}

def contact (a z : E → V) (t : V → Option J) (j : J) (e : E) :=
  (t (a e) = some j ∧ t (z e) = none) ∨ (t (a e) = none ∧ t (z e) = some j)

theorem labels (star : Star a z t) :
    ∃ l : J → E, Injective l ∧ (∀ j, contact a z t j (l j)) ∧
      ∀ j, t (a (l j)) ≠ t (z (l j)) := by
  have get (j : J) : ∃ e, contact a z t j e := star.2.2 j
  choose l ends using get
  refine ⟨l,?_,ends,?_⟩
  · intro i j eq
    have h := ends i
    rw [eq] at h
    rcases h with ⟨b,c⟩|⟨b,c⟩ <;> rcases ends j with ⟨d,e⟩|⟨d,e⟩
    · exact Option.some.inj (b.symm.trans d)
    · exact (Option.some_ne_none _ (b.symm.trans d)).elim
    · exact (Option.some_ne_none _ (c.symm.trans e)).elim
    exact Option.some.inj (c.symm.trans e)
  intro j
  rcases ends j with ⟨h,k⟩|⟨h,k⟩ <;> simp [h,k]

def prices (p : Bits (Option J)) : Bits J := fun j ↦ p (some j) - p none

variable [Fintype V] [Fintype J] {A : I → Bits V}

/-- Grounding the potential does not change any even row. -/
theorem row (even : Even A) (t : V → Option J) (p : Bits (Option J)) (i : I) :
    A i ⬝ᵥ (p ∘ t) = grouped A t i ⬝ᵥ prices p := by
  symm
  rw [dotProduct]
  simp only [grouped,sum_mul]
  rw [sum_comm]
  have eq (v : V) : (∑ j, (if t v = some j then A i v else 0) * prices p j) =
      A i v * (p (t v) - p none) := by
    cases h : t v with
    | none => simp
    | some j => simp [prices,ite_mul]
  simp_rw [eq,mul_sub]
  rw [sum_sub_distrib,← sum_mul,even i,zero_mul,sub_zero]
  rfl

theorem evaluate (even : Even A) (l : J → E) (ends : ∀ j, contact a z t j (l j))
    (p : Bits (Option J)) :
    Sum.elim (Subdivision.diff (ZMod 2) a z (p ∘ t)) (applyRows A (p ∘ t)) ∘ Sum.map l id =
      Sum.elim (prices p) (applyRows (grouped A t) (prices p)) := by
  funext k
  cases k with
  | inl j =>
    change p (t (z (l j))) - p (t (a (l j))) = p (some j) - p none
    rcases ends j with ⟨h,k⟩|⟨h,k⟩
    · rw [h,k]
      exact (by decide : ∀ x y : ZMod 2, x-y = y-x) _ _
    rw [h,k]
  | inr i => exact row even t p i

end Ground

theorem starMinor :
    open Module Binary Cap Saturation in
    open Replication in
    ∀ {E V I J : Type} [Fintype V] [Fintype J] (a z : E → V) (A : I → Bits V)
      (t : V → Option J), Even A → Star a z t → HasMinor (system a z A) (frame (grouped A t)) := by
  intro E V I J _ _ a z A t even star
  obtain ⟨l,inj,ends,off⟩ := Ground.labels star
  let P : Set (E ⊕ I) := Sum.inl '' {e | t (a e) = t (z e)}
  let f : J ⊕ I → E ⊕ I := Sum.map l id
  have avoid (k) : f k ∉ P := by
    rcases k with j|i
    · rintro ⟨e,he,eq⟩
      obtain rfl := Sum.inl.inj eq
      exact off j he
    rintro ⟨e,_,eq⟩
    exact Sum.inl_ne_inr eq
  refine (readMinor _ _).mpr ⟨P,f,inj.sumMap injective_id,avoid,?_⟩
  ext w
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,pin,rfl⟩
    choose v back using star.1
    let p := u ∘ v
    have eq : u = p ∘ t := by
      funext b
      refine star.2.1 (t b) u ?_ b rfl _ (back _)
      intro e ha hz
      have same : t (a e) = t (z e) := (show t (a e) = t b from ha).trans
        (show t (z e) = t b from hz).symm
      exact (sub_eq_zero.mp (show u (z e) - u (a e) = 0 from pin _ ⟨e,same,rfl⟩)).symm
    refine ⟨Ground.prices p,?_⟩
    rw [eq]
    exact (Ground.evaluate even l ends p).symm
  rintro ⟨y,rfl⟩
  let p : Bits (Option J) := fun j ↦ j.elim 0 y
  have eq : Ground.prices p = y := funext fun j ↦ sub_zero (y j)
  refine ⟨_,⟨p ∘ t,rfl⟩,?_,?_⟩
  · rintro _ ⟨e,he,rfl⟩
    change p (t (z e)) - p (t (a e)) = 0
    exact sub_eq_zero.mpr (congrArg p (Eq.symm he))
  have h := Ground.evaluate even l ends p
  rw [eq] at h
  exact h

theorem rowMinor :
    open Module Binary Cap Saturation in
    open Replication in
    ∀ {E V I R : Type} [Fintype V] (a z : E → V) (A : I → Bits V)
      (f : R → I), Injective f → HasMinor (system a z A) (system a z (A ∘ f)) := by
  intro E V I R _ a z A f inj
  refine (readMinor _ _).mpr ⟨∅,Sum.map id f,injective_id.sumMap inj,
    fun _ ↦ Set.notMem_empty _,?_⟩
  ext w
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,_,rfl⟩
    exact ⟨u,by funext k; cases k <;> rfl⟩
  rintro ⟨u,rfl⟩
  exact ⟨_,⟨u,rfl⟩,fun _ h ↦ h.elim,by funext k; cases k <;> rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Two independent endpoint choices for each reading -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

theorem toFrame :
    ∀ {E V : Type} [Fintype E] [Fintype V] (p q : ℕ) (a z : E → V)
      (A : Rect p q → Bits V) (x y : Rect p q × Bool → V),
      Even A → Units A id x → Units A id y →
      Injective (both x y) → Movable a z (both x y) (branch p q ∘ Prod.fst) →
        Freely (system a z A) p q := by
  intro E V _ _ p q a z A x y even sx sy inj move
  obtain ⟨B,all⟩ := exchange a z A _ _ inj move
  refine ⟨B,?_⟩
  intro b c
  obtain ⟨t,star,eq⟩ := all (Sum.elim b c)
  have collapse : grouped A t = toggle B b c := by
    funext i j
    rw [eq,Fintype.sum_sum_type]
    have swap (w : Rect p q × Bool → V) (s : Units A id w) (k) :
        A i (w (k,false)) - A i (w (k,true)) = if i = k then 1 else 0 := by
      by_cases eq : i = k <;> simpa only [id_eq,eq,ite_true,ite_false] using s.2 i k
    simp only [both,branch,Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,
      swap x sx,swap y sy,toggle,Pi.add_apply]
    rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
    · simp [Pi.single_apply,eq_comm,add_assoc]
    · intro k _ ne
      simp [Ne.symm ne]
    · simp
    · intro k _ ne
      simp [Ne.symm ne]
    · simp
  rw [← collapse]
  exact starMinor _ _ _ _ even star

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Bounding a movable part of the second witness set -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Matrix Function
open scoped Classical

theorem insideBound :
    open Finset Module Binary Cap Saturation in
    open Relations Replication in
    open BoxGrid Subdivision in
    ∀ m h n, DistinctLimit m h n →
      ∀ {I E V : Type} [Fintype I] [Fintype E] [Fintype V] (a z : E → V)
        (A : I → Bits V) (X Y Z : Set V), Even A →
        ¬ HasMinor (system a z A) (Clique.gradient m) →
        LinearIndependent (ZMod 2) (restrictions A X) →
        LinearIndependent (ZMod 2) (restrictions A Y) → Fintype.card I = Y.ncard →
        Disjoint X Y → Z ⊆ Y → Mobile a z (X ∪ Z) h → Z.ncard ≤ n := by
  intro m h n limit I E V _ _ _ a z A X Y Z even exclude left right size dis sub mobile
  obtain ⟨f,inj,ind⟩ := basisColumns A Y (Subtype.val : Z → V) right size
    Subtype.val_injective (by rwa [Subtype.range_coe])
  let M : Matrix Z Z (ZMod 2) := Matrix.of (restrictions (A ∘ f) Z)
  have cols : LinearIndependent (ZMod 2) M.col := ind
  have rows : LinearIndependent (ZMod 2) M.row := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,
      ← rank_eq_finrank_span_row,rank_eq_finrank_span_cols,finrank_span_eq_card cols]
  have rich : Rich (A ∘ f) (X ∪ Z) :=
    ⟨X,Z,Set.subset_union_left,Set.subset_union_right,dis.mono_right sub,
      left.injective.comp inj,rows.injective⟩
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact limit a z (A ∘ f) _ (fun j ↦ even (f j)) mobile
    (fun minor ↦ exclude ((rowMinor a z A f inj).trans minor)) rich

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Restricting a frame and contracting a bipartite matching -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Grid Function Matrix
open scoped Classical

theorem frameMinor :
    open Finset Module Binary Cap Saturation in
    open Replication in
    ∀ {V R W I : Type} [Fintype V] [Fintype W] [Fintype R] [Fintype I] (A : R → Bits V)
      (a : I → R) (b : W → V), Injective a → Injective b →
        HasMinor (frame A) (frame fun i j ↦ A (a i) (b j)) := by
  intro V R W I _ _ _ _ A a b ia ib
  let P : Set (V ⊕ R) := Sum.inl '' (Set.range b)ᶜ
  let f := Sum.map b a
  let B : I → Bits W := fun i j ↦ A (a i) (b j)
  have off (i) : f i ∉ P := by
    rcases i with j|i
    · rintro ⟨v,hv,eq⟩
      exact hv ⟨j,(Sum.inl.inj eq).symm⟩
    rintro ⟨v,_,eq⟩
    exact Sum.inl_ne_inr eq
  have restrict (y : Bits V) (zero : ∀ v ∉ Set.range b, y v = 0) :
      Sum.elim y (applyRows A y) ∘ f =
        Sum.elim (y ∘ b) (applyRows B (y ∘ b)) := by
    funext i
    rcases i with j|i
    · rfl
    change A (a i) ⬝ᵥ y = B i ⬝ᵥ (y ∘ b)
    symm
    exact Fintype.sum_of_injective b ib _ _
      (fun v hv ↦ by rw [zero v hv,mul_zero]) (fun _ ↦ rfl)
  refine (readMinor _ _).mpr ⟨P,f,ib.sumMap ia,off,?_⟩
  ext x
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨y,rfl⟩,pin,rfl⟩
    exact ⟨y ∘ b,(restrict y (fun v hv ↦ pin _ ⟨v,hv,rfl⟩)).symm⟩
  rintro ⟨w,rfl⟩
  let y := (Set.range b).indicator (extend b w 0)
  have zero : ∀ v ∉ Set.range b, y v = 0 := fun _ hv ↦ Set.indicator_of_notMem hv _
  have back : y ∘ b = w := funext fun j ↦
    (Set.indicator_of_mem (Set.mem_range_self j) _).trans (ib.extend_apply w 0 j)
  refine ⟨_,⟨y,rfl⟩,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact zero v hv
  change Sum.elim y (applyRows A y) ∘ f = Sum.elim w (applyRows B w)
  rw [restrict y zero,back]

theorem matchMinor :
    open Finset Module Binary Cap Saturation in
    open Replication in
    ∀ n, HasMinor (Bipartite n) (Clique.gradient n) := by
  intro n
  let P : Set (Rect n n) := {e | e.1 = e.2}
  let f : Clique.Edge n → Rect n n := fun e ↦ e.val.swap
  have inj : Injective f := fun _ _ h ↦ Subtype.ext (congrArg Prod.swap h)
  refine (readMinor _ _).mpr ⟨P,f,inj,fun e ↦ e.property.ne.symm,?_⟩
  ext x
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨p,rfl⟩,pin,rfl⟩
    have same (i : Fin n) : p (.inr i) = p (.inl i) := sub_eq_zero.mp (pin (i,i) rfl)
    refine ⟨p ∘ Sum.inl,?_⟩
    funext e
    change p (.inl e.val.1) - p (.inl e.val.2) = p (.inr e.val.1) - p (.inl e.val.2)
    rw [same]
  rintro ⟨u,rfl⟩
  refine ⟨_,⟨Sum.elim u u,rfl⟩,?_,rfl⟩
  rintro ⟨i,j⟩ eq
  change i = j at eq
  change u j - u i = 0
  rw [eq,sub_self]

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Restricting a freely switchable array to a rectangle -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Function

/-- Restriction to the same indices on the two axes and the output
rectangle preserves both distinguished unit entries of every row. -/
private theorem restrict_toggle {p q m : ℕ} (A : Rect p q → Bits (Axis p q))
    {a : Fin m → Fin p} {b : Fin m → Fin q} (ha : Injective a) (hb : Injective b)
    (X Y : Fin m → Bits (Fin m))
    (left : ∀ i j l, A (a i,b j) (.inl (a l)) = X i l)
    (right : ∀ i j l, A (a i,b j) (.inr (b l)) = Y j l)
    (u v : Bits (Rect m m)) :
    (fun e k ↦ toggle A (extend (Prod.map a b) u 0) (extend (Prod.map a b) v 0)
      (Prod.map a b e) (Sum.map a b k)) =
    toggle (p := m) (q := m) (fun e ↦ Sum.elim (X e.1) (Y e.2)) u v := by
  have inj := ha.prodMap hb
  funext e k
  simp only [toggle,Pi.add_apply,inj.extend_apply]
  obtain ⟨i,j⟩ := e
  cases k <;> simp [Pi.single_apply,ha.eq_iff,hb.eq_iff,left,right]

theorem thinBlock_of_minor (minor : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ {V R W I : Type} [Fintype V] [Fintype W] [Fintype R] [Fintype I] (A : R → Bits V)
      (a : I → R) (b : W → V), Injective a → Injective b →
        HasMinor (frame A) (frame fun i j ↦ A (a i) (b j)))) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Replication in
    ∀ m, ∃ p q, ∀ {E : Type} [Fintype E] (U : Space E), Freely U p q →
      ∃ X Y : Fin m → Bits (Fin m), ∀ b c, HasMinor U
        (frame (toggle (p := m) (q := m) (fun e ↦ Sum.elim (X e.1) (Y e.2)) b c)) := by
  intro m
  obtain ⟨p,q,choose⟩ := rectangle m
  refine ⟨p,q,?_⟩
  rintro E _ U ⟨A,free⟩
  obtain ⟨a,b,X,Y,ha,hb,left,right⟩ := choose
    (fun i j l ↦ A (i,j) (.inl l)) (fun i j l ↦ A (i,j) (.inr l))
  refine ⟨X,Y,fun u v ↦ ?_⟩
  rw [← restrict_toggle A ha hb X Y left right u v]
  exact (free _ _).trans (minor _ _ _ (ha.prodMap hb) (ha.sumMap hb))

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # A rectangle with independent switches on the two axes -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

theorem thinBlock :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    ∀ m, ∃ p q, ∀ {E : Type} [Fintype E] (U : Space E), Freely U p q →
      ∃ X Y : Fin m → Bits (Fin m), ∀ b c, HasMinor U
        (frame (toggle (p := m) (q := m) (fun e ↦ Sum.elim (X e.1) (Y e.2)) b c)) := thinBlock_of_minor frameMinor

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Two diagonal choices give arbitrary bipartite vertex potentials -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Replication Subdivision Matrix Binary

theorem diagonalBlock :
    open Finset Module Function Cap Saturation in
    open scoped Classical in
    ∀ {m : ℕ} (X Y : Fin m → Bits (Fin m)),
      ∃ b c, HasMinor (frame (toggle (p := m) (q := m)
        (fun e ↦ Sum.elim (X e.1) (Y e.2)) b c)) (Bipartite m) := by
  intro m X Y
  obtain ⟨b,first⟩ := diagonal X
  obtain ⟨c,second⟩ := diagonal Y
  let A := toggle (p := m) (q := m) (fun e ↦ Sum.elim (X e.1) (Y e.2))
    (b ∘ Prod.fst) (c ∘ Prod.snd)
  let potentials (x : Bits (Axis m m)) := Sum.elim
    (fun i ↦ X i ⬝ᵥ (x ∘ Sum.inl) + b i * x (.inl i))
    (fun j ↦ Y j ⬝ᵥ (x ∘ Sum.inr) + c j * x (.inr j))
  have onto : Function.Surjective potentials := by
    intro y
    obtain ⟨u,hu⟩ := first (y ∘ Sum.inl)
    obtain ⟨v,hv⟩ := second (y ∘ Sum.inr)
    refine ⟨Sum.elim u v,?_⟩
    funext e
    cases e with
    | inl i => exact congrFun hu i
    | inr j => exact congrFun hv j
  let D := diff (ZMod 2) (Sum.inl ∘ (Prod.fst : Rect m m → Fin m)) (Sum.inr ∘ Prod.snd)
  have evaluate (x : Bits (Axis m m)) : applyRows A x = D (potentials x) := by
    funext e
    change A e ⬝ᵥ x = potentials x (.inr e.2) - potentials x (.inl e.1)
    have split : Sum.elim (X e.1) (Y e.2) ⬝ᵥ x =
        X e.1 ⬝ᵥ (x ∘ Sum.inl) + Y e.2 ⬝ᵥ (x ∘ Sum.inr) := by
      rw [dotProduct,Fintype.sum_sum_type]
      rfl
    have sub : ∀ a b : ZMod 2, a - b = b + a := by decide
    simp only [A,toggle,add_dotProduct,single_dotProduct,split,Function.comp_apply,
      potentials,Sum.elim_inl,Sum.elim_inr,sub]
    abel
  have eq : copies (frame A) Sum.inr = Bipartite m := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨potentials x,(evaluate x).symm⟩
    rintro ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := onto v
    exact ⟨_,⟨x,rfl⟩,evaluate x⟩
  refine ⟨b ∘ Prod.fst,c ∘ Prod.snd,?_⟩
  rw [← eq]
  exact Minor.refl.has.read_inj Sum.inr_injective

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Switching a complete bipartite array to a clique minor -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}

theorem twoLists :
    ∀ {R : Type} [Fintype R], ∃ n : ℕ, ∀ {I V W : Type} [Fintype I]
      (A : I → Bits V) (B : I → Bits W), n ≤ Fintype.card I → Injective A → Injective B →
        ∃ (a : R → I) (x : R × Bool → V) (y : R × Bool → W),
          Injective a ∧ Units A a x ∧ Units B a y := twoLists_of_one oneList

theorem force :
    ∀ m, ∃ p q, ∀ {E : Type} [Fintype E] (U : Space E), Freely U p q → HasMinor U (Clique.gradient m) := by
  intro m
  obtain ⟨p,q,thin⟩ := thinBlock m
  refine ⟨p,q,?_⟩
  intro E _ U free
  obtain ⟨X,Y,all⟩ := thin U free
  obtain ⟨b,c,pairs⟩ := diagonalBlock X Y
  exact ((all b c).trans pairs).trans (matchMinor m)

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Bounding rows distinguished on two disjoint parts of a movable set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Function Relations
open scoped Classical

theorem selection :
    open Finset Matrix Module Binary Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {R : Type} [Fintype R], ∃ n : ℕ, ∀ {I V : Type} [Fintype I]
      (A : I → Bits V) (S : Set V), n ≤ Fintype.card I → Rich A S →
        ∃ (a : R → I) (x y : R × Bool → V), Injective a ∧
          Units (A ∘ a) id x ∧ Units (A ∘ a) id y ∧
          Injective (both x y) ∧ Set.range (both x y) ⊆ S := by
  intro R _
  obtain ⟨n,extract⟩ := twoLists (R := R)
  refine ⟨n,?_⟩
  rintro I V _ A S big ⟨X,Y,sx,sy,apart,ix,iy⟩
  obtain ⟨a,x,y,ia,hx,hy⟩ := extract (restrictions A X) (restrictions A Y) big ix iy
  let l : R × Bool → V := Subtype.val ∘ x
  let r : R × Bool → V := Subtype.val ∘ y
  have il : Injective l := Subtype.val_injective.comp hx.1
  have ir : Injective r := Subtype.val_injective.comp hy.1
  have ne (i j) : l i ≠ r j := by
    intro eq
    have mem : l i ∈ Y := eq.symm ▸ (show r j ∈ Y from (y j).property)
    exact Set.disjoint_left.mp apart (x i).property mem
  refine ⟨a,l,r,ia,⟨il,hx.2⟩,⟨ir,hy.2⟩,?_,?_⟩
  · rintro ⟨(i|i),b⟩ ⟨(j|j),c⟩ h
    · exact congrArg (Prod.map (Sum.inl : R → R ⊕ R) id) (il (a₁ := (i,b)) (a₂ := (j,c)) h)
    · exact (ne (i,b) (j,c) h).elim
    · exact (ne (j,c) (i,b) h.symm).elim
    · exact congrArg (Prod.map (Sum.inr : R → R ⊕ R) id) (ir (a₁ := (i,b)) (a₂ := (j,c)) h)
  rintro _ ⟨⟨(i|i),b⟩,rfl⟩
  · exact sx (x (i,b)).property
  · exact sy (y (i,b)).property

theorem interiorBound :
    open Finset Matrix Module Binary Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ m, ∃ h n, DistinctLimit m h n := by
  intro m
  obtain ⟨p,q,get⟩ := force m
  obtain ⟨n,extract⟩ := selection (R := Rect p q)
  refine ⟨Fintype.card (Ends p q × Bool) + Fintype.card (Axis p q),n,?_⟩
  intro E V I _ _ _ a z A S even mobile exclude rich
  by_contra! big
  obtain ⟨f,x,y,inj,hx,hy,ib,sub⟩ := extract A S big.le rich
  have move := mobile le_rfl (both x y) (branch p q ∘ Prod.fst) ib sub
  have free := toFrame p q a z (A ∘ f) x y (fun i ↦ even (f i)) hx hy ib move
  exact exclude ((rowMinor a z A f inj).trans (get _ free))

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Interior correction from distinct restrictions to two subsets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {S T X Y : Set V} {D : Set I} {b : I → Bits V}

theorem repair :
    ∀ {I V : Type} [Fintype I] [Fintype V] (A : I → Bits V) (D : Set I)
      (S X Y : Set V), Best A D S X Y → SmallCorrection A S (3*D.ncard) := repair_of_templates templates

theorem sparseBound :
    ∀ m, ∃ h k, SparseLimit m h k := by
  intro m
  obtain ⟨h,n,bound⟩ := interiorBound m
  refine ⟨h,3*n,?_⟩
  intro E V I _ _ _ a z A S even mobile no
  obtain ⟨D,X,Y,best⟩ := choose A S
  obtain ⟨x,y,dis,ia,ib⟩ := best.1
  have inj : Injective (Subtype.val : D → I) := Subtype.val_injective
  have rich : Rich (A ∘ (Subtype.val : D → I)) S :=
    ⟨X,Y,x,y,dis,fun i l eq ↦ inj (ia i.property l.property eq),
      fun i l eq ↦ inj (ib i.property l.property eq)⟩
  have size := bound a z (A ∘ (Subtype.val : D → I)) S (fun i ↦ even i.val) mobile
    (fun minor ↦ no ((rowMinor _ _ A Subtype.val inj).trans minor)) rich
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at size
  obtain ⟨U,rank,good⟩ := repair _ _ _ _ _ best
  exact ⟨U,rank.trans (Nat.mul_le_mul_left _ size),good⟩

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Contracting the cells of a graph model with extra readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Function Replication Grid BoxGrid Finset
open scoped Classical

theorem contract :
    open Matrix Module Binary Cap Saturation in
    open Subdivision in
    ∀ {I E F V W : Type} [Fintype V] [Fintype W] (A : I → Bits V)
      (a z : E → V) (l r : F → W) (q : V → W), Model a z l r q →
        HasMinor (system a z A) (system l r (collect A q)) := by
  intro I E F V W _ _ A a z l r q model
  have edges (i) : ∃ e, (q (a e) = l i ∧ q (z e) = r i) ∨
      (q (a e) = r i ∧ q (z e) = l i) := model.edges i
  choose g ends using edges
  have inj : Injective g := by
    intro i j eq
    apply model.simple.2
    have h := ends i
    rw [eq] at h
    rcases h with ⟨s,t⟩|⟨s,t⟩ <;> rcases ends j with ⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨s.symm.trans u,t.symm.trans v⟩
    · exact .inr ⟨s.symm.trans u,t.symm.trans v⟩
    · exact .inr ⟨t.symm.trans v,s.symm.trans u⟩
    exact .inl ⟨t.symm.trans v,s.symm.trans u⟩
  let P : Set (E ⊕ I) := Sum.inl '' {e | q (a e) = q (z e)}
  let f : F ⊕ I → E ⊕ I := Sum.map g id
  have off (k) : f k ∉ P := by
    rintro ⟨e,he,eq⟩
    cases k with
    | inr i => exact Sum.inl_ne_inr eq
    | inl j =>
      have same : e = g j := Sum.inl.inj eq
      subst e
      change q (a (g j)) = q (z (g j)) at he
      apply model.simple.1 j
      rcases ends j with ⟨h,k⟩|⟨h,k⟩
      · exact h.symm.trans (he.trans k)
      exact k.symm.trans (he.symm.trans h)
  have evaluate (u : Bits W) :
      Sum.elim (Subdivision.diff (ZMod 2) a z (u ∘ q)) (applyRows A (u ∘ q)) ∘ f =
      Sum.elim (Subdivision.diff (ZMod 2) l r u) (applyRows (collect A q) u) := by
    funext k
    cases k with
    | inl i =>
      change u (q (z (g i))) - u (q (a (g i))) = u (r i) - u (l i)
      rcases ends i with ⟨h,k⟩|⟨h,k⟩
      · rw [h,k]
      rw [h,k]
      exact (by decide : ∀ b c : ZMod 2, b - c = c - b) _ _
    | inr i => exact congrFun ((collectRows A q).1 u).symm i
  refine (readMinor _ _).mpr ⟨P,f,inj.sumMap injective_id,off,?_⟩
  ext w
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,pin,rfl⟩
    choose v back using model.onto
    let u := x ∘ v
    have eq : x = u ∘ q := by
      funext b
      refine model.cells (q b) x ?_ b rfl _ (back _)
      intro e ha hz
      have same : q (a e) = q (z e) := (show q (a e) = q b from ha).trans
        (show q (z e) = q b from hz).symm
      exact (sub_eq_zero.mp (show x (z e) - x (a e) = 0 from pin _ ⟨e,same,rfl⟩)).symm
    refine ⟨u,?_⟩
    rw [eq]
    exact (evaluate u).symm
  rintro ⟨u,rfl⟩
  refine ⟨_,⟨u ∘ q,rfl⟩,?_,evaluate u⟩
  rintro _ ⟨e,he,rfl⟩
  change u (q (z e)) - u (q (a e)) = 0
  exact sub_eq_zero.mpr (congrArg u (Eq.symm he))

theorem transfer :
    open Matrix Module Binary Cap Saturation in
    open Subdivision in
    ∀ {I V W : Type} [Fintype V] [Fintype W] (A : I → Bits V)
      (q : V → W) (X : Set V), Fixed q X →
        LinearIndependent (ZMod 2) (restrictions A X) →
          LinearIndependent (ZMod 2) (restrictions (collect A q) (q '' X)) := by
  intro I V W _ _ A q X fixed ind
  let j : X → q '' X := fun v ↦ ⟨q v,Set.mem_image_of_mem q v.property⟩
  apply LinearIndependent.of_comp (read (ZMod 2) j)
  have eq : read (ZMod 2) j ∘ restrictions (collect A q) (q '' X) = restrictions A X := by
    funext i v
    change collect A q i (q v) = A i v
    unfold collect
    rw [sum_eq_single_of_mem v.val (mem_univ _)]
    · simp
    intro u _ ne
    exact ite_eq_right (fun h ↦ ne (fixed _ v.property _ h))
  rwa [eq]

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Composing the two vertex identifications in a border scheme -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Matrix
open scoped Classical

theorem collect_comp {I V W Z : Type} [Fintype V] [Fintype W] [Fintype Z]
    (A : I → Bits V) (f : V → W) (g : W → Z) :
    collect (collect A f) g = collect A (g ∘ f) := by
  have eq (x : Bits Z) :
      applyRows (collect (collect A f) g) x = applyRows (collect A (g ∘ f)) x := by
    rw [(collectRows _ g).1,(collectRows _ f).1,(collectRows _ (g ∘ f)).1]
    rfl
  funext i z
  have h : collect (collect A f) g i ⬝ᵥ Pi.single z 1 = collect A (g ∘ f) i ⬝ᵥ Pi.single z 1 :=
    congrFun (eq (Pi.single z 1)) i
  simpa only [dotProduct_single,mul_one] using h

theorem allStrips_of_border (border : (
    open Finset Module Binary Function Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {F W J : Type} [Fintype W] [Fintype J]
      (A : PairIndex J → Bits (W ⊕ PairIndex J)) (l r : F → W) (o : W),
        system (foot J l o) (tip J r) A =
          strip l r (collect A (fold J o)) (applyRows (fun i ↦ A i ∘ Sum.inr)))) :
    open Finset Module Binary Function Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {E F V W J : Type} [Fintype V] [Fintype J] [Fintype W] (a z : E → V) (l r : F → W)
      (o : W) (q : V → W) (x : PairIndex J → V)
      (u : Bits (PairIndex J) → V → W ⊕ PairIndex J), scheme a z l r o q x u →
        ∀ (A : PairIndex J → Bits V) b,
          HasMinor (system a z A) (strip l r (collect A q) (stripMap A u b)) := by
  intro E F V W J _ _ _ a z l r o q x u scheme A b
  have minor := contract A a z _ _ _ (scheme.1 b)
  rw [border _ l r o,collect_comp,scheme.2.1 b] at minor
  exact minor

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Every choice of the switch bits gives a strip minor -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

theorem allStrips :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    open BoxGrid Subdivision in
    ∀ {E F V W J : Type} [Fintype V] [Fintype J] [Fintype W] (a z : E → V) (l r : F → W)
      (o : W) (q : V → W) (x : PairIndex J → V)
      (u : Bits (PairIndex J) → V → W ⊕ PairIndex J), scheme a z l r o q x u →
        ∀ (A : PairIndex J → Bits V) b,
          HasMinor (system a z A) (strip l r (collect A q) (stripMap A u b)) := allStrips_of_border borderSpace

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Reading the pivot equations as extra outputs of a potential display -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Function Matrix Relations Replication PotentialTable TableEdit Binary Wing
open scoped Classical

variable {F V I : Type} {T : Relations.Rel F V} {H : Set (F ⊕ V)}
  {p : I → F} {f : Chart I (F ⊕ V)}

private theorem off_pins (h : charted T H p f) (i : I ⊕ V) : Sum.map p id i ∉ H := by
  intro hit
  cases i with
  | inr v =>
    obtain ⟨j,eq⟩ := h.1 hit
    exact Sum.inl_ne_inr eq
  | inl i =>
    have mem : entry f i ∈ Block.center T H := h.2.2.2 ▸ LinearMap.mem_range_self f _
    have zero := (mem_center_iff.mp mem).2 _ hit
    have one : entry f i (Sum.inl (p i)) = 1 :=
      (h.2.2.1 (Pi.single i 1) i).trans (Pi.single_eq_same i 1)
    exact one_ne_zero (one.symm.trans zero)

/-- After retaining the pivots and vertices, the dual equations determine
every pivot output uniquely from the vertex potentials. -/
private theorem pivot_dual [Fintype V] [Fintype I] (h : charted T H p f)
    (w : Bits I) (u : Bits V) :
    Sum.elim w u ∈ dual (copies (Block.center T H) (Sum.map p id)) ↔
      w = applyRows (rows f) u := by
  rw [elim_dual,← h.2.2.2]
  have left (x : Bits I) :
      phys I V (read (ZMod 2) (Sum.map p id) (f x)) = x := funext (h.2.2.1 x)
  constructor
  · intro eq
    funext i
    have test := eq _ (mem_copies.mpr ⟨_,LinearMap.mem_range_self f (Pi.single i 1),rfl⟩)
    rw [left,single_dotProduct,one_mul] at test
    exact test
  rintro rfl _ ⟨_,⟨x,rfl⟩,rfl⟩
  rw [left]
  change x ⬝ᵥ applyRows (rows f) u = marks F V (f x) ⬝ᵥ u
  have decomp : f x = ∑ i, x i • entry f i := by
    have eq : x = ∑ i, x i • (Pi.single i 1 : Bits I) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    exact (congrArg f eq).trans (by simp only [map_sum,map_smul,entry])
  rw [decomp,map_sum,sum_dotProduct]
  simp only [map_smul,smul_dotProduct,smul_eq_mul]
  rfl

theorem expose :
    open Finset Module Cap Saturation in
    open TableCut in
    ∀ {F V E I : Type} [Fintype F] [Fintype V] [Fintype E] [Fintype I]
      (a z : E → V) (T : Relations.Rel F V) (H : Set (F ⊕ V))
      (p : I → F) (f : Chart I (F ⊕ V)), charted T H p f →
      HasMinor (display a z T) (system a z (rows f)) := by
  intro F V E I _ _ _ _ a z T H p f h
  let k : I ⊕ V → F ⊕ V := Sum.map p id
  let D := (H ∪ Set.range k)ᶜ
  let P : Set (F ⊕ E) := Sum.inl '' (Sum.inl ⁻¹' D)
  let l : E ⊕ I → F ⊕ E := Sum.elim Sum.inr (Sum.inl ∘ p)
  have inj : Injective l := by
    rintro (e|i) (d|j) eq
    · exact congrArg Sum.inl (Sum.inr.inj eq)
    · exact (Sum.inr_ne_inl eq).elim
    · exact (Sum.inl_ne_inr eq).elim
    exact congrArg Sum.inr (h.2.1 (Sum.inl.inj eq))
  have off (i) : l i ∉ P := by
    rintro ⟨j,hj,eq⟩
    cases i with
    | inl e => exact Sum.inl_ne_inr eq
    | inr i => exact hj (.inr ⟨.inl i,congrArg Sum.inl (Sum.inl.inj eq).symm⟩)
  have duality : dual (copies (Block.center T H) k) = copies (Block.center (dual T) D) k :=
    Mark.PanelDuality.dual_copies (h.2.1.sumMap injective_id) (off_pins h)
  refine (Grid.readMinor _ _).mpr ⟨P,l,inj,off,?_⟩
  ext y
  rw [Grid.mem_pinRead]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,pin,rfl⟩
    have mem : x ∈ Block.center (dual T) D := by
      refine mem_center_iff.mpr ⟨hx,?_⟩
      rintro (i|v) hi
      · exact pin _ ⟨i,hi,rfl⟩
      exact (hi (.inr ⟨.inr v,rfl⟩)).elim
    have test : Sum.elim (phys F V x ∘ p) (marks F V x) ∈ dual (copies (Block.center T H) k) := by
      rw [duality]
      exact mem_copies.mpr ⟨x,mem,by funext i; cases i <;> rfl⟩
    have eq := (pivot_dual h _ _).mp test
    refine ⟨marks F V x,?_⟩
    funext i
    cases i with
    | inl e => rfl
    | inr j => exact (congrFun eq j).symm
  rintro ⟨u,rfl⟩
  have test := (pivot_dual h (applyRows (rows f) u) u).mpr rfl
  rw [duality] at test
  obtain ⟨x,hx,eq⟩ := mem_copies.mp test
  obtain ⟨mem,pin⟩ := mem_center_iff.mp hx
  refine ⟨_,⟨x,mem,rfl⟩,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact pin _ hi
  have same : marks F V x = u := funext fun v ↦ congrFun eq (.inr v)
  funext i
  cases i with
  | inl e => exact congrFun (congrArg (Subdivision.diff (ZMod 2) a z) same) e
  | inr j => exact congrFun eq (.inl j)

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Two sets of independent vertex columns after pinning -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
variable {F : Type} {a z : E → V} {T : Relations.Rel F V} {H : Set (F ⊕ V)}
    {piv : I → F} {f : TableEdit.Chart I (F ⊕ V)}

open PotentialTable TableEdit TableCut

theorem readBasis :
    ∀ {F V E : Type} [Fintype F] [Fintype V] [Fintype E] (a z : E → V)
      (T : Relations.Rel F V) (X Y : Set V) (H : Set (F ⊕ V)) (m : ℕ),
      Faithful T → EvenMarks T → Shows T (physical F V) (Sum.inr '' X) (Sum.inr '' Y) m H →
        ∃ (I : Type) (_ : Fintype I) (A : I → Bits V), Fintype.card I = m ∧ Even A ∧
          HasMinor (display a z T) (system a z A) ∧
          LinearIndependent (ZMod 2) (restrictions A X) ∧
          LinearIndependent (ZMod 2) (restrictions A Y) := by
  intro F V E _ _ _ a z T X Y H m faith even showPins
  have faithful : Faithful (Block.center T H) :=
    fun _ hx _ hy eq ↦ faith hx.1 hy.1 eq
  obtain ⟨I,inst,piv,f,inj,id,eq⟩ := pivots _ faithful
  have chart : charted T H piv f := ⟨showPins.1,inj,id,eq⟩
  obtain ⟨card,ind⟩ := rowsIndependent _ _ _ _ chart
  obtain ⟨num,left,right⟩ := TableCut.kernel _ _ _ _ _ _ showPins
  exact ⟨I,inst,rows f,card.trans num,freeRows T H piv f chart even,
    expose _ _ _ _ _ _ chart,ind X left,ind Y right⟩

end GroupOptimization.DeltaModularIP.Shared.Switch

end

/-! # Contracting the matrix readings of a strip -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations Grid Function Matrix

private theorem read_pairs {V J : Type} [Fintype V] (C : PairIndex J → Bits V) (x : Bits V) :
    applyRows (pairRows C) x =
      Sum.elim (applyRows C x) (fun j ↦ applyRows C x (j,false) + applyRows C x (j,true)) := by
  funext i
  rcases i with i | j
  · rfl
  exact add_dotProduct (C (j,false)) (C (j,true)) x

/-- Pinning the last coordinates forces the auxiliary variables to be the
transformed row readings, leaving both the individual and paired outputs. -/
theorem stripMinor :
    open Finset Module Binary Cap Saturation in
    open scoped Classical in
    open Replication in
    open BoxGrid Subdivision in
    ∀ {E V J : Type} [Fintype V] (a z : E → V)
      (A C : PairIndex J → Bits V) (M : Bits (PairIndex J) →ₗ[ZMod 2] Bits (PairIndex J)),
      Injective M → (∀ x, M (applyRows C x) = applyRows A x) →
        HasMinor (strip a z A M) (system a z (pairRows C)) := by
  intro E V J _ a z A C M inj transform
  let P : Set ((E ⊕ StripLabels J) ⊕ PairIndex J) := Set.range Sum.inr
  have off (i : E ⊕ StripLabels J) : Sum.inl i ∉ P := by
    rintro ⟨j,eq⟩
    exact Sum.inr_ne_inl eq
  have cancel : ∀ u v : ZMod 2, u + v = 0 ↔ u = v := by decide
  refine (readMinor _ _).mpr ⟨P,Sum.inl,Sum.inl_injective,off,?_⟩
  ext y
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨⟨x,u⟩,rfl⟩,zero,rfl⟩
    have eq : applyRows C x = u := by
      apply inj
      rw [transform]
      exact funext fun j ↦ (cancel _ _).mp (zero _ (Set.mem_range_self j))
    subst u
    refine ⟨x,?_⟩
    exact congrArg (Sum.elim _) (read_pairs C x)
  rintro ⟨x,rfl⟩
  refine ⟨_,⟨(x,applyRows C x),rfl⟩,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact (cancel _ _).mpr (congrFun (transform x).symm j)
  exact congrArg (Sum.elim _) (read_pairs C x).symm

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Bounding the number of independent pairs in a strip -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Relations
open scoped Classical

private theorem even_pairs {J V : Type} [Fintype V] {C : PairIndex J → Bits V}
    (even : Even C) : Even (pairRows C) := by
  rintro (i | j)
  · exact even i
  change ∑ v, (C (j,false) v + C (j,true) v) = 0
  rw [Finset.sum_add_distrib,even,even,zero_add]

theorem stripLimit :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Replication in
    open BoxGrid Subdivision in
    ∀ m h k, SparseLimit m h k →
      ∀ {E V J : Type} [Fintype E] [Fintype V] [Fintype J] (a z : E → V)
        (A : PairIndex J → Bits V) (S : Set V)
        (M : Bits (PairIndex J) →ₗ[ZMod 2] Bits (PairIndex J)), Bijective M →
        Even A → LinearIndependent (ZMod 2) (restrictions A S) → Mobile a z S h →
        ¬ HasMinor (strip a z A M) (Clique.gradient m) → Fintype.card J ≤ 4*k := by
  intro m h k sparse E V J _ _ _ a z A S M bij even ind mob excluded
  obtain ⟨C,ev,indC,transform⟩ := exchangeRows A S M bij even ind
  have minor := stripMinor a z A C M bij.1 transform
  obtain ⟨U,rank,approx⟩ := sparse a z (pairRows C) S (even_pairs ev) mob
    (fun hit ↦ excluded (minor.trans hit))
  refine (triangleCount U (restrictions C S) indC ?_).trans (Nat.mul_le_mul_left 4 rank)
  intro j
  exact ⟨approx (.inl (j,false)),approx (.inl (j,true)),approx (.inr j)⟩

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # Bounding the size of a movable boundary strip -/

namespace GroupOptimization.DeltaModularIP.Shared.Switch

/-- Select a square minor on the movable columns and choose a switch making it
invertible. The fixed vertices retain the independence needed by the strip bound. -/
theorem borderBound :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    open BoxGrid Subdivision in
    ∀ m h k, SparseLimit m h k →
      ∀ {I E V J : Type} [Fintype I] [Fintype E] [Fintype V] [Fintype J] (a z : E → V)
        (A : I → Bits V) (X Y : Set V) (x : PairIndex J → V), Even A →
        ¬ HasMinor (system a z A) (Clique.gradient m) →
        LinearIndependent (ZMod 2) (restrictions A X) →
        LinearIndependent (ZMod 2) (restrictions A Y) → Fintype.card I = Y.ncard →
        Injective x → Set.range x ⊆ Y → Border a z X x h → Fintype.card J ≤ 4*k := by
  intro m h k sparse I E V J _ _ _ _ a z A X Y x even excluded ix iy size inj sub border
  obtain ⟨F,W,_,_,l,r,o,q,u,fixed,mobile,scheme⟩ := border
  obtain ⟨f,one,ind⟩ := basisColumns A Y x iy size inj sub
  let B := A ∘ f
  have ev : Even B := fun i ↦ even (f i)
  have rows := rowMinor a z A f one
  obtain ⟨b,bij⟩ := pickSquare B x (stripMap B u) ind (by
    intro b i j
    convert changes a z l r o q x u inj scheme B b i j using 1 <;> congr!)
  have minor := rows.trans (allStrips a z l r o q x u scheme B b)
  exact stripLimit m h k sparse l r (collect B q) (q '' X) (stripMap B u b) bij
    ((collectRows B q).2 ev) (transfer B q X fixed (ix.comp f one)) mobile
    (fun hit ↦ excluded (minor.trans hit))

end GroupOptimization.DeltaModularIP.Shared.Switch

/-! # An obstruction to large separated lower witnesses -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {F G B : Type} {x : J → V} {S T X Y : Set V}

theorem Mobile.mono (test : Mobile a z S n) (small : m ≤ n) : Mobile a z S m := by
  intro R J _ _ bound
  exact test (bound.trans small)

theorem obstruct :
    open PotentialTable TableEdit TableCut in
    ∀ m, ∃ h n s, Obstruction m h n s := by
  intro m
  obtain ⟨h,n,inside⟩ := interiorBound m
  obtain ⟨d,k,outside⟩ := sparseBound m
  refine ⟨max h d,n,4*k+1,?_⟩
  intro F V E _ _ _ a z T X Y H faithful even exclude sep shows flexible
  obtain ⟨I,inst,A,size,ev,minor,left,right⟩ := readBasis a z T X Y H Y.ncard faithful even shows
  have ex : ¬ HasMinor (system a z A) (Clique.gradient m) := fun hit ↦ exclude (minor.trans hit)
  rcases flexible with ⟨Z,sub,large,test⟩|⟨x,inj,sub,F,W,f,w,l,r,o,q,u,fixed,test,steps⟩
  · exact (not_le.mpr large) (insideBound m h n inside a z A X Y Z ev ex left right size
      sep sub (test.mono (le_max_left ..)))
  · have bound := borderBound m d k outside a z A X Y x ev ex left right size inj sub
      ⟨F,W,f,w,l,r,o,q,u,fixed,test.mono (le_max_right ..),steps⟩
    simp at bound

end GroupOptimization.DeltaModularIP.Shared.Switch

end
