import GroupOptimization.DeltaModularIP.Shared.Clique.Clean
import GroupOptimization.DeltaModularIP.Shared.Device.SplitImage

/-! # Zero columns, copied columns and transfer of nonregular layers -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Relations Block Replication Finset
open GroupOptimization.DeltaModularIP.Shared.Flag
open scoped Classical

/-- Discarding the coordinates that vanish identically preserves regularity
in both directions, since they form a zero direct summand. -/
theorem regular_iff_project {E : Type} [Fintype E] (U : Space E) (S : Set E)
    (off : ∀ x ∈ U, ∀ i ∉ S, x i = 0) : Regular U ↔ Regular (project U S) := by
  have eq : Block.keep U S = U := by
    ext x
    rw [Wing.mem_keep_iff]
    have same (z) (hz : z ∈ U) : S.indicator z = z := by
      funext i
      by_cases hi : i ∈ S
      · exact Set.indicator_of_mem hi _
      exact (Set.indicator_of_notMem hi z).trans (off _ hz i hi).symm
    constructor
    · rintro ⟨z,hz,rfl⟩
      rwa [same z hz]
    exact fun hx ↦ ⟨x,hx,same x hx⟩
  exact ⟨fun h ↦ h.project S,fun h ↦ eq ▸ (show Regular (Block.keep U S) from
    h.cutSum regular_bot)⟩

theorem copyBits :
    open Matrix Module Function Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Regular U → (∀ i, (∀ x ∈ U, f x i = 0) ∨ ∃ j, ∀ x ∈ U, f x i = x j) →
      Regular (U.map f) := by
  intro E M _ _ U f reg cols
  let S := {i | ∃ j, ∀ x ∈ U, f x i = x j}
  have pick (i : S) : ∃ j, ∀ x ∈ U, f x i = x j := i.property
  choose π hπ using pick
  have off : ∀ y ∈ U.map f, ∀ i ∉ S, y i = 0 := by
    rintro _ ⟨x,hx,rfl⟩ i hi
    exact (cols i).resolve_right hi x hx
  have eq : project (U.map f) S = copies U π := by
    ext y
    rw [mem_project,mem_copies]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,funext fun i ↦ (hπ i x hx).symm⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,funext fun i ↦ hπ i x hx⟩
  rw [regular_iff_project _ S off,eq]
  exact Replication.regular π reg

theorem paddedGrade :
    open Matrix Module Function Cap Saturation in
    ∀ {E : Type} [Fintype E] (U : Space E) (A B : Set E),
      Regular (padded U A B) ↔ Regular (grade U A B) := by
  intro E _ U A B
  have off : ∀ y ∈ padded U A B, ∀ i ∉ B \ A, y i = 0 := by
    rintro _ ⟨x,hx,rfl⟩ i hi
    by_cases hb : i ∈ B
    · exact (Set.indicator_of_mem hb x).trans ((Wing.mem_center_iff.mp hx).2 i
        (by_contra fun ha ↦ hi ⟨hb,ha⟩))
    exact Set.indicator_of_notMem hb x
  have eq : padded U A B = Block.keep (center U A) B := by
    ext x
    rw [Wing.mem_keep_iff]
    rfl
  rw [regular_iff_project _ _ off,eq,Wing.Cost.keep_project _ Set.sdiff_subset]
  rfl

theorem flagTransfer :
    open Matrix Module Function Cap Saturation in
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M)
      (t : Set M → Set E),
      Monotone t → t ∅ = ∅ → t Set.univ = Set.univ →
      (∀ A B, A ⊆ B → Regular (padded U (t A) (t B)) → Regular (padded V A B)) →
        nonregularity V ≤ nonregularity U := by
  intro E M _ _ U V t mono zero top transfer
  obtain ⟨k,F,hk,mF,zF,tF,count⟩ := nonregularity_mem V
  have sub : bad V F k ⊆ bad U (t ∘ F) k := by
    intro i hi
    obtain ⟨mem,notReg⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem,fun hr ↦ notReg ?_⟩
    exact (paddedGrade V _ _).mp (transfer _ _ (mF (Nat.le_succ i))
      ((paddedGrade U _ _).mpr hr))
  rw [← count]
  exact (card_le_card sub).trans (bad_le U hk (mono.comp mF)
    (by rw [Function.comp_apply,zF,zero]) (by rw [Function.comp_apply,tF,top]))

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Lifting triangle pins to pins on touched spokes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device.Touch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}

/-- When a difference has appeared, both its endpoints have appeared. -/
def touch (e : Fin 3 → E) (A : Set E) :=
  {v | (v ∉ Set.range e ∧ v ∈ A) ∨
    (v ∈ Set.range e ∧ ∃ i, e i ∈ A ∧ v ≠ e i)}

theorem mono (e : Fin 3 → E) : Monotone (touch e) := by
  intro A B h v hv
  rcases hv with ⟨out,mem⟩ | ⟨mem,i,hi,ne⟩
  · exact .inl ⟨out,h mem⟩
  exact .inr ⟨mem,i,h hi,ne⟩

theorem empty (e : Fin 3 → E) : touch e ∅ = ∅ := by
  ext v
  simp [touch]

theorem full (inj : Injective e) : touch e Set.univ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  by_cases h : v ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    obtain ⟨j,ne⟩ := exists_ne i
    exact .inr ⟨⟨i,rfl⟩,j,Set.mem_univ _,inj.ne ne.symm⟩
  exact .inl ⟨h,Set.mem_univ _⟩

theorem other {v : E} (h : v ∉ Set.range e) (x : Bits E) :
    omitOne e x v = x v := by simp [omitOne,shift,h]

theorem mate {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : Bits E) (e : Fin 3 → E) : omitOne e x (e i) = x (e j) + x (e k) := by
  have law : ∀ (u : Fin 3 → ZMod 2) (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      u i + (u 0 + u 1 + u 2) = u j + u k := by decide
  simpa [omitOne,shift,Set.mem_range_self,parity] using law (x ∘ e) i j k ij ik jk

theorem third (i j : Fin 3) : ∃ k, k ≠ i ∧ k ≠ j := by revert i j; decide

theorem agrees (inj : Injective e) (A : Set E) (h : Set.EqOn x y (touch e A)) :
    Set.EqOn (omitOne e x) (omitOne e y) A := by
  intro v hv
  by_cases hit : v ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hit
    obtain ⟨j,ji⟩ := exists_ne i
    obtain ⟨k,ki,kj⟩ := third i j
    rw [mate ji.symm ki.symm kj.symm,mate ji.symm ki.symm kj.symm]
    exact congrArg₂ (· + ·) (h (.inr ⟨⟨_,rfl⟩,i,hv,inj.ne ji⟩))
      (h (.inr ⟨⟨_,rfl⟩,i,hv,inj.ne ki⟩))
  rw [other hit,other hit]
  exact h (.inl ⟨hit,hv⟩)

end GroupOptimization.DeltaModularIP.Shared.Device.Touch

end

/-! # A pinned triangle lifts by one choice of the common shift -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device.Touch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}

theorem equal (zero : ∀ v ∈ A, omitOne e x v = 0)
    {i : Fin 3} (hi : e i ∈ A) {a b : Fin 3} (ai : a ≠ i) (bi : b ≠ i) :
    x (e a) = x (e b) := by
  by_cases ab : a = b
  · rw [ab]
  have h := zero _ hi
  rw [mate ai.symm bi.symm ab] at h
  exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero _).symm)

theorem common (zero : ∀ v ∈ A, omitOne e x v = 0) :
    ∃ b : ZMod 2, ∀ v ∈ touch e A, v ∈ Set.range e → x v = b := by
  by_cases hex : ∃ i, e i ∈ A
  · obtain ⟨i,hi⟩ := hex
    obtain ⟨a,ai⟩ := exists_ne i
    refine ⟨x (e a),?_⟩
    rintro _ (⟨out,_⟩|⟨_,j,hj,ne⟩) ⟨b,rfl⟩
    · exact (out ⟨_,rfl⟩).elim
    obtain ⟨k,ki,kj⟩ := third i j
    exact (equal zero hj (fun eq ↦ ne (congrArg e eq)) kj).trans (equal zero hi ki ai)
  refine ⟨0,?_⟩
  rintro v (⟨out,_⟩|⟨_,j,hj,_⟩) hit
  · exact (out hit).elim
  exact (hex ⟨j,hj⟩).elim

theorem pins (inj : Injective e) (free : shift e ∈ U) (A : Set E) :
    center (U.map (omitOne e)) A = (center U (touch e A)).map (omitOne e) := by
  ext w
  rw [Wing.mem_center_iff]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,zero⟩
    obtain ⟨b,all⟩ := common zero
    refine ⟨x+b • shift e,Wing.mem_center_iff.mpr ⟨U.add_mem hx (U.smul_mem _ free),?_⟩,?_⟩
    · rintro v (⟨out,mem⟩|⟨hit,mem⟩)
      · have eq := zero v mem
        rw [other out] at eq
        simp [shift,out,eq]
      rw [Pi.add_apply,all v (.inr ⟨hit,mem⟩) hit,Pi.smul_apply,shift,
        Set.indicator_of_mem hit,Pi.one_apply,smul_eq_mul,mul_one,CharTwo.add_self_eq_zero]
    have skip : omitOne e (shift e) = 0 := by
      change shift e + parity e (shift e) • shift e = 0
      rw [parity_shift inj,one_smul]
      exact funext fun i ↦ CharTwo.add_self_eq_zero (shift e i)
    rw [map_add,map_smul,skip,smul_zero,add_zero]
  rintro ⟨x,hx,rfl⟩
  refine ⟨⟨_,hx.1,rfl⟩,?_⟩
  have agree : Set.EqOn x 0 (touch e A) := fun v hv ↦ (Wing.mem_center_iff.mp hx).2 v hv
  exact fun v hv ↦ (agrees inj A agree hv).trans (congrFun (map_zero _) v)

theorem layer_eq (inj : Injective e) (free : shift e ∈ U) (A B : Set E) :
    padded (U.map (omitOne e)) A B =
      (padded U (touch e A) (touch e B)).map ((keep B).comp (omitOne e)) := by
  unfold padded
  rw [pins inj free,← Submodule.map_comp,← Submodule.map_comp]
  congr 1
  ext x i
  change B.indicator (omitOne e x) i = B.indicator (omitOne e ((touch e B).indicator x)) i
  by_cases hi : i ∈ B
  · rw [Set.indicator_of_mem hi,Set.indicator_of_mem hi]
    exact agrees inj B (fun _ h ↦ (Set.indicator_of_mem h x).symm) hi
  rw [Set.indicator_of_notMem hi,Set.indicator_of_notMem hi]

end GroupOptimization.DeltaModularIP.Shared.Device.Touch

end

/-! # Regularity under the star and triangle operations on three fixed labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Relations Binary Function
open scoped Classical

variable {E : Type} {e : Fin 3 → E}

open Replication

namespace Star

abbrev Rest (e : Fin 3 → E) := ↥(Set.range e)ᶜ

def input (e : Fin 3 → E) : Rest e ⊕ Fin 3 → E :=
  Sum.elim Subtype.val e

/-- The differences are ordered by the pairs 01, 02, 12, so the
corresponding omitted indices are 2, 1, 0. -/
def output (e : Fin 3 → E) : Rest e ⊕ Fin 3 → E :=
  Sum.elim Subtype.val (fun j ↦ e j.rev)

theorem surj (e : Fin 3 → E) : Surjective (output e) := by
  intro i
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    exact ⟨.inr j.rev,congrArg e (Fin.rev_rev j)⟩
  exact ⟨.inl ⟨i,h⟩,rfl⟩

theorem free (e : Fin 3 → E) :
    read (ZMod 2) (input e) (shift e) =
      Sum.elim (0 : Bits (Rest e)) (1 : Bits (Fin 3)) := by
  funext i
  cases i with
  | inl i => exact Set.indicator_of_notMem i.property _
  | inr j => exact shift_on _ _

theorem intertwine (e : Fin 3 → E) (x : Bits E) :
    read (ZMod 2) (output e) (omitOne e x) =
      Mark.deltaMap (Rest e) (read (ZMod 2) (input e) x) := by
  funext i
  cases i with
  | inl i =>
    change omitOne e x i.val = x i.val
    rw [omitOne_apply,shift,Set.indicator_of_notMem i.property,mul_zero,add_zero]
  | inr j =>
    change omitOne e x (e j.rev) = Mark.differences (x ∘ e) j
    rw [omitOne_apply,shift_on,mul_one]
    exact (by decide : ∀ (v : Bits (Fin 3)) (l : Fin 3),
      v l.rev + (v 0 + v 1 + v 2) = Mark.differences v l) (x ∘ e) j

theorem commute (U : Space E) (e : Fin 3 → E) :
    copies (U.map (omitOne e)) (output e) =
      (copies U (input e)).map (Mark.deltaMap (Rest e)) := by
  unfold copies
  rw [← Submodule.map_comp,← Submodule.map_comp]
  exact congrArg (fun h ↦ U.map h) (LinearMap.ext (intertwine e))

end Star

theorem starRegular :
    open Finset Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (e : Fin 3 → E),
      Injective e → shift e ∈ U → Regular U → Regular (U.map (omitOne e)) := by
  intro E _ U e _ free reg
  have h := Mark.starToTriangle _ (regular (Star.input e) reg) ⟨_,free,Star.free e⟩
  rw [← Star.commute] at h
  obtain ⟨σ,right⟩ := (Star.surj e).hasRightInverse
  rw [← copies_leftInverse (U.map (omitOne e)) right]
  exact regular σ h

theorem triangleRegular :
    open Finset Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (e : Fin 3 → E),
      Injective e → (∀ x ∈ U, parity e x = 0) → Regular U → Regular (U.comap (omitOne e)) := by
  intro E _ U e inj even reg
  have free : shift e ∈ dual U := by
    refine mem_dual.mpr fun x hx ↦ ?_
    rw [dotProduct_comm,shift_dot inj,even x hx]
  have eq : dual ((dual U).map (omitOne e)) = U.comap (omitOne e) := by
    ext x
    rw [mem_dual,Submodule.mem_comap]
    conv_rhs => rw [← dual_dual U,mem_dual]
    constructor
    · intro h y hy
      rw [← omitOne_symmetric inj]
      exact h _ ⟨y,hy,rfl⟩
    rintro h _ ⟨y,hy,rfl⟩
    rw [omitOne_symmetric inj]
    exact h y hy
  rw [← eq]
  exact (starRegular _ e inj free reg.dual).dual

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Local formulas for simultaneous triangle differences -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Function Finset Relations
open scoped Classical

variable {C E : Type} {r : C → Fin 3 → E} {J : Finset C} {i : C} {W : Space E}

theorem Apart.mono {K : Finset C} (apart : Apart r J) (sub : K ⊆ J) : Apart r K :=
  ⟨fun j hj ↦ apart.1 j (sub hj),fun j hj k hk ↦ apart.2 j (sub hj) k (sub hk)⟩

theorem turn_off (x : Bits E) (e : E) (out : ∀ i ∈ J, e ∉ Set.range (r i)) :
    turn r J x e = x e := by
  change x e + (∑ j ∈ J, parity (r j) x • shift (r j)) e = _
  simp only [Finset.sum_apply]
  rw [sum_eq_zero,add_zero]
  intro j hj
  rw [Pi.smul_apply,shift,Set.indicator_of_notMem (out j hj),smul_zero]

theorem Apart.turn_link (apart : Apart r J) (hi : i ∈ J) (x : Bits E) (j : Fin 3) :
    turn r J x (r i j) = x (r i j) + parity (r i) x := by
  change x (r i j) + (∑ k ∈ J, parity (r k) x • shift (r k)) (r i j) = _
  simp only [Finset.sum_apply]
  rw [sum_eq_single_of_mem i hi,Pi.smul_apply,shift_on,smul_eq_mul,mul_one]
  intro k hk ne
  have outside := Set.disjoint_left.mp (apart.2 _ hi _ hk ne.symm) (Set.mem_range_self j)
  rw [Pi.smul_apply,shift,Set.indicator_of_notMem outside,smul_zero]

theorem Apart.turn_even (apart : Apart r J) (W : Space E) : Even (W.map (turn r J)) r J := by
  rintro i hi _ ⟨x,_,rfl⟩
  unfold parity
  simp only [apart.turn_link hi]
  exact (by decide : ∀ a b c : ZMod 2,
    (a+(a+b+c))+(b+(a+b+c))+(c+(a+b+c)) = 0) _ _ _

theorem Apart.turn_shift (apart : Apart r (insert i J)) (hi : i ∉ J) :
    turn r J (shift (r i)) = shift (r i) := by
  change shift (r i) + ∑ j ∈ J, parity (r j) (shift (r i)) • shift (r j) = _
  rw [sum_eq_zero,add_zero]
  intro j hj
  have off (a) : shift (r i) (r j a) = 0 := by
    have dis := apart.2 _ (mem_insert_of_mem hj) _ (mem_insert_self i J)
      (show j ≠ i from fun eq ↦ hi (eq ▸ hj))
    exact Set.indicator_of_notMem (Set.disjoint_left.mp dis (Set.mem_range_self a)) _
  simp [parity,off]

theorem Apart.turn_insert (apart : Apart r (insert i J)) (hi : i ∉ J) :
    turn r (insert i J) = (omitOne (r i)).comp (turn r J) := by
  apply LinearMap.ext
  intro x
  have same (a) : turn r J x (r i a) = x (r i a) := by
    apply turn_off
    intro j hj
    have dis := apart.2 _ (mem_insert_self i J) _ (mem_insert_of_mem hj)
      (show i ≠ j from fun eq ↦ hi (eq ▸ hj))
    exact Set.disjoint_left.mp dis (Set.mem_range_self a)
  have eq : parity (r i) (turn r J x) = parity (r i) x := by simp [parity,same]
  change x + ∑ j ∈ insert i J, parity (r j) x • shift (r j) =
    turn r J x + parity (r i) (turn r J x) • shift (r i)
  rw [eq,sum_insert hi,add_comm (parity (r i) x • shift (r i)),← add_assoc]
  rfl

theorem Free.mem_turn (free : Free W r J) (x : Bits E) : turn r J x ∈ W ↔ x ∈ W := by
  have h : ∑ i ∈ J, parity (r i) x • shift (r i) ∈ W :=
    W.sum_mem (fun i hi ↦ W.smul_mem _ (free _ hi))
  change x + ∑ i ∈ J, parity (r i) x • shift (r i) ∈ W ↔ _
  exact ⟨fun hx ↦ by simpa only [add_sub_cancel_right] using W.sub_mem hx h,
    fun hx ↦ W.add_mem hx h⟩

theorem Free.comap_turn (free : Free W r J) : (W.map (turn r J)).comap (turn r J) = W := by
  ext x
  constructor
  · rintro ⟨y,hy,eq⟩
    exact (free.mem_turn x).mp (eq ▸ (free.mem_turn y).mpr hy)
  exact fun hx ↦ ⟨x,hx,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Layers before the first or after a previous triangle edge -/

namespace GroupOptimization.DeltaModularIP.Shared.Device.Touch

open Relations Binary Function Replication
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {e : Fin 3 → E} {A B : Set E}

namespace Layer

theorem restrict (reg : Regular U) (B : Set E) : Regular (U.map (keep B)) := by
  apply copyBits _ _ reg
  intro v
  by_cases hv : v ∈ B
  · exact .inr ⟨v,fun x _ ↦ Set.indicator_of_mem hv x⟩
  exact .inl fun x _ ↦ Set.indicator_of_notMem hv x

theorem before (reg : Regular U) (miss : ¬ ∃ i, e i ∈ B) :
    Regular (U.map ((keep B).comp (omitOne e))) := by
  have eq : (keep B).comp (omitOne e) = keep B := by
    apply LinearMap.ext
    intro x
    change B.indicator (omitOne e x) = B.indicator x
    apply Set.indicator_congr
    intro v hv
    apply other
    rintro ⟨i,rfl⟩
    exact miss ⟨i,hv⟩
  rw [eq]
  exact restrict reg B

/-- A previously seen difference pins both of its endpoints. Every new
difference then reads just a single coordinate or zero. -/
theorem after (inj : Injective e) (sub : A ⊆ B)
    (reg : Regular (padded U (touch e A) (touch e B))) {i : Fin 3} (hi : e i ∈ A) :
    Regular ((padded U (touch e A) (touch e B)).map (omitOne e)) := by
  have off (j : Fin 3) (ne : j ≠ i) :
      ∀ x ∈ padded U (touch e A) (touch e B), x (e j) = 0 := by
    have hit : e j ∈ touch e A := .inr ⟨⟨j,rfl⟩,i,hi,inj.ne ne⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (Set.indicator_of_mem (mono e sub hit) x).trans ((Wing.mem_center_iff.mp hx).2 _ hit)
  apply copyBits _ _ reg
  intro v
  by_cases h : v ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    obtain ⟨l,lj⟩ := exists_ne j
    obtain ⟨k,kj,kl⟩ := third j l
    by_cases li : l = i
    · subst l
      refine .inr ⟨e i,fun x hx ↦ ?_⟩
      rw [mate lj.symm kj.symm kl.symm,off _ kl _ hx,add_zero]
    refine .inr ⟨e k,fun x hx ↦ ?_⟩
    rw [mate lj.symm kj.symm kl.symm,off _ li _ hx,zero_add]
  exact .inr ⟨v,fun x _ ↦ other h x⟩

end Layer

end GroupOptimization.DeltaModularIP.Shared.Device.Touch

/-! # Regularity of the triangle image on each layer -/

namespace GroupOptimization.DeltaModularIP.Shared.Device.Touch

open Relations Binary Function Replication
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {e : Fin 3 → E} {A B : Set E}

/-- On the layer where the first difference appears, complete the star by
copying a touched spoke to each missing position. The differences retained
in this layer depend only on the positions that were already present. -/
theorem Layer.first (inj : Injective e) (free : shift e ∈ U)
    (reg : Regular (padded U (touch e A) (touch e B)))
    (miss : ¬ ∃ i, e i ∈ A) {i : Fin 3} (hi : e i ∈ B) :
    Regular ((padded U (touch e A) (touch e B)).map ((keep B).comp (omitOne e))) := by
  obtain ⟨j,ne⟩ := exists_ne i
  have hit : e j ∈ touch e B := .inr ⟨⟨j,rfl⟩,i,hi,inj.ne ne⟩
  let π : E → E := fun v ↦ if v ∈ Set.range e ∧ v ∉ touch e B then e j else v
  have same (x : Bits E) : Set.EqOn (read (ZMod 2) π x) x (touch e B) := by
    intro v hv
    simp [π,hv]
  have fixed : shift e ∈ Block.center U (touch e A) := by
    refine Wing.mem_center_iff.mpr ⟨free,?_⟩
    rintro v (⟨out,_⟩ | ⟨_,l,hl,_⟩)
    · exact Set.indicator_of_notMem out _
    exact (miss ⟨l,hl⟩).elim
  let V := padded U (touch e A) (touch e B)
  have fullShift : shift e ∈ copies V π := by
    refine ⟨_,⟨_,fixed,rfl⟩,?_⟩
    funext v
    change (touch e B).indicator (shift e) (π v) = shift e v
    by_cases hv : v ∈ touch e B
    · simp [π,hv]
    by_cases hr : v ∈ Set.range e
    · rw [show π v = e j from ite_eq_left ⟨hr,hv⟩,Set.indicator_of_mem hit,
        shift_on,shift,Set.indicator_of_mem hr]
      rfl
    rw [show π v = v from ite_eq_right (fun h ↦ hr h.1),
      Set.indicator_of_notMem hv,shift,Set.indicator_of_notMem hr]
  let h := (keep B).comp (omitOne e)
  have eq : h.comp (read (ZMod 2) π) = h := by
    apply LinearMap.ext
    intro x
    exact Set.indicator_congr (agrees inj B (same x))
  have image : V.map h = ((copies V π).map (omitOne e)).map (keep B) := by
    rw [copies,← Submodule.map_comp,← Submodule.map_comp,eq]
  change Regular (V.map h)
  rw [image]
  exact Layer.restrict (starRegular _ e inj fullShift (regular π reg)) B

theorem layer_regular (inj : Injective e) (free : shift e ∈ U) (A B : Set E)
    (sub : A ⊆ B) (reg : Regular (padded U (touch e A) (touch e B))) :
    Regular ((padded U (touch e A) (touch e B)).map ((keep B).comp (omitOne e))) := by
  by_cases early : ∃ i, e i ∈ A
  · obtain ⟨i,hi⟩ := early
    rw [Submodule.map_comp]
    exact Layer.restrict (Layer.after inj sub reg hi) B
  by_cases hit : ∃ i, e i ∈ B
  · obtain ⟨i,hi⟩ := hit
    exact Layer.first inj free reg early hi
  exact Layer.before reg hit

end GroupOptimization.DeltaModularIP.Shared.Device.Touch

/-! # The disjoint list of blocks needing a star operation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device.Extraction

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {l : ∀ c : C, ↥(s ⁻¹' {c}) → E} {a : C → Option (Fin 3 → M)} {Z : C → Set E}

def slot {s : M → C} (l : ∀ c : C, ↥(s ⁻¹' {c}) → E) (j : M) : E :=
  l (s j) ⟨j,rfl⟩

theorem slot_eq (i : C) (j : ↥(s ⁻¹' {i})) : slot l j.val = l i j := by
  rcases j with ⟨j,hj⟩
  change s j = i at hj
  subst i
  rfl

variable (pos : ∀ i, Positions t s Y f i (Z i) (l i) (a i))
include pos

theorem tag_slot (j : M) : t (slot l j) = s j := (pos (s j)).inside ⟨_,rfl⟩

theorem injective : Injective (slot l) := by
  intro j k eq
  have same : s k = s j := by rw [← tag_slot pos k,← tag_slot pos j,eq]
  let b : ↥(s ⁻¹' {s j}) := ⟨k,same⟩
  have h := show (⟨j,rfl⟩ : ↥(s ⁻¹' {s j})) = b from
    (pos (s j)).injective (eq.trans (slot_eq (l := l) (s j) b))
  exact congrArg Subtype.val h

theorem away : Disjoint (⋃ i, Z i) (Set.range (slot l)) := by
  apply Set.disjoint_left.mpr
  rintro _ h ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  have eq : t (slot l j) = i := (pos i).pins hi
  rw [tag_slot pos] at eq
  subst i
  exact Set.disjoint_left.mp (pos _).apart hi ⟨_,rfl⟩

abbrev Chosen (a : C → Option (Fin 3 → M)) := {i // (a i).isSome}

def triples (a : C → Option (Fin 3 → M)) (i : Chosen a) := (a i.val).get i.property

omit pos in
theorem chosen (i : Chosen a) : a i.val = some (triples a i) :=
  (Option.some_get i.property).symm

theorem labels (i : Chosen a) : Set.range (triples a i) = s ⁻¹' {i.val} :=
  ((pos i.val).triple _ (chosen i)).2.1

variable [Fintype C]

theorem apart : Apart (triples a) univ := by
  refine ⟨fun i _ ↦ ((pos i.val).triple _ (chosen i)).1,?_⟩
  intro i _ j _ ne
  rw [labels pos,labels pos]
  exact Set.disjoint_left.mpr fun _ hi hj ↦ ne (Subtype.ext ((show s _ = i.val from hi).symm.trans hj))

theorem even (h : Realizes Y f U) : Even (U.map f) (triples a) univ := by
  rintro i _ _ ⟨y,hy,rfl⟩
  exact ((pos i.val).triple _ (chosen i)).2.2 _ (h.1 hy)

theorem value (w : Bits M) (i : C) :
    Set.EqOn (turn (triples a) univ w) (decode (a i) w) (s ⁻¹' {i}) := by
  intro j hj
  cases eq : a i with
  | none =>
    apply turn_off w j
    intro z _ mem
    rw [labels pos] at mem
    have same : z.val = i := (show s j = z.val from mem).symm.trans hj
    have h := z.property
    simp [same,eq] at h
  | some r =>
    let z : Chosen a := ⟨i,by simp [eq]⟩
    have same : triples a z = r := Option.some.inj ((chosen z).symm.trans eq)
    have mem : j ∈ Set.range (triples a z) := (labels pos z).symm ▸
      (show j ∈ s ⁻¹' {z.val} from hj)
    obtain ⟨u,rfl⟩ := mem
    change _ = omitOne r w _
    rw [(apart pos).turn_link (mem_univ z),← same,omitOne_apply,shift_on,mul_one]

end GroupOptimization.DeltaModularIP.Shared.Device.Extraction

end

/-! # Private words on at most three surviving labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Function Relations Binary Module
open scoped Classical

theorem simple :
    open Finset Matrix Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {I : Type} [Fintype I] (X : Space I), InternalFour X →
      Distinct X (fun _ ↦ ()) ∧ ∀ x ∈ X, (support x).ncard ≤ 2 → x = 0 := by
  intro I _ X four
  have three : ThreeConnected X := ⟨four.1,fun S ↦ (four.2 S).1⟩
  have simpX := Wing.simple_connected three
  refine ⟨⟨fun i ↦ simpX.1 i trivial,
    fun i j _ h ↦ simpX.distinct i trivial j trivial h⟩,?_⟩
  intro x hx small
  let S := support x
  have total := Set.ncard_add_ncard_compl S
  change S.ncard ≤ 2 at small
  rw [← Nat.card_coe_set_eq] at small
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := I)] at total
  have := three.1
  have := three.2 S
  have := cutOrder_add_finrank_sectionSpace X S
  have upper := (project X S).finrank_le
  rw [finrank_pi,← Nat.card_eq_fintype_card] at upper
  have bot : sectionSpace X S = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have pin : restrictCoords (ZMod 2) Sᶜ x = 0 :=
    funext fun i ↦ show x i = 0 from by_contra fun h ↦ i.property h
  have mem : restrictCoords (ZMod 2) S x ∈ sectionSpace X S :=
    mem_sectionSpace.mpr ⟨x,hx,pin,rfl⟩
  rw [bot,Submodule.mem_bot] at mem
  funext i
  by_contra ne
  exact ne (congrFun mem ⟨i,ne⟩)

namespace Small

variable {I C : Type} [Fintype I] {X K : Space I} {t : I → C}

def active (K : Space I) (t : I → C) : Set C :=
  {c | ∃ x ∈ K, ∃ i, t i = c ∧ x i ≠ 0}

theorem full (four : InternalFour X) (sub : K ≤ X) (ind : Clique.Independent K t)
    (small : ∀ c, (t ⁻¹' {c}).ncard ≤ 3) {x : Bits I} (hx : x ∈ K) {i : I} (hi : x i ≠ 0) :
    (t ⁻¹' {t i}).ncard = 3 ∧ (t ⁻¹' {t i}).indicator x = (t ⁻¹' {t i}).indicator 1 := by
  let S := t ⁻¹' {t i}
  have nz : S.indicator x ≠ 0 := fun eq ↦ hi
    ((Set.indicator_of_mem (show i ∈ S from rfl) x).symm.trans (congrFun eq i))
  have big : 2 < (support (S.indicator x)).ncard :=
    lt_of_not_ge fun low ↦ nz ((simple X four).2 _ (sub (ind _ _ hx)) low)
  have cover : support (S.indicator x) ⊆ S := Set.support_indicator_subset
  have lo := Set.ncard_le_ncard cover
  have upper : S.ncard ≤ 3 := small _
  have all := Set.eq_of_subset_of_ncard_le cover (by omega)
  refine ⟨show S.ncard = 3 by omega,?_⟩
  funext j
  by_cases hj : j ∈ S
  · rw [Set.indicator_of_mem hj (1 : Bits I)]
    exact (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ (all.symm.subset hj)
  exact (Set.indicator_of_notMem hj x).trans (Set.indicator_of_notMem hj 1).symm

theorem enumerate (four : InternalFour X) (sub : K ≤ X) (ind : Clique.Independent K t)
    (small : ∀ c, (t ⁻¹' {c}).ncard ≤ 3) (c : active K t) :
    ∃ e : Fin 3 → I, Injective e ∧ Set.range e = t ⁻¹' {c.val} ∧ shift e ∈ X := by
  obtain ⟨x,hx,i,hi,nz⟩ := c.property
  obtain ⟨size,one⟩ := full four sub ind small hx nz
  rw [hi] at size one
  let S := t ⁻¹' {c.val}
  let g : Fin 3 ≃ S := (Fintype.equivFinOfCardEq (show Fintype.card S = 3 by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; exact size)).symm
  have ran : Set.range (Subtype.val ∘ g) = S := by
    rw [Set.range_comp,g.surjective.range_eq]
    simp
  refine ⟨_,Subtype.val_injective.comp g.injective,ran,?_⟩
  rw [shift,ran,← one]
  exact sub (ind _ _ hx)

end Small

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Turning all active private triples into pair differences -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Function Relations Binary Finset
open scoped Classical

theorem turnSmall :
    open Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {I C : Type} [Fintype I] [Fintype C] (X K : Space I) (t : I → C),
      InternalFour X → K ≤ X → Clique.Independent K t → (∀ c, (t ⁻¹' {c}).ncard ≤ 3) →
      ∃ (T : Type) (_ : Fintype T) (r : T → Fin 3 → I), Apart r univ ∧ Free X r univ ∧
        K ≤ LinearMap.ker (turn r univ) ∧ LocalMap t (turn r univ) ∧
        Distinct (X.map (turn r univ)) t := by
  intro I C _ _ X K t four sub ind small
  let T := Small.active K t
  choose r inj ran free using Small.enumerate four sub ind small
  have apart : Apart r univ := by
    refine ⟨fun c _ ↦ inj c,fun c _ d _ ne ↦ ?_⟩
    rw [ran,ran]
    exact Set.disjoint_left.mpr fun i hi hj ↦
      ne (Subtype.ext ((show t i = c.val from hi).symm.trans hj))
  let u := turn r univ
  have val (c : T) (i : I) (hi : t i = c.val) (x : Bits I) :
      u x i = x i + parity (r c) x := by
    obtain ⟨j,rfl⟩ := (ran c).symm.subset hi
    exact apart.turn_link (mem_univ c) x j
  have off (i : I) (hi : t i ∉ T) (x : Bits I) : u x i = x i := by
    apply turn_off
    intro c _ mem
    have eq : t i = c.val := (ran c).subset mem
    exact hi (eq.symm ▸ c.property)
  have localMap : LocalMap t u := by
    intro i x zero
    by_cases hi : t i ∈ T
    · let c : T := ⟨t i,hi⟩
      have kill (j) : x (r c j) = 0 := zero _ ((ran c).subset (Set.mem_range_self j))
      rw [val c i rfl,zero i rfl]
      simp [parity,kill]
    exact (off i hi x).trans (zero i rfl)
  refine ⟨T,inferInstance,r,apart,fun c _ ↦ free c,?_,localMap,?_,?_⟩
  · intro x hx
    apply LinearMap.mem_ker.mpr
    funext i
    by_cases live : ∃ j, t j = t i ∧ x j ≠ 0
    · obtain ⟨j,ji,nz⟩ := live
      let c : T := ⟨t i,x,hx,j,ji,nz⟩
      have one (k : I) (hk : t k = t i) : x k = 1 := by
        have inside : k ∈ t ⁻¹' {t j} := hk.trans ji.symm
        have h := (Small.full four sub ind small hx nz).2
        exact (Set.indicator_of_mem inside x).symm.trans
          ((congrFun h k).trans (Set.indicator_of_mem inside 1))
      have ones (l) : x (r c l) = 1 := one _ ((ran c).subset (Set.mem_range_self l))
      change u x i = 0
      rw [val c i rfl,one i rfl,parity,ones,ones,ones]
      decide
    exact localMap i x (fun j eq ↦ by_contra fun nz ↦ live ⟨j,eq,nz⟩)
  · intro i
    by_cases hi : t i ∈ T
    · let c : T := ⟨t i,hi⟩
      obtain ⟨l,hl⟩ := (ran c).symm.subset (show t i = c.val from rfl)
      obtain ⟨j,k,ne,agree⟩ := (by decide : ∀ l : Fin 3, ∃ j k : Fin 3, j ≠ k ∧
        ∀ v : Bits (Fin 3), v l + parity id v = 0 → v j = v k) l
      by_contra! zero
      apply ne
      apply inj c
      apply (simple X four).1.2 _ _ rfl
      intro x hx
      apply agree (x ∘ r c)
      have h := zero (u x) ⟨x,hx,rfl⟩
      rw [← hl,apart.turn_link (mem_univ c)] at h
      exact h
    obtain ⟨x,hx,nz⟩ := (simple X four).1.1 i
    exact ⟨u x,⟨x,hx,rfl⟩,fun h ↦ nz ((off i hi x).symm.trans h)⟩
  intro i j eq same
  apply (simple X four).1.2 i j rfl
  intro x hx
  have h := same (u x) ⟨x,hx,rfl⟩
  by_cases hi : t i ∈ T
  · let c : T := ⟨t i,hi⟩
    rw [val c i rfl,val c j eq.symm] at h
    exact add_right_cancel h
  rwa [off i hi,off j (eq ▸ hi)] at h

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # The component partition of the equations refines the given blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Relations Binary Block Function
open scoped Classical

variable {E M C : Type} [Fintype E] {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

theorem Words.dot (S : Set E) (x y : Bits E) :
    x ⬝ᵥ S.indicator y = S.indicator x ⬝ᵥ y := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [hi]

theorem Frame.independent (fr : Frame t s Y f) : Clique.Independent (equations Y f) t := by
  intro S x hx
  refine mem_dual.mpr fun y hy ↦ ?_
  rw [Words.dot]
  apply mem_dual.mp hx
  refine ⟨fr.blocks _ _ hy.1,LinearMap.mem_ker.mpr ?_⟩
  rw [fr.blockMap _ y hy.1,LinearMap.mem_ker.mp hy.2]
  simp

theorem componentTags :
    open Finset Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∃ tag : E → E, Clique.Independent (equations Y f) tag ∧
        (∀ e, Clique.Component (equations Y f) (tag ⁻¹' {tag e})) ∧
        (∀ e, tag ⁻¹' {tag e} ⊆ t ⁻¹' {t e}) ∧
        ∀ x, Pair.Elementary (equations Y f) x → ∀ e ∈ support x, support x ⊆ tag ⁻¹' {tag e} := by
  intro E M C _ _ _ t s Y f fr
  obtain ⟨tag,ind,comp⟩ := Clique.splitComponents (equations Y f)
  refine ⟨tag,ind,comp,?_,?_⟩
  · intro e
    let S := tag ⁻¹' {tag e}
    let T := t ⁻¹' {t e}
    have closed : Clique.ClosedOn (equations Y f) (S ∩ T) := by
      intro x hx
      have eq : (S ∩ T).indicator x = S.indicator (T.indicator x) := by
        funext i
        by_cases h : i ∈ S <;> simp [Set.indicator,h]
      rw [eq]
      exact ind _ _ (fr.independent _ x hx)
    have eq := (comp e).2.2 _ Set.inter_subset_left ⟨e,rfl,rfl⟩ closed
    exact eq.symm.subset.trans Set.inter_subset_right
  intro x hx e he
  obtain ⟨i,sub⟩ := hx.one_cell ind
  have eq : tag e = i := sub he
  rwa [eq]

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Exposed marks are read by elementary equations in their own block -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Relations Binary Block Function
open scoped Classical

variable {E M C : Type} [Fintype E] {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

namespace Words

variable {P : Set E} {j : M} {x y : Bits E}

/-- If all supported elementary equations vanish on a physical word, its
marks have a representative vanishing at the proposed pins. -/
theorem lift (hy : y ∈ Y)
    (zero : ∀ x, Pair.Elementary (Pair.onSet (equations Y f) P) x → x ⬝ᵥ y = 0) :
    f y ∈ (center Y P).map f := by
  let W := Y ⊓ LinearMap.ker f
  have orth : Pair.onSet (equations Y f) P ≤
      LinearMap.ker (dotProductBilin (ZMod 2) (ZMod 2) y) := by
    refine (span_elementary _).trans (Submodule.span_le.mpr fun x hx ↦ ?_)
    change y ⬝ᵥ x = 0
    rw [dotProduct_comm,zero x hx]
  have mem : P.indicator y ∈ Block.keep W P := by
    rw [← dual_dual (Block.keep W P),mem_dual]
    intro v hv
    have d : P.indicator v ∈ equations Y f := by
      refine mem_dual.mpr fun z hz ↦ ?_
      rw [dot]
      exact mem_dual.mp hv _ (Wing.mem_keep_iff.mpr ⟨z,hz,rfl⟩)
    rw [dot,dotProduct_comm]
    exact orth (Pair.mem_onSet.mpr ⟨d,Set.support_indicator_subset⟩)
  obtain ⟨z,hz,eq⟩ := Wing.mem_keep_iff.mp mem
  refine ⟨y-z,Wing.mem_center_iff.mpr ⟨Y.sub_mem hy hz.1,?_⟩,?_⟩
  · intro i hi
    exact sub_eq_zero.mpr (by simpa [hi] using congrFun eq.symm i)
  rw [map_sub,LinearMap.mem_ker.mp hz.2,sub_zero]

/-- The physical pins realize exactly one mark pin. Hence every equation
on these pins annihilates words on which that mark is zero. -/
theorem vanishes (expose : (center Y P).map f = center (Y.map f) {j})
    (hx : x ∈ Pair.onSet (equations Y f) P) (hy : y ∈ Y) (off : f y j = 0) :
    x ⬝ᵥ y = 0 := by
  have mem : f y ∈ (center Y P).map f := by
    rw [expose]
    exact Wing.mem_center_iff.mpr ⟨⟨y,hy,rfl⟩,by simpa using off⟩
  obtain ⟨z,hz,eq⟩ := mem
  obtain ⟨dualX,sub⟩ := Pair.mem_onSet.mp hx
  have diff : y-z ∈ Y ⊓ LinearMap.ker f :=
    ⟨Y.sub_mem hy hz.1,LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
  have zero : x ⬝ᵥ z = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : x i = 0
    · rw [hi,zero_mul]
    rw [(Wing.mem_center_iff.mp hz).2 i (sub hi),mul_zero]
  have h := mem_dual.mp dualX _ diff
  rwa [dotProduct_comm, dotProduct_sub,zero,sub_zero] at h

end Words

theorem markWords :
    open Finset Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ j, ∃ x, Pair.Elementary (equations Y f) x ∧
        support x ⊆ t ⁻¹' {s j} ∧ Reads Y f x j := by
  intro E M C _ _ _ t s Y f fr j
  obtain ⟨P,sub,expose⟩ := fr.expose j
  obtain ⟨y,hy,live⟩ := fr.live j
  have existsWord : ∃ x, Pair.Elementary (Pair.onSet (equations Y f) P) x ∧ x ⬝ᵥ y ≠ 0 := by
    by_contra! zero
    have mem := Words.lift (P := P) (f := f) hy zero
    rw [expose] at mem
    exact live ((Wing.mem_center_iff.mp mem).2 _ rfl)
  obtain ⟨x,hx,hit⟩ := existsWord
  refine ⟨x,Pair.elementary_of_onSet hx,(Pair.mem_onSet.mp hx.1).2.trans sub,?_⟩
  intro z hz
  by_cases off : f z j = 0
  · exact (Words.vanishes expose hx.1 hz off).trans off.symm
  have eq := (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ off live
  have h := Words.vanishes expose hx.1 (Y.sub_mem hz hy)
    (by rw [map_sub,Pi.sub_apply,eq,sub_self])
  rw [dotProduct_sub,sub_eq_zero] at h
  exact h.trans ((by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ hit off)

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Stability of small blocks and regularity on up to three labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Relations Function Module
open scoped Classical

variable {E M : Type} [Fintype E] {U : Space E}

theorem Pieces.copies (h : Pieces U) {l : M → E} (inj : Injective l) :
    Pieces (Replication.copies U l) := by
  obtain ⟨C,inst,t,ind,size⟩ := h
  refine ⟨C,inst,t ∘ l,?_,?_⟩
  · rintro A _ ⟨x,hx,rfl⟩
    refine ⟨_,ind A x hx,?_⟩
    funext i
    by_cases hi : t (l i) ∈ A <;> simp [hi]
  intro c
  exact (Set.ncard_le_ncard_of_injOn l (fun _ h ↦ h) inj.injOn).trans (size c)

theorem Pieces.project (h : Pieces U) (S : Set E) : Pieces (Binary.project U S) :=
  h.copies (l := (Subtype.val : S → E)) Subtype.val_injective

theorem Pieces.dual (h : Pieces U) : Pieces (Binary.dual U) := by
  obtain ⟨C,inst,t,ind,size⟩ := h
  refine ⟨C,inst,t,?_,size⟩
  intro S x hx
  refine mem_dual.mpr fun y hy ↦ ?_
  rw [Words.dot]
  exact mem_dual.mp hx _ (ind S y hy)

namespace Product

theorem rank_one (U : Space E) (le : finrank (ZMod 2) U ≤ 1) : Regular U := by
  by_cases empty : U = ⊥
  · exact empty.symm ▸ regular_bot
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot empty
  let r : Bits Unit →ₗ[ZMod 2] ZMod 2 := LinearMap.proj ()
  let f := r.smulRight x
  have top : Regular (⊤ : Space Unit) := by
    have eq : dual (⊥ : Space Unit) = ⊤ := by ext; simp [mem_dual]
    rw [← eq]
    exact regular_bot.dual
  have reg : Regular ((⊤ : Space Unit).map f) := by
    apply copyBits _ _ top
    intro i
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x i) with off | one
    · exact .inl fun y _ ↦ show y () * x i = 0 by rw [off,mul_zero]
    exact .inr ⟨(),fun y _ ↦ show y () * x i = y () by rw [one,mul_one]⟩
  have eq : (⊤ : Space Unit).map f = U := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨y,_,rfl⟩
      exact U.smul_mem _ hx
    have mem : x ∈ (⊤ : Space Unit).map f := ⟨1,Submodule.mem_top,one_smul _ x⟩
    exact le.trans ((finrank_span_singleton nz).symm.le.trans
      (Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr mem))))
  exact eq ▸ reg

theorem three (U : Space E) (le : Fintype.card E ≤ 3) : Regular U := by
  have rank : finrank (ZMod 2) U + finrank (ZMod 2) (dual U) = Fintype.card E :=
    finrank_add_finrank_dual U
  by_cases small : finrank (ZMod 2) U ≤ 1
  · exact rank_one U small
  have hd : finrank (ZMod 2) (dual U) ≤ 1 := by omega
  exact regular_dual_iff.mp (rank_one (dual U) hd)

end Product

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Products of small blocks and spaces at bounded distance from them -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Relations Function Module
open scoped Classical

variable {E M : Type} {U : Space E} {b : ℕ}

theorem Product.split {C : Type} {t : E → C} (h : Clique.Independent U t) (c : C) :
    let S := t ⁻¹' {c}
    U = cutSum S (project U S) (project U Sᶜ) := by
  let S := t ⁻¹' {c}
  refine le_antisymm (fun x hx ↦ mem_cutSum.mpr
    ⟨mem_project.mpr ⟨x,hx,rfl⟩,mem_project.mpr ⟨x,hx,rfl⟩⟩) ?_
  intro x hx
  obtain ⟨left,right⟩ := mem_cutSum.mp hx
  obtain ⟨y,hy,ey⟩ := mem_project.mp left
  obtain ⟨z,hz,ez⟩ := mem_project.mp right
  have eq : x = S.indicator y + Sᶜ.indicator z := by
    funext i
    by_cases hi : i ∈ S
    · rw [Pi.add_apply,Set.indicator_of_mem hi,Set.indicator_of_notMem
        (show i ∉ Sᶜ from fun out ↦ out hi),add_zero]
      exact (congrFun ey ⟨i,hi⟩).symm
    rw [Pi.add_apply,Set.indicator_of_notMem hi,Set.indicator_of_mem
      (show i ∈ Sᶜ from hi),zero_add]
    exact (congrFun ez ⟨i,hi⟩).symm
  rw [eq]
  exact U.add_mem (h {c} y hy) (h {c}ᶜ z hz)

private theorem product_bound (n : ℕ) {E : Type} [Fintype E] (U : Space E)
    (h : Pieces U) (size : Fintype.card E ≤ n) : Regular U := by
  induction n generalizing E with
  | zero => exact Product.three U (by omega)
  | succ n ih =>
    by_cases few : Fintype.card E ≤ 3
    · exact Product.three U few
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card E by omega)
    obtain ⟨C,inst,t,ind,small⟩ := h
    let S := t ⁻¹' {t e}
    have card : Fintype.card S ≤ 3 := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact small _
    have pos := (Set.ncard_pos S.toFinite).mpr ⟨e,rfl⟩
    have loss : Fintype.card ↥(Sᶜ) ≤ n := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_compl,Nat.card_eq_fintype_card]
      omega
    have all : Pieces U := ⟨C,inst,t,ind,small⟩
    have right := ih (project U Sᶜ) (all.project Sᶜ) loss
    rw [Product.split ind (t e)]
    exact (Product.three (project U S) card).cutSum right

variable [Fintype E]

theorem Pieces.regular (h : Pieces U) : Regular U :=
  product_bound (Fintype.card E) U h le_rfl

theorem Near.distance (h : Near U b) : regularDistance U ≤ b := by
  obtain ⟨R,p,le⟩ := h
  exact (p.regular.bound U).trans le

theorem Near.dual (h : Near U b) : Near (Binary.dual U) b := by
  obtain ⟨R,p,le⟩ := h
  exact ⟨_,p.dual,(distance_dual U R).trans_le le⟩

theorem Near.copies [Fintype M] (h : Near U b) {l : M → E} (inj : Injective l) :
    Near (Replication.copies U l) b := by
  obtain ⟨R,p,le⟩ := h
  exact ⟨_,p.copies inj,(distance_map_le U R (Replication.read (ZMod 2) l)).trans le⟩

theorem Near.project (h : Near U b) (S : Set E) : Near (Binary.project U S) b :=
  h.copies (l := (Subtype.val : S → E)) Subtype.val_injective

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Elementary tests for pinning physical labels in a relation -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Relations Block Function
open scoped Classical

variable {E I : Type} [Fintype E] {R : Relations.Rel E I} {P : Set E}
    {v : Bits (E ⊕ I)} {a : Form I}

namespace Detection

/-- Two physical lifts of the same input differ by a zero-fibre word.
Thus the equations supported on the pins vanish on every lift once
one of the lifts vanishes there. -/
theorem test (hv : v ∈ R) (mem : marks E I v ∈ attainable R P)
    {x : Bits E} (hx : x ∈ dual (fiberZero R)) (sub : support x ⊆ P) :
    x ⬝ᵥ phys E I v = 0 := by
  obtain ⟨w,hw,eq⟩ := mem
  obtain ⟨hr,off⟩ := Wing.mem_center_iff.mp hw
  have diff : phys E I (v-w) ∈ fiberZero R :=
    ⟨_,⟨R.sub_mem hv hr,LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩,rfl⟩
  have zero : x ⬝ᵥ phys E I w = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : x i = 0
    · rw [hi,zero_mul]
    have h : phys E I w i = 0 := off _ ⟨i,sub hi,rfl⟩
    rw [h,mul_zero]
  have h := mem_dual.mp hx _ diff
  rwa [dotProduct_comm,map_sub,dotProduct_sub,zero,sub_zero] at h

/-- Vanishing of all elementary tests makes the physical restriction
the restriction of a zero-fibre word. Subtracting it preserves the input. -/
theorem lift (hv : v ∈ R)
    (zero : ∀ x, Pair.Elementary (dual (fiberZero R)) x → support x ⊆ P →
      x ⬝ᵥ phys E I v = 0) :
    marks E I v ∈ attainable R P := by
  let y := phys E I v
  have orth : Pair.onSet (dual (fiberZero R)) P ≤
      LinearMap.ker (dotProductBilin (ZMod 2) (ZMod 2) y) := by
    refine (span_elementary _).trans (Submodule.span_le.mpr fun x hx ↦ ?_)
    change phys E I v ⬝ᵥ x = 0
    rw [dotProduct_comm]
    exact zero _ (Pair.elementary_of_onSet hx) (Pair.mem_onSet.mp hx.1).2
  have mem : P.indicator y ∈ Block.keep (fiberZero R) P := by
    rw [← dual_dual (Block.keep _ P),mem_dual]
    intro u hu
    have d : P.indicator u ∈ dual (fiberZero R) := by
      refine mem_dual.mpr fun z hz ↦ ?_
      rw [Words.dot]
      exact mem_dual.mp hu _ (Wing.mem_keep_iff.mpr ⟨z,hz,rfl⟩)
    rw [Words.dot,dotProduct_comm]
    exact orth (Pair.mem_onSet.mpr ⟨d,Set.support_indicator_subset⟩)
  obtain ⟨_,⟨w,hw,rfl⟩,eq⟩ := Wing.mem_keep_iff.mp mem
  refine ⟨v-w,Wing.mem_center_iff.mpr ⟨R.sub_mem hv hw.1,?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    change phys E I v i - phys E I w i = 0
    exact sub_eq_zero.mpr (by simpa only [Set.indicator_of_mem hi,y] using congrFun eq.symm i)
  rw [map_sub,LinearMap.mem_ker.mp hw.2,sub_zero]

end Detection

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Elementary equations detect exactly the nonzero forms exposed by pins -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Relations Block Function
open scoped Classical

variable {E I : Type} [Fintype E] {R : Relations.Rel E I} {P : Set E}
    {v : Bits (E ⊕ I)} {a : Form I}

/-- On an elementary support, every nonzero supported equation is the
same word. Its single test is therefore sufficient for lifting. -/
theorem Detection.expose (full : R.map (marks E I) = ⊤) {x : Bits E}
    (elem : Pair.Elementary (dual (fiberZero R)) x) (read : Gives R x a) :
    attainable R (support x) = LinearMap.ker a := by
  have liftAll (z : Bits I) : ∃ w ∈ R, marks E I w = z :=
    show z ∈ R.map (marks E I) from full.symm ▸ Submodule.mem_top
  ext z
  obtain ⟨w,hw,rfl⟩ := liftAll z
  rw [LinearMap.mem_ker,← read w hw]
  refine ⟨fun h ↦ test hw h elem.1 Set.Subset.rfl,fun h ↦ lift hw ?_⟩
  intro y hy sub
  have eq := bits_equal (Set.Subset.antisymm sub (elem.2.2 y hy.1 hy.2.1 sub))
  rwa [eq]

theorem detection :
    open Finset Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E I : Type} [Fintype E] [Fintype I] (R : Relations.Rel E I), R.map (marks E I) = ⊤ →
      ∀ (B : Set E) (a : Form I), a ≠ 0 →
        (Detected R B a ↔ ∃ x, Pair.Elementary (dual (fiberZero R)) x ∧
          support x ⊆ B ∧ Gives R x a) := by
  intro E I _ _ R full B a ne
  constructor
  · rintro ⟨_,P,sub,eq⟩
    obtain ⟨z,nz⟩ : ∃ z, a z ≠ 0 := by
      by_contra! all
      exact ne (LinearMap.ext all)
    have mem : z ∈ R.map (marks E I) := by rw [full]; exact Submodule.mem_top
    obtain ⟨v,hv,rfl⟩ := mem
    have witness : ∃ x, Pair.Elementary (dual (fiberZero R)) x ∧
        support x ⊆ P ∧ x ⬝ᵥ phys E I v ≠ 0 := by
      by_contra! zero
      have h := Detection.lift (P := P) hv zero
      rw [eq] at h
      exact nz h
    obtain ⟨x,hx,small,hit⟩ := witness
    refine ⟨x,hx,small.trans sub,?_⟩
    have off (w) (hw : w ∈ R) (zero : a (marks E I w) = 0) : x ⬝ᵥ phys E I w = 0 :=
      Detection.test hw (eq.symm ▸ LinearMap.mem_ker.mpr zero) hx.1 small
    intro w hw
    by_cases zero : a (marks E I w) = 0
    · exact (off _ hw zero).trans zero.symm
    have same := (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b)
    have diff := off (w-v) (R.sub_mem hw hv)
      (by rw [map_sub,map_sub,same _ _ zero nz,sub_self])
    rw [map_sub,dotProduct_sub,sub_eq_zero] at diff
    exact diff.trans (same _ _ hit zero)
  rintro ⟨x,hx,small,read⟩
  exact ⟨ne,_,small,Detection.expose full hx read⟩

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Equations of the zero fiber descend to input forms -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Matrix Relations Function
open scoped Classical

theorem givesForm :
    open Finset Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E I : Type} [Fintype E] [Fintype I] (R : Relations.Rel E I), R.map (marks E I) = ⊤ →
      ∀ x ∈ dual (fiberZero R), ∃ a, Gives R x a := by
  intro E I _ _ R full x hx
  let r := (marks E I).comp R.subtype
  have top : LinearMap.range r = ⊤ := by
    unfold r
    rw [LinearMap.range_comp,Submodule.range_subtype,full]
  obtain ⟨p,hp⟩ := r.exists_rightInverse_of_surjective top
  let read := (phys E I).comp (R.subtype.comp p)
  refine ⟨(dotProductBilin (ZMod 2) (ZMod 2) x).comp read,?_⟩
  intro v hv
  let w := p (marks E I v)
  have eq : marks E I w.val = marks E I v := DFunLike.congr_fun hp (marks E I v)
  have zero : phys E I (v - w.val) ∈ fiberZero R :=
    ⟨_,⟨R.sub_mem hv w.property,LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩,rfl⟩
  have dot := mem_dual.mp hx _ zero
  rw [dotProduct_comm,map_sub,dotProduct_sub,sub_eq_zero] at dot
  exact dot

theorem Inputs.equations_independent {E I C : Type} [Fintype E] {t : E → C}
    {u : I → C} {R : Relations.Rel E I} (h : Inputs t u R) :
    Clique.Independent (dual (fiberZero R)) t := by
  intro A x hx
  refine mem_dual.mpr fun y hy ↦ ?_
  rw [Words.dot]
  apply mem_dual.mp hx
  obtain ⟨v,⟨hv,zero⟩,rfl⟩ := hy
  refine ⟨_,⟨h.blocks A v hv,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · funext i
    have m : v (.inr i) = 0 := congrFun (LinearMap.mem_ker.mp zero) i
    change ((Sum.elim t u) ⁻¹' A).indicator v (.inr i) = 0
    simp [Set.indicator,m]
  funext e
  change ((Sum.elim t u) ⁻¹' A).indicator v (.inl e) =
    (t ⁻¹' A).indicator (phys E I v) e
  by_cases he : t e ∈ A <;> simp [he,phys]

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Recording all exposed forms recovers the zero fiber exactly -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Relations Matrix Function

theorem recordForms_of_parts (detect : (
    open Finset Module Cap Saturation in
    open scoped Classical in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E I : Type} [Fintype E] [Fintype I] (R : Relations.Rel E I), R.map (marks E I) = ⊤ →
      ∀ (B : Set E) (a : Form I), a ≠ 0 →
        (Detected R B a ↔ ∃ x, Pair.Elementary (dual (fiberZero R)) x ∧
          support x ⊆ B ∧ Gives R x a))) :
    open Finset Module Cap Saturation in
    open scoped Classical in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E I M C : Type} [Fintype E] [Fintype I] [Fintype M] [Fintype C]
      (t : E → C) (u : I → C) (R : Relations.Rel E I) (s : M → C) (g : M → Form I),
      Inputs t u R → Catalog t R s g →
      ∃ f : Bits E →ₗ[ZMod 2] Bits M,
        (∀ v ∈ R, f (phys E I v) = LinearMap.pi g (marks E I v)) ∧
        R.map (phys E I) ⊓ LinearMap.ker f = fiberZero R := by
  intro E I M C _ _ _ _ t u R s g inputs cat
  have witness (j : M) : ∃ x, Gives R x (g j) := by
    have found := (cat.exactList (s j) (g j)).mpr ⟨j,rfl,rfl⟩
    obtain ⟨x,_,_,read⟩ := (detect R inputs.full _ _ found.1).mp found
    exact ⟨x,read⟩
  choose x read using witness
  let f := LinearMap.pi (fun j ↦ dotProductBilin (ZMod 2) (ZMod 2) (x j))
  have eq (v) (hv : v ∈ R) : f (phys E I v) = LinearMap.pi g (marks E I v) :=
    funext fun j ↦ read j v hv
  refine ⟨f,eq,le_antisymm ?_ ?_⟩
  · rintro _ ⟨⟨v,hv,rfl⟩,zero⟩
    have off := LinearMap.mem_ker.mp zero
    rw [eq v hv] at off
    have ann : dual (fiberZero R) ≤ LinearMap.ker (dotProductBilin (ZMod 2) (ZMod 2)
        (phys E I v)) := by
      refine (span_elementary _).trans (Submodule.span_le.mpr ?_)
      intro z hz
      have elem : Pair.Elementary (dual (fiberZero R)) z := hz
      obtain ⟨i,sub⟩ := elem.one_cell inputs.equations_independent
      obtain ⟨a,gives⟩ := givesForm R inputs.full z elem.1
      apply LinearMap.mem_ker.mpr
      change phys E I v ⬝ᵥ z = 0
      rw [dotProduct_comm,gives v hv]
      by_cases empty : a = 0
      · rw [empty,LinearMap.zero_apply]
      have found := (detect R inputs.full (t ⁻¹' {i}) a empty).mpr ⟨z,elem,sub,gives⟩
      obtain ⟨j,_,rfl⟩ := (cat.exactList i a).mp found
      exact congrFun off j
    rw [← dual_dual (fiberZero R)]
    refine mem_dual.mpr fun z hz ↦ ?_
    rw [dotProduct_comm]
    exact LinearMap.mem_ker.mp (ann hz)
  rintro _ ⟨v,⟨hv,hz⟩,rfl⟩
  refine ⟨⟨v,hv,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
  rw [eq v hv,LinearMap.mem_ker.mp hz,map_zero]

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Distinguishing two marks on an equation component -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Relations Function
open scoped Classical

variable {E M C : Type} [Fintype E] {t : E → C} {s : M → C}
    {Y : Space E} {f : Bits E →ₗ[ZMod 2] Bits M} {i : C} {j k : M} {S : Set E}

namespace Colour

theorem independent (h : Listed t s Y f) : Clique.Independent (equations Y f) t := by
  intro A x hx
  refine mem_dual.mpr fun y hy ↦ ?_
  rw [Words.dot]
  apply mem_dual.mp hx
  refine ⟨h.blocks _ _ hy.1,LinearMap.mem_ker.mpr ?_⟩
  rw [h.blockMap _ y hy.1,LinearMap.mem_ker.mp hy.2]
  simp

theorem inside (h : Listed t s Y f) (comp : Clique.Component (equations Y f) S) :
    ∃ i, S ⊆ t ⁻¹' {i} := by
  obtain ⟨e,he⟩ := comp.1
  let T := t ⁻¹' {t e}
  have closed : Clique.ClosedOn (equations Y f) (S ∩ T) := by
    intro x hx
    have eq : (S ∩ T).indicator x = S.indicator (T.indicator x) := by
      funext a
      by_cases ha : a ∈ S <;> simp [Set.indicator,ha]
    rw [eq]
    exact comp.2.1 _ (independent h {t e} x hx)
  have eq := comp.2.2 _ Set.inter_subset_left ⟨e,he,rfl⟩ closed
  exact ⟨t e,eq.symm.subset.trans Set.inter_subset_right⟩

/-- Distinct live binary readings cannot have comparable kernels. -/
theorem distinguish (h : Listed t s Y f) (same : s j = s k) (ne : j ≠ k) :
    ∃ y ∈ Y, f y j ≠ 0 ∧ f y k = 0 := by
  by_contra no
  have off (z) (hz : z ∈ Y) (zero : f z k = 0) : f z j = 0 :=
    by_contra fun nz ↦ no ⟨z,hz,nz,zero⟩
  obtain ⟨x,hx,live⟩ := h.live j
  have hit : f x k ≠ 0 := fun zero ↦ live (off _ hx zero)
  apply ne
  apply h.distinct _ _ same
  intro z hz
  by_cases zero : f z k = 0
  · exact (off _ hz zero).trans zero.symm
  have one := (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b)
  have eq := one _ _ zero hit
  have test := off (z-x) (Y.sub_mem hz hx) (by rw [map_sub,Pi.sub_apply,eq,sub_self])
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at test
  exact test.trans (one _ _ live zero)

def Occurs (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (S : Set E) (j : M) :=
  ∃ x, Pair.Elementary (equations Y f) x ∧ support x ⊆ S ∧ Reads Y f x j

theorem detects (occ : Occurs Y f S j) {y : Bits E} (hy : y ∈ Y) (nz : f y j ≠ 0) :
    ∃ x ∈ Block.center (equations Y f) Sᶜ, dotProductBilin (ZMod 2) (ZMod 2) y x ≠ 0 := by
  obtain ⟨x,hx,sub,eq⟩ := occ
  refine ⟨x,Pair.mem_onSet.mpr ⟨hx.1,sub⟩,?_⟩
  change y ⬝ᵥ x ≠ 0
  rwa [dotProduct_comm,eq y hy]

theorem unique [Fintype M] (h : Listed t s Y f) (comp : Clique.Component (equations Y f) S)
    (sub : S ⊆ t ⁻¹' {i}) (two : (s ⁻¹' {i}).ncard = 2)
    (hj : j ∈ s ⁻¹' {i}) (hk : k ∈ s ⁻¹' {i})
    (oj : Occurs Y f S j) (ok : Occurs Y f S k) : j = k := by
  by_contra ne
  have same : s j = s k := (show s j = i from hj).trans (show s k = i from hk).symm
  obtain ⟨y,hy,ny,yk⟩ := distinguish h same ne
  obtain ⟨z,hz,nz,zj⟩ := distinguish h same.symm (Ne.symm ne)
  obtain ⟨w,hw,a,b⟩ := Clique.together _ _ comp _ _ (detects oj hy ny) (detects ok hz nz)
  change y ⬝ᵥ w ≠ 0 at a
  change z ⬝ᵥ w ≠ 0 at b
  rw [dotProduct_comm] at a b
  rcases h.account i w (Pair.elementary_of_onSet hw) ((Pair.mem_onSet.mp hw.1).2.trans sub)
    with off | ⟨l,hl,eq⟩
  · exact a (off _ hy)
  have le : ({j,k} : Set M) ⊆ s ⁻¹' {i} := Set.insert_subset hj (Set.singleton_subset_iff.mpr hk)
  have full := Set.eq_of_subset_of_ncard_le le (by rw [Set.ncard_pair ne,two])
  rcases (show l = j ∨ l = k from full.symm.subset hl) with rfl | rfl
  · exact b ((eq _ hz).trans zj)
  exact a ((eq _ hy).trans yk)

end Colour

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Colouring the components by their exposed directions -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Relations Function
open scoped Classical

variable {E M C : Type} [Fintype E] {t : E → C} {s : M → C}
    {Y : Space E} {f : Bits E →ₗ[ZMod 2] Bits M} {i : C} {j k : M} {S : Set E}

variable [Fintype M]

theorem Colour.component (h : Listed t s Y f) (comp : Clique.Component (equations Y f) S) :
    ∃ c : C × Option M, ∀ x, Pair.Elementary (equations Y f) x → support x ⊆ S →
      (∀ y ∈ Y, x ⬝ᵥ y = 0) ∨ ∃ j, Reads Y f x j ∧ c = split s j := by
  obtain ⟨i,sub⟩ := inside h comp
  have choice : ∃ c, ∀ j ∈ s ⁻¹' {i}, Occurs Y f S j → c = split s j := by
    by_cases active : ∃ j ∈ s ⁻¹' {i}, Occurs Y f S j
    · obtain ⟨j,hj,oj⟩ := active
      refine ⟨split s j,fun k hk ok ↦ ?_⟩
      by_cases two : (s ⁻¹' {i}).ncard = 2
      · exact congrArg (split s) (unique h comp sub two hj hk oj ok)
      simp [split,show s j = i from hj,show s k = i from hk,two]
    exact ⟨(i,none),fun j hj oj ↦ (active ⟨j,hj,oj⟩).elim⟩
  obtain ⟨c,colour⟩ := choice
  refine ⟨c,fun x hx small ↦ ?_⟩
  rcases h.account _ x hx (small.trans sub) with off | ⟨j,hj,reading⟩
  · exact .inl off
  exact .inr ⟨j,reading,colour j hj ⟨x,hx,small,reading⟩⟩

theorem colourWords :
    open Finset Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Listed t s Y f → ∃ t' : E → C × Option M, Colour (split s) Y f t' := by
  intro E M C _ _ _ t s Y f h
  obtain ⟨tag,ind,comp⟩ := Clique.splitComponents (equations Y f)
  choose colour rule using fun e ↦ Colour.component h (comp e)
  /- Use one representative of each nonempty fibre. Different labels of
  a fibre may have been given different choices when all readings vanish. -/
  let rep (d : E) := if hd : d ∈ Set.range tag then hd.choose else d
  refine ⟨colour ∘ rep ∘ tag,fun x hx ↦ ?_⟩
  obtain ⟨d,sub⟩ := hx.one_cell ind
  have same : support x ⊆ (colour ∘ rep ∘ tag) ⁻¹' {colour (rep d)} :=
    fun _ he ↦ congrArg (colour ∘ rep) (show tag _ = d from sub he)
  refine ⟨⟨_,same⟩,?_⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.2.1
  have hit : d ∈ Set.range tag := ⟨i,sub hi⟩
  have eq : tag (rep d) = d := by
    rw [show rep d = hit.choose from dite_eq_left hit]
    exact hit.choose_spec
  rcases rule (rep d) x hx (by rwa [eq]) with off | ⟨j,reading,c⟩
  · exact .inl off
  exact .inr ⟨j,reading,by rwa [← c]⟩

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # A minimal equation exposes its reading by physical pins -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

theorem exposeWord :
    ∀ {E M : Type} [Fintype E] [Fintype M] (Y : Space E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (j : M) (x : Bits E),
      Pair.Elementary (equations Y f) x → Reads Y f x j →
        (center Y (support x)).map f = center (Y.map f) {j} := by
  intro E M _ _ Y f j x hx read
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hy
    refine Wing.mem_center_iff.mpr ⟨⟨y,mem,rfl⟩,?_⟩
    rintro _ rfl
    rw [← read y mem]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : x i = 0
    · rw [h,zero_mul]
    rw [off i h,mul_zero]
  intro z hz
  obtain ⟨⟨y,hy,rfl⟩,zero⟩ := Wing.mem_center_iff.mp hz
  apply Words.lift hy
  intro w hw
  obtain ⟨mem,sub⟩ := Pair.mem_onSet.mp hw.1
  have same := bits_equal (Set.Subset.antisymm sub (hx.2.2 _ mem hw.2.1 sub))
  rw [same,read y hy]
  exact zero _ rfl

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Reading a witness after refining the block partition -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

theorem Listed.same [Fintype E] (h : Listed t s Y f) {i j : M}
    (agree : ∀ y ∈ Y, f y i = f y j) : i = j := by
  apply h.distinct i j _ agree
  by_contra ne
  obtain ⟨v,hv,hit⟩ := h.live i
  have eq := agree _ (h.blocks {s i} v hv)
  rw [h.blockMap {s i} v hv,Set.indicator_of_mem (show i ∈ s ⁻¹' {s i} from rfl),
    Set.indicator_of_notMem (show j ∉ s ⁻¹' {s i} from Ne.symm ne)] at eq
  exact hit eq

theorem splitFrame_of_parts (make : (
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Listed t s Y f → ∃ t' : E → C × Option M, Colour (split s) Y f t')) (image : (
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Listed t s Y f → Clique.Independent (Y.map f) (split s) ∧
        ∀ i, Shape (Y.map f) (split s ⁻¹' {i}))) (paste : (
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Colour s Y f t → Clique.Independent (Y.map f) s →
        Clique.Independent Y t ∧
        ∀ A : Set C, ∀ y ∈ Y, f ((t ⁻¹' A).indicator y) = (s ⁻¹' A).indicator (f y))) :
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Listed t s Y f → ∃ t' : E → C × Option M, Frame t' (split s) Y f := by
  intro E M C _ _ _ t s Y f h
  obtain ⟨t',col⟩ := make _ _ _ _ h
  obtain ⟨ind,shape⟩ := image _ _ _ _ h
  obtain ⟨blocks,act⟩ := paste _ _ _ _ col ind
  refine ⟨t',blocks,act,shape,h.live,fun _ _ _ ↦ h.same,?_⟩
  intro j
  obtain ⟨x,hx,_,read⟩ := h.witness j
  refine ⟨support x,?_,exposeWord _ _ _ _ hx read⟩
  rcases (col x hx).2 with off | ⟨i,other,sub⟩
  · obtain ⟨y,hy,ne⟩ := h.live j
    exact absurd ((read _ hy).symm.trans (off _ hy)) ne
  have eq : i = j := h.same fun y hy ↦ (other y hy).symm.trans (read y hy)
  exact eq ▸ sub

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Enforcing the triple equations on a closest regular comparison -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Relations Binary

theorem correctParity :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E C : Type} [Fintype E] (V : Space E) (r : C → Fin 3 → E) (J : Finset C),
      Even V r J → ∃ R : Space E, Regular R ∧ Even R r J ∧
        distance V R ≤ 4 * regularDistance V := by
  classical
  intro E C _ V r J ev
  let coord (e : E) : Bits E →ₗ[ZMod 2] ZMod 2 := LinearMap.proj e
  let test (i : C) := coord (r i 0) + coord (r i 1) + coord (r i 2)
  have tests : ∀ f ∈ test '' (J : Set C), SparseEquation 3 f ∧ V ≤ LinearMap.ker f := by
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨⟨Finset.univ.image (r i),?_,?_⟩,fun x hx ↦ LinearMap.mem_ker.mpr (ev i hi x hx)⟩
    · simpa using (Finset.card_image_le (s := Finset.univ) (f := r i))
    intro x zero
    have hz (j) : x (r i j) = 0 := zero _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    change parity (r i) x = 0
    simp [parity,hz]
  obtain ⟨R,reg,dist⟩ := exists_closest V
  obtain ⟨S,_,regular,_,ker,left,right⟩ := sparseRepair V R 3 _ reg tests
  refine ⟨pin R S,regular,?_,?_⟩
  · intro i hi x hx
    exact LinearMap.mem_ker.mp (ker (test i) ⟨i,hi,rfl⟩ hx)
  rw [← dist,distance_eq_max_deficit,distance_eq_max_deficit]
  omega

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Comparing flags and distance across disjoint triangle replacements -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Function Finset Relations
open GroupOptimization.DeltaModularIP.Shared.Flag
open scoped Classical

variable {C E : Type} {r : C → Fin 3 → E} {J : Finset C} {W : Space E}

theorem turn_empty (r : C → Fin 3 → E) : turn r ∅ = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [turn]

theorem turnFlags_of_star (star : (
    open Matrix Module Cap Saturation in
    open Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (e : Fin 3 → E),
      Injective e → shift e ∈ U → nonregularity (U.map (omitOne e)) ≤ nonregularity U)) :
    open Matrix Module Cap Saturation in
    open Block in
    ∀ {E C : Type} [Fintype E] (W : Space E) (r : C → Fin 3 → E) (J : Finset C),
      Apart r J → Free W r J → nonregularity (W.map (turn r J)) ≤ nonregularity W := by
  intro E C _ W r J apart free
  induction J using Finset.induction_on with
  | empty => rw [turn_empty,Submodule.map_id]
  | @insert i J hi ih =>
    have sub : J ⊆ insert i J := subset_insert _ _
    have prev := ih (apart.mono sub) (fun j hj ↦ free j (sub hj))
    have next : shift (r i) ∈ W.map (turn r J) :=
      ⟨_,free i (mem_insert_self i J),apart.turn_shift hi⟩
    rw [apart.turn_insert hi,Submodule.map_comp]
    exact (star _ _ (apart.1 i (mem_insert_self i J)) next).trans prev

/-- Expanding each triangle in reverse order preserves regularity because
an expansion leaves all remaining parity equations unchanged. -/
theorem Even.regular_comap [Fintype E] (even : Even W r J) (apart : Apart r J)
    (reg : Regular W) : Regular (W.comap (turn r J)) := by
  induction J using Finset.induction_on generalizing W with
  | empty =>
    rw [turn_empty]
    exact reg
  | @insert i J hi ih =>
    have sub : J ⊆ insert i J := subset_insert _ _
    have mem := mem_insert_self i J
    have next := triangleRegular W (r i) (apart.1 i mem) (even i mem) reg
    have ev : Even (W.comap (omitOne (r i))) r J := by
      intro j hj x hx
      have dis := apart.2 j (sub hj) i mem (fun eq ↦ hi (eq ▸ hj))
      have same (a) : omitOne (r i) x (r j a) = x (r j a) := by
        have out := Set.disjoint_left.mp dis (Set.mem_range_self a)
        rw [omitOne_apply,shift,Set.indicator_of_notMem out,mul_zero,add_zero]
      simpa only [parity,same] using even j (sub hj) (omitOne (r i) x) hx
    rw [apart.turn_insert hi]
    exact ih ev (apart.mono sub) next

theorem turnDistance :
    open Matrix Module Cap Saturation in
    open Block in
    ∀ {E C : Type} [Fintype E] (W : Space E) (r : C → Fin 3 → E) (J : Finset C),
      Apart r J → Free W r J → regularDistance W ≤ 4 * regularDistance (W.map (turn r J)) := by
  intro E C _ W r J apart free
  obtain ⟨R,reg,even,dist⟩ := correctParity _ r J (apart.turn_even W)
  have cost := Mark.distance_comap (turn r J) (W.map (turn r J)) R
  rw [free.comap_turn] at cost
  exact ((even.regular_comap apart reg).bound W).trans (cost.trans dist)

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Flag loss under disjoint star replacements -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Touch

theorem starFlags :
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (e : Fin 3 → E),
      Injective e → shift e ∈ U → nonregularity (U.map (omitOne e)) ≤ nonregularity U := by
  intro E _ U e inj free
  apply flagTransfer U _ (touch e) (Touch.mono e) (Touch.empty e) (full inj)
  intro A B sub reg
  rw [layer_eq inj free]
  exact layer_regular inj free A B sub reg

theorem turnFlags :
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E C : Type} [Fintype E] (W : Space E) (r : C → Fin 3 → E) (J : Finset C),
      Apart r J → Free W r J → nonregularity (W.map (turn r J)) ≤ nonregularity W := turnFlags_of_star starFlags

end GroupOptimization.DeltaModularIP.Shared.Device

end

/-! # Flags of injective coordinate readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Relations Replication Function Finset
open GroupOptimization.DeltaModularIP.Shared.Flag
open scoped Classical

variable {E M C : Type} {U : Space E} {r : C → Fin 3 → E} {J : Finset C}

namespace Reading

theorem pad (e : M ≃ E) (U : Space E) (A B : Set M) :
    padded (copies U e) A B = copies (padded U (e '' A) (e '' B)) e := by
  have eq (x : Bits E) : keep B (read (ZMod 2) e x) =
      read (ZMod 2) e (keep (e '' B) x) := by
    funext i
    change B.indicator (x ∘ e) i = (e '' B).indicator x (e i)
    by_cases hi : i ∈ B <;> simp [hi]
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨⟨x,hx,rfl⟩,off⟩ := Wing.mem_center_iff.mp hy
    refine ⟨_,⟨x,Wing.mem_center_iff.mpr ⟨hx,?_⟩,rfl⟩,(eq x).symm⟩
    rintro _ ⟨i,hi,rfl⟩
    exact off _ hi
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hx
  exact ⟨_,Wing.mem_center_iff.mpr ⟨⟨x,mem,rfl⟩,fun i hi ↦ off _ ⟨i,hi,rfl⟩⟩,eq x⟩

theorem relabel [Fintype E] [Fintype M] (U : Space E) (e : M ≃ E) :
    nonregularity (copies U e) ≤ nonregularity U := by
  apply flagTransfer U _ (fun A ↦ e '' A) (fun _ _ ↦ Set.image_mono)
    (Set.image_empty _) (Set.image_univ_of_surjective e.surjective)
  intro A B _ reg
  rw [pad]
  exact regular _ reg

theorem injective [Fintype E] [Fintype M] (U : Space E) {l : M → E} (inj : Injective l) :
    nonregularity (copies U l) ≤ nonregularity U := by
  let e := Equiv.ofInjective l inj
  have eq : copies (Binary.project U (Set.range l)) e = copies U l := by
    rw [copies,Binary.project,← Submodule.map_comp]
    rfl
  rw [← eq]
  exact (relabel _ e).trans ((Nat.le_add_right _ _).trans (concat _ _))

end Reading

theorem readMinor :
    open Matrix Module Cap Saturation in
    open Block in
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (P : Set E) (l : M → E),
      Injective l → Disjoint P (Set.range l) →
      nonregularity (Replication.copies (center U P) l) ≤ nonregularity U ∧
        regularDistance (Replication.copies (center U P) l) ≤ regularDistance U := by
  intro E M _ _ U P l inj dis
  refine ⟨?_,(regularDistance_copies_le l _).trans (Wing.center_distance U P)⟩
  let p : M → ↥(Pᶜ) := fun i ↦ ⟨l i,Set.disjoint_right.mp dis (Set.mem_range_self i)⟩
  have ip : Injective p := fun _ _ he ↦ inj (congrArg Subtype.val he)
  have eq : copies (Block.center U P) l = copies (sectionSpace U Pᶜ) p := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨_,mem_sectionSpace.mpr ⟨x,hx.1,?_,rfl⟩,rfl⟩
      rw [compl_compl]
      exact LinearMap.mem_ker.mp hx.2
    rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx,zero,rfl⟩ := mem_sectionSpace.mp hy
    rw [compl_compl] at zero
    exact ⟨x,⟨hx,LinearMap.mem_ker.mpr zero⟩,rfl⟩
  rw [eq]
  exact (Reading.injective _ ip).trans ((Nat.le_add_left _ _).trans (concat U P))

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Compressing the mark blocks does not increase nonregularity -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Relations Replication Function Finset
open GroupOptimization.DeltaModularIP.Shared.Flag
open scoped Classical

variable {E M C : Type} {U : Space E} {r : C → Fin 3 → E} {J : Finset C}

/-- Each freely chosen center bit disappears when we take the differences. -/
theorem Apart.free_comap (apart : Apart r J) (U : Space E) :
    Free (U.comap (turn r J)) r J := by
  intro i hi
  have dis : Apart r (insert i (J.erase i)) := by rwa [insert_erase hi]
  have zero : turn r J (shift (r i)) = 0 := by
    rw [← insert_erase hi,dis.turn_insert (notMem_erase i J),LinearMap.comp_apply,
      dis.turn_shift (notMem_erase i J)]
    change shift (r i) + parity (r i) (shift (r i)) • shift (r i) = 0
    rw [parity_shift (apart.1 i hi),one_smul]
    funext a
    exact CharTwo.add_self_eq_zero _
  exact Submodule.mem_comap.mpr (zero.symm ▸ U.zero_mem)

theorem Even.map_comap_turn (even : Even U r J) :
    (U.comap (turn r J)).map (turn r J) = U := by
  refine le_antisymm (Submodule.map_comap_le _ _) ?_
  intro x hx
  have eq : turn r J x = x := by
    change x + ∑ i ∈ J, parity (r i) x • shift (r i) = x
    rw [sum_eq_zero (fun i hi ↦ by rw [even i hi x hx,zero_smul]),add_zero]
  exact ⟨x,Submodule.mem_comap.mpr (eq.symm ▸ hx),eq⟩

theorem compressionFlags_of_extract (extract : (
    open Matrix Module Cap Saturation in
    open Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U →
      ∃ (I : Type) (_ : Fintype I) (r : I → Fin 3 → M) (P : Set E) (l : M → E),
        Apart r Finset.univ ∧ Even (U.map f) r Finset.univ ∧ Injective l ∧ Disjoint P (Set.range l) ∧
        Replication.copies (center U P) l = (U.map f).comap (turn r Finset.univ))) :
    open Matrix Module Cap Saturation in
    open Block in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ U, Realizes Y f U → nonregularity (U.map f) ≤ nonregularity U := by
  intro E M C _ _ _ t s Y f fr U hu
  obtain ⟨I,_,r,P,l,apart,even,inj,dis,eq⟩ := extract _ _ _ _ fr U hu
  have le := (readMinor U P l inj dis).1
  rw [eq] at le
  have bound := turnFlags _ r univ apart (apart.free_comap (U.map f))
  rw [even.map_comap_turn] at bound
  exact bound.trans le

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Tracking the two shores through a pinned coordinate reading -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Binary Block Relations Module Replication Function
open scoped Classical

variable {E I : Type}

theorem project_cost [Fintype I] (V : Space I) (T : Set I) :
    regularDistance V ≤ regularDistance (project V T) + Tᶜ.ncard := by
  refine (regularDistance_le_project_add_rank V T).trans (Nat.add_le_add_left ?_ _)
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  simpa only [finrank_pi] using (project (dual V) Tᶜ).finrank_le

namespace Tracking

def labels (S : Set E) (l : I → E) : ↥(l ⁻¹' S) → S := fun i ↦ ⟨l i.val,i.property⟩

variable (U : Space E) (P : Set E) (l : I → E) (S : Set E)

theorem lower :
    survive (sectionSpace U S) (Subtype.val ⁻¹' P) (labels S l) ≤
      sectionSpace (survive U P l) (l ⁻¹' S) := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hz
  obtain ⟨x,hx,zero,rfl⟩ := mem_sectionSpace.mp mem
  have pin : x ∈ center U P := by
    refine Wing.mem_center_iff.mpr ⟨hx,?_⟩
    intro e he
    by_cases hit : e ∈ S
    · exact off ⟨e,hit⟩ he
    exact congrFun zero ⟨e,hit⟩
  refine mem_sectionSpace.mpr ⟨_,⟨x,pin,rfl⟩,?_,rfl⟩
  exact funext fun i ↦ congrFun zero ⟨l i.val,i.property⟩

theorem upper :
    project (survive U P l) (l ⁻¹' S) ≤
      survive (project U S) (Subtype.val ⁻¹' P) (labels S l) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hx
  exact ⟨_,Wing.mem_center_iff.mpr ⟨mem_project.mpr ⟨x,mem,rfl⟩,
    fun e he ↦ off e.val he⟩,rfl⟩

theorem between [Fintype I] {A B C D : Space I} (ab : A ≤ B) (bc : B ≤ C) (cd : C ≤ D) :
    distance B C ≤ distance A D := by
  rw [distance_of_le bc,distance_of_le (ab.trans (bc.trans cd))]
  exact (Nat.sub_le_sub_right (Submodule.finrank_mono cd) _).trans
    (Nat.sub_le_sub_left (Submodule.finrank_mono ab) _)

end Tracking

open Tracking in
theorem track :
    open Finset Matrix Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (P : Set E) (l : I → E),
      Injective l → Disjoint P (Set.range l) → ∀ S : Set E,
      let V := survive U P l
      cutOrder V (l ⁻¹' S) ≤ cutOrder U S ∧
        regularDistance V ≤ regularDistance (project U S) + cutOrder U S + (l ⁻¹' S)ᶜ.ncard := by
  intro E I _ _ U P l inj dis S
  let T := l ⁻¹' S
  let V := survive U P l
  let Q : Set S := Subtype.val ⁻¹' P
  let a : T → S := labels S l
  have short : distance (survive (sectionSpace U S) Q a) (survive (project U S) Q a) ≤
      cutOrder U S := by
    rw [cutOrder_eq_distance]
    exact (distance_map_le (center (sectionSpace U S) Q) (center (project U S) Q)
      (Replication.read (ZMod 2) a)).trans (distance_inf_le _ _ _)
  have low := lower U P l S
  have high := upper U P l S
  have mid := sectionSpace_le_project V T
  constructor
  · rw [cutOrder_eq_distance]
    exact (between low mid high).trans short
  have ia : Injective a := fun _ _ he ↦ Subtype.ext (inj (congrArg Subtype.val he))
  have da : Disjoint Q (Set.range a) := by
    apply Set.disjoint_left.mpr
    rintro _ he ⟨i,rfl⟩
    exact Set.disjoint_left.mp dis he ⟨i.val,rfl⟩
  have cost := (readMinor (project U S) Q a ia da).2
  have close := (between (low.trans mid) high le_rfl).trans short
  refine (project_cost V T).trans (Nat.add_le_add_right ?_ _)
  rw [add_comm]
  exact (regularDistance_triangle _ _).trans (Nat.add_le_add close cost)

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Independent elementary equations give separate slots -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Relations Function Matrix Binary
open scoped Classical

theorem separateSlots :
    open Finset Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag Block in
    ∀ {E M I : Type} [Fintype E] [Fintype I] (Y : Space E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (B : Set E) (a : I → M)
      (tag : E → E) (x : I → Bits E) (h : I → E),
      Clique.Independent (equations Y f) tag → Injective h →
      (∀ i, Pair.Elementary (equations Y f) (x i) ∧ Reads Y f (x i) (a i) ∧
        support (x i) ⊆ B ∩ tag ⁻¹' {h i}) →
      Slots Y f B a LinearMap.id := by
  intro E M I _ _ Y f B a tag x h ind inj spec
  let D := ⋃ i, support (x i)
  have hit (i) : ∃ e, x i e ≠ 0 := Function.ne_iff.mp (spec i).1.2.1
  choose l live using hit
  have label (i) : tag (l i) = h i := ((spec i).2.2 (live i)).2
  have distinct : Injective l := by
    intro i j eq
    apply inj
    rw [← label,← label,eq]
  have unit (i) : x i ∘ l = Pi.single i 1 := by
    funext j
    change x i (l j) = _
    by_cases eq : j = i
    · subst j
      rw [Pi.single_eq_same]
      exact nz_one (live i)
    rw [Pi.single_eq_of_ne eq]
    by_contra nz
    exact eq (inj ((label j).symm.trans ((spec i).2.2 nz).2))
  have sub (i) : support (x i) ⊆ D := Set.subset_iUnion (fun j ↦ support (x j)) i
  refine ⟨D,Set.iUnion_subset (fun i ↦ ((spec i).2.2).trans Set.inter_subset_left),
    l,distinct,Set.range_subset_iff.mpr (fun i ↦ sub i (live i)),?_⟩
  intro y hy w
  constructor
  · intro tests
    funext i
    have eq := tests (x i) (spec i).1.1 (sub i)
    rw [unit,single_dotProduct,one_mul,(spec i).2.1 y hy] at eq
    exact eq.symm
  intro price z hz small
  let part (c : E) := (tag ⁻¹' {c}).indicator z
  have each (c : E) : part c ⬝ᵥ y = (part c ∘ l) ⬝ᵥ w := by
    by_cases zero : part c = 0
    · simp [zero,Function.comp_def]
    have coords {e : E} (he : e ∈ support (part c)) : e ∈ D ∧ tag e = c := by
      have hc : e ∈ tag ⁻¹' {c} := Set.support_indicator_subset he
      exact ⟨small (by simpa only [mem_support,part,Set.indicator_of_mem hc] using he),hc⟩
    obtain ⟨e,he⟩ := Function.ne_iff.mp zero
    obtain ⟨mem,eq⟩ := coords he
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp mem
    have lab : h i = c := (show tag e = h i from ((spec i).2.2 hi).2).symm.trans eq
    have inside : support (part c) ⊆ support (x i) := by
      intro d hd
      obtain ⟨mem',eq'⟩ := coords hd
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp mem'
      have same : j = i := inj ((show tag d = h j from ((spec j).2.2 hj).2).symm.trans
        (eq'.trans lab.symm))
      exact same ▸ hj
    have same := bits_equal (Set.Subset.antisymm inside
      ((spec i).1.2.2 _ (ind {c} _ hz) zero inside))
    rw [same,unit,single_dotProduct,one_mul,(spec i).2.1 y hy]
    exact (congrFun price i).symm
  have decomp : ∑ c, part c = z := Terminal.sum_pieces tag z
  have read : (∑ c, part c ∘ l) = z ∘ l := by
    funext i
    simp only [Finset.sum_apply,Function.comp_apply]
    simpa only [Finset.sum_apply] using congrFun decomp (l i)
  rw [← read,← decomp,sum_dotProduct,sum_dotProduct]
  exact Finset.sum_congr rfl (fun c _ ↦ each c)

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Solving the slot equations by extension in the private space -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Matrix Binary Function Relations Block
open scoped Classical

variable {E M I : Type} [Fintype E] {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {B : Set E} {a : I → M}

private theorem solve {y : Bits E} (hy : y ∈ Y) (v : Bits E) (D : Set E) :
    (∃ x ∈ Y, f x = f y ∧ Set.EqOn x v D) ↔
    ∀ z ∈ equations Y f, support z ⊆ D → z ⬝ᵥ y = z ⬝ᵥ v := by
  constructor
  · rintro ⟨x,hx,eq,same⟩ z hz sub
    have diff : y - x ∈ Y ⊓ LinearMap.ker f :=
      ⟨Y.sub_mem hy hx,LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
    have dot := mem_dual.mp hz _ diff
    rw [dotProduct_comm, dotProduct_sub,sub_eq_zero] at dot
    refine dot.trans (Finset.sum_congr rfl ?_)
    intro e _
    by_cases zero : z e = 0
    · rw [zero,zero_mul,zero_mul]
    rw [same (sub zero)]
  intro tests
  let W := (Y ⊓ LinearMap.ker f) ⊔ center (⊤ : Space E) D
  have diff : v - y ∈ W := by
    rw [← dual_dual W,mem_dual]
    intro z hz
    unfold W at hz
    rw [dual_sup] at hz
    have sub : support z ⊆ D := by
      intro e he
      by_contra out
      have one : Pi.single e (1 : ZMod 2) ∈ center (⊤ : Space E) D :=
        Wing.mem_center_iff.mpr ⟨Submodule.mem_top,fun i hi ↦
          Pi.single_eq_of_ne (fun eq : i = e ↦ out (eq ▸ hi)) _⟩
      have zero := mem_dual.mp hz.2 _ one
      rw [single_dotProduct,one_mul] at zero
      exact he zero
    rw [dotProduct_sub,tests z hz.1 sub,sub_self]
  obtain ⟨u,hu,w,hw,eq⟩ := Submodule.mem_sup.mp diff
  refine ⟨y+u,Y.add_mem hy hu.1,by rw [map_add,LinearMap.mem_ker.mp hu.2,add_zero],?_⟩
  intro e he
  have at_e := congrFun eq e
  rw [Pi.add_apply,(Wing.mem_center_iff.mp hw).2 e he,add_zero,Pi.sub_apply] at at_e
  rw [Pi.add_apply,at_e,add_sub_cancel]

theorem slots_iff [Fintype I] {op : Bits I →ₗ[ZMod 2] Bits I} (h : Slots Y f B a op) :
    ∃ P ⊆ B, ∃ l : I → E, Injective l ∧ Set.range l ⊆ B ∧ Disjoint P (Set.range l) ∧
      ∀ y ∈ Y, ∀ w, (∃ x ∈ center Y P, f x = f y ∧ x ∘ l = w) ↔ op w = f y ∘ a := by
  obtain ⟨D,sub,l,inj,inside,tests⟩ := h
  refine ⟨D \ Set.range l,Set.sdiff_subset.trans sub,l,inj,inside.trans sub,
    Set.disjoint_left.mpr (fun _ hx ↦ hx.2),?_⟩
  intro y hy w
  let v : Bits E := ∑ i, Pi.single (l i) (w i)
  have hit (i) : v (l i) = w i := by
    unfold v
    rw [Finset.sum_apply,Fintype.sum_eq_single i,Pi.single_eq_same]
    exact fun j ne ↦ Pi.single_eq_of_ne (fun eq ↦ ne (inj eq.symm)) _
  have zero (e) (out : e ∉ Set.range l) : v e = 0 := by
    unfold v
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ Pi.single_eq_of_ne (fun eq ↦ out ⟨i,eq.symm⟩) _
  have dot (z : Bits E) : z ⬝ᵥ v = (z ∘ l) ⬝ᵥ w := by
    simp only [v,dotProduct_sum,dotProduct_single]
    rfl
  rw [← tests y hy w]
  simp_rw [← dot]
  rw [← solve hy v D]
  constructor
  · rintro ⟨x,hx,eq,same⟩
    obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hx
    refine ⟨x,mem,eq,?_⟩
    intro e he
    by_cases h : e ∈ Set.range l
    · obtain ⟨i,rfl⟩ := h
      exact (congrFun same i).trans (hit i).symm
    exact (off e ⟨he,h⟩).trans (zero e h).symm
  rintro ⟨x,hx,eq,same⟩
  refine ⟨x,Wing.mem_center_iff.mpr ⟨hx,fun e he ↦ (same he.1).trans (zero e he.2)⟩,eq,?_⟩
  exact funext fun i ↦ (same (inside ⟨i,rfl⟩)).trans (hit i)

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Direct slots and star slots in a common format -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Device.Positions

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.DeltaModularIP.Shared.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}

variable [Fintype E] [Fintype M]

theorem direct (h : Slots Y f (t ⁻¹' {c}) (Subtype.val : ↥(s ⁻¹' {c}) → M) LinearMap.id) :
    ∃ P l a, Positions t s Y f c P l a := by
  obtain ⟨P,pin,l,inj,sub,away,read⟩ := slots_iff h
  refine ⟨P,l,none,pin,sub,away,inj,fun _ e ↦ by contradiction,?_⟩
  intro y hy w
  rw [read _ hy]
  exact ⟨fun eq j hj ↦ congrFun eq ⟨j,hj⟩,fun eq ↦ funext fun j ↦ eq j.property⟩

omit [Fintype M] in
theorem fromStar {a : Fin 3 → M} (inj : Injective a)
    (full : Set.range a = s ⁻¹' {c}) (ev : ∀ y ∈ Y, parity a (f y) = 0)
    (sub : B ⊆ t ⁻¹' {c}) (h : Slots Y f B a (omitOne id)) :
    ∃ P l a, Positions t s Y f c P l a := by
  obtain ⟨P,pin,l,sep,inB,away,read⟩ := slots_iff h
  let b : Fin 3 → ↥(s ⁻¹' {c}) := fun i ↦ ⟨a i,full ▸ Set.mem_range_self _⟩
  have bij : Bijective b := by
    refine ⟨fun i j eq ↦ inj (congrArg Subtype.val eq),?_⟩
    intro j
    have mem : j.val ∈ Set.range a := full.symm ▸ j.property
    obtain ⟨i,hi⟩ := mem
    exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective b bij
  have range : Set.range (l ∘ e.symm) ⊆ Set.range l := Set.range_comp_subset_range _ _
  refine ⟨P,l ∘ e.symm,some a,pin.trans sub,range.trans (inB.trans sub),away.mono_right range,
    sep.comp e.symm.injective,?_,?_⟩
  · rintro _ ⟨⟩
    exact ⟨inj,full,ev⟩
  intro y hy w
  have eval (i : Fin 3) : decode (some a) w (a i) = omitOne id (w ∘ a) i := by
    change omitOne a w (a i) = _
    rw [omitOne_apply,omitOne_apply,shift_on,show shift id i = 1 from shift_on id i]
    rfl
  have coord (x : Bits E) : x ∘ (l ∘ e.symm) = w ∘ Subtype.val ↔ x ∘ l = w ∘ a := by
    constructor
    · intro eq
      funext i
      have hi := congrFun eq (e i)
      simp only [Function.comp_apply,Equiv.symm_apply_apply] at hi
      exact hi
    intro eq
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact congrFun eq i
  simp only [coord,read _ hy]
  rw [← full]
  constructor
  · rintro eq _ ⟨i,rfl⟩
    exact (eval i).trans (congrFun eq i)
  exact fun eq ↦ funext fun i ↦ (eval i).symm.trans (eq (Set.mem_range_self i))

end GroupOptimization.DeltaModularIP.Shared.Device.Positions

end

/-! # Lifting the three pairs on a marked triangle -/

namespace GroupOptimization.DeltaModularIP.Shared.Device.StarSlots

open Function Relations Binary Block Matrix Module
open scoped Classical

def mask (i : Fin 3) : Bits (Fin 3) := fun j ↦ if i = j then 0 else 1

theorem mask_dot (w : Bits (Fin 3)) (i : Fin 3) :
    mask i ⬝ᵥ w = omitOne id w i := by
  rw [omitOne_apply,show shift id i = 1 from shift_on id i,mul_one,dotProduct,Fin.sum_univ_three]
  exact (by decide : ∀ (z : Bits (Fin 3)) (j : Fin 3),
    mask j 0 * z 0 + mask j 1 * z 1 + mask j 2 * z 2 = z j + parity id z) w i

theorem mask_ne (i : Fin 3) : mask i ≠ 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  intro h
  simpa [mask,hj.symm] using congrFun h j

theorem all_masks {V : Space (Fin 3)} {i j : Fin 3} (ne : i ≠ j)
    (mi : mask i ∈ V) (mj : mask j ∈ V) (k : Fin 3) : mask k ∈ V := by
  by_cases ik : i = k
  · exact ik ▸ mi
  by_cases jk : j = k
  · exact jk ▸ mj
  have eq : mask k = mask i + mask j := by
    funext l
    exact (by decide : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      mask k l = mask i l + mask j l) _ _ _ _ ne ik jk
  rw [eq]
  exact V.add_mem mi mj

variable {E M C : Type} {Y : Space E} {s : M → C} {t : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} {a : Fin 3 → M} {c : C}

theorem lift_pair (fr : Frame t s Y f) (ev : ∀ y ∈ Y, parity a (f y) = 0)
    (i : Fin 3) : ∃ y ∈ Y, f y ∘ a = mask i := by
  obtain ⟨x,hx,nz⟩ := fr.live (a i)
  have off : ∃ j, f x (a j) = 0 := by
    by_contra! all
    have ones (j) : f x (a j) = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ (all j)
    have h := ev _ hx
    rw [parity,ones,ones,ones] at h
    exact (by decide : (1:ZMod 2) + 1 + 1 ≠ 0) h
  obtain ⟨j,hj⟩ := off
  obtain ⟨z,hz,hit⟩ := fr.live (a j)
  let y := z - f z (a i) • x
  have hy : y ∈ Y := Y.sub_mem hz (Y.smul_mem _ hx)
  have zi : f y (a i) = 0 := by
    have one := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ nz
    simp [y,one]
  have zj : f y (a j) ≠ 0 := by simpa [y,hj] using hit
  refine ⟨y,hy,?_⟩
  funext l
  exact (by decide : ∀ (v : Bits (Fin 3)) (i j l : Fin 3),
    parity id v = 0 → v i = 0 → v j ≠ 0 → v l = mask i l)
      (f y ∘ a) i j l (ev _ hy) zi zj

variable [Fintype E] {B : Set E}

theorem localized (fr : Frame t s Y f) (fiber : Set.range a = s ⁻¹' {c})
    (sub : B ⊆ t ⁻¹' {c}) {x : Bits E} (hx : x ∈ center (equations Y f) Bᶜ)
    {y z : Bits E} (hy : y ∈ Y) (hz : z ∈ Y) (same : f y ∘ a = f z ∘ a) :
    x ⬝ᵥ y = x ⬝ᵥ z := by
  let D := t ⁻¹' {c}
  have ker : D.indicator (y-z) ∈ Y ⊓ LinearMap.ker f := by
    have h := Y.sub_mem hy hz
    refine ⟨fr.blocks _ _ h,LinearMap.mem_ker.mpr ?_⟩
    rw [show D = t ⁻¹' {c} from rfl,fr.blockMap _ _ h,← fiber,map_sub]
    funext j
    by_cases hj : j ∈ Set.range a
    · rw [Set.indicator_of_mem hj]
      obtain ⟨l,rfl⟩ := hj
      exact sub_eq_zero.mpr (congrFun same l)
    exact Set.indicator_of_notMem hj _
  have eq : x ⬝ᵥ D.indicator (y-z) = x ⬝ᵥ (y-z) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x i = 0
    · simp [h]
    rw [Set.indicator_of_mem (show i ∈ D from sub ((Pair.mem_onSet.mp hx).2 h))]
  have zero := mem_dual.mp hx.1 _ ker
  rw [dotProduct_comm,eq,dotProduct_sub,sub_eq_zero] at zero
  exact zero

end GroupOptimization.DeltaModularIP.Shared.Device.StarSlots

/-! # A linear test for the three pair differences -/

namespace GroupOptimization.DeltaModularIP.Shared.Device.StarSlots

open Function Relations Binary Block Matrix Module
open scoped Classical

variable {E M C : Type} [Fintype E] {Y : Space E} {s : M → C} {t : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} {a : Fin 3 → M} {c : C} {B : Set E}
    {z : Fin 3 → Bits E}

def tests (z : Fin 3 → Bits E) : Bits E →ₗ[ZMod 2] Bits (Fin 3) where
  toFun x i := x ⬝ᵥ z i
  map_add' x y := by funext i; exact add_dotProduct _ _ _
  map_smul' b x := by funext i; exact smul_dotProduct _ _ _

theorem test_mask (hz : ∀ i, z i ∈ Y) (out : ∀ i, f (z i) ∘ a = mask i)
    {i : Fin 3} {x : Bits E} (read : Reads Y f x (a i)) : tests z x = mask i := by
  funext j
  exact (read _ (hz j)).trans ((congrFun (out j) i).trans (by simp [mask,eq_comm]))

theorem evaluate (fr : Frame t s Y f) (fiber : Set.range a = s ⁻¹' {c})
    (sub : B ⊆ t ⁻¹' {c}) (hz : ∀ i, z i ∈ Y) (out : ∀ i, f (z i) ∘ a = mask i)
    {y : Bits E} (hy : y ∈ Y) {w : Bits (Fin 3)} (eq : omitOne id w = f y ∘ a)
    {x : Bits E} (hx : x ∈ center (equations Y f) Bᶜ) :
    x ⬝ᵥ y = tests z x ⬝ᵥ w := by
  let v := ∑ i, w i • z i
  have hv : v ∈ Y := Y.sum_mem fun i _ ↦ Y.smul_mem _ (hz i)
  have same : f y ∘ a = f v ∘ a := by
    rw [← eq]
    funext j
    rw [← mask_dot]
    simp only [Function.comp_apply,v,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,
      smul_eq_mul,dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have val : f (z i) (a j) = mask i j := congrFun (out i) j
    rw [val,mul_comm]
    simp [mask,eq_comm]
  rw [localized fr fiber sub hx hy hv same]
  unfold v
  rw [dotProduct_sum,dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_smul,smul_eq_mul,mul_comm]
  rfl

theorem rank_tests (fr : Frame t s Y f) (fiber : Set.range a = s ⁻¹' {c})
    (sub : B ⊆ t ⁻¹' {c}) (hz : ∀ i, z i ∈ Y) (out : ∀ i, f (z i) ∘ a = mask i) :
    finrank (ZMod 2) ((center (equations Y f) Bᶜ).map (tests z)) ≤ 2 := by
  let V := (center (equations Y f) Bᶜ).map (tests z)
  have supp : Pair.Supported V Set.univ := fun _ _ ↦ Set.subset_univ _
  apply (supp.finrank_even_le ?_).trans
  · simp
  rintro _ ⟨x,hx,rfl⟩
  have eq : omitOne id (1 : Bits (Fin 3)) = f 0 ∘ a := by
    funext i
    rw [omitOne_apply,show shift id i = 1 from shift_on id i,Function.comp_apply,map_zero]
    exact (by decide : (1 : ZMod 2) + (1+1+1)*1 = 0)
  have val := evaluate fr fiber sub hz out Y.zero_mem eq hx
  rw [dotProduct_zero] at val
  simpa only [dotProduct,Pi.one_apply,mul_one] using val.symm

end GroupOptimization.DeltaModularIP.Shared.Device.StarSlots

/-! # Three physical slots in a connected block -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Function Relations Binary Block Matrix Module StarSlots
open scoped Classical

theorem starSlots :
    open Finset Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ (c : C) (a : Fin 3 → M), Injective a → Set.range a = s ⁻¹' {c} →
      (∀ y ∈ Y, parity a (f y) = 0) →
      ∀ B ⊆ t ⁻¹' {c}, Clique.Component (equations Y f) B →
      ∀ i j, i ≠ j → (∃ x, Pair.Elementary (equations Y f) x ∧ Reads Y f x (a i) ∧
        support x ⊆ B) → (∃ x, Pair.Elementary (equations Y f) x ∧ Reads Y f x (a j) ∧
        support x ⊆ B) → Slots Y f B a (omitOne id) := by
  intro E M C _ _ _ t s Y f fr c a _ fiber ev B sub comp i j ne one two
  obtain ⟨u,eu,readU,su⟩ := one
  obtain ⟨v,ev',readV,sv⟩ := two
  choose z hz out using lift_pair fr ev
  let X := center (equations Y f) Bᶜ
  have hu : Pair.Elementary X u :=
    ⟨Pair.mem_onSet.mpr ⟨eu.1,su⟩,eu.2.1,fun x hx ↦ eu.2.2 x hx.1⟩
  have hv : v ∈ X := Pair.mem_onSet.mpr ⟨ev'.1,sv⟩
  have first := test_mask hz out readU
  have full (k : Fin 3) : mask k ∈ X.map (tests z) :=
    all_masks (V := X.map (tests z)) ne ⟨u,hu.1,first⟩ ⟨v,hv,test_mask hz out readV⟩ k
  obtain ⟨D,db,sec⟩ := Clique.findSection _ B comp (tests z)
    (rank_tests fr fiber sub hz out) u hu (first ▸ mask_ne i)
  have contact (k : Fin 3) : k ∈ Clique.contacts X (tests z) := by
    obtain ⟨l,lk⟩ := exists_ne k
    exact ⟨_,full l,by simp [mask,lk]⟩
  choose slot inside read using fun k ↦ sec.slot k (contact k)
  have pair (k) : ∃ x ∈ center X Dᶜ, tests z x = mask k := by
    have h := full k
    rw [← sec.equal] at h
    exact h
  have same (x) (hx : x ∈ center X Dᶜ) : x ∘ slot = tests z x :=
    funext fun k ↦ read k x hx
  refine ⟨D,db,slot,?_,Set.range_subset_iff.mpr inside,?_⟩
  · intro k l eq
    obtain ⟨x,hx,maskEq⟩ := pair k
    have vals := (same x hx).trans maskEq
    have h : mask k k = mask k l :=
      (congrFun vals k).symm.trans ((congrArg x eq).trans (congrFun vals l))
    by_contra diff
    simp [mask,diff] at h
  intro y hy w
  constructor
  · intro test
    have fixed : omitOne id (f y ∘ a) = f y ∘ a := by
      have zero : parity id (f y ∘ a) = 0 := ev _ hy
      funext k
      rw [omitOne_apply,zero,zero_mul,add_zero]
    funext k
    obtain ⟨x,hx,maskEq⟩ := pair k
    have value := evaluate fr fiber sub hz out hy fixed hx.1
    rw [test x hx.1.1 (Pair.mem_onSet.mp hx).2,same _ hx,maskEq,mask_dot,mask_dot,fixed] at value
    exact value
  intro eq x hx sx
  have mem : x ∈ X := Pair.mem_onSet.mpr ⟨hx,sx.trans db⟩
  rw [same x (Pair.mem_onSet.mpr ⟨mem,sx⟩)]
  exact evaluate fr fiber sub hz out hy eq mem

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Combining witnesses from separate blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Relations Binary Block Function Finset
open scoped Classical

variable {E M C : Type} {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

variable [Fintype C]

private theorem by_blocks (t : E → C) (x : C → Bits E) :
    (fun e ↦ x (t e) e) = ∑ i, (t ⁻¹' {i}).indicator (x i) := by
  funext e
  rw [Finset.sum_apply,sum_eq_single_of_mem (t e) (mem_univ _)]
  · exact (Set.indicator_of_mem (show e ∈ t ⁻¹' {t e} from rfl) _).symm
  intro i _ ne
  exact Set.indicator_of_notMem (show e ∉ t ⁻¹' {i} from Ne.symm ne) _

/-- Independent choices of a physical word at each block paste to a
single physical word, whose marks are pasted by the same choices. -/
theorem Frame.paste (h : Frame t s Y f) (x : C → Bits E) (hx : ∀ i, x i ∈ Y) :
    (fun e ↦ x (t e) e) ∈ Y ∧ f (fun e ↦ x (t e) e) = fun j ↦ f (x (s j)) j := by
  rw [by_blocks t x,map_sum,by_blocks s (fun i ↦ f (x i))]
  exact ⟨Submodule.sum_mem _ fun i _ ↦ h.blocks {i} _ (hx i),
    sum_congr rfl fun i _ ↦ h.blockMap {i} _ (hx i)⟩

/-- To lift a marked word past physical pins, solve one block at a time. -/
theorem Frame.glue (h : Frame t s Y f) {P : Set E} {z : Bits M}
    (localMatch : ∀ i, ∃ y ∈ Y, (∀ e ∈ P, t e = i → y e = 0) ∧
      Set.EqOn (f y) z (s ⁻¹' {i})) :
    z ∈ (center Y P).map f := by
  choose y mem zero eq using localMatch
  obtain ⟨hy,value⟩ := h.paste y mem
  exact ⟨_,Wing.mem_center_iff.mpr ⟨hy,fun e he ↦ zero _ _ he rfl⟩,
    value.trans (funext fun j ↦ eq (s j) (show j ∈ s ⁻¹' {s j} from rfl))⟩

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Scalar readings supported by a singleton or a triangle -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Relations Binary Block Function Finset
open scoped Classical

variable {E M C : Type} {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

namespace Pins

open Replication

/-- Restrict the scalar reading to a chosen list of mark coordinates.
Only the kernel condition on the list is needed. -/
theorem reading {n : ℕ} (e : Fin n → M) {S : Set M} (cover : S ⊆ Set.range e)
    {a : Bits E →ₗ[ZMod 2] ZMod 2}
    (kill : ∀ x ∈ Y, (∀ j ∈ S, f x j = 0) → a x = 0) :
    ∃ σ : Bits (Fin n), ∀ x ∈ Y, a x = (f x ∘ e) ⬝ᵥ σ := by
  apply Clique.Scalar.potential (f := (read (ZMod 2) e).comp f)
  intro x hx eq
  apply kill x hx
  intro j hj
  obtain ⟨i,rfl⟩ := cover hj
  exact congrFun eq i

theorem three (σ : Bits (Fin 3)) :
    (∀ v : Bits (Fin 3), v 0 + v 1 + v 2 = 0 → v ⬝ᵥ σ = 0) ∨
    ∃ j, ∀ v : Bits (Fin 3), v 0 + v 1 + v 2 = 0 → v ⬝ᵥ σ = v j := by
  simp only [dotProduct,Fin.sum_univ_three]
  revert σ
  decide

end Pins

theorem oneReading :
    open Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M : Type} [Fintype E] [Fintype M] (Y : Space E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (S : Set M) (a : Bits E →ₗ[ZMod 2] ZMod 2),
      Shape (Y.map f) S → (∀ x ∈ Y, (∀ j ∈ S, f x j = 0) → a x = 0) →
      (∀ x ∈ Y, a x = 0) ∨ ∃ j ∈ S, ∀ x ∈ Y, a x = f x j := by
  intro E M _ _ Y f S a shape kill
  rcases shape with small | ⟨e,_,rfl,even⟩
  · by_cases pos : S.Nonempty
    · obtain ⟨j,hj⟩ := pos
      let e : Fin 1 → M := fun _ ↦ j
      obtain ⟨σ,dot⟩ := Pins.reading e (fun i hi ↦ ⟨0,small hj hi⟩) kill
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (σ 0) with zero | one
      · exact .inl fun x hx ↦ by simp [dot x hx,dotProduct,zero]
      exact .inr ⟨j,hj,fun x hx ↦ by simp [dot x hx,dotProduct,one,e]⟩
    exact .inl fun x hx ↦ kill x hx fun j hj ↦ (pos ⟨j,hj⟩).elim
  obtain ⟨σ,dot⟩ := Pins.reading e Set.Subset.rfl kill
  rcases Pins.three σ with zero | ⟨j,eq⟩
  · exact .inl fun x hx ↦ (dot x hx).trans (zero _ (even _ ⟨x,hx,rfl⟩))
  exact .inr ⟨e j,⟨j,rfl⟩,fun x hx ↦ (dot x hx).trans (eq _ (even _ ⟨x,hx,rfl⟩))⟩

end GroupOptimization.DeltaModularIP.Shared.Device

/-! # Physical pins induce mark pins in a product of frames -/

namespace GroupOptimization.DeltaModularIP.Shared.Device

open Relations Binary Block Function Finset
open scoped Classical

variable {E M C : Type} {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

variable [Fintype E] [Fintype M]

/-- If a prescribed block agrees with every universally pinned mark, it is
attainable at the physical pins. Indeed, each linear test that vanishes on
all pinned lifts is either identically zero or one of these marks. -/
theorem Pins.matching {S : Set M} (shape : Shape (Y.map f) S) {P : Set E}
    {x : Bits E} (hx : x ∈ Y)
    (zero : ∀ j ∈ S, (∀ y ∈ center Y P, f y j = 0) → f x j = 0) :
    ∃ y ∈ center Y P, Set.EqOn (f y) (f x) S := by
  let r := (restrictCoords (ZMod 2) S).comp f
  have mem : r x ∈ (center Y P).map r := by
    rw [← dual_dual ((center Y P).map r),mem_dual]
    intro w hw
    let a := (dotProductBilin (ZMod 2) (ZMod 2) w).comp r
    have kill (y) (_ : y ∈ Y) (off : ∀ j ∈ S, f y j = 0) : a y = 0 := by
      have eq : r y = 0 := funext fun j ↦ off _ j.property
      change w ⬝ᵥ r y = 0
      rw [eq,dotProduct_zero]
    change a x = 0
    rcases oneReading _ _ _ _ shape kill with all | ⟨j,hj,eq⟩
    · exact all _ hx
    rw [eq x hx]
    apply zero j hj
    intro y hy
    rw [← eq y hy.1]
    change w ⬝ᵥ r y = 0
    rw [dotProduct_comm]
    exact mem_dual.mp hw _ ⟨y,hy,rfl⟩
  obtain ⟨y,hy,eq⟩ := mem
  exact ⟨y,hy,fun j hj ↦ congrFun eq ⟨j,hj⟩⟩

theorem pinMarks :
    open Matrix Module Cap Saturation in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
      (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Frame t s Y f → ∀ P, ∃ Q, (center Y P).map f = center (Y.map f) Q := by
  intro E M C _ _ _ t s Y f h P
  let Q := {j | ∀ y ∈ center Y P, f y j = 0}
  refine ⟨Q,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact Wing.mem_center_iff.mpr ⟨⟨x,hx.1,rfl⟩,fun _ hj ↦ hj x hx⟩
  intro z hz
  obtain ⟨⟨x,hx,rfl⟩,zero⟩ := Wing.mem_center_iff.mp hz
  apply h.glue
  intro i
  obtain ⟨y,hy,eq⟩ := Pins.matching (P := P) (h.shape i) hx (fun j _ hj ↦ zero j hj)
  exact ⟨y,hy.1,fun e he _ ↦ (Wing.mem_center_iff.mp hy).2 e he,eq⟩

end GroupOptimization.DeltaModularIP.Shared.Device
