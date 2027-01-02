import GroupOptimization.DeltaModularIP.Shared.Mates.Order

/-! # Matching discrepancies and orthogonal subspaces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairDual

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def delta (M : Matching n) (v : Bits (Label n)) : Bits (Label n) :=
  fun i ↦ v i + v (M.mate i)

end GroupOptimization.DeltaModularIP.Shared.PairDual

end

/-! # The two readings of each site and the complementary rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairDual

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def row (P : Road n S T) (i : Label n) : Bits (Fin n) := fun j ↦ reading P i.1 j i.2

def differences (P : Road n S T) (M : Matching n) :=
  Set.range (fun i ↦ row P i + row P (M.mate i))

def switchSide (i : Label n) : Label n := (i.1,!i.2)

def opposite (M : Matching n) : Matching n where
  mate i := switchSide (M.mate (switchSide i))
  twice := by
    have inv (u : Label n) : switchSide (switchSide u) = u := by simp [switchSide]
    intro i
    simp only [inv,M.twice (switchSide i)]
  diff := by
    have inv (u : Label n) : switchSide (switchSide u) = u := by simp [switchSide]
    intro i eq
    have e := congrArg switchSide eq
    rw [inv] at e
    exact M.diff _ e

def complementary (P : Road n S T) (i : Label n) : Bits (Fin (n+1)) :=
  fun j ↦ integrate (P.base i.1) j + if i.2 = false ∧ i.1 = j then 1 else 0

def against (P : Road n S T) (x : Bits (Fin (n+1))) : Bits (Label n) :=
  fun i ↦ complementary P i ⬝ᵥ x

end GroupOptimization.DeltaModularIP.Shared.PairDual

end

/-! # Matching bounds on admissible paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairDual

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def HasPairs (P : Road n S T) (k : ℕ) :=
  ∃ M : Matching n, (breaks M).ncard ≤ k ∧ (differences P M).ncard ≤ k

def Uniform : Prop :=
  ∀ h : ℕ, ∃ k : ℕ, ∀ {n : ℕ} (P : Road n (Fin h) (Fin h)), path P → admissible P →
    HasPairs P k

end GroupOptimization.DeltaModularIP.Shared.PairDual

end

/-! # Counting the discrepancies of a space and its orthogonal complement -/

namespace GroupOptimization.DeltaModularIP.Shared.PairDual

open Module Binary Relations Signal

theorem dualCount :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Border Timed Mates in
    ∀ {n : ℕ} (D : Bits (Label n) →ₗ[ZMod 2] Bits (Label n))
      (U : Space (Label n)), Binary.dual (LinearMap.ker D) = LinearMap.ker D →
      finrank (ZMod 2) U = n+1 →
      Nat.card ↥((Binary.dual U).map D) = Nat.card ↥(U.map D) := by
  intro n D U self dim
  have total : Fintype.card (Label n) = (n+1) * 2 := by
    simp only [Label, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have ker := finrank_add_finrank_dual (LinearMap.ker D)
  have sum := finrank_add_finrank_dual U
  have inter := finrank_dual_inf_dual U (LinearMap.ker D)
  rw [self] at ker inter
  have left := finrank_map_add_finrank_inf_ker (dual U) D
  have right := finrank_map_add_finrank_inf_ker U D
  rw [total] at ker sum inter
  have half : finrank (ZMod 2) (LinearMap.ker D) = n + 1 := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [Nat.mul_two]
    exact ker
  simp only [dim,half] at inter sum right
  have same : finrank (ZMod 2) ↥(dual U ⊓ LinearMap.ker D) =
      finrank (ZMod 2) ↥(U ⊓ LinearMap.ker D) := by
    rw [Nat.mul_two, add_assoc, add_comm _ (finrank _ ↥(U ⊓ LinearMap.ker D))] at inter
    exact Nat.add_right_cancel inter
  have dim' : finrank (ZMod 2) (dual U) = n+1 := by
    rw [Nat.mul_two] at sum
    exact Nat.add_left_cancel sum
  rw [same,dim'] at left
  have eq : finrank (ZMod 2) ((dual U).map D) = finrank (ZMod 2) (U.map D) :=
    Nat.add_right_cancel (left.trans right.symm)
  exact Nat.card_congr (LinearEquiv.ofFinrankEq _ _ eq).toEquiv

theorem defectsOf (sd : (
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Border Timed Mates in
    ∀ {n : ℕ} (M : Matching n),
      ∃ D : Bits (Label n) →ₗ[ZMod 2] Bits (Label n), (∀ v, D v = delta M v) ∧
      Binary.dual (LinearMap.ker D) = LinearMap.ker D)) (dc : (
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Border Timed Mates in
    ∀ {n : ℕ} (D : Bits (Label n) →ₗ[ZMod 2] Bits (Label n))
      (U : Space (Label n)), Binary.dual (LinearMap.ker D) = LinearMap.ker D →
      finrank (ZMod 2) U = n+1 →
      Nat.card ↥((Binary.dual U).map D) = Nat.card ↥(U.map D))) :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Border Timed Mates in
    ∀ {n : ℕ} (M : Matching n) (f g : Bits (Fin (n+1)) → Bits (Label n)),
      Injective f → (∀ x y, f (x+y) = f x + f y) → (∀ x y, f x ⬝ᵥ g y = 0) →
      (Set.range (delta M ∘ g)).ncard ≤ (Set.range (delta M ∘ f)).ncard := by
  intro n M f g inj add orth
  obtain ⟨D, eval, self⟩ := sd M
  have zero : f 0 = 0 := by
    have h := add 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let F : Bits (Fin (n+1)) →ₗ[ZMod 2] Bits (Label n) :=
    { toFun := f
      map_add' := add
      map_smul' := by
        intro r x
        rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) r with rfl | rfl <;> simp [zero] }
  let U := LinearMap.range F
  have dim : finrank (ZMod 2) U = n+1 := by
    rw [show U = LinearMap.range F from rfl, LinearMap.finrank_range_of_inj
      (show Function.Injective F from inj), finrank_pi, Fintype.card_fin]
  have sub : Set.range (delta M ∘ g) ⊆ (dual U).map D := by
    rintro _ ⟨y,rfl⟩
    refine ⟨g y, mem_dual.mpr ?_, eval (g y)⟩
    rintro _ ⟨x,rfl⟩
    exact orth x y
  have image : (U.map D : Set (Bits (Label n))) = Set.range (delta M ∘ f) := by
    ext v
    constructor
    · rintro ⟨_, ⟨x,rfl⟩, rfl⟩
      exact ⟨x, (eval (f x)).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨f x, ⟨x,rfl⟩, eval (f x)⟩
  have h := Set.ncard_le_ncard sub
  rw [← image, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h
  exact h.trans_eq (dc D U self dim)

end GroupOptimization.DeltaModularIP.Shared.PairDual

/-! # Complementary readings annihilate the endpoint space -/

namespace GroupOptimization.DeltaModularIP.Shared.PairDual

open Signal Relations Border Finset Matrix

variable {n : ℕ} {S T : Type} (P : Road n S T)

private def integrated : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod 2) :=
  Matrix.of fun i ↦ integrate (P.base i)

private theorem read_true (x : Bits (Fin (n+1))) (i : Fin (n+1)) :
    against P x (i,true) = (integrated P *ᵥ x) i := by
  simp [against,complementary,integrated,mulVec,dotProduct]

private theorem read_false (x : Bits (Fin (n+1))) (i : Fin (n+1)) :
    against P x (i,false) = (integrated P *ᵥ x) i + x i := by
  simp [against,complementary,integrated,mulVec,dotProduct,add_mul,sum_add_distrib,ite_mul]

private theorem integrate_first [Fintype T] (y : Bits (Fin (n+1))) :
    offset P y 0 = y ᵥ* integrated P := by
  funext i
  simp only [offset,integrate,evaluate,vecMul,dotProduct,
    integrated,of_apply,mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun r j ↦
    y r * (if (j : Fin n).val < i.val then P.base r j else 0))]
  apply sum_congr rfl
  intro j _
  by_cases h : j.val < i.val <;> simp [h]

theorem orthogonal :
    open Module Binary Function Cap Saturation in
    open scoped Classical in
    open Timed Mates in
    ∀ {n : ℕ} {S T : Type} [Fintype T] (P : Road n S T),
      Injective (against P) ∧ (∀ x y, against P (x+y) = against P x + against P y) ∧
        ∀ x y, against P x ⬝ᵥ ends P y 0 = 0 := by
  intro n S T _ P
  refine ⟨?_,?_,?_⟩
  · intro x y same
    funext i
    have h := congrFun same (i,true)
    have k := congrFun same (i,false)
    rw [read_true,read_true] at h
    rw [read_false,read_false,h] at k
    exact add_left_cancel k
  · intro x y
    funext i
    exact dotProduct_add _ _ _
  intro x y
  have local_sum (i : Fin (n+1)) :
      (∑ b, against P x (i,b) * ends P y 0 (i,b)) =
        y i * (integrated P *ᵥ x) i + (y ᵥ* integrated P) i * x i := by
    simp only [Fintype.sum_bool,read_true,read_false,ends,integrate_first,
      Bool.false_eq_true,↓reduceIte,add_zero]
    rw [mul_add,add_mul,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,
      mul_comm (x i),mul_comm _ (y i)]
  rw [dotProduct,Fintype.sum_prod_type]
  simp_rw [local_sum]
  rw [sum_add_distrib]
  change y ⬝ᵥ (integrated P *ᵥ x) + (y ᵥ* integrated P) ⬝ᵥ x = 0
  rw [← dotProduct_mulVec,CharTwo.add_self_eq_zero]

end GroupOptimization.DeltaModularIP.Shared.PairDual

namespace GroupOptimization.DeltaModularIP.Shared.PairDual

open Relations Signal Timed Function

theorem difference :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Border Mates in
    ∀ {n : ℕ} {S T : Type} (P : Road n S T), path P → ∀ i (j : Fin n),
      complementary P i j.castSucc + complementary P i j.succ = row P (switchSide i) j := by
  rintro n S T P hp ⟨i, b⟩ j
  unfold complementary
  rw [add_add_add_comm, (integrateStep _).2]
  cases b
  · have ne := (show j.castSucc < j.succ from Fin.castSucc_lt_succ).ne
    by_cases eq : i = j.castSucc
    · subst i
      simp [row, switchSide, reading, hp j.castSucc j, ne]
    · simp [row, switchSide, reading, hp i j, eq]
  · simp [row, switchSide, reading]

private def encode {n : ℕ} (v : Bits (Fin (n+1))) : Bits (Fin n) × ZMod 2 :=
  (fun j ↦ v j.castSucc + v j.succ, v 0)

private theorem encode_inj {n : ℕ} : Injective (encode (n := n)) := by
  intro v w eq
  funext i
  induction i using Fin.induction with
  | zero => exact congrArg Prod.snd eq
  | succ j ih =>
    have step : v j.castSucc + v j.succ = w j.castSucc + w j.succ :=
      congrFun (congrArg Prod.fst eq) j
    rw [ih] at step
    exact add_left_cancel step

theorem rows :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Border Mates in
    ∀ {n : ℕ} {S T : Type} (P : Road n S T) (M : Matching n), path P →
      (Set.range (fun i ↦ complementary P i + complementary P ((opposite M).mate i))).ncard ≤
        (differences P M).ncard * 2 := by
  intro n S T P M hp
  let X := Set.range (fun i ↦ complementary P i + complementary P ((opposite M).mate i))
  have into : Set.MapsTo encode X (differences P M ×ˢ (Set.univ : Set (ZMod 2))) := by
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨switchSide i, ?_⟩, Set.mem_univ _⟩
    funext j
    have rev : switchSide ((opposite M).mate i) = M.mate (switchSide i) := by
      simp [opposite, switchSide]
    simp only [encode, Pi.add_apply]
    rw [add_add_add_comm (complementary P i j.castSucc), difference P hp,
      difference P hp, rev]
  simpa only [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card] using
    Set.ncard_le_ncard_of_injOn encode into encode_inj.injOn

end GroupOptimization.DeltaModularIP.Shared.PairDual

namespace GroupOptimization.DeltaModularIP.Shared.PairDual

open Mates Signal Relations Binary
open scoped Classical

theorem selfDual :
    open Finset Matrix Module Function Cap Saturation in
    open Border Timed in
    ∀ {n : ℕ} (M : Matching n),
      ∃ D : Bits (Label n) →ₗ[ZMod 2] Bits (Label n), (∀ v, D v = delta M v) ∧
      Binary.dual (LinearMap.ker D) = LinearMap.ker D := by
  intro n M
  let D : Bits (Label n) →ₗ[ZMod 2] Bits (Label n) :=
    { toFun := delta M
      map_add' := by
        intro x y
        funext i
        exact add_add_add_comm _ _ _ _
      map_smul' := by
        intro r x
        funext i
        exact (smul_add r (x i) (x (M.mate i))).symm }
  refine ⟨D, fun _ ↦ rfl, ?_⟩
  have fixed (x) : x ∈ LinearMap.ker D ↔ ∀ i, x i = x (M.mate i) := by
    have bit : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
    rw [LinearMap.mem_ker, funext_iff]
    exact forall_congr' fun i ↦ bit _ _
  have adjoint (x y) : D x ⬝ᵥ y = x ⬝ᵥ D y := by
    let e : Equiv.Perm (Label n) := ⟨M.mate, M.mate, M.twice, M.twice⟩
    change (x + x ∘ M.mate) ⬝ᵥ y = x ⬝ᵥ (y + y ∘ M.mate)
    rw [add_dotProduct, dotProduct_add]
    apply congrArg (_ + ·)
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    change x (M.mate i) * y i = x (M.mate i) * y (M.mate (M.mate i))
    rw [M.twice]
  apply le_antisymm
  · intro x hx
    apply LinearMap.mem_ker.mpr
    apply dotProduct_eq_zero
    intro y
    have dy : D y ∈ LinearMap.ker D := by
      apply (fixed _).mpr
      intro i
      change y i + y (M.mate i) = y (M.mate i) + y (M.mate (M.mate i))
      rw [M.twice, add_comm]
    exact (adjoint x y).trans ((dotProduct_comm x _).trans (mem_dual.mp hx _ dy))
  · intro x hx
    apply mem_dual.mpr
    intro y hy
    let z : Bits (Label n) := fun i ↦ if primary M i then y i else 0
    have yz : D z = y := by
      funext i
      change z i + z (M.mate i) = y i
      by_cases h : primary M i <;> simp [z, (firstSide M).1 i, h, ← (fixed y).mp hy i]
    rw [← yz, adjoint, LinearMap.mem_ker.mp hx, dotProduct_zero]

end GroupOptimization.DeltaModularIP.Shared.PairDual

/-! # Counting the two-sided error patterns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairDual

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem oppositeBreaks :
    ∀ {n : ℕ} (M : Matching n), (breaks (opposite M)).ncard = (breaks M).ncard := by
  intro n M
  let f (e : Fin n × Bool) := (e.1,!e.2)
  have invol : Involutive f := by intro i; simp [f]
  have same (i : Fin n × Bool) : i ∈ breaks (opposite M) ↔ f i ∈ breaks M := by
    simp [breaks,adjacent,opposite,switchSide,f]
  apply le_antisymm
  · exact Set.ncard_le_ncard_of_injOn f (fun i ↦ (same i).mp) invol.injective.injOn
  apply Set.ncard_le_ncard_of_injOn f _ invol.injective.injOn
  intro i hi
  exact (same _).mpr (by rw [invol]; exact hi)

theorem dotCount :
    ∀ {I J : Type} [Fintype I] [Fintype J] (A : I → Bits J),
      (Set.range (fun x i ↦ A i ⬝ᵥ x)).ncard ≤ 2 ^ (Set.range A).ncard := by
  intro I J _ _ A
  let F : Bits (Set.range A) → Bits I := fun x i ↦ x ⟨A i,i,rfl⟩
  have sub : Set.range (fun x i ↦ A i ⬝ᵥ x) ⊆ Set.range F := by
    rintro _ ⟨x,rfl⟩
    exact ⟨fun v ↦ v.val ⬝ᵥ x,rfl⟩
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  have bd : Nat.card ↥(Set.range F) ≤ Nat.card (Bits (Set.range A)) :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization F) Set.rangeFactorization_surjective
  simpa [Nat.card_eq_fintype_card,Bits,Fintype.card_fun,ZMod.card] using bd

end GroupOptimization.DeltaModularIP.Shared.PairDual

end

/-! # Few reading differences give few terminal discrepancies -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairDual

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem dualDefects :
    ∀ {n : ℕ} (M : Matching n) (f g : Bits (Fin (n+1)) → Bits (Label n)),
      Injective f → (∀ x y, f (x+y) = f x + f y) → (∀ x y, f x ⬝ᵥ g y = 0) →
      (Set.range (delta M ∘ g)).ncard ≤ (Set.range (delta M ∘ f)).ncard := defectsOf selfDual dualCount

theorem discrepancyBound :
    ∀ {n : ℕ} {S T : Type} [Fintype T] (P : Road n S T) (M : Matching n),
      path P → (discrepancies P (opposite M)).ncard ≤ 2 ^ ((differences P M).ncard * 2) := by
  intro n S T _ P M pathP
  obtain ⟨inj,add,perp⟩ := orthogonal P
  have le := dualDefects (opposite M) (against P) (fun y ↦ ends P y 0) inj add perp
  let A := fun i ↦ complementary P i + complementary P ((opposite M).mate i)
  have eq : delta (opposite M) ∘ against P = fun x i ↦ A i ⬝ᵥ x := by
    funext x i
    dsimp only [A]
    rw [add_dotProduct]
    rfl
  rw [eq] at le
  exact (le.trans (dotCount A)).trans (Nat.pow_le_pow_right (by decide) (rows P M pathP))

end GroupOptimization.DeltaModularIP.Shared.PairDual

end

/-! # Padding an admissible path to standard border types -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairDual

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem padData :
    ∀ {n h : ℕ} {S T : Type} [Fintype S] [Fintype T] (P : Road n S T),
      Fintype.card S ≤ h → Fintype.card T ≤ h → path P → admissible P →
      ∃ Q : Road n (Fin h) (Fin h), path Q ∧ admissible Q := by
  intro n h S T _ _ P hs ht incidence good
  obtain ⟨u⟩ : Nonempty (S ↪ Fin h) :=
    Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hs)
  obtain ⟨v⟩ : Nonempty (T ↪ Fin h) :=
    Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using ht)
  let Q : Road n (Fin h) (Fin h) :=
    ⟨P.base, P.jump, fun i ↦ Function.extend u (P.out i) 0, fun j ↦ Function.extend v (P.feed j) 0⟩
  refine ⟨Q,incidence,?_⟩
  intro I J _ _ p q x y
  exact preserve (table P p q x y) (table Q p q x y) u v (good p q x y) rfl
    (fun i ↦ u.injective.extend_apply (P.out (p i)) 0)
    (fun j ↦ v.injective.extend_apply (P.feed (q j)) 0)

end GroupOptimization.DeltaModularIP.Shared.PairDual

end

/-! # Bounded length in the matching outcome -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairDual

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem matched :
    ∀ h k : ℕ, ∃ r : ℕ, ∀ {n : ℕ} (P : Road n (Fin h) (Fin h)), path P → admissible P →
      HasPairs P k → n ≤ r := by
  intro h k
  obtain ⟨r,small⟩ := endpointBound (S := Fin h) (T := Fin h) (max k (2 ^ (k * 2)))
  refine ⟨r,?_⟩
  rintro n P pathP good ⟨M,few,size⟩
  apply small P (opposite M) pathP good
  · rw [oppositeBreaks]
    exact few.trans (le_max_left _ _)
  exact (discrepancyBound P M pathP).trans ((Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right 2 size)).trans (le_max_right _ _))

theorem fromPairs :
    Uniform → PathBound := by
  intro uniform h
  obtain ⟨k,pairs⟩ := uniform h
  obtain ⟨r,small⟩ := matched h k
  refine ⟨r,?_⟩
  intro n S T _ _ P hs ht pathP good
  obtain ⟨Q,inc,ad⟩ := padData P hs ht pathP good
  exact small Q inc ad (pairs Q inc ad)

end GroupOptimization.DeltaModularIP.Shared.PairDual

end
