import GroupOptimization.DeltaModularIP.Shared.Anchors.Checks

/-! # A calculus for moving and testing site values -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wiring

open Finset Function
open scoped Classical

open Relations Anchors Signal

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

abbrev State (n : ℕ) := Bits (Fin n)
abbrev Test (n : ℕ) := State n → State n → Prop

structure Kit (n : ℕ) where
  moves : Test n → Prop
  allows : Test n → Prop
  same : moves (fun a b ↦ b = a)
  weak : ∀ {f g}, moves f → (∀ a b, f a b → g a b) → moves g
  chain : ∀ {f g}, moves f → moves g → moves (fun a b ↦ ∃ c, f a c ∧ g c b)
  copy : ∀ i j : Fin n, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
    moves (fun a b ↦ b = a ∘ overwrite i j)
  direct : ∀ D : Set (Fin n), D.ncard < n → allows (fun a b ↦ ∀ i ∈ D, a i = b i)
  mirror : ∀ {q}, allows q → allows (fun a b ↦ q b a)
  pull : ∀ {f q r}, moves f → allows q →
    (∀ a b c, f a b → (q b c ↔ r a c)) → allows r
  guard : ∀ {q}, allows q → ∀ i j : Fin n, i.val+1 = j.val →
    allows (fun a b ↦ a i = a j ∧ q a b)

def sends (U : Kit n) (p q : I → Fin n) :=
  U.moves (fun a b ↦ ∀ i, b (q i) = a (p i))

def arbitrary (U : Kit n) (k : ℕ) :=
  ∀ {I : Type} [Fintype I], Fintype.card I ≤ k → ∀ p q : I → Fin n,
    Injective p → Injective q → sends U p q

def swaps (U : Kit n) (k : ℕ) :=
  ∀ (m : ℕ), m ≤ k → ∀ i j : Fin m, i.val + 1 = j.val →
    ∃ p : Fin m → Fin n, StrictMono p ∧ sends U p (p ∘ Equiv.swap i j)

end GroupOptimization.DeltaModularIP.Shared.Wiring

end

/-! # Testing equalities on a bounded set of sites -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wiring

open Finset Function
open scoped Classical

open Relations Anchors Signal

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def reflThrough (p q : I → Fin n) : Test n := fun a b ↦ ∀ i, a (p i) = b (q i)

def readsOnly (S : Set (Fin n)) (q : Test n) :=
  ∀ a b c, (∀ i ∈ S, a i = b i) → (q a c ↔ q b c)

end GroupOptimization.DeltaModularIP.Shared.Wiring

end

/-! # Combining a consecutive pair of endpoints on one shore -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wiring

open Finset Function
open scoped Classical

open Relations Anchors Signal

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def together (a b : State (n+1)) : Bits (Label n) :=
  fun i ↦ if i.2 then b i.1 else a i.1

def realizesPanel (U : Kit (n+1)) (D : Anchors.Panel n) :=
  U.allows (fun a b ↦ agrees D (together a b))

def gap (D : Anchors.Panel n) (t : Bool) (i j : Fin (n+1)) :=
  i < j ∧ (i,t) ∈ D.bulk ∧ (j,t) ∈ D.bulk ∧ (j,t) ∉ D.pins ∧
    ∀ l, i < l → l < j → (l,t) ∉ D.bulk ∪ D.pins

def omitEnd (D : Anchors.Panel n) (l : Label n) : Anchors.Panel n :=
  { D with bulk := D.bulk \ {l} }

end GroupOptimization.DeltaModularIP.Shared.Wiring

end

/-! # Finding consecutive bulk labels with no intervening pin -/

namespace GroupOptimization.DeltaModularIP.Shared.Wiring

open Signal

private def pinsThrough {n : ℕ} (D : Anchors.Panel n) (t : Bool) (i : Fin (n+1)) :=
  {e ∈ D.pins | e.2 = t ∧ e.1 ≤ i}

private theorem gapOfEqual {n : ℕ} (D : Anchors.Panel n) (t : Bool) (i j : Fin (n+1))
    (hi : (i,t) ∈ D.bulk) (hj : (j,t) ∈ D.bulk) (lt : i < j)
    (eq : (pinsThrough D t i).ncard = (pinsThrough D t j).ncard) :
    ∃ a, gap D t a j := by
  have clear (l : Fin (n+1)) (low : i < l) (high : l ≤ j) : (l,t) ∉ D.pins := by
    intro pin
    have strict : pinsThrough D t i ⊂ pinsThrough D t j := by
      refine ⟨fun _ e ↦ ⟨e.1, e.2.1, e.2.2.trans lt.le⟩, ?_⟩
      intro sub
      exact low.not_ge (sub (show (l,t) ∈ pinsThrough D t j from ⟨pin, rfl, high⟩)).2.2
    exact (Set.ncard_lt_ncard strict (Set.toFinite _)).ne eq
  let S := {a : Fin (n+1) | a < j ∧ (a,t) ∈ D.bulk}
  obtain ⟨a, ha, best⟩ := Set.exists_max_image S id S.toFinite ⟨i, lt, hi⟩
  have le : i ≤ a := best i ⟨lt, hi⟩
  refine ⟨a, ha.1, ha.2, hj, clear j lt le_rfl, ?_⟩
  intro l al lj hl
  rcases hl with bulk | pin
  · exact al.not_ge (best l ⟨lj, bulk⟩)
  · exact clear l (le.trans_lt al) lj.le pin

theorem findGap :
    open Finset Function in
    open scoped Classical in
    open Relations Anchors in
    ∀ {n : ℕ} (D : Anchors.Panel n), 2*(D.pins.ncard+1) < D.bulk.ncard →
      ∃ t i j, gap D t i j := by
  intro n D many
  let color : Label n → Bool × Fin (D.pins.ncard+1) := fun e ↦
    (e.2, ⟨(pinsThrough D e.2 e.1).ncard,
      Nat.lt_succ_of_le (Set.ncard_le_ncard (fun _ h ↦ h.1))⟩)
  by_contra none
  have inj : Set.InjOn color D.bulk := by
    rintro ⟨i,t⟩ hi ⟨j,u⟩ hj eq
    have side : t = u := congrArg Prod.fst eq
    subst u
    have card : (pinsThrough D t i).ncard = (pinsThrough D t j).ncard :=
      congrArg (fun c ↦ c.2.val) eq
    rcases lt_trichotomy i j with lt | same | gt
    · obtain ⟨a, gap⟩ := gapOfEqual D t i j hi hj lt card
      exact (none ⟨t, a, j, gap⟩).elim
    · rw [same]
    · obtain ⟨a, gap⟩ := gapOfEqual D t j i hj hi gt card.symm
      exact (none ⟨t, a, i, gap⟩).elim
  apply many.not_ge
  have bound := Set.ncard_le_ncard_of_injOn color (fun _ _ ↦ Set.mem_univ _) inj
  simpa using bound

end GroupOptimization.DeltaModularIP.Shared.Wiring

/-! # Implementing small panels by matching their common equality classes -/

namespace GroupOptimization.DeltaModularIP.Shared.Wiring

open Function Relations Anchors Signal
open scoped Classical

private theorem signatureTest (matchAll : (
    open Finset in
    ∀ {n k : ℕ} (U : Kit n), k < n → arbitrary U k →
      ∀ {I : Type} [Fintype I] (p q : I → Fin n), Fintype.card I ≤ k →
        Injective p → Injective q → U.allows (reflThrough p q))) (checks : (
    open Finset in
    ∀ {n k : ℕ} (U : Kit n), k < n → arbitrary U k →
      ∀ (S : Set (Fin n)) (q : Test n), S.ncard ≤ k → readsOnly S q → U.allows q →
      ∀ D : Set (Fin n × Fin n), D ⊆ S ×ˢ S →
        U.allows (fun a b ↦ (∀ t ∈ D, a t.1 = a t.2) ∧ q a b)))
    {n k : ℕ} (U : Kit (n+1)) (room : k < n+1) (route : arbitrary U k)
    (S : Set (Fin (n+1))) (size : S.ncard ≤ k) {C : Type} [Finite C]
    (sig : Label n → C) :
    U.allows (fun a b ↦ ∀ i : Label n, i.1 ∈ S → ∀ j : Label n, j.1 ∈ S →
      sig i = sig j → together a b i = together a b j) := by
  let l := fun i ↦ sig (i,false)
  let r := fun i ↦ sig (i,true)
  let I := (l '' S) ∩ (r '' S)
  let _ := Fintype.ofFinite I
  have small : Fintype.card I ≤ k := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (show I ⊆ l '' S from Set.inter_subset_left)).trans
      (le_trans Set.ncard_image_le size)
  choose p hp ep using (fun t : I ↦ show ∃ i ∈ S, l i = t.val from t.property.1)
  choose q hq eq using (fun t : I ↦ show ∃ i ∈ S, r i = t.val from t.property.2)
  have ip : Injective p := fun i j h ↦ Subtype.ext ((ep i).symm.trans ((congrArg l h).trans (ep j)))
  have iq : Injective q := fun i j h ↦ Subtype.ext ((eq i).symm.trans ((congrArg r h).trans (eq j)))
  let pairs (v : Fin (n+1) → C) := {t : Fin (n+1) × Fin (n+1) |
    t.1 ∈ S ∧ t.2 ∈ S ∧ v t.1 = v t.2}
  have sub (v) : pairs v ⊆ S ×ˢ S := fun _ h ↦ ⟨h.1,h.2.1⟩
  have sr : readsOnly S (reflThrough p q) := by
    intro a b c same
    exact forall_congr' fun i ↦ by rw [same _ (hp i)]
  have left := checks U room route S _ size sr (matchAll U room route p q small ip iq)
    (pairs l) (sub l)
  have right := checks U room route S _ size (by
    intro a b c same
    apply and_congr Iff.rfl
    exact forall_congr' fun i ↦ by rw [same _ (hq i)])
    (U.mirror left) (pairs r) (sub r)
  apply U.pull U.same (U.mirror right)
  intro a a' b same
  subst a'
  constructor
  · rintro ⟨hr,hl,matched⟩
    have cross (i j) (hi : i ∈ S) (hj : j ∈ S) (h : l i = r j) : a i = b j := by
      let t : I := ⟨l i,⟨i,hi,rfl⟩,⟨j,hj,h.symm⟩⟩
      have first : a i = a (p t) := hl (i,p t) ⟨hi,hp t,(ep t).symm⟩
      have last : b (q t) = b j := hr (q t,j) ⟨hq t,hj,(eq t).trans h⟩
      exact first.trans ((matched t).trans last)
    rintro ⟨i,x⟩ hi ⟨j,y⟩ hj h
    cases x <;> cases y
    · exact hl (i,j) ⟨hi,hj,h⟩
    · exact cross i j hi hj h
    · exact (cross j i hj hi h.symm).symm
    · exact hr (i,j) ⟨hi,hj,h⟩
  · intro h
    refine ⟨fun t ht ↦ h (t.1,true) ht.1 (t.2,true) ht.2.1 ht.2.2,
      fun t ht ↦ h (t.1,false) ht.1 (t.2,false) ht.2.1 ht.2.2, ?_⟩
    exact fun t ↦ h (p t,false) (hp t) (q t,true) (hq t) ((ep t).trans (eq t).symm)

theorem smallPanelOf (matchAll : (
    open Finset in
    ∀ {n k : ℕ} (U : Kit n), k < n → arbitrary U k →
      ∀ {I : Type} [Fintype I] (p q : I → Fin n), Fintype.card I ≤ k →
        Injective p → Injective q → U.allows (reflThrough p q))) (checks : (
    open Finset in
    ∀ {n k : ℕ} (U : Kit n), k < n → arbitrary U k →
      ∀ (S : Set (Fin n)) (q : Test n), S.ncard ≤ k → readsOnly S q → U.allows q →
      ∀ D : Set (Fin n × Fin n), D ⊆ S ×ˢ S →
        U.allows (fun a b ↦ (∀ t ∈ D, a t.1 = a t.2) ∧ q a b))) :
    open Finset in
    ∀ {n k : ℕ} (U : Kit (n+1)), k < n+1 → arbitrary U k →
      ∀ (D : Anchors.Panel n), (D.bulk ∪ D.pins).ncard ≤ k → realizesPanel U D := by
  intro n k U room route D size
  let S := Prod.fst '' (D.bulk ∪ D.pins)
  let sig (i : Label n) := fun v : {v // agrees D v} ↦ v.val i
  have allow := signatureTest matchAll checks U room route S (le_trans Set.ncard_image_le size) sig
  apply U.pull U.same allow
  intro a a' b same
  subst a'
  constructor
  · intro h
    constructor
    · intro i hi j hj
      apply h i ⟨i,.inl hi,rfl⟩ j ⟨j,.inl hj,rfl⟩
      exact funext fun v ↦ v.property.1 i hi j hj
    · intro i j tie
      obtain ⟨hi,hj⟩ := D.uses _ _ tie
      apply h i ⟨i,.inr hi,rfl⟩ j ⟨j,.inr hj,rfl⟩
      exact funext fun v ↦ v.property.2 i j tie
  · intro h i _ j _ eq
    exact congrFun eq ⟨together a b,h⟩

end GroupOptimization.DeltaModularIP.Shared.Wiring

/-! # Routing arbitrary injections by consecutive interchanges -/

namespace GroupOptimization.DeltaModularIP.Shared.Wiring

open Function Finset
open scoped Classical

variable {n k m : ℕ} {U : Kit n} {I : Type}

private theorem via {p q r : I → Fin n} (a : sends U p q) (b : sends U q r) :
    sends U p r := by
  apply U.weak (U.chain a b)
  rintro _ _ ⟨_, h, g⟩ i
  exact (g i).trans (h i)

private theorem reindex {p q : I → Fin n} (h : sends U p q) {J : Type} (f : J → I) :
    sends U (p ∘ f) (q ∘ f) :=
  U.weak h (fun _ _ eq j ↦ eq (f j))

private theorem compose {p : Fin m → Fin n} {σ τ : Equiv.Perm (Fin m)}
    (a : sends U p (p ∘ σ)) (b : sends U p (p ∘ τ)) :
    sends U p (p ∘ (τ * σ : Equiv.Perm (Fin m))) :=
  via a (reindex b σ)

private theorem conjugate (i j l : Fin m) (ij : i < j) (jl : j < l) :
    Equiv.swap i l = Equiv.swap i j * (Equiv.swap j l * Equiv.swap i j) := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem interchange (relocate : (
    open Relations Anchors Signal in
    ∀ {n : ℕ} (U : Kit n) {m : ℕ} (p q : Fin m → Fin n), StrictMono p → StrictMono q →
      sends U p q)) (allowed : swaps U k)
    (size : m ≤ k) (p : Fin m → Fin n) (hp : StrictMono p)
    (i j : Fin m) (lt : i < j) : sends U p (p ∘ Equiv.swap i j) := by
  have next (u v : Fin m) (adj : u.val + 1 = v.val) :
      sends U p (p ∘ Equiv.swap u v) := by
    obtain ⟨q, hq, swap⟩ := allowed m size u v adj
    exact via (via (relocate U p q hp hq) swap)
      (reindex (relocate U q p hq hp) (Equiv.swap u v))
  by_cases adj : i.val + 1 = j.val
  · exact next i j adj
  let l : Fin m := ⟨i.val+1, by omega⟩
  have il : i < l := by simp [l, Fin.lt_def]
  have lj : l < j := by simp only [l, Fin.lt_def]; omega
  have first := next i l rfl
  have rest := interchange relocate allowed size p hp l j lj
  rw [conjugate i l j il lj]
  exact compose (compose first rest) first
termination_by j.val - i.val
decreasing_by omega

private theorem sortInjection [Fintype I] (p : I → Fin n) (inj : Injective p) :
    ∃ (q : Fin (Fintype.card I) → Fin n) (e : I ≃ Fin (Fintype.card I)),
      StrictMono q ∧ p = q ∘ e := by
  let s := univ.image p
  have size : s.card = Fintype.card I := (card_image_of_injective _ inj).trans card_univ
  let q := s.orderEmbOfFin size
  have range (i : I) : ∃ j, q j = p i := by
    change p i ∈ Set.range (s.orderEmbOfFin size)
    rw [range_orderEmbOfFin]
    exact mem_image_of_mem _ (mem_univ i)
  choose f hf using range
  have fi : Injective f := fun i j eq ↦ inj ((hf i).symm.trans ((congrArg q eq).trans (hf j)))
  have bij : Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨fi, by simp⟩
  exact ⟨q, Equiv.ofBijective f bij, q.strictMono, funext fun i ↦ (hf i).symm⟩

theorem permuteOf (relocate : (
    open Relations Anchors Signal in
    ∀ {n : ℕ} (U : Kit n) {m : ℕ} (p q : Fin m → Fin n), StrictMono p → StrictMono q →
      sends U p q)) :
    open Relations Anchors Signal in
    ∀ {n k : ℕ} (U : Kit n), swaps U k → arbitrary U k := by
  intro n k U allowed I _ size p q ip iq
  obtain ⟨a, e, ha, rfl⟩ := sortInjection p ip
  obtain ⟨b, f, hb, rfl⟩ := sortInjection q iq
  have perm (σ : Equiv.Perm (Fin (Fintype.card I))) : sends U b (b ∘ σ) := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact relocate U b b hb hb
    | swap_mul σ i j ne ih =>
      apply compose ih
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact interchange relocate allowed size b hb i j lt
      · rw [Equiv.swap_comm]
        exact interchange relocate allowed size b hb j i gt
  have result := reindex (via (relocate U a b ha hb) (perm (e.symm.trans f))) e
  have eq : (b ∘ (e.symm.trans f)) ∘ e = b ∘ f := by funext i; simp
  rwa [eq] at result

end GroupOptimization.DeltaModularIP.Shared.Wiring

/-! # Packing an ordered list into the first slots and unpacking it -/

namespace GroupOptimization.DeltaModularIP.Shared.Wiring

variable {n m : ℕ} {U : Kit n}

private theorem chain {p q r : Fin m → Fin n} (first : sends U p q) (last : sends U q r) :
    sends U p r := by
  apply U.weak (U.chain first last)
  rintro a b ⟨c,left,right⟩ i
  exact (right i).trans (left i)

private theorem lower {p : Fin m → Fin n} (mono : StrictMono p)
    (i : Fin m) : i.val ≤ (p i).val := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have lt : (p i.castSucc).val < (p i.succ).val := mono Fin.castSucc_lt_succ
      exact Nat.succ_le_of_lt (ih.trans_lt lt)

private theorem pack (cpy : (
    open Finset Function in
    open scoped Classical in
    open Relations Anchors Signal in
    ∀ {n : ℕ} (U : Kit n) (i j : Fin n),
      ∃ f : Fin n → Fin n, U.moves (fun a b ↦ b = a ∘ f) ∧ f i = j ∧
        ∀ t, t = j ∨ t < min i j ∨ max i j < t → f t = t)) (U : Kit n) (bound : m ≤ n)
    (p : Fin m → Fin n) (mono : StrictMono p) :
    sends U p (Fin.castLE bound) ∧ sends U (Fin.castLE bound) p := by
  let slots (t : ℕ) (i : Fin m) := if i.val < t then Fin.castLE bound i else p i
  have both (t : ℕ) (ht : t ≤ m) : sends U p (slots t) ∧ sends U (slots t) p := by
    induction t with
    | zero =>
      have init : sends U p p := U.weak U.same (by rintro a _ rfl i; rfl)
      simpa [slots] using And.intro init init
    | succ t ih =>
      obtain ⟨toOld,fromOld⟩ := ih (by omega)
      let i : Fin m := ⟨t,ht⟩
      let u := Fin.castLE bound i
      have le : u ≤ p i := lower mono i
      obtain ⟨f,forward,down,off⟩ := cpy U u (p i)
      obtain ⟨g,reverse,up,away⟩ := cpy U (p i) u
      rw [min_eq_left le, max_eq_right le] at off
      rw [min_eq_right le, max_eq_left le] at away
      have step (j : Fin m) :
          f (slots (t+1) j) = slots t j ∧ g (slots t j) = slots (t+1) j := by
        unfold slots
        rcases lt_trichotomy j.val t with lt | eq | gt
        · have left : Fin.castLE bound j < u := lt
          rw [ite_eq_left lt,ite_eq_left (Nat.lt_succ_of_lt lt)]
          exact ⟨off _ (.inr (.inl left)),away _ (.inr (.inl left))⟩
        · have ji : j = i := Fin.ext eq
          rw [ite_eq_left (by omega),ite_eq_right (by omega),ji]
          exact ⟨down,up⟩
        · have right : p i < p j := mono gt
          rw [ite_eq_right (by omega),ite_eq_right (by omega)]
          exact ⟨off _ (.inr (.inr right)),away _ (.inr (.inr right))⟩
      refine ⟨chain toOld (U.weak forward ?_), chain (U.weak reverse ?_) fromOld⟩
      · rintro a _ rfl j
        exact congrArg a (step j).1
      · rintro a _ rfl j
        exact congrArg a (step j).2
  have packed : slots m = Fin.castLE bound := funext fun i ↦ ite_eq_left i.isLt
  rw [← packed]
  exact both m le_rfl

theorem relocateOf (cpy : (
    open Finset Function in
    open scoped Classical in
    open Relations Anchors Signal in
    ∀ {n : ℕ} (U : Kit n) (i j : Fin n),
      ∃ f : Fin n → Fin n, U.moves (fun a b ↦ b = a ∘ f) ∧ f i = j ∧
        ∀ t, t = j ∨ t < min i j ∨ max i j < t → f t = t)) :
    open Finset Function in
    open scoped Classical in
    open Relations Anchors Signal in
    ∀ {n : ℕ} (U : Kit n) {m : ℕ} (p q : Fin m → Fin n), StrictMono p → StrictMono q →
      sends U p q := by
  intro n U m p q hp hq
  have bound : m ≤ n := by simpa using Fintype.card_le_of_injective p hp.injective
  exact chain (pack cpy U bound p hp).1 (pack cpy U bound q hq).2

end GroupOptimization.DeltaModularIP.Shared.Wiring

/-! # Reintroducing a bulk equality across an unmarked gap -/

namespace GroupOptimization.DeltaModularIP.Shared.Wiring

open Anchors Signal Relations

variable {n : ℕ}

private def view (t : Bool) (a b : State (n+1)) :=
  if t then together b a else together a b

private theorem view_at (t : Bool) (a b : State (n+1)) (i : Fin (n+1)) :
    view t a b (i,t) = a i := by cases t <;> rfl

private theorem restore {D : Anchors.Panel n} {t : Bool} {i j : Fin (n+1)} (h : gap D t i j)
    (w v : Bits (Label n)) (eq : ∀ u ∈ D.bulk ∪ D.pins, v u = w u) :
    w (i,t) = w (j,t) ∧ agrees (omitEnd D (j,t)) v ↔ agrees D w := by
  have bulkEq (u) (hu : u ∈ D.bulk) := eq u (.inl hu)
  have tieEq (u z) (tie : D.tie u z) : v u = v z ↔ w u = w z := by
    obtain ⟨hu,hz⟩ := D.uses u z tie
    rw [eq u (.inr hu), eq z (.inr hz)]
  constructor
  · rintro ⟨ij,bulk,ties⟩
    have centre (u) (hu : u ∈ D.bulk) : w (i,t) = w u := by
      by_cases hit : u = (j,t)
      · rwa [hit]
      have keep : (i,t) ∈ (omitEnd D (j,t)).bulk :=
        ⟨h.2.1,fun e ↦ h.1.ne (congrArg Prod.fst e)⟩
      rw [← bulkEq _ h.2.1, ← bulkEq _ hu]
      exact bulk _ keep _ ⟨hu,hit⟩
    exact ⟨fun u hu z hz ↦ (centre u hu).symm.trans (centre z hz),
      fun u z tie ↦ (tieEq u z tie).mp (ties u z tie)⟩
  · rintro ⟨bulk,ties⟩
    refine ⟨bulk _ h.2.1 _ h.2.2.1, ?_, fun u z tie ↦ (tieEq u z tie).mpr (ties u z tie)⟩
    intro u hu z hz
    rw [bulkEq u hu.1, bulkEq z hz.1]
    exact bulk _ hu.1 _ hz.1

theorem mergeOf (cpy : (
    open Finset Function in
    open scoped Classical in
    ∀ {n : ℕ} (U : Kit n) (i j : Fin n),
      ∃ f : Fin n → Fin n, U.moves (fun a b ↦ b = a ∘ f) ∧ f i = j ∧
        ∀ t, t = j ∨ t < min i j ∨ max i j < t → f t = t)) :
    open Finset Function in
    open scoped Classical in
    ∀ {n : ℕ} (U : Kit (n+1)) (D : Anchors.Panel n) (t : Bool) (i j : Fin (n+1)),
      gap D t i j → realizesPanel U (omitEnd D (j,t)) → realizesPanel U D := by
  intro n U D t i j h old
  have lt := h.1
  let l : Fin (n+1) := ⟨j.val-1,by omega⟩
  have adj : l.val + 1 = j.val := by simp only [l]; omega
  have le : i ≤ l := by omega
  obtain ⟨f,move,copy,off⟩ := cpy U l i
  have fixed (u) (hu : (u,t) ∈ D.bulk ∪ D.pins) : f u = u := by
    apply off
    rw [min_eq_right le, max_eq_left le]
    by_cases inside : i < u ∧ u < j
    · exact (h.2.2.2.2 u inside.1 inside.2 hu).elim
    omega
  have start : U.allows (fun a b ↦ agrees (omitEnd D (j,t)) (view t a b)) := by
    cases t
    · exact old
    · exact U.mirror old
  have result : U.allows (fun a b ↦ agrees D (view t a b)) := by
    apply U.pull move (U.guard start l j adj)
    rintro a _ b rfl
    simp only [Function.comp_apply, copy, fixed j (.inl h.2.2.1)]
    rw [← view_at t a b i, ← view_at t a b j]
    apply restore h
    rintro ⟨u,s⟩ hu
    by_cases eq : s = t
    · subst s
      rw [view_at,view_at,Function.comp_apply,fixed u hu]
    cases s <;> cases t <;> first | rfl | exact (eq rfl).elim
  cases t
  · exact result
  · exact U.mirror result

end GroupOptimization.DeltaModularIP.Shared.Wiring

/-! # Matching two lists of sites and imposing local equalities -/

namespace GroupOptimization.DeltaModularIP.Shared.Wiring

theorem matching :
    open Finset Function in
    open scoped Classical in
    open Relations Anchors Signal in
    ∀ {n k : ℕ} (U : Kit n), k < n → arbitrary U k →
      ∀ {I : Type} [Fintype I] (p q : I → Fin n), Fintype.card I ≤ k →
        Injective p → Injective q → U.allows (reflThrough p q) := by
  intro n k U room route I _ p q size ip iq
  have bound : (Set.range q).ncard < n := by
    rw [Set.ncard_range_of_injective iq, Nat.card_eq_fintype_card]
    exact size.trans_lt room
  apply U.pull (route size p q ip iq) (U.direct _ bound)
  intro a b c moved
  constructor
  · intro ok i
    exact (moved i).symm.trans (ok _ ⟨i,rfl⟩)
  · rintro ok _ ⟨i,rfl⟩
    exact (moved i).trans (ok i)

theorem localChecksOf (one : (
    open Finset Function in
    open scoped Classical in
    open Relations Anchors Signal in
    ∀ {n k : ℕ} (U : Kit n), k < n → arbitrary U k →
      ∀ (S : Set (Fin n)) (q : Test n), S.ncard ≤ k → readsOnly S q → U.allows q →
      ∀ i ∈ S, ∀ j ∈ S, U.allows (fun a b ↦ a i = a j ∧ q a b))) :
    open Finset Function in
    open scoped Classical in
    open Relations Anchors Signal in
    ∀ {n k : ℕ} (U : Kit n), k < n → arbitrary U k →
      ∀ (S : Set (Fin n)) (q : Test n), S.ncard ≤ k → readsOnly S q → U.allows q →
      ∀ D : Set (Fin n × Fin n), D ⊆ S ×ˢ S →
        U.allows (fun a b ↦ (∀ t ∈ D, a t.1 = a t.2) ∧ q a b) := by
  intro n k U room route S q size reads ok D
  induction D, D.toFinite using Set.Finite.induction_on with
  | empty =>
    intro _
    simpa using ok
  | @insert t D _ _ ih =>
    intro sub
    have ht := sub (Set.mem_insert t D)
    have rest : D ⊆ S ×ˢ S := Set.Subset.trans (Set.subset_insert _ _) sub
    have localReads : readsOnly S (fun a b ↦ (∀ u ∈ D, a u.1 = a u.2) ∧ q a b) := by
      intro a b c eq
      apply and_congr _ (reads a b c eq)
      apply forall_congr'
      intro u
      apply forall_congr'
      intro hu
      rw [eq _ (rest hu).1, eq _ (rest hu).2]
    simpa only [Set.forall_mem_insert, and_assoc] using
      one U room route S _ size localReads (ih rest) t.1 ht.1 t.2 ht.2

end GroupOptimization.DeltaModularIP.Shared.Wiring

/-! # Copying a site in either direction without changing its source -/

namespace GroupOptimization.DeltaModularIP.Shared.Wiring

open Function Signal

theorem Kit.compose {n : ℕ} (U : Kit n) {f g : Fin n → Fin n}
    (hf : U.moves (fun a b ↦ b = a ∘ f)) (hg : U.moves (fun a b ↦ b = a ∘ g)) :
    U.moves (fun a b ↦ b = a ∘ (f ∘ g)) := by
  apply U.weak (U.chain hf hg)
  rintro a b ⟨c,rfl,rfl⟩
  rfl

theorem copies :
    open Finset in
    open scoped Classical in
    open Relations Anchors in
    ∀ {n : ℕ} (U : Kit n) (i j : Fin n),
      ∃ f : Fin n → Fin n, U.moves (fun a b ↦ b = a ∘ f) ∧ f i = j ∧
        ∀ t, t = j ∨ t < min i j ∨ max i j < t → f t = t := by
  intro n U i j
  have dist : ∃ d : ℕ, i.val + d = j.val ∨ j.val + d = i.val :=
    ⟨j.val - i.val + (i.val - j.val), by omega⟩
  obtain ⟨d,h⟩ := dist
  induction d generalizing i with
  | zero =>
    have eq : i = j := Fin.ext (by omega)
    exact ⟨id,U.same,eq,fun _ _ ↦ rfl⟩
  | succ d ih =>
    have step : ∃ a : Fin n, (i.val + 1 = a.val ∨ a.val + 1 = i.val) ∧
        (a.val + d = j.val ∨ j.val + d = a.val) := by
      rcases h with h | h
      · exact ⟨⟨i.val+1,by omega⟩,.inl rfl,.inl (by dsimp; omega)⟩
      · exact ⟨⟨i.val-1,by omega⟩,.inr (by dsimp; omega),.inr (by dsimp; omega)⟩
    obtain ⟨a,adj,closer⟩ := step
    obtain ⟨f,move,hit,off⟩ := ih a closer
    refine ⟨f ∘ overwrite i a,U.compose move (U.copy i a adj),?_,?_⟩
    · simp [overwrite,hit]
    intro t outside
    simp only [lt_min_iff,max_lt_iff] at outside
    have ne : t ≠ i := by omega
    rw [comp_apply,overwrite,ite_eq_right ne]
    apply off
    simp only [lt_min_iff,max_lt_iff]
    omega

end GroupOptimization.DeltaModularIP.Shared.Wiring

/-! # Testing an arbitrary pair of sites by bringing them next to each other -/

namespace GroupOptimization.DeltaModularIP.Shared.Wiring

theorem localCheck :
    open Finset Function in
    open scoped Classical in
    open Relations Anchors Signal in
    ∀ {n k : ℕ} (U : Kit n), k < n → arbitrary U k →
      ∀ (S : Set (Fin n)) (q : Test n), S.ncard ≤ k → readsOnly S q → U.allows q →
      ∀ i ∈ S, ∀ j ∈ S, U.allows (fun a b ↦ a i = a j ∧ q a b) := by
  classical
  intro n k U _ move S q small localQ allow i hi j hj
  by_cases eq : i = j
  · subst j
    simpa using allow
  have room : 1 < n := by omega
  let left : Fin n := ⟨0,by omega⟩
  let right : Fin n := ⟨1,room⟩
  let first := Equiv.swap i left
  have first_i : first i = left := Equiv.swap_apply_left _ _
  have away : left ≠ first j := first_i ▸ first.injective.ne eq
  have loc : left ≠ right := by simp [left,right]
  let perm := first.trans (Equiv.swap (first j) right)
  have at_i : perm i = left := by
    rw [show perm i = Equiv.swap (first j) right (first i) from rfl, first_i]
    exact Equiv.swap_apply_of_ne_of_ne away loc
  have at_j : perm j = right := Equiv.swap_apply_left _ _
  let src : S → Fin n := Subtype.val
  let dst := perm ∘ src
  have count : Fintype.card S ≤ k := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have inj : Function.Injective dst := perm.injective.comp Subtype.val_injective
  have unpack := move count dst src inj Subtype.val_injective
  have pack := move count src dst Subtype.val_injective inj
  have shifted : U.allows (fun a b ↦ q (a ∘ perm) b) := by
    apply U.pull unpack allow
    intro a b c run
    exact localQ _ _ _ fun t ht ↦ run ⟨t,ht⟩
  apply U.pull pack (U.guard shifted left right rfl)
  intro a b c run
  have read (t) (ht : t ∈ S) : b (perm t) = a t := run ⟨t,ht⟩
  refine and_congr ?_ (localQ _ _ _ read)
  rw [← at_i, ← at_j, read i hi, read j hj]

end GroupOptimization.DeltaModularIP.Shared.Wiring

/-! # Realizing panels with a bounded number of pinned labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Wiring

theorem relocate :
    open Finset Function in
    open scoped Classical in
    open Relations Anchors Signal in
    ∀ {n : ℕ} (U : Kit n) {m : ℕ} (p q : Fin m → Fin n), StrictMono p → StrictMono q →
      sends U p q := relocateOf copies

theorem permute :
    open Finset Function in
    open scoped Classical in
    open Relations Anchors Signal in
    ∀ {n k : ℕ} (U : Kit n), swaps U k → arbitrary U k := permuteOf relocate

theorem localChecks :
    open Finset Function in
    open scoped Classical in
    open Relations Anchors Signal in
    ∀ {n k : ℕ} (U : Kit n), k < n → arbitrary U k →
      ∀ (S : Set (Fin n)) (q : Test n), S.ncard ≤ k → readsOnly S q → U.allows q →
      ∀ D : Set (Fin n × Fin n), D ⊆ S ×ˢ S →
        U.allows (fun a b ↦ (∀ t ∈ D, a t.1 = a t.2) ∧ q a b) := localChecksOf localCheck

theorem merge :
    open Finset Function in
    open scoped Classical in
    open Relations Anchors Signal in
    ∀ {n : ℕ} (U : Kit (n+1)) (D : Anchors.Panel n) (t : Bool) (i j : Fin (n+1)),
      gap D t i j → realizesPanel U (omitEnd D (j,t)) → realizesPanel U D := mergeOf copies

theorem smallPanel :
    open Finset Function in
    open scoped Classical in
    open Relations Anchors Signal in
    ∀ {n k : ℕ} (U : Kit (n+1)), k < n+1 → arbitrary U k →
      ∀ (D : Anchors.Panel n), (D.bulk ∪ D.pins).ncard ≤ k → realizesPanel U D := smallPanelOf matching localChecks

theorem panels :
    open Finset Function in
    open scoped Classical in
    open Relations Anchors Signal in
    ∀ {n k : ℕ} (U : Kit (n+1)), 3*k+2 < n+1 → swaps U (3*k+2) →
      ∀ D : Anchors.Panel n, D.pins.ncard ≤ k → realizesPanel U D := by
  intro n k U room swap D pins
  have route : arbitrary U (3*k+2) := permute U swap
  induction D using WellFounded.induction (measure (fun D : Anchors.Panel n ↦ D.bulk.ncard)).wf with
  | h D ih =>
    by_cases large : 2 * (D.pins.ncard + 1) < D.bulk.ncard
    · obtain ⟨t,i,j,g⟩ := findGap D large
      apply merge U D t i j g
      refine ih (omitEnd D (j,t)) ?_ pins
      change (D.bulk \ {(j,t)}).ncard < D.bulk.ncard
      exact Set.ncard_lt_ncard ⟨Set.sdiff_subset,fun sub ↦ (sub g.2.2.1).2 rfl⟩
    apply smallPanel U room route D
    exact (Set.ncard_union_le _ _).trans (by omega)

end GroupOptimization.DeltaModularIP.Shared.Wiring
