import GroupOptimization.DeltaModularIP.Shared.Wiring.Small

/-! # Commands implemented by schedules in both directions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Console

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

abbrev Command (R T : Type) := Bits R → Bits T → Bits R → Bits R

def reverseRule (G : Rule R T) : Rule R T := fun x z a b ↦ G x z b a

def graph (f : Command R T) : Rule R T := fun x z a b ↦ b = f x z a

def both [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T) (G : Rule R T) (flag : Bool) :=
  realizes P o G flag ∧ realizes P o (reverseRule G) flag

def action [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T) (f : Command R T) :=
  both P o (graph f) false

def thenDo (f g : Command R T) : Command R T := fun x z a ↦ g x z (f x z a)

def beforeTest (f : Command R T) (G : Rule R T) : Rule R T := fun x z a b ↦ G x z (f x z a) b

def specifies [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (D : Set R) (H : Set C) (f : Command R T) :=
  ∀ x z a b, ((∀ i ∉ D, b i = a i) ∧ ∀ c ∈ H, value P o x z b c = 0) ↔ b = f x z a

def restrictStart [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (c : C) (G : Rule R T) : Rule R T := fun x z a b ↦ value P o x z a c = 0 ∧ G x z a b

end GroupOptimization.DeltaModularIP.Shared.Console

end

/-! # Composing commands and imposing tests on either boundary -/

namespace GroupOptimization.DeltaModularIP.Shared.Console

open Signal

theorem act :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Wiring in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (f : Command R T) (G : Rule R T) (flag : Bool), action P o f → both P o G flag →
      both P o (beforeTest f G) flag := by
  intro R C S T _ _ P o f G flag hf hg
  constructor
  · have forward := compose P o _ _ _ _ hf.1 hg.1
      (fun _ _ _ _ _ _ h _ k _ ↦ h.trans k.symm)
    refine rewriteRule P o _ _ _ _ forward (by simp) ?_
    intro x z a b
    simp [composite, graph, beforeTest]
  · have backward := compose P o _ _ _ _ hg.2 hf.2
      (fun _ _ _ _ _ _ _ h _ k ↦ h.trans k.symm)
    refine rewriteRule P o _ _ _ _ backward (by simp) ?_
    intro x z a b
    simp [composite, graph, beforeTest, reverseRule]

theorem chain :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Wiring in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (f g : Command R T), action P o f → action P o g → action P o (thenDo f g) := by
  intro R C S T _ _ P o f g hf hg
  exact act P o f (graph g) false hf hg

theorem simultaneous :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Wiring in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (D : Set R) (H : Set C) (f : Command R T), H.Finite → specifies P o D H f → action P o f := by
  intro R C S T _ _ P o D H f fin spec
  have change := freeRows P o D false (by simp)
  constructor
  · have forward := Signal.guard P o ∅ H _ _ Set.finite_empty fin change
    refine rewriteRule P o _ _ _ _ forward id ?_
    intro x z a b
    rw [graph, ← spec x z a b]
    simp [guarded, free, and_comm]
  · have backward := Signal.guard P o H ∅ _ _ fin Set.finite_empty change
    refine rewriteRule P o _ _ _ _ backward id ?_
    intro x z a b
    rw [reverseRule, graph, ← spec x z b a]
    simp [guarded, free, and_comm, eq_comm]

theorem restrictStartOf :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Wiring in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (c : C) (G : Rule R T), both P o G true → both P o (restrictStart P o c G) true := by
  intro R C S T _ _ P o c G hg
  constructor
  · have forward := Signal.guard P o {c} ∅ _ _ (Set.finite_singleton c) Set.finite_empty hg.1
    refine rewriteRule P o _ _ _ _ forward id ?_
    intro x z a b
    simp [guarded, restrictStart]
  · have backward := Signal.guard P o ∅ {c} _ _ Set.finite_empty (Set.finite_singleton c) hg.2
    refine rewriteRule P o _ _ _ _ backward id ?_
    intro x z a b
    simp [guarded, reverseRule, restrictStart]

end GroupOptimization.DeltaModularIP.Shared.Console

/-! # Exposing the site coordinates of a schedule -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Console

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

abbrev Rows (n : ℕ) (E : Type) := Fin n ⊕ E

def sites (a : Bits (Rows n E)) : State n := a ∘ Sum.inl
def extras (a : Bits (Rows n E)) : Bits E := a ∘ Sum.inr

def performs [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T) (G : Rule R T) :=
  ∃ f, action P o f ∧ ∀ x z a, G x z a (f x z a)

def moves [Fintype E] [Fintype T] (P : Data (Rows n E) C S T) (o : Offset (Rows n E) T)
    (q : Test n) :=
  performs P o (fun _ _ a b ↦ extras b = extras a ∧ (extras a = 0 → q (sites a) (sites b)))

def allows [Fintype E] [Fintype T] (P : Data (Rows n E) C S T) (o : Offset (Rows n E) T)
    (q : Test n) :=
  ∃ G, both P o G true ∧ (∀ x z a b, G x z a b → extras b = extras a) ∧
    ∀ x z a b, extras a = 0 → extras b = 0 → (G x z a b ↔ q (sites a) (sites b))

def links [Fintype E] [Fintype T] (P : Data (Rows n E) C S T) (o : Offset (Rows n E) T) :=
  ∀ i j : Fin n, i.val + 1 = j.val → ∃ c,
    P.jump (.inl i) c = 1 ∧ P.jump (.inl j) c = 1 ∧
    ∀ x z a, extras a = 0 → (value P o x z a c = 0 ↔ sites a i = sites a j)

end GroupOptimization.DeltaModularIP.Shared.Console

end

/-! # Tests on the site coordinates with the extra coordinates fixed -/

namespace GroupOptimization.DeltaModularIP.Shared.Console

open Signal

theorem direct :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Wiring in
    ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Data (Rows n E) C S T)
      (o : Offset (Rows n E) T) (D : Set (Fin n)), D.ncard < n →
      allows P o (fun a b ↦ ∀ i ∈ D, a i = b i) := by
  intro n E C S T _ _ P o D small
  let R : Set (Rows n E) := Sum.inl '' Dᶜ
  have live : R.Nonempty := by
    have ne : D ≠ Set.univ := by
      intro eq
      rw [eq,Set.ncard_univ,Nat.card_fin] at small
      exact lt_irrefl _ small
    obtain ⟨i,hi⟩ := not_forall.mp (mt Set.eq_univ_of_forall ne)
    exact ⟨.inl i,i,hi,rfl⟩
  have run := freeRows P o R true (fun _ ↦ live)
  refine ⟨free R, ⟨run, rewriteRule P o _ _ _ _ run id ?_⟩, ?_, ?_⟩
  · intro x z a b
    simp [free, reverseRule, eq_comm]
  · intro x z a b h
    funext e
    exact h (.inr e) (by simp [R])
  · intro x z a b left right
    constructor
    · intro h i hi
      exact (h (.inl i) (by simp [R,hi])).symm
    · rintro agree (i | e) off
      · have hi : i ∈ D := by simpa [R] using off
        exact (agree i hi).symm
      · exact congrFun (right.trans left.symm) e

theorem mirror :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Wiring in
    ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Data (Rows n E) C S T)
      (o : Offset (Rows n E) T) {q}, allows P o q → allows P o (fun a b ↦ q b a) := by
  rintro n E C S T _ _ P o q ⟨G,run,fixed,read⟩
  exact ⟨reverseRule G, ⟨run.2,run.1⟩, fun x z a b h ↦ (fixed x z b a h).symm,
    fun x z a b left right ↦ read x z b a right left⟩

theorem pull :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Wiring in
    ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Data (Rows n E) C S T)
      (o : Offset (Rows n E) T) {f q r}, moves P o f → allows P o q →
      (∀ a b c, f a b → (q b c ↔ r a c)) → allows P o r := by
  rintro n E C S T _ _ P o f q r ⟨cmd,exec,step⟩ ⟨G,run,fixed,read⟩ spec
  refine ⟨beforeTest cmd G, act P o cmd G true exec run, ?_, ?_⟩
  · intro x z a b h
    exact (fixed x z _ b h).trans (step x z a).1
  · intro x z a b left right
    have update := step x z a
    exact (read x z _ b (update.1.trans left) right).trans
      (spec _ _ _ (update.2 left))

theorem guardSites :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Wiring in
    ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Data (Rows n E) C S T)
      (o : Offset (Rows n E) T), links P o → ∀ {q}, allows P o q →
      ∀ i j : Fin n, i.val+1 = j.val → allows P o (fun a b ↦ a i = a j ∧ q a b) := by
  rintro n E C S T _ _ P o linked q ⟨G,run,fixed,read⟩ i j adj
  obtain ⟨c,_,_,test⟩ := linked i j adj
  exact ⟨restrictStart P o c G, restrictStartOf P o c G run,
    fun x z a b h ↦ fixed x z a b h.2,
    fun x z a b left right ↦ and_congr (test x z a left) (read x z a b left right)⟩

end GroupOptimization.DeltaModularIP.Shared.Console

/-! # Path readings with additional rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Console

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

abbrev Board (n : ℕ) (E C S T : Type) := Data (Rows (n+1) E) C S T

def road (P : Board n E C S T) (q : Fin n → C) : Road n S T := sub P Sum.inl q

def start [Fintype E] [Fintype T] (P : Board n E C S T) (q : Fin n → C) :
    Offset (Rows (n+1) E) T :=
  fun x z ↦ Sum.elim (integrate fun j ↦ evaluate P.base x (q j) + (z ⬝ᵥ P.feed (q j))) 0

end GroupOptimization.DeltaModularIP.Shared.Console

end

/-! # Incidence readings on the road and contributions of the extra rows -/

namespace GroupOptimization.DeltaModularIP.Shared.Console

open Relations Border Timed Signal Wiring

private theorem splitEval {n : ℕ} {E C : Type} [Fintype E]
    (f : Rows n E → Bits C) (a : Bits (Rows n E)) (c : C) :
    evaluate f a c = evaluate (f ∘ Sum.inl) (sites a) c +
      evaluate (f ∘ Sum.inr) (extras a) c := by
  rw [evaluate, Fintype.sum_sum_type]
  rfl

theorem onRoad :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Board n E C S T)
      (q : Fin n → C), path (road P q) → ∀ x z a (j : Fin n),
        value P (start P q) x z a (q j) = sites a j.castSucc + sites a j.succ +
          evaluate (P.jump ∘ Sum.inr) (extras a) (q j) := by
  intro n E C S T _ _ P q pathP x z a j
  let v := fun i ↦ evaluate P.base x (q i) + (z ⬝ᵥ P.feed (q i))
  have first : sites (a + start P q x z) = sites a + integrate v := rfl
  have other : extras (a + start P q x z) = extras a := by
    funext e
    simp [extras,start]
  have pathEval (w) : evaluate (P.jump ∘ Sum.inl) w (q j) = w j.castSucc + w j.succ :=
    incidence (road P q) pathP w j
  rw [value, splitEval P.jump, first, other, pathEval,
    Pi.add_apply, Pi.add_apply, add_add_add_comm (sites a j.castSucc), (integrateStep v).2 j]
  change v j + (sites a j.castSucc + sites a j.succ + v j + _) = _
  rw [← add_assoc, add_left_comm, CharTwo.add_self_eq_zero, add_zero]

theorem roadLinks :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Board n E C S T)
      (q : Fin n → C), path (road P q) → links P (start P q) := by
  intro n E C S T _ _ P q pathP i j adj
  let e : Fin n := ⟨i.val,by omega⟩
  have left : e.castSucc = i := Fin.ext rfl
  have right : e.succ = j := Fin.ext adj
  have jump (t) : P.jump (.inl t) (q e) = if t = e.castSucc ∨ t = e.succ then 1 else 0 :=
    pathP t e
  refine ⟨q e,by simp [jump,left],by simp [jump,right],?_⟩
  intro x z a zero
  rw [onRoad P q pathP, left, right, zero]
  simp only [evaluate, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact (by decide : ∀ a b : ZMod 2, a+b = 0 ↔ a = b) _ _

theorem endpoints :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Board n E C S T)
      (q : Fin n → C) (x : Bits (Rows (n+1) E)) z, extras x = 0 →
      together (sites (start P q x z)) (sites (start P q x z + x)) = ends (road P q) (sites x) z ∧
      evaluate P.out x = evaluate (road P q).out (sites x) := by
  intro n E C S T _ _ P q x z zero
  have reduce {I : Type} (f : Rows (n+1) E → Bits I) (i : I) :
      evaluate f x i = evaluate (f ∘ Sum.inl) (sites x) i := by
    rw [splitEval,zero]
    simp [evaluate]
  have base : sites (start P q x z) = offset (road P q) (sites x) z := by
    change integrate _ = integrate _
    congr 1
    funext i
    rw [reduce P.base]
    rfl
  constructor
  · have sum : sites (start P q x z + x) = sites (start P q x z) + sites x := rfl
    rw [sum,base]
    funext ⟨i,b⟩
    cases b <;> simp [together,ends]
  exact funext (reduce P.out)

end GroupOptimization.DeltaModularIP.Shared.Console

/-! # Parking other signals outside the exchange interval -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Console

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def exchanged (l r i j u v : Fin n) : Test n := fun a b ↦
  b u = a j ∧ b v = a i ∧ ∀ t, t < l ∨ r < t → b t = a t

def occupied (l r i j : Fin n) := l ≤ i ∧ i < j ∧ j ≤ r

def room (k : ℕ) (l r : Fin n) := k ≤ l.val ∧ r.val + k < n

end GroupOptimization.DeltaModularIP.Shared.Console

end

/-! # Moving a single exchange to any neighboring pair of slots -/

namespace GroupOptimization.DeltaModularIP.Shared.Console

open Wiring

private theorem place {n k m : ℕ} (l r i j : Fin n) (space : room k l r)
    (inside : occupied l r i j) (small : m ≤ k) (a b : Fin m) (adj : a.val+1 = b.val) :
    ∃ p : Fin m → Fin n, StrictMono p ∧ p a = i ∧ p b = j ∧
      ∀ t, t ≠ a → t ≠ b → (p t < l ∨ r < p t) ∧
        (p t).val = if t < a then t.val else r.val+1+t.val := by
  obtain ⟨left,right⟩ := space
  obtain ⟨lo,lt,hi⟩ := inside
  let p (t : Fin m) : Fin n :=
    if t = a then i else if t = b then j else if t < a then ⟨t.val,by omega⟩
    else ⟨r.val+1+t.val,by omega⟩
  refine ⟨p,?_,by simp [p],by simp [p,show b ≠ a by omega],?_⟩
  · intro x y xy
    unfold p
    split_ifs <;> simp only [Fin.lt_def] <;> omega
  · intro t na nb
    simp only [p,ite_eq_right na,ite_eq_right nb]
    split <;> exact ⟨by simp only [Fin.lt_def]; omega,rfl⟩

theorem park :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal in
    ∀ {n k : ℕ} (U : Kit n) (l r i j u v : Fin n), room k l r →
      occupied l r i j → occupied l r u v → U.moves (exchanged l r i j u v) → swaps U k := by
  intro n k U l r i j u v space input output exchange m small a b adj
  obtain ⟨p,hp,pa,pb,left⟩ := place l r i j space input small a b adj
  obtain ⟨q,hq,qa,qb,right⟩ := place l r u v space output small a b adj
  refine ⟨p,hp,U.weak (U.chain exchange (relocate U q p hq hp)) ?_⟩
  rintro x z ⟨y,⟨putU,putV,stay⟩,back⟩ t
  rw [Function.comp_apply, back]
  by_cases ta : t = a
  · rw [ta,Equiv.swap_apply_left,qb,pa]
    exact putV
  by_cases tb : t = b
  · rw [tb,Equiv.swap_apply_right,qa,pb]
    exact putU
  have same : q t = p t := Fin.ext ((right t ta tb).2.trans (left t ta tb).2.symm)
  rw [Equiv.swap_apply_of_ne_of_ne ta tb, same]
  exact stay _ (left t ta tb).1

end GroupOptimization.DeltaModularIP.Shared.Console

/-! # Programming a single row from a column reading -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Console

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def setOne [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (r : R) (c : C) : Command R T :=
  fun x z a i ↦ if i = r then a r + value P o x z a c else a i

end GroupOptimization.DeltaModularIP.Shared.Console

end

/-! # A single reading sets a row and copies a neighbouring site -/

namespace GroupOptimization.DeltaModularIP.Shared.Console

open Signal Border Finset

theorem valueChange :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Timed Wiring in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (x : Bits R) (z : Bits T) (a b : Bits R) (c : C),
      value P o x z a c + value P o x z b c = evaluate P.jump (a+b) c := by
  intro R C S T _ _ P o x z a b c
  have cancel : ∀ u v w : ZMod 2, u + v + (u + w) = v + w := by decide
  have offset : ∀ u v w t : ZMod 2, (u + t)*w + (v + t)*w = (u + v)*w := by decide
  unfold value
  rw [cancel]
  simp only [evaluate, Pi.add_apply, ← sum_add_distrib, offset]

theorem setOneWorks :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Timed Wiring in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (r : R) (c : C), P.jump r c = 1 →
      specifies P o {r} {c} (setOne P o r c) ∧ action P o (setOne P o r c) := by
  intro R C S T _ _ P o r c hit
  have spec : specifies P o {r} {c} (setOne P o r c) := by
    intro x z a b
    simp only [Set.mem_singleton_iff, forall_eq]
    have law (fixed : ∀ i, i ≠ r → b i = a i) :
        value P o x z b c = 0 ↔ b r = a r + value P o x z a c := by
      have eq := valueChange P o x z a b c
      unfold evaluate at eq
      rw [sum_eq_single r, hit, mul_one, Pi.add_apply] at eq
      · exact (by decide : ∀ u v w t : ZMod 2,
          u + v = w + t → (v = 0 ↔ t = w + u)) _ _ _ _ eq
      · intro i _ ne
        simp [fixed i ne, show ∀ u : ZMod 2, u + u = 0 by decide]
      · simp
    constructor
    · rintro ⟨fixed, zero⟩
      funext i
      by_cases eq : i = r
      · simpa [setOne, eq] using (law fixed).mp zero
      · simpa [setOne, eq] using fixed i eq
    · rintro rfl
      have fixed : ∀ i, i ≠ r → setOne P o r c x z a i = a i := by
        intro i ne
        simp [setOne, ne]
      exact ⟨fixed, (law fixed).mpr (by simp [setOne])⟩
  exact ⟨spec, simultaneous P o _ _ _ (Set.finite_singleton _) spec⟩

theorem program :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Timed Wiring in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (r : R) (c : C), P.jump r c = 1 →
      performs P o (fun x z a b ↦ (∀ i, i ≠ r → b i = a i) ∧ value P o x z b c = 0) := by
  intro R C S T _ _ P o r c hit
  obtain ⟨spec, act⟩ := setOneWorks P o r c hit
  refine ⟨_, act, ?_⟩
  intro x z a
  obtain ⟨fixed, zero⟩ := (spec x z a _).mpr rfl
  exact ⟨fixed, zero c rfl⟩

theorem copy :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Timed Wiring in
    ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Data (Rows n E) C S T)
      (o : Offset (Rows n E) T), links P o → ∀ i j : Fin n,
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) → moves P o (fun a b ↦ b = a ∘ overwrite i j) := by
  intro n E C S T _ _ P o link i j adj
  have ne : j ≠ i := by omega
  have data : ∃ c, P.jump (.inl i) c = 1 ∧
      ∀ x z a, extras a = 0 → value P o x z a c = 0 → sites a i = sites a j := by
    rcases adj with ij | ji
    · obtain ⟨c, hit, _, eq⟩ := link i j ij
      exact ⟨c, hit, fun x z a h ↦ (eq x z a h).mp⟩
    · obtain ⟨c, _, hit, eq⟩ := link j i ji
      exact ⟨c, hit, fun x z a h zero ↦ ((eq x z a h).mp zero).symm⟩
  obtain ⟨c, hit, eq⟩ := data
  obtain ⟨f, act, spec⟩ := program P o (.inl i) c hit
  refine ⟨f, act, ?_⟩
  intro x z a
  obtain ⟨fixed, zero⟩ := spec x z a
  have ext : extras (f x z a) = extras a := funext fun e ↦ fixed (.inr e) (by simp)
  refine ⟨ext, ?_⟩
  intro start
  have same (l : Fin n) (h : l ≠ i) : sites (f x z a) l = sites a l :=
    fixed (.inl l) (by simp [h])
  funext l
  by_cases equal : l = i
  · simpa [overwrite, equal] using (eq x z _ (ext.trans start) zero).trans (same j ne)
  · simpa [overwrite, equal] using same l equal

end GroupOptimization.DeltaModularIP.Shared.Console

/-! # Assembling the wiring operations of a console -/

namespace GroupOptimization.DeltaModularIP.Shared.Console

open Timed Signal

variable {R C S T : Type} [Fintype R] [Fintype T]
    {P : Data R C S T} {o : Offset R T} {f g : Rule R T}

theorem weaken (h : performs P o f) (imp : ∀ x z a b, f x z a b → g x z a b) :
    performs P o g := by
  obtain ⟨cmd, act, step⟩ := h
  exact ⟨cmd, act, fun x z a ↦ imp x z a _ (step x z a)⟩

theorem seq (h : performs P o f) (k : performs P o g) :
    performs P o (Signal.composite f g) := by
  obtain ⟨first, exec, step⟩ := h
  obtain ⟨second, run, next⟩ := k
  exact ⟨thenDo first second, chain P o _ _ exec run,
    fun x z a ↦ ⟨_, step x z a, next x z (first x z a)⟩⟩

theorem makeKit :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Wiring in
    ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Data (Rows n E) C S T)
      (o : Offset (Rows n E) T), links P o → ∃ U : Kit n, U.moves = moves P o ∧ U.allows = allows P o := by
  intro n E C S T _ _ P o linked
  refine ⟨⟨moves P o, allows P o, ?_, ?_, ?_, Console.copy P o linked, direct P o,
    mirror P o, pull P o, guardSites P o linked⟩, rfl, rfl⟩
  · exact ⟨fun _ _ a ↦ a, Signal.identity P o, fun _ _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩
  · intro f g hf imp
    exact weaken hf (fun _ _ _ _ h ↦ ⟨h.1, fun zero ↦ imp _ _ (h.2 zero)⟩)
  · intro f g hf hg
    apply weaken (seq hf hg)
    rintro _ _ _ _ ⟨c, eq, h⟩
    exact ⟨h.1.trans eq.1, fun zero ↦ ⟨sites c, eq.2 zero, h.2 (eq.1.trans zero)⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Console

/-! # Closing the schedule and eliminating the extra totals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Console

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

theorem conflict :
    ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Board n E C S T)
      (q : Fin n → C), admissible P → ∀ D : Anchors.Panel n, Anchors.solves (road P q) D →
        ¬allows P (start P q) (fun a b ↦ Anchors.agrees D (together a b)) := by
  rintro n E C S T _ _ P q valid D ⟨response,unique⟩ ⟨G,real,fixed,iff⟩
  apply forbidden P (start P q) G valid real.1
  have finishIff (x : Bits (Rows (n+1) E)) (z : Bits T) :
      finish (start P q) G x z ↔
        extras x = 0 ∧ Anchors.agrees D (ends (road P q) (sites x) z) := by
    have hz : extras (start P q x z) = 0 := rfl
    have he : extras (start P q x z + x) = extras x := by
      funext i
      change 0 + x (.inr i) = _
      exact zero_add _
    constructor
    · intro ok
      have h := he.symm.trans ((fixed _ _ _ _ ok).trans hz)
      refine ⟨h,?_⟩
      rw [← (endpoints P q x z h).1]
      exact (iff _ _ _ _ hz (he.trans h)).mp ok
    · rintro ⟨h,checks⟩
      apply (iff _ _ _ _ hz (he.trans h)).mpr
      rwa [(endpoints P q x z h).1]
  constructor
  · intro z
    obtain ⟨x,ok,out⟩ := response z
    let y : Bits (Rows (n+1) E) := Sum.elim x 0
    refine ⟨y,(finishIff _ _).mpr ⟨rfl,ok⟩,?_⟩
    exact (endpoints P q y z rfl).2.trans out
  intro x y h₁ h₂
  obtain ⟨x₁,x₂⟩ := (finishIff x 0).mp h₁
  obtain ⟨y₁,y₂⟩ := (finishIff y 0).mp h₂
  funext i
  cases i with
  | inl j => exact congrFun ((unique _ x₂).trans (unique _ y₂).symm) j
  | inr j => exact congrFun (x₁.trans y₁.symm) j

end GroupOptimization.DeltaModularIP.Shared.Console

end

/-! # A bounded working interval cannot exchange two signals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Console

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

theorem noSwap :
    ∀ (S T : Type) [Fintype S] [Fintype T], ∃ k : ℕ,
      ∀ {n : ℕ} {E C : Type} [Fintype E] (P : Board n E C S T) (q : Fin n → C),
      admissible P → path (road P q) → ∀ l r i j u v,
        room k l r → occupied l r i j → occupied l r u v →
        ¬moves P (start P q) (exchanged l r i j u v) := by
  intro S T _ _
  let b := Anchors.budget S T
  refine ⟨3*b+2,?_⟩
  intro n E C _ P q valid path l r i j u v space ij uv swap
  obtain ⟨U,hm,ha⟩ := makeKit P _ (roadLinks P q path)
  obtain ⟨D,few,ok⟩ := Anchors.endTests (road P q)
  have free : 3*b+2 < n+1 := Nat.lt_of_le_of_lt (Nat.le_add_left _ r.val) space.2
  have perm := park U l r i j u v space ij uv (hm.symm ▸ swap)
  have test := panels U free perm D few
  apply conflict P q valid D ok
  unfold realizesPanel at test
  rwa [ha] at test

end GroupOptimization.DeltaModularIP.Shared.Console

end
