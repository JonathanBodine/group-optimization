import GroupOptimization.DeltaModularIP.Shared.Exchange.Moves

/-! # An exchange with one extra row -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

structure Registers where
  far : ZMod 2
  mid : ZMod 2
  near : ZMod 2
  across : ZMod 2
  store : ZMod 2
  extra : ZMod 2

abbrev Step := Registers → Registers

def save (d : ZMod 2) : Step := fun a ↦ { a with across := a.extra + d * a.near }
def stash : Step := fun a ↦ { a with store := a.across }
def restore : Step := fun a ↦ { a with across := a.store }
def loadExtra : Step := fun a ↦ { a with extra := a.near }
def unloadExtra : Step := fun a ↦ { a with near := a.extra }
def inward : Step := fun a ↦ { a with near := a.mid }
def outward : Step := fun a ↦ { a with mid := a.near }
def moveFar : Step := fun a ↦ { a with far := a.mid }
def sendRight (d : ZMod 2) : Step := fun a ↦ { a with across := a.near + d * a.extra }
def sendLeft (d : ZMod 2) : Step := fun a ↦ { a with near := a.across + d * a.extra }

structure Operations (use : Step → Prop) (d : ZMod 2) : Prop where
  chain : ∀ {f g}, use f → use g → use (g ∘ f)
  keep : use (save d)
  park : use stash
  fetch : use restore
  put : use loadExtra
  get : use unloadExtra
  inside : use inward
  outside : use outward
  further : use moveFar
  right : use (sendRight d)
  left : use (sendLeft d)

def swapsValues (f : Step) :=
  ∀ a, (f a).far = a.near ∧ (f a).mid = a.mid ∧ (f a).extra = a.extra

end GroupOptimization.DeltaModularIP.Shared.Transfer

end

/-! # Restoring the extra value after exchanging the input signals

Save the extra value plus the shift coefficient times the nearer input.
Use that input as the new extra value. The round trip for the other input
uses the same shift in each direction. The last return cancels the shift
included in storage.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem sequence :
    open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ (use : Step → Prop) (d : ZMod 2), Operations use d → ∃ f, use f ∧ swapsValues f := by
  intro use d m
  have p₁ := m.chain m.keep m.park
  have p₂ := m.chain p₁ (m.chain m.put m.inside)
  have p₃ := m.chain p₂ (m.chain m.right m.get)
  have p₄ := m.chain p₃ (m.chain m.outside m.further)
  have p₅ := m.chain p₄ (m.chain m.left m.outside)
  have p₆ := m.chain p₅ (m.chain m.fetch m.left)
  refine ⟨_,m.chain p₆ m.put,?_⟩
  intro a
  simp only [Function.comp_apply, save, stash, loadExtra, inward, sendRight, unloadExtra,
    outward, moveFar, sendLeft, restore, add_assoc, CharTwo.add_self_eq_zero,
    add_zero, and_self]

end GroupOptimization.DeltaModularIP.Shared.Transfer

end

/-! # Copying along links with a fixed extra value -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

abbrev Cell (n : ℕ) := Bits (Rows n Unit)

def auxValue (a : Cell n) := a (.inr ())

def betweenSites (i j t : Fin n) := (i ≤ t ∧ t ≤ j) ∨ (j ≤ t ∧ t ≤ i)

def fixed (i j : Fin n) (a b : Cell n) :=
  ∀ t, ¬betweenSites i j t → sites b t = sites a t

def relay (h : State n) (i j : Fin n) (a b : Cell n) :=
  auxValue b = auxValue a ∧ sites b i = sites a i ∧
    sites b j = sites a i + (h i + h j)*auxValue a ∧ fixed i j a b

def Relays [Fintype T] (P : Data (Rows n Unit) C S T) (o : Offset (Rows n Unit) T)
    (h : State n) :=
  ∀ i j, performs P o (fun _ _ ↦ relay h i j)

def parity (P : Board n Unit C S T) (q : Fin n → C) (h : State (n+1)) :=
  ∀ j : Fin n, h j.castSucc + h j.succ = P.jump (.inr ()) (q j)

end GroupOptimization.DeltaModularIP.Shared.Transfer

end

/-! # Using a singleton column to store or retrieve a signal -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

abbrev Shift (n : ℕ) (T : Type) := Cell n → Bits T → ZMod 2

def singletonAt (P : Data (Rows n Unit) C S T) (c : C) (i : Fin n) :=
  P.jump (.inr ()) c = 1 ∧ ∀ j, P.jump (.inl j) c = 1 ↔ j = i

def bias [Fintype T] (P : Data (Rows n Unit) C S T) (o : Offset (Rows n Unit) T)
    (c : C) : Shift n T := fun x z ↦ value P o x z 0 c

structure Terminal [Fintype T] (P : Data (Rows n Unit) C S T)
    (o : Offset (Rows n Unit) T) (u : Shift n T) (i : Fin n) : Prop where
  load : performs P o (fun x z a b ↦ auxValue b = sites a i + u x z ∧ sites b = sites a)
  read : performs P o (fun x z a b ↦ auxValue b = auxValue a ∧ sites b i = u x z + auxValue a ∧
    ∀ t, t ≠ i → sites b t = sites a t)

end GroupOptimization.DeltaModularIP.Shared.Transfer

end

/-! # Reading and writing the auxiliary value at a singleton column -/

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

open Finset Border Signal Console

theorem singletonReading :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Timed Wiring Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
      (o : Offset (Rows n Unit) T) (c : C) (i : Fin n), singletonAt P c i →
      ∀ x z a, value P o x z a c = 0 ↔ sites a i = bias P o c x z + auxValue a := by
  intro n C S T _ P o c i hit x z a
  have change := valueChange P o x z 0 a c
  rw [zero_add] at change
  have eval : evaluate P.jump a c = sites a i + auxValue a := by
    unfold evaluate
    rw [Fintype.sum_sum_type, sum_eq_single i]
    · simp [hit.1,(hit.2 i).mpr rfl,sites,auxValue]
    · intro j _ ne
      have zero : P.jump (.inl j) c = 0 :=
        (by decide : ∀ v : ZMod 2, v ≠ 1 → v = 0) _ (fun h ↦ ne ((hit.2 j).mp h))
      rw [zero,mul_zero]
    · simp
  rw [eval] at change
  exact (by decide : ∀ u v w t : ZMod 2,
    u + v = w + t → (v = 0 ↔ w = u + t)) _ _ _ _ change

theorem node :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Timed Wiring Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
      (o : Offset (Rows n Unit) T) (c : C) (i : Fin n), singletonAt P c i →
      Terminal P o (bias P o c) i := by
  intro n C S T _ P o c i hit
  have test := singletonReading P o c i hit
  constructor
  · apply weaken (program P o (.inr ()) c hit.1)
    rintro x z a b ⟨keep,zero⟩
    have same : sites b = sites a := funext fun t ↦ keep (.inl t) (by simp)
    have eq := (test x z b).mp zero
    rw [same] at eq
    exact ⟨(by decide : ∀ u v w : ZMod 2, u = v + w → w = u + v) _ _ _ eq, same⟩
  · apply weaken (program P o (.inl i) c ((hit.2 i).mpr rfl))
    rintro x z a b ⟨keep,zero⟩
    have same : auxValue b = auxValue a := keep (.inr ()) (by simp)
    have eq := (test x z b).mp zero
    rw [same] at eq
    exact ⟨same,eq,fun t ne ↦ keep (.inl t) (by simp [ne])⟩

end GroupOptimization.DeltaModularIP.Shared.Transfer

/-! # Transmitting signals between a terminal and a distant site -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def writeSlot (u : Shift n T) (i j : Fin n) : Rule (Rows n Unit) T :=
  fun x z a b ↦ auxValue b = sites a j + u x z ∧ sites b j = sites a j ∧ fixed i j a b

def readSlot (u : Shift n T) (i j : Fin n) : Rule (Rows n Unit) T :=
  fun x z a b ↦ auxValue b = auxValue a ∧ sites b j = u x z + auxValue a ∧ fixed i j a b

structure Slots (n : ℕ) where
  far : Fin n
  mid : Fin n
  near : Fin n
  tip : Fin n
  across : Fin n
  store : Fin n

def ordered (L : Slots n) (l r : Fin n) :=
  (l ≤ L.far ∧ L.far < L.mid ∧ L.mid < L.near ∧ L.near < L.tip ∧
    L.tip < L.across ∧ L.across < L.store ∧ L.store ≤ r) ∨
  (l ≤ L.store ∧ L.store < L.across ∧ L.across < L.tip ∧ L.tip < L.near ∧
    L.near < L.mid ∧ L.mid < L.far ∧ L.far ≤ r)

def aligned (L : Slots n) (h : State n) :=
  h L.far = h L.mid ∧ h L.mid = h L.near ∧ h L.near = h L.tip ∧ h L.across = h L.store

def inspect (L : Slots n) (k : ZMod 2) (a : Cell n) : Registers :=
  ⟨sites a L.far+k,sites a L.mid+k,sites a L.near+k,
    sites a L.across+k,sites a L.store+k,auxValue a⟩

def execute [Fintype T] (P : Data (Rows n Unit) C S T) (o : Offset (Rows n Unit) T)
    (u : Shift n T) (L : Slots n) (l r : Fin n) (f : Step) :=
  performs P o (fun x z a b ↦ inspect L (u x z) b = f (inspect L (u x z) a) ∧ fixed l r a b)

end GroupOptimization.DeltaModularIP.Shared.Transfer

end

/-! # Implementing register operations in either slot order -/

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

open Timed Console Signal Wiring

variable {n : ℕ} {C S T : Type} [Fintype T] {P : Data (Rows n Unit) C S T}
    {o : Offset (Rows n Unit) T} {u : Shift n T} {L : Slots n} {l r : Fin n}

private theorem chainSteps {f g : Step} (hf : execute P o u L l r f)
    (hg : execute P o u L l r g) : execute P o u L l r (g ∘ f) := by
  apply weaken (Console.seq hf hg)
  rintro x z a b ⟨c, ⟨first, keep⟩, second, last⟩
  exact ⟨second.trans (congrArg g first), fun t off ↦ (last t off).trans (keep t off)⟩

private theorem expandFixed {a b : Cell n} {i j : Fin n} (h : fixed i j a b)
    (hi : l ≤ i ∧ i ≤ r) (hj : l ≤ j ∧ j ≤ r) : fixed l r a b := by
  intro t off
  apply h
  unfold betweenSites at *
  omega

private theorem rightStep {h : State n} (relays : Relays P o h) (ord : ordered L l r) :
    execute P o u L l r (sendRight (h L.near + h L.across)) := by
  apply weaken (relays L.near L.across)
  rintro x z a b ⟨aux, same, change, keep⟩
  unfold ordered at ord
  refine ⟨?_, expandFixed keep (by omega) (by omega)⟩
  unfold fixed at keep
  simp (disch := unfold betweenSites; omega) only [inspect, sendRight, aux, same, change, keep,
    Registers.mk.injEq, true_and, and_true]
  ac_rfl

private theorem leftStep {h : State n} (relays : Relays P o h) (ord : ordered L l r) :
    execute P o u L l r (sendLeft (h L.near + h L.across)) := by
  apply weaken (relays L.across L.near)
  rintro x z a b ⟨aux, same, change, keep⟩
  unfold ordered at ord
  refine ⟨?_, expandFixed keep (by omega) (by omega)⟩
  unfold fixed at keep
  simp (disch := unfold betweenSites; omega) only [inspect, sendLeft, aux, same, change, keep,
    Registers.mk.injEq, true_and, and_true]
  ac_rfl

private theorem sameStep {h : State n} (relays : Relays P o h) (i j : Fin n)
    (eq : h i = h j) : performs P o (fun _ _ a b ↦
      auxValue b = auxValue a ∧ sites b i = sites a i ∧ sites b j = sites a i ∧ fixed i j a b) := by
  apply weaken (relays i j)
  rintro x z a b ⟨aux, same, change, keep⟩
  rw [eq, CharTwo.add_self_eq_zero, zero_mul, add_zero] at change
  exact ⟨aux, same, change, keep⟩

private theorem saveStep (access : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
      (o : Offset (Rows n Unit) T) (h : State n) (u : Shift n T) (i j : Fin n),
      Relays P o h → Terminal P o u i → h i = h j →
      performs P o (writeSlot u i j) ∧ performs P o (readSlot u i j))) {h : State n} (relays : Relays P o h)
    (terminal : Terminal P o u L.tip) (ord : ordered L l r) (align : aligned L h) :
    execute P o u L l r (save (h L.near + h L.across)) := by
  rcases (by decide : ∀ d : ZMod 2, d = 0 ∨ d = 1) (h L.near + h L.across) with zero | one
  · have eq : h L.tip = h L.across :=
      align.2.2.1.symm.trans ((by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ zero)
    apply weaken (access P o h u L.tip L.across relays terminal eq).2
    rintro x z a b ⟨aux, change, keep⟩
    unfold ordered at ord
    refine ⟨?_, expandFixed keep (by omega) (by omega)⟩
    unfold fixed at keep
    simp (disch := unfold betweenSites; omega) [inspect, save, aux, change, keep, zero,
      add_right_comm (u x z), CharTwo.add_self_eq_zero]
  · have eq : save 1 = sendRight 1 := by
      funext a
      simp [save, sendRight, add_comm]
    rw [one, eq, ← one]
    exact rightStep relays ord

theorem implementOf (access : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
      (o : Offset (Rows n Unit) T) (h : State n) (u : Shift n T) (i j : Fin n),
      Relays P o h → Terminal P o u i → h i = h j →
      performs P o (writeSlot u i j) ∧ performs P o (readSlot u i j))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
      (o : Offset (Rows n Unit) T) (h : State n) (u : Shift n T) (L : Slots n) (l r : Fin n),
      Relays P o h → Terminal P o u L.tip → ordered L l r → aligned L h →
        Operations (execute P o u L l r) (h L.near + h L.across) := by
  intro n C S T _ P o h u L l r relays terminal ord align
  obtain ⟨put, get⟩ := access P o h u L.tip L.near relays terminal align.2.2.1.symm
  refine ⟨fun hf hg ↦ chainSteps hf hg, saveStep access relays terminal ord align,
    ?park, ?fetch, ?put, ?get, ?inside, ?outside, ?further, rightStep relays ord, leftStep relays ord⟩
  case put =>
    apply weaken put
    rintro x z a b ⟨aux, same, keep⟩
    unfold ordered at ord
    refine ⟨?_, expandFixed keep (by omega) (by omega)⟩
    unfold fixed at keep
    simp (disch := unfold betweenSites; omega) [inspect, loadExtra, aux, same, keep]
  case get =>
    apply weaken get
    rintro x z a b ⟨aux, change, keep⟩
    unfold ordered at ord
    refine ⟨?_, expandFixed keep (by omega) (by omega)⟩
    unfold fixed at keep
    simp (disch := unfold betweenSites; omega) [inspect, unloadExtra, aux, change, keep,
      add_right_comm (u x z), CharTwo.add_self_eq_zero]
  case' park => apply weaken (sameStep relays _ _ align.2.2.2)
  case' fetch => apply weaken (sameStep relays _ _ align.2.2.2.symm)
  case' inside => apply weaken (sameStep relays _ _ align.2.1)
  case' outside => apply weaken (sameStep relays _ _ align.2.1.symm)
  case' further => apply weaken (sameStep relays _ _ align.1.symm)
  all_goals
    rintro x z a b ⟨aux, same, change, keep⟩
    unfold ordered at ord
    refine ⟨?_, expandFixed keep (by omega) (by omega)⟩
    unfold fixed at keep
    simp (disch := unfold betweenSites; omega) [inspect, stash, restore, inward, outward,
      moveFar, aux, same, change, keep]

end GroupOptimization.DeltaModularIP.Shared.Transfer

/-! # Orienting the exchange towards a usable side -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def tight (h : State (n+1)) :=
  ∀ i j : Fin n, h i.castSucc ≠ h i.succ → h j.castSucc ≠ h j.succ →
    i.val ≤ j.val+1 ∧ j.val ≤ i.val+1

def flanked (h : State (n+1)) (i : Fin (n+1)) :=
  ∀ j : Fin n, j.castSucc = i ∨ j.succ = i → h j.castSucc ≠ h j.succ

end GroupOptimization.DeltaModularIP.Shared.Transfer

end

/-! # Choosing the long side and the storage pair at a terminal -/

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

open Wiring

private theorem adjacentChanges {n : ℕ} {h : State (n+1)} (close : tight h)
    {a b c d : Fin (n+1)} (ab : a.val + 1 = b.val) (cd : c.val + 1 = d.val)
    (ha : h a ≠ h b) (hc : h c ≠ h d) : c.val ≤ a.val + 1 := by
  let i : Fin n := ⟨a.val,by omega⟩
  let j : Fin n := ⟨c.val,by omega⟩
  apply (close i j ?_ ?_).2
  · rw [show i.castSucc = a from Fin.ext rfl, show i.succ = b from Fin.ext ab]
    exact ha
  · rw [show j.castSucc = c from Fin.ext rfl, show j.succ = d from Fin.ext cd]
    exact hc

theorem orient :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal Console Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {n : ℕ} (h : State (n+1)) (i l r : Fin (n+1)),
      l.val+4 = i.val → i.val+4 = r.val → tight h → ¬flanked h i →
        ∃ L : Slots (n+1), L.tip = i ∧ ordered L l r ∧ aligned L h := by
  intro n h i l r li ir close unflanked
  let a : Fin (n+1) := ⟨l.val+1,by omega⟩
  let b : Fin (n+1) := ⟨l.val+2,by omega⟩
  let c : Fin (n+1) := ⟨l.val+3,by omega⟩
  let x : Fin (n+1) := ⟨i.val+1,by omega⟩
  let y : Fin (n+1) := ⟨i.val+2,by omega⟩
  let z : Fin (n+1) := ⟨i.val+3,by omega⟩
  have ci : c.val+1 = i.val := li
  have zr : z.val+1 = r.val := ir
  have order : l < a ∧ a < b ∧ b < c ∧ c < i ∧ i < x ∧ x < y ∧ y < z ∧ z < r := by
    simp only [Fin.lt_def,a,b,c,x,y,z]
    omega
  by_cases left : h a = h b ∧ h b = h c ∧ h c = h i
  · by_cases store : h x = h y
    · exact ⟨⟨a,b,c,i,x,y⟩,rfl,.inl (by dsimp; omega),left.1,left.2.1,left.2.2,store⟩
    have outer : h z = h r := by
      by_contra change
      have := adjacentChanges close (show x.val + 1 = y.val from rfl) zr store change
      omega
    exact ⟨⟨a,b,c,i,z,r⟩,rfl,.inl (by dsimp; omega),left.1,left.2.1,left.2.2,outer⟩
  have right : h i = h x ∧ h x = h y ∧ h y = h z := by
    by_contra fail
    simp only [not_and_or] at left fail
    have ab : a.val + 1 = b.val := rfl
    have bc : b.val + 1 = c.val := rfl
    have ix : i.val + 1 = x.val := rfl
    have xy : x.val + 1 = y.val := rfl
    have yz : y.val + 1 = z.val := rfl
    rcases left with first | second | third <;> rcases fail with fourth | fifth | sixth
    · have := adjacentChanges close ab ix first fourth
      omega
    · have := adjacentChanges close ab xy first fifth
      omega
    · have := adjacentChanges close ab yz first sixth
      omega
    · have := adjacentChanges close bc ix second fourth
      omega
    · have := adjacentChanges close bc xy second fifth
      omega
    · have := adjacentChanges close bc yz second sixth
      omega
    · apply unflanked
      rintro j (eq | eq)
      · have pos : j.val = i.val := congrArg Fin.val eq
        rw [eq,show j.succ = x from Fin.ext ((congrArg Nat.succ pos).trans ix)]
        exact fourth
      · have pos : j.val+1 = i.val := congrArg Fin.val eq
        rw [eq,show j.castSucc = c from Fin.ext (Nat.add_right_cancel (pos.trans ci.symm))]
        exact third
    · have := adjacentChanges close ci xy third fifth
      omega
    · have := adjacentChanges close ci yz third sixth
      omega
  obtain ⟨ix,xy,yz⟩ := right
  by_cases pair : h b = h c
  · exact ⟨⟨z,y,x,i,c,b⟩,rfl,.inr (by dsimp; omega),yz.symm,xy.symm,ix.symm,pair.symm⟩
  have outer : h l = h a := by
    by_contra change
    have := adjacentChanges close (show l.val + 1 = a.val from rfl)
      (show b.val + 1 = c.val from rfl) change pair
    omega
  exact ⟨⟨z,y,x,i,a,l⟩,rfl,.inr (by dsimp; omega),yz.symm,xy.symm,ix.symm,outer.symm⟩

end GroupOptimization.DeltaModularIP.Shared.Transfer

/-! # Converting the register exchange to an exchange of path values -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

theorem switchOf (impl : (
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
      (o : Offset (Rows n Unit) T) (h : State n) (u : Shift n T) (L : Slots n) (l r : Fin n),
      Relays P o h → Terminal P o u L.tip → ordered L l r → aligned L h →
        Operations (execute P o u L l r) (h L.near + h L.across))) (run : (
    ∀ (use : Step → Prop) (d : ZMod 2), Operations use d → ∃ f, use f ∧ swapsValues f)) :
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
      (o : Offset (Rows n Unit) T) (h : State n) (u : Shift n T) (L : Slots n) (l r : Fin n),
      Relays P o h → Terminal P o u L.tip → ordered L l r → aligned L h →
        ∃ i j a b, occupied l r i j ∧ occupied l r a b ∧ moves P o (exchanged l r i j a b) := by
  intro n C S T _ P o h u L l r route tip order align
  obtain ⟨f,can,effect⟩ := run _ _ (impl P o h u L l r route tip order align)
  have lift : performs P o (fun _ _ a b ↦ extras b = extras a ∧
      sites b L.far = sites a L.near ∧ sites b L.mid = sites a L.mid ∧ fixed l r a b) := by
    apply weaken can
    rintro x z a b ⟨e,off⟩
    have hv := effect (inspect L (u x z) a)
    rw [← e] at hv
    refine ⟨?_,add_right_cancel hv.1,add_right_cancel hv.2.1,off⟩
    funext s
    cases s
    exact hv.2.2
  rcases order with order|order
  · refine ⟨L.mid,L.near,L.far,L.mid,?_,?_,?_⟩
    · unfold occupied; omega
    · unfold occupied; omega
    apply weaken lift
    rintro x z a b ⟨e,one,two,off⟩
    exact ⟨e,fun _ ↦ ⟨one,two,fun t ht ↦ off t (by unfold betweenSites; omega)⟩⟩
  · refine ⟨L.near,L.mid,L.mid,L.far,?_,?_,?_⟩
    · unfold occupied; omega
    · unfold occupied; omega
    apply weaken lift
    rintro x z a b ⟨e,one,two,off⟩
    exact ⟨e,fun _ ↦ ⟨two,one,fun t ht ↦ off t (by unfold betweenSites; omega)⟩⟩

theorem finiteSingleOf (no : (
    open GroupOptimization.DeltaModularIP.Shared.Console in
    ∀ (S T : Type) [Fintype S] [Fintype T], ∃ k : ℕ,
      ∀ {n : ℕ} {E C : Type} [Fintype E] (P : Board n E C S T) (q : Fin n → C),
      admissible P → path (road P q) → ∀ l r i j u v,
        room k l r → occupied l r i j → occupied l r u v →
        ¬moves P (start P q) (exchanged l r i j u v))) (relays : (
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Unit C S T)
      (q : Fin n → C) (h : State (n+1)), path (road P q) → parity P q h →
      Relays P (start P q) h)) (terminal : (
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
      (o : Offset (Rows n Unit) T) (c : C) (i : Fin n), singletonAt P c i →
      Terminal P o (bias P o c) i)) (choose : (
    ∀ {n : ℕ} (h : State (n+1)) (i l r : Fin (n+1)),
      l.val+4 = i.val → i.val+4 = r.val → tight h → ¬flanked h i →
        ∃ L : Slots (n+1), L.tip = i ∧ ordered L l r ∧ aligned L h))
    (exchange : (
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
      (o : Offset (Rows n Unit) T) (h : State n) (u : Shift n T) (L : Slots n) (l r : Fin n),
      Relays P o h → Terminal P o u L.tip → ordered L l r → aligned L h →
        ∃ i j a b, occupied l r i j ∧ occupied l r a b ∧ moves P o (exchanged l r i j a b))) :
    ∀ {S T : Type} [Fintype S] [Fintype T], ∃ b : ℕ, 4 ≤ b ∧
      ∀ {n : ℕ} {C : Type} (P : Board n Unit C S T) (q : Fin n → C) (h : State (n+1)),
        admissible P → path (road P q) → parity P q h → tight h → ∀ c i, room b i i →
          singletonAt P c i → flanked h i := by
  intro S T _ _
  obtain ⟨b,stop⟩ := no S T
  refine ⟨b+4,by omega,?_⟩
  rintro n C P q h valid path paint short c i ⟨left,right⟩ singleton
  by_contra bad
  let l : Fin (n+1) := ⟨i.val-4,by omega⟩
  let r : Fin (n+1) := ⟨i.val+4,by omega⟩
  have il : l.val+4 = i.val := by dsimp [l]; omega
  have ir : i.val+4 = r.val := rfl
  obtain ⟨L,tip,order,aligned⟩ := choose h i l r il ir short bad
  have slot := terminal P (start P q) c L.tip (tip.symm ▸ singleton)
  obtain ⟨a,d,e,f,ad,ef,swap⟩ :=
    exchange P _ h _ L l r (relays P q h path paint) slot order aligned
  exact stop P q valid path l r a d e f ⟨by omega,by omega⟩ ad ef swap

end GroupOptimization.DeltaModularIP.Shared.Transfer

end

/-! # Testing a singleton incidence on a finite window of the line -/

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

open Console Exchange

theorem singleTestOf (finite : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal Wiring GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {S T : Type} [Fintype S] [Fintype T], ∃ b : ℕ, 4 ≤ b ∧
      ∀ {n : ℕ} {C : Type} (P : Board n Unit C S T) (q : Fin n → C) (h : State (n+1)),
        admissible P → path (road P q) → parity P q h → tight h → ∀ c i, room b i i →
          singletonAt P c i → flanked h i)) : Alignment.SingleTest := by
  intro R C S T _ _ A good _ across p q line c i alone r hit
  obtain ⟨b, large, test⟩ := finite (S := S) (T := T)
  obtain ⟨d, n, u, v, left, right, space⟩ := window b i i le_rfl
  unfold positions at left right
  have eq : v = u := Fin.ext (by omega)
  subst v
  let P := portion A p (fun _ : Unit ↦ r) d n
  let Q := columns q d n
  obtain ⟨valid, path⟩ := sectionLine A p q (fun _ : Unit ↦ r) good line d n
  let w := fun j : Fin n ↦ A.jump r (q (positions d j))
  let h := Signal.integrate w
  have par : parity P Q h := (Signal.integrateStep w).2
  have change (j : Fin n) : h j.castSucc ≠ h j.succ ↔ A.jump r (q (positions d j)) = 1 := by
    rw [show A.jump r (q (positions d j)) = h j.castSucc + h j.succ from
      ((Signal.integrateStep w).2 j).symm]
    exact (by decide : ∀ x y : ZMod 2, x ≠ y ↔ x+y = 1) _ _
  have near : tight h := by
    intro j k hj hk
    have close := abs_le.mp (across q _ (Alignment.reverseLine A p q line) r
      (positions d j) (positions d k) ((change j).mp hj) ((change k).mp hk))
    unfold positions at close
    omega
  have single : singletonAt P c u := by
    refine ⟨hit, fun j ↦ ?_⟩
    change A.jump (p (positions d j)) c = 1 ↔ j = u
    rw [alone (positions d j), Fin.ext_iff]
    unfold positions
    omega
  have both := test P Q h valid path par near c u space single
  unfold room at space
  let l : Fin n := ⟨u.val-1, by omega⟩
  let t : Fin n := ⟨u.val, by omega⟩
  have before := (change l).mp (both l (.inr (Fin.ext (by simp [l]; omega))))
  have after := (change t).mp (both t (.inl (Fin.ext rfl)))
  rw [show positions d l = i-1 by simp [positions, l]; omega] at before
  rw [show positions d t = i from left] at after
  exact ⟨before, after⟩

end GroupOptimization.DeltaModularIP.Shared.Transfer

/-! # A relay along a single road link -/

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

open Console Border

theorem linkMove :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Timed Signal Wiring Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Unit C S T)
      (q : Fin n → C) (h : State (n+1)), path (road P q) → parity P q h →
      ∀ i j : Fin (n+1), (i.val+1 = j.val ∨ j.val+1 = i.val) →
        performs P (start P q) (fun _ _ ↦ relay h i j) := by
  intro n C S T _ P q h path parity i j adj
  have ne : i ≠ j := by omega
  have ends : ∃ t : Fin n, (t.castSucc = i ∧ t.succ = j) ∨
      (t.castSucc = j ∧ t.succ = i) := by
    rcases adj with ij | ji
    · exact ⟨⟨i.val, by omega⟩, .inl ⟨Fin.ext rfl, Fin.ext ij⟩⟩
    · exact ⟨⟨j.val, by omega⟩, .inr ⟨Fin.ext rfl, Fin.ext ji⟩⟩
  obtain ⟨t, ends⟩ := ends
  have hit : P.jump (.inl j) (q t) = 1 := by
    change (road P q).jump j t = 1
    rw [path, ite_eq_left (ends.elim (fun e ↦ .inr e.2.symm) (fun e ↦ .inl e.1.symm))]
  apply weaken (program P (start P q) (.inl j) (q t) hit)
  rintro x z a b ⟨same, zero⟩
  have ext : auxValue b = auxValue a := same (.inr ()) (by simp)
  have other (r) (diff : r ≠ j) : sites b r = sites a r := same (.inl r) (by simp [diff])
  refine ⟨ext, other i ne, ?_, ?_⟩
  · rw [onRoad P q path] at zero
    have extra : evaluate (P.jump ∘ Sum.inr) (extras b) (q t) =
        auxValue b * P.jump (.inr ()) (q t) := by
      simp [evaluate, auxValue, extras]
    rw [extra, ← parity t, ext] at zero
    have rule : ∀ x y p q z : ZMod 2, x + y + z * (p + q) = 0 →
        y = x + (p + q) * z ∧ x = y + (q + p) * z := by decide
    rcases ends with e | e
    · rw [e.1, e.2, other i ne] at zero
      exact (rule _ _ _ _ _ zero).1
    · rw [e.1, e.2, other i ne] at zero
      exact (rule _ _ _ _ _ zero).2
  · intro r off
    apply other
    unfold betweenSites at off
    omega

end GroupOptimization.DeltaModularIP.Shared.Transfer

/-! # Relaying a value along consecutive links -/

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

open Console

theorem alongOfLinks :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal Wiring Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
      (o : Offset (Rows n Unit) T) (h : State n),
      (∀ i j : Fin n, (i.val+1 = j.val ∨ j.val+1 = i.val) →
        performs P o (fun _ _ ↦ relay h i j)) → Relays P o h := by
  intro n C S T _ P o h links i j
  have dist : ∃ d : ℕ, i.val + d = j.val ∨ j.val + d = i.val :=
    ⟨j.val - i.val + (i.val - j.val), by omega⟩
  obtain ⟨d, gap⟩ := dist
  induction d generalizing i with
  | zero =>
    have eq : i = j := Fin.ext (by omega)
    subst j
    refine ⟨fun _ _ a ↦ a, Signal.identity P o, fun _ _ _ ↦ ⟨rfl, rfl, ?_, fun _ _ ↦ rfl⟩⟩
    simp [CharTwo.add_self_eq_zero]
  | succ d ih =>
    have step : ∃ k : Fin n, (i.val+1 = k.val ∨ k.val+1 = i.val) ∧
        (k.val + d = j.val ∨ j.val + d = k.val) := by
      rcases gap with gap | gap
      · exact ⟨⟨i.val+1, by omega⟩, .inl rfl, .inl (by dsimp; omega)⟩
      · exact ⟨⟨i.val-1, by omega⟩, .inr (by dsimp; omega), .inr (by dsimp; omega)⟩
    obtain ⟨k, adj, closer⟩ := step
    apply Console.weaken (Console.seq (links i k adj) (ih k closer))
    rintro _ _ a b ⟨c, ⟨ac, source, first, off⟩, cb, _, last, rest⟩
    refine ⟨cb.trans ac, ?_, ?_, ?_⟩
    · exact (rest i (by unfold betweenSites; omega)).trans source
    · rw [last, first, ac, add_assoc, ← add_mul, add_assoc (h i), ← add_assoc (h k),
        CharTwo.add_self_eq_zero, zero_add]
    · intro t outside
      unfold betweenSites at outside
      exact (rest t (by unfold betweenSites; omega)).trans (off t (by unfold betweenSites; omega))

end GroupOptimization.DeltaModularIP.Shared.Transfer

/-! # Accessing a slot through a terminal of the same parity -/

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

theorem access :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
      (o : Offset (Rows n Unit) T) (h : State n) (u : Shift n T) (i j : Fin n),
      Relays P o h → Terminal P o u i → h i = h j →
      performs P o (writeSlot u i j) ∧ performs P o (readSlot u i j) := by
  intro n C S T _ P o h u i j relays terminal matchParity
  constructor
  · apply Console.weaken (Console.seq (relays j i) terminal.load)
    rintro x z a b ⟨c, ⟨_, kept, sent, unchanged⟩, loaded, same⟩
    refine ⟨?_, (congrFun same j).trans kept, ?_⟩
    · simp [loaded, sent, matchParity, CharTwo.add_self_eq_zero]
    · intro t outside
      exact (congrFun same t).trans (unchanged t (fun e ↦ outside (Or.symm e)))
  · apply Console.weaken (Console.seq terminal.read (relays i j))
    rintro x z a b ⟨c, ⟨saved, got, off⟩, kept, _, sent, unchanged⟩
    refine ⟨kept.trans saved, ?_, ?_⟩
    · simp [sent, got, matchParity, CharTwo.add_self_eq_zero]
    · intro t outside
      apply (unchanged t outside).trans
      apply off
      unfold betweenSites at outside
      omega

end GroupOptimization.DeltaModularIP.Shared.Transfer

/-! # The singleton test on the infinite path -/

namespace GroupOptimization.DeltaModularIP.Shared.Transfer

theorem route :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Unit C S T)
      (q : Fin n → C) (h : State (n+1)), path (road P q) → parity P q h →
      Relays P (start P q) h := fun P q h hp par ↦ alongOfLinks P _ h (linkMove P q h hp par)

theorem implement :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
      (o : Offset (Rows n Unit) T) (h : State n) (u : Shift n T) (L : Slots n) (l r : Fin n),
      Relays P o h → Terminal P o u L.tip → ordered L l r → aligned L h →
        Operations (execute P o u L l r) (h L.near + h L.across) := implementOf access

theorem switchSignals :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Data (Rows n Unit) C S T)
      (o : Offset (Rows n Unit) T) (h : State n) (u : Shift n T) (L : Slots n) (l r : Fin n),
      Relays P o h → Terminal P o u L.tip → ordered L l r → aligned L h →
        ∃ i j a b, occupied l r i j ∧ occupied l r a b ∧ moves P o (exchanged l r i j a b) := switchOf implement sequence

theorem finiteSingle :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {S T : Type} [Fintype S] [Fintype T], ∃ b : ℕ, 4 ≤ b ∧
      ∀ {n : ℕ} {C : Type} (P : Board n Unit C S T) (q : Fin n → C) (h : State (n+1)),
        admissible P → path (road P q) → parity P q h → tight h → ∀ c i, room b i i →
          singletonAt P c i → flanked h i := finiteSingleOf Console.noSwap route node orient switchSignals

end GroupOptimization.DeltaModularIP.Shared.Transfer

namespace GroupOptimization.DeltaModularIP.Shared.Alignment

theorem singleTest : SingleTest := Transfer.singleTestOf Transfer.finiteSingle

end GroupOptimization.DeltaModularIP.Shared.Alignment
