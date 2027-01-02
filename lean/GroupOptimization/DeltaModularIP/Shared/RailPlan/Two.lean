import GroupOptimization.DeltaModularIP.Shared.Rails.Center
import GroupOptimization.DeltaModularIP.Shared.SquareTest.Faces

/-! # Local constraints and readings on a group of four items -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailPlan

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Spot (R : Type) := Fin 4 × R

def entry (D L : M → Bits R) (i : Spot M) (j : Spot R) :=
  if i.1 < j.1 then 0 else if i.1 = j.1 then D i.2 j.2 else L i.2 j.2

def signal [Fintype M] (D L : M → Bits R) (x : Bits (Spot M)) (j : Spot R) :=
  ∑ i, x i * entry D L i j

structure Plan (R M W : Type) (k : ℕ) where
  keep : W → Spot M
  support : Set (Spot M)
  start : Fin k → Spot R
  stop : Fin k → Spot R
  target : Fin 3 → Spot R
  encode : Bits W → Bits (Spot M)

def fits [Fintype M] (D L : M → Bits R) (u : Plan R M W k) (x : Bits (Spot M)) :=
  (∀ i ∉ u.support, x i = 0) ∧
    ∀ i, signal D L x (u.start i) = signal D L x (u.stop i)

structure Solves [Fintype M] (D L : M → Bits R) (u : Plan R M W k)
    (out : Bits W → Bits (Fin 3)) : Prop where
  stable : ∀ i a, L a (u.start i).2 = L a (u.stop i).2
  zero : u.encode 0 = 0
  includes : ∀ z, fits D L u (u.encode z)
  units : ∀ z, u.encode z ∘ u.keep = z
  unique : ∀ x, fits D L u x → u.encode (x ∘ u.keep) = x
  labels : ∀ z a, signal D L (u.encode z) (u.target a) = out z a

structure Located (T : R → R → Prop) (u : Plan R M W k) (a : R) : Prop where
  outputs : ∀ i, T (u.target i).2 a
  ties : ∀ i, T (u.start i).2 (u.stop i).2
  away : ∀ i, ¬T (u.start i).2 a
  apart : ∀ i j, i ≠ j → ¬T (u.start i).2 (u.start j).2
  distinct : ∀ i, (u.start i).1 ≠ (u.stop i).1

abbrev Upper (k : ℕ) := Plan (Fin 3) Bool Bool k
abbrev Lower (k : ℕ) := Plan Arm Unit Unit k

def colors (z : Bits Bool) : Bits (Fin 3) := ![z false,z true,z false + z true]

def stripe (z : Bits Unit) : Bits (Fin 3) := ![z (),0,z ()]

def upperPlan (T : Fin 3 → Fin 3 → Prop) (L : Bool → Bits (Fin 3)) (k : ℕ) :=
  ∃ (a : Fin 3) (u : Upper k), Located T u a ∧ Injective u.target ∧
    Solves Laminar.triple L u colors

end GroupOptimization.DeltaModularIP.Shared.RailPlan

end

/-! # Eliminating a bit on the separate track -/

namespace GroupOptimization.DeltaModularIP.Shared.RailPlan

open Relations Function Finset Laminar

namespace TwoTracks

abbrev Roles := Bool → Bits (Fin 3)

def marks (i : Bool) : Finset (Spot Bool) := {(0,i),(0,!i),(1,i)}

def live (i : Bool) (x : Bits (Spot Bool)) := ∀ t ∉ marks i, x t = 0

variable {i : Bool} {x : Bits (Spot Bool)}

theorem read (L : Roles) (hx : live i x) (s : Spot (Fin 3)) :
    signal triple L x s = x (0,i) * entry triple L (0,i) s +
      (x (0,!i) * entry triple L (0,!i) s + x (1,i) * entry triple L (1,i) s) := by
  unfold signal
  rw [← sum_subset (subset_univ (marks i)) (fun t _ out ↦ by rw [hx t out, zero_mul])]
  have ne : i ≠ !i := by cases i <;> decide
  simp [marks,ne]

theorem atZero (L : Roles) (hx : live i x) (a : Fin 3) :
    signal triple L x (0,a) = x (0,i)*triple i a +
      (x (0,!i)*triple (!i) a + x (1,i)*L i a) := by
  rw [read L hx]
  rfl

theorem atOne (L : Roles) (hx : live i x) (a : Fin 3) :
    signal triple L x (1,a) = x (1,i)*triple i a := by
  simp [read L hx,entry]

theorem stop (L : Roles) (i : Bool) (a : Fin 3) (ha : triple i a = 1) (t : ZMod 2) :
    ∃ h : Fin 4, 0 ≠ h ∧ ∀ x, live i x → signal triple L x (h,a) = x (1,i)*t := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) t with rfl | rfl
  · refine ⟨2,by decide,fun x hx ↦ ?_⟩
    simp [read L hx, entry, show (1 : Fin 4) < 2 by decide]
  · refine ⟨1,by decide,fun x hx ↦ ?_⟩
    rw [atOne L hx,ha]

def keep (i : Bool) (b : Bool) : Spot Bool := if b then (1,i) else (0,!i)

def encode (i : Bool) (u d : ZMod 2) (z : Bits Bool) : Bits (Spot Bool) := fun t ↦
  if t = (0,i) then z false*u + z true*d else
  if t = (0,!i) then z false else if t = (1,i) then z true else 0

theorem supported (i : Bool) (u d : ZMod 2) (z : Bits Bool) : live i (encode i u d z) := by
  intro t out
  simp [marks] at out
  simp [encode,out]

theorem recover (i : Bool) (u d : ZMod 2) (z : Bits Bool) :
    encode i u d z ∘ keep i = z := by
  funext b
  cases b <;> cases i <;> simp [encode,keep]

theorem determined (u d : ZMod 2) (hx : live i x)
    (pivot : x (0,i) = x (0,!i)*u + x (1,i)*d) :
    encode i u d (x ∘ keep i) = x := by
  funext t
  by_cases mem : t ∈ marks i
  · simp only [marks,mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact (show encode i u d (x ∘ keep i) (0,i) = _ from ite_eq_left rfl).trans pivot.symm
    · exact congrFun (recover i u d (x ∘ keep i)) false
    · exact congrFun (recover i u d (x ∘ keep i)) true
  exact (supported i u d _ t mem).trans (hx t mem).symm

theorem constraint (L : Roles) (a : Fin 3) (h : Fin 4) (d : ZMod 2)
    (ha : triple i a = 1) (hx : live i x)
    (endEq : signal triple L x (h,a) = x (1,i)*(L i a + d)) :
    signal triple L x (0,a) = signal triple L x (h,a) ↔
      x (0,i) = x (0,!i)*triple (!i) a + x (1,i)*d := by
  rw [atZero L hx, ha, mul_one, endEq, mul_add, add_comm (x (1,i)*L i a) (x (1,i)*d),
    ← add_assoc, add_left_inj]
  exact (by decide : ∀ s t u : ZMod 2, s + t = u ↔ s = t + u) _ _ _

def oriented (i : Bool) (a v w : Fin 3) :=
  triple i a = 1 ∧ triple i v = 0 ∧ triple (!i) v = 1 ∧
  triple i w = 1 ∧ triple (!i) a + triple (!i) w = 1

theorem targets (L : Roles) {a v w : Fin 3} (good : oriented i a v w) :
    let d := L i v + L i w + 1
    let enc := encode i (triple (!i) a) d
    ∃ r s, ((r = v ∧ s = w) ∨ (r = w ∧ s = v)) ∧ ∀ z,
      signal triple L (enc z) (0,r) = z false ∧
      signal triple L (enc z) (0,s) = z false + z true := by
  intro d enc
  obtain ⟨_,iv,tv,iw,tw⟩ := good
  have value (z : Bits Bool) (c : Fin 3) :
      signal triple L (enc z) (0,c) =
        (z false*triple (!i) a + z true*d)*triple i c +
        (z false*triple (!i) c + z true*L i c) := by
    have kept := recover i (triple (!i) a) d z
    have first : enc z (0,!i) = z false := congrFun kept false
    have second : enc z (1,i) = z true := congrFun kept true
    have pivot : enc z (0,i) = z false*triple (!i) a + z true*d := ite_eq_left rfl
    rw [atZero L (show live i (enc z) from supported _ _ _ _),first,second,pivot]
  have left (z : Bits Bool) : signal triple L (enc z) (0,v) = z false + z true*L i v := by
    simp [value,iv,tv]
  have right (z : Bits Bool) : signal triple L (enc z) (0,w) = z false + z true*(L i v + 1) := by
    rw [value,iw,mul_one,add_add_add_comm,← mul_add,← mul_add,tw,mul_one]
    rw [show d + L i w = L i v + 1 from
      (by decide : ∀ x y : ZMod 2, x+y+1+y = x+1) _ _]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (L i v) with eq | eq
  · refine ⟨v,w,.inl ⟨rfl,rfl⟩,fun z ↦ ?_⟩
    simp [left,right,eq]
  · refine ⟨w,v,.inr ⟨rfl,rfl⟩,fun z ↦ ?_⟩
    simp [left,right,eq, CharTwo.add_self_eq_zero]

theorem orderedCase {T : Fin 3 → Fin 3 → Prop} (L : Roles) (eq : Equivalence T)
    {a v w : Fin 3} (ne : v ≠ w) (tied : T v w) (away : ¬T a v)
    (good : oriented i a v w) : upperPlan T L 1 := by
  let d := L i v + L i w + 1
  let enc := encode i (triple (!i) a) d
  obtain ⟨h,nh,last⟩ := stop L i a good.1 (L i a + d)
  obtain ⟨r,s,order,readings⟩ := targets L good
  have info : T r v ∧ T s v ∧ r ≠ s := by
    rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨eq.refl _,eq.symm tied,ne⟩
    · exact ⟨eq.symm tied,eq.refl _,ne.symm⟩
  let plan : Upper 1 := ⟨keep i,↑(marks i),fun _ ↦ (0,a),fun _ ↦ (h,a),
    ![(0,r),(1,w),(0,s)],enc⟩
  refine ⟨v,plan,?_,?_,?_⟩
  · refine ⟨?_,fun _ ↦ eq.refl a,fun _ ↦ away,
      fun u t notEq ↦ (notEq (Subsingleton.elim _ _)).elim,fun _ ↦ nh⟩
    intro b
    fin_cases b
    · exact info.1
    · exact eq.symm tied
    · exact info.2.1
  · intro b c same
    fin_cases b <;> fin_cases c <;> simp [plan,info.2.2,info.2.2.symm] at same ⊢
  refine ⟨fun _ _ ↦ rfl, ?_, ?_, recover i _ _, ?_, ?_⟩
  · change enc 0 = 0
    funext b
    simp [enc,encode]
  · intro z
    have hx : live i (enc z) := supported _ _ _ _
    refine ⟨hx,fun _ ↦ (constraint L a h d good.1 hx (last _ hx)).mpr ?_⟩
    have first : enc z (0,!i) = z false := congrFun (recover i _ _ z) false
    have second : enc z (1,i) = z true := congrFun (recover i _ _ z) true
    rw [first,second]
    exact ite_eq_left rfl
  · rintro x ⟨hx,matchAt⟩
    exact determined _ _ hx ((constraint L a h d good.1 hx (last _ hx)).mp (matchAt 0))
  · intro z b
    fin_cases b
    · exact (readings z).1
    · change signal triple L (enc z) (1,w) = z true
      rw [atOne L (show live i (enc z) from supported _ _ _ _),good.2.2.2.1,mul_one]
      exact congrFun (recover i _ _ z) true
    · exact (readings z).2

end TwoTracks

open TwoTracks

theorem two :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block PairRepair CyclicTest SquareTest Records Rails in
    ∀ (T : Fin 3 → Fin 3 → Prop) (L : Bool → Bits (Fin 3)), Equivalence T →
      ∀ (v w a : Fin 3), v ≠ w → T v w → ¬T a v → upperPlan T L 1 := by
  intro T L eq v w a ne tied away
  have av : a ≠ v := fun h ↦ away (h ▸ eq.refl _)
  have aw : ¬ T a w := fun h ↦ away (eq.trans h (eq.symm tied))
  have diff : a ≠ w := fun h ↦ aw (h ▸ eq.refl _)
  have choose : ∀ x y z : Fin 3, x ≠ y → z ≠ x → z ≠ y →
      ∃ i, oriented i z x y ∨ oriented i z y x := by
    intro x y z
    unfold oriented
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  obtain ⟨i,good|good⟩ := choose v w a ne av diff
  · exact orderedCase L eq ne tied away good
  · exact orderedCase L eq ne.symm (eq.symm tied) aw good

end GroupOptimization.DeltaModularIP.Shared.RailPlan

/-! # Two pivots on distinct tracks and three readings on the remaining track -/

namespace GroupOptimization.DeltaModularIP.Shared.RailPlan

open Relations

namespace ThreeTracks

private abbrev K := ZMod 2
private abbrev Table := Bool → Bits (Fin 3)

private def keep : Bool → Spot Bool := fun b ↦ if b then (2,true) else (1,false)

private def support : Set (Spot Bool) :=
  {(0,false),(0,true),(1,false),(2,true)}

private def pack (a b x y : K) : Bits (Spot Bool) := fun i ↦
  ![fun c ↦ if c then b else a, fun c ↦ if c then 0 else x,
    fun c ↦ if c then y else 0, fun _ ↦ 0] i.1 i.2

private theorem packEq (w : Bits (Spot Bool)) (off : ∀ i ∉ support, w i = 0) :
    pack (w (0,false)) (w (0,true)) (w (1,false)) (w (2,true)) = w := by
  funext ⟨i,c⟩
  fin_cases i <;> cases c <;> first | rfl | exact (off _ (by simp [support])).symm

private theorem packOff (a b x y : K) : ∀ i ∉ support, pack a b x y i = 0 := by
  rintro ⟨i,c⟩ off
  fin_cases i <;> cases c <;> first | rfl | exact (off (by simp [support])).elim

-- Moving a stop away from the empty fourth item toggles one coefficient.
-- Choose the first stop to make the x coefficient of reading (0,2) equal
-- to one, then the second to make its y coefficient equal to 1 + L true 2.
private def delta (L : Table) := 1 + L false 0 + L false 1 - L false 2
private def eps (L : Table) := 1 + L true 0 + L true 1 - delta L * L true 0
private def high (L : Table) : Fin 4 := if delta L = 1 then 1 else 3
private def low (L : Table) : Fin 4 := if eps L = 1 then 2 else 3

-- Solve the two ties for the marks in item zero, leaving x and y free.
private def pivotA (L : Table) (x y : K) :=
  delta L * (x + y * L true 0) - (x * L false 0 + y * L true 0)

private def pivotB (L : Table) (x y : K) :=
  eps L * y - (x * L false 1 + y * L true 1)

private def plan (L : Table) : Upper 2 where
  keep := keep
  support := support
  start := ![(0,0),(0,1)]
  stop := ![(high L,0),(low L,1)]
  target := if L true 2 = 1 then ![(0,2),(2,2),(1,2)] else ![(1,2),(2,2),(0,2)]
  encode z := pack (pivotA L (z false) (z true)) (pivotB L (z false) (z true)) (z false) (z true)

private theorem bit (u : K) : u = 1 ∨ u = 0 := (by decide : ∀ s : K, s = 1 ∨ s = 0) u

private theorem reads (L : Table) (a b x y : K) :
    let f := signal Laminar.triple L (pack a b x y)
    f (0,0) = a + (x * L false 0 + y * L true 0) ∧
    f (0,1) = b + (x * L false 1 + y * L true 1) ∧
    f (high L,0) = delta L * (x + y * L true 0) ∧
    f (low L,1) = eps L * y ∧
    f (0,2) = a + b + (x * L false 2 + y * L true 2) ∧
    f (1,2) = x + y * L true 2 ∧ f (2,2) = y := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  case refine_3 =>
    rcases bit (delta L) with h|h <;>
      simp [high,h,signal,Fintype.sum_prod_type,Fin.sum_univ_succ,
        entry,pack,Laminar.triple]
  case refine_4 =>
    rcases bit (eps L) with h|h <;>
      simp [low,h,signal,Fintype.sum_prod_type,Fin.sum_univ_succ,
        entry,pack,Laminar.triple]
  all_goals
    simp [signal,Fintype.sum_prod_type,Fin.sum_univ_succ,entry,pack,Laminar.triple]
  exact add_comm b a

private theorem fitsPack (L : Table) (a b x y : K) :
    fits Laminar.triple L (plan L) (pack a b x y) ↔
    pivotA L x y = a ∧ pivotB L x y = b := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := reads L a b x y
  constructor
  · intro fit
    have e₀ := fit.2 0
    have e₁ := fit.2 1
    simp only [plan,Matrix.cons_val_zero,Matrix.cons_val_one,h₀,h₁,h₂,h₃] at e₀ e₁
    exact ⟨sub_eq_iff_eq_add.mpr e₀.symm,sub_eq_iff_eq_add.mpr e₁.symm⟩
  · rintro ⟨ra,rb⟩
    refine ⟨packOff _ _ _ _,?_⟩
    intro i
    fin_cases i
    · exact h₀.trans ((sub_eq_iff_eq_add.mp ra).symm.trans h₂.symm)
    · exact h₁.trans ((sub_eq_iff_eq_add.mp rb).symm.trans h₃.symm)

private theorem output (L : Table) (z : Bits Bool) (i : Fin 3) :
    signal Laminar.triple L ((plan L).encode z) ((plan L).target i) = colors z i := by
  let x := z false
  let y := z true
  obtain ⟨_,_,_,_,first,next,last⟩ := reads L (pivotA L x y) (pivotB L x y) x y
  have sum : pivotA L x y + pivotB L x y + (x * L false 2 + y * L true 2) =
      x + y * (1 + L true 2) := by
    unfold pivotA pivotB eps delta
    ring
  rw [sum] at first
  change signal Laminar.triple L (pack (pivotA L x y) (pivotB L x y) x y) _ = _
  rcases bit (L true 2) with h | h
  · simp [h,show (1 : K) + 1 = 0 by decide] at first next
    simp only [plan,h,ite_true]
    fin_cases i
    · exact first
    · exact last
    · exact next
  · simp [h] at first next
    simp only [plan,h,zero_ne_one,ite_false]
    fin_cases i
    · exact next
    · exact last
    · exact first

private theorem solved (L : Table) : Solves Laminar.triple L (plan L) colors := by
  constructor
  · intro i a
    fin_cases i <;> rfl
  · change pack (pivotA L 0 0) (pivotB L 0 0) 0 0 = 0
    simp [pivotA,pivotB]
    exact packEq 0 (fun _ _ ↦ rfl)
  · intro z
    exact (fitsPack L _ _ _ _).mpr ⟨rfl,rfl⟩
  · intro z
    funext i
    cases i <;> rfl
  · intro w fit
    have eq := packEq w fit.1
    rw [← eq] at fit
    obtain ⟨a,b⟩ := (fitsPack L _ _ _ _).mp fit
    change pack (pivotA L (w (1,false)) (w (2,true))) (pivotB L (w (1,false)) (w (2,true)))
      (w (1,false)) (w (2,true)) = w
    rw [a,b,eq]
  · exact output L

end ThreeTracks

open ThreeTracks

theorem three :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair CyclicTest SquareTest Records Rails in
    ∀ (T : Fin 3 → Fin 3 → Prop) (L : Bool → Bits (Fin 3)),
      (∀ a b, T a b ↔ a = b) → upperPlan T L 2 := by
  intro T L eq
  refine ⟨2,plan L,?_,?_,solved L⟩
  · constructor
    · intro i
      apply (eq _ _).mpr
      fin_cases i <;> simp [plan] <;> split <;> rfl
    · intro i
      apply (eq _ _).mpr
      fin_cases i <;> rfl
    · intro i
      rw [eq]
      simp only [plan]
      fin_cases i <;> decide
    · intro i j ne
      rw [eq]
      simp only [plan]
      fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | decide
    · intro i
      fin_cases i <;> simp [plan,high,low] <;> split <;> decide
  · simp only [plan]
    split <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

end GroupOptimization.DeltaModularIP.Shared.RailPlan

/-! # Choosing the middle zero between two ones -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailPlan

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

def bits (a : Fin 3) : ZMod 2 := ![1,0,1] a

def changes {m n : ℕ} (g : Fin m → Gap n) (r : Fin m → Bits Bool) :=
  ∃ u : Fin 3 → Fin m × Bool, StrictMono (fun i ↦ tip (g (u i).1) (u i).2) ∧
    ∀ i, r (u i).1 (u i).2 = bits i

def axis (T : Arm → Arm → Prop) (a b : Fin 3) := T (a,false) (b,false)

structure Positions (g : Fin 4 → Fin 3 → Gap n) (D L : Bits Arm) : Prop where
  rows : ∀ i, Injective (g i)
  apart : ∀ i j, i ≠ j → ∀ a b, ends g i a ≠ ends g j b
  consistent : ∀ i a b, ends g i a = ends g i b → D a = D b ∧ L a = L b

def see (g : Fin 4 → Fin 3 → Gap n) (x : Spot Arm) := ends g x.1 x.2

def lowerPlan (T : Arm → Arm → Prop) (a : Fin 3) (D L : Bits Arm)
    (g : Fin 4 → Fin 3 → Gap n) (k : ℕ) :=
  ∃ u : Lower k, Located T u (a,false) ∧ StrictMono (see g ∘ u.target) ∧
    Solves (fun _ ↦ D) (fun _ ↦ L) u stripe

end GroupOptimization.DeltaModularIP.Shared.RailPlan

end

/-! # Equal lower differences and the choice of a track -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailPlan

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

structure Setting (T : Arm → Arm → Prop) (a : Fin 3) (k : ℕ) where
  small : k ≤ 2
  pins : Fin k → Fin 3
  other : ∀ i, ¬axis T (pins i) a
  split : ∀ i j, i ≠ j → ¬axis T (pins i) (pins j)
  gap : Fin 3 → Spot (Fin 3)
  distinct : Injective gap
  early : ∀ i, (gap i).1.val ≤ k
  same : ∀ i, axis T (gap i).2 a

def selects (D L : Bits Arm) (k : ℕ) (f : Fin k → Fin 3) (u v : Fin k → Bool) :=
  ∀ i, D (f i,u i) = 1 ∧ D (f i,v i) = 1 + L (f i,u i)

def chain (k : ℕ) (bound : k ≤ 2) (f : Fin k → Fin 3) (u v : Fin k → Bool)
    (target : Fin 3 → Spot Arm) : Lower k where
  keep := fun _ ↦ (0,())
  support := {i | i.1.val ≤ k}
  start := fun i ↦ (⟨i.val,by omega⟩,f i,u i)
  stop := fun i ↦ (⟨i.val+1,by omega⟩,f i,v i)
  target := target
  encode := fun z i ↦ if i.1.val ≤ k then z () else 0

def word (D L : Bits Arm) (k : ℕ) :=
  signal (fun _ : Unit ↦ D) (fun _ ↦ L)
    (fun i ↦ if i.1.val ≤ k then 1 else 0)

end GroupOptimization.DeltaModularIP.Shared.RailPlan

end

/-! # Two occurrences of the same change give an ordered stripe -/

namespace GroupOptimization.DeltaModularIP.Shared.RailPlan

open Relations Records SquareTest Function

private theorem consecutive {n : ℕ} (g : Gap n) :
    (tip g true).val = (tip g false).val + 1 := by
  simp [tip,(rimLabels.2 _ _).2.2,Nat.add_assoc]

private theorem strictThree {n : ℕ} (f : Fin 3 → Rim n)
    (left : f 0 < f 1) (right : f 1 < f 2) : StrictMono f := by
  intro i j lt
  fin_cases i <;> fin_cases j <;>
    first | exact left | exact right | exact left.trans right | exact ((by decide : ¬ _) lt).elim

theorem twice :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block PairRepair CyclicTest Rails in
    ∀ {n : ℕ} (g : Fin 2 → Gap n) (r : Bits Bool), (∀ a b, tip (g 0) a ≠ tip (g 1) b) →
      r false ≠ r true → changes g (fun _ ↦ r) := by
  intro n g r dis ne
  have step (i : Fin 2) : tip (g i) false < tip (g i) true := by
    exact Fin.lt_def.mpr ((Nat.lt_succ_self _).trans_eq (consecutive (g i)).symm)
  have ordered : ∃ i j : Fin 2, tip (g i) true < tip (g j) false := by
    have l := consecutive (g 0)
    have u := consecutive (g 1)
    have ff := mt Fin.ext (dis false false)
    have ft := mt Fin.ext (dis false true)
    have tf := mt Fin.ext (dis true false)
    by_cases first : (tip (g 0) true).val < (tip (g 1) false).val
    · exact ⟨0,1,first⟩
    exact ⟨1,0,Fin.lt_def.mpr (by omega)⟩
  obtain ⟨i,j,between⟩ := ordered
  have casesBit : ∀ x y : ZMod 2, x ≠ y → (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by decide
  rcases casesBit _ _ ne with ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨![(i,false),(i,true),(j,false)], strictThree _ (step i) between, ?_⟩
    intro k
    fin_cases k
    · exact a
    · exact b
    · exact a
  · refine ⟨![(i,true),(j,false),(j,true)], strictThree _ between (step j), ?_⟩
    intro k
    fin_cases k
    · exact b
    · exact a
    · exact b

theorem unequal :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block PairRepair CyclicTest Rails in
    ∀ {n : ℕ} (T : Arm → Arm → Prop) (a : Fin 3) (D L : Bits Arm)
      (g : Fin 4 → Fin 3 → Gap n), Positions g D L → (∀ x, T (a,x) (a,false)) →
      derivativeAt L a ≠ 0 → lowerPlan T a D L g 0 := by
  intro n T a D L g pos tied change
  let f : Fin 2 → Fin 4 := fun i ↦ ⟨i.val,by omega⟩
  have dis (x y) : tip (g (f 0) a) x ≠ tip (g (f 1) a) y :=
    pos.apart (f 0) (f 1) (by decide) (a,x) (a,y)
  have ne : L (a,false) ≠ L (a,true) := by
    intro eq
    exact change (by rw [derivativeAt,eq,CharTwo.add_self_eq_zero])
  obtain ⟨u,ordered,values⟩ := twice (fun i ↦ g (f i) a) (fun b ↦ L (a,b)) dis ne
  let plan : Lower 0 :=
    ⟨fun _ ↦ (2,()),{(2,())},Fin.elim0,Fin.elim0,
      fun i ↦ (f (u i).1,(a,(u i).2)),fun z j ↦ if j = (2,()) then z () else 0⟩
  refine ⟨plan,⟨fun i ↦ tied _,fun i ↦ i.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0,
    fun i ↦ i.elim0⟩,ordered,⟨fun i ↦ i.elim0,?_,?_,?_,?_,?_⟩⟩
  · funext j
    simp [plan]
  · intro z
    exact ⟨fun j out ↦ ite_eq_right out,fun i ↦ i.elim0⟩
  · intro z
    funext j
    cases j
    rfl
  · intro x fitsX
    funext j
    by_cases eq : j = (2,())
    · subst j
      rfl
    simp [plan, eq, fitsX.1 j eq]
  · intro z i
    have lt : f (u i).1 < 2 := (u i).1.isLt
    have read : entry (fun _ : Unit ↦ D) (fun _ ↦ L) (2,()) (plan.target i) = bits i := by
      simp [plan,entry,not_lt.mpr lt.le,lt.ne',values i]
    have stripeVal : z () * bits i = stripe z i := by
      fin_cases i <;> simp [bits,stripe]
    rw [signal, Finset.sum_eq_single_of_mem (2,()) (Finset.mem_univ _)]
    · rw [read]
      exact stripeVal
    intro j _ nj
    simp [plan,nj]

end GroupOptimization.DeltaModularIP.Shared.RailPlan

/-! # Tying the chosen marks and orienting the second track -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailPlan

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

private theorem covers {v : Bits Arm} {a : Fin 3} (h : derivativeAt v a ≠ 0)
    (x : ZMod 2) : ∃ b, v (a,b) = x := by
  have exhaustive : ∀ a b c : ZMod 2, a + b ≠ 0 → a = c ∨ b = c := by decide
  rcases exhaustive _ _ x h with hit | hit
  · exact ⟨false,hit⟩
  · exact ⟨true,hit⟩

theorem equalOf (target : (
    ∀ {n k : ℕ} {T : Arm → Arm → Prop} {a : Fin 3} (_q : Setting T a k) (D L : Bits Arm)
      (g : Fin 4 → Fin 3 → Gap n), Positions g D L →
      (∀ b, derivativeAt D b ≠ 0) → (∀ b, derivativeAt L b = 0) →
      ∃ t : Fin 3 → Spot Arm, StrictMono (see g ∘ t) ∧ (∀ i, axis T (t i).2.1 a) ∧
        ∀ i, word D L k (t i) = bits i)) (pin : (
    ∀ {k : ℕ} (bound : k ≤ 2) (D L : Bits Arm), (∀ a, derivativeAt L a = 0) →
      ∀ (f : Fin k → Fin 3) (u v : Fin k → Bool) (target : Fin 3 → Spot Arm),
      selects D L k f u v → (∀ i, word D L k (target i) = bits i) →
        Solves (fun _ ↦ D) (fun _ ↦ L) (chain k bound f u v target) stripe)) :
    ∀ {n k : ℕ} {T : Arm → Arm → Prop} {a : Fin 3}, Equivalence T →
      (∀ b x, T (b,x) (b,false)) → Setting T a k →
      ∀ (D L : Bits Arm) (g : Fin 4 → Fin 3 → Gap n), Positions g D L →
      (∀ b, derivativeAt D b ≠ 0) → (∀ b, derivativeAt L b = 0) → lowerPlan T a D L g k := by
  intro n k T a eq close q D L g pos hd hl
  obtain ⟨t,ord,same,reads⟩ := target q D L g pos hd hl
  choose u hu using fun i ↦ covers (hd (q.pins i)) 1
  choose v hv using fun i ↦ covers (hd (q.pins i)) (1 + L (q.pins i, u i))
  refine ⟨chain k q.small q.pins u v t, ?_,ord,
    pin q.small D L hl q.pins u v t (fun i ↦ ⟨hu i,hv i⟩) reads⟩
  constructor
  · exact fun i ↦ eq.trans (close (t i).2.1 (t i).2.2) (same i)
  · exact fun i ↦ eq.trans (close _ (u i)) (eq.symm (close _ (v i)))
  · exact fun i h ↦ q.other i (eq.trans (eq.symm (close _ (u i))) h)
  · exact fun i j d h ↦ q.split i j d
      (eq.trans (eq.symm (close _ (u i))) (eq.trans h (close _ (u j))))
  · intro i h
    have e : i.val = i.val + 1 := congrArg Fin.val h
    omega

private theorem diff_eq (f g : Bits Arm) (a : Fin 3) :
    derivativeAt (f-g) a = derivativeAt f a - derivativeAt g a := by
  simp [derivativeAt]
  abel

theorem bottomOf (pick : (
    ∀ (T : Arm → Arm → Prop), Equivalence T → ∃ a k, Nonempty (Setting T a k))) (steady : (
    ∀ {n k : ℕ} {T : Arm → Arm → Prop} {a : Fin 3}, Equivalence T →
      (∀ b x, T (b,x) (b,false)) → Setting T a k →
      ∀ (D L : Bits Arm) (g : Fin 4 → Fin 3 → Gap n), Positions g D L →
      (∀ b, derivativeAt D b ≠ 0) → (∀ b, derivativeAt L b = 0) → lowerPlan T a D L g k)) (flip : (
    ∀ {n : ℕ} (T : Arm → Arm → Prop) (a : Fin 3) (D L : Bits Arm)
      (g : Fin 4 → Fin 3 → Gap n), Positions g D L → (∀ x, T (a,x) (a,false)) →
      derivativeAt L a ≠ 0 → lowerPlan T a D L g 0)) :
    ∀ (T : Arm → Arm → Prop) (D H L : Bits Arm), Equivalence T →
      (∀ b x, T (b,x) (b,false)) → (∀ b, derivativeAt D b ≠ derivativeAt H b) →
      ∃ a k, ∀ (rev : Bool) {n : ℕ} (g : Fin 4 → Fin 3 → Gap n),
        let d := D - (if rev then L else H)
        Positions g d (L - H) → lowerPlan T a d (L - H) g k := by
  intro T D H L eq close diag
  by_cases same : ∀ b, derivativeAt (L - H) b = 0
  · obtain ⟨a,k,⟨q⟩⟩ := pick T eq
    refine ⟨a,k,?_⟩
    intro rev n g d pos
    refine steady eq close q d (L-H) g pos (fun b ↦ ?_) same
    rw [show d = D - (if rev then L else H) from rfl, diff_eq,sub_ne_zero]
    have e : derivativeAt L b = derivativeAt H b := sub_eq_zero.mp
      ((diff_eq _ _ b).symm.trans (same b))
    cases rev <;> simpa [e] using diag b
  push Not at same
  obtain ⟨a,change⟩ := same
  refine ⟨a,0,?_⟩
  intro rev n g d pos
  exact flip T a d _ g pos (close a) change

end GroupOptimization.DeltaModularIP.Shared.RailPlan

end

/-! # A group with all three roles on the same track -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailPlan

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

def straight : Upper 0 where
  keep := fun i ↦ (0,i)
  support := {i | i.1 = 0}
  start := Fin.elim0
  stop := Fin.elim0
  target := fun i ↦ (0,i)
  encode := fun z i ↦ if i.1 = 0 then z i.2 else 0

theorem one :
    ∀ (T : Fin 3 → Fin 3 → Prop) (L : Bool → Bits (Fin 3)),
      (∀ a b, T a b) → upperPlan T L 0 := by
  intro T L all
  refine ⟨0,straight,⟨fun i ↦ all _ _,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩,fun _ _ e ↦ congrArg Prod.snd e,
    fun i ↦ Fin.elim0 i,?_,?_,?_,?_,?_⟩
  · funext i
    simp [straight]
  · exact fun z ↦ ⟨fun i hi ↦ ite_eq_right hi,fun i ↦ Fin.elim0 i⟩
  · intro z
    funext i
    simp [straight]
  · rintro x ⟨hs,-⟩
    funext ⟨i,a⟩
    by_cases h : i = 0
    · simp [straight,h]
    · exact (ite_eq_right h).trans (hs (i,a) h).symm
  · intro z a
    fin_cases a <;>
      simp [signal,straight,Fintype.sum_prod_type,
        entry,Laminar.triple,colors,add_comm]

theorem topOf (onOne : (
    ∀ (T : Fin 3 → Fin 3 → Prop) (L : Bool → Bits (Fin 3)),
      (∀ a b, T a b) → upperPlan T L 0)) (onTwo : (
    ∀ (T : Fin 3 → Fin 3 → Prop) (L : Bool → Bits (Fin 3)), Equivalence T →
      ∀ (v w a : Fin 3), v ≠ w → T v w → ¬T a v → upperPlan T L 1)) (onThree : (
    ∀ (T : Fin 3 → Fin 3 → Prop) (L : Bool → Bits (Fin 3)),
      (∀ a b, T a b ↔ a = b) → upperPlan T L 2)) :
    ∀ (T : Fin 3 → Fin 3 → Prop) (L : Bool → Bits (Fin 3)), Equivalence T →
      ∃ k, upperPlan T L k := by
  intro T L ht
  by_cases all : ∀ a b, T a b
  · exact ⟨_,onOne T L all⟩
  by_cases separate : ∀ a b, T a b → a = b
  · exact ⟨_,onThree T L fun a b ↦ ⟨separate _ _,fun e ↦ e ▸ ht.refl _⟩⟩
  push Not at separate
  obtain ⟨v,w,vw,diff⟩ := separate
  have distant : ∃ a, ¬T a v := by
    by_contra! c
    exact all fun a b ↦ ht.trans (c a) (ht.symm (c b))
  obtain ⟨a,av⟩ := distant
  exact ⟨_,onTwo T L ht v w a diff vw av⟩

end GroupOptimization.DeltaModularIP.Shared.RailPlan

end

/-! # Selecting three ordered positions from the changes of the chain word -/

namespace GroupOptimization.DeltaModularIP.Shared.RailPlan

open Relations Records Function Finset

variable {n k : ℕ} {D L : Bits Arm} {g : Fin 4 → Fin 3 → Gap n}

private theorem jump (low : ∀ a, derivativeAt L a = 0) (i : Fin 4)
    (early : i.val ≤ k) (a : Fin 3) :
    word D L k (i,a,false) + word D L k (i,a,true) = derivativeAt D a := by
  unfold word signal
  rw [← sum_add_distrib, sum_eq_single_of_mem (i,()) (mem_univ _)]
  · simp [entry,early,derivativeAt]
  rintro ⟨j,⟨⟩⟩ _ ne
  have diff : j ≠ i := fun eq ↦ ne (by rw [eq])
  rw [← mul_add]
  by_cases lt : j < i
  · simp [entry,lt]
  · have zero : L (a,false) + L (a,true) = 0 := low a
    simp [entry,lt,diff,zero]

private theorem consistent (pos : Positions g D L) (i j : Fin 4) (a b : Arm)
    (eq : ends g i a = ends g j b) : word D L k (i,a) = word D L k (j,b) := by
  have same : i = j := by_contra fun ne ↦ pos.apart i j ne a b eq
  subst j
  obtain ⟨d,l⟩ := pos.consistent i a b eq
  unfold word signal
  apply sum_congr rfl
  intro t _
  simp [entry,d,l]

theorem targetOf (alt : (
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block PairRepair CyclicTest SquareTest Rails in
    ∀ {n : ℕ} (g : Fin 3 → Gap n) (r : Fin 3 → Bits Bool), Injective g →
      (∀ i, r i false ≠ r i true) →
      (∀ i j a b, tip (g i) a = tip (g j) b → r i a = r j b) → changes g r)) :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block PairRepair CyclicTest SquareTest Rails in
    ∀ {n k : ℕ} {T : Arm → Arm → Prop} {a : Fin 3} (_q : Setting T a k) (D L : Bits Arm)
      (g : Fin 4 → Fin 3 → Gap n), Positions g D L →
      (∀ b, derivativeAt D b ≠ 0) → (∀ b, derivativeAt L b = 0) →
      ∃ t : Fin 3 → Spot Arm, StrictMono (see g ∘ t) ∧ (∀ i, axis T (t i).2.1 a) ∧
        ∀ i, word D L k (t i) = bits i := by
  intro n k T a q D L g pos high low
  let gap := fun i ↦ g (q.gap i).1 (q.gap i).2
  let t : Fin 3 → Bool → Spot Arm := fun i b ↦ ((q.gap i).1, (q.gap i).2, b)
  let r := fun i b ↦ word D L k (t i b)
  have inj : Injective gap := by
    intro i j eq
    have same : (q.gap i).1 = (q.gap j).1 := by_contra fun ne ↦
      pos.apart _ _ ne ((q.gap i).2,false) ((q.gap j).2,false)
        (congrArg (fun u ↦ tip u false) eq)
    apply q.distinct
    refine Prod.ext same (pos.rows (q.gap j).1 ?_)
    unfold gap at eq
    rwa [same] at eq
  have flip (i) : r i false ≠ r i true := by
    intro eq
    have sum : r i false + r i true = derivativeAt D (q.gap i).2 :=
      jump low _ (q.early i) _
    exact high _ (by rw [← sum,eq,CharTwo.add_self_eq_zero])
  obtain ⟨u,order,values⟩ := alt gap r inj flip (fun i j b c eq ↦
    consistent pos _ _ ((q.gap i).2,b) ((q.gap j).2,c) eq)
  exact ⟨fun i ↦ t (u i).1 (u i).2,order,fun i ↦ q.same (u i).1,values⟩

end GroupOptimization.DeltaModularIP.Shared.RailPlan

/-! # Alternating readings on three changed gaps -/

namespace GroupOptimization.DeltaModularIP.Shared.RailPlan

open Finset Function Records SquareTest

private theorem bounds {n : ℕ} (w : Gap n) (t : Bool) :
    (tip w false).val ≤ (tip w t).val ∧ (tip w t).val ≤ (tip w false).val + 1 := by
  cases t
  · simp
  · change (slot w.1 w.2.castSucc).val ≤ (slot w.1 w.2.succ).val ∧
      (slot w.1 w.2.succ).val ≤ (slot w.1 w.2.castSucc).val + 1
    rw [(rimLabels.2 w.1 w.2.castSucc).2.2, (rimLabels.2 w.1 w.2.succ).2.2]
    simp [Nat.add_assoc]

theorem alternate :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Block PairRepair CyclicTest Rails in
    ∀ {n : ℕ} (g : Fin 3 → Gap n) (r : Fin 3 → Bits Bool), Injective g →
      (∀ i, r i false ≠ r i true) →
      (∀ i j a b, tip (g i) a = tip (g j) b → r i a = r j b) → changes g r := by
  intro n g r distinct change consistent
  let f (i : Fin 3) := tip (g i) false
  have inj : Injective f := by
    intro i j eq
    apply distinct
    simpa [f, tip, slot, Prod.ext_iff] using eq
  let s := univ.image f
  have size : s.card = 3 := by simp [s, card_image_of_injective _ inj]
  let e := s.orderEmbOfFin size
  have ex (i : Fin 3) : ∃ j, f j = e i := by
    obtain ⟨j, _, hj⟩ := mem_image.mp (s.orderEmbOfFin_mem size i)
    exact ⟨j, hj⟩
  choose a ha using ex
  have pick (i : Fin 3) : ∃ t, r (a i) t = bits i := by
    rcases (by decide : ∀ x y z : ZMod 2, x ≠ y → x = z ∨ y = z) _ _ (bits i)
      (change (a i)) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  choose b hb using pick
  refine ⟨fun i ↦ (a i, b i), ?_, hb⟩
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  apply lt_of_le_of_ne
  · have lt := e.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    rw [← ha _, ← ha _] at lt
    exact Fin.le_def.mpr ((bounds _ _).2.trans
      (Nat.le_trans (Fin.lt_def.mp lt) (bounds _ _).1))
  · intro eq
    have bad := consistent _ _ _ _ eq
    change r (a i.castSucc) (b i.castSucc) = r (a i.succ) (b i.succ) at bad
    rw [hb, hb] at bad
    exact (by decide : ∀ j : Fin 2, bits j.castSucc ≠ bits j.succ) i bad

end GroupOptimization.DeltaModularIP.Shared.RailPlan

/-! # Allocating three occurrences and the unused tracks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailPlan

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

theorem settingExists :
    ∀ (T : Arm → Arm → Prop), Equivalence T → ∃ a k, Nonempty (Setting T a k) := by
  intro T eq
  by_cases crowded : ∃ a b, a ≠ b ∧ axis T a b
  · obtain ⟨a,b,diff,same⟩ := crowded
    by_cases single : ∀ c, axis T c a
    · refine ⟨a,0,⟨⟨by decide,Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,
        fun i ↦ (0,i),fun i j e ↦ congrArg Prod.snd e,fun i ↦ le_rfl,fun i ↦ single i⟩⟩⟩
    push Not at single
    obtain ⟨c,away⟩ := single
    refine ⟨a,1,⟨⟨by decide,fun _ ↦ c,fun _ ↦ away,
      fun i j h ↦ (h (Subsingleton.elim i j)).elim, ![(0,a),(0,b),(1,a)],?_,?_,?_⟩⟩⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [diff,diff.symm]
    · intro i
      fin_cases i <;> simp
    · intro i
      fin_cases i
      · exact eq.refl _
      · exact eq.symm same
      · exact eq.refl _
  · have sep : ∀ a b, a ≠ b → ¬axis T a b := fun a b e h ↦ crowded ⟨a,b,e,h⟩
    refine ⟨0,2,⟨⟨by decide,![1,2],?_,?_, fun i ↦ (i.castSucc,0),
      fun i j e ↦ Fin.castSucc_injective _ (congrArg Prod.fst e),?_,fun _ ↦ eq.refl _⟩⟩⟩
    · intro i
      apply sep
      fin_cases i <;> decide
    · intro i j h
      apply sep
      fin_cases i <;> fin_cases j <;> first | decide | exact (h rfl).elim
    · intro i
      exact Nat.le_of_lt_succ i.isLt

end GroupOptimization.DeltaModularIP.Shared.RailPlan

end
