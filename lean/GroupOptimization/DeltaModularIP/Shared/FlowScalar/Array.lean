import GroupOptimization.DeltaModularIP.Shared.FlowPrivate.TU
import GroupOptimization.GroupConstrainedIP.Lemmas.TraceInterpolation
import Mathlib.Order.Interval.Finset.Nat

/-! # Uniqueness of a tropical Plücker array from rectangle values -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open Finset

def Slots (p m : ℕ) (S : Finset ℕ) := S ⊆ range (p+m) ∧ S.card = p

def rect (p r a : ℕ) := range (p-r) ∪ Ico (p-r+a) (p+a)

def addPair (X : Finset ℕ) (a b : ℕ) := insert a (insert b X)

structure Quad (p m : ℕ) (X : Finset ℕ) (a b c d : ℕ) : Prop where
  inside : X ⊆ range (p+m)
  count : X.card + 2 = p
  ab : a < b
  bc : b < c
  cd : c < d
  stop : d < p + m
  na : a ∉ X
  nb : b ∉ X
  nc : c ∉ X
  nd : d ∉ X

def Plucker (p m : ℕ) (V : Finset ℕ → ℤ) :=
  ∀ ⦃X a b c d⦄, Quad p m X a b c d →
    V (addPair X a c) + V (addPair X b d) =
      min (V (addPair X a b) + V (addPair X c d)) (V (addPair X a d) + V (addPair X b c))

end GroupOptimization.DeltaModularIP.Shared.FlowScalar

/-! # Recovering a value by removing a 0101 subsequence -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open Finset

variable {p m a b c d : ℕ} {X S : Finset ℕ}

theorem rect_slots (hr : b ≤ p) (ha : a ≤ m) : Slots p m (rect p b a) := by
  constructor
  · intro i h
    simp [rect] at h
    rw [mem_range]
    omega
  have dis : Disjoint (range (p-b)) (Ico (p-b+a) (p+a)) :=
    disjoint_left.mpr fun i h g ↦ by simp at h g; omega
  rw [rect,card_union_of_disjoint dis,card_range,Nat.card_Ico]
  omega

theorem pair_slots (h : X ⊆ range (p+m)) (size : X.card + 2 = p) (lt : a < b)
    (endp : b < p+m) (na : a ∉ X) (nb : b ∉ X) : Slots p m (addPair X a b) := by
  refine ⟨insert_subset (mem_range.mpr (lt.trans endp)) (insert_subset (mem_range.mpr endp) h),?_⟩
  rw [addPair,card_insert_of_notMem (by simp [lt.ne,na]),card_insert_of_notMem nb]
  exact size

theorem Quad.ac (h : Quad p m X a b c d) : Slots p m (addPair X a c) :=
  pair_slots h.inside h.count (h.ab.trans h.bc) (h.cd.trans h.stop) h.na h.nc

theorem Quad.bd (h : Quad p m X a b c d) : Slots p m (addPair X b d) :=
  pair_slots h.inside h.count (h.bc.trans h.cd) h.stop h.nb h.nd

theorem Quad.left (h : Quad p m X a b c d) : Slots p m (addPair X a b) :=
  pair_slots h.inside h.count h.ab (h.bc.trans (h.cd.trans h.stop)) h.na h.nb

theorem Quad.right (h : Quad p m X a b c d) : Slots p m (addPair X c d) :=
  pair_slots h.inside h.count h.cd h.stop h.nc h.nd

theorem Quad.ad (h : Quad p m X a b c d) : Slots p m (addPair X a d) :=
  pair_slots h.inside h.count (h.ab.trans (h.bc.trans h.cd)) h.stop h.na h.nd

theorem Quad.mid (h : Quad p m X a b c d) : Slots p m (addPair X b c) :=
  pair_slots h.inside h.count h.bc (h.cd.trans h.stop) h.nb h.nc

variable {V W : Finset ℕ → ℤ} (hv : Plucker p m V) (hw : Plucker p m W)
  (eq : ∀ r ≤ p, ∀ a ≤ m, V (rect p r a) = W (rect p r a))

include hv hw eq in
private theorem scan (a b d : ℕ) (S : Finset ℕ) (slots : Slots p m S)
    (ab : a ≤ b) (stop : d ≤ p+m)
    (before : ∀ i < a, i ∈ S) (gap : ∀ i, a ≤ i → i < b → i ∉ S)
    (after : ∀ i ∈ S, i < d) : V S = W S := by
  by_cases reach : d ≤ b
  · have same : S = range a := by
      ext i
      rw [mem_range]
      exact ⟨fun h ↦ by have := after i h; exact lt_of_not_ge fun hi ↦ gap i hi (by omega) h,
        before i⟩
    have e := slots.2
    rw [same,card_range] at e
    simpa [rect,same,e] using eq 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  by_cases hb : b ∈ S
  · by_cases h : a = b
    · exact scan (a+1) (a+1) d S slots le_rfl stop
        (fun i hi ↦ if e : i = b then e.symm ▸ hb else before i (by omega))
        (fun _ h g ↦ False.elim (by omega)) after
    by_cases hd : d-1 ∈ S
    · by_cases cover : ∀ i, b ≤ i → i < d → i ∈ S
      · have same : S = range a ∪ Ico b d := by
          ext i
          rw [mem_union,mem_range,mem_Ico]
          constructor
          · intro hi
            have := after i hi
            by_cases small : i < a
            · exact Or.inl small
            exact Or.inr ⟨le_of_not_gt fun g ↦ gap i (by omega) g hi,this⟩
          exact fun g ↦ g.elim (before i) (fun h ↦ cover _ h.1 h.2)
        have e := slots.2
        have dis : Disjoint (range a) (Ico b d) :=
          disjoint_left.mpr fun i u v ↦ by simp at u v; omega
        rw [same,card_union_of_disjoint dis,card_range,Nat.card_Ico] at e
        have r : S = rect p (p-a) (b-a) := by
          rw [same,rect,show p-(p-a) = a by omega,show a+(b-a) = b by omega,
            show p+(b-a) = d by omega]
        rw [r]
        exact eq _ (by omega) _ (by omega)
      push Not at cover
      obtain ⟨c,bc,cd,nc⟩ := cover
      have bc' : b < c := lt_of_le_of_ne bc fun e ↦ nc (e ▸ hb)
      have cd' : c < d-1 := by
        have ne : c ≠ d-1 := fun e ↦ nc (e.symm ▸ hd)
        omega
      let X := (S.erase b).erase (d-1)
      have q : Quad p m X a b c (d-1) := by
        refine ⟨(erase_subset _ _).trans ((erase_subset _ _).trans slots.1),?_,
          by omega,bc',cd',by omega,?_,?_,?_,?_⟩
        · have mem : d-1 ∈ S.erase b := mem_erase.mpr ⟨by omega,hd⟩
          have := slots.2
          unfold X
          rw [card_erase_of_mem mem,card_erase_of_mem hb]
          have := card_pos.mpr ⟨_,mem⟩
          rw [card_erase_of_mem hb] at this
          omega
        · simp [X,gap a le_rfl (by omega)]
        · simp [X]
        · simp [X,nc]
        simp [X]
      have prefixX (i) (hi : i < a) : i ∈ X :=
        mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,before i hi⟩⟩
      have endX (i) (hi : i ∈ X) : i < d-1 := by
        obtain ⟨ne,hi⟩ := mem_erase.mp hi
        have := after i (mem_erase.mp hi).2
        omega
      have initial (u) (hu : u < d) (valid : Slots p m (addPair X a u)) :
          V (addPair X a u) = W (addPair X a u) := by
        refine scan (a+1) (a+1) d _ valid le_rfl stop ?_ (fun _ h g ↦ False.elim (by omega)) ?_
        · intro i hi
          by_cases e : i = a
          · simp [addPair,e]
          exact mem_insert_of_mem (mem_insert_of_mem (prefixX i (by omega)))
        intro i hi
        simp only [addPair,mem_insert] at hi
        rcases hi with rfl | rfl | hi
        · omega
        · omega
        have := endX i hi
        omega
      have mid : V (addPair X b c) = W (addPair X b c) := by
        refine scan a b (d-1) _ q.mid ab (by omega)
          (fun i hi ↦ mem_insert_of_mem (mem_insert_of_mem (prefixX i hi))) ?_ ?_
        · intro i lo hi
          simp [addPair,X,gap i lo hi,show i ≠ b by omega,show i ≠ c by omega]
        intro i hi
        simp only [addPair,mem_insert] at hi
        rcases hi with rfl | rfl | hi <;> [omega;omega;exact endX i hi]
      have right : V (addPair X c (d-1)) = W (addPair X c (d-1)) := by
        refine scan a (b+1) d _ q.right (by omega) stop
          (fun i hi ↦ mem_insert_of_mem (mem_insert_of_mem (prefixX i hi))) ?_ ?_
        · intro i lo hi
          by_cases e : i = b
          · simp [addPair,X,e,show b ≠ c by omega,show b ≠ d-1 by omega]
          simp [addPair,X,gap i lo (by omega),show i ≠ c by omega,show i ≠ d-1 by omega]
        intro i hi
        simp only [addPair,mem_insert] at hi
        rcases hi with rfl | rfl | hi
        · omega
        · omega
        have := endX i hi
        omega
      have same : addPair X b (d-1) = S := by
        unfold addPair X
        rw [insert_erase (mem_erase.mpr ⟨by omega,hd⟩),insert_erase hb]
      have val := hv q
      rw [initial c cd q.ac,initial b (by omega) q.left,initial _ (by omega) q.ad,
        right,mid,← hw q,same] at val
      exact add_left_cancel val
    exact scan a b (d-1) S slots ab (by omega) before gap fun i hi ↦ by
      have := after i hi
      have : i ≠ d-1 := fun e ↦ hd (e ▸ hi)
      omega
  exact scan a (b+1) d S slots (by omega) stop before
    (fun i lo hi ↦ if e : i = b then e.symm ▸ hb else gap i lo (by omega)) after
termination_by (p+m-a,d,p+m-b)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
    | exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

theorem arrayUnique :
    ∀ {p m : ℕ} {V W : Finset ℕ → ℤ}, Plucker p m V → Plucker p m W →
      (∀ r ≤ p, ∀ a ≤ m, V (rect p r a) = W (rect p r a)) →
      ∀ S, Slots p m S → V S = W S := by
  intro p m V W hv hw eq S h
  exact scan hv hw eq 0 0 (p+m) S h le_rfl le_rfl
    (fun _ h ↦ False.elim (by omega)) (fun _ _ h ↦ False.elim (by omega))
    (fun _ hi ↦ mem_range.mp (h.1 hi))

end GroupOptimization.DeltaModularIP.Shared.FlowScalar

/-! # Discrete corner heights and prices on a split rectangular mesh -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open Finset

abbrev Height := ℕ → ℕ → ℤ

def Bit (z : ℤ) := 0 ≤ z ∧ z ≤ 1

def rank (S : Finset ℕ) (k : ℕ) : ℤ := (S ∩ range k).card

def rim (p : ℕ) (S : Finset ℕ) (k : ℕ) : ℤ := (min p k : ℕ) - rank S k

def Admissible (p m : ℕ) (S : Finset ℕ) (H : Height) : Prop :=
  (∀ r a, p ≤ r ∨ m ≤ a → H r a = 0) ∧
  (∀ r a, Bit (H r a - H (r+1) a) ∧ Bit (H r a - H r (a+1)) ∧
    Bit (H r a - H (r+1) (a+1))) ∧
  (∀ r ≤ p, H r 0 = rim p S (p-r)) ∧ (∀ a ≤ m, H 0 a = rim p S (p+a))

def diff (V : Finset ℕ → ℤ) (p r a : ℕ) :=
  V (rect p (r+1) (a+1)) - V (rect p (r+1) a) - (V (rect p r (a+1)) - V (rect p r a))

def price (V : Finset ℕ → ℤ) (p m : ℕ) (H : Height) : ℤ :=
  ∑ r ∈ range p, ∑ a ∈ range m, diff V p r a * (H r a - H (r+1) (a+1))

end GroupOptimization.DeltaModularIP.Shared.FlowScalar

/-! # Binary arc flows and open boundaries on a split grid -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

variable {E V : Type} [DecidableEq V]

def unit (v u : V) : ℤ := if v = u then 1 else 0

def inc (t h : E → V) (e : E) (u : V) := unit (h e) u - unit (t e) u

def net [Fintype E] (t h : E → V) (x : E → ℤ) (u : V) := ∑ e, inc t h e u * x e

abbrev Node := ℕ ⊕ (Bool × ℕ × ℕ)
abbrev Arc (p m : ℕ) := Fin p × Fin m × Fin 3

variable {p m : ℕ}

def west (p r a : ℕ) : Node :=
  if a = 0 then .inl (p-1-r) else .inr (true,r,a-1)

def south (r a p : ℕ) : Node :=
  if r = 0 then .inl (p+a) else .inr (false,r-1,a)

def tail (e : Arc p m) : Node :=
  ![west p e.1 e.2.1, .inr (true,e.1.val,e.2.1.val), .inr (false,e.1.val,e.2.1.val)] e.2.2

def head (e : Arc p m) : Node :=
  ![.inr (false,e.1.val,e.2.1.val), south e.1 e.2.1 p, .inr (true,e.1.val,e.2.1.val)] e.2.2

def wire (H : Height) (e : Arc p m) : ℤ :=
  let r := e.1.val
  let a := e.2.1.val
  ![H r a - H (r+1) a,H r a - H r (a+1),H r a - H (r+1) (a+1)] e.2.2

def demand (p : ℕ) (S : Finset ℕ) : Node → ℤ
  | .inl i => (if i ∈ S then 1 else 0) - (if i < p then 1 else 0)
  | .inr _ => 0

end GroupOptimization.DeltaModularIP.Shared.FlowScalar

/-! # Tracing one unit in the difference of two binary flows -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open Finset

variable {V E : Type} [DecidableEq V] (t h : E → V)

private theorem next (e : E) (u : V) (d : ℤ) (hd : -1 ≤ d ∧ d ≤ 1)
    (pos : 0 < inc t h e u * d) :
    ∃ v, ∀ w, inc t h e w * d = unit u w - unit v w := by
  unfold inc unit at pos
  by_cases he : h e = u <;> by_cases te : t e = u <;> simp [he,te] at pos
  · have : d = 1 := by omega
    exact ⟨t e,fun _ ↦ by simp [inc,he,this]⟩
  have : d = -1 := by omega
  exact ⟨h e,fun _ ↦ by simp [inc,te,this]⟩

private theorem trace [DecidableEq E] (d : E → ℤ) (hd : ∀ e, -1 ≤ d e ∧ d e ≤ 1)
    (b : V → ℤ) (T : Finset E) (u : V)
    (res : ∀ w, ∑ e ∈ T, inc t h e w * d e = b w + unit u w) :
    ∃ (v : V) (S : Finset E), b v < 0 ∧ S ⊆ T ∧
      ∀ w, ∑ e ∈ S, inc t h e w * d e = unit u w - unit v w := by
  by_cases neg : b u < 0
  · exact ⟨u,∅,neg,empty_subset _,fun _ ↦ by simp⟩
  have pos : 0 < ∑ e ∈ T, inc t h e u * d e := by rw [res]; simp [unit]; omega
  have some : ∃ e ∈ T, 0 < inc t h e u * d e := by
    by_contra! no
    exact pos.not_ge (sum_nonpos no)
  obtain ⟨e,he,step⟩ := some
  obtain ⟨v,eq⟩ := next t h e u _ (hd e) step
  have sub : ∀ w, ∑ f ∈ T.erase e, inc t h f w * d f = b w + unit v w := by
    intro w
    have g := res w
    rw [← add_sum_erase _ _ he,eq] at g
    omega
  obtain ⟨a,S,ha,st,hs⟩ := trace d hd b (T.erase e) v sub
  have bad : e ∉ S := fun g ↦ notMem_erase _ _ (st g)
  refine ⟨a,insert e S,ha,insert_subset he (st.trans (erase_subset _ _)),fun w ↦ ?_⟩
  rw [sum_insert bad,eq,hs]
  omega
termination_by T.card
decreasing_by exact card_erase_lt_of_mem he

theorem binaryExchange :
    ∀ {E V : Type} [Fintype E] [DecidableEq V] (t h : E → V) (x y : E → ℤ) (u : V),
      (∀ e, Bit (x e)) → (∀ e, Bit (y e)) → net t h y u < net t h x u →
      ∃ v a b, net t h x v < net t h y v ∧ (∀ e, Bit (a e)) ∧ (∀ e, Bit (b e)) ∧
        (∀ e, a e + b e = x e + y e) ∧
        (∀ w, net t h a w = net t h x w - unit u w + unit v w) ∧
        (∀ w, net t h b w = net t h y w + unit u w - unit v w) := by
  intro E V _ _ t h x y u bx by' lt
  classical
  let d := fun e ↦ x e - y e
  let b := fun w ↦ net t h x w - net t h y w - unit u w
  have hd (e) : -1 ≤ d e ∧ d e ≤ 1 := by
    have a := bx e
    have c := by' e
    unfold Bit at a c
    unfold d
    omega
  have res (w) : ∑ e, inc t h e w * d e = b w + unit u w := by
    simp [b,d,net,mul_sub,sum_sub_distrib]
  obtain ⟨v,S,hv,_,eq⟩ := trace t h d hd b univ u res
  have ne : u ≠ v := by
    rintro rfl
    simp [b,unit] at hv
    omega
  simp [b,unit,ne] at hv
  let z := fun e ↦ if e ∈ S then d e else 0
  have netz (w) : net t h z w = unit u w - unit v w := by
    simpa [net,z,mul_ite,← sum_filter] using eq w
  refine ⟨v,fun e ↦ x e - z e,fun e ↦ y e + z e,hv,?_,?_,fun e ↦ by ring,?_,?_⟩
  · intro e
    by_cases g : e ∈ S <;> simp [z,d,g,bx,by']
  · intro e
    by_cases g : e ∈ S <;> simp [z,d,g,bx,by']
  · intro w
    have r := netz w
    simp only [net,mul_sub,sum_sub_distrib] at r ⊢
    omega
  intro w
  have r := netz w
  simp only [net,mul_add,sum_add_distrib] at r ⊢
  omega

end GroupOptimization.DeltaModularIP.Shared.FlowScalar

/-! # Cell and slot balances of a split grid -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open Finset

variable {p m : ℕ} (x : Arc p m → ℤ)

def line (r a : ℕ) (i : Fin 3) : ℤ :=
  if hr : r < p then if ha : a < m then x (⟨r,hr⟩,⟨a,ha⟩,i) else 0 else 0

@[simp] theorem line_at (r : Fin p) (a : Fin m) (i : Fin 3) :
    line x r a i = x (r,a,i) := by simp [line]

theorem outside (r a : ℕ) (i : Fin 3) (h : p ≤ r ∨ m ≤ a) : line x r a i = 0 := by
  unfold line
  split_ifs <;> omega

private def atNode (u : Node) (f : ℕ → ℕ → Node) (i : Fin 3) :=
  ∑ r : Fin p, ∑ a : Fin m, unit (f r a) u * x (r,a,i)

private theorem off {u : Node} {f : ℕ → ℕ → Node} (i : Fin 3)
    (ne : ∀ r < p, ∀ a < m, f r a ≠ u) : atNode x u f i = 0 :=
  sum_eq_zero fun r _ ↦ sum_eq_zero fun a _ ↦ by simp [unit,ne _ r.isLt _ a.isLt]

private theorem one {u : Node} {f : ℕ → ℕ → Node} (i : Fin 3) (s b : ℕ)
    (eq : ∀ r < p, ∀ a < m, f r a = u ↔ r = s ∧ a = b) :
    atNode x u f i = line x s b i := by
  unfold atNode line
  split_ifs with hs hb
  · rw [sum_eq_single (⟨s,hs⟩ : Fin p),sum_eq_single (⟨b,hb⟩ : Fin m)]
    · simp [unit,eq s hs b hb]
    · exact fun c _ ne ↦ by simp [unit,eq s hs c c.isLt,show c.val ≠ b from
        fun e ↦ ne (Fin.ext e)]
    · simp
    · exact fun t _ ne ↦ sum_eq_zero fun c _ ↦ by simp [unit,eq t t.isLt c c.isLt,
        show t.val ≠ s from fun e ↦ ne (Fin.ext e)]
    simp
  all_goals
    exact sum_eq_zero fun r _ ↦ sum_eq_zero fun a _ ↦ by
      have ne : ¬(r.val = s ∧ a.val = b) := by omega
      simp [unit,eq r r.isLt a a.isLt,ne]

private def atCell (b : Bool) (r a : ℕ) : Node := .inr (b,r,a)
private def down (p r a : ℕ) := south r a p

private theorem split_net (u : Node) :
    net tail head x u =
      atNode x u (atCell false) 0 - atNode x u (west p) 0 +
      (atNode x u (down p) 1 - atNode x u (atCell true) 1) +
      (atNode x u (atCell true) 2 - atNode x u (atCell false) 2) := by
  simp [net,inc,tail,head,atNode,atCell,down,Fintype.sum_prod_type,Fin.sum_univ_three,
    sub_mul,sum_add_distrib,sum_sub_distrib]
  ring

theorem net_input (r a : ℕ) :
    net tail head x (.inr (false,r,a)) = line x r a 0 + line x (r+1) a 1 - line x r a 2 := by
  rw [split_net,one x 0 r a,off x 0,one x 1 (r+1) a,off x 1,off x 2,one x 2 r a]
  · ring
  all_goals
    intro i hi j hj
    simp [atCell,down,south,west,ite_eq_iff]
  omega

theorem net_output (r a : ℕ) :
    net tail head x (.inr (true,r,a)) = line x r a 2 - line x r a 1 - line x r (a+1) 0 := by
  rw [split_net,off x 0,one x 0 r (a+1),off x 1,one x 1 r a,one x 2 r a,off x 2]
  · ring
  all_goals
    intro i hi j hj
    simp [atCell,down,south,west,ite_eq_iff]
  omega

theorem net_west (k : ℕ) (h : k < p) :
    net tail head x (.inl k) = -line x (p-1-k) 0 0 := by
  rw [split_net,off x 0,one x 0 (p-1-k) 0,off x 1,off x 1,off x 2,off x 2]
  · ring
  all_goals
    intro i hi j hj
    simp [atCell,down,south,west,ite_eq_iff]
  all_goals omega

theorem net_south (k : ℕ) :
    net tail head x (.inl (p+k)) = line x 0 k 1 := by
  rw [split_net,off x 0,off x 0,one x 1 0 k,off x 1,off x 2,off x 2]
  · ring
  all_goals
    intro i hi j hj
    simp [atCell,down,south,west,ite_eq_iff]
  omega

end GroupOptimization.DeltaModularIP.Shared.FlowScalar

/-! # Canonical corner heights for arbitrary boundary data -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open Finset

variable {p m k : ℕ} {S : Finset ℕ} {H : Height}

theorem rank_step (S : Finset ℕ) (k : ℕ) :
    rank S (k+1) = rank S k + if k ∈ S then 1 else 0 := by
  by_cases h : k ∈ S
  · have e : S ∩ range (k+1) = insert k (S ∩ range k) := by
      ext i
      by_cases hi : i = k
      · simp [hi,h]
      simp [hi,range_add_one]
    simp [rank,e,h]
  have e : S ∩ range (k+1) = S ∩ range k := by
    ext i
    by_cases hi : i = k
    · simp [hi,h]
    simp [hi,range_add_one]
  simp [rank,e,h]

theorem rank_delta (S : Finset ℕ) (k : ℕ) :
    rank S k ≤ rank S (k+1) ∧ rank S (k+1) ≤ rank S k + 1 := by
  rw [rank_step]
  split <;> omega

theorem rank_end (h : Slots p m S) (g : p+m ≤ k) : rank S k = p := by
  have sub := h.1.trans (range_mono g)
  rw [rank,inter_eq_left.mpr sub,h.2]

private theorem rank_le (h : Slots p m S) (k : ℕ) : rank S k ≤ min p k := by
  have a := card_le_card (inter_subset_left (s₁ := S) (s₂ := range k))
  have b := card_le_card (inter_subset_right (s₁ := S) (s₂ := range k))
  rw [h.2] at a
  rw [card_range] at b
  unfold rank
  exact_mod_cast le_min a b

def canonical (p : ℕ) (S : Finset ℕ) (r a : ℕ) : ℤ :=
  max 0 (((p-r:ℕ) : ℤ) - rank S (p-r+a))

theorem canonical_admissible (h : Slots p m S) : Admissible p m S (canonical p S) := by
  have outside (r a) (g : p ≤ r ∨ m ≤ a) : canonical p S r a = 0 := by
    unfold canonical
    rcases g with g | g
    · rw [Nat.sub_eq_zero_of_le g]
      simp [rank]
    induction r with
    | zero => rw [rank_end h (by omega)]; omega
    | succ r ih =>
      by_cases hr : p ≤ r+1
      · rw [Nat.sub_eq_zero_of_le hr]
        simp [rank]
      have := rank_delta S (p-(r+1)+a)
      rw [show p-(r+1)+a+1 = p-r+a by omega] at this
      exact max_eq_left (by omega)
  refine ⟨outside,?_,?_,?_⟩
  · intro r a
    by_cases hr : p ≤ r
    · simp [outside r a (.inl hr),outside (r+1) a (.inl (by omega)),
        outside r (a+1) (.inl hr),outside (r+1) (a+1) (.inl (by omega)),Bit]
    have h₁ := rank_delta S (p-(r+1)+a)
    have h₂ := rank_delta S (p-r+a)
    rw [show p-(r+1)+a+1 = p-r+a by omega] at h₁
    simp only [canonical,Bit,← Nat.add_assoc,show p-(r+1)+a+1 = p-r+a by omega]
    omega
  · intro r hr
    have := rank_le h (p-r)
    simp only [canonical,rim,Nat.add_zero]
    omega
  intro a ha
  have := rank_le h (p+a)
  simp only [canonical,rim,Nat.sub_zero]
  omega

end GroupOptimization.DeltaModularIP.Shared.FlowScalar

/-! # Integrating a balanced flow to a corner height function -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open Finset

variable {p m : ℕ} {S : Finset ℕ} {x : Arc p m → ℤ} {H : Height}

def Integrates (x : Arc p m → ℤ) (H : Height) : Prop :=
  (∀ r a, p ≤ r ∨ m ≤ a → H r a = 0) ∧
  ∀ r a, line x r a 0 = H r a - H (r+1) a ∧ line x r a 1 = H r a - H r (a+1) ∧
    line x r a 2 = H r a - H (r+1) (a+1)

theorem integrate (cons : ∀ b r a, net tail head x (.inr (b,r,a)) = 0) :
    ∃ H, Integrates x H := by
  let U := fun r a ↦ ∑ i ∈ range r, line x i a 0
  let H := fun r a ↦ U p a - U r a
  have west (r a) : line x r a 0 = H r a - H (r+1) a := by simp [H,U,sum_range_succ]
  have bound (r a) (g : p ≤ r ∨ m ≤ a) : H r a = 0 := by
    rcases g with g | g
    · induction r, g using Nat.le_induction with
      | base => simp [H]
      | succ r hr ih =>
        have e := west r a
        rw [outside _ _ _ _ (.inl hr),ih] at e
        omega
    simp [H,U,outside x _ _ _ (.inr g)]
  have south (r a) : line x r a 1 = H r a - H r (a+1) := by
    let G := fun r ↦ H r a - H r (a+1) - line x r a 1
    have same (r) : G r = G 0 := by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [← ih]
        have i := cons false r a
        have o := cons true r a
        rw [net_input,west] at i
        rw [net_output,west] at o
        unfold G
        omega
    have g := (same r).trans (same p).symm
    unfold G at g
    rw [outside _ _ _ _ (.inl (le_refl p)),bound _ _ (.inl (le_refl p)),
      bound _ _ (.inl (le_refl p))] at g
    omega
  refine ⟨H,bound,fun r a ↦ ⟨west r a,south r a,?_⟩⟩
  have i := cons false r a
  rw [net_input,west,south] at i
  omega

theorem Integrates.wire_eq (h : Integrates x H) : wire H = x := by
  funext e
  rcases e with ⟨r,a,i⟩
  obtain ⟨g,b,c⟩ := h.2 r a
  simp only [line_at] at g b c
  fin_cases i <;> simp [wire,g,b,c]

theorem of_wire (h : Admissible p m S H) : Integrates (wire H : Arc p m → ℤ) H := by
  refine ⟨h.1,fun r a ↦ ?_⟩
  by_cases u : p ≤ r ∨ m ≤ a
  · simp [outside _ r a _ u,h.1 r a u,h.1 (r+1) a (by omega),h.1 r (a+1) (by omega),
      h.1 (r+1) (a+1) (by omega)]
  simp [line,wire,show r < p by omega,show a < m by omega]

theorem demand_west (S : Finset ℕ) (k : ℕ) (h : k < p) :
    demand p S (.inl k) = rim p S k - rim p S (k+1) := by
  simp only [demand,rim,rank_step]
  split_ifs <;> omega

theorem demand_south (p : ℕ) (S : Finset ℕ) (a : ℕ) :
    demand p S (.inl (p+a)) = rim p S (p+a) - rim p S (p+a+1) := by
  simp only [demand,rim,rank_step]
  split_ifs <;> omega

theorem Integrates.net_eq (h : Integrates x H) (g : Admissible p m S H) (s : Slots p m S) :
    net tail head x = demand p S := by
  funext v
  rcases v with k | ⟨b,r,a⟩
  · by_cases small : k < p
    · rw [net_west _ _ small,demand_west _ _ small,(h.2 _ _).1,
        g.2.2.1 _ (by omega),g.2.2.1 _ (by omega),
        show p - (p-1-k) = k+1 by omega,show p - (p-1-k+1) = k by omega]
      ring
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
    rw [net_south]
    by_cases u : a < m
    · rw [(h.2 _ _).2.1,g.2.2.2 _ u.le,g.2.2.2 _ u,demand_south,Nat.add_assoc]
    have ne : p+a ∉ S := fun i ↦ by have := mem_range.mp (s.1 i); omega
    simp [demand,ne,outside x 0 a 1 (.inr (by omega))]
  cases b
  · rw [net_input,(h.2 _ _).1,(h.2 _ _).2.1,(h.2 _ _).2.2,demand]
    ring
  rw [net_output,(h.2 _ _).2.2,(h.2 _ _).2.1,(h.2 _ _).1,demand]
  ring

end GroupOptimization.DeltaModularIP.Shared.FlowScalar

/-! # Scalar pricing of a three-terminal menu by a binary directed network -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open FlowPrivate ResiduePatterns GroupSFM.Machine

structure Gadget where
  n : ℕ
  m : ℕ
  tail : Fin m → Fin (3+n)
  head : Fin m → Fin (3+n)
  cost : Fin m → ℤ
  base : Triple
  offset : ℤ

namespace Gadget

variable {G : Type} [AddCommGroup G] (D : Gadget)

def input : Value :=
  .pair (.idx D.n) (.pair (.vec D.m fun i ↦ .idx (D.tail i).val)
    (.pair (.vec D.m fun i ↦ .idx (D.head i).val)
      (.pair (.integerVector D.cost) (.pair (.integerVector D.base) (.rat D.offset)))))

def Allowed (x : Fin D.m → ℤ) :=
  (∀ i, Bit (x i)) ∧ ∀ j : Fin D.n, net D.tail D.head x (j.natAdd 3) = 0

def key (x : Fin D.m → ℤ) : Triple :=
  fun i ↦ D.base i + net D.tail D.head x (i.castAdd D.n)

def price (x : Fin D.m → ℤ) := D.offset + ∑ i, D.cost i * x i

structure Valid (T : Menu G) : Prop where
  loopless : ∀ i, D.tail i ≠ D.head i
  read : ∀ x, D.Allowed x → ∃ j, T.q j = D.key x ∧ T.c j ≤ D.price x
  route : ∀ j, ∃ x, D.Allowed x ∧ D.key x = T.q j ∧ D.price x ≤ T.c j

end Gadget

end GroupOptimization.DeltaModularIP.Shared.FlowScalar

/-! # Rectangle data force the occupied cells to be exactly that rectangle -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open Finset

variable {p m b c : ℕ} {H : Height}

theorem rect_rank (p b c k : ℕ) : rank (rect p b c) k =
    (min (p-b) k : ℕ) + ((min (p+c) k - (p-b+c) : ℕ) : ℤ) := by
  have e : rect p b c ∩ range k = range (min (p-b) k) ∪ Ico (p-b+c) (min (p+c) k) := by
    ext i
    simp only [rect,mem_inter,mem_range,mem_union,mem_Ico]
    omega
  have dis : Disjoint (range (min (p-b) k)) (Ico (p-b+c) (min (p+c) k)) :=
    disjoint_left.mpr fun i h g ↦ by simp at h g; omega
  rw [rank,e,card_union_of_disjoint dis,card_range,Nat.card_Ico,Nat.cast_add]

theorem rect_height (hb : b ≤ p) (hc : c ≤ m) (h : Admissible p m (rect p b c) H)
    (r a : ℕ) : H r a = (min (b-r) (c-a) : ℕ) := by
  have west (r) : H r 0 = (min (b-r) c : ℕ) := by
    by_cases g : r ≤ p
    · rw [h.2.2.1 r g,rim,rect_rank]
      omega
    rw [h.1 r 0 (.inl (by omega))]
    omega
  have south (a) : H 0 a = (min b (c-a) : ℕ) := by
    by_cases g : a ≤ m
    · rw [h.2.2.2 a g,rim,rect_rank]
      omega
    rw [h.1 0 a (.inr (by omega))]
    omega
  have down (r a) : H r a ≤ H r 0 := by
    induction a with
    | zero => exact le_rfl
    | succ a ih => exact (sub_nonneg.mp (h.2.1 r a).2.1.1).trans ih
  have left (r a) : H r a ≤ H 0 a := by
    induction r with
    | zero => exact le_rfl
    | succ r ih => exact (sub_nonneg.mp (h.2.1 r a).1.1).trans ih
  have nn (r a) : 0 ≤ H r a := by
    have g (k : ℕ) : H (r+k) a ≤ H r a := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (sub_nonneg.mp (h.2.1 (r+k) a).1.1).trans ih
    simpa only [h.1 (r+p) a (.inl (by omega))] using g p
  induction r generalizing a with
  | zero => simpa using south a
  | succ r ih =>
    cases a with
    | zero => simpa using west (r+1)
    | succ a =>
      have l := left (r+1) (a+1)
      have d := down (r+1) (a+1)
      rw [south] at l
      rw [west] at d
      have t := (h.2.1 r a).2.2.2
      rw [ih] at t
      have := nn (r+1) (a+1)
      omega

private theorem trim {n m : ℕ} (h : n ≤ m) (f : ℕ → ℤ) :
    (∑ j ∈ range m, if j < n then f j else 0) = ∑ j ∈ range n, f j := by
  have e : (range m).filter (· < n) = range n := by ext; simp; omega
  rw [← sum_filter,e]

theorem rect_price (V : Finset ℕ → ℤ) (hb : b ≤ p) (hc : c ≤ m)
    (h : Admissible p m (rect p b c) H) :
    price V p m H = V (rect p b c) - V (range p) := by
  have cell (r a) : H r a - H (r+1) (a+1) = if r < b ∧ a < c then 1 else 0 := by
    rw [rect_height hb hc h,rect_height hb hc h]
    split <;> omega
  have row (r) : (∑ a ∈ range m, diff V p r a * (H r a - H (r+1) (a+1))) =
      if r < b then V (rect p (r+1) c) - V (rect p r c) else 0 := by
    by_cases small : r < b
    · simp only [cell,small,true_and,↓reduceIte,mul_ite,mul_one,mul_zero]
      rw [trim hc]
      unfold diff
      rw [sum_sub_distrib,sum_range_sub (fun x ↦ V (rect p (r+1) x)),
        sum_range_sub (fun x ↦ V (rect p r x))]
      have zero (r) : rect p r 0 = range p := by ext i; simp [rect]; omega
      rw [zero,zero]
      ring
    simp [small,cell]
  simp only [price,row]
  rw [trim hb,sum_range_sub (fun j ↦ V (rect p j c))]
  simp [rect]

end GroupOptimization.DeltaModularIP.Shared.FlowScalar

/-! # Projecting a priced menu to its scalar box and minimum costs -/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open Finset ResiduePatterns FlowPrivate

structure Layout where
  l : Triple
  d : Fin 3 → ℕ
  p : ℕ
  m : ℕ
  C : Triple → ℤ

namespace Layout

variable {G : Type} [AddCommGroup G] (L : Layout) (T : Menu G)

def upper (i : Fin 3) := L.l i + L.d i

def inside (q : Triple) := q ∈ W ∧ ∀ i, L.l i ≤ q i ∧ q i ≤ L.upper i

structure Fits : Prop where
  balanced : L.l 0 + L.l 1 + L.l 2 + L.p = 0
  size : L.p + L.m = L.d 0 + L.d 1 + L.d 2
  small : ∀ i, L.d i ≤ T.size
  lows : ∀ i, ∃ j, T.q j i = L.l i
  highs : ∀ i, ∃ j, T.q j i = L.upper i
  covers : ∀ j, L.inside (T.q j)
  attains : ∀ q, L.inside q → ∃ j, T.q j = q ∧ T.c j = L.C q
  minimum : ∀ j, L.C (T.q j) ≤ T.c j

omit [AddCommGroup G] in
private theorem project :
    ∃ C : Triple → ℤ, (∀ j, C (T.q j) ≤ T.c j) ∧
      ∀ q, (∃ j, T.q j = q) → ∃ j, T.q j = q ∧ T.c j = C q := by
  classical
  have ex (q : Triple) : ∃ c, (∀ j, T.q j = q → c ≤ T.c j) ∧
      ((∃ j, T.q j = q) → ∃ j, T.q j = q ∧ T.c j = c) := by
    by_cases h : ∃ j, T.q j = q
    · obtain ⟨j,hj⟩ := h
      obtain ⟨a,ha,best⟩ := (univ.filter fun k ↦ T.q k = q).exists_min_image T.c
        ⟨j,by simp [hj]⟩
      exact ⟨T.c a,fun _ g ↦ best _ (by simp [g]),fun _ ↦ ⟨a,(mem_filter.mp ha).2,rfl⟩⟩
    exact ⟨0,fun j g ↦ False.elim (h ⟨j,g⟩),fun g ↦ False.elim (h g)⟩
  choose C h g using ex
  exact ⟨C,fun j ↦ h _ j rfl,g⟩

theorem exists_fits (pos : 0 < T.size) (h : T.Exchange) : ∃ L : Layout, L.Fits T := by
  let j : Fin T.size := ⟨0,pos⟩
  have ne : (univ : Finset (Fin T.size)).Nonempty := ⟨j,mem_univ _⟩
  choose a _ low using fun i ↦ univ.exists_min_image (fun k ↦ T.q k i) ne
  choose b _ high using fun i ↦ univ.exists_max_image (fun k ↦ T.q k i) ne
  let l := fun i ↦ T.q (a i) i
  let d := fun i ↦ (T.q (b i) i - l i).toNat
  have de (i) : l i + d i = T.q (b i) i := by
    have := low i (b i) (mem_univ _)
    unfold d l
    omega
  have lo (i) : l i ≤ T.q j i := low i j (mem_univ _)
  have hi (i) : T.q j i ≤ l i + d i := by rw [de]; exact high i j (mem_univ _)
  let p := (-(l 0 + l 1 + l 2)).toNat
  let m := d 0 + d 1 + d 2 - p
  have sum : T.q j 0 + T.q j 1 + T.q j 2 = 0 := T.valid j
  have balance : l 0 + l 1 + l 2 + p = 0 := by
    have := lo 0
    have := lo 1
    have := lo 2
    unfold p
    omega
  have size : p + m = d 0 + d 1 + d 2 := by
    have := hi 0
    have := hi 1
    have := hi 2
    unfold m
    omega
  obtain ⟨C,mn,ach⟩ := project T
  let L : Layout := ⟨l,d,p,m,C⟩
  have split := h.splitting pos
  have mem (i) : T.q i ∈ (T.table pos).domain := (T.table pos).row_mem i
  refine ⟨L,balance,size,?_,fun i ↦ ⟨a i,rfl⟩,fun i ↦ ⟨b i,(de i).symm⟩,?_,?_,mn⟩
  · intro i
    have card : (T.table pos).domain.card ≤ T.size :=
      card_image_le.trans (by rw [card_univ,Fintype.card_fin]; exact le_rfl)
    have w := split.width (mem (a i)) (mem (b i)) i
    change (T.q (b i) i - T.q (a i) i).toNat ≤ T.size
    omega
  · intro u
    refine ⟨T.valid u,fun i ↦ ⟨low i u (mem_univ _),?_⟩⟩
    change _ ≤ l i + d i
    rw [de]
    exact high i u (mem_univ _)
  intro q hq
  apply ach
  have hmem : q ∈ ((T.table pos).domain : Set Triple) := by
    rw [← split.hull]
    refine ⟨hq.1,fun i ↦ ⟨⟨_,mem (a i),(hq.2 i).1⟩,_,mem (b i),?_⟩⟩
    rw [← de]
    exact (hq.2 i).2
  obtain ⟨i,_,e⟩ := mem_image.mp (show q ∈ (T.table pos).domain from hmem)
  exact ⟨i,e⟩

variable {L T}

theorem Fits.interpolate (f : L.Fits T) (h : T.Exchange) {x y z : Triple}
    (hx : L.inside x) (hy : L.inside y) (hz : z ∈ W) (b : Ports.Between x y z) :
    L.C z + L.C (x+y-z) ≤ L.C x + L.C y := by
  obtain ⟨i,ei,ci⟩ := f.attains _ hx
  obtain ⟨j,ej,cj⟩ := f.attains _ hy
  have pos : 0 < T.size := Nat.zero_lt_of_lt i.isLt
  have offers (i) : (T.table pos).offers (T.q i) (T.h i) (T.c i) := ⟨i,rfl⟩
  have o := offers i
  have u := offers j
  rw [ei,ci] at o
  rw [ej,cj] at u
  obtain ⟨_,_,c,d,⟨s,es⟩,⟨t,et⟩,_,w⟩ := (h.splitting pos).interpolate o u hz b
  obtain ⟨es,_,cs⟩ := Ports.Entry.mk.inj (show T.entry s = _ from es)
  obtain ⟨et,_,ct⟩ := Ports.Entry.mk.inj (show T.entry t = _ from et)
  rw [← cs,← ct] at w
  rw [← et,← es]
  exact (add_le_add (f.minimum s) (f.minimum t)).trans (by exact_mod_cast w)

end Layout
end GroupOptimization.DeltaModularIP.Shared.FlowScalar

end

/-! # Reading the selected slots of every balanced binary grid flow -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open Finset

variable {p m : ℕ} {S : Finset ℕ} {x : Arc p m → ℤ} {H : Height}

theorem line_bit (hx : ∀ e, Bit (x e)) (r a i) : Bit (line x r a i) := by
  unfold line
  split_ifs <;> first | exact hx _ | exact ⟨le_rfl,zero_le_one⟩

theorem Integrates.boundary (h : Integrates x H) (hx : ∀ e, Bit (x e))
    (netx : net tail head x = demand p S) : Admissible p m S H := by
  have west (k : ℕ) (g : k ≤ p) : H (p-k) 0 = rim p S k := by
    induction k with
    | zero => simp [h.1 p 0 (.inl le_rfl),rim,rank]
    | succ k ih =>
      have e := congrFun netx (.inl k)
      rw [net_west _ _ g,demand_west _ _ g,(h.2 _ _).1,
        show p-1-k+1 = p-k by omega,ih (by omega),show p-1-k = p-(k+1) by omega] at e
      omega
  refine ⟨h.1,?_,?_,?_⟩
  · intro r a
    rw [← (h.2 _ _).1,← (h.2 _ _).2.1,← (h.2 _ _).2.2]
    exact ⟨line_bit hx _ _ _,line_bit hx _ _ _,line_bit hx _ _ _⟩
  · intro r hr
    rw [← west _ (by omega),show p-(p-r) = r by omega]
  intro a ha
  clear ha
  induction a with
  | zero => simpa using west p le_rfl
  | succ a ih =>
    have e := congrFun netx (.inl (p+a))
    rw [net_south,demand_south,(h.2 _ _).2.1,ih] at e
    rw [← Nat.add_assoc]
    omega

theorem gridFlows :
    ∀ {p m : ℕ} {S : Finset ℕ} (x : Arc p m → ℤ), Slots p m S →
      ((∀ e, Bit (x e)) ∧ net tail head x = demand p S ↔
        ∃ H, Admissible p m S H ∧ wire H = x) := by
  intro p m S x h
  constructor
  · rintro ⟨hx,netx⟩
    obtain ⟨H,g⟩ := integrate (x := x) fun b r a ↦ by rw [netx,demand]
    exact ⟨H,g.boundary hx netx,g.wire_eq⟩
  rintro ⟨H,g,rfl⟩
  refine ⟨?_,(of_wire g).net_eq g h⟩
  rintro ⟨r,a,i⟩
  obtain ⟨u,v,w⟩ := g.2.1 r a
  fin_cases i <;> simp [wire,u,v,w]

theorem read_slots (hx : ∀ e, Bit (x e)) (cons : ∀ b r a, net tail head x (.inr (b,r,a)) = 0) :
    ∃ S, Slots p m S ∧ net tail head x = demand p S := by
  let S := (range (p+m)).filter fun k ↦
    net tail head x (.inl k) + (if k < p then 1 else 0) = 1
  have sub : S ⊆ range (p+m) := filter_subset _ _
  have eq : net tail head x = demand p S := by
    funext u
    rcases u with k | ⟨b,r,a⟩
    · by_cases small : k < p
      · have bit := line_bit hx (p-1-k) 0 0
        simp only [S,demand,mem_filter,mem_range,net_west x k small]
        unfold Bit at bit
        split_ifs <;> omega
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
      have bit := line_bit hx 0 a 1
      simp only [S,demand,mem_filter,mem_range,net_south]
      unfold Bit at bit
      by_cases ha : a < m
      · split_ifs <;> omega
      rw [outside _ _ _ _ (.inr (le_of_not_gt ha))]
      split_ifs <;> omega
    exact cons b r a
  obtain ⟨H,u⟩ := integrate cons
  have endp := (u.boundary hx eq).2.2.2 m le_rfl
  rw [u.1 _ _ (.inr le_rfl),rim,rank,inter_eq_left.mpr sub] at endp
  exact ⟨S,⟨sub,by omega⟩,eq⟩

end GroupOptimization.DeltaModularIP.Shared.FlowScalar

/-! # Finite minima and linearity under paired rerouting -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open Finset

variable {p m : ℕ} {S : Finset ℕ} {H K A B : Height} {V W : Finset ℕ → ℤ}

def prices (p m : ℕ) (V : Finset ℕ → ℤ) (e : Arc p m) : ℤ :=
  if e.2.2 = 2 then diff V p e.1 e.2.1 else 0

def value (V : Finset ℕ → ℤ) (x : Arc p m → ℤ) := ∑ e, prices p m V e * x e

theorem value_eq (V : Finset ℕ → ℤ) (p m : ℕ) (H : Height) :
    value V (wire H : Arc p m → ℤ) = price V p m H := by
  simp [value,prices,wire,Fintype.sum_prod_type,price,
    ← Fin.sum_univ_eq_sum_range]

structure Minima (p m : ℕ) (V W : Finset ℕ → ℤ) : Prop where
  attains : ∀ {S}, Slots p m S → ∃ H, Admissible p m S H ∧ price V p m H = W S
  below : ∀ {S H}, Slots p m S → Admissible p m S H → W S ≤ price V p m H

theorem minima (p m : ℕ) (V : Finset ℕ → ℤ) : ∃ W, Minima p m V W := by
  classical
  have ex (S) : ∃ w, Slots p m S →
      (∃ H, Admissible p m S H ∧ price V p m H = w) ∧
        ∀ H, Admissible p m S H → w ≤ price V p m H := by
    by_cases h : Slots p m S
    · let L := {x : Arc p m → ℤ | (∀ e, Bit (x e)) ∧ net tail head x = demand p S}
      have fin : L.Finite :=
        (Set.Finite.pi fun _ : Arc p m ↦ Set.finite_Icc (0:ℤ) 1).subset
          fun _ hx i _ ↦ hx.1 i
      have ne : L.Nonempty :=
        ⟨_,(gridFlows _ h).mpr ⟨_,canonical_admissible h,rfl⟩⟩
      obtain ⟨x,hx,best⟩ := Set.exists_min_image L (value V) fin ne
      obtain ⟨H,g,rfl⟩ := (gridFlows _ h).mp hx
      refine ⟨price V p m H,fun _ ↦ ⟨⟨H,g,rfl⟩,fun K hk ↦ ?_⟩⟩
      simpa only [value_eq] using best (wire K) ((gridFlows _ h).mpr ⟨K,hk,rfl⟩)
    exact ⟨0,fun g ↦ False.elim (h g)⟩
  choose W h using ex
  exact ⟨W,fun {_} g ↦ (h _ g).1,fun {_ _} g k ↦ (h _ g).2 _ k⟩

theorem price_pair (p m : ℕ) (V : Finset ℕ → ℤ) (eq : ∀ r a, H r a + K r a = A r a + B r a) :
    price V p m H + price V p m K = price V p m A + price V p m B := by
  simp only [price,← sum_add_distrib,← mul_add]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun a _ ↦ congrArg _ ?_
  linarith only [eq r a,eq (r+1) (a+1)]

theorem value_pair {x y a b : Arc p m → ℤ} (V : Finset ℕ → ℤ)
    (eq : ∀ e, x e + y e = a e + b e) : value V x + value V y = value V a + value V b := by
  simp only [value,← sum_add_distrib,← mul_add,eq]

end GroupOptimization.DeltaModularIP.Shared.FlowScalar

/-! # Ordered slots and the exact trace domain -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar.Layout

open Finset ResiduePatterns FlowPrivate

variable {G : Type} {T : Menu G} (L : Layout)

def block (k : ℕ) : Fin 3 :=
  if k < L.d 0 then 0 else if k < L.d 0 + L.d 1 then 1 else 2

def bucket (S : Finset ℕ) (i : Fin 3) := S.filter fun k ↦ L.block k = i

def key (S : Finset ℕ) : Triple := fun i ↦ L.l i + (L.bucket S i).card

def val (S : Finset ℕ) : ℤ := L.C (L.key S)

theorem block_mono : Monotone L.block := by
  intro a b h
  unfold block
  split_ifs <;> first | decide | omega

theorem partition (S : Finset ℕ) :
    (L.bucket S 0).card + (L.bucket S 1).card + (L.bucket S 2).card = S.card := by
  have h : Set.MapsTo L.block (S : Set ℕ) ((univ : Finset (Fin 3)) : Set (Fin 3)) :=
    fun _ _ ↦ mem_univ _
  simpa [Fin.sum_univ_three,bucket] using (card_eq_sum_card_fiberwise h).symm

theorem key_sum (S : Finset ℕ) (i : Fin 3) :
    L.key S i = L.l i + ∑ k ∈ S, unit (L.block k) i := by
  simp [key,bucket,unit]

variable {L}

theorem Fits.buckets (f : L.Fits T) (i) : (L.bucket (range (L.p+L.m)) i).card = L.d i := by
  rw [f.size]
  fin_cases i
  · have eq : L.bucket (range (L.d 0 + L.d 1 + L.d 2)) 0 = range (L.d 0) := by
      ext k
      simp [bucket,block]
      split_ifs <;> simp <;> omega
    simp [eq]
  · have eq : L.bucket (range (L.d 0 + L.d 1 + L.d 2)) 1 = Ico (L.d 0) (L.d 0 + L.d 1) := by
      ext k
      rw [bucket,mem_filter,mem_range,mem_Ico,block]
      split_ifs <;> simp <;> omega
    simp [eq]
  · have eq : L.bucket (range (L.d 0 + L.d 1 + L.d 2)) 2 = Ico (L.d 0 + L.d 1) (L.d 0 + L.d 1 + L.d 2) := by
      ext k
      rw [bucket,mem_filter,mem_range,mem_Ico,block]
      split_ifs <;> simp <;> omega
    simp [eq]

theorem Fits.admits (f : L.Fits T) {S : Finset ℕ} (h : Slots L.p L.m S) : L.inside (L.key S) := by
  constructor
  · have g := L.partition S
    have := f.balanced
    rw [h.2] at g
    simp only [W,Set.mem_ofPred_eq,key]
    omega
  intro i
  have bound : (L.bucket S i).card ≤ L.d i := by
    rw [← f.buckets]
    exact card_le_card (filter_subset_filter _ h.1)
  unfold key upper
  omega

theorem Fits.select (f : L.Fits T) {q : Triple} (h : L.inside q) :
    ∃ S, Slots L.p L.m S ∧ L.key S = q := by
  have bound (i) : (q i - L.l i).toNat ≤ (L.bucket (range (L.p+L.m)) i).card := by
    rw [f.buckets]
    have g := (h.2 i).2
    unfold upper at g
    omega
  choose A sub size using fun i ↦ exists_subset_card_eq (bound i)
  let S := univ.biUnion A
  have hit (i) : L.bucket S i = A i := by
    ext k
    constructor
    · intro hk
      obtain ⟨a,e⟩ := mem_filter.mp hk
      obtain ⟨j,_,g⟩ := mem_biUnion.mp a
      rw [← e,(mem_filter.mp (sub j g)).2]
      exact g
    exact fun g ↦ mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,g⟩,(mem_filter.mp (sub i g)).2⟩
  have eq : L.key S = q := by
    funext i
    rw [key,hit,size]
    have := (h.2 i).1
    omega
  refine ⟨S,⟨?_,?_⟩,eq⟩
  · intro k hk
    obtain ⟨i,_,g⟩ := mem_biUnion.mp hk
    exact (mem_filter.mp (sub i g)).1
  have zero : q 0 + q 1 + q 2 = 0 := h.1
  rw [← eq] at zero
  unfold key at zero
  have := L.partition S
  have := f.balanced
  omega

end GroupOptimization.DeltaModularIP.Shared.FlowScalar.Layout

/-! # Interlacing boundary selections by paired rounding of corner heights -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open Finset

variable {p m a b c d : ℕ} {X S T U : Finset ℕ} {V W : Finset ℕ → ℤ}

private theorem rim_insert (p k : ℕ) (h : a ∉ S) : rim p (insert a S) k =
    rim p S k - if a < k then 1 else 0 := by
  by_cases g : a < k
  · have e : insert a S ∩ range k = insert a (S ∩ range k) := by
      ext i
      by_cases ne : i = a <;> simp [ne,g]
    simp [rim,rank,e,h,g]
    omega
  have e : insert a S ∩ range k = S ∩ range k := by
    ext i
    by_cases ne : i = a <;> simp [ne,g]
  simp [rim,rank,e,g]

private theorem rim_pair (p k : ℕ) (lt : a < b) (na : a ∉ S) (nb : b ∉ S) :
    rim p (addPair S a b) k =
      rim p S k - (if a < k then 1 else 0) - (if b < k then 1 else 0) := by
  rw [addPair,rim_insert _ _ (by simp [lt.ne,na]),rim_insert _ _ nb]
  ring

private theorem merge {H K : Height} {j : ℤ} (hj : j = 0 ∨ j = 1)
    (h : Admissible p m S H) (g : Admissible p m T K)
    (edge : ∀ k, rim p U k = (rim p S k + rim p T k + j) / 2) :
    Admissible p m U (fun r a ↦ (H r a + K r a + j) / 2) := by
  refine ⟨fun r a e ↦ ?_,fun r a ↦ ?_,fun r hr ↦ ?_,fun a ha ↦ ?_⟩
  · simp only [h.1 _ _ e,g.1 _ _ e]; omega
  · have u := h.2.1 r a
    have v := g.2.1 r a
    simp only [Bit] at u v ⊢
    omega
  · simp only [h.2.2.1 r hr,g.2.2.1 r hr,edge]
  simp only [h.2.2.2 a ha,g.2.2.2 a ha,edge]

private theorem interlace (hw : Minima p m V W) (q : Quad p m X a b c d)
    (s : Slots p m S) (t : Slots p m T)
    (eq : ∀ k, rim p S k + rim p T k = rim p (addPair X a c) k + rim p (addPair X b d) k) :
    W (addPair X a c) + W (addPair X b d) ≤ W S + W T := by
  have gap (k) : rim p (addPair X a c) k ≤ rim p (addPair X b d) k ∧
      rim p (addPair X b d) k ≤ rim p (addPair X a c) k + 1 := by
    have ab := q.ab
    have bc := q.bc
    have cd := q.cd
    rw [rim_pair _ _ (ab.trans bc) q.na q.nc,rim_pair _ _ (bc.trans cd) q.nb q.nd]
    split_ifs <;> omega
  obtain ⟨H,h,eh⟩ := hw.attains s
  obtain ⟨K,g,eg⟩ := hw.attains t
  have low := hw.below q.ac (merge (Or.inl rfl) h g fun k ↦ by rw [eq]; have := gap k; omega)
  have high := hw.below q.bd (merge (Or.inr rfl) h g fun k ↦ by rw [eq]; have := gap k; omega)
  rw [← eh,← eg]
  exact (add_le_add low high).trans_eq (price_pair _ _ _ fun r a ↦ by omega)

theorem interlaced (hw : Minima p m V W) (q : Quad p m X a b c d) :
    W (addPair X a c) + W (addPair X b d) ≤
      min (W (addPair X a b) + W (addPair X c d)) (W (addPair X a d) + W (addPair X b c)) := by
  refine le_min (interlace hw q q.left q.right ?_) (interlace hw q q.ad q.mid ?_)
  · intro k
    rw [rim_pair _ _ q.ab q.na q.nb,rim_pair _ _ q.cd q.nc q.nd,
      rim_pair _ _ (q.ab.trans q.bc) q.na q.nc,rim_pair _ _ (q.bc.trans q.cd) q.nb q.nd]
    ring
  intro k
  rw [rim_pair _ _ (q.ab.trans (q.bc.trans q.cd)) q.na q.nd,rim_pair _ _ q.bc q.nb q.nc,
    rim_pair _ _ (q.ab.trans q.bc) q.na q.nc,rim_pair _ _ (q.bc.trans q.cd) q.nb q.nd]
  ring

end GroupOptimization.DeltaModularIP.Shared.FlowScalar

/-! # Exact reconstruction of scalar prices from rectangle values -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open Finset

variable {p m a b c d : ℕ} {X S : Finset ℕ} {V W : Finset ℕ → ℤ}

private theorem demanded (p : ℕ) (lt : a < b) (na : a ∉ S) (nb : b ∉ S) (u : Node) :
    demand p (addPair S a b) u = demand p S u + unit (.inl a) u + unit (.inl b) u := by
  rcases u with k | u
  · simp only [demand,addPair,mem_insert,unit,Sum.inl.injEq]
    by_cases ha : a = k
    · subst k
      simp [na,lt.ne,lt.ne']
      omega
    by_cases hb : b = k
    · subst k
      simp [nb,lt.ne,lt.ne']
      omega
    simp [ha,hb,Ne.symm ha,Ne.symm hb]
  simp [demand,unit]

theorem Minima.lower (hw : Minima p m V W) (h : Slots p m S)
    {x : Arc p m → ℤ} (hx : ∀ e, Bit (x e)) (netx : net tail head x = demand p S) :
    W S ≤ value V x := by
  obtain ⟨H,g,rfl⟩ := (gridFlows x h).mp ⟨hx,netx⟩
  rw [value_eq]
  exact hw.below h g

theorem Minima.plucker (hw : Minima p m V W) : Plucker p m W := by
  intro X a b c d q
  refine (interlaced hw q).antisymm ?_
  obtain ⟨H,g,hH⟩ := hw.attains q.ac
  obtain ⟨K,f,hK⟩ := hw.attains q.bd
  obtain ⟨hx,nx⟩ := (gridFlows _ q.ac).mpr ⟨H,g,rfl⟩
  obtain ⟨hy,ny⟩ := (gridFlows _ q.bd).mpr ⟨K,f,rfl⟩
  have ac := demanded p (q.ab.trans q.bc) q.na q.nc
  have bd := demanded p (q.bc.trans q.cd) q.nb q.nd
  have surplus : net tail head (wire K : Arc p m → ℤ) (.inl a) <
      net tail head (wire H : Arc p m → ℤ) (.inl a) := by
    rw [nx,ny,ac,bd]
    simp [unit,q.ab.ne',(q.ab.trans (q.bc.trans q.cd)).ne',(q.ab.trans q.bc).ne']
  obtain ⟨v,x,y,lt,bx,by',eq,mx,my⟩ :=
    binaryExchange tail head _ _ _ hx hy surplus
  rw [nx,ny,ac,bd] at lt
  have dest : v = .inl b ∨ v = .inl d := by
    unfold unit at lt
    by_contra! no
    rw [ite_eq_right (Ne.symm no.1),ite_eq_right (Ne.symm no.2)] at lt
    split_ifs at lt <;> omega
  rw [← hH,← hK,← value_eq,← value_eq,← value_pair V eq]
  rw [add_comm (value V x)]
  rcases dest with rfl | rfl
  · refine min_le_of_right_le (add_le_add (hw.lower q.ad by' ?_) (hw.lower q.mid bx ?_))
    · funext w
      rw [my,ny,bd,demanded p (q.ab.trans (q.bc.trans q.cd)) q.na q.nd]
      ring
    funext w
    rw [mx,nx,ac,demanded p q.bc q.nb q.nc]
    ring
  refine min_le_of_left_le (add_le_add (hw.lower q.left by' ?_) (hw.lower q.right bx ?_))
  · funext w
    rw [my,ny,bd,demanded p q.ab q.na q.nb]
    ring
  funext w
  rw [mx,nx,ac,demanded p q.cd q.nc q.nd]
  ring

theorem meshPricing :
    ∀ {p m : ℕ} {V : Finset ℕ → ℤ}, Plucker p m V →
      ∀ S, Slots p m S →
        (∃ H, Admissible p m S H ∧ price V p m H = V S - V (range p)) ∧
        ∀ H, Admissible p m S H → V S - V (range p) ≤ price V p m H := by
  intro p m V hv S h
  obtain ⟨W,hw⟩ := minima p m V
  let U := fun X ↦ V X - V (range p)
  have hu : Plucker p m U := by
    intro X a b c d q
    unfold U
    have := hv q
    omega
  have same : W S = U S := by
    refine arrayUnique hw.plucker hu ?_ S h
    intro r hr a ha
    obtain ⟨H,g,e⟩ := hw.attains (rect_slots hr ha)
    exact e.symm.trans (rect_price V hr ha g)
  rw [show V S - V (range p) = W S from same.symm]
  exact ⟨hw.attains h,fun _ g ↦ hw.below h g⟩

end GroupOptimization.DeltaModularIP.Shared.FlowScalar

/-! # Three consecutive blocks force the tropical Plücker relations -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar.Layout

open Finset ResiduePatterns FlowPrivate

private def shifted (u : Triple) (a b : Fin 3) : Triple := fun i ↦ u i + unit a i + unit b i

variable (L : Layout) {X : Finset ℕ} {a b : ℕ}

private theorem pair_key (lt : a < b) (na : a ∉ X) (nb : b ∉ X) :
    L.key (addPair X a b) = shifted (L.key X) (L.block a) (L.block b) := by
  funext i
  rw [key_sum,addPair,sum_insert (by simp [lt.ne,na]),sum_insert nb,
    shifted,key_sum]
  ring

private theorem shift_interlace (u : Triple) (a b c d : Fin 3)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    Ports.Between (shifted u a b) (shifted u c d) (shifted u a c) ∧
    Ports.Between (shifted u a d) (shifted u b c) (shifted u a c) := by
  constructor <;> intro i <;> simp only [shifted,unit] <;> split_ifs <;> omega

theorem Fits.plucker {G : Type} [AddCommGroup G] {L : Layout} {T : Menu G}
    (f : L.Fits T) (h : T.Exchange) : Plucker L.p L.m L.val := by
  intro X a b c d q
  have ab := L.block_mono q.ab.le
  have bc := L.block_mono q.bc.le
  have cd := L.block_mono q.cd.le
  have keyAB := L.pair_key q.ab q.na q.nb
  have keyCD := L.pair_key q.cd q.nc q.nd
  have keyAC := L.pair_key (q.ab.trans q.bc) q.na q.nc
  have keyBD := L.pair_key (q.bc.trans q.cd) q.nb q.nd
  have keyBC := L.pair_key q.bc q.nb q.nc
  have keyAD := L.pair_key (q.ab.trans (q.bc.trans q.cd)) q.na q.nd
  have u := f.admits q.ac
  have v := f.admits q.left
  have w := f.admits q.right
  have x := f.admits q.mid
  have y := f.admits q.ad
  rw [keyAC] at u
  rw [keyAB] at v
  rw [keyCD] at w
  rw [keyBC] at x
  rw [keyAD] at y
  have between := shift_interlace (L.key X) _ _ _ _ ab bc cd
  unfold val
  rw [keyAB,keyCD,keyAC,keyBD,keyBC,keyAD]
  refine le_antisymm (le_min ?_ ?_) ?_
  · have bound := f.interpolate h v w u.1 between.1
    convert bound using 2
    congr 1
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,shifted]
    ring
  · have bound := f.interpolate h y x u.1 between.2
    convert bound using 2
    congr 1
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,shifted]
    ring
  have repeatBlock : L.block a = L.block b ∨ L.block b = L.block c ∨ L.block c = L.block d := by
    omega
  rcases repeatBlock with eq | eq | eq
  · rw [eq,add_comm (L.C (shifted (L.key X) (L.block b) (L.block d)))]
    exact min_le_right _ _
  · rw [eq]
    exact min_le_left _ _
  rw [eq]
  exact min_le_right _ _

end GroupOptimization.DeltaModularIP.Shared.FlowScalar.Layout

/-! # Numbering arcs and identifying slots of a common block -/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open Finset ResiduePatterns FlowPrivate

def gridId (p m k : ℕ) : (Fin p × Fin m × Fin k) ≃ Fin (p * (m*k)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def arcId (p m : ℕ) := gridId p m 3

def cellId (p m : ℕ) : (Fin p × Fin m × Bool) ≃ Fin (p * (m*2)) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm)).trans
    (gridId p m 2)

def Visible (p m : ℕ) : Node → Prop
  | .inl k => k < p+m
  | .inr (_,r,a) => r < p ∧ a < m

theorem endpoints {p m : ℕ} (e : Arc p m) : Visible p m (tail e) ∧ Visible p m (head e) ∧
    tail e ≠ head e ∧ (∃ u, tail e = .inr u ∨ head e = .inr u) := by
  rcases e with ⟨r,a,i⟩
  fin_cases i <;> simp [tail,head,west,south,Visible]
  all_goals split_ifs <;> simp <;> omega

namespace Layout

variable (L : Layout)

abbrev n := L.p * (L.m * 2)
abbrev mArcs := L.p * (L.m * 3)

def addr : Node → Fin (3+L.n)
  | .inl k => (L.block k).castAdd L.n
  | .inr (b,r,a) => if h : r < L.p ∧ a < L.m then
      ((cellId L.p L.m) (⟨r,h.1⟩,⟨a,h.2⟩,b)).natAdd 3 else 0

def gadget : Gadget where
  n := L.n
  m := L.mArcs
  tail i := L.addr (tail ((arcId L.p L.m).symm i))
  head i := L.addr (head ((arcId L.p L.m).symm i))
  cost i := prices L.p L.m L.val ((arcId L.p L.m).symm i)
  base := L.key (range L.p)
  offset := L.val (range L.p)

theorem addr_at (b : Bool) (r : Fin L.p) (a : Fin L.m) :
    L.addr (.inr (b,r.val,a.val)) = (cellId L.p L.m (r,a,b)).natAdd 3 := by
  simp [addr]

theorem private_eq {u : Node} (hu : Visible L.p L.m u)
    (b : Bool) (r : Fin L.p) (a : Fin L.m) :
    L.addr u = (cellId L.p L.m (r,a,b)).natAdd 3 ↔ u = .inr (b,r.val,a.val) := by
  rcases u with k | ⟨c,t,d⟩
  · simp [addr,Fin.ext_iff]; omega
  change t < L.p ∧ d < L.m at hu
  rw [addr,dite_eq_left hu]
  simp [Fin.ext_iff]
  rw [← Fin.ext_iff,Equiv.apply_eq_iff_eq]
  simp [Fin.ext_iff,and_comm,and_left_comm]

theorem loopless (i) : L.gadget.tail i ≠ L.gadget.head i := by
  let e := (arcId L.p L.m).symm i
  change L.addr (tail e) ≠ L.addr (head e)
  obtain ⟨ht,hh,ne,⟨⟨b,r,a⟩,g|g⟩⟩ := endpoints e
  · rw [g] at ht ne ⊢
    change r < L.p ∧ a < L.m at ht
    rw [L.addr_at b ⟨r,ht.1⟩ ⟨a,ht.2⟩]
    exact fun h ↦ ne ((L.private_eq hh _ _ _).mp h.symm).symm
  rw [g] at hh ne ⊢
  change r < L.p ∧ a < L.m at hh
  rw [L.addr_at b ⟨r,hh.1⟩ ⟨a,hh.2⟩]
  exact fun h ↦ ne ((L.private_eq ht _ _ _).mp h)

theorem terminal_unit {u : Node} (hu : Visible L.p L.m u) (i : Fin 3) :
    unit (L.addr u) (i.castAdd L.n) =
      ∑ k ∈ range (L.p+L.m), unit u (.inl k) * unit (L.block k) i := by
  rcases u with k | ⟨b,r,a⟩
  · change k < L.p + L.m at hu
    rw [sum_eq_single_of_mem k (mem_range.mpr hu)]
    · simp [unit,addr]
    exact fun a _ ne ↦ by simp [unit,ne.symm]
  change r < L.p ∧ a < L.m at hu
  rw [addr,dite_eq_left hu]
  simp [unit,Fin.ext_iff]
  omega

end Layout
end GroupOptimization.DeltaModularIP.Shared.FlowScalar

end

/-! # Exact projection from open slots to the three terminals -/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar.Layout

open Finset FlowPrivate ResiduePatterns

variable (L : Layout) (z : Fin L.mArcs → ℤ)

def expand := z ∘ arcId L.p L.m

theorem addr_net (v : Fin (3+L.n)) :
    net L.gadget.tail L.gadget.head z v =
      net (L.addr ∘ tail) (L.addr ∘ head) (L.expand z) v := by
  unfold net
  erw [← (arcId L.p L.m).sum_comp]
  simp [gadget,expand,inc]

theorem private_net (b : Bool) (r : Fin L.p) (a : Fin L.m) :
    net L.gadget.tail L.gadget.head z ((cellId L.p L.m (r,a,b)).natAdd 3) =
      net tail head (L.expand z) (.inr (b,r.val,a.val)) := by
  rw [addr_net]
  exact sum_congr rfl fun e _ ↦ by
    simp only [inc,unit,Function.comp_apply,L.private_eq (endpoints e).1,
      L.private_eq (endpoints e).2.1]

theorem allowed :
    L.gadget.Allowed z ↔ (∀ e, Bit (L.expand z e)) ∧
      ∀ b r a, net tail head (L.expand z) (.inr (b,r,a)) = 0 := by
  constructor
  · rintro ⟨hx,eq⟩
    refine ⟨fun _ ↦ hx _,fun b r a ↦ ?_⟩
    by_cases valid : r < L.p ∧ a < L.m
    · exact (L.private_net z b ⟨r,valid.1⟩ ⟨a,valid.2⟩).symm.trans (eq _)
    have zero (i j k) (hr : r ≤ i) (ha : a ≤ j) : line (L.expand z) i j k = 0 :=
      outside _ _ _ _ (by omega)
    cases b
    · rw [net_input,zero _ _ _ le_rfl le_rfl,zero _ _ _ (by omega) le_rfl,
        zero _ _ _ le_rfl le_rfl]
      simp
    rw [net_output,zero _ _ _ le_rfl le_rfl,zero _ _ _ le_rfl le_rfl,zero _ _ _ le_rfl (by omega)]
    simp
  rintro ⟨hx,eq⟩
  constructor
  · intro e
    obtain ⟨f,rfl⟩ := (arcId L.p L.m).surjective e
    exact hx f
  intro i
  obtain ⟨⟨r,a,b⟩,rfl⟩ := (cellId L.p L.m).surjective i
  exact (L.private_net z b r a).trans (eq _ _ _)

theorem public_net (i : Fin 3) :
    net L.gadget.tail L.gadget.head z (i.castAdd L.n) = ∑ k ∈ range (L.p+L.m),
      net tail head (L.expand z) (.inl k) * unit (L.block k) i := by
  rw [addr_net]
  simp only [net,sum_mul]
  rw [sum_comm (s := range (L.p+L.m))]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [inc,Function.comp_apply,L.terminal_unit (endpoints e).1,
    L.terminal_unit (endpoints e).2.1,← sum_sub_distrib,sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

private theorem filled {p m : ℕ} {S : Finset ℕ} (h : S ⊆ range (p+m)) (g : ℕ → ℤ) :
    (∑ k ∈ range (p+m), (if k ∈ S then (1:ℤ) else 0) * g k) = ∑ k ∈ S, g k := by
  have eq : (range (p+m)).filter (· ∈ S) = S := by
    ext k
    rw [mem_filter]
    exact ⟨And.right,fun a ↦ ⟨h a,a⟩⟩
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,eq]

theorem key_eq {S : Finset ℕ} (h : Slots L.p L.m S)
    (eq : net tail head (L.expand z) = demand L.p S) : L.gadget.key z = L.key S := by
  funext i
  unfold Gadget.key
  erw [L.public_net,eq]
  change L.key (range L.p) i + _ = _
  have sub : range L.p ⊆ range (L.p+L.m) := range_mono (by omega)
  have full := filled sub (fun k ↦ unit (L.block k) i)
  simp only [mem_range] at full
  simp only [key_sum,demand,sub_mul,sum_sub_distrib,full,filled h.1]
  ring

theorem price_eq :
    L.gadget.price z = L.val (range L.p) + value L.val (L.expand z) := by
  unfold Gadget.price
  erw [← (arcId L.p L.m).sum_comp]
  simp [gadget,value,expand]

end GroupOptimization.DeltaModularIP.Shared.FlowScalar.Layout

end

/-! # Equivalence of the menu and the scalar network at every key -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar.Layout

open Finset FlowPrivate

theorem Fits.valid {G : Type} [AddCommGroup G] {L : Layout} {T : Menu G}
    (fit : L.Fits T) (h : T.Exchange) : L.gadget.Valid T := by
  have opt := meshPricing (fit.plucker h)
  refine ⟨L.loopless,?_,?_⟩
  · intro x hx
    obtain ⟨bits,cons⟩ := (L.allowed x).mp hx
    obtain ⟨S,hS,eq⟩ := read_slots bits cons
    obtain ⟨H,g,he⟩ := (gridFlows _ hS).mp ⟨bits,eq⟩
    obtain ⟨j,a,b⟩ := fit.attains _ (fit.admits hS)
    refine ⟨j,a.trans (L.key_eq x hS eq).symm,?_⟩
    erw [L.price_eq,← he,value_eq,b]
    exact sub_le_iff_le_add'.mp ((opt S hS).2 H g)
  intro j
  obtain ⟨S,hS,e⟩ := fit.select (fit.covers j)
  obtain ⟨H,g,eq⟩ := (opt S hS).1
  let x := (wire H : Arc L.p L.m → ℤ) ∘ (arcId L.p L.m).symm
  have ex : wire H = L.expand x := by funext i; simp [expand,x]
  obtain ⟨bits,netx⟩ := (gridFlows _ hS).mpr ⟨H,g,ex⟩
  refine ⟨x,(L.allowed x).mpr ⟨bits,fun _ _ _ ↦ by rw [netx,demand]⟩,
    (L.key_eq _ hS netx).trans e,?_⟩
  rw [L.price_eq,← ex,value_eq,eq,add_sub_cancel, val,e]
  exact fit.minimum j

end GroupOptimization.DeltaModularIP.Shared.FlowScalar.Layout

/-! # Recovering slot widths and grid dimensions from the explicit menu -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar.Layout

open GroupSFM GroupSFM.Machine FlowPrivate ResiduePatterns GroupConstrainedIP Certificates
open scoped Classical

variable {Ω : Type} {E : Env Ω} {g : Ω → ℕ} {G : Ω → Type}
  {e : ∀ i, Fin (g i) ≃ G i} {T : ∀ i, Menu (G i)} {L : Ω → Layout}

structure Read (E : Env Ω) (L : Ω → Layout) : Prop where
  p : SP E (fun i ↦ .idx (L i).p)
  m : SP E (fun i ↦ .idx (L i).m)
  d : ∀ j, SP E (fun i ↦ .idx ((L i).d j))
  l : ∀ j, SP E (fun i ↦ .rat ((L i).l j))

theorem Read.pull {Ξ : Type} {D : Env Ξ} {π : Ξ → Ω}
    (h : Read E L) (r : Lift D E π) : Read D (fun i ↦ L (π i)) :=
  ⟨h.p.pull r,h.m.pull r,fun j ↦ (h.d j).pull r,fun j ↦ (h.l j).pull r⟩

private theorem scan {n : Ω → ℕ} {v : ∀ i, Fin (n i) → ℤ} {b : Ω → ℤ}
    (data : SP E (fun i ↦ Value.integerVector (v i)))
    (le : ∀ i j, v i j ≤ b i) (hit : ∀ i, ∃ j, v i j = b i) :
    SP E (fun i ↦ .rat (b i)) := by
  let best := fun i j ↦ ∀ k, v i k ≤ v i j
  have ex (i) : ∃ j, best i j := by
    obtain ⟨j,hj⟩ := hit i
    exact ⟨j,fun k ↦ (le i k).trans hj.ge⟩
  have index := data.len.selectIndex (R := best) ex ?_
  · refine (data.get index).congr fun i ↦ ?_
    obtain ⟨j,hj⟩ := hit i
    exact congrArg (fun z : ℤ ↦ Value.rat z)
      ((le _ _).antisymm (hj.ge.trans (pick_spec (ex i) j)))
  intro _ l j
  refine (data.len.pull l).all (R := fun i k ↦ v i.1 k ≤ v i.1 i.2) fun _ r k ↦ ?_
  have arr := data.pull (r.trans l)
  have one := arr.get (i := fun i ↦ i.1.2) (j.pull r)
  have two := arr.get (i := fun i ↦ i.2) k
  exact (two.leQ one).iff fun _ ↦ Int.cast_le

private theorem boundedIdx {k n : Ω → ℕ} (size : SP E (fun i ↦ .idx (n i)))
    (x : SP E (fun i ↦ .rat (k i))) (le : ∀ i, k i ≤ n i) :
    SP E (fun i ↦ .idx (k i)) := by
  have ex (i) : ∃ j : Fin (n i+1), j.val = k i := ⟨⟨_,Nat.lt_succ_of_le (le i)⟩,rfl⟩
  have idx := (size.add (Run.one E)).selectIndex (R := fun i j ↦ j.val = k i) ex
    fun _ r j ↦ (j.castQ.eqQ (x.pull r)).iff fun _ ↦ by norm_cast
  exact idx.congr fun i ↦ congrArg _ (pick_spec (ex i))

theorem readCode (f : ∀ i, (L i).Fits (T i)) (data : SP E (fun i ↦ (T i).input (e i))) :
    Read E L := by
  have vals (j : Fin 3) : SP E (fun i ↦ .integerVector fun a ↦ (T i).q a j) := by
    refine data.len.vector fun D r k ↦ ?_
    exact ((data.pull r).get (i := fun i ↦ i.2) k).fst.entry
      (j := fun _ ↦ j) (Run.const D j.val)
  have lo (j : Fin 3) : SP E (fun i ↦ .rat ((L i).l j)) := by
    have v := negProgram (b := fun i k ↦ (T i).q k j) (vals j)
    have low := scan (b := fun i ↦ -(L i).l j) v
      (fun i k ↦ neg_le_neg (((f i).covers k).2 j).1) (fun i ↦ by
        obtain ⟨a,h⟩ := (f i).lows j
        exact ⟨a,congrArg Neg.neg h⟩)
    exact low.negQ.congr fun _ ↦ by simp
  have dim (j) : SP E (fun i ↦ .idx ((L i).d j)) := by
    have hi := scan (b := fun i ↦ (L i).upper j) (vals j)
      (fun i k ↦ (((f i).covers k).2 j).2) (fun i ↦ (f i).highs j)
    exact boundedIdx data.len ((hi.subQ (lo j)).congr fun _ ↦ by simp [upper])
      (fun i ↦ (f i).small j)
  have sum := ((dim 0).add (dim 1)).add (dim 2)
  have p : SP E (fun i ↦ .idx (L i).p) := by
    refine boundedIdx sum ?_ fun i ↦ (f i).size ▸ Nat.le_add_right _ _
    refine (((lo 0).addQ (lo 1)).addQ (lo 2)).negQ.congr fun i ↦ ?_
    have eq := (f i).balanced
    congr 1
    exact_mod_cast (show -((L i).l 0 + (L i).l 1 + (L i).l 2) = ((L i).p:ℤ) by omega)
  exact ⟨p,(sum.sub p).congr fun i ↦ by rw [← (f i).size,Nat.add_sub_cancel_left],dim,lo⟩

end GroupOptimization.DeltaModularIP.Shared.FlowScalar.Layout

/-! # Computing the three slot counts and selecting the cheapest matching entry -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar.Layout

open Finset GroupSFM GroupSFM.Machine FlowPrivate ResiduePatterns
open scoped Classical

variable {Ω : Type} {E : Env Ω} {g : Ω → ℕ} {G : Ω → Type}
  {e : ∀ i, Fin (g i) ≃ G i} {T : ∀ i, Menu (G i)} {L : Ω → Layout}
  {r a : Ω → ℕ}

theorem Read.blockCode (h : Read E L) (x : SP E (fun i ↦ .idx (r i))) :
    SP E (fun i ↦ .idx ((L i).block (r i)).val) := by
  have in1 := x.lt (h.d 0)
  have in2 := x.lt ((h.d 0).add (h.d 1))
  exact (in1.iteIdx (Run.const E 0)
    (in2.iteIdx (Run.const E 1) (Run.const E 2))).congr fun i ↦ by
    unfold block
    split_ifs <;> rfl

private theorem count_key (L : Layout) {S} (h : Slots L.p L.m S) (j : Fin 3) :
    L.key S j = L.l j + ((∑ k : Fin (L.p+L.m),
      if k.val ∈ S ∧ L.block k = j then 1 else 0 : ℕ) : ℤ) := by
  have same : (range (L.p+L.m)).filter (fun k ↦ k ∈ S ∧ L.block k = j) = L.bucket S j := by
    ext k
    rw [bucket,mem_filter,mem_filter]
    exact ⟨And.right,fun a ↦ ⟨h.1 a.1,a⟩⟩
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k ∈ S ∧ L.block k = j then (1:ℕ) else 0),
    ← sum_filter,same]
  simp [key]

theorem Read.keyCode (h : Read E L) (row : SP E (fun i ↦ .idx (r i)))
    (col : SP E (fun i ↦ .idx (a i))) (hr : ∀ i, r i ≤ (L i).p) (ha : ∀ i, a i ≤ (L i).m) :
    SP E (fun i ↦ .integerVector ((L i).key (rect (L i).p (r i) (a i)))) := by
  refine Run.fixedVector fun j ↦ ?_
  have u := h.p.sub row
  have v := u.add col
  have w := h.p.add col
  have num := (h.p.add h.m).sumIdx
    (x := fun i k ↦ if k.val ∈ rect (L i).p (r i) (a i) ∧ (L i).block k = j then 1 else 0)
    fun D l k ↦ by
      have mem := (k.lt (u.pull l)).disj (((v.pull l).le k).conj (k.lt (w.pull l)))
      have block := ((h.pull l).blockCode k).eqFin (j := fun _ ↦ j) (Run.const D j.val)
      exact ((mem.conj block).iteIdx (Run.one D) (Run.const D 0)).congr fun i ↦ by simp [rect]
  exact ((h.l j).addQ num.castQ).congr fun i ↦ by
    simp [count_key _ (rect_slots (hr i) (ha i))]

private theorem sameCode {x y : Ω → Triple}
    (left : SP E (fun i ↦ .integerVector (x i))) (right : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  refine (left.len.all (R := fun i j ↦ x i j = y i j) ?_).iff fun _ ↦ funext_iff.symm
  exact fun _ l j ↦ (((left.pull l).entry j).eqQ ((right.pull l).entry j)).iff
    fun _ ↦ by norm_cast

theorem costCode {x : Ω → Triple} (f : ∀ i, (L i).Fits (T i))
    (data : SP E (fun i ↦ (T i).input (e i))) (key : SP E (fun i ↦ .integerVector (x i)))
    (ok : ∀ i, (L i).inside (x i)) : SP E (fun i ↦ .rat ((L i).C (x i))) := by
  let best := fun i j ↦ (T i).q j = x i ∧
    ∀ k, (T i).q k = x i → (T i).c j ≤ (T i).c k
  have ex (i) : ∃ j, best i j := by
    obtain ⟨j,hj,eq⟩ := (f i).attains _ (ok i)
    exact ⟨j,hj,fun k hk ↦ by rw [eq,← hk]; exact (f i).minimum k⟩
  have index := data.len.selectIndex (R := best) ex ?_
  · refine (data.get index).snd.snd.congr fun i ↦ ?_
    obtain ⟨hj,win⟩ := pick_spec (ex i)
    obtain ⟨k,hk,eq⟩ := (f i).attains _ (ok i)
    have le := (f i).minimum (pick (ex i))
    rw [hj] at le
    exact congrArg (fun z : ℤ ↦ Value.rat z) (((win k hk).trans_eq eq).antisymm le)
  intro _ l j
  have first := (data.pull l).get (i := fun i ↦ i.2) j
  refine ((sameCode first.fst (key.pull l)).conj (Q := fun _ _ ↦ True) ?_).iff fun _ ↦ Iff.rfl
  refine (data.len.pull l).all (R := fun i k ↦ (T i.1).q k = x i.1 →
    (T i.1).c i.2 ≤ (T i.1).c k) fun _ r k ↦ ?_
  have second := (data.pull (r.trans l)).get (i := fun i ↦ i.2) k
  exact (sameCode second.fst (key.pull (r.trans l))).imp
    (((first.snd.snd.pull r).leQ second.snd.snd).iff fun _ ↦ Int.cast_le)

theorem rectCode (h : Read E L) (f : ∀ i, (L i).Fits (T i))
    (data : SP E (fun i ↦ (T i).input (e i)))
    (row : SP E (fun i ↦ .idx (r i))) (col : SP E (fun i ↦ .idx (a i)))
    (hr : ∀ i, r i ≤ (L i).p) (ha : ∀ i, a i ≤ (L i).m) :
    SP E (fun i ↦ .rat ((L i).val (rect (L i).p (r i) (a i)))) :=
  costCode f data (h.keyCode row col hr ha) fun i ↦ (f i).admits (rect_slots (hr i) (ha i))

end GroupOptimization.DeltaModularIP.Shared.FlowScalar.Layout

/-! # Arcs in row-major order and their two endpoint addresses -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar.Layout

open GroupSFM GroupSFM.Machine FlowPrivate

variable {Ω : Type} {E : Env Ω} {L : Ω → Layout}
  {r : ∀ i, Fin (L i).p} {a : ∀ i, Fin (L i).m}

private theorem cellCode (b : Bool) (h : Read E L)
    (x : SP E (fun i ↦ .idx (r i).val)) (y : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .idx ((L i).addr (.inr (b,(r i).val,(a i).val))).val) := by
  have two := Run.const E 2
  have col := two.packIndex y
    (v := fun _ ↦ finTwoEquiv.symm b) (Run.const E (finTwoEquiv.symm b).val)
  have idx := (h.m.mul two).packIndex x col
  refine ((Run.const E 3).add idx).congr fun i ↦ ?_
  rw [addr_at]
  rfl

private def prev {n : ℕ} (j : Fin n) : Fin n := ⟨j.val-1,by omega⟩

private theorem westCode (h : Read E L)
    (x : SP E (fun i ↦ .idx (r i).val)) (y : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .idx ((L i).addr (west (L i).p (r i) (a i))).val) := by
  have slot := h.blockCode ((h.p.sub (Run.one E)).sub x)
  have cell := cellCode true (a := fun i ↦ prev (a i)) h x (y.sub (Run.one E))
  refine ((y.eq (Run.const E 0)).iteIdx slot cell).congr fun i ↦ ?_
  unfold west
  split <;> rfl

private theorem southCode (h : Read E L)
    (x : SP E (fun i ↦ .idx (r i).val)) (y : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .idx ((L i).addr (south (r i) (a i) (L i).p)).val) := by
  have slot := h.blockCode (h.p.add y)
  have cell := cellCode false (r := fun i ↦ prev (r i)) h (x.sub (Run.one E)) y
  refine ((x.eq (Run.const E 0)).iteIdx slot cell).congr fun i ↦ ?_
  unfold south
  split <;> rfl

theorem arcTable (f : ∀ i, Arc (L i).p (L i).m → Value)
    (h : Read E L)
    (body : ∀ {Ξ : Type} {D : Env Ξ} {π : Ξ → Ω}, Lift D E π →
      ∀ {r : ∀ i, Fin (L (π i)).p} {a : ∀ i, Fin (L (π i)).m},
      SP D (fun i ↦ .idx (r i).val) → SP D (fun i ↦ .idx (a i).val) →
      ∀ j : Fin 3, SP D (fun i ↦ f (π i) (r i,a i,j))) :
    SP E (fun i ↦ .vec (L i).mArcs fun k ↦ f i ((arcId (L i).p (L i).m).symm k)) := by
  have three := Run.const E 3
  have arr : SP E (fun i ↦ .vec (L i).p fun u ↦ .vec ((L i).m * 3) fun v ↦
      f i (u,finProdFinEquiv.symm v)) := by
    refine h.p.vec fun D l x ↦ ?_
    have table : SP D (fun i ↦ .vec (L i.1).m fun v ↦ .vec 3 fun j ↦
        f i.1 (i.2,v,j)) := by
      refine (h.m.pull l).vec fun _ u y ↦ ?_
      exact Run.fixedVector (body (u.trans l) (x.pull u) y)
    exact table.gridBlock (three.pull l)
  exact arr.gridBlock (h.m.mul three)

theorem endsCode (h : Read E L) :
    SP E (fun i ↦ .vec (L i).mArcs fun j ↦ .idx ((L i).gadget.tail j).val) ∧
    SP E (fun i ↦ .vec (L i).mArcs fun j ↦ .idx ((L i).gadget.head j).val) := by
  constructor
  · refine arcTable (fun i e ↦ .idx ((L i).addr (tail e)).val) h ?_
    intro Ξ D π l r a x y j
    fin_cases j
    · exact westCode (h.pull l) x y
    · exact cellCode true (h.pull l) x y
    exact cellCode false (h.pull l) x y
  refine arcTable (fun i e ↦ .idx ((L i).addr (head e)).val) h ?_
  intro Ξ D π l r a x y j
  fin_cases j
  · exact cellCode false (h.pull l) x y
  · exact southCode (h.pull l) x y
  exact cellCode true (h.pull l) x y

end GroupOptimization.DeltaModularIP.Shared.FlowScalar.Layout

/-! # Compiling binary scalar pricing networks for explicit three-terminal menus -/

namespace GroupOptimization.DeltaModularIP.Shared.FlowScalar

open GroupSFM GroupSFM.Machine FlowPrivate TrimodularIP.Margin

namespace Layout

variable {Ω : Type} {E : Env Ω} {g : Ω → ℕ} {G : Ω → Type}
  {e : ∀ i, Fin (g i) ≃ G i} {T : ∀ i, Menu (G i)} {L : Ω → Layout}

private theorem diffCode (h : Read E L) (f : ∀ i, (L i).Fits (T i))
    (data : SP E (fun i ↦ (T i).input (e i)))
    {r : ∀ i, Fin (L i).p} {a : ∀ i, Fin (L i).m}
    (x : SP E (fun i ↦ .idx (r i).val)) (y : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ .rat (diff (L i).val (L i).p (r i) (a i))) := by
  have u := x.add (Run.one E)
  have v := y.add (Run.one E)
  have both := rectCode h f data u v (fun i ↦ (r i).isLt) (fun i ↦ (a i).isLt)
  have row := rectCode h f data u y (fun i ↦ (r i).isLt) (fun i ↦ (a i).isLt.le)
  have col := rectCode h f data x v (fun i ↦ (r i).isLt.le) (fun i ↦ (a i).isLt)
  have start := rectCode h f data x y (fun i ↦ (r i).isLt.le) (fun i ↦ (a i).isLt.le)
  exact ((both.subQ row).subQ (col.subQ start)).congr fun _ ↦ by simp [diff]

theorem networkCode (f : ∀ i, (L i).Fits (T i))
    (data : SP E (fun i ↦ (T i).input (e i))) :
    SP E (fun i ↦ (L i).gadget.input) := by
  have h := readCode f data
  obtain ⟨t,u⟩ := endsCode h
  have price : SP E (fun i ↦ .integerVector (L i).gadget.cost) := by
    refine arcTable (fun i j ↦ .rat (prices (L i).p (L i).m (L i).val j)) h ?_
    intro Ξ D π l r a x y j
    fin_cases j
    · exact (Run.zeroQ D).congr fun _ ↦ by simp [prices]
    · exact (Run.zeroQ D).congr fun _ ↦ by simp [prices]
    exact (diffCode (h.pull l) (fun i ↦ f (π i)) (data.pull l) x y).congr
      fun _ ↦ by simp [prices]
  have zero := Run.const E 0
  have key := h.keyCode zero zero (fun _ ↦ Nat.zero_le _) (fun _ ↦ Nat.zero_le _)
  have first := rectCode h f data zero zero (fun _ ↦ Nat.zero_le _) (fun _ ↦ Nat.zero_le _)
  have size := h.p.mul (h.m.mul (Run.const E 2))
  refine (size.both (t.both (u.both (price.both (key.both first))))).congr fun _ ↦ ?_
  simp [rect,Gadget.input,gadget,n]

end Layout

theorem scalarPricing :
    open ResiduePatterns in
    ∀ {Ω : Type} {src : Ω → Value} {g : Ω → ℕ} {G : Ω → Type} [∀ i, AddCommGroup (G i)]
      {e : ∀ i, Fin (g i) ≃ G i} {T : ∀ i, Menu (G i)},
      BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
      BitData src (fun i ↦ (T i).input (e i)) →
      (∀ i, 0 < (T i).size) → (∀ i, (T i).Exchange) →
      ∃ D : Ω → Gadget, BitData src (fun i ↦ (D i).input) ∧ ∀ i, (D i).Valid (T i) := by
  intro Ω src g G inst e T seed input pos h
  choose L fit using fun i ↦ Layout.exists_fits (T i) (pos i) (h i)
  refine ⟨fun i ↦ (L i).gadget,?_,fun i ↦ (fit i).valid (h i)⟩
  exact bitData_iff.mpr (Binary.map (bitData_iff.mp seed) (bitData_iff.mp input)
    fun _ data ↦ Layout.networkCode fit data)

end GroupOptimization.DeltaModularIP.Shared.FlowScalar
