import GroupOptimization.DeltaModularIP.Shared.RailOrder.RailOrientSecond

/-! # An exact encoding of the mark variables -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailRead

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block SquareTest Records Rails RailPlan RailOrder RailGrid Readout

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Marks (p : ℕ) := Fin p → Bits (Fin 3)

def valid [Fintype J] (P : J → Bits (Rim n)) (g : F → Bool → Rim n)
    (A : Set J) (z : Bits J) :=
  (∀ j ∈ A, z j = 0) ∧
    ∀ i, SquareTest.transpose P z (g i false) = SquareTest.transpose P z (g i true)

def letter (e : Equiv.Perm (Fin 3)) (m : Bits (Fin 3)) (b : Bool) (a : Fin 3) :=
  if b then Readout.bottom m a else Readout.top m (e a)

structure Decoder [Fintype J] (P : J → Bits (Rim n)) (f : Node p → Rim n)
    (g : F → Bool → Rim n) (A : Set J) (unit : Fin p → Fin 3 → J)
    (enc : Marks p → Bits J) (e : Equiv.Perm (Fin 3)) : Prop where
  includes : ∀ z, valid P g A (enc z)
  covers : ∀ x, valid P g A x → ∃ z, enc z = x
  units : ∀ z i a, enc z (unit i a) = z i a
  labels : ∀ z i, (∀ j, i < j → z j = 0) → ∀ b a,
    SquareTest.transpose P (enc z) (f (i,b,a)) = letter e (z i) b a

def display [Fintype J] (P : J → Bits (Rim n)) (f : Node p → Rim n)
    (enc : Marks p → Bits J) (x : Fin p → LadderInput) :
    Bits (Fin p × LadderLabel) :=
  let z := enc (fun i ↦ (x i).1)
  fun y ↦
    let i := y.1
    let v := (x i).2
    Sum.elim (x i).1 (Sum.elim
      (fun e ↦ v (e.1,e.2.castSucc) + v (e.1,e.2.succ))
      (Sum.elim (fun j ↦ v (false,j) + v (true,j))
        (fun t ↦ v t + SquareTest.transpose P z (f (i,t))))) y.2

end GroupOptimization.DeltaModularIP.Shared.RailRead

end

/-! # Reading a family of ladders from the pinned grid -/

namespace GroupOptimization.DeltaModularIP.Shared.RailRead

open Relations SquareTest RailGrid Readout

variable {J F : Type} {n p : ℕ}

private def pins (A : Set J) (B : Set (Grid.Edge n)) (g : F → Bool → Rim n) :
    Set (DualLabels n J) :=
  {k | Sum.elim (fun j ↦ j ∈ A) (Sum.elim (fun d ↦ d ∈ B) (fun t ↦ ∃ i b, g i b = t)) k}

private def index (unit : Fin p → Fin 3 → J) (d : Joint p → Grid.Edge n)
    (f : Node p → Rim n) (y : Fin p × LadderLabel) : DualLabels n J :=
  Sum.elim (fun a ↦ .inl (unit y.1 a))
    (Sum.elim (fun u ↦ .inr (.inl (d (.inl (y.1,u)))))
      (Sum.elim (fun a ↦ .inr (.inl (d (.inr (y.1,a)))))
        (fun t ↦ .inr (.inr (f (y.1,t)))))) y.2

variable [Fintype J] {P : J → Bits (Rim n)} {f : Node p → Rim n}
    {g : F → Bool → Rim n} {A : Set J} {B : Set (Grid.Edge n)}
    {unit : Fin p → Fin 3 → J} {enc : Marks p → Bits J} {e : Equiv.Perm (Fin 3)}

private theorem zero_iff (z : Bits J) (x : Bits (Grid.Vertex n)) :
    zeroAt (attached P) (pins A B g) (z,x) ↔
      (∀ j ∈ A, z j = 0) ∧ quiet B x ∧
        ∀ i b, x (rimCell (g i b)) = transpose P z (g i b) := by
  have cancel : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  constructor
  · intro h
    refine ⟨fun j hj ↦ h (.inl j) hj, fun d hd ↦ h (.inr (.inl d)) hd, ?_⟩
    exact fun i b ↦ (cancel _ _).mp (h (.inr (.inr (g i b))) ⟨i,b,rfl⟩)
  · rintro ⟨marks,q,eq⟩ (j|d|t) h
    · exact marks j h
    · exact q d h
    · obtain ⟨i,b,rfl⟩ := h
      exact (cancel _ _).mpr (eq i b)

private theorem read_eq (dec : Decoder P f g A unit enc e)
    (d : Joint p → Grid.Edge n) (y : Fin p → LadderInput) (x : Bits (Grid.Vertex n))
    (edge : ∀ u, Grid.difference n x (d u) = x (rimCell (f (terminal u false))) +
      x (rimCell (f (terminal u true))))
    (node : ∀ i t, x (rimCell (f (i,t))) = (y i).2 t) :
    attached P (enc (fun i ↦ (y i).1),x) ∘ index unit d f = display P f enc y := by
  funext label
  rcases label with ⟨i, a | u | a | t⟩
  · exact dec.units (fun i ↦ (y i).1) i a
  · exact (edge (.inl (i,u))).trans
      (congrArg₂ (· + ·) (node i (u.1,u.2.castSucc)) (node i (u.1,u.2.succ)))
  · exact (edge (.inr (i,a))).trans
      (congrArg₂ (· + ·) (node i (false,a)) (node i (true,a)))
  · exact congrArg (· + transpose P (enc (fun i ↦ (y i).1)) (f (i,t))) (node i t)

theorem extract :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Records Rails RailPlan RailOrder in
    ∀ {J F : Type} [Fintype J] {n p : ℕ} {P : J → Bits (Rim n)} {f : Node p → Rim n}
      {g : F → Bool → Rim n} {A : Set J} {unit : Fin p → Fin 3 → J}
      {enc : Marks p → Bits J} {e : Equiv.Perm (Fin 3)},
      network f g → Decoder P f g A unit enc e → extracts (attached P) (display P f enc) := by
  intro J F inst n p P f g A unit enc e net dec
  obtain ⟨B,d,read,lift⟩ := net
  refine ⟨pins A B g, index unit d f, ?_, ?_⟩
  · rintro ⟨z,x⟩ hz
    obtain ⟨marks,q,eq⟩ := (zero_iff z x).mp hz
    obtain ⟨same,edge⟩ := read x q
    obtain ⟨m,rfl⟩ := dec.covers z ⟨marks,fun i ↦
      (eq i false).symm.trans ((same i).trans (eq i true))⟩
    let y : Fin p → LadderInput := fun i ↦ (m i,fun t ↦ x (rimCell (f (i,t))))
    exact ⟨y, read_eq dec d y x edge (fun _ _ ↦ rfl)⟩
  · intro y
    let m : Marks p := fun i ↦ (y i).1
    obtain ⟨marks,same⟩ := dec.includes m
    obtain ⟨x,q,node,slots⟩ := lift (fun i ↦ (y i.1).2 i.2)
      (fun i ↦ transpose P (enc m) (g i false))
    refine ⟨(enc m,x), (zero_iff _ _).mpr ⟨marks,q,?_⟩,
      read_eq dec d y x (read x q).2 (fun i t ↦ node (i,t))⟩
    intro i b
    rw [slots]
    cases b
    · rfl
    · exact same i

theorem count :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Records Rails RailPlan RailOrder in
    ∀ {J F : Type} [Fintype J] {n p k : ℕ} {P : J → Bits (Rim n)} {f : Node p → Rim n}
      {g : F → Bool → Rim n} {A : Set J} {unit : Fin p → Fin 3 → J}
      {enc : Marks p → Bits J} {e : Equiv.Perm (Fin 3)},
      network f g → Decoder P f g A unit enc e → limited (attached P) k → p ≤ k := by
  intro J F inst n p k P f g A unit enc e net dec lim
  apply manyLadders (display P f enc) (fun _ ↦ e) _ (inheritFlags _ _ (extract net dec) k lim)
  intro x i hx j
  rcases j with a | u | a | t
  · rfl
  · rfl
  · rfl
  · exact congrArg ((x i).2 t + ·) (dec.labels (fun j ↦ (x j).1) i hx t.1 t.2)

end GroupOptimization.DeltaModularIP.Shared.RailRead

/-! # Summing a centered table over the groups -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailRead

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block SquareTest Records Rails RailPlan RailOrder RailGrid Readout

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Bundle (p : ℕ) (M : Type) := Fin p × Spot M

def weight [Fintype M] (D L : M → Bits R) (x : Bits (Bundle p M))
    (j : Fin p) (a : Spot R) :=
  ∑ i : Fin p, ∑ b : Spot M, x (i,b) *
    (if i < j then 0 else if i = j then entry D L b a else L b.2 a.2)

def groupFit [Fintype M] (D L : M → Bits R) (u : Plan R M W k)
    (x : Bits (Bundle p M)) :=
  (∀ i : Bundle p M, i.2 ∉ u.support → x i = 0) ∧ ∀ i : Laces p k,
    weight D L x i.1 (u.start i.2) = weight D L x i.1 (u.stop i.2)

def encode (u : Plan R M W k) (z : Fin p → Bits W) : Bits (Bundle p M) :=
  fun i ↦ u.encode (z i.1) i.2

def grouped (r : Fin (p*4) → M → J) (x : Bundle p M) := r (item x.1 x.2.1) x.2.2

end GroupOptimization.DeltaModularIP.Shared.RailRead

end

/-! # Reading and fitting a centered board group by group -/

namespace GroupOptimization.DeltaModularIP.Shared.RailRead

open Relations SquareTest Records RailPlan RailOrder Finset

variable {M R W : Type} [Fintype M] {p k : ℕ} {D L : M → Bits R}
    {u : Plan R M W k} {out : Bits W → Bits (Fin 3)}

private theorem agreement (solves : Solves D L u out) (x : Bits (Bundle p M))
    (i : Fin p) (a : Fin k) :
    weight D L x i (u.start a) = weight D L x i (u.stop a) ↔
    signal D L (fun b ↦ x (i,b)) (u.start a) = signal D L (fun b ↦ x (i,b)) (u.stop a) := by
  rw [← sub_eq_zero, weight, weight, ← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_univ _)]
  · simp [signal,sub_eq_zero]
  · intro j _ ne
    simp [ne, solves.stable a]

theorem groupFitResult :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Rails RailGrid Readout in
    ∀ {M R W : Type} [Fintype M] {p k : ℕ} {D L : M → Bits R} {u : Plan R M W k}
      {out : Bits W → Bits (Fin 3)}, Solves D L u out →
      ∀ x : Bits (Bundle p M), groupFit D L u x ↔ ∃ z, encode u z = x := by
  intro M R W _ p k D L u out solves x
  constructor
  · rintro ⟨off,matchAt⟩
    have localFit (i : Fin p) : fits D L u (fun b ↦ x (i,b)) :=
      ⟨fun b hb ↦ off (i,b) hb, fun a ↦ (agreement solves x i a).mp (matchAt (i,a))⟩
    refine ⟨fun i w ↦ x (i,u.keep w), ?_⟩
    funext ⟨i,b⟩
    exact congrFun (solves.unique _ (localFit i)) b
  · rintro ⟨z,rfl⟩
    refine ⟨fun i hi ↦ (solves.includes (z i.1)).1 i.2 hi, ?_⟩
    rintro ⟨i,a⟩
    exact (agreement solves _ i a).mpr ((solves.includes (z i)).2 a)

theorem groupRead :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Rails RailGrid Readout in
    ∀ {M R W : Type} [Fintype M] {p k : ℕ} {D L : M → Bits R} {u : Plan R M W k}
      {out : Bits W → Bits (Fin 3)}, Solves D L u out →
      ∀ (z : Fin p → Bits W) (i : Fin p), (∀ j, i < j → z j = 0) →
      ∀ a, weight D L (encode u z) i (u.target a) = out (z i) a := by
  intro M R W _ p k D L u out solves z i later a
  rw [weight, sum_eq_single_of_mem i (mem_univ _)]
  · simpa [signal, encode] using solves.labels (z i) a
  intro j _ ne
  rcases ne.lt_or_gt with lt | gt
  · simp [lt]
  · simp [encode, later j gt, solves.zero]

private theorem within {i : Fin p} {a b : Fin 4} (lt : a < b) : item i a < item i b := by
  rw [Fin.lt_def]
  simpa [item,finProdFinEquiv] using lt

theorem fold :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Rails RailGrid Readout in
    ∀ {J R M : Type} [Fintype M] {n p : ℕ} {P : J → Bits (Rim n)}
      {r : Fin (p*4) → M → J} {v : Fin (p*4) → R → Rim n} {D L : M → Bits R},
      board P r v 0 D L → ∀ (x : Bits (Bundle p M)) i a,
      SquareTest.transpose (P ∘ grouped r) x (group v i a) = weight D L x i a := by
  intro J R M _ n p P r v D L data x i a
  rw [SquareTest.transpose, Fintype.sum_prod_type, weight]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  rintro ⟨b,y⟩ _
  apply congrArg (x (j,b,y) * ·)
  rcases a with ⟨c,z⟩
  change block P r v (item j b) (item i c) y z =
    if j < i then 0 else if j = i then entry D L (b,y) (c,z) else L y z
  rcases lt_trichotomy j i with lt | rfl | gt
  · rw [ite_eq_left lt,(data.2 _ _ (lt_item lt b c)).1]
    rfl
  · simp only [lt_self_iff_false, ↓reduceIte,entry]
    rcases lt_trichotomy b c with lt | rfl | gt
    · rw [ite_eq_left lt,(data.2 _ _ (within lt)).1]
      rfl
    · simp [data.1]
    · rw [ite_eq_right gt.not_gt,ite_eq_right gt.ne',(data.2 _ _ (within gt)).2]
  · rw [ite_eq_right gt.not_gt,ite_eq_right gt.ne',(data.2 _ _ (lt_item gt c b)).2]

end GroupOptimization.DeltaModularIP.Shared.RailRead

/-! # Assembling the two independent tables -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RailRead

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block SquareTest Records Rails RailPlan RailOrder RailGrid Readout

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Pool (p : ℕ) := Bundle p Bool ⊕ Bundle p Unit

def pool {P : J → Bits (Rim n)} (q : Pattern P h (p*4)) (rev : Bool) : Pool p → J :=
  Sum.elim (grouped q.first.row) (grouped (single (sampleRow q rev)))

def leftHalf (x : Bits (Pool p)) := x ∘ Sum.inl
def rightHalf (x : Bits (Pool p)) := x ∘ Sum.inr

structure Split (Q : Pool p → Bits (Rim n)) (v : Fin (p*4) → Fin 3 → Rim n)
    (w : Fin (p*4) → Arm → Rim n) (U : Bool → Bits (Fin 3)) (D L : Unit → Bits Arm) : Prop where
  first : ∀ x i a, SquareTest.transpose Q x (group v i a) =
    weight Laminar.triple U (leftHalf x) i a
  second : ∀ x i a, SquareTest.transpose Q x (group w i a) =
    weight D L (rightHalf x) i a

def unused (u : Upper k) (s : Lower l) : Set (Pool p) :=
  {i | Sum.elim (fun b ↦ b.2 ∉ u.support) (fun b ↦ b.2 ∉ s.support) i}

def tiesAt (v : Fin (p*4) → Fin 3 → Rim n) (w : Fin (p*4) → Arm → Rim n)
    (u : Upper k) (s : Lower l) :=
  Sum.elim (links v u) (links w s)

def outlets (v : Fin (p*4) → Fin 3 → Rim n) (w : Fin (p*4) → Arm → Rim n)
    (u : Upper k) (s : Lower l) (e : Equiv.Perm (Fin 3)) (b : Bool) :=
  paired (route v (u.target ∘ e)) (route w (s.target ∘ orient b))

end GroupOptimization.DeltaModularIP.Shared.RailRead

end

/-! # Separation of the two grouped rail readings -/

namespace GroupOptimization.DeltaModularIP.Shared.RailRead

open Function Relations SquareTest Records Rails RailPlan RailOrder

private theorem groupedInj {J M : Type} {p : ℕ} {r : Fin (p*4) → M → J}
    (h : Injective (uncurry r)) : Injective (grouped r) := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ eq
  have e : (item i a,b) = (item j c,d) := h eq
  obtain ⟨row,rfl⟩ := Prod.mk.inj e
  have same : (i,a) = (j,c) := finProdFinEquiv.injective row
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  rfl

theorem poolInj :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block RailGrid Readout in
    ∀ {J : Type} {n h p : ℕ} {P : J → Bits (Rim n)} (q : Pattern P h (p*4)) (rev : Bool),
      Injective (pool q rev) := by
  intro J n h p P q rev
  have right : Injective (uncurry (single (sampleRow q rev))) := by
    rintro ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩ eq
    have same : i = j := (transformInvol rev).injective (q.rows eq)
    rw [same]
  rintro (i|i) (j|j) eq
  · exact congrArg Sum.inl (groupedInj q.first.rows eq)
  · exact (q.outside (item i.1 i.2.1) (transform rev (item j.1 j.2.1)) i.2.2 eq).elim
  · exact (q.outside (item j.1 j.2.1) (transform rev (item i.1 i.2.1)) j.2.2 eq.symm).elim
  · exact congrArg Sum.inr (groupedInj right eq)

theorem separateOf (fold : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block RailGrid Readout in
    ∀ {J R M : Type} [Fintype M] {n p : ℕ} {P : J → Bits (Rim n)}
      {r : Fin (p*4) → M → J} {v : Fin (p*4) → R → Rim n} {D L : M → Bits R},
      board P r v 0 D L → ∀ (x : Bits (Bundle p M)) i a,
      SquareTest.transpose (P ∘ grouped r) x (group v i a) = weight D L x i a)) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block RailGrid Readout in
    ∀ {J : Type} {n h p : ℕ} {P Q : J → Bits (Rim n)} (q : Pattern P h (p*4))
      (rev : Bool), Centered q rev Q → Split (Q ∘ pool q rev) q.first.col (sampleCol q rev)
        (firstTail q) (fun _ ↦ q.diag - eraser q rev) (fun _ ↦ q.low - q.high) := by
  intro J n h p P Q q rev center
  constructor
  · intro x i a
    rw [← fold center.first (leftHalf x) i a]
    unfold SquareTest.transpose
    rw [Fintype.sum_sum_type]
    have hzero : ∑ t : Bundle p Unit, x (.inr t) *
        (Q ∘ pool q rev) (.inr t) (group q.first.col i a) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have z := center.horizontal (transform rev (item t.1 t.2.1)) (item i a.1) a.2
      exact (congrArg (x (.inr t) * ·) z).trans (mul_zero _)
    rw [hzero,add_zero]
    rfl
  · intro x i a
    rw [← fold center.second (rightHalf x) i a]
    unfold SquareTest.transpose
    rw [Fintype.sum_sum_type]
    have hzero : ∑ t : Bundle p Bool, x (.inl t) *
        (Q ∘ pool q rev) (.inl t) (group (sampleCol q rev) i a) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have z := center.vertical (item t.1 t.2.1) (transform rev (item i a.1)) t.2.2 a.2
      exact (congrArg (x (.inl t) * ·) z).trans (mul_zero _)
    rw [hzero,zero_add]
    rfl

theorem constraint :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block RailGrid Readout in
    ∀ {p n k l : ℕ} {Q : Pool p → Bits (Rim n)} {v : Fin (p*4) → Fin 3 → Rim n}
      {w : Fin (p*4) → Arm → Rim n} {U : Bool → Bits (Fin 3)} {D L : Unit → Bits Arm},
      Split Q v w U D L → ∀ (u : Upper k) (s : Lower l) x,
      valid Q (tiesAt v w u s) (unused u s) x ↔
        groupFit Laminar.triple U u (leftHalf x) ∧ groupFit D L s (rightHalf x) := by
  intro p n k l Q v w U D L split u s x
  have tieL (i : Laces p k) (b : Bool) :
      SquareTest.transpose Q x (tiesAt v w u s (.inl i) b) =
      weight Laminar.triple U (leftHalf x) i.1 (if b then u.stop i.2 else u.start i.2) :=
    split.first x i.1 _
  have tieR (i : Laces p l) (b : Bool) :
      SquareTest.transpose Q x (tiesAt v w u s (.inr i) b) =
      weight D L (rightHalf x) i.1 (if b then s.stop i.2 else s.start i.2) :=
    split.second x i.1 _
  constructor
  · rintro ⟨off,ties⟩
    refine ⟨⟨fun i h ↦ off (.inl i) h,?_⟩,⟨fun i h ↦ off (.inr i) h,?_⟩⟩
    · exact fun i ↦ (tieL i false).symm.trans ((ties (.inl i)).trans (tieL i true))
    · exact fun i ↦ (tieR i false).symm.trans ((ties (.inr i)).trans (tieR i true))
  · rintro ⟨⟨offL,tie1⟩,⟨offR,tie2⟩⟩
    constructor
    · rintro (i|i) hi
      · exact offL i hi
      · exact offR i hi
    · rintro (i|i)
      · exact (tieL i false).trans ((tie1 i).trans (tieL i true).symm)
      · exact (tieR i false).trans ((tie2 i).trans (tieR i true).symm)

end GroupOptimization.DeltaModularIP.Shared.RailRead

/-! # Retaining an injective sublist of the marked rows -/

namespace GroupOptimization.DeltaModularIP.Shared.RailRead

open Function Relations SquareTest Readout

theorem crop :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Block Records Rails RailPlan RailOrder RailGrid in
    ∀ {J K : Type} [Fintype J] [Fintype K] {n k : ℕ} (P : J → Bits (Rim n)) (r : K → J),
      Injective r → limited (attached P) k → limited (attached (P ∘ r)) k := by
  intro J K _ _ n k P r inj bound
  apply inheritFlags _ _ _ k bound
  let A : Set (DualLabels n J) := Sum.inl '' (Set.range r)ᶜ
  let labels : DualLabels n K → DualLabels n J := Sum.map r id
  have read (x : Bits J) (y : Bits (Grid.Vertex n)) (zero : ∀ j ∉ Set.range r, x j = 0) :
      attached P (x,y) ∘ labels = attached (P ∘ r) (x ∘ r,y) := by
    funext i
    rcases i with j | e | t
    · rfl
    · rfl
    change y (rimCell t) + transpose P x t = y (rimCell t) + transpose (P ∘ r) (x ∘ r) t
    apply congrArg (y (rimCell t) + ·)
    symm
    refine Fintype.sum_of_injective r inj _ _ ?_ (fun _ ↦ rfl)
    intro j off
    rw [zero j off,zero_mul]
  refine ⟨A,labels,?_,?_⟩
  · rintro ⟨x,y⟩ pin
    exact ⟨_,read x y (fun j off ↦ pin _ ⟨j,off,rfl⟩)⟩
  · rintro ⟨x,y⟩
    let z := extend r x 0
    have zero : ∀ j ∉ Set.range r, z j = 0 := fun _ off ↦ extend_apply' _ _ _ off
    have eq : z ∘ r = x := funext fun i ↦ inj.extend_apply _ _ i
    refine ⟨(z,y),?_,?_⟩
    · rintro _ ⟨j,off,rfl⟩
      exact zero j off
    · rw [read z y zero,eq]

end GroupOptimization.DeltaModularIP.Shared.RailRead

/-! # Combining the two mark encodings and their readings -/

namespace GroupOptimization.DeltaModularIP.Shared.RailRead

open Relations RailPlan RailOrder Readout

variable {p k l : ℕ}

private def upperBits (z : Marks p) (i : Fin p) : Bits Bool :=
  fun b ↦ z i (if b then 1 else 0)

private def lowerBits (z : Marks p) (i : Fin p) : Bits Unit :=
  fun _ ↦ z i 2

private def both (u : Upper k) (s : Lower l) (z : Marks p) : Bits (Pool p) :=
  Sum.elim (encode u (upperBits z)) (encode s (lowerBits z))

private def keep (u : Upper k) (s : Lower l) (i : Fin p) : Fin 3 → Pool p :=
  ![.inl (i,u.keep false), .inl (i,u.keep true), .inr (i,s.keep ())]

private theorem combine_bits (u : Upper k) (s : Lower l)
    (x : Bits (Pool p)) (y : Fin p → Bits Bool) (z : Fin p → Bits Unit)
    (hy : encode u y = leftHalf x) (hz : encode s z = rightHalf x) :
    ∃ m, both u s m = x := by
  let m : Marks p := fun i ↦ ![y i false,y i true,z i ()]
  have first : upperBits m = y := by funext i b; cases b <;> rfl
  have second : lowerBits m = z := by funext i b; cases b; rfl
  refine ⟨m, ?_⟩
  rw [both, first, second, hy, hz]
  funext j
  cases j <;> rfl

private theorem symmetric (z : Marks p) (i : Fin p) (b : Bool) (a : Fin 3) :
    stripe (lowerBits z i) (orient b a) = bottom (z i) a := by
  cases b <;> fin_cases a <;> rfl

theorem combineOf (constraint : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block SquareTest Records Rails RailGrid in
    ∀ {p n k l : ℕ} {Q : Pool p → Bits (Rim n)} {v : Fin (p*4) → Fin 3 → Rim n}
      {w : Fin (p*4) → Arm → Rim n} {U : Bool → Bits (Fin 3)} {D L : Unit → Bits Arm},
      Split Q v w U D L → ∀ (u : Upper k) (s : Lower l) x,
      valid Q (tiesAt v w u s) (unused u s) x ↔
        groupFit Laminar.triple U u (leftHalf x) ∧ groupFit D L s (rightHalf x))) (groupFitResult : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block SquareTest Records Rails RailGrid in
    ∀ {M R W : Type} [Fintype M] {p k : ℕ} {D L : M → Bits R} {u : Plan R M W k}
      {out : Bits W → Bits (Fin 3)}, Solves D L u out →
      ∀ x : Bits (Bundle p M), groupFit D L u x ↔ ∃ z, encode u z = x))
    (groupRead : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block SquareTest Records Rails RailGrid in
    ∀ {M R W : Type} [Fintype M] {p k : ℕ} {D L : M → Bits R} {u : Plan R M W k}
      {out : Bits W → Bits (Fin 3)}, Solves D L u out →
      ∀ (z : Fin p → Bits W) (i : Fin p), (∀ j, i < j → z j = 0) →
      ∀ a, weight D L (encode u z) i (u.target a) = out (z i) a)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block SquareTest Records Rails RailGrid in
    ∀ {p n k l : ℕ} {Q : Pool p → Bits (Rim n)} {v : Fin (p*4) → Fin 3 → Rim n}
      {w : Fin (p*4) → Arm → Rim n} {U : Bool → Bits (Fin 3)} {D L : Unit → Bits Arm}
      {u : Upper k} {s : Lower l},
      Split Q v w U D L → Solves Laminar.triple U u colors → Solves D L s stripe →
      ∀ (e : Equiv.Perm (Fin 3)) (b : Bool), ∃ unit enc,
        Decoder Q (outlets v w u s e b) (tiesAt v w u s) (unused u s) unit enc e := by
  intro p n k l Q v w U D L u s splitQ hu hs e b
  refine ⟨keep u s, both u s, ?_⟩
  constructor
  · intro z
    exact (constraint splitQ u s _).mpr
      ⟨(groupFitResult hu _).mpr ⟨upperBits z,rfl⟩,
       (groupFitResult hs _).mpr ⟨lowerBits z,rfl⟩⟩
  · intro x hx
    obtain ⟨left,right⟩ := (constraint splitQ u s x).mp hx
    obtain ⟨y,hy⟩ := (groupFitResult hu _).mp left
    obtain ⟨z,hz⟩ := (groupFitResult hs _).mp right
    exact combine_bits u s x y z hy hz
  · intro z i a
    fin_cases a
    · exact congrFun (hu.units (upperBits z i)) false
    · exact congrFun (hu.units (upperBits z i)) true
    · exact congrFun (hs.units (lowerBits z i)) ()
  · intro z i off bit a
    cases bit
    · have zero (j) (lt : i < j) : upperBits z j = 0 := by
        funext t
        simp [upperBits, off j lt]
      exact (splitQ.first (both u s z) i (u.target (e a))).trans
        (groupRead hu (upperBits z) i zero (e a))
    · have zero (j) (lt : i < j) : lowerBits z j = 0 := by
        funext t
        simp [lowerBits, off j lt]
      exact (splitQ.second (both u s z) i (s.target (orient b a))).trans
        ((groupRead hs (lowerBits z) i zero (orient b a)).trans (symmetric z i b a))

end GroupOptimization.DeltaModularIP.Shared.RailRead
