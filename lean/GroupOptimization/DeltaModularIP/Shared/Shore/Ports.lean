import GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayOrder
import GroupOptimization.DeltaModularIP.Shared.PortChart.PortNormalize
import GroupOptimization.DeltaModularIP.Shared.PortMap.PortPanel

/-! # Partitioning the labels into numbered private blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

abbrev Family (n : ℕ) := Fin n → Finset (Fin n)
abbrev Domain {n : ℕ} (S : Family n) (i : Fin n) := Fin (S i).card
abbrev Cells {n : ℕ} (S : Family n) := Labels (Domain S) Empty

variable {n : ℕ} {S : Family n} {p : Fin n → ℕ}

def Partition (S : Family n) : Prop := ∀ j, ∃! i, j ∈ S i

def label (S : Family n) (i : Fin n) : Domain S i → Fin n :=
  (S i).orderEmbOfFin rfl

def physical (S : Family n) : Cells S → Fin n :=
  Sum.elim (fun ij ↦ label S ij.1 ij.2) Empty.elim

def ports (n : ℕ) : Fin (n*3) ≃ Ports (Fin n) Empty :=
  finProdFinEquiv.symm.trans (Equiv.sumEmpty _ Empty).symm

def Fitted (L : Rational n) (S : Family n) : Prop :=
  ∀ i, PortChart.ready (segment L (S i) true) (segment L (S i) false)

def Correct (L : Rational n) (S : Family n) (D : Boards (Domain S) p) : Prop :=
  ∀ i, PortChart.realizes (D i) (segment L (S i) true) (segment L (S i) false)

/-- The relation allows independently chosen private extensions.
Every local functional annihilating the private words reads an edge. -/
structure View {V : Type} (L : Rational n) (W : Space n) (S : Family n)
    (R : (Fin n → Bin) → (V → Bin) → Prop) : Prop where
  covers : ∀ w, w ∈ W ↔ ∃ x, R w x
  extendsTo : ∀ x, ∃ w, R w x
  read : ∀ i (f : (Domain S i → Bin) →ₗ[Bin] Bin),
    (∀ u ∈ modTwo (segment L (S i) true), f u = 0) →
    ∃ a z, ∀ w x, R w x → f (w ∘ label S i) = x z - x a

def graphic (L : Rational n) (W : Space n) (S : Family n) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (R : (Fin n → Bin) → (V → Bin) → Prop), View L W S R

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # From an encoded partition to a collection of integral readers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ} {S : Family n} {p : Fin n → ℕ}

def masks (S : Family n) : Value := .vec n fun i ↦ .mask (S i)

def blocks (S : Family n) (D : Boards (Domain S) p) : Value :=
  .vec n fun i ↦ PortChart.boardData (D i)

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # Coordinates for the global matrices of a partition -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ} {S : Family n} {p : Fin n → ℕ}

def rowKeys {f : ℕ} (ρ : Fin f ≃ Rows p) : Value :=
  .vec f fun j ↦ .pair (.idx (ρ j).1.val) (.idx (ρ j).2.val)

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # A signed comparison from an encoded partition -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ} {S : Family n} {p : Fin n → ℕ}
variable {f r t : ℕ}

def covering (L : Rational n) (S : Family n) (k : ℕ) :=
  ∃ W : Space n, distance (modTwo L) W ≤ k ∧ graphic L W S

def exponent (h k : ℕ) := ThreeRead.cost h (RecoverGraph.limit (2*k))
def radius (h k : ℕ) := ThreeRead.radius h (RecoverGraph.limit (2*k))

def data (S : Family n) (D : Boards (Domain S) p)
    (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ) :=
  Value.pair (masks S) (.pair (blocks S D) (.pair F.encode (F.result A)))

def supplied (q n : ℕ) (X : Rational n) (y : Value) :=
  ∃ (S : Family n) (p : Fin n → ℕ) (D : Boards (Domain S) p)
    (e : Fin n ≃ Cells S) (f t : ℕ) (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ),
    Partition S ∧ (∀ i, (D i).Valid) ∧ ⇑e.symm = physical S ∧
    panelMatches D (ports n) e F ∧
    (∀ j, Gain.Reading.Simple (A j)) ∧ Gain.Reading.grounded A ∧
    Stable.Clause.Packing (Gain.Reading.physical A) q ∧
    allowed ℚ D (copies (Actual.readings ℚ A) (ports n).symm) ∧
    Stack F A ∧ X = F.space A ∧ Flow.WingFamily q n X ∧
    Cap.rho X ≤ 2^q ∧ ThreeRead.dyadic X ∧ y = data S D F A

def answer (h k : ℕ) (L : Rational n) (S : Family n) (y : Value) :=
  (¬ covering L S k ∧ y = noResult) ∨
  ∃ (X : Rational n) (z : Value), distance L X ≤ radius h k ∧
    supplied (exponent h k) n X z ∧ y = withResult z

def wrap (S : Family n) (D : Boards (Domain S) p) (F : PortMap.Panel n (n*3) f) (y : Value) :=
  match y with
  | .pair (.bit true) z => withResult (.pair (masks S) (.pair (blocks S D) (.pair F.encode z)))
  | _ => noResult

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # Components of the private space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ}

def stays (Q : Rational n) (X : Set (Fin n)) : Prop :=
  ∀ z ∈ Q, X.indicator z ∈ Q

def same (Q : Rational n) (a b : Fin n) : Prop :=
  ∀ X, stays Q X → (a ∈ X ↔ b ∈ X)

def groupOf (Q : Rational n) (a : Fin n) : Finset (Fin n) :=
  univ.filter (same Q a)

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # Refining a partition into private components -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ} {S : Family n} {p : Fin n → ℕ}

def block (Q P : Rational n) :=
  Q ≤ P ∧ Cap.rho Q = 1 ∧ Cap.rho P = 1 ∧ PortChart.tagged (modTwo Q) (modTwo P)

def Promising (L : Rational n) (S : Family n) :=
  ∀ i, block (segment L (S i) true) (segment L (S i) false)

def Refinement (L : Rational n) (S T : Family n) :=
  ∀ i (j : Domain S i),
    let Q := segment L (S i) true
    T (label S i j) = if ∀ b, same Q j b → j ≤ b
      then (groupOf Q j).image (label S i) else ∅

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! # Restrictions to a private component -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

variable {n : ℕ}

def subpiece (Q : Rational n) (A : Finset (Fin n)) :=
  stays Q ↑A ∧ PortSign.linked (dual (segment Q A false))

end GroupOptimization.DeltaModularIP.Shared.Shore

end

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Binary DisplayTree
open private indicator_dual from GroupOptimization.DeltaModularIP.Shared.PortSign.PortRigidity
open scoped Classical

variable {n : ℕ} {Q : Rational n}

private theorem inter {X Y : Set (Fin n)} (hx : stays Q X) (hy : stays Q Y) :
    stays Q (X ∩ Y) := by
  intro z hz
  have eq : (X ∩ Y).indicator z = X.indicator (Y.indicator z) := by
    funext j
    by_cases h : j ∈ X <;> simp [Set.indicator,h]
  rw [eq]
  exact hx _ (hy z hz)

private theorem complement {X : Set (Fin n)} (hx : stays Q X) : stays Q Xᶜ := by
  intro z hz
  have eq : Xᶜ.indicator z = z - X.indicator z := by
    funext j
    by_cases h : j ∈ X <;> simp [h]
  rw [eq]
  exact Q.sub_mem hz (hx z hz)

private theorem stable (Q : Rational n) (a : Fin n) : stays Q ↑(groupOf Q a) := by
  let sets := {X : Set (Fin n) | a ∈ X ∧ stays Q X}
  have full : Set.univ ∈ sets := ⟨Set.mem_univ _, fun _ h ↦ by simpa using h⟩
  obtain ⟨X,⟨ha,hx⟩,least⟩ := Set.exists_min_image sets Set.ncard sets.toFinite ⟨_,full⟩
  have sub (Y) (hy : stays Q Y) (h : a ∈ Y) : X ⊆ Y := by
    have eq : X ∩ Y = X := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (least _ ⟨⟨ha,h⟩,inter hx hy⟩)
    exact eq ▸ Set.inter_subset_right
  have eq : (groupOf Q a : Set (Fin n)) = X := by
    ext b
    simp only [groupOf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h ↦ (h X hx).mp ha
    intro hb Y hy
    exact ⟨fun h ↦ sub Y hy h hb, fun h ↦ by_contra fun hn ↦ sub Yᶜ (complement hy) hn hb h⟩
  rwa [eq]

private theorem lift {X : Finset (Fin n)} (hx : stays Q ↑X) (S : Set (Fin X.card))
    (cut : ∀ z ∈ dual (segment Q X false), S.indicator z ∈ dual (segment Q X false)) :
    stays Q (X.orderEmbOfFin rfl '' S) := by
  intro z hz
  let f := X.orderEmbOfFin rfl
  have onSeg : z ∘ f ∈ segment Q X false :=
    ⟨_,mem_project.mpr ⟨z,hz,rfl⟩,rfl⟩
  have localMem : S.indicator (z ∘ f) ∈ segment Q X false := by
    rw [← dual_dual (segment Q X false)] at onSeg ⊢
    exact indicator_dual cut _ onSeg
  obtain ⟨y,hy,eq⟩ := Replication.mem_copies.mp localMem
  obtain ⟨u,hu,rfl⟩ := mem_project.mp hy
  suffices h : (f '' S).indicator z = (X : Set (Fin n)).indicator u from h.symm ▸ hx u hu
  funext b
  by_cases hb : b ∈ X
  · have ran : Set.range f = (X : Set (Fin n)) := X.range_orderEmbOfFin rfl
    obtain ⟨i,rfl⟩ := ran.ge hb
    rw [Set.indicator_of_mem (show f i ∈ (X : Set (Fin n)) from hb)]
    change _ = u (f i)
    rw [show u (f i) = S.indicator (z ∘ f) i from congrFun eq i]
    simp [Set.indicator, f.injective.mem_set_image]
  have out : b ∉ f '' S := by
    rintro ⟨i,_,rfl⟩
    exact hb (X.orderEmbOfFin_mem rfl i)
  simp [out,hb]

theorem component :
    open Finset Matrix Module Function in
    open PortMinor Saturation PortMap Replication in
    open PortChart (Bin) in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {n : ℕ} (Q : Rational n) (a : Fin n),
      stays Q ↑(groupOf Q a) ∧
      PortSign.linked (dual (segment Q (groupOf Q a) false)) := by
  intro n Q a
  refine ⟨stable Q a, ?_⟩
  intro S cut
  let X := groupOf Q a
  let f := X.orderEmbOfFin rfl
  have close := lift (stable Q a) S cut
  have rule (j : Fin X.card) : a ∈ f '' S ↔ j ∈ S := by
    have mem : f j ∈ groupOf Q a := X.orderEmbOfFin_mem rfl j
    have h : same Q a (f j) := (Finset.mem_filter.mp mem).2
    exact (h (f '' S) close).trans (f.injective.mem_set_image)
  by_cases hit : a ∈ f '' S
  · exact .inr (Set.eq_univ_of_forall (fun j ↦ (rule j).mp hit))
  exact .inl (Set.eq_empty_of_forall_notMem (fun j h ↦ hit ((rule j).mpr h)))

end GroupOptimization.DeltaModularIP.Shared.Shore

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Matrix Binary PortMinor Saturation PortMap Replication DisplayTree Subdivision
open PortChart (Bin)

variable {n r : ℕ}

private theorem privateTU {T : Matrix (Fin r) (Fin n) ℤ} {a b : Fin n → ℤ}
    {x y : Fin 0 → ℚ} (given : Given T a b x y) : T.IsTotallyUnimodular := by
  cases given with
  | none tu _ => exact tu
  | edge _ _ tu _ => exact tu.submatrix Fin.succ id
  | pair _ _ _ _ tu _ => exact tu.submatrix (fun i : Fin r ↦ i.succ.succ) Sum.inl

private def reading (B : Board (Fin n) r) (j : Fin 3) : (Fin n → Bin) →ₗ[Bin] Bin where
  toFun w :=
    let x := w ⬝ᵥ (fun k ↦ (B.x k : Bin))
    let y := w ⬝ᵥ (fun k ↦ (B.y k : Bin))
    ![x,y,x+y] j
  map_add' := by
    intro x y
    fin_cases j <;> simp [add_dotProduct]
    abel
  map_smul' := by
    intro s x
    fin_cases j <;> simp [smul_dotProduct, mul_add]

private theorem quiet {B : Board (Fin n) r} {Q P : Submodule ℚ (Fin n → ℚ)}
    (h : PortChart.realizes B Q P) (j : Fin 3) (w : Fin n → Bin) (hw : w ∈ modTwo Q) :
    reading B j w = 0 := by
  have tu := privateTU (h.1.model (0 : Fin 0 → ℚ) 0 (fun _ ↦ rfl) (fun _ ↦ rfl))
  have eq : Cap.rowSpace B.T = Q := h.2.1
  rw [← eq, (tu_lift tu).2] at hw
  obtain ⟨left,right⟩ := private_zero (K := Bin) h.1 hw
  fin_cases j <;> simp [reading,left,right]

theorem compatibleSpace :
    open Finset Module Function in
    open scoped Classical in
    ∀ {n : ℕ} (S : Family n) {p : Fin n → ℕ} (D : Boards (Domain S) p)
      (L : Rational n) (W : Space n), Correct L S D → graphic L W S →
      compatible D (copies W (physical S)) := by
  rintro n S p D L W correct ⟨V,fin,R,view⟩
  choose a z law using fun i j ↦ view.read i (reading (D i) j) (quiet (correct i) j)
  let u : Ports (Fin n) Empty → V := Sum.elim (Function.uncurry a) Empty.elim
  let v : Ports (Fin n) Empty → V := Sum.elim (Function.uncurry z) Empty.elim
  have eq (w x) (h : R w x) :
      pull Bin D (read Bin (physical S) w) = diff Bin u v x := by
    funext e
    rcases e with ⟨i,j⟩ | e
    · exact law i j w x h
    exact Empty.elim e
  refine ⟨V,fin,u,v,?_⟩
  apply le_antisymm
  · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    obtain ⟨x,h⟩ := (view.covers w).mp hw
    exact ⟨x,(eq w x h).symm⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨w,h⟩ := view.extendsTo x
  exact ⟨_,⟨w,(view.covers w).mpr ⟨x,h⟩,rfl⟩,eq w x h⟩

end GroupOptimization.DeltaModularIP.Shared.Shore

end

/-! The port number determines a block and one of its three channel coordinates. -/

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Matrix PortMap GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}

private theorem triple {s : Ω → Fin 3} {x y z : Ω → ℤ}
    (key : SP E (fun i ↦ .idx (s i).val))
    (a : SP E (fun i ↦ .rat (x i))) (b : SP E (fun i ↦ .rat (y i)))
    (c : SP E (fun i ↦ .rat (z i))) :
    SP E (fun i ↦ .rat (![x i,y i,z i] (s i) : ℤ)) := by
  refine ((key.eq (Run.zero E)).ite a ((key.eq (Run.one E)).ite b c)).congr fun i ↦ ?_
  generalize s i = t
  fin_cases t <;> rfl

private theorem entries (pos : (
    open Finset Module Function in
    open Binary PortMinor Saturation Replication DisplayTree in
    open PortChart (Bin) in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Family (n i)}
      {e : ∀ i, Fin (n i) ≃ Cells (S i)} {x : ∀ i, Fin (n i)},
      SP E (fun i ↦ masks (S i)) → SP E (fun i ↦ .idx (x i).val) →
      (∀ i, ⇑(e i).symm = physical (S i)) →
      ∃ (a : ∀ i, Fin (n i)) (j : ∀ i, Domain (S i) (a i)),
        (∀ i, e i (x i) = .inl ⟨a i,j i⟩) ∧
        SP E (fun i ↦ .idx (a i).val) ∧ SP E (fun i ↦ .idx (j i).val))) {S : ∀ i, Family (n i)}
    {p : ∀ i, Fin (n i) → ℕ} {D : ∀ i, Boards (Domain (S i)) (p i)}
    {e : ∀ i, Fin (n i) ≃ Cells (S i)} {x : ∀ i, Fin (n i)}
    {k : ∀ i, Fin (n i * 3)}
    (sets : SP E (fun i ↦ masks (S i))) (data : SP E (fun i ↦ blocks (S i) (D i)))
    (ok : ∀ i, ⇑(e i).symm = physical (S i))
    (col : SP E (fun i ↦ .idx (x i).val)) (key : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .rat (send (D i) (e i (x i)) (ports (n i) (k i)))) ∧
    SP E (fun i ↦ .rat (receive (D i) (ports (n i) (k i)) (e i (x i)))) := by
  obtain ⟨a,j,atCell,group,localKey⟩ := pos (x := x) sets col ok
  let u (i) : Fin (n i) × Fin 3 := finProdFinEquiv.symm (k i)
  have same : SP E (fun i ↦ .bit (decide (a i = (u i).1))) :=
    group.eqFin (sets.len.gridRow (Run.const E 3) key)
  have index : SP E (fun i ↦ .idx (u i).2.val) := (Run.const E 3).unpackVertex sets.len key
  have board := data.get (i := a) group
  have atPort (i) : ports (n i) (k i) = .inl (u i) := rfl
  constructor
  · have X := board.snd.fst.entry (j := j) localKey
    have Y := board.snd.snd.entry (j := j) localKey
    have read := triple (s := fun i ↦ (u i).2)
      (z := fun i ↦ (D i (a i)).x (j i) + (D i (a i)).y (j i))
      index X Y ((X.addQ Y).congr fun _ ↦ by simp)
    refine (same.ite read (Run.zeroQ E)).congr fun i ↦ ?_
    rw [atCell,atPort]
    by_cases h : a i = (u i).1 <;> simp [send,h]
  have A := board.fst.snd.fst.entry (j := j) localKey
  have B := board.fst.snd.snd.entry (j := j) localKey
  have write := triple (s := fun i ↦ (u i).2) (z := fun _ ↦ 0) index A B
    ((Run.zeroQ E).congr fun _ ↦ by simp)
  refine (same.ite write (Run.zeroQ E)).congr fun i ↦ ?_
  rw [atCell,atPort]
  by_cases h : a i = (u i).1
  · simp [receive,h]
  simp [receive,h,Ne.symm h]

theorem toPortsOf (pos : (
    open Finset Module Function in
    open Binary PortMinor Saturation Replication DisplayTree in
    open PortChart (Bin) in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Family (n i)}
      {e : ∀ i, Fin (n i) ≃ Cells (S i)} {x : ∀ i, Fin (n i)},
      SP E (fun i ↦ masks (S i)) → SP E (fun i ↦ .idx (x i).val) →
      (∀ i, ⇑(e i).symm = physical (S i)) →
      ∃ (a : ∀ i, Fin (n i)) (j : ∀ i, Domain (S i) (a i)),
        (∀ i, e i (x i) = .inl ⟨a i,j i⟩) ∧
        SP E (fun i ↦ .idx (a i).val) ∧ SP E (fun i ↦ .idx (j i).val))) :
    open Finset Module Function in
    open Binary PortMinor Saturation Replication DisplayTree in
    open PortChart (Bin) in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Family (n i)}
      {p : ∀ i, Fin (n i) → ℕ} {D : ∀ i, Boards (Domain (S i)) (p i)} {e : ∀ i, Fin (n i) ≃ Cells (S i)},
      SP E (fun i ↦ masks (S i)) → SP E (fun i ↦ blocks (S i) (D i)) →
      (∀ i, ⇑(e i).symm = physical (S i)) →
      SP E (fun i ↦ .integerMatrix ((send (D i)).submatrix (e i) (ports (n i)))) ∧
      SP E (fun i ↦ .integerMatrix ((receive (D i)).submatrix (ports (n i)) (e i))) := by
  intro Ω E n S p D e sets data ok
  have dim := sets.len.mul (Run.const E 3)
  constructor
  · refine sets.len.vec fun _ l x ↦ (dim.pull l).vector fun _ m k ↦ ?_
    exact (entries pos (x := fun i ↦ i.1.2) (k := fun i ↦ i.2)
      (sets.pull (m.trans l)) (data.pull (m.trans l)) (fun i ↦ ok i.1.1) (x.pull m) k).1
  refine dim.vec fun _ l k ↦ (sets.len.pull l).vector fun _ m x ↦ ?_
  exact (entries pos (x := fun i ↦ i.2) (k := fun i ↦ i.1.2)
    (sets.pull (m.trans l)) (data.pull (m.trans l)) (fun i ↦ ok i.1.1) x (k.pull m)).2

end GroupOptimization.DeltaModularIP.Shared.Shore

/-! A sum of supported extensions realizes each private word on numbered blocks. -/

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset Binary PortMap Replication

variable {n : ℕ} {S : Family n}

private theorem outside (inj : Function.Injective (physical S)) {i j : Fin n}
    (ne : j ≠ i) (k : Domain S i) : label S i k ∉ S j := by
  intro hit
  have ran : Set.range (label S j) = (S j : Set (Fin n)) :=
    (S j).range_orderEmbOfFin rfl
  obtain ⟨l,eq⟩ := ran.ge hit
  have same : (Sum.inl ⟨j,l⟩ : Cells S) = .inl ⟨i,k⟩ := inj eq
  exact ne (congrArg Sigma.fst (Sum.inl.inj same))

theorem fittedSpace :
    open Matrix Module Function in
    open PortMinor Saturation DisplayTree in
    open PortChart (Bin) in
    open scoped Classical in
    ∀ {n : ℕ} (S : Family n) {p : Fin n → ℕ} (D : Boards (Domain S) p)
      (L : Rational n), Correct L S D → ∀ e : Fin n ≃ Cells S, ⇑e.symm = physical S →
        fits ℚ D (copies L e.symm) := by
  intro n S p D L ok e he
  have inj : Function.Injective (physical S) := he ▸ e.symm.injective
  rw [he]
  constructor
  · intro z hz
    have lift (i : Fin n) : ∃ u ∈ L, restrictCoords ℚ (S i : Set (Fin n))ᶜ u = 0 ∧
        ∀ k, u (label S i k) = z (.inl ⟨i,k⟩) := by
      have h := hz.2 i
      rw [(ok i).2.1,DisplayTree.segment,mem_copies] at h
      obtain ⟨x,hx,eq⟩ := h
      obtain ⟨u,hu,zero,rfl⟩ := mem_sectionSpace.mp hx
      exact ⟨u,hu,zero,fun k ↦ congrFun eq k⟩
    choose u hu zero eq using lift
    refine mem_copies.mpr ⟨∑ i, u i,L.sum_mem (fun i _ ↦ hu i),?_⟩
    funext c
    rcases c with ⟨i,k⟩ | y
    · simp only [read_apply,Finset.sum_apply]
      rw [sum_eq_single i]
      · exact eq i k
      · intro j _ ne
        exact congrFun (zero j) ⟨label S i k,outside inj ne k⟩
      simp
    exact Empty.elim y
  intro z hz i
  obtain ⟨u,hu,rfl⟩ := mem_copies.mp hz
  rw [(ok i).2.2,DisplayTree.segment,mem_copies]
  exact ⟨_,mem_project.mpr ⟨u,hu,rfl⟩,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Shore

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Shore

open Finset PortMinor GroupSFM GroupSFM.Machine GroupConstrainedIP IP
open scoped Classical

variable {n : ℕ}

private def live (p : Fin n → ℕ) : Finset (Fin (n*n)) :=
  univ.filter fun j ↦ (finProdFinEquiv.symm j).2.val < p (finProdFinEquiv.symm j).1

private theorem row_ext {p : Fin n → ℕ} {x y : Rows p}
    (a : x.1 = y.1) (b : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  change i = k at a
  subst k
  exact congrArg (Sigma.mk i) (Fin.ext b)

private def unpack (p : Fin n → ℕ) (j : ↥(live p)) : Rows p :=
  ⟨(finProdFinEquiv.symm j.val).1,
    ⟨(finProdFinEquiv.symm j.val).2.val,(mem_filter.mp j.property).2⟩⟩

private def numbering (p : Fin n → ℕ) (bound : ∀ i, p i ≤ n) : Fin (live p).card ≃ Rows p :=
  ((live p).orderIsoOfFin rfl).toEquiv.trans (Equiv.ofBijective (unpack p) (by
    constructor
    · intro x y h
      apply Subtype.ext
      apply finProdFinEquiv.symm.injective
      exact Prod.ext (congrArg Sigma.fst h) (Fin.ext (congrArg (fun j ↦ j.2.val) h))
    · rintro ⟨i,j⟩
      let k : Fin n := ⟨j.val,j.isLt.trans_le (bound i)⟩
      refine ⟨⟨finProdFinEquiv (i,k),?_⟩,?_⟩
      · refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [Equiv.symm_apply_apply]
        exact j.isLt
      · apply row_ext <;> simp [unpack,k]))

theorem keys :
    open Matrix Module Function in
    open Binary Saturation PortMap Replication DisplayTree in
    open PortChart (Bin) in
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Family (n i)}
      {p : ∀ i, Fin (n i) → ℕ} {D : ∀ i, Boards (Domain (S i)) (p i)},
      SP E (fun i ↦ blocks (S i) (D i)) → (∀ i j, p i j ≤ n i) →
      ∃ (f : Ω → ℕ) (ρ : ∀ i, Fin (f i) ≃ Rows (p i)),
        (∀ i, f i ≤ n i * n i) ∧ SP E (fun i ↦ rowKeys (ρ i)) := by
  intro Ω E n S p D data bound
  have size : SP E (fun i ↦ .idx (n i)) := data.len
  have mask : SP E (fun i ↦ .mask (live (p i))) := by
    refine (size.mul size).mask fun _ l j ↦ ?_
    have w := size.pull l
    have row := (data.pull l).get (i := fun i ↦ (finProdFinEquiv.symm i.2).1)
      (w.unpackRow w j)
    refine ((w.unpackVertex w j).lt row.fst.fst.len).iff fun i ↦ ?_
    simp [live]
  have ids := mask.orderedIndices (r := fun i ↦ (live (p i)).card) fun _ ↦ rfl
  refine ⟨_,fun i ↦ numbering (p i) (bound i),fun i ↦ ?_,?_⟩
  · simpa using card_le_univ (live (p i))
  refine ids.len.vec fun _ l j ↦ ?_
  have w := size.pull l
  have k := (ids.pull l).get (i := fun i ↦ i.2) j
  exact (w.unpackRow w k).both (w.unpackVertex w k)

end GroupOptimization.DeltaModularIP.Shared.Shore

end
