import GeneralDeltaIP.AstraRegular.Grid
import GeneralDeltaIP.GridFewest.Results

/-! # Small shores in a minimum witness excluding all projectively equivalent grids -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Grid (FullyLinked Critical cutData minorData liftMinor liftLinks shortSide boundarySplit)
open Replication Finset

def Controlled {K E : Type} [Field K] (U : Submodule K (E → K)) (g : ℕ → ℕ) : Prop :=
  ∀ X : Set E, min (Nat.card X) (Nat.card ↥(Xᶜ : Set E)) ≤ g (cutOrder U X)

section
variable {K I E : Type} [Field K]

structure Fewest [Fintype E] (V : Submodule K (I → K)) (U : Submodule K (E → K))
    (T : Set E) : Prop where
  omitted : ¬ ScaledMinor U V
  linked : FullyLinked U T
  least : ∀ {F : Type} [Fintype F] (W : Submodule K (F → K)) (R : Set F),
    ¬ ScaledMinor W V → Nat.card R = Nat.card T → FullyLinked W R → Nat.card E ≤ Nat.card F

def TerminalFree : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] (V : Submodule K (I → K))
    (q : ℕ), ∃ b : ℕ, ∀ {E : Type} [Fintype E] (U : Submodule K (E → K)) (T S : Set E),
      Fewest V U T → Disjoint S T → cutOrder U S = q → Nat.card S ≤ b

def FewestControlled (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ {I : Type} [Fintype I] (V : Submodule K (I → K)),
    ∃ g : ℕ → ℕ, Monotone g ∧ (∀ t, 0 < g t) ∧
      ∀ {E : Type} [Fintype E] (U : Submodule K (E → K)) (T : Set E),
        Fewest V U T → Controlled U g

end

variable {K I E F : Type} [Field K] [Fintype E] [Fintype F]
    {U : Submodule K (E → K)} {V : Submodule K (I → K)} {T S : Set E}

theorem Fewest.relabel (h : Fewest V U T) (e : F ≃ E) :
    Fewest V (copies U e) (e ⁻¹' T) := by
  refine ⟨fun m ↦ h.omitted (m.pre ((Minor.refl (U := U)).has.relabel e)), h.linked.relabel e,?_⟩
  intro G _ W R excluded eq link
  have card : Nat.card ↥(e ⁻¹' T) = Nat.card T :=
    Nat.card_congr (e.subtypeEquivOfSubtype (p := (· ∈ T)))
  exact (Nat.card_congr e).trans_le (h.least W R excluded (eq.trans card) link)

theorem Fewest.critical (h : Fewest V U T) : Critical U T :=
  ⟨h.linked,fun W R m eq links ↦ h.least W R (fun f ↦ h.omitted (f.pre m.has)) eq links⟩

theorem fewest (excluded : ¬ ScaledMinor U V) (link : FullyLinked U T) :
    ∃ (G : Type) (_ : Fintype G) (W : Submodule K (G → K)) (R : Set G),
      Nat.card R = Nat.card T ∧ Fewest V W R := by
  let P (n : ℕ) := ∃ (G : Type) (_ : Fintype G) (W : Submodule K (G → K)) (R : Set G),
    ¬ ScaledMinor W V ∧ Nat.card R = Nat.card T ∧ FullyLinked W R ∧ Nat.card G = n
  have ex : ∃ n, P n := ⟨_,E,inferInstance,U,T,excluded,rfl,link,rfl⟩
  obtain ⟨G,iG,W,R,no,eq,links,sz⟩ := Nat.find_spec ex
  refine ⟨G,iG,W,R,eq,no,links,?_⟩
  intro J iJ Z B hn hc hl
  exact sz.trans_le (Nat.find_min' ex ⟨J,iJ,Z,B,hn,hc.trans eq,hl,rfl⟩)

theorem Fewest.exchange {X X' Y Z : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
    {A : Trace.Side K X Z} {A' : Trace.Side K X' Z} {B : Trace.Side K Y Z}
    {R : Set Y} (h : Fewest V (Trace.glue A B) (Sum.inr '' R))
    (cuts : cutData A' = cutData A) (reads : minorData I A' = minorData I A) :
    Nat.card X ≤ Nat.card X' := by
  have excluded : ¬ ScaledMinor (Trace.glue A' B) V := by
    rintro ⟨a,m⟩
    exact h.omitted ⟨a,liftMinor A A' B _ (fun H ↦ (congrFun reads H).subset) m⟩
  have count : Nat.card ↥((Sum.inr : Y → X' ⊕ Y) '' R) =
      Nat.card ↥((Sum.inr : Y → X ⊕ Y) '' R) := by
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
  have small := h.least _ _ excluded count (liftLinks A A' B R cuts.subset h.linked)
  simpa only [Nat.card_sum,add_le_add_iff_right] using small

theorem terminalFree : TerminalFree := by
  intro K I _ _ _ V q
  obtain ⟨b,short⟩ := shortSide (K := K) (I := I) q
  refine ⟨b,?_⟩
  intro E _ U T S h no ord
  let e := Equiv.Set.sumCompl S
  let R : Set ↥(Sᶜ : Set E) := Subtype.val ⁻¹' T
  have sides : e ⁻¹' S = Set.range Sum.inl := by
    ext z
    cases z with
    | inl i => exact iff_of_true i.property ⟨i,rfl⟩
    | inr i =>
      exact iff_of_false i.property (by rintro ⟨_,eq⟩; contradiction)
  have marks : e ⁻¹' T = Sum.inr '' R := by
    ext z
    cases z with
    | inl i =>
      exact iff_of_false (Set.disjoint_left.mp no i.property) (by rintro ⟨_,_,eq⟩; contradiction)
    | inr i =>
      exact ⟨fun hi ↦ ⟨i,hi,rfl⟩,by rintro ⟨j,hj,eq⟩; cases eq; exact hj⟩
  have order := (cutOrder_equiv e U S).trans ord
  rw [sides] at order
  obtain ⟨A,B,eq⟩ := boundarySplit _ q order
  have hh := h.relabel e
  rw [eq,marks] at hh
  obtain ⟨X',iX',A',small,cuts,reads⟩ := short A
  exact (hh.exchange cuts reads).trans small

theorem fewestControlled_of_terminalFree [Fintype K] (h : TerminalFree) : FewestControlled K := by
  intro I _ V
  choose b bound using h V
  let H (q : ℕ) := (range (2*q+1)).sup b
  have mono : Monotone H := by
    intro p q le
    apply Finset.sup_le
    intro i hi
    exact Finset.le_sup (f := b) (mem_range.mpr ((mem_range.mp hi).trans_le (by omega)))
  let g (q : ℕ) := 1 + q + H q
  refine ⟨g, fun _ _ le ↦ Nat.add_le_add (Nat.add_le_add_left le _) (mono le),
    fun q ↦ by unfold g; omega, ?_⟩
  intro E _ U T few X
  have shore (S : Set E) (small : Nat.card ↥(T ∩ S) ≤ cutOrder U S) :
      Nat.card S ≤ g (cutOrder U S) := by
    rw [Set.inter_comm] at small
    have cost := cutOrder_le_card U (S ∩ T)
    rw [← Nat.card_eq_fintype_card] at cost
    have order := cutOrder_diff_le U S (S ∩ T)
    rw [show S \ (S ∩ T) = S \ T by ext; simp] at order
    have low : cutOrder U (S \ T) ∈ range (2 * cutOrder U S + 1) :=
      mem_range.mpr (by omega)
    have size : Nat.card ↥(S \ T) ≤ H (cutOrder U S) :=
      (bound _ U T (S \ T) few (Set.disjoint_left.mpr fun _ hi ↦ hi.2) rfl).trans
        (Finset.le_sup (f := b) low)
    have total := Set.ncard_inter_add_ncard_sdiff_eq_ncard S T
    rw [Nat.card_coe_set_eq] at size small ⊢
    unfold g
    omega
  rcases min_le_iff.mp (few.linked X) with left | right
  · exact (min_le_left ..).trans (shore X left)
  have other := shore Xᶜ (by rw [cutOrder_compl]; exact right)
  rw [cutOrder_compl] at other
  exact (min_le_right ..).trans other

theorem controlled [Fintype K] : FewestControlled K :=
  fewestControlled_of_terminalFree terminalFree

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
