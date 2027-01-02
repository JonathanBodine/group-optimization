import GroupOptimization.DeltaModularIP.GraphicHostReduction.FinalHostHelpers
import GroupOptimization.DeltaModularIP.PlanarNetworksForCheapestCosts
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace planarThreeTerminalNetworks_aux_grid

open Finset Shared
open Planar (Table Arc SlotSet)
open private fourPointIdentity_aux_layout fourPointIdentity_aux_trace
  flowsAndSlotSets_aux_demand leastFlowCostsSatisfyIdentity_aux_best
  leastFlowCostsSatisfyIdentity_aux_cost from
  GroupOptimization.DeltaModularIP.PlanarNetworksForCheapestCosts

private lemma tight {ρ : ℕ} {Ω : Finset Triple} {f : Triple → WithTop ℤ} (positive : 1 ≤ ρ)
    (ne : Ω.Nonempty)
    (box : ∃ l u, (↑Ω : Set Triple) = traceBox l u ∧ ∀ i, u i - l i ≤ 2 * (ρ : ℤ))
    (finite : ∀ ξ, f ξ ≠ ⊤ ↔ ξ ∈ Ω) (roots : RootInequalities f ↑Ω true) :
    ∃ T : Table, T.ρ = ρ ∧ T.Ω = Ω ∧ T.f = f := by
  obtain ⟨l,u,e,w⟩ := box
  have mem (x) : x ∈ Ω ↔ x ∈ W ∧ l ≤ x ∧ x ≤ u := Set.ext_iff.mp e x
  choose x hx low using fun i : Fin 3 ↦ Ω.exists_min_image (fun y ↦ y i) ne
  choose y hy high using fun i : Fin 3 ↦ Ω.exists_max_image (fun y ↦ y i) ne
  let d := fun i ↦ (y i i - x i i).toNat
  have up (i) : x i i + d i = y i i := by
    have := low i _ (hy i)
    unfold d
    omega
  refine ⟨⟨ρ,positive,Ω,ne,f,finite,?_,fun i ↦ x i i,d,?_,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · exact roots
  · intro ξ
    simp only [up]
    exact ⟨fun h ↦ ⟨((mem _).mp h).1,fun i ↦ ⟨low i _ h,high i _ h⟩⟩,fun h ↦
      (mem ξ).mpr ⟨h.1,fun i ↦ (((mem _).mp (hx i)).2.1 i).trans (h.2 i).1,
        fun i ↦ (h.2 i).2.trans (((mem _).mp (hy i)).2.2 i)⟩⟩
  · exact fun i ↦ ⟨x i,hx i,rfl⟩
  · exact fun i ↦ ⟨y i,hy i,(up i).symm⟩
  intro i
  have lo : l i ≤ x i i := ((mem _).mp (hx i)).2.1 i
  have hi : y i i ≤ u i := ((mem _).mp (hy i)).2.2 i
  have := w i
  unfold d
  omega

private lemma lengths (T : Table) :
    T.l 0 + T.l 1 + T.l 2 + (T.p : ℤ) = 0 ∧ T.p + T.m = T.totalSlots := by
  obtain ⟨ξ,hξ⟩ := T.nonempty
  obtain ⟨sum,h⟩ := (T.box _).mp hξ
  change ξ 0 + ξ 1 + ξ 2 = 0 at sum
  have := h 0
  have := h 1
  have := h 2
  unfold Table.m Table.p Table.totalSlots
  omega

private lemma small (T : Table) (i : Fin 3) : T.n i + 1 ≤ T.Ω.card := by
  let j := i+1
  let k := i+2
  have rot (x : Triple) : x ∈ W ↔ x i + x j + x k = 0 := by
    change x 0 + x 1 + x 2 = 0 ↔ _
    unfold j k
    fin_cases i <;> norm_num [Fin.reduceAdd] <;> omega
  obtain ⟨x,hx,lo⟩ := T.lower i
  obtain ⟨y,hy,hi⟩ := T.upper i
  obtain ⟨sx,bx⟩ := (T.box _).mp hx
  obtain ⟨sy,by'⟩ := (T.box _).mp hy
  have := (rot x).mp sx
  have := (rot y).mp sy
  have := bx j
  have := bx k
  have := by' j
  have := by' k
  have := bx i
  have := bx 0
  have := bx 1
  have := bx 2
  have sub : Icc (T.l i) (T.l i + T.n i) ⊆ T.Ω.image (fun v ↦ v i) := by
    intro u hu
    rw [mem_Icc] at hu
    let v := max (T.l j) (-u - (T.l k + T.n k))
    let z : Triple := fun a ↦ if a = i then u else if a = j then v else -u-v
    have diff : i ≠ j ∧ k ≠ i ∧ k ≠ j := by unfold j k; fin_cases i <;> decide
    have a : z i = u := by simp [z]
    have b : z j = v := by simp [z,diff.1.symm]
    have c : z k = -u-v := by simp [z,diff.2.1,diff.2.2]
    refine mem_image.mpr ⟨z,(T.box z).mpr ⟨(rot z).mpr ?_,?_⟩,a⟩
    · rw [a,b,c]; ring
    intro t
    have cases' : t = i ∨ t = j ∨ t = k := by unfold j k; fin_cases i <;> fin_cases t <;> decide
    rcases cases' with rfl|rfl|rfl <;> unfold v at * <;> omega
  exact le_trans (by rw [Int.card_Icc]; omega) ((card_le_card sub).trans card_image_le)

private abbrev layout := fourPointIdentity_aux_layout

variable (T : Table)

private def menu (o : Fin T.Ω.card ≃ ↥T.Ω) : FlowPrivate.Menu (Fin 1) :=
  ⟨T.Ω.card,fun j ↦ (o j).val,fun _ ↦ 0,fun j ↦ (T.f (o j)).untopD 0,
    fun j ↦ ((T.box _).mp (o j).property).1,
    fun _ _ h ↦ o.injective (Subtype.ext (congrArg Prod.fst h))⟩

private theorem fits (o : Fin T.Ω.card ≃ ↥T.Ω) : (layout T).Fits (menu T o) := by
  refine ⟨(lengths T).1,(lengths T).2,fun i ↦ (Nat.le_succ _).trans (small T i),?_ ,?_,
    fun j ↦ (T.box _).mp (o j).property,?_,fun _ ↦ le_rfl⟩
  · intro i
    obtain ⟨x,hx,h⟩ := T.lower i
    obtain ⟨j,hj⟩ := o.surjective ⟨x,hx⟩
    exact ⟨j,by change (o j).val i = T.l i; rw [hj]; exact h⟩
  · intro i
    obtain ⟨x,hx,h⟩ := T.upper i
    obtain ⟨j,hj⟩ := o.surjective ⟨x,hx⟩
    exact ⟨j,by change (o j).val i = _; rw [hj]; exact h⟩
  intro x hx
  obtain ⟨j,hj⟩ := o.surjective ⟨x,(T.box _).mpr hx⟩
  exact ⟨j,by simp only [menu,hj,layout,fourPointIdentity_aux_layout,and_self]⟩

private def base := T.trace (range T.p)

private def offset := (T.f (base T)).untopD 0

private theorem first : SlotSet T.p T.m (range T.p) :=
  ⟨range_mono (Nat.le_add_right ..),card_range _⟩

private theorem base_mem : base T ∈ T.Ω := (fourPointIdentity_aux_trace T (first T)).2

private theorem base_eq : base T = (layout T).gadget.base :=
  (fourPointIdentity_aux_trace T (first T)).1

private theorem lex (x : Triple) (hx : x ∈ T.Ω) :
    x 0 < base T 0 ∨ x 0 = base T 0 ∧ x 1 ≤ base T 1 := by
  have e₀ : Iio (0 : Fin 3) = (∅ : Finset (Fin 3)) := by decide
  have e₁ : Iio (1 : Fin 3) = ({0} : Finset (Fin 3)) := by decide
  have a : range T.p ∩ T.run 0 = range (min T.p (T.n 0)) := by
    ext k
    simp [Table.run,e₀,lt_min_iff]
  have b : range T.p ∩ T.run 1 = Ico (T.n 0) (min T.p (T.n 0 + T.n 1)) := by
    ext k
    simp [Table.run,e₁,lt_min_iff,and_left_comm]
  obtain ⟨s,h⟩ := (T.box _).mp hx
  change x 0 + x 1 + x 2 = 0 at s
  have := h 0
  have := h 1
  have := h 2
  have := (lengths T).1
  simp only [base, Table.trace, a, b, card_range, Nat.card_Ico]
  omega

private theorem fin (x : Triple) (hx : x ∈ T.Ω) : T.f x = ↑((T.f x).untopD 0) := by
  obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp ((T.finite _).mpr hx)
  rw [← hz, WithTop.untopD_coe]

private def price (y : Arc T.p T.m → ℤ) := ∑ e, T.cost e * y e

private theorem minimum {J : Finset ℕ} (h : SlotSet T.p T.m J) :
    (∃ y, Planar.Flow y ∧ Planar.selected y = J ∧ price T y = T.fbar J) ∧
    ∀ y, Planar.Flow y → Planar.selected y = J → T.fbar J ≤ price T y := by
  by_cases pos : 1 ≤ T.p ∧ 1 ≤ T.m
  · obtain ⟨⟨x,hx,ex,px⟩,lo⟩ := leastFlowCostsSatisfyIdentity_aux_best pos.1 pos.2
      (fun e ↦ (T.cost e : ℝ)) h
    rw [leastFlowCostsAreTableValues T pos.1 pos.2 J h] at px lo
    refine ⟨⟨x,hx,ex,?_⟩,?_⟩
    · unfold leastFlowCostsSatisfyIdentity_aux_cost at px
      unfold price
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_sum]
      simp only [Int.cast_mul]
      exact px.symm
    rintro y hy rfl
    have hh := lo y hy.1 (flowsAndSlotSets_aux_demand hy).2
    unfold leastFlowCostsSatisfyIdentity_aux_cost at hh
    unfold price
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_sum]
    simp only [Int.cast_mul]
    exact hh
  have : IsEmpty (Arc T.p T.m) := ⟨fun e ↦ pos ⟨Nat.zero_lt_of_lt e.1.isLt,
    Nat.zero_lt_of_lt e.2.1.isLt⟩⟩
  have unique (S) (hs : SlotSet T.p T.m S) : S = range T.p := by
    by_cases hp : T.p = 0
    · simpa [hp] using card_eq_zero.mp (hs.2.trans hp)
    have hm : T.m = 0 := by omega
    exact eq_of_subset_of_card_le (by simpa [hm] using hs.1) (by rw [card_range,hs.2])
  have zero : Planar.Flow (0 : Arc T.p T.m → ℤ) := by
    simp [Planar.Flow, Planar.Circulation, Planar.net]
  have sel := unique _ (flowsAndSlotSets_aux_demand zero).1
  rw [unique J h]
  exact ⟨⟨0,zero,sel,by simp [price,Table.fbar]⟩,fun _ _ _ ↦ by simp [price,Table.fbar]⟩

private def shifted (ξ : Triple) := T.f ξ + ↑(-offset T)

private theorem shift (ξ : Triple) : T.f ξ = shifted T ξ + ↑(offset T) := by
  simp only [shifted,add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,add_zero]

private theorem realizes (N : Network) (ξ : Triple) (F : (Fin N.m → ℤ) → Prop)
    (down : ∀ z, F z → ∃ y, Planar.Flow y ∧ T.trace (Planar.selected y) = ξ ∧
      N.cost ⬝ᵥ z = price T y)
    (up : ∀ y, Planar.Flow y → T.trace (Planar.selected y) = ξ →
      ∃ z, F z ∧ N.cost ⬝ᵥ z = price T y) :
    N.Minimum F (shifted T ξ) := by
  have eq (J) (h : SlotSet T.p T.m J) (e : T.trace J = ξ) :
      shifted T ξ = ↑(T.fbar J) := by
    unfold shifted
    rw [fin T ξ (e ▸ (fourPointIdentity_aux_trace T h).2), ← WithTop.coe_add, ← e]
    rfl
  constructor
  · intro z hz
    obtain ⟨y,hy,e,b⟩ := down z hz
    have hs := (flowsAndSlotSets_aux_demand hy).1
    rw [b,eq _ hs e]
    exact WithTop.coe_le_coe.mpr ((minimum T hs).2 y hy rfl)
  by_cases hx : ξ ∈ T.Ω
  · obtain ⟨J,hj,h⟩ := (fits T T.Ω.equivFin.symm).select (q := ξ) ((T.box ξ).mp hx)
    have e := (fourPointIdentity_aux_trace T hj).1.trans h
    obtain ⟨y,hy,ey,b⟩ := (minimum T hj).1
    obtain ⟨z,hz,w⟩ := up y hy (by rw [ey,e])
    right
    exact ⟨z,hz,by rw [w,b,eq _ hj e]⟩
  have top : T.f ξ = ⊤ := by by_contra h; exact hx ((T.finite _).mp h)
  exact Or.inl (by simp [shifted,top])

open GroupConstrainedIP (contribution)

private def phi : Triple := ![-base T 0,base T 2,0]

private def charges {p m : ℕ} (c : Arc p m → ℤ) : Fin (p*(m*3)) → ℤ :=
  c ∘ (FlowScalar.arcId p m).symm

private abbrev flowNet : Network :=
  let L := layout T
  ⟨3 + L.n,3 + L.mArcs,
    ⟨Fin.append (Fin.castAdd L.n) (fun e : Fin L.mArcs ↦ L.gadget.tail e),
     Fin.append (fun i : Fin 3 ↦ (i+1).castAdd L.n) (fun e : Fin L.mArcs ↦ L.gadget.head e)⟩,
    Fin.castAddEmb _,Fin.append (0 : Triple) (fun e : Fin L.mArcs ↦ charges T.cost e),Fin.append (phi T) (0 : Fin L.mArcs → ℤ),Fin.append (phi T) (1 : Fin L.mArcs → ℤ)⟩

private abbrev triangle : Fin 3 ↪ Fin (flowNet T).m := Fin.castAddEmb (layout T).mArcs

private theorem net_append {p n m : ℕ} (f g : Fin p → Fin n) (t h : Fin m → Fin n)
    (a : Fin p → ℤ) (b : Fin m → ℤ) (u : Fin n) :
    (-ArcEndpoints.outflow ⟨Fin.append f t,Fin.append g h⟩ (Fin.append a b)) u =
      FlowScalar.net f g a u + FlowScalar.net t h b u := by
  simp only [ArcEndpoints.outflow, Pi.neg_apply, Pi.sub_apply, contribution, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, FlowScalar.net, FlowScalar.inc, FlowScalar.unit,
    sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib]
  ring

private theorem triangle_net (d : Bool) (u : Fin (3+(layout T).n)) :
    FlowScalar.net (Fin.castAdd (layout T).n) (fun i : Fin 3 ↦ (i+1).castAdd (layout T).n)
      (if d then 0 else phi T) u =
      contribution (Fin.castAdd (layout T).n) (if d then 0 else base T) u := by
  have s : base T 0 + base T 1 + base T 2 = 0 := ((T.box _).mp (base_mem T)).1
  refine Fin.addCases ?_ ?_ u
  · intro i
    cases d <;> fin_cases i <;>
      norm_num [FlowScalar.net,FlowScalar.inc,FlowScalar.unit,contribution,Fin.sum_univ_three,
        phi,Fin.reduceAdd]
    omega
  intro j
  have ne (i : Fin 3) : i.castAdd (layout T).n ≠ j.natAdd 3 :=
    fun h ↦ by have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
  simp [contribution,FlowScalar.net,FlowScalar.inc,FlowScalar.unit,ne]

private theorem restrict (d : Bool) (ξ : Triple) (a : Triple)
    (b : Fin (layout T).mArcs → ℤ) :
    (flowNet T).Flow (if d then Set.range (triangle T) else ∅) ξ (Fin.append a b) ↔
    a = (if d then 0 else phi T) ∧ (layout T).gadget.Allowed b ∧
    (layout T).gadget.key b = (if d then base T + ξ else ξ) := by
  let L := layout T
  have inl (i : Fin 3) : i.castAdd L.mArcs ∈ Set.range (triangle T) := ⟨i,rfl⟩
  have inr (i : Fin L.mArcs) : i.natAdd 3 ∉ Set.range (triangle T) := by
    rintro ⟨j,hj⟩
    change j.castAdd L.mArcs = _ at hj
    have := congrArg Fin.val hj
    simp only [Fin.val_castAdd,Fin.val_natAdd] at this
    omega
  let P := fun e : Fin (3 + L.mArcs) ↦ if e ∈ (if d then Set.range (triangle T) else ∅) then
    Fin.append a b e = 0 else (flowNet T).lower e ≤ Fin.append a b e ∧
      Fin.append a b e ≤ (flowNet T).upper e
  have box : (∀ e, P e) ↔ a = (if d then 0 else phi T) ∧ ∀ e, FlowScalar.Bit (b e) := by
    rw [show (∀ e, P e) ↔ (∀ i, P (Fin.castAdd L.mArcs i)) ∧ ∀ i, P (Fin.natAdd 3 i) from
      ⟨fun h ↦ ⟨fun _ ↦ h _,fun _ ↦ h _⟩,fun h ↦ Fin.addCases h.1 h.2⟩]
    have eq (x y : ℤ) : y ≤ x ∧ x ≤ y ↔ x = y := ⟨fun h ↦ le_antisymm h.2 h.1,by simp +contextual⟩
    have left (i) : P (Fin.castAdd L.mArcs i) ↔ a i = (if d then 0 else phi T) i := by
      cases d
      · unfold P
        simp [flowNet,eq,L]
      unfold P
      simp only [ite_true,inl,Pi.zero_apply]
      erw [Fin.append_left]
    have right (i) : P (Fin.natAdd 3 i) ↔ FlowScalar.Bit (b i) := by
      have ne : Fin.natAdd 3 i ∉ (if d then Set.range (triangle T) else ∅) := by
        split
        · exact inr i
        exact Set.notMem_empty _
      unfold P
      rw [ite_eq_right ne]
      simp [FlowScalar.Bit]
    rw [funext_iff]
    exact and_congr (forall_congr' left) (forall_congr' right)
  unfold Network.Flow
  change ((∀ e, P e) ∧ _) ↔ _
  rw [box, and_assoc]
  refine and_congr_right fun eq ↦ ?_
  subst a
  let Q := fun u ↦ contribution (Fin.castAdd L.n) (if d then 0 else base T) u +
    FlowScalar.net L.gadget.tail L.gadget.head b u = contribution (Fin.castAdd L.n) ξ u
  have pub (x : Triple) (i : Fin 3) : contribution (Fin.castAdd L.n) x (i.castAdd L.n) = x i := by
    simp [contribution]
  have priv (x : Triple) (j : Fin L.n) : contribution (Fin.castAdd L.n) x (j.natAdd 3) = 0 := by
    apply sum_eq_zero
    intro i _
    split
    · rename_i h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    rfl
  have pubQ (i : Fin 3) : Q (i.castAdd L.n) ↔ L.gadget.key b i = (if d then base T + ξ else ξ) i := by
    unfold Q FlowScalar.Gadget.key
    rw [pub,pub,← base_eq]
    cases d <;> simp <;> rfl
  have privQ (j : Fin L.n) : Q (j.natAdd 3) ↔ FlowScalar.net L.gadget.tail L.gadget.head b
      (j.natAdd 3) = 0 := by simp only [Q,priv,zero_add]
  have net : -(flowNet T).D.outflow (Fin.append (if d then 0 else phi T) b) =
      contribution (flowNet T).terminal ξ ↔ ∀ u, Q u := by
    rw [funext_iff]
    refine forall_congr' fun u ↦ ?_
    unfold flowNet
    erw [net_append,triangle_net]
    rfl
  rw [net]
  exact ⟨fun h ↦ ⟨⟨h.1,fun j ↦ (privQ j).mp (h.2 _)⟩,funext fun i ↦ (pubQ i).mp (h.2 _)⟩,
    fun h ↦ ⟨h.1.1,Fin.addCases (fun i ↦ (pubQ i).mpr (congrFun h.2 i))
      (fun j ↦ (privQ j).mpr (h.1.2 j))⟩⟩

private theorem price_eq (z : Fin (layout T).mArcs → ℤ) :
    charges T.cost ⬝ᵥ z = price T ((layout T).expand z) := by
  unfold dotProduct
  erw [← (FlowScalar.arcId T.p T.m).sum_comp]
  simp [charges,price,FlowScalar.Layout.expand,layout,fourPointIdentity_aux_layout]
  rfl

private theorem cost_eq (a : Triple) (z : Fin (layout T).mArcs → ℤ) :
    (flowNet T).cost ⬝ᵥ Fin.append a z = price T ((layout T).expand z) := by
  rw [← price_eq]
  simp [flowNet,dotProduct,Fin.sum_univ_add]
  rfl

private theorem flowPrice (d : Bool) (ξ : Triple) :
    (flowNet T).Minimum ((flowNet T).Flow (if d then Set.range (triangle T) else ∅) ξ)
      (shifted T (if d then base T + ξ else ξ)) := by
  let L := layout T
  have key (b : Fin L.mArcs → ℤ) (hy : Planar.Flow (L.expand b)) :
      L.gadget.key b = T.trace (Planar.selected (L.expand b)) := by
    obtain ⟨hs,e⟩ := flowsAndSlotSets_aux_demand hy
    exact (L.key_eq b hs e).trans (fourPointIdentity_aux_trace T hs).1.symm
  apply realizes
  · intro x
    change Fin (3+L.mArcs) → ℤ at x
    rw [← Fin.append_castAdd_natAdd (f := x)]
    rw [restrict]
    rintro ⟨_,ha,hb⟩
    have hf : Planar.Flow _ := (L.allowed _).mp ha
    exact ⟨_,hf,(key _ hf).symm.trans hb,cost_eq T _ _⟩
  intro y hy e
  let b : Fin L.mArcs → ℤ := charges y
  have ex : L.expand b = y := funext fun i ↦ congrArg y ((FlowScalar.arcId T.p T.m).symm_apply_apply i)
  have g : Planar.Flow (L.expand b) := ex.symm ▸ hy
  refine ⟨Fin.append (if d then 0 else phi T) b,(restrict T d ξ _ b).mpr
    ⟨rfl,(L.allowed b).mpr g,(key b g).trans (by rw [ex]; exact e)⟩,?_⟩
  exact (cost_eq T _ b).trans (congrArg (price T) ex)

private theorem triangle_prop : (flowNet T).Triangle (triangle T) := by
  constructor
  · intro i
    have id (i) : triangle T i = Fin.castAdd (layout T).mArcs i := rfl
    simp only [id,flowNet,Fin.append_left]
    erw [Fin.append_left,Fin.append_left]
    exact ⟨trivial,rfl⟩
  intro e
  refine Fin.addCases (fun i h ↦ False.elim (h ⟨i,rfl⟩)) ?_ e
  intro j _
  refine ⟨by simp,by simp,?_⟩
  let L := layout T
  let a := (FlowScalar.arcId L.p L.m).symm j
  have priv (u) (h : FlowScalar.Visible L.p L.m (.inr u)) :
      L.addr (.inr u) ∉ Set.range (flowNet T).terminal := by
    rcases u with ⟨b,r,c⟩
    rintro ⟨i,hi⟩
    change r < L.p ∧ c < L.m at h
    change i.castAdd L.n = _ at hi
    simp only [FlowScalar.Layout.addr,dite_eq_left h,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] at hi
    omega
  simp only [flowNet]
  erw [Fin.append_right, Fin.append_right]
  obtain ⟨t,h,_,u,hu⟩ := FlowScalar.endpoints a
  change L.addr (FlowScalar.tail a) ∉ _ ∨ L.addr (FlowScalar.head a) ∉ _
  rcases hu with hu|hu
  · rw [hu] at t ⊢
    exact Or.inl (priv u t)
  rw [hu] at h ⊢
  exact Or.inr (priv u h)

private theorem sizes :
    T.p + T.m ≤ 6 * T.ρ ∧ T.p * T.m ≤ 9 * T.ρ ^ 2 := by
  have h := (lengths T).2
  unfold Table.totalSlots at h
  have := T.width 0
  have := T.width 1
  have := T.width 2
  have b : T.p + T.m ≤ 6 * T.ρ := by omega
  have prod : 4 * (T.p*T.m) ≤ (T.p+T.m)^2 := by
    rcases le_total T.p T.m with h|h <;>
      obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le h <;> rw [h] <;> nlinarith
  exact ⟨b,by nlinarith [Nat.pow_le_pow_left b 2]⟩

private abbrev corners := (T.p+1) * (T.m+1)

private def point (r a : ℕ) : Fin (3 + corners T) :=
  (finProdFinEquiv ((⟨min r T.p,by omega⟩ : Fin (T.p+1)),
    (⟨min a T.m,by omega⟩ : Fin (T.m+1)))).natAdd 3

private def lead : Fin 3 → ℕ := ![0,T.n 0,T.n 0 + T.n 1]

private def link : Triple := ![0,base T 0,-base T 2]

private def boundary (k : ℕ) := point T (T.p - k) (k - T.p)

private def mesh (e : Arc T.p T.m) : Fin (3 + corners T) × Fin (3 + corners T) :=
  let c := Planar.arcCorners e
  (point T c.2.1 c.2.2,point T c.1.1 c.1.2)

private abbrev tensionNet : Network :=
  let U := T.p*(T.m*3)
  let t : Fin (3+(T.m+(T.p+U))) → Fin (3+corners T) :=
    Fin.append (Fin.castAdd (corners T)) (Fin.append (fun a : Fin T.m ↦ point T T.p a.val)
      (Fin.append (fun r : Fin T.p ↦ point T r.val T.m)
        ((Prod.fst ∘ mesh T) ∘ (FlowScalar.arcId T.p T.m).symm)))
  let h : Fin (3+(T.m+(T.p+U))) → Fin (3+corners T) :=
    Fin.append (boundary T ∘ lead T) (Fin.append (fun a : Fin T.m ↦ point T T.p (a.val+1))
      (Fin.append (fun r : Fin T.p ↦ point T (r.val+1) T.m)
        ((Prod.snd ∘ mesh T) ∘ (FlowScalar.arcId T.p T.m).symm)))
  let vec := fun (y : Triple) (x : Fin U → ℤ) ↦ Fin.append y (Fin.append (0 : Fin T.m → ℤ)
    (Fin.append (0 : Fin T.p → ℤ) x))
  ⟨_,_,⟨t,h⟩,Fin.castAddEmb _,vec 0 (charges T.cost),vec (link T) 0,vec (link T) 1⟩

private def delta (π : Fin (3 + corners T) → ℤ) (e : Fin (tensionNet T).m) :=
  π ((tensionNet T).D.head e) - π ((tensionNet T).D.tail e)

private def contour (π : Fin (3 + corners T) → ℤ) (r a : ℕ) :=
  π (point T r a) - π (point T T.p T.m)

private def drop (π : Fin (3 + corners T) → ℤ) (e : Arc T.p T.m) :=
  π (mesh T e).2 - π (mesh T e).1

private theorem tensor (π : Fin (3 + corners T) → ℤ) :
    drop T π = FlowScalar.wire (contour T π) := by
  funext e
  rcases e with ⟨r,a,i⟩
  fin_cases i <;> simp [drop,mesh,contour,Planar.arcCorners,FlowScalar.wire]

private theorem conserve (H : FlowScalar.Height)
    (h : ∀ r a, T.p ≤ r ∨ T.m ≤ a → H r a = 0) :
    Planar.Circulation (p := T.p) (m := T.m) (FlowScalar.wire H) := by
  by_cases pos : 1 ≤ T.p ∧ 1 ≤ T.m
  · let Y := fun v : ℕ × ℕ ↦ (H v.1 v.2 : ℝ)
    have hY : Planar.Normalized T.p T.m Y := fun r a le ↦ by simp [Y,h r a le]
    have hy := (cornerValues T.p T.m pos.1 pos.2).1.1 hY
    have diff : Planar.differences (p := T.p) (m := T.m) Y =
        fun e ↦ (FlowScalar.wire H e : ℝ) := by
      funext e
      rcases e with ⟨r,a,i⟩
      fin_cases i <;> simp [Planar.differences,Planar.arcCorners,Y,FlowScalar.wire]
    rw [diff] at hy
    intro b r a
    apply Int.cast_injective (α := ℝ)
    simpa [Planar.net,apply_ite (Int.cast : ℤ → ℝ)] using hy b r a
  have : IsEmpty (Arc T.p T.m) := ⟨fun e ↦ pos ⟨Nat.zero_lt_of_lt e.1.isLt,
    Nat.zero_lt_of_lt e.2.1.isLt⟩⟩
  intro b r a
  simp [Planar.net]

private theorem heights (H : FlowScalar.Height)
    (h : ∀ r a, T.p ≤ r ∨ T.m ≤ a → H r a = 0)
    (y : Arc T.p T.m → ℤ) (hy : Planar.Flow y) (he : FlowScalar.wire H = y)
    (k : ℕ) (hk : k ≤ T.p+T.m) :
    H (T.p-k) (k-T.p) = FlowScalar.rim T.p (Planar.selected y) k := by
  subst y
  have g : FlowScalar.Integrates (p := T.p) (m := T.m) (FlowScalar.wire H) H := by
    refine ⟨h,fun r a ↦ ?_⟩
    by_cases u : T.p ≤ r ∨ T.m ≤ a
    · simp [FlowScalar.outside _ r a _ u,h r a u,h (r+1) a (by omega),h r (a+1) (by omega),
        h (r+1) (a+1) (by omega)]
    simp [FlowScalar.line,FlowScalar.wire,show r < T.p by omega,show a < T.m by omega]
  obtain ⟨_,_,l,r⟩ := g.boundary hy.1 (flowsAndSlotSets_aux_demand hy).2
  rcases le_total k T.p with le|le
  · rw [Nat.sub_eq_zero_of_le le,l _ (by omega),show T.p-(T.p-k) = k by omega]
  rw [Nat.sub_eq_zero_of_le le,r _ (by omega),Nat.add_sub_of_le le]

private theorem rank_run (S : Finset ℕ) (a b : ℕ) (le : a ≤ b) :
    FlowScalar.rank S b - FlowScalar.rank S a = ((S ∩ Ico a b).card : ℤ) := by
  have eq : S ∩ range b = S ∩ range a ∪ S ∩ Ico a b := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi]
    omega
  have dis : Disjoint (S ∩ range a) (S ∩ Ico a b) := by
    rw [disjoint_left]
    intro i hi hj
    simp at hi hj
    omega
  unfold FlowScalar.rank
  rw [eq,card_union_of_disjoint dis]
  omega

private theorem rim_eq (S : Finset ℕ) (k : Fin 3) :
    FlowScalar.rim T.p S (lead T k + T.n k) - FlowScalar.rim T.p S (lead T k) =
    base T k - T.trace S k := by
  have run : T.run k = Ico (lead T k) (lead T k + T.n k) := by
    have e₀ : Iio (0 : Fin 3) = (∅ : Finset (Fin 3)) := by decide
    have e₁ : Iio (1 : Fin 3) = ({0} : Finset (Fin 3)) := by decide
    have e₂ : Iio (2 : Fin 3) = ({0,1} : Finset (Fin 3)) := by decide
    fin_cases k <;> simp [Table.run,lead,e₀,e₁,e₂]
  have e (i) : FlowScalar.rank (range T.p) i = ↑(min T.p i) := by
    simp [FlowScalar.rank,range_inter_range]
  have a := rank_run S (lead T k) (lead T k+T.n k) (by omega)
  have b := rank_run (range T.p) (lead T k) (lead T k+T.n k) (by omega)
  rw [e,e] at b
  simp only [base,Table.trace,run,FlowScalar.rim]
  omega

private theorem points (π : Fin (3 + corners T) → ℤ)
    (norm : ∀ r a, T.p ≤ r ∨ T.m ≤ a → contour T π r a = 0)
    (hy : Planar.Flow (drop T π)) (i : Fin 3) :
    (π (boundary T (lead T i)) - link T i) -
      (π (boundary T (lead T (i+1))) - link T (i+1)) =
      T.trace (Planar.selected (drop T π)) i := by
  let y := drop T π
  have bound := (lengths T).2
  unfold Table.totalSlots at bound
  have h (k : ℕ) (hk : k ≤ T.p+T.m) :
      FlowScalar.rim T.p (Planar.selected y) k =
        π (boundary T k) - π (point T T.p T.m) := (heights T _ norm _ hy (tensor T π).symm k hk).symm
  have z : π (boundary T (T.p+T.m)) = π (boundary T 0) := by
    have a := norm T.p 0 (Or.inl le_rfl)
    have b := norm 0 T.m (Or.inr le_rfl)
    simp only [boundary,Nat.add_sub_cancel_left,Nat.sub_zero,Nat.zero_sub,
      Nat.sub_eq_zero_of_le (Nat.le_add_right T.p T.m)]
    unfold contour at a b
    omega
  have e := rim_eq T (Planar.selected y) i
  have hi : lead T i + T.n i ≤ T.p+T.m := by fin_cases i <;> simp [lead] <;> omega
  rw [h _ hi,h _ (by omega)] at e
  have s : base T 0 + base T 1 + base T 2 = 0 := ((T.box _).mp (base_mem T)).1
  rw [bound] at z
  unfold y at e
  fin_cases i <;> norm_num [lead,link,Fin.reduceAdd] at e ⊢ <;> omega

private theorem delta_cost (π : Fin (3+corners T) → ℤ) :
    (tensionNet T).cost ⬝ᵥ delta T π = price T (drop T π) := by
  simp [tensionNet,dotProduct,Fin.sum_univ_add,delta]
  erw [← (FlowScalar.arcId T.p T.m).sum_comp]
  simp [charges,price,drop]

private theorem delta_bounds (π : Fin (3+corners T) → ℤ) :
    (tensionNet T).lower ≤ delta T π ∧ delta T π ≤ (tensionNet T).upper ↔
    (∀ i : Fin 3, π (boundary T (lead T i)) - π (i.castAdd (corners T)) = link T i) ∧
    (∀ a : Fin T.m, π (point T T.p (a.val+1)) = π (point T T.p a.val)) ∧
    (∀ r : Fin T.p, π (point T (r.val+1) T.m) = π (point T r.val T.m)) ∧
    (∀ e, 0 ≤ drop T π e ∧ drop T π e ≤ 1) := by
  have eq (x y : ℤ) : y ≤ x ∧ x ≤ y ↔ x = y := ⟨fun h ↦ le_antisymm h.2 h.1,by rintro rfl; simp⟩
  rw [Pi.le_def,Pi.le_def,← forall_and]
  simp only [tensionNet,delta,Fin.forall_fin_add,Fin.append_left,Fin.append_right,
    Function.comp_apply,Pi.zero_apply,Pi.one_apply,eq,sub_eq_zero]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    ((FlowScalar.arcId T.p T.m).symm.surjective.forall (p := fun e ↦
      0 ≤ drop T π e ∧ drop T π e ≤ 1)).symm))

private theorem constantSide {α : Sort*} {n : ℕ} (f : ℕ → α)
    (h : ∀ a : Fin n, f (a.val+1) = f a.val) (i : ℕ) (le : i ≤ n) : f i = f n := by
  induction le using Nat.decreasingInduction with
  | self => rfl
  | of_succ i hi ih => exact (h ⟨i,hi⟩).symm.trans ih

private theorem point_eq (r a : ℕ) :
    point T r a = point T (min r T.p) (min a T.m) := by simp [point]

private theorem tensionPrice (ξ : Triple) :
    (tensionNet T).Minimum ((tensionNet T).Tension ξ) (shifted T ξ) := by
  apply realizes
  · rintro z ⟨lo,hi,π,e,term⟩
    have e' : z = delta T π := funext e
    subst z
    obtain ⟨hl,ht,hr,hb⟩ := (delta_bounds T π).mp ⟨lo,hi⟩
    have norm (r a : ℕ) (h : T.p ≤ r ∨ T.m ≤ a) : contour T π r a = 0 := by
      rw [contour,sub_eq_zero,point_eq]
      rcases h with h|h
      · rw [min_eq_right h]
        exact constantSide (fun i ↦ π (point T T.p i)) ht _ (min_le_right ..)
      rw [min_eq_right h]
      exact constantSide (fun i ↦ π (point T i T.m)) hr _ (min_le_right ..)
    have hy : Planar.Flow (drop T π) :=
      ⟨hb,by rw [tensor]; exact conserve T _ norm⟩
    refine ⟨_,hy,?_,delta_cost T π⟩
    funext i
    have p := points T π norm hy i
    have a := hl i
    have b := hl (i+1)
    have c := term i
    change π (i.castAdd (corners T)) - π ((i+1).castAdd (corners T)) = ξ i at c
    omega
  intro y hy eq
  obtain ⟨H,g⟩ := FlowScalar.integrate (x := y) hy.2
  let F := fun z : Fin (corners T) ↦
    H (finProdFinEquiv.symm z).1.val (finProdFinEquiv.symm z).2.val
  let w := fun i ↦ F (finProdFinEquiv
    ((⟨min (T.p - lead T i) T.p,by omega⟩ : Fin (T.p+1)),
      (⟨min (lead T i - T.p) T.m,by omega⟩ : Fin (T.m+1)))) - link T i
  let π : Fin (3+corners T) → ℤ := Fin.append w F
  have read (r a : ℕ) : π (point T r a) = H r a := by
    simp only [π,point,Fin.append_right,F,Equiv.symm_apply_apply]
    by_cases h : T.p ≤ r ∨ T.m ≤ a
    · rw [g.1 r a h,g.1 _ _ (by omega)]
    rw [min_eq_left (by omega),min_eq_left (by omega)]
  have norm : contour T π = H := by
    funext r a
    rw [contour,read,read,g.1 T.p T.m (.inl le_rfl),sub_zero]
  have drop_eq : drop T π = y := by rw [tensor,norm,g.wire_eq]
  have hl (i : Fin 3) : π (boundary T (lead T i)) - π (i.castAdd (corners T)) = link T i := by
    simp only [π,boundary,point,Fin.append_right,Fin.append_left,w]
    ring
  have box := (delta_bounds T π).mpr ⟨hl,
    fun a ↦ by rw [read,read,g.1 _ _ (.inl le_rfl),g.1 _ _ (.inl le_rfl)],
    fun r ↦ by rw [read,read,g.1 _ _ (.inr le_rfl),g.1 _ _ (.inr le_rfl)],
    by rw [drop_eq]; exact hy.1⟩
  refine ⟨_,⟨box.1,box.2,π,fun _ ↦ rfl,?_⟩,by rw [delta_cost,drop_eq]⟩
  intro i
  have p := points T π (by rw [norm]; exact g.1) (by rw [drop_eq]; exact hy) i
  rw [drop_eq,eq] at p
  change π (i.castAdd (corners T)) - π ((i+1).castAdd (corners T)) = ξ i
  have := hl i
  have := hl (i+1)
  omega

private theorem connected (N : Network)
    (h : ∀ f : Fin N.n → Prop, (∀ e, f (N.D.tail e) = f (N.D.head e)) → ∀ u v, f u = f v) :
    N.D.Connected := by
  let G := SimpleGraph.fromRel (fun u v ↦ ∃ i, N.D.tail i = u ∧ N.D.head i = v)
  have : Nonempty (Fin N.n) := ⟨N.terminal 0⟩
  have arc (e) : G.Reachable (N.D.tail e) (N.D.head e) := by
    by_cases he : N.D.tail e = N.D.head e
    · rw [he]
    exact SimpleGraph.Adj.reachable (show G.Adj _ _ from ⟨he,Or.inl ⟨e,rfl,rfl⟩⟩)
  refine ⟨fun u v ↦ ?_⟩
  have same (e) : G.Reachable u (N.D.tail e) = G.Reachable u (N.D.head e) :=
    propext ⟨fun p ↦ p.trans (arc e),fun p ↦ p.trans (arc e).symm⟩
  exact (h (G.Reachable u) same u v).mp SimpleGraph.Reachable.rfl

private theorem flow_connected : (flowNet T).D.Connected := by
  apply connected
  intro f hf
  let L := layout T
  let v := fun i : Fin 3 ↦ f (i.castAdd L.n)
  have tri (i) : v i = v (i+1) := by
    have e := hf (Fin.castAdd L.mArcs i)
    simp only at e
    erw [Fin.append_left,Fin.append_left] at e
    exact e
  have common (i) : v i = v 0 := by
    fin_cases i
    · rfl
    · exact (tri 0).symm
    exact tri 2
  let g := f ∘ L.addr
  have edges (e : Arc L.p L.m) : g (FlowScalar.tail e) = g (FlowScalar.head e) := by
    have h := hf ((FlowScalar.arcId L.p L.m e).natAdd 3)
    simp only at h
    erw [Fin.append_right,Fin.append_right] at h
    change g (FlowScalar.tail ((FlowScalar.arcId L.p L.m).symm (FlowScalar.arcId L.p L.m e))) =
      g (FlowScalar.head ((FlowScalar.arcId L.p L.m).symm (FlowScalar.arcId L.p L.m e))) at h
    simpa only [Equiv.symm_apply_apply] using h
  have cell (r : Fin L.p) (a : ℕ) (ha : a < L.m) (b : Bool) :
      g (.inr (b,r.val,a)) = v 0 := by
    induction a generalizing b with
    | zero =>
      have x : g (.inr (false,r.val,0)) = v 0 :=
        (edges (r,⟨0,ha⟩,0)).symm.trans (common (L.block (L.p-1-r.val)))
      cases b
      · exact x
      exact (edges (r,⟨0,ha⟩,2)).symm.trans x
    | succ a ih =>
      have x : g (.inr (false,r.val,a+1)) = v 0 :=
        (edges (r,⟨a+1,ha⟩,0)).symm.trans (ih (by omega) true)
      cases b
      · exact x
      exact (edges (r,⟨a+1,ha⟩,2)).symm.trans x
  have all (u : Fin (3+L.n)) : f u = v 0 := by
    refine Fin.addCases common ?_ u
    intro j
    obtain ⟨⟨r,a,b⟩,rfl⟩ := (FlowScalar.cellId L.p L.m).surjective j
    rw [← L.addr_at]
    exact cell r a a.isLt b
  exact fun u w ↦ (all u).trans (all w).symm

private theorem tension_connected : (tensionNet T).D.Connected := by
  apply connected
  intro f hf
  let g := fun r a ↦ f (point T r a)
  let k := T.p*(T.m*3)
  have grid (e : Arc T.p T.m) : f (mesh T e).1 = f (mesh T e).2 := by
    have h := hf ((((FlowScalar.arcId T.p T.m e).natAdd T.p).natAdd T.m).natAdd 3)
    simpa [tensionNet,k] using h
  have right (r : ℕ) (hr : r ≤ T.p) : g r T.m = g T.p T.m := by
    refine constantSide (fun i ↦ g i T.m) ?_ r hr
    intro i
    have h := hf (((i.castAdd k).natAdd T.m).natAdd 3)
    simpa [tensionNet,g,k] using h.symm
  have top (a : ℕ) (ha : a ≤ T.m) : g T.p a = g T.p T.m := by
    refine constantSide (g T.p) ?_ a ha
    intro i
    have h := hf ((i.castAdd (T.p+k)).natAdd 3)
    simpa [tensionNet,g,k] using h.symm
  have cell (r a) : g r a = g T.p T.m := by
    change f (point T r a) = _
    rw [point_eq]
    by_cases hr : T.p ≤ r
    · rw [min_eq_right hr]
      exact top _ (min_le_right ..)
    rw [min_eq_left (le_of_not_ge hr)]
    refine (constantSide (g r) ?_ _ (min_le_right ..)).trans (right r (le_of_not_ge hr))
    intro i
    exact grid (⟨r,by omega⟩,i,1)
  have all (u : Fin (3 + corners T)) : f u = g T.p T.m := by
    refine Fin.addCases ?_ ?_ u
    · intro i
      have h := hf (i.castAdd (T.m+(T.p+k)))
      simp [k] at h
      exact (propext h).trans (cell _ _)
    intro j
    obtain ⟨⟨r,a⟩,rfl⟩ := (finProdFinEquiv (m := T.p+1) (n := T.m+1)).surjective j
    simpa only [g,point,min_eq_left (Nat.le_of_lt_succ r.isLt),
      min_eq_left (Nat.le_of_lt_succ a.isLt)] using cell r.val a.val
  exact fun u w ↦ (all u).trans (all w).symm

private theorem varpi (r a : ℕ) (hr : r < T.p) (ha : a < T.m) :
    T.varpi (T.p-r) (a+1) =
      (layout T).val (FlowScalar.rect T.p (r+1) (a+1)) -
      (layout T).val (FlowScalar.rect T.p r a) := by
  have e (S : Finset ℕ) (h : SlotSet T.p T.m S) :
      T.fbar S = (layout T).val S - offset T := by
    rw [Table.fbar,(fourPointIdentity_aux_trace T h).1]
    rfl
  rw [Table.varpi,show T.p-(T.p-r) = r by omega, Nat.add_sub_cancel]
  erw [e _ (FlowScalar.rect_slots hr ha),e _ (FlowScalar.rect_slots hr.le ha.le)]
  ring

open GroupSFM Shared.FlowScalar.Layout

section

variable {I : Type} {E : Env I} {A : I → Table}
  {o : ∀ i, Fin (A i).Ω.card ≃ ↥(A i).Ω}

private def entries (T : Table) (o : Fin T.Ω.card ≃ ↥T.Ω) :=
  (menu T o).input (Equiv.refl (Fin 1))

private theorem menuCode (h : SP E (fun i ↦ networkInput (A i).ρ (A i).Ω (o i) (A i).f)) :
    SP E (fun i ↦ entries (A i) (o i)) := by
  refine h.snd.len.vec fun D l j ↦ ?_
  have row := (h.snd.pull l).get (i := Sigma.snd) j
  exact row.fst.both ((Run.const D 0).both row.snd)

private theorem bendCode (d : SP E (fun i ↦ entries (A i) (o i)))
    {r a : I → ℕ} (row : SP E (fun i ↦ .idx (r i))) (col : SP E (fun i ↦ .idx (a i)))
    (hr : ∀ i, r i < (A i).p) (ha : ∀ i, a i < (A i).m) :
    SP E (fun i ↦ .rat ((A i).varpi ((A i).p-r i) (a i+1))) := by
  let f := fun i ↦ fits (A i) (o i)
  have h := readCode f (e := fun _ ↦ Equiv.refl (Fin 1)) d
  have x := rectCode h f (e := fun _ ↦ Equiv.refl (Fin 1)) d
    (row.add (Run.one E)) (col.add (Run.one E)) hr ha
  have y := rectCode h f (e := fun _ ↦ Equiv.refl (Fin 1)) d row col
    (fun i ↦ (hr i).le) (fun i ↦ (ha i).le)
  exact (x.subQ y).congr fun i ↦ by rw [varpi _ _ _ (hr i) (ha i),Int.cast_sub]; rfl

private theorem chargesCode (d : SP E (fun i ↦ entries (A i) (o i))) :
    SP E (fun i ↦ .integerVector (charges (A i).cost)) := by
  have h := readCode (fun i ↦ fits (A i) (o i)) (e := fun _ ↦ Equiv.refl (Fin 1)) d
  refine arcTable (fun i e ↦ .rat ((A i).cost e)) h ?_
  intro J D π l r a x y j
  fin_cases j
  · have cur := bendCode (A := A ∘ π) (o := fun i ↦ o (π i)) (d.pull l) x y
      (fun i ↦ (r i).isLt) (fun i ↦ (a i).isLt)
    have prev := bendCode (A := A ∘ π) (o := fun i ↦ o (π i)) (d.pull l) x (y.sub (Run.one D))
      (fun i ↦ (r i).isLt) (fun i ↦ (Nat.sub_le _ _).trans_lt (a i).isLt)
    refine ((y.eq (Run.zero D)).iteQ cur (cur.subQ prev)).congr fun i ↦ ?_
    by_cases e : (a i).val = 0
    · simp [Table.cost,e]
    simp [Table.cost,e,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr e)]
  · exact (Run.zeroQ D).congr fun i ↦ by simp [Table.cost]
  exact (Run.zeroQ D).congr fun i ↦ by simp [Table.cost]

private theorem pairEnds {p m : I → ℕ} {x y : ∀ i, Fin (m i) → Fin (p i)}
    (u : SP E (fun i ↦ .vec (m i) fun j ↦ .idx (x i j).val))
    (v : SP E (fun i ↦ .vec (m i) fun j ↦ .idx (y i j).val)) :
    SP E (fun i ↦ .vec (m i) fun j ↦ .endpoints (x i j,y i j)) :=
  u.len.vec fun _ l j ↦ ((u.pull l).get (i := Sigma.snd) j).both ((v.pull l).get (i := Sigma.snd) j)

private theorem append {p m n : I → ℕ} {x y : ∀ i, Fin (m i) → Fin (p i)}
    {s t : ∀ i, Fin (n i) → Fin (p i)}
    (u : SP E (fun i ↦ .vec (m i) fun j ↦ .endpoints (x i j,y i j)))
    (v : SP E (fun i ↦ .vec (n i) fun j ↦ .endpoints (s i j,t i j))) :
    SP E (fun i ↦ .vec (m i + n i) fun j ↦ .endpoints
      (Fin.append (x i) (s i) j,Fin.append (y i) (t i) j)) := by
  refine (u.appendArray v).congr fun _ ↦ congrArg (Value.vec _) ?_
  funext j
  induction j using Fin.addCases <;> simp

private theorem cat {m n : I → ℕ} {x : ∀ i, Fin (m i) → ℤ} {y : ∀ i, Fin (n i) → ℤ}
    (u : SP E (fun i ↦ .integerVector (x i))) (v : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .integerVector (Fin.append (x i) (y i))) := by
  refine (u.appendArray v).congr fun _ ↦ congrArg (Value.vec _) ?_
  funext j
  induction j using Fin.addCases <;> simp

private theorem zeros {m : I → ℕ} (h : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ .integerVector (0 : Fin (m i) → ℤ)) :=
  h.vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp

private theorem ones {m : I → ℕ} (h : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ .integerVector (1 : Fin (m i) → ℤ)) :=
  h.vec fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp

private theorem pointCode (h : Read E (fun i ↦ layout (A i))) {r a : I → ℕ}
    (x : SP E (fun i ↦ .idx (r i))) (y : SP E (fun i ↦ .idx (a i)))
    (hr : ∀ i, r i ≤ (A i).p) (ha : ∀ i, a i ≤ (A i).m) :
    SP E (fun i ↦ .idx (point (A i) (r i) (a i)).val) := by
  refine ((Run.const E 3).add (y.add ((h.m.add (Run.one E)).mul x))).congr fun i ↦ ?_
  simp only [point,Fin.val_natAdd,finProdFinEquiv_apply_val,min_eq_left (hr i),min_eq_left (ha i)]
  rfl

private theorem terminals {n : I → ℕ} :
    SP E (fun i ↦ .vec 3 fun j ↦ .idx (j.castAdd (n i)).val) :=
  Run.fixedVector fun j ↦ Run.const E j.val

set_option maxHeartbeats 700000 in
private theorem meshCode (h : Read E (fun i ↦ layout (A i))) :
    SP E (fun i ↦ .vec ((A i).p*((A i).m*3)) fun j ↦
      .endpoints (mesh (A i) ((FlowScalar.arcId (A i).p (A i).m).symm j))) := by
  refine arcTable (L := fun i ↦ layout (A i)) (fun i e ↦ .endpoints (mesh (A i) e)) h ?_
  intro J D π l r a x y j
  have low := pointCode (A := A ∘ π) (h.pull l) x y (fun i ↦ (r i).isLt.le) (fun i ↦ (a i).isLt.le)
  fin_cases j
  · exact (pointCode (A := A ∘ π) (h.pull l) (x.add (Run.one D)) y
      (fun i ↦ (r i).isLt) (fun i ↦ (a i).isLt.le)).both low
  · exact (pointCode (A := A ∘ π) (h.pull l) x (y.add (Run.one D))
      (fun i ↦ (r i).isLt.le) (fun i ↦ (a i).isLt)).both low
  exact (pointCode (A := A ∘ π) (h.pull l) (x.add (Run.one D)) (y.add (Run.one D))
    (fun i ↦ (r i).isLt) (fun i ↦ (a i).isLt)).both low

private theorem leadCode (h : Read E (fun i ↦ layout (A i))) (j : Fin 3) :
    SP E (fun i ↦ .idx (lead (A i) j)) := by
  fin_cases j
  · exact Run.zero E
  · exact h.d 0
  exact (h.d 0).add (h.d 1)

private theorem tensionEnds (h : Read E (fun i ↦ layout (A i))) :
    SP E (fun i ↦ .vec (tensionNet (A i)).m fun j ↦
      .endpoints ((tensionNet (A i)).D.tail j,(tensionNet (A i)).D.head j)) := by
  simp only [tensionNet]
  refine append ?_ (append ?_ (append ?_ ?_))
  · refine Run.fixedVector fun j ↦ ?_
    have u := leadCode h j
    refine (Run.const E j.val).both (pointCode (A := A) h (h.p.sub u) (u.sub h.p)
      (fun _ ↦ Nat.sub_le ..) ?_)
    intro i
    have e := (lengths (A i)).2
    unfold Table.totalSlots at e
    change lead (A i) j - (A i).p ≤ (A i).m
    fin_cases j <;> simp [lead] <;> omega
  · refine h.m.vec fun D l a ↦ ?_
    let B := fun i : Steps (fun i ↦ (layout (A i)).m) ↦ A i.1
    exact (pointCode (A := B) (h.pull l) (h.p.pull l) a (fun _ ↦ le_rfl)
      (fun i ↦ i.2.isLt.le)).both (pointCode (A := B) (h.pull l) (h.p.pull l)
      (a.add (Run.one D)) (fun _ ↦ le_rfl) (fun i ↦ i.2.isLt))
  · refine h.p.vec fun D l r ↦ ?_
    let B := fun i : Steps (fun i ↦ (layout (A i)).p) ↦ A i.1
    exact (pointCode (A := B) (h.pull l) r (h.m.pull l) (fun i ↦ i.2.isLt.le)
      (fun _ ↦ le_rfl)).both (pointCode (A := B) (h.pull l) (r.add (Run.one D))
      (h.m.pull l) (fun i ↦ i.2.isLt) (fun _ ↦ le_rfl))
  exact meshCode h

private theorem flowEnds (h : Read E (fun i ↦ layout (A i))) :
    SP E (fun i ↦ .vec (flowNet (A i)).m fun j ↦
      .endpoints ((flowNet (A i)).D.tail j,(flowNet (A i)).D.head j)) := by
  obtain ⟨x,y⟩ := endsCode h
  simp only [flowNet]
  refine append (Run.fixedVector fun j ↦ (Run.const E j.val).both (Run.const E (j+1).val)) ?_
  exact pairEnds x y

end

private def result : Value :=
  .pair (.pair (.integerVector (base T)) (.rat (offset T)))
    (.pair (flowNet T).output (tensionNet T).output)

private theorem code {I : Type} {E : Env I} (A : I → Table)
    (o : ∀ i, Fin (A i).Ω.card ≃ ↥(A i).Ω)
    (input : SP E (fun i ↦ networkInput (A i).ρ (A i).Ω (o i) (A i).f)) :
    SP E (fun i ↦ result (A i)) := by
  have data := menuCode (A := A) (o := o) input
  let f := fun i ↦ fits (A i) (o i)
  have h := readCode f (e := fun _ ↦ Equiv.refl (Fin 1)) data
  have pair : SP E (fun i ↦ .pair (.integerVector (base (A i))) (.rat (offset (A i)))) := by
    refine (networkCode f (e := fun _ ↦ Equiv.refl (Fin 1)) data).snd.snd.snd.snd.congr fun i ↦ ?_
    rw [offset,base_eq]
    rfl
  have first := pair.fst.get (i := fun _ ↦ (0 : Fin 3)) (Run.const E 0)
  have last := pair.fst.get (i := fun _ ↦ (2 : Fin 3)) (Run.const E 2)
  have links : SP E (fun i ↦ .integerVector (link (A i))) := by
    refine Run.fixedVector fun j ↦ ?_
    fin_cases j
    · exact (Run.zeroQ E).congr fun _ ↦ by simp [link]
    · exact first
    exact last.negQ.congr fun _ ↦ by simp [link]
  have ph : SP E (fun i ↦ .integerVector (phi (A i))) := by
    refine Run.fixedVector fun j ↦ ?_
    fin_cases j
    · exact first.negQ.congr fun _ ↦ by simp [phi]
    · exact last
    exact (Run.zeroQ E).congr fun _ ↦ by simp [phi]
  have three := Run.const E 3
  have two := Run.const E 2
  have one := Run.one E
  have prices := chargesCode (A := A) (o := o) data
  have u := h.p.mul (h.m.mul three)
  have v := h.p.mul (h.m.mul two)
  have w := (h.p.add one).mul (h.m.add one)
  have flow : SP E (fun i ↦ (flowNet (A i)).output) := by
    exact (three.add v).both ((terminals (n := fun i ↦ (layout (A i)).n)).both
      ((flowEnds h).both ((cat (zeros three) prices).both
        ((cat ph (zeros u)).both (cat ph (ones u))))))
  have tension : SP E (fun i ↦ (tensionNet (A i)).output) := by
    exact (three.add w).both ((terminals (n := fun i ↦ corners (A i))).both
      ((tensionEnds h).both ((cat (zeros three) (cat (zeros h.m) (cat (zeros h.p) prices))).both
        ((cat links (cat (zeros h.m) (cat (zeros h.p) (zeros u)))).both
          (cat links (cat (zeros h.m) (cat (zeros h.p) (ones u))))))))
  exact pair.both (flow.both tension)

private structure Data where
  T : Table
  order : Fin T.Ω.card ≃ ↥T.Ω

private def input (i : Data) := networkInput i.T.ρ i.T.Ω i.order i.T.f

private theorem compute :
    ∃ (program : Program) (d e : ℕ), ∀ (T : Table) (o : Fin T.Ω.card ≃ ↥T.Ω),
      StrongRun program d e T.Ω.card (networkInput T.ρ T.Ω o T.f) (fun out ↦ out = result T) := by
  have words : Time (fun i : Data ↦ i.T.Ω.card) (fun i ↦ (input i).words) :=
    WordCost.pair (.const 1) (WordCost.vec Small.base
      (WordCost.pair (WordCost.vec (.const 3) (.const 1)) (.const 1)))
  let D : Env Data := ⟨fun _ ↦ silent,fun i ↦ i.T.Ω.card,input,
    fun i b ↦ (input i).width ≤ b,words,Small.budget fun _ _ h ↦ h⟩
  have ans := code Data.T Data.order (Run.arg D)
  obtain ⟨p,c,x,z,⟨d,t⟩,e,bit⟩ := finalHost_aux_seed (E := D) (fun _ ↦ rfl) ans
  refine ⟨p,d,e,fun T o ↦ ?_⟩
  let i : Data := ⟨T,o⟩
  exact ⟨c i,_,x i,z i,t i 0 trivial,bit i _ (le_max_right _ _),rfl⟩

private theorem valid (f : (flowNet T).OuterPlanarTerminals)
    (t : (tensionNet T).OuterPlanarTerminals) :
    Represents T.ρ T.Ω T.f (base T) (offset T) (flowNet T) (tensionNet T) := by
  have loop (N : Network) (h : N.OuterPlanarTerminals) : N.D.Loopless := by
    obtain ⟨p,q,_,_,_,_,ok⟩ := h
    intro i e
    obtain ⟨_,inj,a,b,_⟩ := ok i
    exact zero_ne_one (inj (a.trans ((congrArg p e).trans b.symm)))
  obtain ⟨bound,area⟩ := sizes T
  refine ⟨base_mem T,lex T,fin T _ (base_mem T),
    ⟨flow_connected T,loop _ f,f,?_,?_,?_⟩,⟨tension_connected T,loop _ t,t,?_,?_,?_⟩,
    fun ξ _ ↦ ⟨_,shift T ξ,flowPrice T false ξ,tensionPrice T ξ⟩,
    triangle T,triangle_prop T,fun ζ _ ↦ ⟨_,shift T _, flowPrice T true ζ⟩⟩
  · change 3 + T.p * (T.m * 2) ≤ _
    nlinarith
  · change 3 + T.p * (T.m * 3) ≤ _
    nlinarith
  · change ∀ e : Fin (3+(layout T).mArcs), _
    rw [Fin.forall_fin_add]
    simp
  · change 3 + (T.p+1)*(T.m+1) ≤ _
    nlinarith
  · change 3 + (T.m+(T.p+T.p*(T.m*3))) ≤ _
    nlinarith
  simp [tensionNet,Fin.forall_fin_add]

namespace Disk

private abbrev Pt := ℝ × ℝ

private def Open (p : Pt) := 0 < p.2 ∧ |p.1| + p.2 < 1

private def atTerm (i : Fin 3) : Pt := ![(1,0),(0,1),(-1,0)] i

private theorem term (i) : ¬ Open (atTerm i) ∧ (atTerm i).1^2 + (atTerm i).2^2 ≤ 1 := by
  fin_cases i <;> norm_num [atTerm,Open]

private theorem unit {p} (h : Open p) : p.1^2 + p.2^2 < 1 := by
  obtain ⟨pos,le⟩ := h
  nlinarith [sq_abs p.1,abs_nonneg p.1,mul_nonneg (abs_nonneg p.1) pos.le]

private def Stroke (x y : Pt) (R : Pt → Prop) :=
  ∃ q : Path x y, Set.InjOn q (Set.Ioo 0 1) ∧ ∀ t ∈ Set.Ioo 0 1, R (q t)

variable {R S U : Pt → Prop} {x y z : Pt}

private theorem Stroke.mono (p : Stroke x y R) (h : ∀ w, R w → U w) : Stroke x y U := by
  obtain ⟨q,i,g⟩ := p
  exact ⟨q,i,fun t ht ↦ h _ (g t ht)⟩

private theorem Stroke.reverse (p : Stroke x y R) : Stroke y x R := by
  obtain ⟨q,i,g⟩ := p
  have mem {t : unitInterval} (h : t ∈ Set.Ioo (0 : unitInterval) 1) :
      unitInterval.symm t ∈ Set.Ioo (0 : unitInterval) 1 := by
    change 0 < t.val ∧ t.val < 1 at h
    change 0 < 1 - t.val ∧ 1 - t.val < 1
    constructor <;> linarith
  exact ⟨q.symm,fun _ ht _ hu e ↦ unitInterval.symm_involutive.injective (i (mem ht) (mem hu) e),
    fun t ht ↦ g _ (mem ht)⟩

private theorem Stroke.join (p : Stroke x y R) (q : Stroke y z S) (skip : ¬ R y)
    (other : ¬ S y) (dis : ∀ a, R a → ¬ S a)
    (left : ∀ a, R a → U a) (mid : U y) (right : ∀ a, S a → U a) : Stroke x z U := by
  obtain ⟨f,i,h⟩ := p
  obtain ⟨g,j,k⟩ := q
  let a := f.trans g
  have cases' (t : unitInterval) (ht : t ∈ Set.Ioo 0 1) :
      (∃ s ∈ Set.Ioo (0 : unitInterval) 1, a t = f s ∧ s.val = 2*t.val) ∨
      (a t = y ∧ 2*t.val = 1) ∨
      (∃ s ∈ Set.Ioo (0 : unitInterval) 1, a t = g s ∧ s.val = 2*t.val-1) := by
    change 0 < t.val ∧ t.val < 1 at ht
    unfold a
    rw [Path.trans_apply]
    split
    · by_cases le : 2*t.val < 1
      · exact Or.inl ⟨⟨_,⟨by linarith,le.le⟩⟩,⟨show (0:ℝ) < 2*t.val by linarith,le⟩,rfl,rfl⟩
      have e : 2*t.val = 1 := by linarith
      exact Or.inr (Or.inl ⟨by convert f.target using 2; exact Subtype.ext e,e⟩)
    have le : 0 < 2*t.val-1 ∧ 2*t.val-1 < 1 := by constructor <;> linarith
    exact Or.inr (Or.inr ⟨⟨_,⟨le.1.le,le.2.le⟩⟩,⟨le.1,le.2⟩,rfl,rfl⟩)
  refine ⟨a,?_,?_⟩
  · intro t ht u hu e
    apply Subtype.ext
    rcases cases' t ht with ⟨v,hv,h₁,m⟩|⟨h₁,m⟩|⟨v,hv,h₁,m⟩ <;>
      rcases cases' u hu with ⟨w,hw,h₂,n⟩|⟨h₂,n⟩|⟨w,hw,h₂,n⟩ <;> rw [h₁,h₂] at e
    · linarith [congrArg Subtype.val (i hv hw e)]
    · exact (skip (e ▸ h v hv)).elim
    · exact (dis _ (h v hv) (e.symm ▸ k w hw)).elim
    · exact (skip (e.symm ▸ h w hw)).elim
    · linarith
    · exact (other (e.symm ▸ k w hw)).elim
    · exact (dis _ (h w hw) (e ▸ k v hv)).elim
    · exact (other (e ▸ k v hv)).elim
    linarith [congrArg Subtype.val (j hv hw e)]
  intro t ht
  rcases cases' t ht with ⟨v,hv,e,_⟩|⟨e,_⟩|⟨v,hv,e,_⟩ <;> rw [e]
  · exact left _ (h v hv)
  · exact mid
  exact right _ (k v hv)

private theorem segment (p : ℝ → Pt) (c : Continuous p) (a : p 0 = x) (b : p 1 = y)
    (inj : Set.InjOn p (Set.Ioo 0 1)) (h : ∀ t, 0 < t → t < 1 → R (p t)) :
    Stroke x y R := by
  let q : Path x y := ⟨⟨fun t ↦ p t.val,c.comp continuous_subtype_val⟩,a,b⟩
  exact ⟨q,fun _ ht _ hu e ↦ Subtype.ext (inj ht hu e),fun _ ht ↦ h _ ht.1 ht.2⟩

private theorem draw (N : Network) (p : Fin N.n → Pt) (R : Fin N.m → Pt → Prop)
    (inj : Function.Injective p) (terminals : ∀ i, p (N.terminal i) = atTerm i)
    (vertices : ∀ u, (p u).1^2 + (p u).2^2 ≤ 1)
    (ends : ∀ e, p (N.D.tail e) ≠ p (N.D.head e))
    (paths : ∀ e, Stroke (p (N.D.tail e)) (p (N.D.head e)) (R e))
    (ins : ∀ e a, R e a → a.1^2 + a.2^2 < 1)
    (avoid : ∀ e u, ¬ R e (p u)) (eq : ∀ e b a, R e a → R b a → e = b) :
    N.OuterPlanarTerminals := by
  choose q hi hit using paths
  refine ⟨⟨p,inj⟩,fun e ↦ q e,terminals 0,terminals 1,terminals 2,vertices,fun e ↦
    ⟨(q e).continuous,?_,(q e).source,(q e).target,?_⟩⟩
  · have only (t : unitInterval) (u) (h : q e t = p u) : t = 0 ∨ t = 1 := by
      by_contra! g
      exact avoid e u (h ▸ hit e t ⟨lt_of_le_of_ne unitInterval.nonneg' g.1.symm,
        lt_of_le_of_ne unitInterval.le_one' g.2⟩)
    have start {t} (h : q e t = q e 0) : t = 0 := by
      rcases only t _ (h.trans (q e).source) with h'|h'
      · exact h'
      subst t
      exact (ends e ((q e).source.symm.trans (h.symm.trans (q e).target))).elim
    have finish {t} (h : q e t = q e 1) : t = 1 := by
      rcases only t _ (h.trans (q e).target) with h'|h'
      · subst t
        exact (ends e ((q e).source.symm.trans (h.trans (q e).target))).elim
      exact h'
    intro t s h
    rcases eq_or_lt_of_le (show 0 ≤ t from unitInterval.nonneg') with a|a
    · rw [← a] at h ⊢; exact (start h.symm).symm
    rcases eq_or_lt_of_le (show t ≤ 1 from unitInterval.le_one') with b|b
    · rw [b] at h ⊢; exact (finish h.symm).symm
    rcases eq_or_lt_of_le (show 0 ≤ s from unitInterval.nonneg') with c|c
    · rw [← c] at h ⊢; exact start h
    rcases eq_or_lt_of_le (show s ≤ 1 from unitInterval.le_one') with d|d
    · rw [d] at h ⊢; exact finish h
    exact hi e ⟨a,b⟩ ⟨c,d⟩ h
  intro t a b
  have rt := hit e t ⟨a,b⟩
  refine ⟨ins _ _ rt,?_,?_⟩
  · rintro ⟨u,h⟩
    exact avoid e u ((congrArg (R e) h).mpr rt)
  rintro j ne ⟨s,h⟩
  have r : R e (q j s) := (congrArg (R e) h).mpr rt
  rcases eq_or_lt_of_le (show 0 ≤ s from unitInterval.nonneg') with c|c
  · rw [← c,Path.source] at r
    exact avoid _ _ r
  rcases eq_or_lt_of_le (show s ≤ 1 from unitInterval.le_one') with d|d
  · rw [d,Path.target] at r
    exact avoid _ _ r
  exact ne (eq j e _ (hit j s ⟨c,d⟩) r)

private def compress (x : ℝ) := Real.arctan x / (Real.pi / 2)

private theorem comp_lt (x) : |compress x| < 1 := by
  have d : 0 < Real.pi / 2 := by positivity
  rw [compress,abs_div,abs_of_pos d,div_lt_one d,abs_lt]
  exact ⟨Real.neg_pi_div_two_lt_arctan x,Real.arctan_lt_pi_div_two x⟩

private theorem comp_mono : StrictMono compress :=
  fun _ _ h ↦ div_lt_div_of_pos_right (Real.arctan_strictMono h) (by positivity)

private def strip (u v : ℝ) : Pt := (u,(1-|u|)/(1+max v 0))

private theorem strip_inside {u v : ℝ} (a : |u| < 1) (b : 0 < v) : Open (strip u v) := by
  simp only [Open,strip,max_eq_left b.le]
  have p : 0 < 1-|u| := sub_pos.mpr a
  exact ⟨div_pos p (by linarith),by linarith [div_lt_self p (show 1 < 1+v by linarith)]⟩

private theorem strip_eq {u v x y : ℝ} (a : |u| < 1) (b : 0 ≤ v) (c : 0 ≤ y)
    (e : strip u v = strip x y) : u = x ∧ v = y := by
  have t : u = x := congrArg Prod.fst e
  subst x
  have h := congrArg Prod.snd e
  simp only [strip,max_eq_left b,max_eq_left c] at h
  rw [div_eq_div_iff (by linarith) (by linarith)] at h
  exact ⟨rfl,add_left_cancel (mul_left_cancel₀ (sub_pos.mpr a).ne' h.symm)⟩

private theorem strip_cont {u v : ℝ → ℝ} (a : Continuous u) (b : Continuous v) :
    Continuous (fun s ↦ strip (u s) (v s)) := by
  unfold strip
  have nz (s) : 1 + max (v s) 0 ≠ 0 := by linarith [le_max_right (v s) 0]
  fun_prop (disch := exact nz _)

private def pos (r a : ℝ) := strip (compress (r-a)) (1+max (min r a) 0)

private theorem inside (r a) : Open (pos r a) :=
  strip_inside (comp_lt _) (by linarith [le_max_right (min r a) 0])

private theorem grid_eq {r a s b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (e : pos r a = pos s b) : r = s ∧ a = b := by
  obtain ⟨h,k⟩ := strip_eq (comp_lt (r-a)) (by positivity) (by positivity) e
  have d := comp_mono.injective h
  rw [max_eq_left (le_min hr ha),max_eq_left (le_min hs hb)] at k
  rcases le_total r a with t|t <;> rcases le_total s b with u|u <;>
    simp only [min_eq_left t,min_eq_right t,min_eq_left u,min_eq_right u] at k <;>
    constructor <;> linarith

private theorem grid_cont {r a : ℝ → ℝ} (hr : Continuous r) (ha : Continuous a) :
    Continuous (fun s ↦ pos (r s) (a s)) := by
  unfold pos compress
  apply strip_cont <;> fun_prop

private def part (i : Fin 3) (d t : ℝ) :=
  (1-t)*(1-i.val) + t*compress d

private def Fan (i : Fin 3) (d : ℝ) (p : Pt) :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = strip (part i d t) t

private theorem fan_x (i : Fin 3) (d : ℝ) {t : ℝ} (h : 0 < t) (le : t < 1) :
    |part i d t| < 1 := by
  obtain ⟨a,b⟩ := abs_lt.mp (comp_lt d)
  have up : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
  have lo : (0:ℝ) ≤ i.val := by positivity
  unfold part
  rw [abs_lt]
  constructor <;> nlinarith

private theorem Fan.inside {i d p} (h : Fan i d p) : Open p := by
  obtain ⟨t,a,b,rfl⟩ := h
  exact strip_inside (fan_x i d a b) a

private theorem noFan {i d r a} : ¬ Fan i d (pos r a) := by
  rintro ⟨t,h,l,e⟩
  have eq := (strip_eq (fan_x i d h l) h.le (by positivity) e.symm).2
  linarith [le_max_right (min r a) 0]

private theorem fan (i : Fin 3) (r a : ℝ) (h : r = 0 ∨ a = 0) :
    Stroke (atTerm i) (pos r a) (Fan i (r-a)) := by
  refine segment (fun t ↦ strip (part i (r-a) t) t)
    (strip_cont (by unfold part; fun_prop) continuous_id) ?_ ?_ ?_
    (fun t h k ↦ ⟨t,h,k,rfl⟩)
  · fin_cases i <;> norm_num [strip,part,atTerm]
  · have e : min r a ≤ 0 := by rcases h with h|h <;> simp [h]
    simp [part,pos,max_eq_right e]
  exact fun _ ht _ hu e ↦ (strip_eq (fan_x _ _ ht.1 ht.2) ht.1.le hu.1.le e).2

private theorem fan_eq {i j d e p} (h : Fan i d p) (k : Fan j e p)
    (order : i ≤ j) (rev : e ≤ d) : i = j ∧ d = e := by
  obtain ⟨t,l,u,rfl⟩ := h
  obtain ⟨s,v,_,eq⟩ := k
  obtain ⟨a,rfl⟩ := strip_eq (fan_x i d l u) l.le v.le eq
  have b : (i.val : ℝ) ≤ j.val := by exact_mod_cast order
  have c := comp_mono.monotone rev
  unfold part at a
  have same : (i.val : ℝ) = j.val := by nlinarith
  have same' : compress d = compress e := by rw [same] at a; nlinarith
  exact ⟨Fin.ext (by exact_mod_cast same),comp_mono.injective same'⟩

private theorem parts {r s : ℕ} {x y : ℝ}
    (a : 0 ≤ x) (b : x < 1) (c : 0 ≤ y) (d : y < 1)
    (e : ↑r + x = ↑s + y) : r = s ∧ x = y := by
  have rs : r = s := by
    rcases lt_trichotomy r s with h|h|h
    · have : (r : ℝ)+1 ≤ s := by exact_mod_cast h
      linarith
    · exact h
    have : (s : ℝ)+1 ≤ r := by exact_mod_cast h
    linarith
  subst s
  exact ⟨rfl,add_left_cancel e⟩

private def along (j k : Fin 3) (t : ℝ) := if j = k then 0 else t

private theorem along_mem (j k) {t} (h : 0 < t) (u : t < 1) :
    0 ≤ along j k t ∧ along j k t < 1 := by unfold along; split <;> constructor <;> linarith

private def Cross (r a : ℕ) (j : Fin 3) (p : Pt) :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = pos (r + along j 1 t) (a + along j 0 t)

private theorem cross_only {r a s b j k p}
    (h : Cross r a j p) (g : Cross s b k p) : r = s ∧ a = b ∧ j = k := by
  obtain ⟨t,lt,ht,rfl⟩ := h
  obtain ⟨u,lu,hu,e⟩ := g
  obtain ⟨x,y⟩ := along_mem j 1 lt ht
  obtain ⟨z,w⟩ := along_mem j 0 lt ht
  obtain ⟨x',y'⟩ := along_mem k 1 lu hu
  obtain ⟨z',w'⟩ := along_mem k 0 lu hu
  obtain ⟨c,d⟩ := grid_eq (by positivity) (by positivity) (by positivity) (by positivity) e
  obtain ⟨er,ec⟩ := parts x y x' y' c
  obtain ⟨ea,ed⟩ := parts z w z' w' d
  refine ⟨er,ea,?_⟩
  fin_cases j <;> fin_cases k <;> simp [along] at ec ed ⊢ <;> linarith

private theorem cross_avoids {r a j} (s b : ℕ) : ¬ Cross r a j (pos s b) := by
  rintro ⟨t,l,h,e⟩
  obtain ⟨x,y⟩ := along_mem j 1 l h
  obtain ⟨z,w⟩ := along_mem j 0 l h
  obtain ⟨c,d⟩ := grid_eq (by positivity) (by positivity) (by positivity) (by positivity) e.symm
  have m := (parts x y le_rfl zero_lt_one (c.trans (add_zero _).symm)).2
  have n := (parts z w le_rfl zero_lt_one (d.trans (add_zero _).symm)).2
  fin_cases j <;> simp [along] at m n <;> linarith

private theorem Cross.inside {r a j p} (h : Cross r a j p) : Open p := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact Disk.inside ..

private theorem Cross.not_fan {r a j p} (h : Cross r a j p) (i d) : ¬ Fan i d p := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact noFan

private theorem cross (r a : ℕ) (j : Fin 3) :
    Stroke (pos r a) (pos (r + along j 1 1) (a + along j 0 1)) (Cross r a j) := by
  refine segment (fun t ↦ pos (r + along j 1 t) (a + along j 0 t)) ?_
    (by simp [along]) rfl ?_ (fun t h k ↦ ⟨t,h,k,rfl⟩)
  · unfold along
    split_ifs <;> apply grid_cont <;> fun_prop
  intro t ht u hu e
  have v := (along_mem j 1 ht.1 ht.2).1
  have w := (along_mem j 0 ht.1 ht.2).1
  have x := (along_mem j 1 hu.1 hu.2).1
  have y := (along_mem j 0 hu.1 hu.2).1
  obtain ⟨c,d⟩ := grid_eq (by positivity) (by positivity) (by positivity) (by positivity) e
  fin_cases j <;> simp [along] at c d <;> assumption

private theorem term_inj : Function.Injective atTerm := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [atTerm]

private theorem term_ne (i) {p : Pt} (h : Open p) : atTerm i ≠ p :=
  fun e ↦ (term i).1 (e.symm ▸ h)

private theorem attach {n} (g : Fin n → Pt) (hg : Function.Injective g) (hi : ∀ j, Open (g j)) :
    Function.Injective (Fin.append atTerm g) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right]
  · exact fun h ↦ congrArg _ (term_inj h)
  · exact fun h ↦ (term_ne _ (hi _) h).elim
  · exact fun h ↦ (term_ne _ (hi _) h.symm).elim
  exact fun h ↦ congrArg _ (hg h)

private theorem nat_inj {r a s b : ℕ} (e : pos r a = pos s b) : r = s ∧ a = b := by
  obtain ⟨u,v⟩ := grid_eq (by positivity) (by positivity) (by positivity) (by positivity) e
  exact ⟨by exact_mod_cast u,by exact_mod_cast v⟩

private def coord (j : Fin (corners T)) :=
  pos (finProdFinEquiv.symm j).1.val (finProdFinEquiv.symm j).2.val

private def sites := Fin.append atTerm (coord T)

private theorem sites_inj : Function.Injective (sites T) := by
  refine attach _ ?_ (fun _ ↦ inside ..)
  intro i j h
  obtain ⟨r,a⟩ := nat_inj h
  exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext r) (Fin.ext a))

private theorem sites_read (r a : ℕ) (hr : r ≤ T.p) (ha : a ≤ T.m) :
    sites T (point T r a) = pos r a := by simp [sites,point,coord,min_eq_left hr,min_eq_left ha]

private def port (i : Fin 3) := (T.p : ℝ) - lead T i

private abbrev Tag := (Fin 3) ⊕ (ℕ × ℕ × Fin 3)

private def label : Fin (tensionNet T).m → Tag :=
  Fin.append Sum.inl (Fin.append (fun a : Fin T.m ↦ Sum.inr (T.p,a.val,1))
    (Fin.append (fun r : Fin T.p ↦ Sum.inr (r.val,T.m,0))
      (fun e ↦
        let c := (FlowScalar.arcId T.p T.m).symm e
        Sum.inr (c.1.val,c.2.1.val,c.2.2))))

private def meet : Tag → Pt → Prop
  | .inl i => Fan i (port T i)
  | .inr (r,a,j) => Cross r a j

private theorem label_inj : Function.Injective (label T) := by
  have dec (e : Fin (tensionNet T).m) :
      (∃ i : Fin 3, e = i.castAdd (T.m+(T.p+T.p*(T.m*3))) ∧ label T e = .inl i) ∨
      (∃ a : Fin T.m, e = (a.castAdd (T.p+T.p*(T.m*3))).natAdd 3 ∧
        label T e = .inr (T.p,a.val,1)) ∨
      (∃ r : Fin T.p, e = ((r.castAdd (T.p*(T.m*3))).natAdd T.m).natAdd 3 ∧
        label T e = .inr (r.val,T.m,0)) ∨
      (∃ c : Arc T.p T.m, e = (((FlowScalar.arcId T.p T.m c).natAdd T.p).natAdd T.m).natAdd 3 ∧
        label T e = .inr (c.1.val,c.2.1.val,c.2.2)) := by
    refine Fin.addCases (fun i ↦ Or.inl ⟨i,rfl,by simp [label]⟩) ?_ e
    refine Fin.addCases (fun a ↦ Or.inr (Or.inl ⟨a,rfl,by simp [label]⟩)) ?_
    refine Fin.addCases (fun r ↦ Or.inr (Or.inr (Or.inl ⟨r,rfl,by simp [label]⟩))) ?_
    intro j
    obtain ⟨c,rfl⟩ := (FlowScalar.arcId T.p T.m).surjective j
    exact Or.inr (Or.inr (Or.inr ⟨c,rfl,by simp [label]⟩))
  intro e b h
  rcases dec e with ⟨i,rfl,a⟩|⟨i,rfl,a⟩|⟨i,rfl,a⟩|⟨⟨i,j,k⟩,rfl,a⟩ <;>
    rcases dec b with ⟨l,rfl,d⟩|⟨l,rfl,d⟩|⟨l,rfl,d⟩|⟨⟨l,m,n⟩,rfl,d⟩ <;>
    rw [a,d] at h <;> simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq] at h <;>
    first | omega | grind

private theorem unique (p : Pt) (i j : Tag) (a : meet T i p) (b : meet T j p) : i = j := by
  have ord {i j : Fin 3} (h : i ≤ j) : port T j ≤ port T i := by
    apply sub_le_sub_left
    norm_cast
    fin_cases i <;> fin_cases j <;> simp [lead] at h ⊢
  rcases i with i|⟨r,c,k⟩ <;> rcases j with j|⟨s,d,l⟩
  · rcases le_total i j with t|t
    · exact congrArg Sum.inl (fan_eq a b t (ord t)).1
    exact congrArg Sum.inl (fan_eq b a t (ord t)).1.symm
  · exact (Cross.not_fan b _ _ a).elim
  · exact (Cross.not_fan a _ _ b).elim
  obtain ⟨rfl,rfl,rfl⟩ := cross_only a b
  rfl

private theorem avoids (i : Tag) (u) : ¬ meet T i (sites T u) := by
  intro h
  rcases i with i|⟨r,a,j⟩ <;> induction u using Fin.addCases <;>
    simp only [sites,Fin.append_left,Fin.append_right,coord,meet] at h
  · exact (term _).1 (Fan.inside h)
  · exact noFan h
  · exact (term _).1 (Cross.inside h)
  exact cross_avoids _ _ h

private theorem cross_seg (r a : ℕ) (j : Fin 3) :
    pos r a ≠ pos (r + along j 1 1) (a + along j 0 1) ∧
    Stroke (pos r a) (pos (r + along j 1 1) (a + along j 0 1)) (Cross r a j) := by
  refine ⟨fun h ↦ ?_,cross r a j⟩
  fin_cases j <;> simp [along] at h <;>
    have := grid_eq (by positivity) (by positivity) (by positivity) (by positivity) h <;> linarith

private theorem segments (e : Fin (tensionNet T).m) :
    let x := sites T ((tensionNet T).D.tail e)
    let y := sites T ((tensionNet T).D.head e)
    x ≠ y ∧ Stroke x y (meet T (label T e)) := by
  dsimp only
  refine Fin.addCases ?_ ?_ e
  · intro i
    have bound := (lengths T).2
    unfold Table.totalSlots at bound
    have le : lead T i ≤ T.p + T.m := by fin_cases i <;> simp [lead] <;> omega
    simp only [label,Fin.append_left,Function.comp_apply,meet,boundary]
    rw [sites_read _ _ _ (by omega) (by omega)]
    have hi : sites T (i.castAdd (corners T)) = atTerm i := by simp [sites]
    rw [hi]
    have eq : port T i = ↑(T.p - lead T i) - (↑(lead T i - T.p) : ℝ) := by
      unfold port
      rcases le_total (lead T i) T.p with h|h
      · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h]; simp
      rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,Nat.cast_zero]
      ring
    rw [eq]
    exact ⟨term_ne i (inside ..),fan _ _ _ (by
      rcases le_total (lead T i) T.p with h|h
      · exact Or.inr (by simp [Nat.sub_eq_zero_of_le h])
      exact Or.inl (by simp [Nat.sub_eq_zero_of_le h]))⟩
  refine Fin.addCases ?_ ?_
  · intro a
    simp only [label,Fin.append_right,Fin.append_left,meet]
    rw [sites_read _ _ _ le_rfl a.isLt.le,sites_read _ _ _ le_rfl a.isLt]
    simpa [along] using cross_seg T.p a.val 1
  refine Fin.addCases ?_ ?_
  · intro r
    simp only [label,Fin.append_right,Fin.append_left,meet]
    rw [sites_read _ _ _ r.isLt.le le_rfl,sites_read _ _ _ r.isLt le_rfl]
    simpa [along] using cross_seg r.val T.m 0
  intro j
  obtain ⟨⟨r,a,k⟩,rfl⟩ := (FlowScalar.arcId T.p T.m).surjective j
  simp only [label,Fin.append_right,Function.comp_apply,Equiv.symm_apply_apply,meet]
  obtain ⟨ne,h⟩ := cross_seg r.val a.val k
  have rev := And.intro (Ne.symm ne) h.reverse
  fin_cases k <;> simp [mesh,Planar.arcCorners,
    sites_read T r.val a.val r.isLt.le a.isLt.le,
    sites_read T (r.val+1) a.val r.isLt a.isLt.le,
    sites_read T r.val (a.val+1) r.isLt.le a.isLt,
    sites_read T (r.val+1) (a.val+1) r.isLt a.isLt,along] at rev ⊢ <;> exact rev

private theorem tension : (tensionNet T).OuterPlanarTerminals := by
  refine draw _ (sites T) (fun e ↦ meet T (label T e)) (sites_inj T) ?_ ?_
    (fun e ↦ (segments T e).1) (fun e ↦ (segments T e).2) ?_ (fun _ ↦ avoids T _)
    (fun _ _ _ a b ↦ label_inj T (unique T _ _ _ a b))
  · intro i
    change sites T (i.castAdd (corners T)) = _
    simp [sites]
  · intro u
    refine Fin.addCases ?_ ?_ u
    · intro i
      simpa only [sites,Fin.append_left] using (term i).2
    intro j
    simp only [sites,Fin.append_right,coord]
    exact (unit (inside ..)).le
  intro e p h
  apply unit
  generalize label T e = l at h
  rcases l with i|⟨r,a,k⟩
  · exact Fan.inside h
  exact Cross.inside h

/-- The five open legs, two side midpoints and the two cell vertices can be distinguished by
the boundary axes, the two diagonals and the split points of the cell. -/
private def zone (x y : ℝ) : ℕ :=
  if y = 0 then 5 else if x = 0 then 6 else
  if x+y < 1 then (if y < x then 0 else 1)
  else if 1 < x+y then (if y < x then 4 else 3)
  else if x = 2/3 then 7 else if x = 1/3 then 8 else 2

private def Mark (r a k : ℕ) (z : Pt) :=
  ∃ x y : ℝ, 0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1 ∧ zone x y = k ∧ z = pos (r+x) (a+y)

private theorem marked {r a s b k l z} (h : Mark r a k z) (g : Mark s b l z) :
    r = s ∧ a = b ∧ k = l := by
  obtain ⟨x,y,u,v,w,t,rfl,rfl⟩ := h
  obtain ⟨m,n,u',v',w',t',rfl,e⟩ := g
  obtain ⟨p,q⟩ := grid_eq (by positivity) (by positivity) (by positivity) (by positivity) e
  obtain ⟨eq,rfl⟩ := parts u v u' v' p
  obtain ⟨ee,rfl⟩ := parts w t w' t' q
  exact ⟨eq,ee,rfl⟩

private theorem Mark.inside {r a k p} (h : Mark r a k p) : Open p := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
  exact Disk.inside ..

private theorem Mark.not_fan {r a k p} (h : Mark r a k p) (i d) : ¬ Fan i d p := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
  exact noFan

private def X (r a : ℕ) := pos (r + 2/3) (a + 1/3)

private def Z (r a : ℕ) := pos (r + 1/3) (a + 2/3)

private def west (r a : ℕ) := pos (r + 1/2) a

private def south (r a : ℕ) := pos r (a + 1/2)

private theorem markX (r a : ℕ) : Mark r a 7 (X r a) :=
  ⟨2/3,1/3,by norm_num [zone,X]⟩

private theorem markZ (r a : ℕ) : Mark r a 8 (Z r a) :=
  ⟨1/3,2/3,by norm_num [zone,Z]⟩

private theorem markW (r a : ℕ) : Mark r a 5 (west r a) :=
  ⟨1/2,0,by norm_num [zone,west]⟩

private theorem markS (r a : ℕ) : Mark r a 6 (south r a) :=
  ⟨0,1/2,by norm_num [zone,south]⟩

private theorem leg (r a k : ℕ) (u v : ℝ → ℝ) (cu : Continuous u) (cv : Continuous v)
    (hu : ∀ t, 0 < t → t < 1 →
      0 ≤ u t ∧ u t < 1 ∧ 0 ≤ v t ∧ v t < 1 ∧ zone (u t) (v t) = k)
    (inj : Function.Injective u) :
    Stroke (pos (r+u 0) (a+v 0)) (pos (r+u 1) (a+v 1)) (Mark r a k) := by
  refine segment (fun t ↦ pos (r+u t) (a+v t)) (grid_cont (by fun_prop) (by fun_prop))
    rfl rfl ?_ ?_
  · intro t ht s hs e
    obtain ⟨x,_,y,_⟩ := hu t ht.1 ht.2
    obtain ⟨m,_,n,_⟩ := hu s hs.1 hs.2
    exact inj (add_left_cancel (grid_eq (by positivity) (by positivity)
      (by positivity) (by positivity) e).1)
  intro t ht ht'
  obtain ⟨x,y,m,n,e⟩ := hu t ht ht'
  exact ⟨_,_,x,y,m,n,e,rfl⟩

private theorem legW (r a) : Stroke (west r a) (X r a) (Mark r a 0) := by
  have h := leg r a 0 (fun t ↦ 1/2+t/6) (fun t ↦ t/3) (by fun_prop) (by fun_prop)
    (by intro t l u; unfold zone; split_ifs <;> norm_num <;> repeat' first | constructor! | linarith)
    (by intro s t e; linarith)
  norm_num [west,X] at h ⊢
  exact h

private theorem legS (r a) : Stroke (south r a) (Z r a) (Mark r a 1) := by
  have h := leg r a 1 (fun t ↦ t/3) (fun t ↦ 1/2+t/6) (by fun_prop) (by fun_prop)
    (by intro t l u; unfold zone; split_ifs <;> norm_num <;> repeat' first | constructor! | linarith)
    (by intro s t e; linarith)
  norm_num [south,Z] at h ⊢
  exact h

private theorem legD (r a) : Stroke (X r a) (Z r a) (Mark r a 2) := by
  have h := leg r a 2 (fun t ↦ 2/3-t/3) (fun t ↦ 1/3+t/3) (by fun_prop) (by fun_prop)
    (by intro t l u; unfold zone; split_ifs <;> norm_num <;> repeat' first | constructor! | linarith)
    (by intro s t e; linarith)
  norm_num [X,Z] at h ⊢
  exact h

private theorem legE (r a) : Stroke (west r (a+1)) (Z r a) (Mark r a 3) := by
  have h := leg r a 3 (fun t ↦ 1/2-t/6) (fun t ↦ 1-t/3) (by fun_prop) (by fun_prop)
    (by intro t l u; unfold zone; split_ifs <;> norm_num <;> repeat' first | constructor! | linarith)
    (by intro s t e; linarith)
  norm_num [west,Z] at h ⊢
  exact h

private theorem legN (r a) : Stroke (south (r+1) a) (X r a) (Mark r a 4) := by
  have h := leg r a 4 (fun t ↦ 1-t/3) (fun t ↦ 1/2-t/6) (by fun_prop) (by fun_prop)
    (by intro t l u; unfold zone; split_ifs <;> norm_num <;> repeat' first | constructor! | linarith)
    (by intro s t e; linarith)
  norm_num [south,X] at h ⊢
  exact h

private abbrev Name := ℕ × ℕ × Fin 3

private def owner (r a : ℕ) : ℕ → Name
  | 0 => (r,a,0)
  | 1 => (r,a,1)
  | 2 => (r,a,2)
  | 3 => (r,a+1,0)
  | 4 => (r+1,a,1)
  | 5 => (r,a,0)
  | _ => (r,a,1)

private def slot (k : ℕ) : Name :=
  if k < T.p then (T.p-1-k,0,0) else (0,k-T.p,1)

private def Reach (e : Name) (p : Pt) :=
  (∃ r a k, Mark r a k p ∧ k < 7 ∧ owner r a k = e) ∨
    ∃ k : ℕ, Fan ((layout T).block k) (T.p - (k : ℝ) - 1/2) p ∧ slot T k = e

private theorem Reach.inside {e p} (h : Reach T e p) : Open p := by
  rcases h with ⟨_,_,_,h,_⟩|⟨_,h,_⟩
  · exact h.inside
  exact h.inside

private theorem uniqueReach {e f p} (h : Reach T e p) (g : Reach T f p) : e = f := by
  have aux (r a : ℕ) (u : r ≤ a)
      (h : Fan ((layout T).block r) (T.p - (r : ℝ) - 1/2) p)
      (g : Fan ((layout T).block a) (T.p - (a : ℝ) - 1/2) p) : r = a := by
    have le : (r : ℝ) ≤ a := by exact_mod_cast u
    have v := (fan_eq h g ((layout T).block_mono u) (by linarith)).2
    have : (r : ℝ) = a := by linarith
    exact_mod_cast this
  rcases h with ⟨r,a,k,h,_,rfl⟩|⟨k,h,rfl⟩ <;> rcases g with ⟨s,b,j,g,_,rfl⟩|⟨j,g,rfl⟩
  · obtain ⟨rfl,rfl,rfl⟩ := marked h g
    rfl
  · exact (h.not_fan _ _ g).elim
  · exact (g.not_fan _ _ h).elim
  rcases le_total k j with le|le
  · rw [aux k j le h g]
  rw [aux j k le g h]

private theorem Reach.avoid {r a k p} (h : Mark r a k p) (hk : 7 ≤ k) (e) :
    ¬ Reach T e p := by
  rintro (⟨_,_,_,g,lo,_⟩|⟨_,g,_⟩)
  · have := (marked h g).2.2
    omega
  exact h.not_fan _ _ g

private def place (b : Bool) (r a : ℕ) := if b then Z r a else X r a

private def vertex (j : Fin (layout T).n) :=
  let c := (FlowScalar.cellId T.p T.m).symm j
  place c.2.2 c.1.val c.2.1.val

private def chart := Fin.append atTerm (vertex T)

private theorem place_mark (b : Bool) (r a : ℕ) :
    Mark r a (if b then 8 else 7) (place b r a) := by
  cases b
  · exact markX r a
  exact markZ r a

private theorem chart_inj : Function.Injective (chart T) := by
  refine attach _ ?_ (fun _ ↦ (place_mark ..).inside)
  intro i j e
  obtain ⟨⟨r,a,b⟩,rfl⟩ := (FlowScalar.cellId T.p T.m).surjective i
  obtain ⟨⟨s,c,d⟩,rfl⟩ := (FlowScalar.cellId T.p T.m).surjective j
  simp only [vertex,Equiv.symm_apply_apply] at e
  have h := place_mark b r.val a.val
  rw [e] at h
  obtain ⟨u,v,t⟩ := marked h (place_mark d s.val c.val)
  have q : b = d := by cases b <;> cases d <;> simp_all
  rw [Fin.ext u,Fin.ext v,q]

private theorem chart_term (i) : chart T (Fin.castAdd (layout T).n i) = atTerm i :=
  Fin.append_left ..

private theorem chart_cell (b) (r : Fin T.p) (a : Fin T.m) :
    chart T ((layout T).addr (.inr (b,r.val,a.val))) = place b r a := by
  erw [(layout T).addr_at b r a]
  simp only [chart,layout,fourPointIdentity_aux_layout]
  erw [Fin.append_right]
  exact congrArg (fun c : Fin T.p × Fin T.m × Bool ↦ place c.2.2 c.1.val c.2.1.val)
    ((FlowScalar.cellId T.p T.m).symm_apply_apply (r,a,b))

private theorem skip {r a k s b l p} (h : Mark r a k p) (ne : k ≠ l) : ¬ Mark s b l p :=
  fun g ↦ ne (marked h g).2.2

private theorem westArc (r : Fin T.p) (a : Fin T.m) :
    Stroke (chart T ((layout T).addr (FlowScalar.west T.p r a)))
      (X r a) (Reach T (r.val,a.val,0)) := by
  by_cases ha : a.val = 0
  · simp only [FlowScalar.west,ha,ite_true,FlowScalar.Layout.addr,chart_term]
    let k := T.p-1-r.val
    have slot_id : slot T k = (r.val,0,0) := by
      simp [slot,k,show T.p-1-r.val < T.p by omega,show T.p-1-(T.p-1-r.val) = r.val by omega]
    have eq : (T.p : ℝ) - k - 1/2 = (r.val : ℝ) + 1/2 - 0 := by
      have t : (k : ℝ) + 1 + r.val = T.p := by exact_mod_cast (show k+1+r.val = T.p by unfold k; omega)
      linarith
    have f : Stroke (atTerm ((layout T).block k)) (west r 0)
        (Fan ((layout T).block k) ((T.p : ℝ)-k-1/2)) := by
      rw [eq]
      simpa only [west,Nat.cast_zero] using fan ((layout T).block k) (r.val+1/2) 0 (Or.inr rfl)
    exact f.join (legW r 0) noFan (skip (markW r 0) (by decide))
      (fun _ u v ↦ v.not_fan _ _ u)
      (fun _ h ↦ Or.inr ⟨k,h,slot_id⟩)
      (Or.inl ⟨_,_,_,markW r 0,by decide,rfl⟩)
      (fun _ h ↦ Or.inl ⟨_,_,_,h,by decide,rfl⟩)
  let b : Fin T.m := ⟨a.val-1,by omega⟩
  have he : b.val+1 = a.val := by unfold b; simp; omega
  rw [FlowScalar.west,ite_eq_right ha]
  change Stroke (chart T ((layout T).addr (.inr (true,r.val,b.val)))) _ _
  rw [chart_cell,← he]
  exact (legE r b).reverse.join (legW r (b.val+1))
    (skip (markW r _) (by decide)) (skip (markW r _) (by decide))
    (fun _ h ↦ skip h (by decide))
    (fun _ h ↦ Or.inl ⟨_,_,_,h,by decide,rfl⟩)
    (Or.inl ⟨_,_,_,markW r (b.val+1),by decide,rfl⟩)
    (fun _ h ↦ Or.inl ⟨_,_,_,h,by decide,rfl⟩)

private theorem southArc (r : Fin T.p) (a : Fin T.m) :
    Stroke (chart T ((layout T).addr (FlowScalar.south r a T.p)))
      (Z r a) (Reach T (r.val,a.val,1)) := by
  by_cases hr : r.val = 0
  · simp only [FlowScalar.south,hr,ite_true,FlowScalar.Layout.addr,chart_term]
    let k := T.p+a.val
    have slot_id : slot T k = (0,a.val,1) := by simp [slot,k]
    have f : Stroke (atTerm ((layout T).block k)) (south 0 a)
        (Fan ((layout T).block k) ((T.p : ℝ)-k-1/2)) := by
      rw [show (T.p : ℝ)-k-1/2 = 0-(a.val+1/2 : ℝ) by simp [k]; ring]
      simpa only [south,Nat.cast_zero] using fan ((layout T).block k) 0 (a.val+1/2) (Or.inl rfl)
    exact f.join (legS 0 a) noFan (skip (markS 0 a) (by decide))
      (fun _ u v ↦ v.not_fan _ _ u)
      (fun _ h ↦ Or.inr ⟨k,h,slot_id⟩)
      (Or.inl ⟨_,_,_,markS 0 a,by decide,rfl⟩)
      (fun _ h ↦ Or.inl ⟨_,_,_,h,by decide,rfl⟩)
  let b : Fin T.p := ⟨r.val-1,by omega⟩
  have he : b.val+1 = r.val := by unfold b; simp; omega
  rw [FlowScalar.south,ite_eq_right hr]
  change Stroke (chart T ((layout T).addr (.inr (false,b.val,a.val)))) _ _
  rw [chart_cell,← he]
  exact (legN b a).reverse.join (legS (b.val+1) a)
    (skip (markS _ a) (by decide)) (skip (markS _ a) (by decide))
    (fun _ h ↦ skip h (by decide))
    (fun _ h ↦ Or.inl ⟨_,_,_,h,by decide,rfl⟩)
    (Or.inl ⟨_,_,_,markS (b.val+1) a,by decide,rfl⟩)
    (fun _ h ↦ Or.inl ⟨_,_,_,h,by decide,rfl⟩)

private def addr (e : Arc T.p T.m) : Name := (e.1.val,e.2.1.val,e.2.2)

private theorem route (e : Arc T.p T.m) :
    Stroke (chart T ((layout T).addr (FlowScalar.tail e)))
      (chart T ((layout T).addr (FlowScalar.head e))) (Reach T (addr T e)) := by
  rcases e with ⟨r,a,j⟩
  fin_cases j <;> simp [FlowScalar.tail,FlowScalar.head,chart_cell]
  · exact westArc T r a
  · exact (southArc T r a).reverse
  exact (legD r a).mono fun _ h ↦ Or.inl ⟨_,_,_,h,by decide,rfl⟩

private def side (i : Fin 3) (t : ℝ) : Pt := ![(1-t,t),(-t,1-t),(2*t-1,0)] i

private def Rim (i : Fin 3) (p : Pt) := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = side i t

private theorem rim (i) : Stroke (atTerm i) (atTerm (i+1)) (Rim i) := by
  refine segment (side i) ?_ ?_ ?_ ?_ (fun t a b ↦ ⟨t,a,b,rfl⟩)
  · change Continuous (fun t ↦ side i t)
    fin_cases i <;> unfold side <;> simp <;> constructor <;> fun_prop
  · fin_cases i <;> norm_num [side,atTerm]
  · fin_cases i <;> norm_num [side,atTerm,Fin.reduceAdd]
  intro t _ u _ h
  fin_cases i <;> simp [side] at h <;> linarith

private theorem rim_props {i p} (h : Rim i p) :
    ¬ Open p ∧ p.1^2+p.2^2 < 1 := by
  obtain ⟨t,a,b,rfl⟩ := h
  have mid : |2*t-1| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  fin_cases i <;> norm_num [side,Open,abs_of_pos (sub_pos.mpr b),abs_of_pos a] <;> nlinarith

private theorem rim_avoids {i j} : ¬ Rim i (atTerm j) := by
  rintro ⟨t,h,u,e⟩
  fin_cases i <;> fin_cases j <;> norm_num [side,atTerm] at e <;> linarith

private theorem rim_only {i j p} (h : Rim i p) (g : Rim j p) : i = j := by
  obtain ⟨t,a,b,rfl⟩ := h
  obtain ⟨u,c,d,e⟩ := g
  fin_cases i <;> fin_cases j <;> simp [side] at e ⊢ <;> linarith

private def zoneAt : Fin (flowNet T).m → Pt → Prop :=
  Fin.append Rim (fun j : Fin (layout T).mArcs ↦
    Reach T (addr T ((FlowScalar.arcId T.p T.m).symm j)))

private theorem routes (e : Fin (flowNet T).m) :
    let x := chart T ((flowNet T).D.tail e)
    let y := chart T ((flowNet T).D.head e)
    x ≠ y ∧ Stroke x y (zoneAt T e) := by
  dsimp only
  refine Fin.addCases ?_ ?_ e
  · intro i
    simp only [zoneAt,Fin.append_left]
    erw [Fin.append_left, Fin.append_left]
    rw [chart_term,chart_term]
    exact ⟨term_inj.ne (by fin_cases i <;> decide),rim i⟩
  intro j
  simp only [zoneAt,Fin.append_right]
  erw [Fin.append_right, Fin.append_right]
  exact ⟨(chart_inj T).ne ((layout T).loopless j),route T _⟩

private theorem distinct {e b p} (h : zoneAt T e p) (g : zoneAt T b p) : e = b := by
  induction e using Fin.addCases <;> induction b using Fin.addCases <;>
    simp only [zoneAt,Fin.append_left,Fin.append_right] at h g
  · exact congrArg _ (rim_only h g)
  · exact ((rim_props h).1 (Reach.inside T g)).elim
  · exact ((rim_props g).1 (Reach.inside T h)).elim
  have a := uniqueReach T h g
  unfold addr at a
  obtain ⟨x,both⟩ := Prod.mk.inj a
  obtain ⟨y,z⟩ := Prod.mk.inj both
  exact congrArg (Fin.natAdd 3) ((FlowScalar.arcId T.p T.m).symm.injective
    (Prod.ext (Fin.ext x) (Prod.ext (Fin.ext y) z)))

private theorem avoids_vertex (e : Fin (flowNet T).m) (u : Fin (flowNet T).n) :
    ¬ zoneAt T e (chart T u) := by
  intro h
  induction e using Fin.addCases <;> induction u using Fin.addCases <;>
    simp only [zoneAt,chart,Fin.append_left,Fin.append_right] at h
  · exact rim_avoids h
  · exact (rim_props h).1 ((place_mark ..).inside)
  · exact (term _).1 (Reach.inside T h)
  exact Reach.avoid T (place_mark ..) (by split <;> decide) _ h

private theorem flow : (flowNet T).OuterPlanarTerminals := by
  refine draw _ (chart T) (zoneAt T) (chart_inj T) (chart_term T) ?_
    (fun e ↦ (routes T e).1) (fun e ↦ (routes T e).2) ?_ (avoids_vertex T)
    (fun _ _ _ ↦ distinct T)
  · intro u
    refine Fin.addCases ?_ ?_ u
    · intro i
      rw [chart_term]
      exact (term i).2
    intro j
    simp only [chart,Fin.append_right,vertex]
    exact (unit (place_mark ..).inside).le
  intro e p h
  induction e using Fin.addCases <;> simp only [zoneAt,Fin.append_left,Fin.append_right] at h
  · exact (rim_props h).2
  exact unit (Reach.inside T h)

end Disk
end planarThreeTerminalNetworks_aux_grid
open planarThreeTerminalNetworks_aux_grid in
/-- Theorem 12.5 (Planar three-terminal networks). Construct the lexicographic
base point, its cost, and bounded planar flow and tension networks realizing
all shifted costs. Removing the three fixed arcs gives the binary flow network
for displacements. The number of operations is polynomial in |Ω|. -/
theorem planarThreeTerminalNetworks :
    ∃ (program : Program) (d e : ℕ), ∀ (ρ : ℕ) (Ω : Finset Triple) (order : Fin Ω.card ≃ ↥Ω)
      (f : Triple → WithTop ℤ), 1 ≤ ρ → Ω.Nonempty →
      (∃ l u, (↑Ω : Set Triple) = traceBox l u ∧ ∀ i, u i - l i ≤ 2 * (ρ : ℤ)) →
      -- Here the root inequalities are required only when all four values are finite.
      (∀ ξ, f ξ ≠ ⊤ ↔ ξ ∈ Ω) → RootInequalities f ↑Ω true →
      StrongRun program d e Ω.card (networkInput ρ Ω order f) fun out ↦
        ∃ ξ₀ f₀ N M, Represents ρ Ω f ξ₀ f₀ N M ∧
          out = .pair (.pair (.integerVector ξ₀) (.rat f₀)) (.pair N.output M.output) := by
  obtain ⟨p,d,e,run⟩ := planarThreeTerminalNetworks_aux_grid.compute
  refine ⟨p,d,e,?_⟩
  intro ρ Ω order f pos ne box finite roots
  obtain ⟨T,rfl,rfl,rfl⟩ := tight pos ne box finite roots
  obtain ⟨c,out,exec,calls,time,bits,rfl⟩ := run T order
  exact ⟨c,_,exec,calls,time,bits,_,_,_,_,
    planarThreeTerminalNetworks_aux_grid.valid T
      (planarThreeTerminalNetworks_aux_grid.Disk.flow T)
      (planarThreeTerminalNetworks_aux_grid.Disk.tension T),rfl⟩

end GroupOptimization.DeltaModularIP
end
