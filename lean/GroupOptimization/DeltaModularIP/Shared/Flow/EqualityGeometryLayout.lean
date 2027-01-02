import GroupOptimization.DeltaModularIP.Shared.Flow.Lengths
import GroupOptimization.DeltaModularIP.Shared.Terrain.PanelSites
import GroupOptimization.EP.QuotientWallBridge
import GroupOptimization.Wall.Quotient

/-! # Balanced proper subcollections lose at least one attainable mark -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Trail

open Finset Matrix
open scoped Classical

open GainGraphs

variable {V I G : Type} {f : I → Dart V} {γ : I → G} {S T : Finset I}
  {x y : State V}

variable [AddCommGroup G] {D : I → V → ℤ}

def marks (D : I → V → ℤ) (γ : I → G) (S : Finset I) : Finset G :=
  (S.powerset.filter fun U ↦ (∑ i ∈ U, D i) = 0).image fun U ↦ ∑ i ∈ U, γ i

theorem marks_pos (D : I → V → ℤ) (γ : I → G) (S : Finset I) :
    0 < (marks D γ S).card := by
  apply card_pos.mpr
  exact ⟨_,mem_image_of_mem _ (show ∅ ∈ S.powerset.filter (fun U ↦ (∑ i ∈ U, D i) = 0)
    by simp)⟩

theorem Thin.hereditary (h : Thin D γ S) (sub : T ⊆ S) : Thin D γ T :=
  fun U hu ↦ h U (hu.trans sub)

theorem Thin.strict (h : Thin D γ S) (fl : ∑ i ∈ S, D i = 0) (sub : T ⊂ S) :
    (marks D γ T).card < (marks D γ S).card := by
  refine card_lt_card ⟨image_mono _ (filter_subset_filter _ (powerset_mono.mpr sub.1)),?_⟩
  intro bad
  have mem : (∑ i ∈ S, γ i) ∈ marks D γ S :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fl⟩)
  obtain ⟨U,hu,eq⟩ := mem_image.mp (bad mem)
  obtain ⟨a,b⟩ := mem_filter.mp hu
  have ut := mem_powerset.mp a
  have us := ut.trans sub.1
  have he := h (S \ U) sdiff_subset (by rw [sum_sdiff_eq_sub us,fl,b,sub_self])
    (by rw [sum_sdiff_eq_sub us,eq,sub_self])
  exact sub.2 ((sdiff_eq_empty_iff_subset.mp he).trans ut)

theorem Thin.few_zero [Fintype G] (h : Thin D γ S) (zero : ∀ i ∈ S, D i = 0) :
    S.card < Fintype.card G := by
  suffices ∀ T ⊆ S, T.card < (marks D γ T).card from
    (this S (Subset.refl _)).trans_le (card_le_univ _)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ ↦ marks_pos _ _ _
  | @insert j T hj ih =>
    intro sub
    have lt := (h.hereditary sub).strict (sum_eq_zero fun i hi ↦ zero i (sub hi))
      (ssubset_insert hj)
    have sm := ih (subset_trans (subset_insert _ _) sub)
    rw [card_insert_of_notMem hj]
    omega

end GroupOptimization.DeltaModularIP.Shared.Flow.Trail

end

/-! # Partitioning a thin circulation into short lists of lifted cycles -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Trail

open Finset Matrix
open scoped Classical

open GainGraphs

variable {V I G : Type} {f : I → Dart V} {γ : I → G} {S T : Finset I}
  {x y : State V}

theorem cycleBound :
    ∀ {V I G : Type} [AddCommGroup G] [Fintype G]
      (f : I → Dart V) (γ : I → G) (S : Finset I),
      Thin (Values f) γ S → (∑ i ∈ S, Values f i) = 0 →
      ∃ L : List (SimpleCycle (gainLift f γ)), L.length < Fintype.card G ∧
        ∀ w : I → ℤ, ((L.flatMap fun C ↦ C.arcs).map fun e ↦ w e.1).sum = ∑ i ∈ S, w i := by
  intro V I G _ _ f γ S h fl
  suffices ∃ L : List (SimpleCycle (gainLift f γ)),
      L.length < (marks (Values f) γ S).card ∧
      ∀ w : I → ℤ, ((L.flatMap fun C ↦ C.arcs).map fun e ↦ w e.1).sum = ∑ i ∈ S, w i by
    obtain ⟨L,lt,e⟩ := this
    exact ⟨L,lt.trans_le (card_le_univ _),e⟩
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨[],marks_pos _ _ _,fun _ ↦ by simp⟩
    obtain ⟨C,nd,sub,zero⟩ := simplePart f γ S ne fl
    let T := (C.arcs.map Prod.fst).toFinset
    have smaller : S \ T ⊂ S := by
      refine ⟨sdiff_subset,fun bad ↦ ?_⟩
      obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil C.arcs C.nonempty
      have hT : j.1 ∈ T := List.mem_toFinset.mpr (List.mem_map_of_mem hj)
      exact (mem_sdiff.mp (bad (sub hT))).2 hT
    have eq : ∑ i ∈ S \ T, Values f i = 0 := by
      rw [sum_sdiff_eq_sub sub,fl,zero,sub_zero]
    obtain ⟨L,le,w⟩ := ih _ smaller (h.hereditary sdiff_subset) eq
    refine ⟨C::L,?_,fun p ↦ ?_⟩
    · have := h.strict fl smaller
      rw [List.length_cons]
      omega
    rw [List.flatMap_cons,List.map_append,List.sum_append,w,sum_sdiff_eq_sub sub,
      List.sum_toFinset _ nd,List.map_map]
    simp [Function.comp_def]

end GroupOptimization.DeltaModularIP.Shared.Flow.Trail

end

/-! # Regrouping a selected family of steps by menu -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

theorem total_portions {α : Type} [AddCommMonoid α] {s : ℕ} (p : I → Fin s) (f : I → α)
    (S : Finset I) : ∑ i, portion p f S i = ∑ l ∈ S, f l := by
  unfold portion
  rw [sum_comm]
  simp

theorem portion_sigma {α : Type} [AddCommMonoid α] {s : ℕ} {d : Fin s → ℕ}
    (f : (Σ i, Fin (d i)) → α) (S : Finset (Σ i, Fin (d i))) (i : Fin s) :
    portion Sigma.fst f S i = ∑ j ∈ univ.filter (fun j ↦ (⟨i,j⟩ : Σ k, Fin (d k)) ∈ S),
      f ⟨i,j⟩ := by
  let u : Fin (d i) → Σ k, Fin (d k) := fun l ↦ ⟨i,l⟩
  let A := univ.filter fun j ↦ u j ∈ S
  have eq : S.filter (fun j ↦ j.1 = i) = A.image u := by
    ext ⟨k,j⟩
    constructor
    · intro h
      obtain ⟨h,e⟩ := mem_filter.mp h
      change k = i at e
      subst k
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    intro h
    obtain ⟨j,a,eq⟩ := mem_image.mp h
    rw [← eq]
    exact mem_filter.mpr ⟨(mem_filter.mp a).2,rfl⟩
  unfold portion
  rw [← sum_filter,eq,sum_image]
  intro j _ k _ eq
  exact Sigma.mk.inj_iff.mp eq |>.2 |> eq_of_heq

theorem Series.Reaches.marked (h : D.Reaches S z) :
    mark J.T z - mark J.T J.x = ∑ l ∈ S, D.gain l := by
  rw [← total_portions D.slot D.gain S,← net_eq]
  exact sum_congr rfl fun i _ ↦ h.2.1 i

theorem Series.Reaches.balance (h : D.Reaches S z) : J.effect z = ∑ l ∈ S, D.delta l := by
  rw [← total_portions D.slot D.delta S]
  apply sum_congr rfl
  intro i _
  rw [contrib,h.1,portion,portion,emit_sum]
  apply sum_congr rfl
  intro l _
  by_cases e : D.slot l = i <;> simp [e,Series.delta,emit_zero]

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Simultaneous sublist witnesses for the global change -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

theorem steps (h : J.Ready r) (y : J.Word) :
    ∃ (I : Type) (D : J.Series I) (U : Finset I),
      D.Offered ∧ D.Conformal y ∧ D.Reaches U y ∧
      cost J.T y - cost J.T J.x = ∑ l ∈ U, D.pay l := by
  choose d v a p info using fun i ↦ h.valid.exchange i (J.x i) (y i)
  let D : J.Series (Σ i, Fin (d i)) :=
    ⟨Sigma.fst,fun l ↦ v l.1 l.2,fun l ↦ a l.1 l.2,fun l ↦ p l.1 l.2⟩
  have all_cost : cost J.T y - cost J.T J.x = ∑ l, D.pay l := by
    rw [Fintype.sum_sigma,cost,cost,← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ (info i).2.2.1.symm
  refine ⟨_,D,univ,?_,fun l ↦ (info l.1).2.2.2.1 l.2,⟨?_,?_,all_cost.le⟩,all_cost⟩
  · intro S
    let U (i) := univ.filter (fun j ↦ (⟨i,j⟩ : Σ k, Fin (d k)) ∈ S)
    choose w res using fun i ↦ (info i).2.2.2.2 (U i)
    choose z key using fun i ↦ (res i).1
    refine ⟨z,fun i ↦ ?_,?_,?_⟩
    · change J.move i (z i) = portion Sigma.fst D.step S i
      rw [portion_sigma,move,(key i).1,add_sub_cancel_left]
    · intro i
      change (J.T i).h (z i) - (J.T i).h (J.x i) = portion Sigma.fst D.gain S i
      rw [portion_sigma,(key i).2.1,add_sub_cancel_left]
    rw [← total_portions D.slot D.pay S,cost,cost,← sum_sub_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    change _ ≤ portion Sigma.fst D.pay S i
    rw [portion_sigma,(key i).2.2]
    exact sub_le_iff_le_add'.mpr (res i).2
  · intro i
    change J.move i (y i) = portion Sigma.fst D.step univ i
    rw [portion_sigma]
    simp only [mem_univ,filter_true]
    exact (info i).1.symm
  intro i
  change J.shift i (y i) = portion Sigma.fst D.gain univ i
  rw [portion_sigma]
  simp only [mem_univ,filter_true]
  exact (info i).2.1.symm

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # A minimal marked sublist still attains the original optimum -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

theorem best_sublist (h : J.Ready r) (hy : J.optimal y)
    (o : D.Offered) (all : D.Reaches T y)
    (eq : cost J.T y - cost J.T J.x = ∑ i ∈ T, D.pay i)
    (sub : S ⊆ T) (fl : ∑ i ∈ S, D.delta i = 0)
    (label : ∑ i ∈ S, D.gain i = J.a - mark J.T J.x) (p : D.Reaches S z) :
    cost J.T z - cost J.T J.x = (∑ l ∈ S, D.pay l) ∧ J.optimal z := by
  have bz : J.feasible z := by
    have eb := p.balance.trans fl
    rw [effect_eq] at eb
    exact ⟨sub_eq_zero.mp eb,sub_left_inj.mp (p.marked.trans label)⟩
  obtain ⟨u,k⟩ := o (T \ S)
  have bu : J.effect u = 0 := by
    rw [k.balance,sum_sdiff_eq_sub sub,← all.balance,effect_eq,hy.1.1,fl,sub_zero,sub_self]
  rw [effect_eq] at bu
  have nonneg := h.quoted.best u (sub_eq_zero.mp bu)
  have b := k.2.2
  rw [sum_sdiff_eq_sub sub,← eq] at b
  have lo := hy.2 z bz
  have hi := p.2.2
  exact ⟨by omega,bz,fun w hw ↦ (show cost J.T z ≤ cost J.T y by omega).trans (hy.2 w hw)⟩

theorem thinSeries :
    ∀ {G : Type} [AddCommGroup G] {J : Instance G} {r : ℕ}, J.Ready r →
      ∀ y, J.optimal y → ∃ (I : Type) (D : J.Series I) (S : Finset I) (z : J.Word), D.Tight S z := by
  intro G _ J r h y hy
  obtain ⟨I,D,T,o,conf,all,eq⟩ := steps h y
  let good (S : Finset I) := (∑ i ∈ S, D.delta i) = 0 ∧
    (∑ i ∈ S, D.gain i) = J.a - mark J.T J.x
  have mem : T ∈ T.powerset.filter good := by
    have fl := all.balance
    rw [effect_eq,hy.1.1,sub_self] at fl
    exact mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fl.symm,
      all.marked.symm.trans (congrArg (· - mark J.T J.x) hy.1.2)⟩
  obtain ⟨S,ok,least⟩ := (T.powerset.filter good).exists_min_image Finset.card ⟨T,mem⟩
  obtain ⟨sub,f,a⟩ := mem_filter.mp ok
  have incl := mem_powerset.mp sub
  obtain ⟨z,p⟩ := o S
  obtain ⟨e,b⟩ := best_sublist h hy o all eq incl f a p
  refine ⟨I,D,S,z,o,⟨y,conf⟩,p,e,?_,b⟩
  intro U hu fl label
  have sm := least (S \ U) (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans incl),
    by rw [sum_sdiff_eq_sub hu,f,fl,sub_self],by rw [sum_sdiff_eq_sub hu,label,sub_zero,a]⟩)
  by_contra bad
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr bad
  exact sm.not_gt (card_lt_card ⟨sdiff_subset,fun le ↦ (mem_sdiff.mp (le (hu hi))).2 hi⟩)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Reading a single step as an actual table entry -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

theorem root_of_unit {v : Triple} (h : v ∈ UnitTransferOrZero) (ne : v ≠ 0) :
    ∃ a b, a ≠ b ∧ v = rootKey a b := by
  have eq : v 0 + v 1 + v 2 = 0 := h.1
  have ha := abs_le.mp (h.2 0)
  have hb := abs_le.mp (h.2 1)
  have hc := abs_le.mp (h.2 2)
  have nz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! z
    exact ne (by ext i; fin_cases i <;> simp [z])
  have ex : (v 0 = 1 ∧ v 1 = -1) ∨ (v 0 = 1 ∧ v 2 = -1) ∨
      (v 1 = 1 ∧ v 0 = -1) ∨ (v 1 = 1 ∧ v 2 = -1) ∨
      (v 2 = 1 ∧ v 0 = -1) ∨ (v 2 = 1 ∧ v 1 = -1) := by omega
  rcases ex with p|p|p|p|p|p
  · refine ⟨0,1,by decide,?_⟩; ext i; fin_cases i <;> simp [rootKey] <;> omega
  · refine ⟨0,2,by decide,?_⟩; ext i; fin_cases i <;> simp [rootKey] <;> omega
  · refine ⟨1,0,by decide,?_⟩; ext i; fin_cases i <;> simp [rootKey] <;> omega
  · refine ⟨1,2,by decide,?_⟩; ext i; fin_cases i <;> simp [rootKey] <;> omega
  · refine ⟨2,0,by decide,?_⟩; ext i; fin_cases i <;> simp [rootKey] <;> omega
  · refine ⟨2,1,by decide,?_⟩; ext i; fin_cases i <;> simp [rootKey] <;> omega

theorem Series.Offered.single (h : J.Ready r) (o : D.Offered) (l : I) :
    ∃ j, J.move (D.slot l) j = D.step l ∧
      (J.T (D.slot l)).c j - (J.T (D.slot l)).c (J.x (D.slot l)) ≤ D.pay l := by
  obtain ⟨w,k,_,c⟩ := o {l}
  refine ⟨w (D.slot l),by simpa [portion] using k (D.slot l),?_⟩
  simp only [sum_singleton,cost,← sum_sub_distrib] at c
  rw [← add_sum_erase _ _ (mem_univ (D.slot l))] at c
  apply le_trans _ c
  refine le_add_of_nonneg_right (sum_nonneg fun i hi ↦ ?_)
  have z := k i
  simp [portion,Ne.symm (mem_erase.mp hi).1] at z
  exact sub_nonneg.mpr (h.quoted.le i _ (sub_eq_zero.mp z))

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Counting contributing steps and changes at the original key -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

namespace Series

def active (D : J.Series I) (S : Finset I) := S.filter fun l ↦ D.step l ≠ 0

theorem Tight.coordinates (h : D.Tight S z) (i : Fin J.s) (k : Fin 3) :
    |J.move i (z i) k| = ∑ l ∈ S, if D.slot l = i then |D.step l k| else 0 := by
  rw [h.looks.1 i,portion,Finset.sum_apply]
  obtain ⟨u,hu⟩ := h.directions
  let p := fun l ↦ if D.slot l = i then D.step l else 0
  have cf (l : I) : Polyhedra.ConformalTo (p l) (J.move i (u i)) := by
    by_cases e : D.slot l = i
    · subst i
      simpa only [p,ite_true] using (hu l).2
    simp [p,e,Polyhedra.ConformalTo]
  have eq : ∑ l ∈ S, (if D.slot l = i then |D.step l k| else 0) =
      ∑ l ∈ S, |p l k| := by
    apply sum_congr rfl
    intro l _
    by_cases e : D.slot l = i <;> simp [p,e]
  rw [eq]
  change |∑ l ∈ S, p l k| = _
  rcases same_sign cf k with a|a
  · rw [abs_of_nonneg (sum_nonneg fun l _ ↦ a l)]
    exact sum_congr rfl fun l _ ↦ (abs_of_nonneg (a l)).symm
  rw [abs_of_nonpos (sum_nonpos fun l _ ↦ a l),← sum_neg_distrib]
  exact sum_congr rfl fun l _ ↦ (abs_of_nonpos (a l)).symm

theorem Tight.quiet [Fintype G] (h : D.Tight S z) : (J.still z).card < Fintype.card G := by
  let Z := S.filter fun l ↦ D.step l = 0
  have sub : J.still z ⊆ Z.image D.slot := by
    intro i hi
    obtain ⟨ne,zero⟩ := (mem_filter.mp hi).2
    obtain ⟨l,hl,e⟩ : ∃ l ∈ S, D.slot l = i := by
      by_contra! no
      have tag := h.looks.2.1 i
      rw [portion,sum_eq_zero fun j hj ↦ ite_eq_right (no j hj)] at tag
      exact ne ((J.T i).distinct (Prod.ext (sub_eq_zero.mp zero) (sub_eq_zero.mp tag)))
    refine mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,?_⟩,e⟩
    funext k
    have eq := h.coordinates i k
    rw [zero,Pi.zero_apply,abs_zero] at eq
    have le := single_le_sum (f := fun j ↦ if D.slot j = i then |D.step j k| else 0)
      (fun j _ ↦ by split; exact abs_nonneg _; exact le_rfl) hl
    rw [← eq,ite_eq_left e] at le
    exact abs_eq_zero.mp (le.antisymm (abs_nonneg _))
  refine lt_of_le_of_lt ((card_le_card sub).trans card_image_le) ?_
  refine (h.minimal.hereditary (filter_subset _ _)).few_zero ?_
  exact fun j hj ↦ by simp [delta,(mem_filter.mp hj).2,emit_zero]

end Series

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Pricing each active occurrence by its corresponding root move -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

namespace Series

def toll (D : J.Series I) (l : I) :=
  J.q.scale * D.pay l - J.q.price ⬝ᵥ D.delta l

structure Index (D : J.Series I) (S : Finset I) (R : J.Roots E) where
  ref : ↥(D.active S) → E
  slot : ∀ l, R.table (ref l) = D.slot l
  step : ∀ l, rootKey (R.plus (ref l)) (R.minus (ref l)) = D.step l
  price : ∀ l, R.w (ref l) - 2 * J.q.loss (R.table (ref l)) ≤ D.toll l

theorem Tight.lookup (h : D.Tight S z) (ok : J.Ready r) (full : R.Full) :
    Nonempty (Index D S R) := by
  obtain ⟨w,hw⟩ := h.directions
  have one (l : ↥(D.active S)) : ∃ u, R.table u = D.slot l ∧
      rootKey (R.plus u) (R.minus u) = D.step l ∧
      R.w u - 2 * J.q.loss (R.table u) ≤ D.toll l := by
    obtain ⟨j,k,le⟩ := h.offered.single ok l
    obtain ⟨a,b,ne,q⟩ := root_of_unit (hw l).1 (mem_filter.mp l.property).2
    obtain ⟨u,same,v,ea,eb⟩ := full _ _ a b ne (k.trans q)
    refine ⟨u,same,by rw [ea,eb,q],?_⟩
    have weak (i : Fin J.s) (t : Fin (J.T i).size) (e : i = D.slot l) (v : t.val = j.val) :
        J.weight i t - 2 * J.q.loss i ≤ D.toll l := by
      subst i
      obtain rfl := Fin.ext v
      simp only [weight,toll,delta,contrib,k,add_sub_cancel_right]
      exact sub_le_sub (mul_le_mul_of_nonneg_left le ok.quoted.pos.le) le_rfl
    exact weak _ _ same v
  choose m hm using one
  exact ⟨m,fun l ↦ (hm l).1,fun l ↦ (hm l).2.1,fun l ↦ (hm l).2.2⟩

variable (p : Index D S R)

omit [AddCommGroup G] in
theorem Index.val (p : Index D S R) (l : ↥(D.active S)) :
    (R.dart (p.ref l)).val = D.delta l := by
  change Values R.dart (p.ref l) = _
  rw [← R.contrib_eq,contrib,R.key,p.step,p.slot]
  rfl

end Series

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Keeping the cycle tails while replacing repeated moves by a common index -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

variable {V : Type} {f : E → Dart V} {a : E → G} {b : I → G} {p : I → E}

def mapArc (p : I → E) (e : I × Bool) : E × Bool := (p e.1,e.2)

omit [AddCommGroup G] in
theorem mapped {L : List (I × Bool)} {u v : State V}
    (h : Follows (gainLift (f ∘ p) b) u L v) :
    Follows (gainLift f a) u (L.map (mapArc p)) v := by
  induction L generalizing u with
  | nil => exact h
  | cons e L ih =>
    obtain ⟨t,g⟩ := h
    exact ⟨t,ih g⟩

def mappedCycle (f : E → Dart V) (a : E → G) (p : I → E)
    (C : SimpleCycle (gainLift (f ∘ p) b)) : SimpleCycle (gainLift f a) where
  start := C.start
  finish := C.finish
  arcs := C.arcs.map (mapArc p)
  follows := mapped C.follows
  closed := C.closed
  nonempty := by simp [C.nonempty]
  nodupVerts := by rw [List.map_map]; exact C.nodupVerts

omit [AddCommGroup G] in
theorem mapped_sum (f : E → Dart V) (a : E → G) (p : I → E)
    (L : List (SimpleCycle (gainLift (f ∘ p) b))) (w : E → ℤ) :
    (((L.map (mappedCycle f a p)).flatMap fun C ↦ C.arcs).map fun e ↦ w e.1).sum =
    ((L.flatMap fun C ↦ C.arcs).map fun e ↦ w (p e.1)).sum := by
  induction L with
  | nil => rfl
  | cons C L ih =>
    simp only [List.map_cons,List.flatMap_cons,List.map_append,List.sum_append,ih]
    congr 1
    simp [mappedCycle,List.map_map,Function.comp_def,mapArc]

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # Lifting only the nonzero steps in a minimal solution -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

namespace Series

omit [AddCommGroup G] in
theorem active_eq {α : Type} [AddCommMonoid α] (f : I → α)
    (zero : ∀ i, D.step i = 0 → f i = 0) :
    ∑ i ∈ D.active S, f i = ∑ i ∈ S, f i := by
  refine sum_subset (filter_subset _ _) fun i hi hn ↦ zero _ ?_
  exact Classical.byContradiction fun h ↦ hn (mem_filter.mpr ⟨hi,h⟩)

theorem Tight.zero (h : D.Tight S z) : ∑ l ∈ S, D.delta l = 0 := by
  rw [← h.looks.balance,effect_eq,h.best.1.1,sub_self]

variable (p : Index D S R)

theorem Tight.projects (h : D.Tight S z) (p : Index D S R) [Fintype G] :
    ∃ L : List (SimpleCycle R.graph), L.length < Fintype.card G ∧
      ∀ w : E → ℤ, ((L.flatMap fun C ↦ C.arcs).map fun e ↦ w e.1).sum =
        ∑ l ∈ (D.active S).attach, w (p.ref l) := by
  let f := R.dart ∘ p.ref
  let g : ↥(D.active S) → G := fun l ↦ D.gain l
  have eq (l) : Values f l = D.delta l.val := p.val l
  have fl : ∑ l ∈ (D.active S).attach, Values f l = 0 := by
    simp_rw [eq]
    rw [sum_attach,active_eq (D := D) D.delta (fun i hi ↦ by simp [delta,hi,emit_zero])]
    exact h.zero
  have sm : Trail.Thin (Values f) g (D.active S).attach := by
    intro T _ flow gain
    have sub : T.image Subtype.val ⊆ S := by
      intro i hi
      obtain ⟨l,_,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp l.property).1
    refine image_eq_empty.mp (h.minimal (T.image Subtype.val) sub ?_ ?_)
    · rw [sum_image Subtype.val_injective.injOn]
      simp_rw [eq] at flow
      exact flow
    rw [sum_image Subtype.val_injective.injOn]
    exact gain
  obtain ⟨L,le,w⟩ := Trail.cycleBound f g _ sm fl
  refine ⟨L.map (mappedCycle R.dart R.gain p.ref),?_,fun z ↦ ?_⟩
  · exact lt_of_eq_of_lt (List.length_map _) le
  exact (mapped_sum R.dart R.gain p.ref L z).trans (w (z ∘ p.ref))

end Series

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

/-! # A bounded collection of cycles covering an optimal change -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

namespace Series

theorem Tight.active_cost (h : D.Tight S z) (ok : J.Ready r) :
    ∑ l ∈ D.active S, D.toll l ≤ J.excess z := by
  have free : ∀ l ∈ S, l ∉ D.active S → 0 ≤ D.toll l := by
    intro l hl off
    have zero : D.step l = 0 :=
      Classical.byContradiction fun ne ↦ off (mem_filter.mpr ⟨hl,ne⟩)
    obtain ⟨j,key,price⟩ := h.offered.single ok l
    have best := ok.quoted.le _ _ (sub_eq_zero.mp (key.trans zero))
    simp only [toll,delta,zero,emit_zero,dotProduct_zero,sub_zero]
    exact mul_nonneg ok.quoted.pos.le ((sub_nonneg.mpr best).trans price)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) free).trans ?_
  unfold toll excess
  rw [sum_sub_distrib,← mul_sum,← dotProduct_sum,h.zero,dotProduct_zero,sub_zero,h.exactCost]

end Series

theorem optimalTrace : OptimalTrace := by
  intro G E _ _ J r R full ok y hy
  obtain ⟨I,D,S,z,h⟩ := thinSeries ok y hy
  obtain ⟨p⟩ := h.lookup ok full
  obtain ⟨L,le,tot⟩ := h.projects p
  refine ⟨z,L,h.best,le,h.quiet,fun i k ↦ ?_,?_⟩
  · let val (e : E) := if R.table e = i then |rootKey (R.plus e) (R.minus e) k| else (0:ℤ)
    have eq := tot val
    rw [h.coordinates]
    refine Eq.trans ?_ eq.symm
    let w := fun l ↦ if D.slot l = i then |D.step l k| else (0:ℤ)
    have hz := Series.active_eq (D := D) (S := S) w (fun l h ↦ by simp [w,h])
    refine (hz.symm.trans (sum_attach _ w).symm).trans (sum_congr rfl fun l _ ↦ ?_)
    simp only [val,p.slot,p.step]
    rfl
  have eq := tot (fun i ↦ R.w i - 2 * J.q.loss (R.table i))
  refine le_trans eq.le ?_
  refine le_trans (sum_le_sum fun l _ ↦ p.price l) ?_
  exact le_trans (sum_attach (D.active S) D.toll).le (h.active_cost ok)

end GroupOptimization.DeltaModularIP.Shared.Flow.Tables.Instance

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

open BrambleWall RootedWall
open private avoid_iff component component_spec scc_mem scc_strong from GroupOptimization.EP.QuotientWallBridge

variable {M : Rack f γ R h l t} {D : Digraph (State V)} {d e : Bool}
    {i : Fin t} {Y : Finset V} {Z : Finset (State V)}

def covers (M : Rack f γ R h l t) (d : Bool) (C : Finset (State V)) : Prop :=
  ∃ Y : Finset V, Y.card ≤ l ∧ ∀ j, j ∉ M.miss Y → M.pole j d ∈ C

def Swarm (M : Rack f γ R h l t) (K : ℕ) : Prop :=
  ∃ D ≤ inside f R, OneSheet D ∧ ∃ d, ∀ Z : Finset (State V), Z.card ≤ K →
    ∃ C, SimpleIsStronglyConnectedSet D C ∧ Disjoint C Z ∧ covers M d C

namespace Rack

def cone (M : Rack f γ R h l t) (i : Fin t) (X : Finset V) (d : Bool) (x : State V) : Prop :=
  ∃ j, j ∉ M.miss X ∧ Connect f (M.around i X) (M.pole j d) x

def graph (M : Rack f γ R h l t) (i : Fin t) (X : Finset V) (d : Bool) : Digraph (State V) :=
  ⟨fun x y ↦ (directed f).Adj x y ∧ M.cone i X d x ∧ M.cone i X d y⟩

theorem cone.mem (p : M.cone i X d x) : x.1 ∈ R := by
  obtain ⟨j,_,p⟩ := p
  exact (mem_sdiff.mp p.last.1).1

theorem graph_le (M : Rack f γ R h l t) (i X d) : M.graph i X d ≤ inside f R :=
  fun _ _ h ↦ ⟨h.2.1.mem,h.2.2.mem,h.1⟩

theorem sheet (fail : ¬ M.Turns i X d) : OneSheet (M.graph i X d) := by
  refine ⟨{x | M.cone i X d x},?_,fun _ _ h ↦ h.2⟩
  rintro x ⟨j,hj,a⟩ ⟨k,hk,b⟩
  have h := b.flip
  rw [mate_twice] at h
  exact fail ⟨_,hj,_,hk,a.trans h⟩

theorem shrink {i : Fin t} (inc : X ⊆ Y) : M.around i Y ⊆ M.around i X :=
  fun _ h ↦ ⟨sdiff_subset_sdiff (Subset.refl _) inc h.1,h.2⟩

theorem cone.link (p : M.cone i X d x) (h : Connect f (M.around i X) x y) :
    M.cone i X d y := by
  obtain ⟨j,hj,path⟩ := p
  exact ⟨j,hj,path.trans h⟩

private theorem walk (inc : X ⊆ Y) (clear : sites Z ⊆ Y) (p : M.cone i X d x)
    (h : Connect f (M.around i Y) x y) : WalkAvoiding (M.graph i X d) x y Z := by
  have free {v : State V} (hv : v.1 ∈ M.around i Y) : v ∉ Z :=
    fun hz ↦ (mem_sdiff.mp hv.1).2 (clear (mem_image_of_mem _ hz))
  apply avoid_iff.mpr
  refine ⟨free h.1,?_⟩
  obtain ⟨start,path⟩ := h
  induction path with
  | refl => exact .refl
  | tail path edge ih =>
    have a : Connect f (M.around i Y) x _ := ⟨start,path⟩
    have inG := p.link (a.mono (shrink inc))
    exact ih.tail ⟨⟨edge.1,inG,p.link ((show Connect f (M.around i Y) x _ from
      ⟨start,path.tail edge⟩).mono (shrink inc))⟩, free a.last,free edge.2⟩

theorem strong [Fintype V] (step : M.Advance i Y d e) (loop : M.Advance i Y e e)
    (sz : Y.card ≤ l) (inc : X ⊆ Y) (clear : sites Z ⊆ Y) :
    ∃ C, SimpleIsStronglyConnectedSet (M.graph i X d) C ∧ Disjoint C Z ∧ covers M e C := by
  obtain ⟨j,hj⟩ := M.clean _ sz
  have path {k r} (hk : k ∉ M.miss Y) (hr : r ∉ M.miss Y) :
      WalkAvoiding (M.graph i X d) (M.pole k e) (M.pole r e) Z :=
    walk inc clear ⟨j,fun h ↦ hj (M.mono inc h),(step _ hj _ hk).mono (shrink inc)⟩ (loop _ hk _ hr)
  have scc := component_spec (D := M.graph i X d) (avoid_iff.mp (path hj hj)).1
  exact ⟨_,scc_strong scc,disjoint_left.mpr fun _ h ↦ (scc_mem scc h).1,
    Y,sz,fun k hk ↦ mem_filter.mpr ⟨mem_univ _,path hj hk,path hk hj⟩⟩

end Rack

theorem swarm [Fintype V] [Fintype I] [Fintype G] {H : AddSubgroup G} {K b : ℕ}
    (M : Rack f γ R h l t) (pack : (lift (Set.range f)).Pack univ p)
    (bound : Fintype.card G ≤ h) (keep : Stays f γ R H l)
    (rich : enough t (b+2*K) (colors h)) (small : 3*(b+2*K) ≤ l)
    (neg : ¬ Goal f γ R H p h b) : Swarm M K := by
  by_contra no
  suffices amplify : ∀ i (X : Finset V), X.card ≤ b → ∀ d, ¬ M.Turns i X d →
      ∃ Y : Finset V, Y.card ≤ b+2*K ∧ ¬ M.Move i Y by
    obtain ⟨B,_,fail⟩ := select (M := M) pack bound keep rich (by omega) small neg
      (fun i X _ ↦ ¬ M.Move i X) amplify
    obtain ⟨j,go⟩ := B.advance keep
    exact fail j go
  intro i X sz d miss
  let D := M.graph i X d
  have one (e : Bool) : ∃ Z : Finset (State V), Z.card ≤ K ∧
      ¬ ∃ C, SimpleIsStronglyConnectedSet D C ∧ Disjoint C Z ∧ covers M e C := by
    by_contra bad
    exact no ⟨D,M.graph_le _ _ _,Rack.sheet miss,e,fun Z h ↦
      by_contradiction fun fail ↦ bad ⟨Z,h,fail⟩⟩
  choose Z size stop using one
  let Y := X ∪ sites (Z true) ∪ sites (Z false)
  have bound : Y.card ≤ b+2*K := by
    refine (card_union_le _ _).trans ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add sz (card_image_le.trans (size true))))
      (card_image_le.trans (size false))).trans ?_)
    omega
  refine ⟨Y,bound,fun move ↦ ?_⟩
  obtain ⟨e,step,loop⟩ := move.loop d
  exact stop e (Rack.strong step loop (by omega)
    (subset_union_left.trans subset_union_left) (by
      cases e
      · exact subset_union_right
      · exact subset_union_right.trans subset_union_left))

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

open RootedWall LinkageWall BrambleWall Packing Critical
open private scc_mem scc_strong from GroupOptimization.EP.QuotientWallBridge

def Cylinder (f : I → Dart V) (R : Finset V) (b q : ℕ) : Prop :=
  ∃ D ≤ inside f R, OneSheet D ∧
    ∃ W : WallSubdivision D q, ∀ X : Finset V, X.card ≤ b →
      ∀ T, Hub f (R \ X) T →
        (univ.filter (fun i ↦ ∃ j, W.branch (outNail (i,j)) ∉ T)).card ≤ 2*X.card

variable {M : Rack f γ R h l t} {C T : Finset (State V)} {D : Digraph (State V)}

theorem doubleClean (hx : X.card ≤ l) {Y : Finset V} (hy : Y.card ≤ l)
    (M : Rack f γ R h l t) : ∃ i, i ∉ M.miss X ∧ i ∉ M.miss Y := by
  by_contra! bad
  have low : univ ⊆ M.miss X ∪ M.miss Y := fun i _ ↦ mem_union.mpr (or_iff_not_imp_left.mpr (bad i))
  have := (card_le_card low).trans ((card_union_le _ _).trans (Nat.add_le_add (M.loss _ hx) (M.loss _ hy)))
  rw [card_univ,Fintype.card_fin] at this
  have := M.many
  omega

variable [Fintype V]

private theorem absorb (hub : Hub f R T) (small : sites C ⊆ R)
    (str : SimpleIsStronglyConnectedSet (directed f) C) (meet : (T ∩ C).Nonempty) : C ⊆ T := by
  let S := T ∪ C ∪ C.image mate
  have sub : sites S ⊆ R := by
    have a := sites_sub.mp hub.sub
    have b := sites_sub.mp small
    have c := sites_sub.mp (show sites (C.image mate) ⊆ R by rwa [sites_reverse])
    exact sites_sub.mpr (union_subset (union_subset a b) c)
  have strong : SimpleIsStronglyConnectedSet (directed f) S := by
    obtain ⟨v,hv⟩ := meet
    exact strong_union (strong_union hub.strong str ⟨v,hv⟩) (mate_strong str)
      ⟨mate v,mem_inter.mpr ⟨mem_union_left _ (hub.stable _ (mem_inter.mp hv).1),
        mem_image_of_mem _ (mem_inter.mp hv).2⟩⟩
  refine (subset_union_right.trans subset_union_left).trans (hub.cover S sub strong ?_)
  intro x hx
  rcases mem_union.mp hx with h|h
  · rcases mem_union.mp h with f|f
    · exact mem_union_left _ (mem_union_left _ (hub.stable _ f))
    exact mem_union_right _ (mem_image_of_mem _ f)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  rw [mate_twice]
  exact mem_union_left _ (mem_union_right _ hv)

private theorem inside_center (le : D ≤ inside f R) (hub : Hub f (R \ X) T)
    (scc : IsSCCAfter D (both X) C) (meet : (T ∩ C).Nonempty) : C ⊆ T := by
  have str := scc_strong scc
  apply absorb hub _ _ meet
  · apply sites_sub.mpr
    intro v hv
    obtain ⟨z,hz⟩ := meet
    obtain ⟨P,rfl,rfl,_⟩ := str.2 z (mem_inter.mp hz).2 v hv
    apply in_both.mpr
    apply mem_sdiff.mpr
    have mem := (mem_sdiff.mp (hub.sub (mem_image_of_mem _ (mem_inter.mp hz).1))).1
    have visit := P.chain.induction (fun x ↦ x.1 ∈ R) P.verts
      (fun _ _ e _ ↦ (le e).2.1) (fun _ ↦ mem)
    exact ⟨visit _ (List.getLast_mem _),fun h ↦ (scc_mem scc hv).1 (in_both.mpr h)⟩
  exact ⟨str.1,fun x hx y hy ↦ by
    obtain ⟨P,a,b,c⟩ := str.2 x hx y hy
    exact ⟨⟨⟨P.verts,P.nonempty,P.chain.imp fun _ _ e ↦ (le e).2.2⟩,P.nodup⟩,a,b,c⟩⟩

omit [Fintype V] in
private theorem nail {q : ℕ} (W : WallSubdivision D q) (i : Fin q) (j : Fin (2*q)) :
    W.branch (outNail (i,j)) ∈ ringVertices W i := by
  let k : Fin (2*q) := ⟨(j.val + 1) % (2*q), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  have e : (CylindricalWall q).Adj (outNail (i,j)) (inNail (i,k)) :=
    Or.inr ⟨Or.inl ⟨rfl,rfl⟩,rfl,rfl⟩
  exact ⟨_,_,e,rfl,rfl,(W.endpoints e).1 ▸ List.head_mem (W.arcPath e).nonempty⟩

theorem root {b q : ℕ} (sz : 2*b+1 < q) :
    ∃ K, ∀ {V I G : Type} [Fintype V] [AddCommGroup G] {f : I → Dart V} {γ : I → G}
      {R : Finset V} {h l t : ℕ} {M : Rack f γ R h l t},
      b ≤ l → Swarm M K → Cylinder f R b q := by
  obtain ⟨a,_,pos,wall⟩ := Elementary.unrooted.{0}
  let s := 2*b+1
  let K := s*Elementary.tower a q
  refine ⟨K,?_⟩
  rintro V I G _ _ f γ R h l t M budget ⟨D,le,sheet,d,get⟩
  let F := univ.filter fun C ↦ SimpleIsStronglyConnectedSet D C ∧ covers M d C
  have br : SimpleIsIntersectingBramble D F := by
    refine ⟨fun _ h ↦ (mem_filter.mp h).2.1,fun S hs T ht ↦ ?_⟩
    obtain ⟨X,hx,x⟩ := (mem_filter.mp hs).2.2
    obtain ⟨Y,hy,y⟩ := (mem_filter.mp ht).2.2
    obtain ⟨i,u,v⟩ := doubleClean hx hy M
    exact ⟨_, mem_inter.mpr ⟨x _ u,y _ v⟩⟩
  have hard : SimpleHittingNumberGe F K := by
    intro Z hits
    by_contra! small
    obtain ⟨C,str,dis,cov⟩ := get Z small.le
    obtain ⟨v,hv⟩ := hits _ (mem_filter.mpr ⟨mem_univ _,str,cov⟩)
    exact disjoint_left.mp dis (mem_inter.mp hv).1 (mem_inter.mp hv).2
  have sk : s ≤ K := Nat.le_mul_of_pos_right _ (pos _)
  obtain ⟨Q,keep⟩ := centers br hard sk
  obtain ⟨W,survive⟩ := localize (q := q) (k := Elementary.tower a q)
    (wall q (by omega)) (by omega) sz br hard keep
  refine ⟨D,le,sheet,W,fun X size T hub ↦ ?_⟩
  have count : (both X).card = 2*X.card := by simp [both,mul_comm]
  have short : (both X).card < s := by dsimp [s]; omega
  obtain ⟨C,str,sep,Y,sy,full⟩ := get (both X) (short.le.trans sk)
  obtain ⟨i,hi,hj⟩ := doubleClean sy (size.trans budget) M
  obtain ⟨scc,sub⟩ := keep _ short
  have inQ := sub C (mem_filter.mpr ⟨mem_univ _,str,Y,sy,full⟩) sep (full i hi)
  have inT := inside_center le hub scc
    ⟨_,mem_inter.mpr ⟨((M.hub X (size.trans budget) T hub i hj).2 d).1,inQ⟩⟩
  by_contra! large
  rw [← count] at large
  obtain ⟨i,hi,ok⟩ := survive _ short _ large
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  exact hj (inT (ok (nail W i j)))

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

open LinkageWall FenceClosure

namespace Wall

variable {q : ℕ} {D : Digraph (State V)} (W : WallSubdivision D q)

def bag (i : Loc q) : Set (State V) := {x |
  (∃ a : WallVert q, a.1 = i.swap ∧ x = W.branch a) ∨
  ∃ a b : WallVert q, b.1 = i.swap ∧ ∃ e : (CylindricalWall q).Adj a b,
    x ∈ (W.arcPath e).verts.tail.dropLast}

theorem unique {i j : Loc q} (hi : x ∈ bag W i) (hj : x ∈ bag W j) : i = j := by
  apply Prod.swap_injective
  rcases hi with ⟨a,h,rfl⟩|⟨a,b,h,e,u⟩ <;>
    rcases hj with ⟨c,k,t⟩|⟨c,d,k,g,v⟩
  · exact h.symm.trans ((congrArg Sigma.fst (W.branch.injective t)).trans k)
  · exact (W.avoidsBranch g a v).elim
  · exact (W.avoidsBranch e c (t ▸ u)).elim
  by_contra ne
  exact W.disjointInteriors e g (fun eq ↦ ne (h.symm.trans
    ((congrArg (fun p : WallVert q × WallVert q ↦ p.2.1) eq).trans k))) u v

theorem route {a b : WallVert q} (e : (CylindricalWall q).Adj a b) {i : Loc q}
    (eq : b.1 = i.swap) : Route D (bag W i) (W.branch a) (W.branch b) := by
  let p := W.arcPath e
  have mem : ∀ v ∈ p.verts.tail, v ∈ bag W i := by
    intro v hv
    have h : p.verts.tail ≠ [] := by
      have := W.positiveLength e
      exact List.ne_nil_of_length_pos (by dsimp [p]; rw [List.length_tail]; omega)
    rw [← List.dropLast_append_getLast h, List.mem_append] at hv
    rcases hv with inside|last
    · exact Or.inr ⟨a,b,eq,e,inside⟩
    refine Or.inl ⟨b,eq,?_⟩
    rw [List.mem_singleton.mp last,List.getLast_tail]
    exact (W.endpoints e).2
  have ch : p.verts.IsChain (fun x y ↦ D.Adj x y ∧ y ∈ bag W i) := by
    apply List.isChain_iff_getElem.mpr
    intro j hj
    refine ⟨p.chain.getElem _ hj,mem _ (List.mem_iff_getElem.mpr ⟨j,?_,?_⟩)⟩
    · rw [List.length_tail]; omega
    simp
  rw [← (W.endpoints e).1,← (W.endpoints e).2]
  exact ch.induction (Route D (bag W i) p.start) _ (fun _ _ e h ↦ h.tail e)
    (fun _ ↦ .refl) _ (List.getLast_mem _)

theorem split (i : Loc q) : Route D (bag W i)
    (W.branch (inNail i.swap)) (W.branch (outNail i.swap)) := by
  by_cases eq : lastHalf i.2 = 0
  · have same : inNail i.swap = outNail i.swap :=
      congrArg (fun z ↦ (⟨i.swap,z⟩ : WallVert q)) (Fin.ext eq.symm)
    rw [same]
  have one : lastHalf i.2 = 1 := by unfold lastHalf at *; split <;> simp_all
  exact route W (a := inNail i.swap) (b := outNail i.swap) (i := i) (Or.inl ⟨rfl,one.symm⟩) rfl

theorem step {i j : Loc q} (e : (Grid q true).Adj i j) : (CylindricalGrid q).Adj i.swap j.swap := by
  rcases e with ⟨h,k⟩|⟨h,_,k⟩|⟨h,j0,_,k⟩
  · exact .inl ⟨h,by dsimp; rw [k,Nat.mod_eq_of_lt j.1.isLt]⟩
  · exact .inr ⟨h,k⟩
  exact .inl ⟨k,by dsimp; rw [h,Nat.mod_self,j0]⟩

theorem sheet {A : Set (State V)} (keep : ∀ ⦃x y⦄, D.Adj x y → x ∈ A ∧ y ∈ A)
    {i} (mem : x ∈ bag W i) : x ∈ A := by
  have inside {a b : WallVert q} (e : (CylindricalWall q).Adj a b) :
      ∀ v ∈ (W.arcPath e).verts, v ∈ A := by
    have large := W.positiveLength e
    exact (W.arcPath e).chain.induction _ _
      (fun _ _ h _ ↦ (keep h).2) (fun _ ↦ by
        rw [← List.getElem_zero]
        exact (keep ((W.arcPath e).chain.getElem 0 large)).1)
  rcases mem with ⟨a,_,rfl⟩|⟨a,b,_,e,v⟩
  · have edge : ∃ b, (CylindricalWall q).Adj a b := by
      by_cases eq : a.2.val = lastHalf a.1.1
      · let k : Fin (2*q) := ⟨(a.1.2.val+1)%(2*q),Nat.mod_lt _ (Nat.zero_lt_of_lt a.1.2.isLt)⟩
        exact ⟨inNail (a.1.1,k),Or.inr ⟨Or.inl ⟨rfl,rfl⟩,congrArg
          (fun u ↦ (⟨a.1,u⟩ : WallVert q)) (Fin.ext eq),rfl⟩⟩
      have le : a.2.val < lastHalf a.1.1+1 := a.2.isLt
      exact ⟨⟨a.1,⟨a.2.val+1,by omega⟩⟩,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨b,e⟩ := edge
    rw [← (W.endpoints e).1]
    exact inside e _ (List.head_mem _)
  exact inside e _ (List.mem_of_mem_tail (List.mem_of_mem_dropLast v))

end Wall

theorem wrappedPicture {s} (p : Cylinder f R l s) : Picture f R l s true := by
  obtain ⟨D,sub,⟨A,free,edges⟩,W,anchor⟩ := p
  let N : InModel D (Grid s true) := {
    bag := Wall.bag W
    root := fun i ↦ W.branch (outNail i.swap)
    mem := fun i ↦ Or.inl ⟨_,rfl,rfl⟩
    unique := Wall.unique W
    route := fun {i j} e ↦ (Wall.route W (a := outNail i.swap) (b := inNail j.swap)
      (Or.inr ⟨Wall.step e,rfl,rfl⟩) (i := j) rfl).trans (Wall.split W j) }
  refine ⟨D,sub,N,fun X sz T hub ↦ (anchor _ sz _ hub).trans
    (Nat.mul_le_mul_right _ (by decide)),?_⟩
  intro i j x hx y hy eq
  exact (mate_cases eq).resolve_right (fun e ↦ free _ (Wall.sheet W edges hy)
    (e ▸ Wall.sheet W edges hx))

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

variable {r c : ℕ} {wrap : Bool}

structure Layout (l t r c : ℕ) where
  n : ℕ
  w : ℕ
  high : ℕ
  top : ℕ
  bot : ℕ
  low : ℕ
  last : ℕ
  many : 400*l < n
  wide : l < w
  width : n+t*w ≤ c
  upper : l < high
  rise : high+l < top
  link : bot = top+(w+w+1)
  fall : bot+l < low
  lower : low+l < last
  rows : last < r

namespace Layout

variable (D : Layout l t r c) (M : Stage f γ R l r c wrap)

def start (i : Fin t) := D.n + i.val*D.w

theorem initial (i : Fin t) : D.n ≤ D.start i := Nat.le_add_right _ _

theorem end_le (i : Fin t) : D.start i + D.w ≤ c := by
  unfold start
  rw [Nat.add_assoc,← Nat.succ_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _).trans D.width

theorem distinct {i j : Fin t} (ne : i ≠ j) {v : ℕ} (a : D.start i ≤ v) (b : v < D.start i+D.w)
    (d : D.start j ≤ v) (e : v < D.start j+D.w) : False := by
  have sep {i j : Fin t} (lt : i < j) : D.start i + D.w ≤ D.start j := by
    unfold start
    rw [Nat.add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  rcases lt_or_gt_of_ne ne with h|h
  · exact b.not_ge ((sep h).trans d)
  exact e.not_ge ((sep h).trans a)

def dirty (X : Finset V) := univ.filter fun i : Fin t ↦
  ∃ v ∈ X, D.start i ≤ M.col v ∧ M.col v < D.start i+D.w

theorem hit (X : Finset V) : (D.dirty M X).card ≤ X.card := by
  by_cases empty : X = ∅
  · simp [dirty,empty]
  have : Nonempty V := by obtain ⟨x,_⟩ := nonempty_iff_ne_empty.mpr empty; exact ⟨x⟩
  choose! v mem lo hi using fun i (h : i ∈ D.dirty M X) ↦ (mem_filter.mp h).2
  refine card_le_card_of_injOn v mem ?_
  intro i a j b eq
  by_contra ne
  exact D.distinct ne (lo i a) (hi i a) (eq.symm ▸ lo j b) (eq.symm ▸ hi j b)

theorem window (i : Fin t) : Window M D.top D.bot (D.start i) D.w where
  height := by have := D.wide;rw [D.link];omega
  rows := by have := D.fall;have := D.lower;have := D.rows;omega
  cols := D.end_le i

theorem n_le : D.n ≤ c := (Nat.le_add_right _ _).trans D.width
theorem room (j : Fin D.n) : j.val < c := j.isLt.trans_le D.n_le
theorem key_room (i : Fin t) (j : Fin D.w) : D.start i + j.val < c :=
  (Nat.add_lt_add_left j.isLt _).trans_le (D.end_le i)

def pole (j : Fin D.n) (d : Bool) :=
  if d then M.root D.low j else mate (M.root D.high j)

def tip (j : Fin D.n) (d : Bool) :=
  if d then M.root D.last j else mate (M.root 0 j)

def mid (j : Fin D.n) := M.root D.top j

def out (i : Fin t) (X : Finset V) := outside R (D.window M i).bulk X

theorem spare {i j : Fin t} (ne : j ≠ i) (clean : i ∉ D.dirty M X) :
    (D.window M i).zone ⊆ D.out M j X := by
  rintro v ⟨a,_,_,b,c⟩
  exact ⟨mem_sdiff.mpr ⟨a,fun hv ↦ clean (mem_filter.mpr ⟨mem_univ _,v,hv,b,c⟩)⟩,
    fun h ↦ D.distinct ne h.1.2.2.2.1 h.1.2.2.2.2 b c⟩

theorem key_clean {i : Fin t} (clean : i ∉ D.dirty M X) (j : Fin D.w) :
    D.start i + j.val ∉ X.image M.col := by
  intro h
  obtain ⟨v,hv,e⟩ := mem_image.mp h
  exact clean (mem_filter.mpr ⟨mem_univ _,v,hv,by omega,by omega⟩)

theorem rail_free {j : Fin D.n} (clean : j ∉ M.loss D.n X) (i : Fin t) :
    {v | v ∈ R ∧ M.col v = j.val} ⊆ D.out M i X := by
  rintro v ⟨a,b⟩
  refine ⟨mem_sdiff.mpr ⟨a,M.entry b (M.loss_col clean)⟩,fun h ↦ ?_⟩
  exact j.isLt.not_ge ((D.initial i).trans (h.1.2.2.2.1.trans b.le))

theorem straight {j : Fin D.n} (clean : j ∉ M.loss D.n X) (i : Fin t)
    {a b : ℕ} (le : a ≤ b) (e : b < r) :
    Trip f γ (D.out M i X) Set.univ (M.root a j) (M.root b j) 0 :=
  M.shaft le e (D.room j) fun _ h _ _ q ↦ D.rail_free M clean i ⟨h,q⟩

theorem wrapped (closed : wrap) {j : Fin D.n} (clean : j ∉ M.loss D.n X) (i : Fin t) (d : Bool) :
    Connect f (D.out M i X) (D.pole M j d) (mate (D.pole M j (!d))) := by
  have := D.fall
  have := D.lower
  have := D.rows
  have := D.link
  have := D.rise
  have route := (M.back closed D.low D.high j (by omega) (by omega) (D.room j)).mono
    (D.rail_free M clean i)
  cases d <;> simp [pole,mate_twice]
  · exact route.flip
  exact route

theorem roots {T} (hub : Hub f (R \ X) T) {j : Fin D.n} (clean : j ∉ M.loss D.n X) :
    D.mid M j ∈ T ∧ ∀ d, D.pole M j d ∈ T ∧ D.tip M j d ∈ T := by
  have := D.fall
  have := D.lower
  have := D.rows
  have := D.link
  have := D.rise
  have mem (i) (h : i < r) := M.loss_hub hub clean h
  refine ⟨mem _ (by omega),fun d ↦ ?_⟩
  cases d
  · exact ⟨hub.stable _ (mem _ (by omega)),hub.stable _ (mem _ (by omega))⟩
  exact ⟨mem _ (by omega),mem _ D.rows⟩

end Layout

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

namespace Window

variable {r c top bot z : ℕ} {wrap : Bool} {M : Stage f γ R l r c wrap}
    (W : Window M top bot z w) {i m : ℕ} {S T : Finset (Fin w)}

def charge (i : ℕ) (S : Finset (Fin w)) := ∑ j ∈ S, atom (W.key i j)

def gap (i m : ℕ) (d : I) := W.allowed d ∧ i < W.date d ∧ W.date d ≤ i+m

theorem still (lo : top ≤ i) (hi : i < bot) (S : Finset (Fin w)) :
    Packet f γ (W.charge i S - W.charge (i+1) S)
      (fun d ↦ W.gap i 1 d ∧ ∃ j ∈ S, W.channel d = z+j.val) := by
  induction S using Finset.induction_on with
  | empty => simp only [charge,sum_empty,sub_zero]; exact Packet.none
  | @insert j S ne ih =>
    have eq : W.charge i (insert j S) - W.charge (i+1) (insert j S) =
        (atom (W.key i j)-atom (W.key (i+1) j)) + (W.charge i S-W.charge (i+1) S) := by
      simp only [charge,sum_insert ne];abel
    rw [eq]
    refine (W.one lo hi j j (fun _ ↦ rfl)).add ih ?_ ?_ ?_
    · rintro d ⟨_,_,l,r⟩ ⟨_,k,hk,e⟩
      have same : k = j := Fin.ext (by omega)
      exact ne (same ▸ hk)
    · rintro d ⟨a,e,l,r⟩
      exact ⟨⟨a,by omega,by omega⟩,j,mem_insert_self ..,by omega⟩
    rintro d ⟨a,k,hk,e⟩
    exact ⟨a,k,mem_insert_of_mem hk,e⟩

theorem jump (lo : top ≤ i) (hi : i+1 < bot) (go : Jump S T) :
    Packet f γ (W.charge i S - W.charge (i+1) T) (W.gap i 1) := by
  cases go with
  | stay S => exact (W.still lo (by omega) S).mono fun _ h ↦ h.1
  | cross S j k clear =>
    have hj : j ∉ S := by intro h; have := clear _ h;omega
    have hk : k ∉ S := by intro h; have := clear _ h;omega
    have eq : W.charge i (insert j S) - W.charge (i+1) (insert k S) =
        (atom (W.key i j)-atom (W.key (i+1) k)) + (W.charge i S-W.charge (i+1) S) := by
      simp only [charge,sum_insert hj,sum_insert hk];abel
    rw [eq]
    refine (W.one lo (by omega) j k (by omega)).add (W.still lo (by omega) S) ?_ ?_ (fun _ h ↦ h.1)
    · rintro d ⟨_,_,l,r⟩ ⟨_,u,hu,e⟩
      have := clear _ hu
      omega
    rintro d ⟨a,e,_⟩
    exact ⟨a,by omega,by omega⟩

theorem paste {U : Finset (Fin w)}
    (p : Packet f γ (W.charge i S - W.charge (i+m) T) (W.gap i m))
    (q : Packet f γ (W.charge (i+m) T - W.charge (i+m+n) U) (W.gap (i+m) n)) :
    Packet f γ (W.charge i S - W.charge (i+(m+n)) U) (W.gap i (m+n)) := by
  rw [← Nat.add_assoc,← sub_add_sub_cancel _ (W.charge (i+m) T)]
  refine p.add q ?_ ?_ ?_
  · rintro d ⟨_,_,h⟩ ⟨_,k,_⟩; omega
  · rintro d ⟨a,e,k⟩;exact ⟨a,e,by omega⟩
  rintro d ⟨a,e,k⟩;exact ⟨a,by omega,by omega⟩

theorem plan (lo : top ≤ i) (hi : i+m < bot) (go : Plan m S T) :
    Packet f γ (W.charge i S - W.charge (i+m) T) (W.gap i m) := by
  induction go generalizing i with
  | empty => rw [Nat.add_zero,sub_self];exact Packet.none
  | single h => exact W.jump lo hi h
  | @seq a b S T U _ _ p q =>
    exact W.paste (p lo (by omega)) (q (by omega) (by omega))

private theorem side (P : Finset (Port w)) (d : Bool) :
    ∃ S : Finset (Fin w), S.card = (P.filter fun j ↦ j.1 = d).card ∧
    ∑ j ∈ P.filter (fun j ↦ j.1 = d), atom (W.port j) =
    if d then W.charge bot S else -W.charge top S := by
  let Q := P.filter fun j ↦ j.1 = d
  have inj : Set.InjOn Prod.snd (↑Q : Set (Port w)) := fun _ h _ k eq ↦
    Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm) eq
  refine ⟨Q.image Prod.snd,card_image_of_injOn inj,?_⟩
  unfold charge
  rw [sum_image inj,sum_image inj]
  cases d
  · rw [ite_eq_right_of_eq_false _ _ (by simp),← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have h := (mem_filter.mp hi).2
    simp only [port,h,Bool.false_eq_true,ite_false]
    generalize W.key top i.2 = x
    obtain ⟨v,b⟩ := x
    funext u
    cases b <;> by_cases h : u = v <;> simp [atom,mate,sgn,h]
  rw [ite_eq_left rfl]
  exact sum_congr rfl fun i hi ↦ by simp only [port,(mem_filter.mp hi).2,ite_eq_left]

theorem protect (height : bot = top + (w+w+1)) (h : ℕ) :
    Protected f γ R W.bulk W.port h := by
  intro P equal _
  obtain ⟨T,ht,ct⟩ := W.side P true
  obtain ⟨S,hs,cs⟩ := W.side P false
  have same : S.card = T.card := by simpa [hs,ht] using equal.symm
  have path := W.plan (i := top) le_rfl (by omega : top+(w+w) < bot) (Plan.link same)
  have last := W.still (i := top+(w+w)) (by omega) (by omega) T
  have net := (W.paste path (last.mono (fun _ q ↦ q.1))).mono (fun _ q ↦ q.1)
  rw [← height] at net
  have eq : (∑ j ∈ P,atom (W.port j)) = W.charge bot T + -W.charge top S := by
    rw [← sum_filter_add_sum_filter_not P (fun i ↦ i.1 = true),ct]
    simp only [Bool.not_eq_true]
    simpa using congrArg (W.charge bot T + ·) cs
  rw [eq, show -(W.charge bot T + -W.charge top S) = W.charge top S - W.charge bot T by abel]
  exact net

end Window

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

namespace Layout

variable {r c : ℕ} {wrap : Bool}
    (D : Layout l t r c) (M : Stage f γ R l r c wrap)

theorem safe (i : Fin t) {v} (h : v ∈ (D.window M i).bulk) :
    D.top < M.row v ∧ M.row v ≤ D.bot := ⟨h.2.1,h.1.2.2.1⟩

theorem above (i : Fin t) (sz : X.card ≤ l) {j k : ℕ}
    (cj : j < c) (ck : k < c) (hj : j ∉ X.image M.col) (hk : k ∉ X.image M.col)
    {a b : ℕ} (space : a+l < b) (small : b ≤ D.top) :
    Trip f γ (D.out M i X) Set.univ (M.root a j) (M.root b k) 0 := by
  have endRow := (D.window M i).rows
  have := D.link
  apply M.transfer sz space (by omega) cj ck hj hk
  · intro bad
    have q := (D.safe M i bad).1
    rw [M.row_root _ _ (by omega) cj] at q;omega
  exact fun v h le ↦ (D.safe M i h).1.not_ge (le.2.trans small)

theorem below (i : Fin t) (sz : X.card ≤ l) {j k : ℕ}
    (cj : j < c) (ck : k < c) (hj : j ∉ X.image M.col) (hk : k ∉ X.image M.col)
    {a b : ℕ} (space : a+l < b) (high : D.bot ≤ a) (endRow : b < r)
    (free : (M.root a j).1 ∉ (D.window M i).bulk) :
    Trip f γ (D.out M i X) Set.univ (M.root a j) (M.root b k) 0 :=
  M.transfer sz space endRow cj ck hj hk free
    fun _ h le ↦ le.1.not_ge ((D.safe M i h).2.trans high)

theorem alive (i : Fin t) {j : Fin D.n} (clean : j ∉ M.loss D.n X) {a} (ha : a < r) :
    (M.root a j).1 ∉ (D.window M i).bulk :=
  (D.rail_free M clean i (show (M.root a j).1 ∈ _ from
    ⟨M.mem _ _ ha (D.room j),M.col_root _ _ ha (D.room j)⟩)).2

theorem low_lt : D.low < r := by have := D.rows;have := D.lower;omega

theorem center (i : Fin t) (sz : X.card ≤ l) {j k : Fin D.n}
    (hj : j ∉ M.loss D.n X) (hk : k ∉ M.loss D.n X) :
    Access f γ (D.out M i X) (D.pole M k) (D.mid M j) 0 := by
  have := D.link
  have first := D.above M i sz (D.room k) (D.room j) (M.loss_col hk) (M.loss_col hj)
    D.rise le_rfl
  have middle := D.straight M hj i (show D.top ≤ D.bot by omega) (D.window M i).rows
  have last := D.below M i sz (D.room j) (D.room k) (M.loss_col hj) (M.loss_col hk)
    D.fall le_rfl D.low_lt (D.alive M i hj (D.window M i).rows)
  constructor
  · simpa [pole,mate_twice,mid] using first
  simpa [pole,mid] using middle.trans last

theorem outer (i : Fin t) (sz : X.card ≤ l) {j k : Fin D.n}
    (hj : j ∉ M.loss D.n X) (hk : k ∉ M.loss D.n X) (d : Bool) :
    Connect f (D.out M i X) (D.pole M j d) (D.tip M k d) ∧
    Connect f (D.out M i X) (mate (D.tip M k (!d))) (D.pole M j d) := by
  have := D.rise
  have := D.link
  have := D.fall
  have front := (D.above M i sz (D.room k) (D.room j) (M.loss_col hk) (M.loss_col hj)
    (show 0+l < D.high by simpa using D.upper) (by omega)).connect
  have middle := (D.straight M hj i (show D.high ≤ D.low by omega) D.low_lt).connect
  have rear := (D.below M i sz (D.room j) (D.room k) (M.loss_col hj) (M.loss_col hk)
    D.lower (by omega) D.rows (D.alive M i hj D.low_lt)).connect
  cases d
  · exact ⟨front.flip,(middle.trans rear).flip⟩
  refine ⟨rear,?_⟩
  simpa [tip,pole,mate_twice] using front.trans middle

theorem exit (i : Fin t) (sz : X.card ≤ l) {k : Fin D.n}
    (hk : k ∉ M.loss D.n X) (d : Bool) :
    ∃ z, Trip f γ (D.out M i X) Set.univ ((D.window M i).port (d,z)) (D.pole M k d) 0 := by
  obtain ⟨z,hz⟩ := fresh M.col X (D.start i) (sz.trans_lt D.wide)
  refine ⟨z,?_⟩
  cases d
  · exact (D.above M i sz (D.room k) (D.key_room i z) (M.loss_col hk) hz D.rise le_rfl).flip
  exact D.below M i sz (D.key_room i z) (D.room k) hz (M.loss_col hk)
    D.fall le_rfl D.low_lt (fun hit ↦ hit.2.2.1 z rfl)

theorem contact (i : Fin t) {v} (hv : v ∈ (D.window M i).bulk) :
    ∃ (x : State V) (a : G), x.1 = v ∧
      ∀ j, j ≠ i → ∀ X : Finset V, X.card ≤ l → i ∉ D.dirty M X → ∀ k, k ∉ M.loss D.n X →
        Access f γ (D.out M j X) (D.pole M k) x a := by
  obtain ⟨_,_,_,s,t,x,a,e,enter,leave⟩ := hv
  refine ⟨x,a,e,fun j ne X sz clean k hk ↦ ?_⟩
  have sub := D.spare M ne clean
  have first := D.above M j sz (D.room k) (D.key_room i s) (M.loss_col hk)
    (D.key_clean M clean s) D.rise le_rfl
  have last := D.below M j sz (D.key_room i t) (D.room k) (D.key_clean M clean t)
    (M.loss_col hk) D.fall le_rfl D.low_lt (sub leave.last).2
  constructor
  · simpa [pole,mate_twice] using first.trans (enter.mono sub le_rfl)
  simpa [pole] using (leave.mono sub le_rfl).trans last

def rack (persist : HubPersistent f R l) (h : ℕ) : Rack f γ R h l t where
  n := D.n
  many := D.many
  w := D.w
  port i := (D.window M i).port
  bulk i := (D.window M i).bulk
  pole := D.pole M
  tip := D.tip M
  mid := D.mid M
  dirty := D.dirty M
  hit := D.hit M
  miss := M.loss D.n
  loss := fun _ sz ↦ M.loss_card persist sz D.n_le
  mono := fun _ _ sub ↦ M.loss_mono sub
  hub := fun _ _ _ hub _ live ↦ D.roots M hub live
  apart := fun _ _ ne ↦ Set.disjoint_left.mpr fun _ a b ↦
    D.distinct ne a.1.2.2.2.1 a.1.2.2.2.2 b.1.2.2.2.1 b.1.2.2.2.2
  link := fun i ↦ (D.window M i).protect D.link h
  center := fun i _ sz _ a _ b ↦ D.center M i sz a b
  outer := fun i _ sz _ a _ b ↦ D.outer M i sz a b
  exit := fun i _ sz _ b ↦ D.exit M i sz b
  contact := fun i _ hit ↦ D.contact M i hit

theorem wrapRack (persist : HubPersistent f R l) (h : ℕ) (closed : wrap) :
    (D.rack M persist h).Wrap :=
  fun i _ _ _ live d ↦ D.wrapped M closed live i d

end Layout

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

private theorem dimensions (l t : ℕ) :
    ∃ r c : ℕ, 0 < r ∧ 0 < c ∧ Nonempty (Layout l t r c) := by
  let n := 400*l+1
  let w := l+1
  let a := l+1
  let b := a+l+1
  let d := b+(w+w+1)
  let e := d+l+1
  let z := e+l+1
  exact ⟨z+1,n+t*w,Nat.zero_lt_succ _,(by dsimp [n]; omega),
    ⟨⟨n,w,a,b,d,e,z,Nat.lt_succ_self _,Nat.lt_succ_self _,le_rfl,Nat.lt_succ_self _,
      Nat.lt_succ_self _,rfl,Nat.lt_succ_self _,Nat.lt_succ_self _,Nat.lt_succ_self _⟩⟩⟩

private theorem rack_size (h l t s₀ : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ s₀ < s ∧
      ∀ {V I G : Type} [Fintype V] [AddCommGroup G] [Fintype G]
        {f : I → Dart V} {γ : I → G} {R : Finset V} {wrap : Bool},
        Fintype.card G ≤ h → HubPersistent f R l → Picture f R l s wrap →
        ∃ M : Rack f γ R h l t, wrap → M.Wrap := by
  obtain ⟨r,c,rr,rc,⟨D⟩⟩ := dimensions l t
  let s := 2 + span h r c + s₀
  have hs : 2 ≤ s := by omega
  refine ⟨s,hs,by omega,?_⟩
  intro V I G _ _ _ f γ R wrap bound persist pic
  obtain ⟨B⟩ := deck γ hs pic
  obtain ⟨M⟩ := stage B bound (show span h r c ≤ s by omega) rr rc
  exact ⟨D.rack M persist h,D.wrapRack M persist h⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open GroupOptimization.DeltaModularIP.Shared.Flow.Equality.Geometry

theorem portGeometry : PortGeometry := by
  intro p h b
  let l₂ := 3*b
  obtain ⟨t₂,r₂⟩ := enough_exists b (colors h)
  obtain ⟨q,_,hq,make₂⟩ := rack_size h l₂ t₂ (2*l₂+1)
  obtain ⟨K,get⟩ := root hq
  let l₁ := 3*(b+2*K)
  obtain ⟨t₁,r₁⟩ := enough_exists (b+2*K) (colors h)
  obtain ⟨s,hs,_,make₁⟩ := rack_size h l₁ t₁ 0
  obtain ⟨d,board⟩ := Flow.hubFence p l₁ s hs
  refine ⟨d+l₁+l₂,?_⟩
  intro V I G _ _ _ _ f γ R H bound pack _ keep
  have reach : Stays f γ R H (d+l₁+l₂) := keep
  have persist {u} (hu : u ≤ d+l₁+l₂) : HubPersistent f R u := by
    intro X sz
    obtain ⟨T,hub,_⟩ := reach X (sz.trans hu)
    exact ⟨T,hub⟩
  change Goal f γ R H p h b
  by_contra neg
  have pic := picture hs (board f R pack (persist (by omega)))
  obtain ⟨M,_⟩ := make₁ (γ := γ) bound (persist (by omega)) pic
  have many := swarm M pack bound (reach.shrink (by omega)) r₁ le_rfl neg
  have wall := get (show l₂ ≤ l₁ by dsimp [l₁,l₂]; omega) many
  obtain ⟨N,wrapped⟩ := make₂ (γ := γ) bound (persist (by omega)) (wrappedPicture wall)
  exact neg (wrapGoal pack bound (reach.shrink (by omega)) r₂ le_rfl (wrapped rfl))

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # A single variation witnesses finitely many nonzero derivatives -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {I V J : Type} {f : I → Dart V} {Y : Finset V} {d e : Var V I}
  {δ : I ⊕ V → Var V I} {s : Fn V I}

theorem Varies.combine (a : Varies f Y d) (b : Varies f Y e) (t : Fn V I) :
    Varies f Y (d + t • e) := by
  constructor
  · intro v
    simp [a.1,b.1]
  intro i hit
  by_contra no
  have m := not_ne_iff.mp (mt (a.2 i) no)
  have n := not_ne_iff.mp (mt (b.2 i) no)
  simp [m,n] at hit

theorem many [Fintype V] (basis : Basis δ) (fixed : ∀ i, δ i s = 0)
    (L : Finset J) (b : J → Fn V I)
    (meet : ∀ i ∈ L, ¬Disjoint (active f δ (b i)) Y) :
    ∃ d, Varies f Y d ∧ d s = 0 ∧ ∀ i ∈ L, d (b i) ≠ 0 := by
  induction L using Finset.induction_on with
  | empty =>
    refine ⟨0,⟨fun _ ↦ rfl,fun i h ↦ ?_⟩,rfl,by simp⟩
    exact (h rfl).elim
  | @insert i L _ ih =>
    obtain ⟨e,varies,zero,live⟩ := ih (fun _ h ↦ meet _ (mem_insert_of_mem h))
    obtain ⟨x,hx,m⟩ := not_disjoint_iff.mp (meet i (mem_insert_self ..))
    obtain ⟨j,touch,nz⟩ := active_mem.mp hx
    let g := δ (.inl j)
    have gvar : Varies f Y g := by
      refine ⟨fun v ↦ by simp [g,basis _],?_⟩
      intro k h
      have eq : j = k := by by_contra ne; simp [g,basis _,ne] at h
      subst k
      unfold touches at touch
      rcases touch with h|h
      · exact Or.inl (h ▸ m)
      exact Or.inr (h ▸ m)
    let bad := (insert i L).image fun k ↦ -(g (b k)) / e (b k)
    obtain ⟨t,safe⟩ := Infinite.exists_notMem_finset bad
    refine ⟨_,gvar.combine varies t,by simp [g,fixed,zero],?_⟩
    intro k hk
    by_cases ne : e (b k) = 0
    · have eq := (mem_insert.mp hk).resolve_right (fun m ↦ live k m ne)
      subst k
      simp [g,ne,nz]
    intro u
    apply safe
    refine mem_image.mpr ⟨k,hk,?_⟩
    simp only [add_apply,smul_apply,smul_eq_mul] at u
    exact (div_eq_iff ne).mpr (neg_eq_of_add_eq_zero_left ((add_comm _ _).trans u))

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # A maximal family of mixed reference pairs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Finset Module
open scoped Classical

theorem mixedBound :
    open Matrix in
    ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w n p : ℕ}
      (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
      (s : Fn V I) (δ : I ⊕ V → Var V I),
      Basis δ → s ≠ 0 → (∀ e, δ e s = 0) → (lift (Set.range f)).Pack univ p →
      let P := plain f τ
      let Q := colored f γ τ j s
      let Z := defect f γ τ j s
      Z.rank ≤ n → ∀ A, Joint (space Z) P A → (∀ x ∈ A, Mixed P Q Z x) →
        A.card ≤ stockBound n p := by
  intro V I G _ _ _ w n p f γ τ j s δ basis ns fixed pack P Q Z low A joint mixed
  choose! a b c rep nz using (show ∀ x ∈ A, ∃ a b c, Representation P Q Z x a b c ∧ b ≠ 0
    from mixed)
  let R := fun x ↦ active f δ (b x)
  let F := fun x ↦ A.filter fun y ↦ ¬Disjoint (R y) (R x)
  have light (x) (m : x ∈ A) : (F x).card ≤ 20*guardCost (n+2+p) p := by
    obtain ⟨X,size,cut⟩ := activeCut f γ τ j s δ basis ns fixed pack low _ _ _ _ (rep x m)
    obtain ⟨d,varies,zero,live⟩ := many basis fixed (F x) b (Y := R x)
      (fun y h ↦ (mem_filter.mp h).2)
    obtain ⟨W,dim,lose⟩ := lostColumns f γ τ j s d X (R x) cut varies zero
    have sub : F x ⊆ A := filter_subset _ _
    have small := (joint.mono sub).loss W
      (fun y h ↦ lose _ _ _ _ (rep y (sub h)) (live y h))
    exact small.trans (dim.trans (Nat.mul_le_mul_left _ size))
  have bad (x) (m : x ∈ A) : Negative f (R x) :=
    activeNegative f γ τ j s δ basis fixed x _ _ _ (rep x m) (nz x m)
  exact sparse_pack pack A R F light bad fun x mx y _ _ no _ ↦
    by_contra fun h ↦ no (mem_filter.mpr ⟨mx,h⟩)

theorem removesMixing :
    open Matrix in
    ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w n p : ℕ}
      (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
      (s : Fn V I) (δ : I ⊕ V → Var V I),
      Basis δ → s ≠ 0 → (∀ e, δ e s = 0) → (lift (Set.range f)).Pack univ p →
      let P := plain f τ
      let Q := colored f γ τ j s
      let Z := defect f γ τ j s
      Z.rank ≤ n →
      ∃ W : Submodule (Fn V I) (Port w → Fn V I), space Z ≤ W ∧
        finrank (Fn V I) W ≤ n + 2*stockBound n p ∧
        ∀ x, Independent W (P.col x) (P.col (mate x)) → ¬Mixed P Q Z x := by
  intro V I G _ _ _ w n p f γ τ j s δ basis ns fixed pack P Q Z low
  let F := univ.filter fun A ↦ Joint (space Z) P A ∧ ∀ x ∈ A, Mixed P Q Z x
  have non : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Joint]⟩⟩
  obtain ⟨A,m,max⟩ := exists_max_image F card non
  obtain ⟨_,joint,mix⟩ := mem_filter.mp m
  have size := mixedBound f γ τ j s δ basis ns fixed pack low A joint mix
  refine ⟨hull (space Z) P A,le_sup_left,?_,?_⟩
  · rw [joint.dim]
    exact Nat.add_le_add low (Nat.mul_le_mul_left _ size)
  intro x h bad
  have fresh : x ∉ A := fun hx ↦ h.left
    (Submodule.mem_sup_right (Submodule.subset_span ⟨x,hx,Or.inl rfl⟩))
  have le := max (insert x A) (mem_filter.mpr ⟨mem_univ _,joint.extend h,
    fun y m ↦ (mem_insert.mp m).elim (fun eq ↦ eq ▸ bad) (mix y)⟩)
  rw [card_insert_of_notMem fresh] at le
  omega

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Recovering the scaling at each terminal -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}
  {f : I → Dart V} {τ : Terminals V w}

private def matching (x : State V) : Fn V I :=
  if x.2 then variableAt (.inr x.1) else -variableAt (.inr x.1)

theorem variableAt_ne {V I : Type} (e : I ⊕ V) : variableAt e ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Pol V I) (Fn V I))).mpr
    (MvPolynomial.X_ne_zero _)

private theorem matching_ne (i : Port w) : matching (I := I) (τ i) ≠ 0 := by
  unfold matching
  split <;> simp [variableAt_ne]

private theorem absent (leaf : Leaves f τ) (z : Port w) (i : I) :
    (f i).tail ≠ hole τ z ∧ mate (f i).head ≠ hole τ z := by
  have no (x y) (adj : (directed f).Adj x y) : x ≠ hole τ z := by
    intro eq
    have t := congrArg Prod.fst eq
    have e := leaf z x y adj t
    exact mate_distinct _ (eq.symm.trans e)
  exact ⟨no _ _ ⟨i,Or.inl ⟨rfl,rfl⟩⟩,no _ _ ⟨i,Or.inr ⟨rfl,rfl⟩⟩⟩

variable [Fintype V] [Fintype I]

private theorem only (leaf : Leaves f τ) (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1)
    (z : Port w) (x : State V) :
    generic f c x (hole τ z) = if x = τ z then matching (τ z) else 0 := by
  rw [generic_eq,adjacency,Matrix.sum_apply,sum_eq_single (.inr (τ z).1)]
  · rw [base]
    obtain ⟨v,b⟩ := x
    unfold hole
    obtain ⟨u,d⟩ := τ z
    cases b <;> cases d <;> simp [leftEnd,rightEnd,matching,alt,mate,variableAt,eq_comm]
    split <;> simp
  · intro e _ ne
    cases e with
    | inl i =>
      have ⟨a,b⟩ := absent leaf z i
      simp [alt,leftEnd,rightEnd,a,b]
    | inr v =>
      have h : v ≠ (τ z).1 := fun eq ↦ ne (congrArg Sum.inr eq)
      have a : (v,true) ≠ hole τ z := fun e ↦ h (congrArg Prod.fst e)
      have b : (v,false) ≠ hole τ z := fun e ↦ h (congrArg Prod.fst e)
      simp [leftEnd,rightEnd,alt,a,b]
  simp

private theorem slot (leaf : Leaves f τ) (sep : Separated τ)
    (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1)
    (i k : Port w) :
    inv f c (hole τ k) (τ i) * matching (τ i) = if k = i then 1 else 0 := by
  have eq := congrArg (fun A ↦ A (hole τ k) (hole τ i))
    (Matrix.nonsing_inv_mul _ (generic_unit f c base))
  have same : hole τ k = hole τ i ↔ k = i :=
    ⟨fun e ↦ by have m := congrArg Prod.fst e; exact sep m,fun e ↦ e ▸ rfl⟩
  simpa [Matrix.mul_apply,only leaf c base,mul_ite,Matrix.one_apply,same,inv] using eq

theorem leaf_scale (leaf : Leaves f τ) (sep : Separated τ)
    (γ : I → G) (j : AddChar G ℂ) (s : Fn V I) (i) :
    (colored f γ τ j s).col (τ i) = scale s i.1 • (plain f τ).col (τ i) := by
  ext k
  apply mul_right_cancel₀ (matching_ne (τ := τ) (I := I) i)
  simp only [colored,plain,expose,Matrix.col_apply,of_apply,Pi.smul_apply,smul_eq_mul,
    mul_assoc,slot leaf sep _ (baseline γ j),slot leaf sep (fun _ ↦ 1) (fun _ ↦ rfl)]
  by_cases e : k = i <;> simp [e,scale]

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # The column ratios are a multiplicative potential off the deletion -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I U K : Type} [Fintype U] [Field K] {P Q : Matrix U (State V) K}
  {Z : Matrix U U K} {x : State V} {s : K}

private theorem unmixed (ns : s ≠ 0)
    (rule : Rule (space Z) s (P.col x) (P.col (mate x)) (Q.col x) (Q.col (mate x)))
    (free : Independent (space Z) (P.col x) (P.col (mate x))) (no : ¬Mixed P Q Z x) :
    ∃ a : K, Q.col x - a • P.col x ∈ space Z := by
  have inc : Q.col x ∈ space Z ⊔ plane K (P.col x) (P.col (mate x)) := by
    rw [wedgePlane _ _ _ _ _ _ ns rule free]
    exact Submodule.mem_sup_right plane_left
  obtain ⟨u,⟨c,rfl⟩,v,hv,eq⟩ := Submodule.mem_sup.mp inc
  obtain ⟨a,b,rfl⟩ := plane_mem.mp hv
  rw [add_comm,mulVecLin_apply] at eq
  have rep : Representation P Q Z x a b c := ⟨free,eq.symm⟩
  have z : b = 0 := by_contra fun e ↦ no ⟨_,_,_,rep,e⟩
  refine ⟨a,c,?_⟩
  simp [eq.symm,z]

theorem transmission :
    ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] {w n p : ℕ}
      (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
      (s : Fn V I) (δ : I ⊕ V → Var V I),
      Basis δ → s ≠ 0 → (∀ e, δ e s = 0) → (lift (Set.range f)).Pack univ p →
      Separated τ → Leaves f τ → (defect f γ τ j s).rank ≤ n →
      ∃ X : Finset V, X.card ≤ guardCost (n + 2*stockBound n p + p) p ∧
        ∃ m, Transmit f γ τ X j s m := by
  intro V I G _ _ _ w n p f γ τ j s δ basis ns fixed pack sep leaf low
  let P := plain f τ
  let Q := colored f γ τ j s
  let Z := defect f γ τ j s
  obtain ⟨W,sub,dim,mix⟩ := removesMixing f γ τ j s δ basis ns fixed pack low
  obtain ⟨X,size,cut⟩ := planeCut f p _ τ W pack dim
  rw [← plain_eq] at cut
  have sk := defect_skew f γ τ j s
  have laws := edgeSwing f γ τ j s δ basis fixed
  have matchLaw (x : State V) :
      Rule (space Z) s (P.col x) (P.col (mate x)) (Q.col x) (Q.col (mate x)) := by
    obtain ⟨v,d⟩ := x
    have h := laws (.inr v)
    simp only [charge,char_zero,one_smul] at h
    cases d
    · exact h.2.rule sk
    exact h.1.rule sk
  have potential (x : State V) (a : LiveAt f τ X x) (b : LiveAt f τ X (mate x)) :
      ∃ r : Fn V I, Q.col x - r • P.col x ∈ space Z := by
    have h := cut.base a b (z := x) rfl
    exact unmixed ns (matchLaw x) (h.mono sub) (mix x h)
  choose! m ratio using potential
  refine ⟨X,size,m,?_,?_,?_⟩
  · intro x a b
    have h := cut.base a b (z := x) rfl
    exact wedgeProduct _ _ _ _ _ _ (matchLaw x) (h.mono sub)
      _ _ (ratio x a b) (ratio _ b (by rw [mate_twice]; exact a))
  · intro i a b
    have u : LiveAt f τ X (mate (f i).tail) :=
      .step b ⟨i,Or.inr ⟨rfl,rfl⟩⟩ (fun h ↦ a.out (by simpa [mate] using h))
    have v : LiveAt f τ X (f i).head :=
      .step a ⟨i,Or.inl ⟨rfl,rfl⟩⟩ (fun h ↦ b.out (by simpa [mate] using h))
    have pair := (cut (.inl i) a b).mono sub
    refine wedgeProduct _ _ _ _ _ _ ((laws (.inl i)).1.rule sk) pair _ _
      (ratio _ a u) ?_
    have mem := (space Z).smul_mem (char V I j (γ i))
      (ratio _ b (by rw [mate_twice]; exact v))
    rw [smul_sub,smul_smul] at mem
    exact mem
  intro i a b
  have free := (cut.base a b (z := τ i) rfl).mono sub
  have e := ratio _ a b
  have eq : Q.col (τ i) = scale s i.1 • P.col (τ i) := leaf_scale leaf sep γ j s i
  rw [eq,← sub_smul] at e
  exact (sub_eq_zero.mp (by_contra (fun nz ↦ free.left (smul_out nz e)))).symm

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Telescoping the multiplicative potential along port walks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open GainGraphs Finset
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ} {f : I → Dart V} {γ : I → G}
  {τ : Terminals V w} {X : Finset V} {j : AddChar G ℂ} {s : Fn V I}
  {m : State V → Fn V I} {x y : State V}

private theorem across (law : Transmit f γ τ X j s m) (ns : s ≠ 0)
    (i : I) (edge : (f i).Goes x y) (a : LiveAt f τ X x)
    (b : LiveAt f τ X (mate y)) (v : LiveAt f τ X y) :
    LiveAt f τ X (mate x) ∧ m y = char V I j (γ i) * m x := by
  have eq := law.1 y v b
  have ne : m (mate y) ≠ 0 := right_ne_zero_of_mul (eq.symm ▸ ns)
  refine ⟨.step b ((shows f).2 ⟨i,edge⟩) (fun h ↦ a.out (by simpa [mate] using h)),?_⟩
  apply mul_right_cancel₀ ne
  rw [eq]
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [mul_assoc,mul_comm,mul_left_comm] using (law.2.1 i a b).symm
  rw [mate_twice] at b ⊢
  simpa only [mul_assoc,mul_comm,mul_left_comm] using (law.2.1 i b a).symm

private theorem through (law : Transmit f γ τ X j s m) (ns : s ≠ 0)
    (L : List (I × Bool)) (h : Follows (gainLift f γ) x L y)
    (ok : ∀ e ∈ L, (gainLift f γ).head e ∉ both X)
    (a : LiveAt f τ X x) (b : LiveAt f τ X (mate y)) :
    LiveAt f τ X y ∧ LiveAt f τ X (mate x) ∧
      m y = char V I j (L.map (gainLift f γ).gain).sum * m x := by
  induction L generalizing x with
  | nil =>
    obtain rfl : x = y := h
    exact ⟨a,b,by simp⟩
  | cons e L ih =>
    obtain ⟨rfl,h⟩ := h
    have v : LiveAt f τ X ((gainLift f γ).head e) :=
      .step a ⟨_,reading f γ e⟩ (ok e List.mem_cons_self)
    obtain ⟨p,q,t⟩ := ih h (fun i hi ↦ ok _ (List.mem_cons_of_mem _ hi)) v
    obtain ⟨r,eq⟩ := across law ns _ (reading f γ e) a q v
    refine ⟨p,r,?_⟩
    rw [t,eq,List.map_cons,List.sum_cons,char_add]
    change _ = char V I j (γ e.1) * _ * _
    ring

private theorem passage (law : Transmit f γ τ X j s m) (ns : s ≠ 0)
    {d e : Bool} {g : G} (h : Passage f γ τ X d e g) :
    scale s e * (char V I j g * scale s d) = s := by
  obtain ⟨u,v,W,start,finish,free,rfl⟩ := h
  have a : LiveAt f τ X W.start :=
    .start (mem_image.mpr ⟨_,mem_univ _,start.symm⟩) (free _ (start_mem_verts _))
  have b : LiveAt f τ X (mate W.finish) :=
    .start (mem_image.mpr ⟨(e,v),mem_univ _,by rw [finish,mate_twice]⟩)
      (fun h ↦ free _ (finish_mem_verts _) (by simpa [mate] using h))
  obtain ⟨p,q,t⟩ := through law ns W.arcs W.follows (fun i hi ↦ free _ (head_mem_verts W hi)) a b
  have eq := law.1 (mate W.finish) b (by rw [mate_twice]; exact p)
  rw [mate_twice,t] at eq
  rw [start] at a q eq
  rw [finish,mate_twice] at b eq
  rw [finish] at p
  rw [law.2.2 _ a q,law.2.2 _ b p] at eq
  exact eq

theorem propagation :
    open Matrix in
    ∀ {V I G : Type} [AddCommGroup G] {w : ℕ}
      (f : I → Dart V) (γ : I → G) (τ : Terminals V w) (j : AddChar G ℂ)
      (X : Finset V) (s : Fn V I) (m : State V → Fn V I),
      s ≠ 0 → Transmit f γ τ X j s m → ∀ g ∈ detected f γ τ X, char V I j g = 1 := by
  intro V I G _ w f γ τ j X s m ns law
  let H : AddSubgroup G := {
    carrier := {g | char V I j g = 1}
    zero_mem' := char_zero V I j
    add_mem' := fun {a b} ha hb ↦ by
      change char V I j (a+b) = 1
      rw [char_add,show char V I j a = 1 from ha,show char V I j b = 1 from hb,mul_one]
    neg_mem' := fun {a} ha ↦ by
      have eq := char_add V I j (-a) a
      rwa [neg_add_cancel,char_zero,show char V I j a = 1 from ha,mul_one,eq_comm] at eq }
  suffices h : detected f γ τ X ≤ H from fun _ m ↦ h m
  rw [detected,AddSubgroup.closure_le]
  rintro g (ab|⟨a,b,aa,bb,rfl⟩)
  · have eq := passage law ns ab
    change char V I j g = 1
    apply mul_right_cancel₀ ns
    simpa [scale] using eq
  have u := passage law ns aa
  have v := passage law ns bb
  simp [scale] at u v
  change char V I j (a+b) = 1
  rw [char_add,v]
  exact mul_left_cancel₀ ns (by rw [u,mul_one])

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Character separation for the exterior with two classes of ports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Matrix Finset GainGraphs Wick
open scoped Classical

theorem portCut : PortCut := by
  intro p h
  let n := 16*h*h
  let b := guardCost (n + 2*stockBound n p + p) p
  refine ⟨b + (2*n+4) + p,?_⟩
  intro V I G _ _ _ _ w f γ τ H size pack sep leaves detect sub a ha
  by_contra missing
  obtain ⟨j,P,⟨g,hg,ne⟩,len,eq⟩ := missingComparison f γ τ H size sub ⟨a,ha,missing⟩
  have big (d : Bool) : 2*n+4 < (principal (response f γ τ 1) d).rank := by
    have := large pack detect d
    omega
  have enough (d : Bool) : 8*h*h < (principal (response f γ τ 1) d).rank := by
    have e : n = 2*(8*h*h) := by unfold n; ring
    have := big d
    omega
  obtain ⟨s,ns,rank⟩ := responseRank (response f γ τ) 1 j P
    (by rwa [AddChar.card_eq]) len eq enough
  obtain ⟨δ,basis⟩ := basis_exists V I
  have fixed := scaleFixed f γ τ j s δ basis ns rank (big false)
  obtain ⟨X,lim,m,law⟩ := transmission f γ τ j s δ basis ns fixed pack sep leaves rank
  have small : X.card ≤ b := lim
  exact ne (propagation f γ τ j X s m ns law g ((detect X (by omega)).2 hg))

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Structural gain equality for signed binary words -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

theorem flowEquality : FlowEquality :=
  Equality.flowFromPorts Equality.portCut Equality.portGeometry

theorem flowWalkEquality :
    open Finset GainGraphs in
    open scoped Classical in
    ∀ p h : ℕ, ∃ d : ℕ, ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
      (f : I → Dart V) (γ : I → G), Fintype.card G ≤ h → (lift (Set.range f)).Pack univ p →
      (∃ a, ∀ S : Finset I, (∑ i ∈ S, Values f i) = 0 → ∑ i ∈ S, γ i ≠ a) →
      ∃ (X : Finset V) (H : AddSubgroup G), X.card ≤ d ∧ H ≠ ⊤ ∧
        ∀ W : Walk (gainLift f γ), W.finish = W.start → W.Avoids (both X) → W.gain ∈ H :=
  walkOfCycles flowEquality

end GroupOptimization.DeltaModularIP.Shared.Flow

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

open Gain.Reading

variable {s t q : ℕ} {A : Matrix (Fin (s*3)) (Fin t) ℤ}
  {P : Fin s → Path t} (ok : ∀ i, Placed (rows A i) (P i))

private theorem old {p : Path t} {i v a} (h : path p i = some (Fin.succ v,a)) :
    p i = some (v,a) := by
  simp [path] at h
  cases e : p i with
  | none => simp [raised,e,Ne.symm (Fin.succ_ne_zero v)] at h
  | some z => rcases z with ⟨w,b⟩; simp [raised,e] at h; rw [h.2.1,h.2.2]

include ok

private theorem agree {B : Finset (Fin t)} {c : Fin t → Bool}
    (hc : ∀ x y : Stable.Clause.Literal (Fin t), x.1 ∈ B → y.1 ∈ B →
      (physical A).ban x y → (c x.1 == x.2) ≠ (c y.1 == y.2))
    {j k l v a w b} (x : P j k = some (v,a)) (y : P j l = some (w,b))
    (hv : v ∈ B) (hw : w ∈ B) : (c v == a) = (c w == b) := by
  by_cases ne : v = w
  · subst w; rw [(ok j).same x y]
  obtain ⟨r,h⟩ := (ok j).physical x y ne
  have d : unit (v,a) + unit (w,!b) = unit (v,a) - unit (w,b) := by
    rw [sub_eq_add_neg]
    congr 1
    ext z
    cases b <;> by_cases e : z = w <;> simp [unit,Stable.Box.act,e]
  have test := hc (v,a) (w,!b) hv hw (by
    refine ⟨ne,?_⟩
    rw [d]
    rcases h with h|h
    · exact ⟨((Shore.ports s).symm (.inl (j,r)),true),h.symm⟩
    exact ⟨((Shore.ports s).symm (.inl (j,r)),false),h.symm⟩)
  change (c v == a) ≠ (c w == !b) at test
  generalize c v = u at test ⊢
  generalize c w = z at test ⊢
  cases u <;> cases z <;> cases a <;> cases b <;> simp at test ⊢

theorem packed (pack : Stable.Clause.Packing (physical A) q) :
    Tables.pack (fun i ↦ path (P i)) (q+1) := by
  intro m B dis bad
  let s := univ.filter fun i ↦ 0 ∉ B i
  let e := s.orderEmbOfFin rfl
  let b := fun i ↦ univ.filter fun v ↦ Fin.succ v ∈ B (e i)
  have low : s.card ≤ q := by
    apply pack b
    · intro i j ne
      exact disjoint_left.mpr fun v x y ↦ disjoint_left.mp (dis (e.injective.ne ne))
        (mem_filter.mp x).2 (mem_filter.mp y).2
    rintro i ⟨c,h⟩
    have hy : 0 ∉ B (e i) := (mem_filter.mp (s.orderEmbOfFin_mem rfl i)).2
    apply bad (e i)
    refine ⟨Fin.cons false c,?_⟩
    intro j k l v a w d x y hv hw
    cases v using Fin.cases with
    | zero => exact (hy hv).elim
    | succ v =>
      cases w using Fin.cases with
      | zero => exact (hy hw).elim
      | succ w =>
        exact agree ok h (old x) (old y) (mem_filter.mpr ⟨mem_univ _,hv⟩)
          (mem_filter.mpr ⟨mem_univ _,hw⟩)
  have high : (univ \ s).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj ↦ Classical.byContradiction fun ne ↦ ?_
    simp [s] at hi hj
    exact disjoint_left.mp (dis ne) hi hj
  have := card_sdiff_add_card_eq_card (subset_univ s)
  simp only [card_univ,Fintype.card_fin] at this
  omega

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

open Gain Terrain.Sorted.Exc

variable {J : Base} {t : ℕ}

abbrev cap (n : ℕ) := n * (3 * (2*n))

abbrev bids (n : ℕ) := Terrain.Sorted.Exc.side (cap n)

structure Model (J : Base) (t : ℕ) where
  A : Fin J.n → Terminals.Path (t+1)
  T : Fin J.n → Menu J.L.G
  d : Fin t → ℤ
  N : Fin J.n → ℕ
  π : ∀ i, Fin (N i) → Fin J.n
  x : ∀ i, Fin (T i).size → Fin (N i) → ℤ

namespace Model

variable (U : Model J t)

def request (j : Fin (bids J.n)) : Fin (t+1) → ℤ :=
  Fin.cons (Terrain.Sorted.Exc.coord (cap J.n) j) U.d

def word (y : Tables.Pick U.T) (j : Fin J.n) : ℤ :=
  ∑ i, ∑ k, if U.π i k = j then U.x i (y i) k else 0

def input : Value :=
  .pair (.integerVector U.d) (.pair (Tables.paths U.A)
    (.pair (.vec J.n (fun i ↦ .vec (U.N i) fun j ↦ .idx (U.π i j).val))
      (.vec J.n fun i ↦ (U.T i).output J.L.e (U.x i))))

def ready : Prop := ∀ i, 0 < (U.T i).size

structure Sound (I : Gain.Box J.n) (c : Fin J.n → ℤ) (q : ℕ) : Prop where
  valid : U.ready → Tables.Valid U.A U.T (q+1)
  cover : ∀ z, J.feasible I z → ∃ (j : Fin (bids J.n)) (y : Tables.Pick U.T),
    Tables.total U.A U.T y = U.request j ∧ Tables.mark U.T y = J.L.r ∧
      Tables.cost U.T y ≤ c ⬝ᵥ z
  realize : (∃ z, J.T *ᵥ z = J.f) → ∀ j y, Tables.total U.A U.T y = U.request j →
    Tables.mark U.T y = J.L.r → J.feasible I (U.word y) ∧ c ⬝ᵥ U.word y = Tables.cost U.T y

theorem demand (b : ∀ i j k, |(U.T i).q j k| ≤ (2:ℤ)*J.n)
    (y : Tables.Pick U.T) (real : ∀ v : Fin t, Tables.total U.A U.T y v.succ = U.d v) :
    ∃ j, Tables.total U.A U.T y = U.request j := by
  let w := Tables.total U.A U.T y
  have small : |w 0| ≤ (cap J.n : ℤ) := by
    unfold w Tables.total Tables.emit
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin J.n, (3:ℤ)*(2*J.n) := by
        refine sum_le_sum fun i _ ↦ (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _ : Fin 3, (2:ℤ)*J.n := by
            refine sum_le_sum fun k _ ↦ ?_
            have e : |Terminals.pin (U.A i k) 0| ≤ 1 := by
              cases U.A i k with
              | none => simp [Terminals.pin]
              | some l =>
                simp [Terminals.pin,Reading.unit,Stable.Box.act]
                split_ifs <;> simp
            rw [abs_mul]
            exact (mul_le_mul (b i _ _) e (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
          _ = _ := by simp
      _ = _ := by simp [cap]
  obtain ⟨a,h⟩ := abs_le.mp small
  refine ⟨⟨(w 0 + cap J.n).toNat,by unfold bids Terrain.Sorted.Exc.side; omega⟩,?_⟩
  funext k
  cases k using Fin.cases with
  | zero =>
    change w 0 = (↑(w 0 + cap J.n).toNat : ℤ) - cap J.n
    omega
  | succ k => exact real k

end Model

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

open Gain

namespace Model

variable {J : Base} {t q : ℕ} {U : Model J t} {I : Gain.Box J.n}
  {c : Fin J.n → ℤ} {out : Value}

def report (U : Model J t) (yes : Prop) (x : Tables.Pick U.T) : Value :=
  if yes ∧ J.T *ᵥ U.word x = J.f then withResult (.integerVector (U.word x)) else noResult

theorem candidate (yes : Prop) (x : Tables.Pick U.T) :
    Panel.Candidate (n := J.n) (U.report yes x) := by
  unfold report
  split
  · exact .inr ⟨_,rfl⟩
  exact .inl rfl

theorem combine (h : U.Sound I c q) {yes : Fin (bids J.n) → Prop}
    {x : Fin (bids J.n) → Tables.Pick U.T}
    (a : ∀ j, Tables.answer U.A U.T (U.request j) J.L.r (yes j) (x j))
    (best : Panel.Best c (fun j ↦ U.report (yes j) (x j)) out) : J.optimal I c out := by
  have win (y) (hy : J.feasible I y) :
      ∃ j z, U.report (yes j) (x j) = withResult (.integerVector z) ∧ c ⬝ᵥ z ≤ c ⬝ᵥ y := by
    obtain ⟨j,w,eq,mark,cost⟩ := h.cover y hy
    obtain ⟨pos,cheap⟩ := (a j).2 w eq mark
    obtain ⟨u,v⟩ := (a j).1 pos
    obtain ⟨valid,price⟩ := h.realize ⟨y,hy.2.1⟩ j _ u v
    exact ⟨j,U.word (x j),ite_eq_left ⟨pos,valid.2.1⟩,price.le.trans (cheap.trans cost)⟩
  rcases best with ⟨he,empty⟩|⟨z,j,he,chosen,low⟩
  · refine .inl ⟨he,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨i,w,hw,_⟩ := win y hy
    cases (empty i).symm.trans hw
  have eq : U.report (yes j) (x j) = withResult (.integerVector z) := chosen.trans he
  unfold report at eq
  split at eq
  · rename_i ok
    have e := eq_of_heq (Value.vec.inj (Value.pair.inj eq).2).2
    have ez : U.word (x j) = z := funext fun l ↦ Int.cast_injective (α := ℚ)
      (Value.rat.inj (congrFun e l))
    obtain ⟨u,v⟩ := (a j).1 ok.1
    refine .inr ⟨z,he,ez ▸ (h.realize ⟨_,ok.2⟩ j _ u v).1,fun y hy ↦ ?_⟩
    obtain ⟨i,w,hw,le⟩ := win y hy
    exact (low i w hw).trans le
  cases eq

end Model

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

variable {Ω : Type} {E : Env Ω} {t : Ω → ℕ} {P : ∀ i, Path (t i)}
  {k l : Ω → Fin 3}

theorem consCode {x : ∀ i, Fin (t i) → ℤ} {z : Ω → ℤ}
    (a : SP E (fun i ↦ .rat (z i))) (b : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (Fin.cons (α := fun _ ↦ ℤ) (z i) (x i))) := by
  refine (b.len.add (Run.one E)).vector fun F h j ↦ ?_
  have part : SP F (fun i ↦ .rat (∑ l : Fin (t i.1), if i.2.val = l.val + 1 then
       (x i.1 l : ℚ) else 0)) := by
    refine (b.len.pull h).sumQ fun D u v ↦ ?_
    exact (((j.pull u).eq (v.add (Run.one D))).ite
      ((b.pull (u.trans h)).entry v) (Run.zeroQ D)).congr fun _ ↦ by simp [apply_ite Value.rat]
  refine ((j.eq (Run.zero F)).ite (a.pull h) part).congr ?_
  rintro ⟨i,r⟩
  cases r using Fin.cases with
  | zero => simp
  | succ k => simp [← Fin.ext_iff]

theorem sameCode (a : SP E (fun i ↦ .integerMatrix (pathMatrix (P i))))
    (u : SP E (fun i ↦ .idx (k i).val)) (v : SP E (fun i ↦ .idx (l i).val)) :
    SP E (fun i ↦ .bit (decide (P i (k i) = P i (l i)))) := by
  have x := a.get (i := k) u
  have y := a.get (i := l) v
  refine (x.len.all (R := fun i j ↦ pathMatrix (P i) (k i) j = pathMatrix (P i) (l i) j)
    (fun _ h j ↦ (((x.pull h).entry j).eqQ ((y.pull h).entry j)).iff (fun _ ↦ by norm_cast))).iff ?_
  exact fun i ↦ funext_iff.symm.trans pin_inj.eq_iff

theorem liveCode (a : SP E (fun i ↦ .integerMatrix (pathMatrix (P i))))
    (u : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .bit (decide (live (P i) (k i)))) := by
  refine ((Run.const E 3).all (R := fun i j ↦ P i j = P i (k i) → k i ≤ j) ?_).iff fun _ ↦ Iff.rfl
  intro _ h j
  exact ((sameCode (P := fun i : Steps (fun _ : Ω ↦ 3) ↦ P i.1) (k := fun i ↦ i.2) (l := fun i ↦ k i.1)
    (a.pull h) j (u.pull h)).imp ((u.pull h).le j)).iff fun _ ↦ Iff.rfl

theorem pathCode (a : SP E (fun i ↦ .integerMatrix (pathMatrix (P i)))) :
    SP E (fun i ↦ .integerMatrix (pathMatrix (path (P i)))) := by
  refine (Run.const E 3).vec fun F h u ↦ ?_
  have alive := liveCode (P := fun i : Steps (fun _ : Ω ↦ 3) ↦ P i.1) (k := fun i ↦ i.2) (a.pull h) u
  have x := (a.pull h).get (i := fun i ↦ i.2) u
  have ground := (x.len.all (R := fun i j ↦ pathMatrix (P i.1) i.2 j = 0) fun D m j ↦
      (((x.pull m).entry j).eqQ (Run.zeroQ D)).iff fun _ ↦ by norm_cast).iff
    (B := fun i ↦ P i.1 i.2 = none) fun i ↦ funext_iff.symm.trans pathMatrix_none.symm
  have first : SP F (fun i ↦ .rat (Terminals.pin (path (P i.1) i.2) 0)) := by
    refine ((alive.conj ground).ite (Run.oneQ F) (Run.zeroQ F)).congr ?_
    intro i; rw [atGround]; split <;> simp_all
  have rest : SP F (fun i ↦ .integerVector (fun v : Fin (t i.1) ↦
      Terminals.pin (path (P i.1) i.2) v.succ)) := by
    refine x.len.vector fun D l v ↦ ?_
    refine ((alive.pull l).ite ((x.pull l).entry v) (Run.zeroQ D)).congr fun i ↦ ?_
    simp only [atReal,pathMatrix, Matrix.of_apply]; split <;> simp_all
  refine (consCode first rest).congr fun i ↦ congrArg Value.integerVector ?_
  ext v
  cases v using Fin.cases <;> rfl

theorem fuseCode {x : Ω → Triple} (a : SP E (fun i ↦ .integerMatrix (pathMatrix (P i))))
    (b : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (fuse (P i) (x i))) := by
  refine (Run.const E 3).vector fun F h u ↦ ?_
  simp only [fuse_apply,Int.cast_sum]
  have alive := liveCode (P := fun i : Steps (fun _ : Ω ↦ 3) ↦ P i.1) (k := fun i ↦ i.2) (a.pull h) u
  refine (Run.const F 3).sumQ fun D l j ↦ ?_
  have same := sameCode (P := fun i : Steps (fun _ : Steps (fun _ : Ω ↦ 3) ↦ 3) ↦ P i.1.1) (k := fun i ↦ i.2) (l := fun i ↦ i.1.2)
    (a.pull (l.trans h)) j (u.pull l)
  refine (((alive.pull l).conj same).ite ((b.pull (l.trans h)).entry j) (Run.zeroQ D)).congr ?_
  intro i
  by_cases h : bin (P i.1.1) i.1.2 i.2
  · simp [h,h.1,h.2]
  · rw [ite_eq_right h]; unfold bin at h; rw [ite_eq_right h]; simp

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

open TrimodularIP.Margin Certificates

variable {Ω : Type} {E : Env Ω} {t n m : Ω → ℕ} {P : ∀ i, Path (t i)}
  {G : Ω → Type} [∀ i, AddCommGroup (G i)] {T : ∀ i, Menu (G i)}
  {e : ∀ i, Fin (m i) ≃ G i} {x : ∀ i, Fin (T i).size → Fin (n i) → ℤ}

private theorem sameTriple {x y : Ω → Triple} (a : SP E (fun i ↦ .integerVector (x i)))
    (b : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  refine (a.len.all (R := fun i j ↦ x i j = y i j) ?_).iff fun _ ↦ funext_iff.symm
  exact fun _ h j ↦ (((a.pull h).entry j).eqQ ((b.pull h).entry j)).iff fun _ ↦ by norm_cast

omit [∀ i, AddCommGroup (G i)] in
private theorem sameMark {x y : ∀ i, G i} (a : SP E (fun i ↦ .groupIndex (e i) (x i)))
    (b : SP E (fun i ↦ .groupIndex (e i) (y i))) :
    SP E (fun i ↦ .bit (decide (x i = y i))) := by
  exact (Run.eqFin (i := fun i ↦ (e i).symm (x i)) (j := fun i ↦ (e i).symm (y i))
    a b).iff fun i ↦ (e i).symm.injective.eq_iff

omit [∀ i, AddCommGroup (G i)] in
theorem menuCode (a : SP E (fun i ↦ .integerMatrix (pathMatrix (P i))))
    (d : SP E (fun i ↦ (T i).output (e i) (x i))) :
    SP E (fun i ↦ (menu (P i) (T i)).output (e i) (x i ∘ index (P i) (T i))) := by
  let M := fun i ↦ (T i).size
  have mask : SP E (fun i ↦ .mask (retain (P i) (T i))) := by
    refine d.fst.len.mask fun F l j ↦ ?_
    have u := (d.fst.pull l).get (i := fun i ↦ i.2) j
    have uq := fuseCode (P := fun i : Steps M ↦ P i.1)
      (x := fun i ↦ (T i.1).q i.2) (a.pull l) u.fst
    refine ((d.fst.len.pull l).all (R := fun i k ↦
      fuse (P i.1) ((T i.1).q i.2) = fuse (P i.1) ((T i.1).q k) →
      (T i.1).h i.2 = (T i.1).h k → (T i.1).c i.2 ≤ (T i.1).c k ∧
      ((T i.1).c i.2 = (T i.1).c k → i.2 ≤ k)) ?_).iff fun i ↦ by simp [retain,wins]
    intro _ h k
    let R := Steps (fun i : Steps M ↦ M i.1)
    have v := (d.fst.pull (h.trans l)).get (i := fun i ↦ i.2) k
    have vq := fuseCode (P := fun i : R ↦ P i.1.1)
      (x := fun i ↦ (T i.1.1).q i.2) (a.pull (h.trans l)) v.fst
    have tag := sameMark (e := fun i : R ↦ e i.1.1)
      (u.snd.fst.pull h) v.snd.fst
    have z := u.snd.snd.pull h
    refine ((sameTriple (uq.pull h) vq).imp (tag.imp ((z.leQ v.snd.snd).conj
      ((z.eqQ v.snd.snd).imp ((j.pull h).le k))))).iff fun i ↦ ?_
    simp only [Int.cast_inj,Int.cast_le]
    rfl
  let m := fun i ↦ (retain (P i) (T i)).card
  have ix := mask.orderedIndices (r := m) fun _ ↦ rfl
  refine (ix.len.vec ?_).both (ix.len.vec ?_)
  · intro _ h j
    have u := (ix.pull h).get (i := fun i ↦ i.2) j
    have v := (d.fst.pull h).get (i := fun i ↦ index (P i.1) (T i.1) i.2) u
    exact (fuseCode (P := fun i : Steps m ↦ P i.1)
      (x := fun i ↦ (T i.1).q (index (P i.1) (T i.1) i.2)) (a.pull h) v.fst).both v.snd
  intro _ h j
  have u := (ix.pull h).get (i := fun i ↦ i.2) j
  exact (d.snd.pull h).get (i := fun i ↦ index (P i.1) (T i.1) i.2) u

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

open Gain
open TrimodularIP.Margin Certificates

namespace Model

variable {Ω : Type} {src : Ω → Value} {g q : ℕ} {J : Ω → Base} {t : Ω → ℕ}
  {I : ∀ i, Gain.Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
  {U : ∀ i, Model (J i) (t i)}
  {E : Env Ω} {j : ∀ i, Fin (bids (J i).n)}
  {yes : Ω → Prop} {x : ∀ i, Tables.Pick (U i).T}

theorem wordCode (data : SP E (fun i ↦ (U i).input))
    (reply : SP E (fun i ↦ Tables.output (U i).T (yes i) (x i))) :
    SP E (fun i ↦ .integerVector ((U i).word (x i))) := by
  have keys := data.snd.snd.fst
  have words := data.snd.snd.snd
  refine keys.len.vector fun _ l j ↦ ?_
  simp only [word,Int.cast_sum]
  refine (keys.len.pull l).sumQ fun _ h i ↦ ?_
  have row := (keys.pull (h.trans l)).get (i := fun i ↦ i.2) i
  have index := (reply.snd.pull (h.trans l)).get (i := fun i ↦ i.2) i
  have block := (words.pull (h.trans l)).get (i := fun i ↦ i.2) i
  have value := block.snd.get (i := fun i ↦ x i.1.1 i.2) index
  refine row.len.sumQ fun G e k ↦ ?_
  have pos := (row.pull e).get (i := fun i ↦ i.2) k
  have same := pos.eqFin (j.pull (e.trans h))
  exact (same.ite ((value.pull e).entry k) (Run.zeroQ G)).congr
    fun _ ↦ by simp [apply_ite Value.rat]

theorem capCode (n : SP E (fun i ↦ .idx (J i).n)) :
    SP E (fun i ↦ .idx (cap (J i).n)) :=
  n.mul ((Run.const E 3).mul ((Run.const E 2).mul n))

theorem one (solve : TablePricing) (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (data : Binary src (fun i ↦ (U i).input))
    (key : Binary src (fun i ↦ .idx (j i).val))
    (ord : ∀ i, (J i).L.m ≤ g)
    (v : ∀ i, Tables.Valid (U i).A (U i).T (q+1)) :
    ∃ (yes : Ω → Prop) (x : ∀ i, Tables.Pick (U i).T),
      Binary src (fun i ↦ (U i).report (yes i) (x i)) ∧
      ∀ i, Tables.answer (U i).A (U i).T ((U i).request (j i)) (J i).L.r (yes i) (x i) := by
  have menus : Binary src (fun i ↦ Tables.menus (U i).T (J i).L.e) := by
    refine Binary.map arg.fst data.snd.snd.snd fun _ h ↦ h.len.vec fun _ l i ↦ ?_
    exact ((h.pull l).get (i := fun i ↦ i.2) i).fst
  have demands : Binary src (fun i ↦ .integerVector ((U i).request (j i))) := by
    refine Binary.map arg.fst (data.pair key) fun _ h ↦ ?_
    have lim := capCode (J := J) h.fst.snd.fst.len
    have val := h.snd.castQ.subQ lim.castQ
    refine consCode (z := fun i ↦ Terrain.Sorted.Exc.coord (cap (J i).n) (j i))
      (x := fun i ↦ (U i).d) ?_ h.fst.fst
    exact val.congr fun i ↦ by simp [Terrain.Sorted.Exc.coord]
  obtain ⟨yes,x,reply,ha⟩ := solve (q+1) g (L := fun i ↦ (J i).L)
    (A := fun i ↦ (U i).A) (T := fun i ↦ (U i).T) (d := fun i ↦ (U i).request (j i))
    (bitData_iff.mpr arg.fst) (bitData_iff.mpr arg.snd.snd.snd.fst)
    (bitData_iff.mpr data.snd.fst) (bitData_iff.mpr menus) (bitData_iff.mpr demands) ord v
  have out := bitData_iff.mp reply
  have w := Binary.map arg.fst (data.pair out) fun _ h ↦
    wordCode (U := U) (yes := yes) (x := x) h.fst h.snd
  have test := Duo.checkCode (J := J) (I := I) (c := c) (x := fun i ↦ (U i).word (x i)) arg w
  refine ⟨yes,x,?_,ha⟩
  refine Binary.map arg.fst (out.fst.pair (test.pair w)) fun E h ↦ ?_
  exact (h.fst.conj h.snd.fst).ite ((Run.yes E).both h.snd.snd) ((Run.no E).both (Run.no E))

end Model

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

open PortMap Terrain.Sorted Gain

variable {n t f : ℕ} {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ} {P : Fin n → Terminals.Path t}
    {e : Fin n ≃ Shore.Cells S}

open Terrain.Sorted.SiteProof
open private chosen backEntry from GroupOptimization.DeltaModularIP.Shared.Terrain.PanelSites
open private sum_parts from GroupOptimization.DeltaModularIP.Shared.Terrain.PanelSites

def pad {n m : ℕ} (π : Fin m → Fin n) (t : Fin m → ℤ) (l : Fin n) : ℤ :=
  ∑ k, if π k = l then t k else 0

theorem pad_dot {m : ℕ} (π : Fin m → Fin n) (v : Fin m → ℤ) (x : Fin n → ℤ) :
    pad π v ⬝ᵥ x = v ⬝ᵥ (x ∘ π) := by
  simp only [dotProduct,pad,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem private_matrix (part : Shore.Partition S)
    (he : ⇑e.symm = Shore.physical S) (hm : panelMatches D (Shore.ports n) e F) :
    ∃ ρ : Fin f ≃ PortMinor.Rows p,
      ∀ z, F.M (ρ.symm z) = pad (Shore.label S z.1) ((D z.1).T z.2) := by
  obtain ⟨ρ,hρ⟩ := hm.1
  refine ⟨ρ,?_⟩
  rintro ⟨i,j⟩
  funext l
  obtain ⟨⟨a,b⟩,eq⟩ := (panelBijective part).2 l
  change Shore.label S a b = l at eq
  subst l
  simp only [hρ,submatrix_apply,Equiv.apply_symm_apply,chosen he,pad]
  have key (k) : Shore.label S i k = Shore.label S a b ↔
      (⟨i,k⟩ : Σ l, Shore.Domain S l) = ⟨a,b⟩ := (panelBijective part).1.eq_iff (a := ⟨i,k⟩) (b := ⟨a,b⟩)
  by_cases h : i = a
  · subst a
    have same (k) : Shore.label S i k = Shore.label S i b ↔ k = b := by
      rw [key]; simp
    simp [PortMinor.privateMat,base,same]
  have ne (k) : Shore.label S i k ≠ Shore.label S a b := fun e ↦ h (congrArg Sigma.fst ((key k).mp e))
  simp [PortMinor.privateMat,base,ne,h]

private theorem back (he : ⇑e.symm = Shore.physical S)
    (hm : panelMatches D (Shore.ports n) e F) (l : Fin t) (i) (j : Shore.Domain S i) :
    F.back A l (Shore.label S i j) =
      rows A i 0 l * (D i).a j + rows A i 1 l * (D i).b j := by
  simpa [mulVec,dotProduct,Pi.single_apply] using
    backEntry (A := A) he hm (Pi.single l 1) i j

theorem public_matrix (part : Shore.Partition S)
    (he : ⇑e.symm = Shore.physical S) (hm : panelMatches D (Shore.ports n) e F)
    (ok : ∀ i, Placed (rows A i) (P i)) (x : Fin n → ℤ) (v : Fin t) :
    (F.back A *ᵥ x) v =
      ∑ i, Tables.emit (P i) (FlowPrivate.trace (D i) (x ∘ Shore.label S i)) v := by
  change (∑ l, F.back A v l * x l) = _
  rw [← sum_parts part]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [back he hm,← (ok i).first,← (ok i).second,Pi.sub_apply,
    Tables.emit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,FlowPrivate.trace,Fin.sum_univ_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,
    Finset.sum_add_distrib,add_mul,mul_assoc,← Finset.mul_sum,dotProduct,Function.comp_apply]
  ring!

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire

open Gain PortMap Terrain.Sorted

variable {J : Base} {t f q : ℕ} {S : Shore.Family J.n} {p : Fin J.n → ℕ}
    {D : Boards (Shore.Domain S) p} {F : PortMap.Panel J.n (J.n*3) f}
    {A : Matrix (Fin (J.n*3)) (Fin t) ℤ} {P : Fin J.n → Terminals.Path t}
    {e : Fin J.n ≃ Shore.Cells S} {I : Gain.Box J.n} {c : Fin J.n → ℤ}
    {b : ∀ i, Fin (p i) → ℤ} {d : Fin t → ℤ}
    {T : Fin J.n → Menu J.L.G} {x : ∀ i, Fin (T i).size → Shore.Domain S i → ℤ}

def box {n : ℕ} (S : Shore.Family n) (I : Gain.Box n) (i : Fin n) : Gain.Box (S i).card :=
  ⟨I.lower ∘ Shore.label S i, I.upper ∘ Shore.label S i, fun _ ↦ I.bounds _⟩

def Good (J : Base) {S : Shore.Family J.n} {p : Fin J.n → ℕ}
    (D : Boards (Shore.Domain S) p) (b : ∀ i, Fin (p i) → ℤ)
    (I : Gain.Box J.n) (c : Fin J.n → ℤ)
    (T : Fin J.n → Menu J.L.G) (x : ∀ i, Fin (T i).size → Shore.Domain S i → ℤ) :=
  ∀ i, Correct (D i) (b i) (box S I i) (J.L.γ ∘ Shore.label S i)
    (c ∘ Shore.label S i) (T i) (x i)

structure Targets (J : Base) {S : Shore.Family J.n} {p : Fin J.n → ℕ}
    (D : Boards (Shore.Domain S) p) (F : PortMap.Panel J.n (J.n*3) f)
    (A : Matrix (Fin (J.n*3)) (Fin t) ℤ) (b : ∀ i, Fin (p i) → ℤ) (d : Fin t → ℤ) : Prop where
  localEq : ∀ z, J.T *ᵥ z = J.f → ∀ i, (D i).T *ᵥ (z ∘ Shore.label S i) = b i
  globalEq : ∀ z, J.T *ᵥ z = J.f → F.back A *ᵥ z = d
  check : (∃ z, J.T *ᵥ z = J.f) → ∀ z, (∀ i, (D i).T *ᵥ (z ∘ Shore.label S i) = b i) →
    F.back A *ᵥ z = d → J.T *ᵥ z = J.f

def model (J : Base) {S : Shore.Family J.n} (P : Fin J.n → Terminals.Path t)
    (T : Fin J.n → Menu J.L.G) (x : ∀ i, Fin (T i).size → Shore.Domain S i → ℤ)
    (d : Fin t → ℤ) : Model J t where
  A i := path (P i)
  T i := menu (P i) (T i)
  d := d
  N i := (S i).card
  π := Shore.label S
  x i := x i ∘ index (P i) (T i)

include D I c in
theorem word_part (part : Shore.Partition S) (y : Tables.Pick (model J P T x d).T)
    (i : Fin J.n) :
    (model J P T x d).word y ∘ Shore.label S i = x i (index (P i) (T i) (y i)) := by
  let U := panelFarm S D P 0 I c
  exact congrFun (Farm.parts_recover (U := U) (π := Shore.label S)
    (panelBijective part) (fun i ↦ x i (index (P i) (T i) (y i)))) i

theorem public_eq (part : Shore.Partition S)
    (he : ⇑e.symm = Shore.physical S) (hm : panelMatches D (Shore.ports J.n) e F)
    (ok : ∀ i, Placed (rows A i) (P i)) (z : Fin J.n → ℤ)
    (y : Tables.Pick (model J P T x d).T)
    (eq : ∀ i, (menu (P i) (T i)).q (y i) =
      fuse (P i) (FlowPrivate.trace (D i) (z ∘ Shore.label S i))) (v : Fin t) :
    Tables.total (model J P T x d).A (model J P T x d).T y v.succ = (F.back A *ᵥ z) v := by
  rw [public_matrix part he hm ok,Tables.total,Finset.sum_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  change Tables.emit (path (P i)) ((menu (P i) (T i)).q (y i)) v.succ = _
  rw [eq,realEmit]

end Wire
end GroupOptimization.DeltaModularIP.Shared.Flow

end
