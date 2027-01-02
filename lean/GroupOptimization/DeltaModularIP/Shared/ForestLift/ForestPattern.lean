import GroupOptimization.DeltaModularIP.Shared.ForestLift.ForestRegions
import GroupOptimization.DeltaModularIP.Shared.OddChart.Properties

/-! # Recovering forest path marks from differences between charts -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open scoped Classical

variable {V : Type} {T : Tree V} {A : View → V → ℚ} {R : View → Prop}
    {b₁ b₂ : View → ℚ} {x y u v : V}

private theorem balance (h : unchanged T A R b₁ b₂ x y u v)
    {i j : View} (hi : R i) (hj : R j) (t : V) :
    (A i t * b₁ i - A j t * b₁ j) * (mark (T.P x) t - mark (T.P u) t) +
    (A i t * b₂ i - A j t * b₂ j) * (mark (T.P y) t - mark (T.P v) t) = 0 := by
  have eq := congrFun (h i hi j hj) t
  simp only [column,term,Pi.sub_apply,Pi.add_apply] at eq
  linear_combination eq

private theorem signs {a b : ℚ} (ha : polarity a) (hb : polarity b) :
    a = b ∨ a = -b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

private theorem product {a b : ℚ} (ha : polarity a) (hb : polarity b) :
    polarity (a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [polarity]

theorem mixed :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {V : Type} (T : Tree V) (A : View → V → ℚ) (R : View → Prop)
      (b₁ b₂ : View → ℚ) (x y u v : V),
      (∀ i t, polarity (A i t)) → (∀ i, polarity (b₁ i)) → (∀ i, polarity (b₂ i)) →
      (∀ i, R i) → ¬ opposite R b₁ b₂ → b₁ ≠ b₂ → unchanged T A R b₁ b₂ x y u v →
      T.P x ∩ disagree A b₁ R = T.P u ∩ disagree A b₁ R := by
  intro V T A R b₁ b₂ x y u v ha hb hc all opp ne h
  obtain ⟨r,hr⟩ : ∃ r, b₂ r = b₁ r := by
    by_contra! no
    exact opp ⟨all,fun i ↦ (signs (hc i) (hb i)).resolve_left (no i)⟩
  obtain ⟨s,hs⟩ : ∃ s, b₂ s = -b₁ s := by
    by_contra! no
    exact ne (funext fun i ↦ ((signs (hc i) (hb i)).resolve_right (no i)).symm)
  ext t
  rw [Set.mem_inter_iff,Set.mem_inter_iff]
  refine and_congr_left fun ht ↦ ?_
  obtain ⟨i,hi,j,hj,diff⟩ := ht
  have eq : mark (T.P x) t = mark (T.P u) t := by
    have e := balance h (all r) (all s) t
    rw [hr,hs,mul_neg] at e
    have alt : mark (T.P x) t = mark (T.P u) t ∨ mark (T.P y) t = mark (T.P v) t := by
      rcases product (ha r t) (hb r) with p|p <;>
        rcases product (ha s t) (hb s) with q|q <;>
        rw [p,q] at e <;> (first | left; linarith only [e] | right; linarith only [e])
    rcases alt with hx|hy
    · exact hx
    have e' := balance h hi hj t
    rw [hy,sub_self,mul_zero,add_zero] at e'
    exact sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left (sub_ne_zero.mpr diff))
  by_cases hx : t ∈ T.P x <;> by_cases hu : t ∈ T.P u <;> simp [mark,hx,hu] at eq ⊢

private theorem proportional (h : unchanged T A R b₁ b₂ x y u v)
    (c : ℚ) (hc : ∀ i, b₂ i = b₁ i * c) (t : V) (ht : t ∈ disagree A b₁ R) :
    mark (T.P x) t + c * mark (T.P y) t = mark (T.P u) t + c * mark (T.P v) t := by
  obtain ⟨i,hi,j,hj,ne⟩ := ht
  have eq := balance h hi hj t
  rw [hc i,hc j] at eq
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination eq

private theorem arm_eq {D : Set V} (eq : ∀ t ∈ D,
    mark (T.P x) t - mark (T.P y) t = mark (T.P u) t - mark (T.P v) t) :
    T.arm x y ∩ D = T.arm u v ∩ D := by
  have mem (a b t : V) : t ∈ T.arm a b ↔ mark (T.P a) t - mark (T.P b) t = 1 := by
    by_cases ha : t ∈ T.P a <;> by_cases hb : t ∈ T.P b <;>
      norm_num [Tree.arm,mark,ha,hb]
  ext t
  rw [Set.mem_inter_iff,Set.mem_inter_iff]
  exact and_congr_left fun ht ↦ by rw [mem,mem,eq t ht]

theorem transfer_of (pairs : (
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {V : Type} (T : Tree V) (D : Set V) (x y u v : V),
      (∀ t ∈ D, mark (T.P x) t + mark (T.P y) t = mark (T.P u) t + mark (T.P v) t) →
      (T.P x ∩ D = T.P u ∩ D ∧ T.P y ∩ D = T.P v ∩ D) ∨
        (T.P x ∩ D = T.P v ∩ D ∧ T.P y ∩ D = T.P u ∩ D))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    ∀ {V : Type} (T : Tree V) (H : Finset V) (A : View → V → ℚ) (R : View → Prop)
      (b₁ b₂ : View → ℚ) (x y u v : V),
      (∀ i t, polarity (A i t)) → (∀ i, polarity (b₁ i)) → (∀ i, polarity (b₂ i)) →
      ((∀ i, R i) ∨ b₁ = b₂) → unchanged T A R b₁ b₂ x y u v →
      cleanColumn T H A R x y b₁ b₂ → cleanColumn T H A R u v b₁ b₂ := by
  intro V T H A R b₁ b₂ x y u v ha hb hc views h clean
  unfold cleanColumn at clean ⊢
  by_cases opp : opposite R b₁ b₂
  · rw [ite_eq_left opp] at clean ⊢
    have eq (t) (ht : t ∈ disagree A b₁ R) :
        mark (T.P x) t - mark (T.P y) t = mark (T.P u) t - mark (T.P v) t := by
      simpa [sub_eq_add_neg] using proportional h (-1) (fun i ↦ by simp [opp.2 i]) t ht
    have rev (t) (ht : t ∈ disagree A b₁ R) :
        mark (T.P y) t - mark (T.P x) t = mark (T.P v) t - mark (T.P u) t := by
      simpa using congrArg Neg.neg (eq t ht)
    rw [arm_eq eq,arm_eq rev] at clean
    exact clean
  rw [ite_eq_right opp] at clean ⊢
  by_cases equal : b₁ = b₂
  · subst b₂
    rcases pairs T (disagree A b₁ R) x y u v
      (fun t ht ↦ by simpa using proportional h 1 (fun _ ↦ by simp) t ht) with
        ⟨left,right⟩ | ⟨left,right⟩
    · rw [← left,← right]
      exact clean
    rw [← left,← right]
    exact clean.symm
  have all := views.resolve_right equal
  have rev : unchanged T A R b₂ b₁ y x v u := by
    intro i hi j hj
    unfold column
    rw [add_comm,add_comm (term (A j) (T.P y) _),add_comm (term (A i) (T.P v) _),
      add_comm (term (A j) (T.P v) _)]
    exact h i hi j hj
  have no : ¬ opposite R b₂ b₁ := fun h' ↦ opp ⟨all,fun i ↦ by rw [h'.2 i,neg_neg]⟩
  rw [← mixed T A R b₁ b₂ x y u v ha hb hc all opp equal h,
      ← mixed T A R b₂ b₁ y x v u ha hc hb all no (Ne.symm equal) rev]
  exact clean

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # Screening all columns using one representative of each pattern -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset
open scoped Classical

variable {V E : Type} {T : Tree V} {H K : Finset V} {A : View → V → ℚ}
    {R : View → Prop} {u v : V} {b₁ b₂ : View → ℚ}

theorem transfer :
    open Matrix Module Binary Function Cap Saturation in
    ∀ {V : Type} (T : Tree V) (H : Finset V) (A : View → V → ℚ) (R : View → Prop)
      (b₁ b₂ : View → ℚ) (x y u v : V),
      (∀ i t, polarity (A i t)) → (∀ i, polarity (b₁ i)) → (∀ i, polarity (b₂ i)) →
      ((∀ i, R i) ∨ b₁ = b₂) → unchanged T A R b₁ b₂ x y u v →
      cleanColumn T H A R x y b₁ b₂ → cleanColumn T H A R u v b₁ b₂ := transfer_of swap

private theorem blocks_mono {S : Set V} (h : T.blocks H S) (sub : H ⊆ K) :
    T.blocks K S := by
  rcases h with emp|⟨⟨x,hx,mem,high⟩,⟨y,hy,up,low⟩⟩
  · exact Or.inl emp
  exact Or.inr ⟨⟨x,hx,sub mem,high⟩,⟨y,hy,sub up,low⟩⟩

theorem clean_mono (h : cleanColumn T H A R u v b₁ b₂) (sub : H ⊆ K) :
    cleanColumn T K A R u v b₁ b₂ := by
  unfold cleanColumn at h ⊢
  split at h <;> split <;> first | contradiction | exact ⟨blocks_mono h.1 sub,blocks_mono h.2 sub⟩

private theorem ends [Fintype V] (T : Tree V) (S : Set V) :
    ∃ H : Finset V, H.card ≤ 2 ∧ T.blocks H S := by
  rcases S.eq_empty_or_nonempty with empty|live
  · exact ⟨∅,by simp,Or.inl empty⟩
  obtain ⟨x,hx,high⟩ := Set.exists_max_image S T.ht S.toFinite live
  obtain ⟨y,hy,low⟩ := Set.exists_min_image S T.ht S.toFinite live
  refine ⟨{x,T.up y},?_,Or.inr ⟨⟨x,hx,by simp,high⟩,⟨y,hy,by simp,low⟩⟩⟩
  exact (card_insert_le _ _).trans (by simp)

private theorem one [Fintype V] (T : Tree V) (C : Charts T E) (e : E) :
    ∃ H : Finset V, H.card ≤ 4 ∧ cleanColumn T H C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e) := by
  have pool (S U : Set V) : ∃ H : Finset V, H.card ≤ 4 ∧ T.blocks H S ∧ T.blocks H U := by
    obtain ⟨I,hi,si⟩ := ends T S
    obtain ⟨J,hj,uj⟩ := ends T U
    exact ⟨I ∪ J,(card_union_le _ _).trans (by omega),
      blocks_mono si subset_union_left,blocks_mono uj subset_union_right⟩
  unfold cleanColumn
  split <;> exact pool _ _

private theorem twins_clean (C : Charts T E) {e g : E} (tw : C.Twins e g)
    (h : cleanColumn T H C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e)) :
    cleanColumn T H C.A (C.R g) (C.u g) (C.v g) (C.a g) (C.b g) := by
  obtain ⟨hr,ha,hb,gap⟩ := tw
  rw [hr,ha,hb] at h
  refine transfer T H C.A (C.R g) (C.a g) (C.b g) _ _ _ _ C.signed (C.left g)
    (C.right g) (C.missing g) ?_ h
  intro i hi j hj
  simpa only [Charts.gap,delta,hr,ha,hb,ite_eq_left (And.intro hi hj)] using gap i j

theorem screen_of (table : (
    open Matrix Module Binary Function Cap Saturation in
    ∀ {V E : Type} [Fintype V] {d : ℕ} (T : Tree V) (C : Charts T E),
      C.Close d → ∃ code : E → Fin (codeCount d), ∀ e g, code e = code g → C.Twins e g)) :
    open Matrix Module Binary Function Cap Saturation in
    ∀ {V E : Type} [Fintype V] [Fintype E] {d : ℕ} (T : Tree V) (C : Charts T E),
      C.Close d → ∃ H : Finset V, H.card ≤ 4 * codeCount d ∧
        ∀ e, cleanColumn T H C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e) := by
  intro V E _ _ d T C close
  obtain ⟨code,twins⟩ := table T C close
  have per (i : Fin (codeCount d)) : ∃ H : Finset V, H.card ≤ 4 ∧ ∀ e, code e = i →
      cleanColumn T H C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e) := by
    by_cases hit : i ∈ Set.range code
    · obtain ⟨e,rfl⟩ := hit
      obtain ⟨H,small,h⟩ := one T C e
      exact ⟨H,small,fun g eq ↦ twins_clean C (twins e g eq.symm) h⟩
    exact ⟨∅,by simp,fun e eq ↦ (hit ⟨e,eq⟩).elim⟩
  choose H small clean using per
  refine ⟨univ.biUnion H,?_,fun e ↦ clean_mono (clean (code e) e rfl) ?_⟩
  · exact (card_biUnion_le_card_mul univ H 4 (fun i _ ↦ small i)).trans
      (by rw [card_univ,Fintype.card_fin,mul_comm])
  exact fun _ hx ↦ mem_biUnion.mpr ⟨code e,mem_univ _,hx⟩

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # Finite codes for shared chart differences -/

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Module
open scoped Classical

theorem alphabet :
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {V E : Type} [Fintype V] {d : ℕ} (L : Submodule ℚ (V → ℚ)) (f : E → V → ℚ),
      finrank ℚ L ≤ d → (∀ e, f e ∈ L) →
      (∀ e t, ∃ x : ℤ, |x| ≤ 4 ∧ f e t = (x : ℚ)) →
      ∃ code : E → Fin (9^d), ∀ e g, code e = code g → f e = f g := by
  intro V E _ d L f dim mem small
  let n := finrank ℚ L
  obtain ⟨s,_,_,_,_,inj,_⟩ := OddChart.choose L (n := n) rfl
  choose x bound val using small
  let digits (e : E) (i : Fin n) : Fin 9 :=
    ⟨(x e (s i) + 4).toNat,by
      obtain ⟨lo,hi⟩ := abs_le.mp (bound e (s i))
      omega⟩
  have size : Fintype.card (Fin n → Fin 9) = 9^n := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  let pack := Fintype.equivFinOfCardEq size
  have le : 9^n ≤ 9^d := Nat.pow_le_pow_right (by decide) dim
  refine ⟨fun e ↦ Fin.castLE le (pack (digits e)),?_⟩
  intro e g same
  have valEq := congrArg Fin.val same
  have eq : digits e = digits g := pack.injective (Fin.ext valEq)
  apply inj (mem e) (mem g)
  funext i
  change f e (s i) = f g (s i)
  rw [val,val]
  have h : (x e (s i) + 4).toNat = (x g (s i) + 4).toNat :=
    congrArg Fin.val (congrFun eq i)
  have el := (abs_le.mp (bound e (s i))).1
  have gl := (abs_le.mp (bound g (s i))).1
  rw [show x e (s i) = x g (s i) by omega]

private theorem smallTerm {V : Type} {a : V → ℚ} {b : ℚ} (S : Set V) (t : V)
    (ha : polarity (a t)) (hb : polarity b) :
    ∃ r : ℤ, |r| ≤ 1 ∧ term a S b t = (r : ℚ) := by
  by_cases ht : t ∈ S
  · rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact ⟨1,by decide,by simp [term,mark,ht,ha,hb]⟩
    · exact ⟨-1,by decide,by simp [term,mark,ht,ha,hb]⟩
    · exact ⟨-1,by decide,by simp [term,mark,ht,ha,hb]⟩
    exact ⟨1,by decide,by simp [term,mark,ht,ha,hb]⟩
  exact ⟨0,by decide,by simp [term,mark,ht]⟩

private theorem smallGap {V E : Type} {T : Tree V} (C : Charts T E) (i j : View) (e : E)
    (t : V) : ∃ r : ℤ, |r| ≤ 4 ∧ C.gap i j e t = (r : ℚ) := by
  unfold Charts.gap delta
  split
  · obtain ⟨r,hr,er⟩ := smallTerm (T.P (C.u e)) t (C.signed i t) (C.left e i)
    obtain ⟨s,hs,es⟩ := smallTerm (T.P (C.v e)) t (C.signed i t) (C.right e i)
    obtain ⟨u,hu,eu⟩ := smallTerm (T.P (C.u e)) t (C.signed j t) (C.left e j)
    obtain ⟨v,hv,ev⟩ := smallTerm (T.P (C.v e)) t (C.signed j t) (C.right e j)
    refine ⟨r+s-(u+v),?_,?_⟩
    · simp only [abs_le] at hr hs hu hv ⊢
      omega
    simp only [Pi.sub_apply,column,Pi.add_apply,er,es,eu,ev,Int.cast_sub,Int.cast_add]
  exact ⟨0,by decide,by simp⟩

private theorem sign_eq {x y : ℚ} (hx : polarity x) (hy : polarity y)
    (eq : decide (x = 1) = decide (y = 1)) : x = y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | rfl | contradiction

theorem classify :
    open Finset Matrix Binary Function Cap Saturation in
    ∀ {V E : Type} [Fintype V] {d : ℕ} (T : Tree V) (C : Charts T E),
      C.Close d → ∃ code : E → Fin (codeCount d), ∀ e g, code e = code g → C.Twins e g := by
  intro V E _ d T C close
  choose code distinguish using fun i j ↦ alphabet _ (C.gap i j) (close i j)
    (fun e ↦ Submodule.subset_span ⟨e,rfl⟩) (smallGap C i j)
  let Key := (View → Bool × Bool × Bool) × (View × View → Fin (9^d))
  have size : Fintype.card Key = codeCount d := by
    simp only [Key,View,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rfl
  let key (e : E) : Key :=
    ⟨fun i ↦ (decide (C.R e i),decide (C.a e i = 1),decide (C.b e i = 1)),
      fun ij ↦ code ij.1 ij.2 e⟩
  let pack := Fintype.equivFinOfCardEq size
  refine ⟨pack ∘ key,?_⟩
  intro e g same
  have eq := pack.injective same
  have bits (i : View) := congrFun (congrArg Prod.fst eq) i
  refine ⟨?_,?_,?_,fun i j ↦ distinguish i j e g (congrFun (congrArg Prod.snd eq) (i,j))⟩
  · funext i
    have hr : decide (C.R e i) = decide (C.R g i) := congrArg Prod.fst (bits i)
    simpa using hr
  · exact funext fun i ↦ sign_eq (C.left e i) (C.left g i) (congrArg Prod.fst
      (congrArg Prod.snd (bits i)))
  exact funext fun i ↦ sign_eq (C.right e i) (C.right g i) (congrArg Prod.snd
    (congrArg Prod.snd (bits i)))

end GroupOptimization.DeltaModularIP.Shared.ForestLift

/-! # Recovering a single chart close to the original rational projection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

theorem screen :
    ∀ {V E : Type} [Fintype V] [Fintype E] {d : ℕ} (T : Tree V) (C : Charts T E),
      C.Close d → ∃ H : Finset V, H.card ≤ 4 * codeCount d ∧
        ∀ e, cleanColumn T H C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e) := screen_of classify

theorem align :
    ∀ {V : Type} (T : Tree V) (H : Finset V) (A : View → V → ℚ) (f : V → V)
      (R : View → Prop) (u v : V) (b₁ b₂ : View → ℚ),
      T.Regions H f → (∀ i t, polarity (A i t)) → many R →
      (∀ i, polarity (b₁ i)) → (∀ i, polarity (b₂ i)) →
      cleanColumn T H A R u v b₁ b₂ → Fits T H A f R u v b₁ b₂ := align_of alignOpposite

theorem joint :
    ∀ {V E : Type} [Fintype V] [Fintype E] {d : ℕ}
      (T : Tree V) (C : Charts T E) (B : E → V → ℚ),
      (∃ o, T.P o = ∅) → Charges C B d →
      ∃ a x y, (∀ t, polarity (a t)) ∧ (∀ e, polarity (x e)) ∧ (∀ e, polarity (y e)) ∧
        finrank ℚ (colSpan (C.fresh a x y - B)) ≤ joinBound d := joint_of screen align (fun sub h ↦ clean_mono h sub)

theorem span_comparison [Fintype E] [Fintype V] (X Y : E → V → ℚ) :
    distance (rows Y) (rows X) ≤ finrank ℚ (colSpan (X - Y)) := by
  let Z := rows (X - Y)
  have add : rows X ≤ rows Y ⊔ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,Submodule.subset_span ⟨t,rfl⟩,
      _,Submodule.subset_span ⟨t,rfl⟩,?_⟩
    funext e
    change Y e t + (X e t - Y e t) = X e t
    abel
  have sub : rows Y ≤ rows X ⊔ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,Submodule.subset_span ⟨t,rfl⟩,
      _,Submodule.neg_mem _ (Submodule.subset_span ⟨t,rfl⟩),?_⟩
    funext e
    change X e t + -(X e t - Y e t) = Y e t
    abel
  have l := Submodule.finrank_mono (show rows Y ⊔ rows X ≤ rows X ⊔ Z from sup_le sub le_sup_left)
  have r := Submodule.finrank_mono (show rows Y ⊔ rows X ≤ rows Y ⊔ Z from sup_le le_sup_left add)
  rw [rank_columns]
  change distance _ _ ≤ finrank ℚ Z
  have := Submodule.finrank_sup_add_finrank_inf_eq (rows Y) (rows X)
  have := Submodule.finrank_sup_add_finrank_inf_eq (rows Y) Z
  have := Submodule.finrank_sup_add_finrank_inf_eq (rows X) Z
  unfold distance
  omega

theorem resolve :
    ∀ {V E : Type} [Fintype V] [Fintype E] {T : Tree V} {d : ℕ} (C : Charts T E)
      (L : Submodule ℚ (E → ℚ)) (P : Set E), Common C L P d → (∃ o, T.P o = ∅) →
        ∃ a x y, (∀ t, polarity (a t)) ∧ (∀ e, polarity (x e)) ∧ (∀ e, polarity (y e)) ∧
          distance L (rows (C.fresh a x y)) ≤ d + joinBound d := by
  intro V E _ _ T d C L P h root
  obtain ⟨B,comp,near⟩ := reference C L P h
  obtain ⟨a,x,y,sa,sx,sy,err⟩ := joint T C B root comp
  exact ⟨a,x,y,sa,sx,sy,(distance_triangle L (rows B) _).trans
    (Nat.add_le_add near ((span_comparison _ _).trans err))⟩

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end

/-! # A three-view gluing theorem with fixed endpoints -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem install :
    ∀ {V E : Type} [Fintype V] (T : Tree V) (a z : E → V) (P : Basis T a z)
      (X : E → V → ℚ), Valid T → (∀ e, a e ≠ z e) → Fixed T a z X →
      ∃ r x y, (∀ t, polarity (r t)) ∧ (∀ e, polarity (x e)) ∧ (∀ e, polarity (y e)) ∧
        (∀ e, a e ∈ live T ∧ z e ∈ live T ∨ x e = y e) ∧
        Identity T a z P r x y ∧ rows (chart T a z r x y) = rows X := install_of columns switchSigns adapt normalize

theorem glue :
    ∀ {V E : Type} [Fintype V] [Fintype E] {d : ℕ} (T : Tree V) (a z : E → V)
      (P : Basis T a z) (R : E → View → Prop) (L : Submodule ℚ (E → ℚ))
      (X : View → E → V → ℚ), Local T a z P R L X d →
      ∃ Y, Fixed T a z Y ∧ distance L (rows Y) ≤ d + joinBound d := glue_of columns normalize install pivotRank resolve

end GroupOptimization.DeltaModularIP.Shared.ForestLift

end
