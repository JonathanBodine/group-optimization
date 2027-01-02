import GroupOptimization.DeltaModularIP.Shared.Focus.Graph
import GroupOptimization.DeltaModularIP.Shared.Grid.Dual
import GroupOptimization.DeltaModularIP.Shared.Mosaic.Expand

/-! # Projecting cells without losing the names of their blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

open Pair.CellMinor

theorem mask (h : Focus.Model U p) (S : Set E) : Focus.Model (Pair.onSet U S) p := by
  obtain ⟨V,_,A,g,rfl,hg⟩ := h
  refine ⟨V,inferInstance,Pair.onSet A S,g,?_,?_,fun x hx ↦ hg.2.1 x (Pair.mem_onSet.mp hx).1,?_⟩
  · rw [Pair.onSet,Pair.onSet,inf_right_comm]
  · intro T x hx
    obtain ⟨ha,hs⟩ := Pair.mem_onSet.mp hx
    refine Pair.mem_onSet.mpr ⟨hg.1 T x ha,fun i hi ↦ hs ?_⟩
    by_cases mem : i ∈ p ⁻¹' T
    · exact fun hz ↦ hi ((Set.indicator_of_mem mem x).trans hz)
    exact (hi (Set.indicator_of_notMem mem x)).elim
  intro c
  obtain ⟨W,hw,sub⟩ := hg.2.2 c
  exact ⟨W,hw,fun x hx ↦ sub x (Pair.mem_onSet.mp hx).1⟩

theorem keep [Fintype E] [Fintype C] (h : Focus.Model U p) (S : Set E) :
    Focus.Model (project U S) (p ∘ Subtype.val) := by
  obtain ⟨V,_,A,g,rfl,hg⟩ := h
  obtain ⟨f,hf,kill,eq⟩ := Pair.CellMinor.clear hg S
  obtain ⟨r,hr⟩ := factor kill
  exact ⟨V,inferInstance,project A S,r,eq.symm.trans (factor_project hr),cells_factor hf hr⟩

theorem projectCells :
    ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (p : E → C),
      Focus.Model U p → ∀ S, Focus.Model (project U S) (p ∘ Subtype.val) ∧
        Focus.Model (sectionSpace U S) (p ∘ Subtype.val) :=
  fun _ _ h S ↦ ⟨keep h S, keep (mask h S) S⟩

theorem fullCells :
    ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (p : E → C),
      Focus.Model U p → Free U p → Incidence U := by
  rintro E C _ _ U p ⟨V,_,A,g,rfl,hg⟩ free
  have top : A = ⊤ := by
    apply top_unique
    intro x _
    rw [← Pair.CellGraph.splitCells p x]
    refine A.sum_mem fun c _ ↦ ?_
    have mem : restrictCoords (ZMod 2) (fiber p c) x ∈ project (A ⊓ LinearMap.ker g) (fiber p c) := by
      rw [free c]
      trivial
    obtain ⟨y,hy,eq⟩ := mem_project.mp mem
    have same : (fiber p c).indicator x = (fiber p c).indicator y := by
      funext i
      by_cases hi : i ∈ fiber p c
      · rw [Set.indicator_of_mem hi,Set.indicator_of_mem hi]
        exact (congrFun eq ⟨i,hi⟩).symm
      rw [Set.indicator_of_notMem hi,Set.indicator_of_notMem hi]
    change (fiber p c).indicator x ∈ A
    rw [same]
    exact hg.1 {c} y hy.1
  rw [top] at hg ⊢
  refine ⟨V,inferInstance,g,?_,top_inf_eq _⟩
  intro i
  apply Pair.support_le_two (hg.2.1 _ Submodule.mem_top)
  obtain ⟨W,size,sub⟩ := hg.2.2 (p i)
  have within : support (Pi.single i 1 : Bits E) ⊆ p ⁻¹' {p i} := by
    intro j hj
    obtain rfl : j = i := by_contra fun ne ↦ hj (Pi.single_eq_of_ne ne _)
    exact rfl
  exact (Nat.card_mono W.toFinite (sub _ Submodule.mem_top within)).trans size

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end

/-! # Reduction of a cell with no supported words

A cell of order at most two in the absence of a supported word
has rank at most two. Remove a zero label or one of two labels
with identical readings *in the same cell*. This preserves the
absence of supported words in all cells.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

def Clear (U : Space E) (p : E → C) :=
  ∀ c x, x ∈ U → support x ⊆ fiber p c → x = 0

def Repeat (U : Space E) (p : E → C) (i : E) :=
  (∀ x ∈ U, x i = 0) ∨ ∃ j, i ≠ j ∧ p i = p j ∧ ∀ x ∈ U, x i = x j

theorem Clear.shrink (h : Clear U p) {i : E} (same : Repeat U p i) :
    Clear (project U {i}ᶜ) (p ∘ Subtype.val) := by
  rintro c _ ⟨x,hx,rfl⟩ sub
  have inside (j : E) (ne : j ≠ i) (nz : x j ≠ 0) : p j = c :=
    sub (show (⟨j,ne⟩ : ↥({i}ᶜ : Set E)) ∈ support (restrictCoords (ZMod 2) {i}ᶜ x) from nz)
  have zero : x = 0 := by
    apply h c x hx
    intro j hj
    by_cases hij : j = i
    · subst j
      rcases same with dead|⟨k,nk,pk,matchx⟩
      · exact (hj (dead _ hx)).elim
      exact pk.trans (inside k nk.symm (fun e ↦ hj ((matchx x hx).trans e)))
    exact inside j hij hj
  rw [zero,map_zero]

theorem simpleCells (h : ∀ i, ¬ Repeat U p i) (c : C) : Simple (project U (fiber p c)) := by
  refine ⟨?_,?_,fun i ↦ .inr ⟨i,Set.mem_univ _,fun _ _ ↦ rfl⟩⟩
  · intro i _
    by_contra! zero
    exact h i (.inl fun x hx ↦ zero _ (mem_project.mpr ⟨x,hx,rfl⟩))
  intro i _ j _ eq
  apply Subtype.ext
  by_contra ne
  exact h i (.inr ⟨j,ne,Eq.trans (show p i = c from i.property) (Eq.symm j.property),
    fun x hx ↦ eq _ (mem_project.mpr ⟨x,hx,rfl⟩)⟩)

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end

/-! # Finite rank bound for a cell after local simplification -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

variable [Fintype E]

theorem of_free (h : Free (dual U) p) : Clear U p := by
  intro c x hx sub
  have inside : restrictCoords (ZMod 2) (fiber p c) x ∈ sectionSpace U (fiber p c) :=
    mem_sectionSpace.mpr ⟨x,hx,funext fun i ↦ by_contra fun hn ↦ i.property (sub hn),rfl⟩
  have orth := dual_project (dual U) (fiber p c)
  rw [dual_dual,h c] at orth
  rw [← orth] at inside
  funext i
  by_cases hi : i ∈ fiber p c
  · have pair := mem_dual.mp inside (Pi.single ⟨i,hi⟩ 1) Submodule.mem_top
    simpa [single_dotProduct] using pair
  exact by_contra fun ne ↦ hi (sub ne)

theorem Clear.rank (h : Clear U p) (model : Focus.Model U p) (c : C) :
    finrank (ZMod 2) (project U (fiber p c)) ≤ 2 := by
  have zero : sectionSpace U (fiber p c) = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨x,hx,hz,rfl⟩ := mem_sectionSpace.mp hy
    rw [h c x hx (Pair.mem_onSet.mp (show x ∈ Pair.onSet U (fiber p c) from
      ⟨hx,LinearMap.mem_ker.mpr hz⟩)).2,map_zero]
    exact Submodule.zero_mem _
  rw [← cutOrder_add_finrank_sectionSpace,zero,finrank_bot,add_zero]
  exact model.order c

theorem after_simplifying (h : Clear U p) (model : Focus.Model U p)
    (no : ∀ i, ¬ Repeat U p i) (c : C) :
    (fiber p c).ncard ≤ 3 ∧
    (fiber p c).ncard ≤ finrank (ZMod 2) (project U (fiber p c)) + 1 := by
  have bound := simpleBound _ (simpleCells no c) Set.univ
  rw [Nat.card_coe_set_eq,Set.ncard_univ,Nat.card_coe_set_eq] at bound
  have count := bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (finrank_project_le (project U (fiber p c)) Set.univ))
  have small := h.rank model c
  clear bound
  generalize finrank (ZMod 2) (project U (fiber p c)) = r at *
  interval_cases r <;> omega

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end

/-! # Concentrating the minority color on the intersections of mixed lines -/

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Grid Binary

variable {n : ℕ} {S : Set (Edge n)}

private theorem incident (e : Edge n) : ∃ i j, e ∈ sides (n := n) i j := by
  have adj (i : Fin n) (j : Fin (n+1)) : ∃ k : Fin n, j = k.castSucc ∨ j = k.succ := by
    cases j using Fin.cases with
    | zero => exact ⟨⟨0,Nat.zero_lt_of_lt i.isLt⟩,.inl rfl⟩
    | succ k => exact ⟨k,.inr rfl⟩
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · obtain ⟨k,hk⟩ := adj i j
    exact ⟨i,k,by rcases hk with rfl|rfl <;> simp [sides]⟩
  obtain ⟨k,hk⟩ := adj j i
  exact ⟨k,j,by rcases hk with rfl|rfl <;> simp [sides]⟩

private theorem uniform {i j : Fin n} (pure : ¬ Mixed S i j)
    {e f : Edge n} (he : e ∈ sides i j) (hf : f ∈ sides i j) : e ∈ S ↔ f ∈ S :=
  ⟨fun h ↦ by_contra fun hn ↦ pure ⟨⟨e,he,h⟩,f,hf,hn⟩,
   fun h ↦ by_contra fun hn ↦ pure ⟨⟨f,hf,h⟩,e,he,hn⟩⟩

private theorem off_line (A : Set (Fin n)) (h : Nat.card A < n) : ∃ i, i ∉ A := by
  by_contra! hn
  rw [Set.eq_univ_of_forall hn] at h
  simp at h

theorem minority :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Relations Block Prune in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ n (S : Set (Edge n)), 100 ≤ n → cutOrder (gradient n) S ≤ 10 →
      S.ncard ≤ 1600 ∨ (Sᶜ).ncard ≤ 1600 := by
  classical
  intro n S large cut
  obtain ⟨hr,hc⟩ := mixedLines n S
  obtain ⟨a,ha⟩ := off_line (rows S) (by omega)
  obtain ⟨b,hb⟩ := off_line (cols S) (by omega)
  let f : ↥(rows S) × ↥(cols S) × Fin 4 → Edge n := fun ⟨i,j,k⟩ ↦
    ![Sum.inl (i.val,j.val.castSucc), Sum.inl (i.val,j.val.succ),
      Sum.inr (i.val.castSucc,j.val), Sum.inr (i.val.succ,j.val)] k
  have size : (Set.range f).ncard ≤ 1600 := by
    rw [← Nat.card_coe_set_eq]
    apply (Nat.card_le_card_of_surjective (Set.rangeFactorization f)
      Set.rangeFactorization_surjective).trans
    rw [Nat.card_prod,Nat.card_prod,Nat.card_fin]
    exact Nat.mul_le_mul (show Nat.card (rows S) ≤ 20 by omega)
      (Nat.mul_le_mul_right 4 (show Nat.card (cols S) ≤ 20 by omega))
  have color (e : Edge n) (out : e ∉ Set.range f) : e ∈ S ↔ Sum.inl (a,0) ∈ S := by
    obtain ⟨i,j,he⟩ := incident e
    by_cases hi : i ∈ rows S
    · have hj : j ∉ cols S := by
        intro hit
        apply out
        rcases he with rfl|rfl|rfl|rfl
        · exact ⟨(⟨i,hi⟩,⟨j,hit⟩,0),rfl⟩
        · exact ⟨(⟨i,hi⟩,⟨j,hit⟩,1),rfl⟩
        · exact ⟨(⟨i,hi⟩,⟨j,hit⟩,2),rfl⟩
        exact ⟨(⟨i,hi⟩,⟨j,hit⟩,3),rfl⟩
      exact (uniform (fun h ↦ hj ⟨i,h⟩) he (by simp [sides])).trans
        ((col_color hj i.castSucc).trans (common_color ha hj).symm)
    exact (uniform (fun h ↦ hi ⟨j,h⟩) he (by simp [sides])).trans
      ((row_color hi j.castSucc).trans ((common_color hi hb).trans (common_color ha hb).symm))
  by_cases hit : Sum.inl (a,0) ∈ S
  · right
    exact (Set.ncard_le_ncard (show Sᶜ ⊆ Set.range f from
      fun e he ↦ by_contra fun out ↦ he ((color e out).mpr hit))).trans size
  left
  exact (Set.ncard_le_ncard (show S ⊆ Set.range f from
    fun e he ↦ by_contra fun out ↦ hit ((color e out).mp he))).trans size

end GroupOptimization.DeltaModularIP.Shared.Mosaic

/-! # Restoring a zero coordinate or subdividing a column of an incidence map -/

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Binary Relations Function Pair.CellGraph
open scoped Classical

variable {E V : Type} [Fintype V]

private theorem split_column (x : Bits V) (h : Nat.card (support x) ≤ 2) :
    ∃ v : Bits V, Nat.card (support v) ≤ 1 ∧ Nat.card (support (x - v)) ≤ 1 := by
  by_cases small : Nat.card (support x) ≤ 1
  · exact ⟨0,by simp,by simpa using small⟩
  rw [Nat.card_coe_set_eq] at h small
  obtain ⟨a,ha⟩ := (Set.ncard_pos (support x).toFinite).mp (by omega)
  let v := ({a} : Set V).indicator x
  have sub : support (x - v) ⊆ support x \ {a} := by
    intro b hb
    have ne : b ∉ ({a} : Set V) := fun he ↦
      hb (sub_eq_zero.mpr (Set.indicator_of_mem he x).symm)
    refine ⟨?_,ne⟩
    change x b - v b ≠ 0 at hb
    rwa [show v b = 0 from Set.indicator_of_notMem ne x,sub_zero] at hb
  refine ⟨v,?_,?_⟩
  · rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard Set.support_indicator_subset).trans_eq (Set.ncard_singleton a)
  rw [Nat.card_coe_set_eq]
  apply (Set.ncard_le_ncard sub).trans
  rw [Set.ncard_sdiff_singleton_of_mem ha]
  omega

/-- Adjoin the constraint r and use it to move part of a column to i. -/
private theorem extend (U : Space E) (i : E) (L : Bits E →ₗ[ZMod 2] Bits V)
    (old : ∀ x, restrictCoords (ZMod 2) {i}ᶜ x ∈ project U {i}ᶜ ↔ L x = 0)
    (r : Bits E →ₗ[ZMod 2] ZMod 2) (v : Bits V)
    (vanish : ∀ x ∈ U, r x = 0) (pivot : r (Pi.single i 1) = 1)
    (bound : ∀ k : E, Nat.card (support (L (Pi.single k 1) + r (Pi.single k 1) • v)) +
      (if r (Pi.single k 1) = 0 then 0 else 1) ≤ 2) :
    Incidence U := by
  let g := L + r.smulRight v
  let R : Unit → _ := fun _ ↦ r
  let G : Unit → _ := fun _ ↦ g
  refine ⟨V ⊕ Unit,inferInstance,combine R G,fun k ↦ ?_,?_⟩
  · exact (combine_card R G () (Pi.single k 1) (fun d ne ↦
      (ne (Subsingleton.elim _ _)).elim)).trans (bound k)
  have diff (x y : Bits E) (h : restrictCoords (ZMod 2) {i}ᶜ x =
      restrictCoords (ZMod 2) {i}ᶜ y) : x - y = (x i - y i) • Pi.single i 1 := by
    funext k
    by_cases eq : k = i
    · simp [eq]
    have he : x k = y k := congrFun h ⟨k,eq⟩
    simp [he,eq]
  ext x
  rw [LinearMap.mem_ker,combine_zero]
  simp only [R,G,Fintype.sum_unique,forall_const]
  constructor
  · intro hx
    have zero := (old x).mp ⟨x,hx,rfl⟩
    exact ⟨vanish x hx,by simp [g,zero,vanish x hx]⟩
  rintro ⟨hr,hg⟩
  have zero : L x = 0 := by simpa [g,hr] using hg
  obtain ⟨y,hy,eq⟩ := (old x).mpr zero
  have he := congrArg r (diff x y eq.symm)
  rw [map_sub,hr,vanish y hy,sub_zero,map_smul,pivot,smul_eq_mul,mul_one] at he
  have same := diff x y eq.symm
  rw [← he,zero_smul,sub_eq_zero] at same
  exact same.symm ▸ hy

theorem subdivide :
    open Finset Matrix Module Cap Saturation in
    open Block Grid Prune in
    ∀ {E : Type} [Fintype E] (U : Space E) (i : E),
      ((∀ x ∈ U, x i = 0) ∨ ∃ j, i ≠ j ∧ ∀ x ∈ U, x i = x j) →
      Incidence (project U {i}ᶜ) → Incidence U := by
  rintro E _ U i rule ⟨V,_,M,edge,eq⟩
  let L := M.comp (restrictCoords (ZMod 2) {i}ᶜ)
  have off : L (Pi.single i 1) = 0 := by
    have hz : restrictCoords (ZMod 2) {i}ᶜ (Pi.single i 1) = 0 :=
      funext fun k ↦ Pi.single_eq_of_ne k.property _
    simp [L,hz]
  have old (x) : restrictCoords (ZMod 2) {i}ᶜ x ∈ project U {i}ᶜ ↔ L x = 0 := by
    rw [eq,LinearMap.mem_ker]
    rfl
  have two (k : E) (ne : k ≠ i) : Nat.card (support (L (Pi.single k 1))) ≤ 2 := by
    let j : ↥({i}ᶜ : Set E) := ⟨k,ne⟩
    let : DecidableEq ↥({i}ᶜ : Set E) := Classical.typeDecidableEq _
    have he : restrictCoords (ZMod 2) {i}ᶜ (Pi.single k 1) = Pi.single j 1 := by
      funext t
      change (Pi.single k 1 : Bits E) t.val = _
      simp only [Pi.single_apply,← Subtype.val_inj]
      rfl
    change Nat.card (support (M _)) ≤ 2
    rw [he]
    exact edge j
  rcases rule with vanish | ⟨j,ne,same⟩
  · apply extend U i L old (LinearMap.proj i) 0 vanish (by simp)
    intro k
    by_cases h : k = i
    · simp [h,off]
    simpa [Ne.symm h] using two k h
  obtain ⟨v,left,right⟩ := split_column _ (two j ne.symm)
  apply extend U i L old ((LinearMap.proj i : Bits E →ₗ[ZMod 2] ZMod 2) - LinearMap.proj j) v
    (fun x hx ↦ sub_eq_zero.mpr (same x hx)) (by simp [ne.symm])
  intro k
  by_cases h : k = i
  · simpa [h,off,ne.symm] using Nat.add_le_add_right left 1
  by_cases h' : k = j
  · simpa [h',ne,sub_eq_add_neg] using Nat.add_le_add_right right 1
  simpa [Ne.symm h,Ne.symm h'] using two k h

end GroupOptimization.DeltaModularIP.Shared.Mosaic

/-! # The ranks on the two shores of a cut in a cone -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

theorem rank_pull {S : Set E} (U : Space E) (f : I → E) (hits : ∀ i, f i ∈ S)
    [Fintype E] : finrank (ZMod 2) (Replication.copies U f) ≤ finrank (ZMod 2) (project U S) := by
  let g : I → S := fun i ↦ ⟨f i,hits i⟩
  have eq : Replication.copies U f = (project U S).map (Replication.read (ZMod 2) g) := by
    rw [project,← Submodule.map_comp]
    rfl
  rw [eq]
  exact Submodule.finrank_map_le ..

theorem spoke_rank (S : Set (Cone n)) :
    (Sum.inr ⁻¹' S).ncard ≤ finrank (ZMod 2) (project (cone n) S) := by
  let T : Set (Vertex n) := Sum.inr ⁻¹' S
  let f : T → Cone n := fun i ↦ .inr i.val
  have eq : Replication.copies (cone n) f = ⊤ := by
    apply top_unique
    intro x _
    let y : Bits (Vertex n) := fun i ↦ if h : i ∈ T then x ⟨i,h⟩ else 0
    refine ⟨rays n y,⟨y,rfl⟩,?_⟩
    funext i
    change y i.val = x i
    simp [y,i.property]
  have bound := rank_pull (S := S) (cone n) f (fun i ↦ i.property)
  rw [eq,finrank_top,finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at bound
  exact bound

theorem ordinary_rank (S : Set (Cone n)) :
    finrank (ZMod 2) (project (gradient n) (Sum.inl ⁻¹' S)) ≤
      finrank (ZMod 2) (project (cone n) S) := by
  let f : ↥(Sum.inl ⁻¹' S) → Cone n := fun i ↦ .inl i.val
  have eq : Replication.copies (cone n) f = project (gradient n) (Sum.inl ⁻¹' S) := by
    rw [Replication.copies,project,cone,Grid.gradient,← LinearMap.range_comp,← LinearMap.range_comp]
    rfl
  rw [← eq]
  exact rank_pull _ _ (fun i ↦ i.property)

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end

/-! # A cell can contain few spokes if it contains few ordinary edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

theorem cone_le (n : ℕ) :
    finrank (ZMod 2) (cone n) ≤ finrank (ZMod 2) (gradient n) + 1 := by
  have nul := Faces.nullity n
  have ord := (difference n).finrank_range_add_finrank_ker
  have ray := (rays n).finrank_range_add_finrank_ker
  unfold cone Grid.gradient
  rw [finrank_pi] at ord ray
  omega

theorem split_size (S : Set (I ⊕ J)) [Fintype I] [Fintype J] :
    S.ncard ≤ (Sum.inl ⁻¹' S).ncard + (Sum.inr ⁻¹' S).ncard := by
  have sub : S ⊆ Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
    rintro (i|j) h
    · exact .inl ⟨i,h,rfl⟩
    exact .inr ⟨j,h,rfl⟩
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add Set.ncard_image_le Set.ncard_image_le))

theorem spokeBound :
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ n (S : Set (Cone n)), cutOrder (cone n) S ≤ 2 →
      S.ncard ≤ 2 * (Sum.inl ⁻¹' S).ncard + 3 := by
  intro n S ord
  have total := split_size S
  have spoke := spoke_rank S
  have comp := ordinary_rank Sᶜ
  rw [Set.preimage_compl] at comp
  have compare := cone_le n
  have c := cutOrder_add_finrank (cone n) S
  have cap : finrank (ZMod 2) (project (cone n) S) +
      finrank (ZMod 2) (project (cone n) Sᶜ) ≤
       2 + (finrank (ZMod 2) (gradient n) + 1) := c.symm.le.trans (Nat.add_le_add ord compare)
  have g := cutOrder_add_finrank (gradient n) (Sum.inl ⁻¹' S)
  have bound : finrank (ZMod 2) (project (gradient n) (Sum.inl ⁻¹' S)) ≤
      (Sum.inl ⁻¹' S).ncard := by
    simpa only [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using
      (project (gradient n) (Sum.inl ⁻¹' S)).finrank_le
  omega

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end

/-! # Incidence from the codimensions of the cell projections

Use the private test and public columns of `Pair.localEdges` on the
projected domains. The sum of the public outputs and the list of private
tests are assembled by `Pair.CellGraph.combine`.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Binary Function Module Relations Block Pair.CellGraph
open Relations.Prune (pad pad_mem pad_out)
open scoped Classical

private theorem restore {E : Type} (D : Set E) (x : Bits E) :
    pad D (restrictCoords (ZMod 2) D x) = D.indicator x := by
  funext i
  by_cases hi : i ∈ D
  · rw [Set.indicator_of_mem hi]
    exact pad_mem _ ⟨i,hi⟩
  rw [Set.indicator_of_notMem hi,pad_out _ hi]

theorem localGraph :
    open Finset Matrix Cap Saturation in
    open Grid Prune in
    ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (p : E → C),
      Focus.Model U p →
      (∀ c, (fiber p c).ncard ≤ 3 ∧
        (fiber p c).ncard ≤ finrank (ZMod 2) (project U (fiber p c)) + 1) →
      Incidence U := by
  rintro E C _ _ _ p ⟨V,_,A,f,rfl,cells⟩ bound
  let q := fun c ↦ restrictCoords (ZMod 2) (fiber p c)
  have inside (c) (y) (hy : y ∈ project A (fiber p c)) :
      pad (fiber p c) y ∈ A ∧ support (pad (fiber p c) y) ⊆ fiber p c := by
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
    rw [restore]
    exact ⟨cells.1 {c} _ hx,Set.support_indicator_subset⟩
  choose W size cover using cells.2.2
  have num (c) : Fintype.card (fiber p c) ≤ 3 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (bound c).1
  have codim (c) : Fintype.card (fiber p c) ≤ finrank (ZMod 2) (project A (fiber p c)) + 1 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (bound c).2.trans (Nat.add_le_add_right
      (Submodule.finrank_mono (project_mono inf_le_left _)) _)
  choose r g ker read edge using fun c ↦
    Pair.localEdges (project A (fiber p c)) (f.comp (pad (fiber p c))) (W c)
      (num c) (codim c) (size c)
      (fun y hy ↦ cells.2.1 _ (inside c y hy).1)
      (fun y hy ↦ cover c _ (inside c y hy).1 (inside c y hy).2)
  let u := fun c ↦ (r c).comp (q c)
  let v := fun c ↦ (g c).comp (q c)
  refine ⟨V ⊕ C,inferInstance,combine u v,fun i ↦ ?_,?_⟩
  · apply (combine_card u v (p i) (Pi.single i 1) ?_).trans
    · let _ : DecidableEq ↥(fiber p (p i)) := fun a b ↦ Classical.propDecidable (a = b)
      let j : fiber p (p i) := ⟨i,rfl⟩
      have hit : q (p i) (Pi.single i 1) = Pi.single j 1 := by
        funext t
        simp [q,Pi.single_apply,Subtype.ext_iff,j]
      simp only [u,v,LinearMap.comp_apply,hit]
      exact edge _ j
    intro c ne
    have off : q c (Pi.single i 1) = 0 := by
      funext j
      have diff : j.val ≠ i := fun eq ↦ ne ((show p j.val = c from j.property).symm.trans
        (congrArg p eq))
      simp [q,diff]
    simp [u,v,off]
  ext x
  have privateTests : (∀ c, u c x = 0) ↔ x ∈ A := by
    simp only [u,LinearMap.comp_apply,← LinearMap.mem_ker,← ker]
    constructor
    · intro h
      rw [← splitCells p x]
      apply A.sum_mem
      intro c _
      rw [← restore]
      exact (inside c _ (h c)).1
    exact fun hx c ↦ mem_project.mpr ⟨x,hx,rfl⟩
  rw [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,combine_zero,privateTests]
  apply and_congr_right
  intro hx
  have out (c) : v c x = f ((p ⁻¹' {c}).indicator x) := by
    change g c (q c x) = _
    rw [read c _ (mem_project.mpr ⟨x,hx,rfl⟩),LinearMap.comp_apply]
    exact congrArg f (restore _ _)
  simp_rw [out]
  rw [← map_sum,splitCells]

end GroupOptimization.DeltaModularIP.Shared.Mosaic

/-! # Order bound on the surviving labels of a specified minor -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

open Replication

theorem readOrder :
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (P : Set E) (f : I → E),
      Injective f → (∀ i, f i ∉ P) → ∀ S, cutOrder (pinRead U P f) (f ⁻¹' S) ≤ cutOrder U S := by
  intro E I _ _ U P f inj off S
  let g : I → ↥(Pᶜ : Set E) := fun j ↦ ⟨f j,off j⟩
  have hg : Injective g := fun _ _ h ↦ inj (congrArg Subtype.val h)
  let e := Equiv.ofInjective g hg
  let X : Set ↥(Pᶜ : Set E) := Subtype.val ⁻¹' S
  have he : copies (project (sectionSpace U Pᶜ) (Set.range g)) e = pinRead U P f := by
    rw [pinRead,Replication.copies,project,sectionSpace,project,compl_compl,Replication.copies,
      ← Submodule.map_comp,← Submodule.map_comp]
    rfl
  rw [← he]
  exact (cutOrder_equiv e _ (Subtype.val ⁻¹' X)).le.trans
    ((cutOrder_project_le _ (Set.range g) X).trans (cutOrder_section_le U Pᶜ S))

theorem ordinary {f : Cone n → E} (h : pinRead U P f = cone n) :
    pinRead U P (f ∘ Sum.inl) = gradient n := by
  have eq : pinRead U P (f ∘ Sum.inl) = copies (pinRead U P f) Sum.inl := by
    rw [pinRead,pinRead,copies_comp]
  rw [eq,h,cone,Replication.copies,← LinearMap.range_comp]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end

/-! # The tangle induced by the ordinary edges of a grid minor -/

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Grid Binary

theorem gridTangle :
    open Finset Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Relations Block Prune in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E) (n : ℕ) (f : Edge n → E),
      100 ≤ n → Injective f → (∀ i, f i ∉ P) → pinRead U P f = gradient n →
      Tangle U 10 (small f) := by
  intro E _ U P n f large inj off eq
  have total : 4800 < Nat.card (Edge n) := by
    rw [card_edges]
    exact lt_of_lt_of_le (by decide : 4800 < 2 * (100 * 101))
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul large (Nat.succ_le_succ large)))
  refine ⟨?_,?_,?_⟩
  · intro S order
    have bound := (readOrder U P f inj off S).trans order
    rw [eq] at bound
    have cases := minority n _ large bound
    have sum := Set.ncard_add_ncard_compl (f ⁻¹' S)
    rw [small,small,Set.preimage_compl]
    omega
  · intro X Y Z _ _ _ hx hy hz cover
    have count := (Set.ncard_union_le (f ⁻¹' X ∪ f ⁻¹' Y) (f ⁻¹' Z)).trans
      (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add hx hy)) hz)
    rw [← Set.preimage_union,← Set.preimage_union,cover,Set.preimage_univ,
      Set.ncard_univ] at count
    exact total.not_ge count
  intro i
  apply (Set.ncard_le_one_iff_subsingleton.mpr ?_).trans (by decide : 1 ≤ 1600)
  intro a ha b hb
  exact inj ((show f a = i from ha).trans (show f b = i from hb).symm)

end GroupOptimization.DeltaModularIP.Shared.Mosaic

/-! # A bounded number of marked edges in each cell of either polarity -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

theorem toCells [Fintype E] (r : Regular U) {f : Edge n → E} (many : 100 ≤ n)
    (inj : Injective f) (off : ∀ i, f i ∉ P) (eq : pinRead U P f = gradient n) :
    ∃ (C : Type) (_ : Fintype C) (p : E → C),
      (Focus.Model U p ∨ Focus.Model (dual U) p) ∧
      ∀ c, cutOrder U (fiber p c) ≤ 2 ∧ (fiber (p ∘ f) c).ncard ≤ 1600 := by
  rcases Focus.regularCells U _ r (gridTangle U P n f many inj off eq) with
      ⟨C,_,p,part,model⟩|⟨C,_,p,part,model⟩
  · exact ⟨C,inferInstance,p,.inl model,part⟩
  exact ⟨C,inferInstance,p,.inr model,fun c ↦ ⟨by rw [← cutOrder_dual]; exact (part c).1,
    (part c).2⟩⟩

theorem boundedGrids :
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ), 100 ≤ n → Regular U →
      (HasMinor U (gradient n) → Bounded U (gradient n) 3203) ∧
      (HasMinor U (cone n) → Bounded U (cone n) 3203) := by
  intro E _ U n many reg
  constructor
  · intro minor
    obtain ⟨P,f,inj,off,eq⟩ := (readMinor _ _).mp minor
    obtain ⟨C,_,p,model,part⟩ := toCells reg many inj off eq
    exact ⟨P,f,C,inferInstance,p,inj,off,eq,model,fun c ↦ (part c).2.trans (by decide)⟩
  intro minor
  obtain ⟨P,f,inj,off,eq⟩ := (readMinor _ _).mp minor
  obtain ⟨C,_,p,model,part⟩ := toCells reg many (inj.comp Sum.inl_injective)
    (fun i ↦ off _) (ordinary eq)
  refine ⟨P,f,C,inferInstance,p,inj,off,eq,model,?_⟩
  intro c
  have order := (readOrder U P f inj off (fiber p c)).trans (part c).1
  rw [eq] at order
  have count := spokeBound n (fiber (p ∘ f) c) order
  have bound : (Sum.inl ⁻¹' fiber (p ∘ f) c).ncard ≤ 1600 := (part c).2
  omega

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end

/-! # Keeping an independent pin set and one live mark per cell -/

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Relations Binary Function Grid Block
open scoped Classical

variable {E C I : Type} {U : Space E} {P : Set E} {p : E → C} {f : I → E}

private theorem retained (inj : Injective (p ∘ f)) (away : ∀ i, f i ∉ P) :
    HasMinor (project U (P ∪ Set.range f)) (pinRead U P f) := by
  let S := P ∪ Set.range f
  let a : I → S := fun i ↦ ⟨f i,.inr (Set.mem_range_self i)⟩
  apply (readMinor _ _).mpr
  refine ⟨Subtype.val ⁻¹' P,a,fun i j eq ↦ inj (congrArg (fun x : S ↦ p x.val) eq),
    away,?_⟩
  ext x
  rw [mem_pinRead,mem_pinRead]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,zero,rfl⟩
    exact ⟨y,hy,fun i hi ↦ zero ⟨i,.inl hi⟩ hi,rfl⟩
  rintro ⟨y,hy,zero,rfl⟩
  exact ⟨_,mem_project.mpr ⟨y,hy,rfl⟩,fun i hi ↦ zero i.val hi,rfl⟩

/-- Once the pins have their prescribed values, a pinned word changes
the unique mark in the cell without disturbing those values. -/
private theorem assign (inj : Injective (p ∘ f)) (live : Live (pinRead U P f))
    (full : project U P = ⊤) (c : C) (z : Bits E) :
    ∃ y ∈ U, Set.EqOn y z ((P ∪ Set.range f) ∩ fiber p c) := by
  obtain ⟨y,hy,eq⟩ := mem_project.mp
    (show restrictCoords (ZMod 2) P z ∈ project U P by rw [full]; exact Submodule.mem_top)
  have pins (e) (he : e ∈ P) : y e = z e := congrFun eq ⟨e,he⟩
  by_cases mark : ∃ i, p (f i) = c
  · obtain ⟨i,rfl⟩ := mark
    obtain ⟨w,hw,nz⟩ := live i
    obtain ⟨x,hx,zero,rfl⟩ := mem_pinRead.mp hw
    change x (f i) ≠ 0 at nz
    let b := (z (f i) - y (f i)) / x (f i)
    refine ⟨y + b • x,U.add_mem hy (U.smul_mem _ hx),?_⟩
    rintro e ⟨(he|⟨j,rfl⟩),hc⟩
    · simp [zero e he,pins e he]
    have same : j = i := inj hc
    subst j
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,show b * x (f i) = _ from
      div_mul_cancel₀ _ nz,add_sub_cancel]
  refine ⟨y,hy,?_⟩
  rintro e ⟨(he|⟨j,rfl⟩),hc⟩
  · exact pins e he
  exact (mark ⟨j,hc⟩).elim

theorem freeMarks :
    open Finset Matrix Module Cap Saturation in
    open Prune in
    ∀ {E I C : Type} [Fintype E] [Fintype I] (U : Space E) (X : Space I) (p : E → C),
      Live X → Marking U X p →
        ∃ S : Set E, Free (project U S) (p ∘ Subtype.val) ∧ HasMinor (project U S) X := by
  rintro E I C _ _ U X p live ⟨D,f,inj,away,eq⟩
  obtain ⟨P,sub,_,span,ind⟩ := rank_extend U ∅ D
  rw [Set.empty_union,Set.empty_union] at span
  rw [Set.empty_union,rank_empty,zero_add] at ind
  have full : project U P = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact ind
  have same : pinRead U P f = X := by
    change Replication.copies (center U P) f = X
    rw [center_eq_of_rank sub span]
    exact eq
  rw [← same] at live ⊢
  let S := P ∪ Set.range f
  refine ⟨S,?_,retained inj (fun i hi ↦ away i (sub hi))⟩
  intro c
  let T := fiber (p ∘ (Subtype.val : S → E)) c
  let a : T → E := fun i ↦ i.val.val
  have mono : Injective a := Subtype.val_injective.comp Subtype.val_injective
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨y,hy,agree⟩ := assign inj live full c (Function.extend a x 0)
  refine mem_project.mpr ⟨_,mem_project.mpr ⟨y,hy,rfl⟩,?_⟩
  exact funext fun i ↦ (agree (show a i ∈ S ∩ fiber p c from
    ⟨i.val.property,i.property⟩)).trans (mono.extend_apply x 0 i)

end GroupOptimization.DeltaModularIP.Shared.Mosaic

/-! # Reading a binary edge kernel by vertex potentials -/

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Relations Binary Matrix Function
open scoped Classical

/-- Grounding at the extra vertex gives both ends of a singleton column
and allows the zero column to be a loop. -/
private theorem endpoints {V : Type} [Fintype V] (x : Bits V)
    (small : Nat.card (support x) ≤ 2) :
    ∃ a b : Option V, ∀ y : Bits (Option V),
      x ⬝ᵥ (fun i ↦ y (some i) + y none) = y a + y b := by
  rw [Nat.card_coe_set_eq] at small
  interval_cases size : (support x).ncard
  · have eq : x = 0 := bits_equal (by rw [(Set.ncard_eq_zero).mp size]; simp)
    exact ⟨none,none,fun y ↦ by rw [eq,zero_dotProduct,double_zero]⟩
  · obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp size
    have eq : x = Pi.single i 1 := by
      apply bits_equal
      rw [hi]
      ext j
      by_cases h : j = i <;> simp [h]
    exact ⟨some i,none,fun y ↦ by rw [eq,single_dotProduct,one_mul]⟩
  obtain ⟨i,j,ne,supp⟩ := Set.ncard_eq_two.mp size
  have eq : x = pair i j := bits_equal (supp.trans (support_pair ne).symm)
  refine ⟨some i,some j,fun y ↦ ?_⟩
  rw [eq,pair,add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul,
    add_add_add_comm,double_zero,add_zero]

theorem graphOfIncidence :
    open Finset Module Cap Saturation in
    open Block Grid Prune in
    ∀ {E : Type} [Fintype E] (U : Space E), Incidence U → Clique.Graphical (dual U) := by
  rintro E _ U ⟨V,_,g,edges,rfl⟩
  choose a b read using fun e ↦ endpoints _ (edges e)
  refine ⟨Option V,inferInstance,a,b,le_antisymm ?_ ?_⟩
  · intro x hx
    let l := dotProductBilin (ZMod 2) (ZMod 2) x
    have kill (z) (_ : z ∈ (⊤ : Space E)) (zero : g z = 0) : l z = 0 :=
      (dotProduct_comm x z).trans (mem_dual.mp hx z (LinearMap.mem_ker.mpr zero))
    obtain ⟨y,hy⟩ := Clique.Scalar.potential kill
    let p : Bits (Option V) := fun i ↦ i.elim 0 y
    refine ⟨p,?_⟩
    funext e
    change p (a e) + p (b e) = x e
    have eq : x ⬝ᵥ Pi.single e 1 = g (Pi.single e 1) ⬝ᵥ y := hy _ Submodule.mem_top
    rw [dotProduct_single,mul_one] at eq
    rw [← read e p,eq]
    simp [p]
  rintro _ ⟨y,rfl⟩
  let p : Bits V := fun i ↦ y (some i) + y none
  let l := (dotProductBilin (ZMod 2) (ZMod 2) p).comp g
  have kill (z) (_ : z ∈ (⊤ : Space E)) (zero : (LinearMap.id : Bits E →ₗ[ZMod 2] Bits E) z = 0) :
      l z = 0 := by
    change z = 0 at zero
    rw [zero,map_zero]
  obtain ⟨x,hx⟩ := Clique.Scalar.potential kill
  have eq (z) : z ⬝ᵥ x = g z ⬝ᵥ p := (hx z Submodule.mem_top).symm.trans (dotProduct_comm _ _)
  have same : Clique.cuts a b y = x := by
    funext e
    have h := (eq (Pi.single e 1)).trans (read e y)
    rw [single_dotProduct,one_mul] at h
    exact h.symm
  rw [same]
  exact mem_dual.mpr fun z hz ↦ by rw [eq z,LinearMap.mem_ker.mp hz,zero_dotProduct]

end GroupOptimization.DeltaModularIP.Shared.Mosaic

/-! # Series extensions recover arbitrary independent cells -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

theorem incidence [Fintype E] [Fintype C] (h : Clear U p) (model : Focus.Model U p) :
    Incidence U := by
  induction hn : Fintype.card E using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases simple : ∀ i, ¬ Repeat U p i
    · exact localGraph U p model (after_simplifying h model simple)
    push Not at simple
    obtain ⟨i,rep⟩ := simple
    have lt : Fintype.card ↥({i}ᶜ : Set E) < n :=
      hn ▸ Fintype.card_subtype_lt (x := i) (by simp)
    apply subdivide U i (rep.imp_right (fun ⟨j,ne,_,eq⟩ ↦ ⟨j,ne,eq⟩))
    exact ih _ lt (h.shrink rep) (keep model _) rfl

theorem independentCells :
    ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (p : E → C),
      Focus.Model U p → Free (dual U) p → Incidence U :=
  fun _ _ model free ↦ incidence (of_free free) model

theorem graphicMarks :
    ∀ {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
      (U : Space E) (X : Space I) (p : E → C),
      Live X → Marking U X p → (Focus.Model U p ∨ Focus.Model (dual U) p) → GraphicProjection U X := by
  intro E I C _ _ _ U X p live marks cells
  obtain ⟨S,free,minor⟩ := freeMarks U X p live marks
  refine ⟨S,minor,?_⟩
  rcases cells with pos | neg
  · exact .inr (graphOfIncidence _ (fullCells _ _ (keep pos S) free))
  have model := (projectCells _ _ neg S).2
  rw [← dual_project] at model
  have opp := graphOfIncidence _ (independentCells _ _ model (by rwa [dual_dual]))
  rw [dual_dual] at opp
  exact .inl opp

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end

/-! # Grid and cone minors with interchangeable copies of every label -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic.Expand

open Grid Prune Relations Function Replication

variable {m d : ℕ}

theorem grid (m d : ℕ) : HasMinor (gradient (size m d)) (expansion (gradient m) d) := by
  refine (readMinor _ _).mpr ⟨pins m d,edge,edge_inj,edge_out,?_⟩
  ext x
  rw [mem_pinRead,expansion,mem_copies]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,zero,rfl⟩
    exact ⟨_,⟨sample u,rfl⟩,funext fun t ↦ (agree zero t.1 t.2).symm⟩
  rintro ⟨_,⟨z,rfl⟩,rfl⟩
  obtain ⟨u,zero,rfl⟩ := lift d z
  exact ⟨_,⟨u,rfl⟩,zero,funext fun t ↦ agree zero t.1 t.2⟩

def label : Cone m × Fin d → Cone (size m d)
  | (.inl e,a) => .inl (edge (e,a))
  | (.inr v,a) => .inr (spoke (v,a))

theorem label_inj : Injective (label (m := m) (d := d)) := by
  rintro ⟨e|v,a⟩ ⟨f|w,b⟩ eq
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (edge_inj (Sum.inl.inj eq))
    rfl
  · cases eq
  · cases eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (spoke_inj (Sum.inr.inj eq))
  rfl

theorem read_label {u : Bits (Vertex (size m d))}
    (zero : ∀ e ∈ pins m d, difference _ u e = 0) (t : Cone m × Fin d) :
    rays _ u (label t) = rays m (sample u) t.1 := by
  rcases t with ⟨e|v,a⟩
  · exact agree zero e a
  exact constant zero v.1 v.2 (lane a) 0

theorem grounded (m d : ℕ) : HasMinor (cone (size m d)) (expansion (cone m) d) := by
  refine (readMinor _ _).mpr ⟨Sum.inl '' pins m d,label,label_inj,?_,?_⟩
  · rintro ⟨e|v,a⟩ ⟨i,hi,eq⟩
    · exact edge_out (e,a) ((Sum.inl.inj eq) ▸ hi)
    cases eq
  ext x
  rw [mem_pinRead,expansion,mem_copies]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,zero,rfl⟩
    have flat : ∀ e ∈ pins m d, difference _ u e = 0 := fun e he ↦ zero _ ⟨e,he,rfl⟩
    exact ⟨_,⟨sample u,rfl⟩,funext fun t ↦ (read_label flat t).symm⟩
  rintro ⟨_,⟨z,rfl⟩,rfl⟩
  obtain ⟨u,zero,rfl⟩ := lift d z
  refine ⟨_,⟨u,rfl⟩,?_,funext (read_label zero)⟩
  rintro _ ⟨e,he,rfl⟩
  exact zero e he

end GroupOptimization.DeltaModularIP.Shared.Mosaic.Expand

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

theorem expandGrids :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Block Grid Prune in
    ∀ m d : ℕ, ∃ n : ℕ, 100 ≤ n ∧ HasMinor (gradient n) (expansion (gradient m) d) ∧
      HasMinor (cone n) (expansion (cone m) d) := by
  intro m d
  exact ⟨Expand.size m d,by unfold Expand.size; omega,Expand.grid m d,Expand.grounded m d⟩

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end

/-! # Selecting one representative of each label in distinct cells -/

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Function Grid Block Replication
open scoped Classical

private theorem fresh {I C : Type} [Fintype I] {b d : ℕ} {tag : I × Fin d → C}
    (small : ∀ c, (fiber tag c).ncard ≤ b) (many : Fintype.card I * b < d)
    (a : I → Fin d) (i : I) : ∃ k, ∀ j, tag (i,k) ≠ tag (j,a j) := by
  let bad (j : I) := (fiber tag (tag (j,a j))).toFinset
  have bound (j : I) (_ : j ∈ univ) : (bad j).card ≤ b := by
    rw [← Set.ncard_coe_finset]
    simpa [bad] using small (tag (j,a j))
  by_contra! all
  have sub : (univ : Finset (Fin d)).image (Prod.mk i) ⊆ univ.biUnion bad := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,eq⟩ := all k
    exact mem_biUnion.mpr ⟨j,mem_univ _,Set.mem_toFinset.mpr eq⟩
  have le := (card_le_card sub).trans (card_biUnion_le_card_mul _ bad b bound)
  rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    card_univ,Fintype.card_fin,card_univ] at le
  exact many.not_ge le

theorem spread :
    open Matrix Module Binary Cap Saturation in
    open Relations Prune in
    ∀ {I C : Type} [Fintype I] (b d : ℕ) (tag : I × Fin d → C),
      (∀ c, (fiber tag c).ncard ≤ b) → Fintype.card I * b < d →
      ∃ a : I → Fin d, Injective (fun i ↦ tag (i,a i)) := by
  intro I C _ b d tag small many
  suffices pick : ∀ S : Set I, ∃ a : I → Fin d, Set.InjOn (fun i ↦ tag (i,a i)) S by
    obtain ⟨a,inj⟩ := pick Set.univ
    exact ⟨a,fun _ _ eq ↦ inj (Set.mem_univ _) (Set.mem_univ _) eq⟩
  intro S
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => exact ⟨fun _ ↦ ⟨0,(Nat.zero_le _).trans_lt many⟩,Set.injOn_empty _⟩
  | @insert i S out _ ih =>
    obtain ⟨a,inj⟩ := ih
    obtain ⟨k,unused⟩ := fresh small many a i
    have unchanged (j) (hj : j ∈ S) : update a i k j = a j :=
      update_of_ne (fun eq : j = i ↦ out (eq ▸ hj)) _ _
    refine ⟨update a i k,?_⟩
    rintro x (rfl|hx) y (rfl|hy) eq <;> dsimp only at eq
    · rfl
    · rw [update_self,unchanged _ hy] at eq
      exact (unused _ eq).elim
    · rw [update_self,unchanged _ hx] at eq
      exact (unused _ eq.symm).elim
    rw [unchanged _ hx,unchanged _ hy] at eq
    exact inj hx hy eq

theorem thinMarks :
    open Matrix Module Binary Cap Saturation in
    open Relations Prune in
    ∀ {E I C : Type} [Fintype E] [Fintype I] (U : Space E) (X : Space I) (p : E → C) (b d : ℕ),
      HasMinor U (expansion X d) → (∀ c, (fiber p c).ncard ≤ b) →
      Fintype.card I * b < d → Marking U X p := by
  intro E I C _ _ U X p b d minor cells many
  obtain ⟨P,l,inj,off,read⟩ := (readMinor _ _).mp minor
  have small (c : C) : (fiber (p ∘ l) c).ncard ≤ b :=
    (Set.ncard_le_ncard_of_injOn l (fun _ h ↦ h) inj.injOn).trans (cells c)
  obtain ⟨a,separate⟩ := spread b d (p ∘ l) small many
  let select := fun i ↦ (i,a i)
  refine ⟨P,l ∘ select,separate,fun i ↦ off _,?_⟩
  have eq : pinRead U P (l ∘ select) = copies (pinRead U P l) select :=
    (copies_comp _ l select).symm
  rw [eq,read,expansion]
  exact copies_leftInverse X (fun _ ↦ rfl)

end GroupOptimization.DeltaModularIP.Shared.Mosaic

/-! # Passing from many interchangeable labels to free cells -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

theorem Marking.lift {p' : M → C} (h : Marking Z X p') {l : M → E}
    (tag : p' = p ∘ l) (inj : Injective l) (off : ∀ i, l i ∉ P) (eq : pinRead U P l = Z) :
    Marking U X p := by
  obtain ⟨Q,g,mono,avoid,rfl⟩ := h
  subst p'
  refine ⟨P ∪ l '' Q,l ∘ g,mono,?_,?_⟩
  · rintro i (hit|⟨j,hj,same⟩)
    · exact off _ hit
    exact avoid i (inj same ▸ hj)
  subst Z
  ext x
  rw [mem_pinRead,mem_pinRead]
  constructor
  · rintro ⟨y,hy,zero,rfl⟩
    exact ⟨y ∘ l,mem_pinRead.mpr ⟨y,hy,fun i hi ↦ zero i (.inl hi),rfl⟩,
      fun j hj ↦ zero _ (.inr ⟨j,hj,rfl⟩),rfl⟩
  rintro ⟨z,hz,pin,rfl⟩
  obtain ⟨y,hy,zero,rfl⟩ := mem_pinRead.mp hz
  refine ⟨y,hy,?_,rfl⟩
  rintro i (hi|⟨j,hj,rfl⟩)
  · exact zero i hi
  exact pin j hj

theorem markedReduction :
    open Triangular in
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (U : Space E) (Z : Space M) (X : Space I) (b d : ℕ),
      Bounded U Z b → Live X → HasMinor Z (expansion X d) →
      Fintype.card I * b < d → GraphicProjection U X := by
  rintro E M I _ _ _ U Z X b d ⟨P,l,C,_,p,inj,off,eq,cells,bound⟩ live minor D
  have marks := thinMarks Z X _ b d minor bound D
  exact graphicMarks _ _ _ live (marks.lift rfl inj off eq) cells

theorem live_gradient (m : ℕ) : Live (gradient m) := by
  rintro (⟨i,j⟩|⟨i,j⟩)
  · let x : Bits (Vertex m) := Pi.single (i.castSucc,j) 1
    refine ⟨_,⟨x,rfl⟩,?_⟩
    change x (i.castSucc,j) - x (i.succ,j) ≠ 0
    simp [x,Fin.castSucc_lt_succ.ne']
  let x : Bits (Vertex m) := Pi.single (i,j.castSucc) 1
  refine ⟨_,⟨x,rfl⟩,?_⟩
  change x (i,j.castSucc) - x (i,j.succ) ≠ 0
  simp [x,Fin.castSucc_lt_succ.ne']

theorem live_cone (m : ℕ) : Live (cone m) := by
  rintro (e|i)
  · obtain ⟨_,⟨x,rfl⟩,nz⟩ := live_gradient m e
    exact ⟨_,⟨x,rfl⟩,nz⟩
  exact ⟨_,⟨1,rfl⟩,one_ne_zero⟩

theorem regularGrids :
    open Triangular in
    ∀ m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E), Regular U →
      (HasMinor U (gradient n) → GraphicProjection U (gradient m)) ∧
      (HasMinor U (cone n) → GraphicProjection U (cone m)) := by
  intro m
  let d := Fintype.card (Edge m) * 3203 + Fintype.card (Cone m) * 3203 + 1
  obtain ⟨n,many,plain,apex⟩ := expandGrids m d
  refine ⟨n,?_⟩
  intro E _ U reg
  obtain ⟨first,second⟩ := boundedGrids U n many reg
  exact ⟨fun h ↦ markedReduction _ _ _ _ _ (first h) (live_gradient m) plain (by unfold d; omega),
    fun h ↦ markedReduction _ _ _ _ _ (second h) (live_cone m) apex (by unfold d; omega)⟩

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end

/-! # A nine-edge minor of the cone over a two-by-two grid -/

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Grid Binary Prune Relations Function Replication

theorem cone_minor {m n : ℕ} (le : m ≤ n) : HasMinor (cone n) (cone m) := by
  let a := Fin.castLE le
  let b := Fin.castLE (Nat.succ_le_succ le)
  have ia : Injective a := fun _ _ eq ↦ Fin.ext (congrArg (Fin.val (n := n)) eq)
  have ib : Injective b := fun _ _ eq ↦ Fin.ext (congrArg (Fin.val (n := n+1)) eq)
  let v : Vertex m → Vertex n := Prod.map b b
  let e : Edge m → Edge n := Sum.map (Prod.map a b) (Prod.map b a)
  let f := Sum.map e v
  have iv : Injective v := ib.prodMap ib
  have inj : Injective f := ((ia.prodMap ib).sumMap (ib.prodMap ia)).sumMap iv
  have read_edge (p : Bits (Vertex n)) :
      read (ZMod 2) f (rays n p) = rays m (p ∘ v) := by
    funext i
    rcases i with (_|_)|_ <;> rfl
  have eq : copies (cone n) f = cone m := by
    ext x
    constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨_,(read_edge p).symm⟩
    rintro ⟨p,rfl⟩
    have ext : Function.extend v p 0 ∘ v = p := funext (iv.extend_apply p 0)
    exact ⟨_,⟨Function.extend v p 0,rfl⟩,by rw [read_edge,ext]⟩
  rw [← eq]
  exact (Minor.refl (U := cone n)).has.read_inj inj

namespace Contraction

/-- Contract both horizontal edges in each of the two outer rows. -/
def pins : Set (Cone 2) := {e | ∃ i j, i ≠ 1 ∧ e = .inl (.inr (i,j))}

def label (e : Nine) : Cone 2 :=
  Fin.cases (.inr (1,e.2)) (fun i ↦ .inl (.inl (i,e.2))) e.1

theorem inj : Injective label := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  cases i using Fin.cases <;> cases k using Fin.cases <;> simp [label]

theorem off (e : Nine) : label e ∉ pins := by
  obtain ⟨i,j⟩ := e
  rintro ⟨u,v,_,eq⟩
  cases i using Fin.cases <;> simp [label] at eq

def prices (p : Bits (Vertex 2)) : Bits (Fin 2 ⊕ Fin 3) :=
  Sum.elim ![p (0,0),p (2,0)] (fun j ↦ p (1,j))

theorem read_prices (p : Bits (Vertex 2)) (pin : ∀ e ∈ pins, rays 2 p e = 0) :
    rays 2 p ∘ label = across (prices p) := by
  have flat (i : Fin 3) (hi : i ≠ 1) (j : Fin 3) : p (i,j) = p (i,0) := by
    have step (k : Fin 2) : p (i,k.castSucc) = p (i,k.succ) :=
      sub_eq_zero.mp (pin _ ⟨i,k,hi,rfl⟩)
    fin_cases j
    · rfl
    · exact (step 0).symm
    exact ((step 0).trans (step 1)).symm
  funext ⟨i,j⟩
  fin_cases i
  · exact (sub_zero (p (1,j))).symm
  · change p (0,j) - p (1,j) = p (1,j) - p (0,0)
    rw [flat 0 (by decide)]
    exact (by decide : ∀ a b : ZMod 2, a - b = b - a) _ _
  change p (1,j) - p (2,j) = p (1,j) - p (2,0)
  rw [flat 2 (by decide)]

theorem contract : HasMinor (cone 2) nine := by
  refine (readMinor _ _).mpr ⟨pins,label,inj,off,?_⟩
  ext x
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨p,rfl⟩,pin,rfl⟩
    exact ⟨_,(read_prices p pin).symm⟩
  rintro ⟨y,rfl⟩
  let p : Bits (Vertex 2) := fun v ↦ ![y (.inl 0),y (.inr v.2),y (.inl 1)] v.1
  have pin : ∀ e ∈ pins, rays 2 p e = 0 := by
    rintro _ ⟨i,j,ne,rfl⟩
    change p (i,j.castSucc) - p (i,j.succ) = 0
    fin_cases i <;> simp [p] at ne ⊢
  have eq : prices p = y := by
    funext i
    rcases i with i|j
    · fin_cases i <;> rfl
    rfl
  exact ⟨_,⟨p,rfl⟩,pin,(read_prices p pin).trans (congrArg across eq)⟩

end Contraction

theorem nineMinor :
    open Finset Matrix Module Cap Saturation in
    open scoped Classical in
    open Block in
    ∀ n, 2 ≤ n → HasMinor (cone n) nine := fun _ le ↦ (cone_minor le).trans Contraction.contract

end GroupOptimization.DeltaModularIP.Shared.Mosaic

/-! # A coordinate minor of a graphic space is graphic -/

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Grid Clique Relations
open scoped Classical

/-- Represent each quotient vertex by its values under all potentials
that respect the pins. These signatures identify the two ends of every
pinned edge, and each admissible potential is a coordinate evaluation. -/
theorem graphicMinor :
    open Finset Matrix Module Binary Function Cap Saturation in
    open Block Prune in
    ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (X : Space I),
      Clique.Graphical U → HasMinor U X → Clique.Graphical X := by
  rintro E I _ _ _ X ⟨V,_,a,b,rfl⟩ minor
  obtain ⟨P,f,_,_,rfl⟩ := (readMinor _ _).mp minor
  let D := {u : Bits V // ∀ i ∈ P, cuts a b u i = 0}
  let q : V → Bits D := fun v u ↦ u.val v
  have same (i) (hi : i ∈ P) : q (a i) = q (b i) := by
    funext u
    exact (by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) _ _ (u.property i hi)
  refine ⟨Bits D,inferInstance,q ∘ a ∘ f,q ∘ b ∘ f,?_⟩
  ext x
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,zero,rfl⟩
    exact ⟨fun v ↦ v (⟨u,zero⟩ : D),rfl⟩
  rintro ⟨g,rfl⟩
  refine ⟨_,⟨g ∘ q,rfl⟩,?_,rfl⟩
  intro i hi
  change g (q (a i)) + g (q (b i)) = 0
  rw [same i hi,CharTwo.add_self_eq_zero]

end GroupOptimization.DeltaModularIP.Shared.Mosaic

/-! # Ruling out a circulation representation in the presence of a cone -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

theorem excludeNine :
    ¬ Clique.Graphical (dual nine) := by
  intro graph
  have rank : finrank (ZMod 2) nine ≤ 5 := by
    have r := across.finrank_range_add_finrank_ker
    rw [finrank_pi,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at r
    unfold nine
    omega
  have size : Fintype.card Nine = 9 := by simp [Nine]
  have eq : finrank (ZMod 2) nine + finrank (ZMod 2) (dual nine) = 9 :=
    (finrank_add_finrank_dual nine).trans size
  have ge : 4 ≤ finrank (ZMod 2) (dual nine) := by omega
  have bound : 4 * (finrank (ZMod 2) (dual nine) + 1) ≤ 2 * 9 :=
    (degreeBound _ 4 graph (lt_of_lt_of_le (by decide : 0 < 4) ge) fourWeight).trans_eq
      (congrArg (2 * ·) size)
  omega

theorem forceCone :
    ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ),
      2 ≤ n → HasMinor U (cone n) → ¬ Clique.Graphical (dual U) := by
  intro E _ U n many minor graph
  exact excludeNine (graphicMinor _ _ graph (minor.trans (nineMinor n many)).dual)

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end
