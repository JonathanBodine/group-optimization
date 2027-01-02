import GroupOptimization.DeltaModularIP.Shared.Mark.Bond
import GroupOptimization.DeltaModularIP.Shared.Wing.Boundary

/-! # Internal representatives for designated wings

Clearing the private entries leaves a rank-two projection. Two basis
coordinates and an internal representative of their sum give a triangle.
Every original label on this shore then reads zero or a triangle entry.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Block Wing Module
open scoped Classical

namespace Representatives

theorem formulas {ι : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {D : Set ι} {e : Fin 3 → ι} (h : ReadsAll B D e) (i : ι) (hi : i ∈ D) :
    (∀ x ∈ B, x i = 0) ∨ ∃ j, ∀ x ∈ B, x i = x (e j) :=
  Port.reads_triangle h.2.1 (LinearMap.proj i) (fun x hx hz ↦ h.2.2 x hx hz i hi)

variable {ι : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}

theorem pair (rank : finrank (ZMod 2) (project B D) = 2) :
    ∃ i ∈ D, ∃ j ∈ D,
      (∀ a b : ZMod 2, ∃ x ∈ B, x i = a ∧ x j = b) ∧
      ∀ x ∈ B, x i = 0 → x j = 0 → ∀ k ∈ D, x k = 0 := by
  obtain ⟨J,_,basis⟩ := choose_eq (project B D) Set.univ
  have size := basis.card
  have sub : project B D ≤ LinearMap.ker (restrictCoords (ZMod 2) (Set.univ : Set D)ᶜ) :=
    fun _ _ ↦ LinearMap.mem_ker.mpr (funext fun i ↦ (i.property (Set.mem_univ _)).elim)
  rw [Set.univ_inter,finrank_sectionSpace_eq_finrank_inf_ker,inf_eq_left.mpr sub,
    rank,Nat.card_coe_set_eq] at size
  obtain ⟨i,j,ne,rfl⟩ := Set.ncard_eq_two.mp size
  refine ⟨i,i.property,j,j.property,?_,?_⟩
  · intro a b
    obtain ⟨y,hy,_,val⟩ := (basis (fun t ↦ if t = i then a else b)).exists
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
    refine ⟨x,hx,?_,?_⟩
    · simpa using val i (by simp)
    simpa [ne.symm] using val j (by simp)
  intro x hx xi xj k hk
  have zero : restrictCoords (ZMod 2) D x = 0 := by
    refine (basis 0).unique
      ⟨mem_project.mpr ⟨x,hx,rfl⟩,Set.subset_univ _,?_⟩
      ⟨Submodule.zero_mem _,Set.subset_univ _,fun _ _ ↦ rfl⟩
    rintro t ⟨_,ht⟩
    rcases (show t = i ∨ t = j from ht) with rfl | rfl
    · exact xi
    exact xj
  exact congrFun zero ⟨k,hk⟩

theorem internal (rank : finrank (ZMod 2) (project B D) = 2)
    (supplies : Shows B D D) : ∃ e, ReadsAll B D e := by
  obtain ⟨i,hi,j,hj,attain,read⟩ := pair rank
  obtain ⟨x,hx,xi,xj⟩ := attain 1 0
  obtain ⟨y,hy,yi,yj⟩ := attain 0 1
  have diff : x i ≠ x j := by simp [xi,xj]
  obtain ⟨k,hk,sum⟩ := supplies.sums i hi j hj ⟨x,hx,diff⟩
  have ij : i ≠ j := fun eq ↦ diff (congrArg x eq)
  have ik : i ≠ k := fun eq ↦ by simpa [sum y hy,yi,yj] using congrArg y eq
  have jk : j ≠ k := fun eq ↦ by simpa [sum x hx,xi,xj] using congrArg x eq
  refine ⟨![i,j,k],?_,⟨?_,?_⟩,fun w hw zero ↦ read w hw (zero 0) (zero 1)⟩
  · intro a
    fin_cases a <;> assumption
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [ij,ik,jk,ij.symm,ik.symm,jk.symm]
  intro a b c
  change (∃ w ∈ B, w i = a ∧ w j = b ∧ w k = c) ↔ c = a + b
  constructor
  · rintro ⟨w,hw,rfl,rfl,rfl⟩
    exact sum w hw
  rintro rfl
  obtain ⟨w,hw,wi,wj⟩ := attain a b
  exact ⟨w,hw,wi,wj,by rw [sum w hw,wi,wj]⟩

end Representatives

theorem represent :
    open Finset Matrix Function in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (P : Set ι → Prop) (p : ι → C) (I : Set ι) (M : Finset C),
      ThreeConnected B → System B P p I → (∀ c ∈ M, BadWing B (fiber p c)) →
        ∃ e : ↥M → Fin 3 → ι, Separated e univ ∧
          ∀ c : ↥M, ReadsAll (center B I) (fiber p c.val) (e c) := by
  intro ι C _ _ B P p I M hc sys bad
  have each (c : ↥M) : ∃ e, ReadsAll (center B I) (fiber p c.val) e :=
    Representatives.internal ((sys.pins.fiber_rank c.val).trans (bad _ c.property).1)
      (suppliers B P p I hc sys c.val (bad _ c.property))
  choose e he using each
  refine ⟨e,?_,he⟩
  intro c _ d _ ne i j eq
  have left : p (e c i) = c.val := (he c).1 i
  have right : p (e d j) = d.val := (he d).1 j
  exact ne (Subtype.ext (left.symm.trans ((congrArg p eq).trans right)))

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Shrinking an order-two shore

Private pins make the exterior determine the entire word. It then
suffices to retain coordinates spanning the two remaining directions.
A large shore supplies a triangle internally. On a triple an exterior
witness supplies the sum of the two labels kept after pinning.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Block Wing Module Majorities
open scoped Classical

namespace Shrinking

variable {ι : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {X H Q : Set ι}

theorem triangle_sums {e : Fin 3 → ι} (tri : Triangle B e) (sub : Set.range e ⊆ Q) :
    Sums B (Set.range e) Q := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ⟨x,hx,ne⟩
  let p : ι → ((ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) := LinearMap.proj
  let g := p (e i) + p (e j)
  have reads (y) (_ : y ∈ B) (hz : ∀ k, y (e k) = 0) : g y = 0 := by
    change y (e i) + y (e j) = 0
    rw [hz,hz,zero_add]
  rcases Port.reads_triangle tri g reads with zero | ⟨k,hk⟩
  · exact (ne ((by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ (zero x hx))).elim
  exact ⟨e k,sub ⟨k,rfl⟩,fun y hy ↦ (hk y hy).symm⟩

variable [Fintype ι]

theorem active (cut : cutOrder B X = 2) (rank : 2 < rk B X) (size : 3 ≤ Nat.card X) :
    Active B X := by
  have := cutOrder_add_finrank_sectionSpace B X
  unfold rk at rank
  exact ⟨size,cut,by omega⟩

theorem pinned_rank (cut : cutOrder B X = 2) (sub : H ⊆ X) (pin : Private B X H) :
    rk (center B H) X = 2 := by
  obtain ⟨P,rfl⟩ := Chart.of_private sub pin
  exact P.rank.trans cut

theorem holds (cut : cutOrder B X = 2) (sub : H ⊆ X) (pin : Private B X H)
    (knows : Knows (center B H) Q X) : Holds B X Q H 2 := by
  have exterior : Knows B (Xᶜ ∪ H) ((Q ∪ Xᶜ) ∪ H) := by
    intro x hx zero i _
    have supp : Function.support x ⊆ X :=
      fun j hj ↦ by_contra fun h ↦ hj (zero _ (.inl h))
    have eq : x = 0 := (pin 0).unique
      ⟨hx,supp,fun j hj ↦ zero j (.inr hj.2)⟩
      ⟨B.zero_mem,by simp,fun _ _ ↦ rfl⟩
    exact congrFun eq i
  have lo : 2 ≤ rk (center B H) Q := (pinned_rank cut sub pin).symm.trans_le knows.rank
  unfold Holds
  rw [← Outside.pin_rank B H Q]
  exact Nat.add_le_add (Nat.add_le_add_right lo _) exterior.rank

end Shrinking

theorem shrinkLarge :
    open Finset Matrix Function in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι),
      ThreeConnected B → cutOrder B X = 2 → 2 < rk B X → 4 ≤ Nat.card X →
        ∃ Q H, Q ⊆ X ∧ ¬ X ⊆ Q ∧ H ⊆ X \ Q ∧ Holds B X Q H 2 ∧
          Sums (center B H) Q (Q ∪ Xᶜ) := by
  intro ι _ B X hc cut rank size
  have act := Shrinking.active cut rank (by omega)
  obtain ⟨H,sub,pin,shows⟩ := exposure B X hc act size
  obtain ⟨e,all⟩ := Representatives.internal (B := center B H) (D := X)
    (Shrinking.pinned_rank cut sub pin) shows
  refine ⟨Set.range e,H,Set.range_subset_iff.mpr all.1,?_,?_,
    Shrinking.holds cut sub pin ?_,Shrinking.triangle_sums all.2.1 Set.subset_union_left⟩
  · intro cover
    have h := Set.ncard_le_ncard cover
    rw [Set.ncard_range_of_injective all.2.1.1,Nat.card_fin] at h
    rw [Nat.card_coe_set_eq] at size
    omega
  · intro i hi
    refine ⟨sub hi,?_⟩
    rintro ⟨j,rfl⟩
    obtain ⟨x,hx,ne⟩ := Distinct.live all.2.1 j
    exact ne (congrFun (LinearMap.mem_ker.mp hx.2) ⟨_,hi⟩)
  exact fun x hx zero ↦ all.2.2 x hx (fun j ↦ zero _ ⟨j,rfl⟩)

theorem shrinkTriple :
    open Finset Matrix Function in
    ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι),
      ThreeConnected B → cutOrder B X = 2 → 2 < rk B X → Nat.card X = 3 →
      (∃ a, Witness B X a) →
        ∃ Q H, Q ⊆ X ∧ ¬ X ⊆ Q ∧ H ⊆ X \ Q ∧ Holds B X Q H 2 ∧
          Sums (center B H) Q (Q ∪ Xᶜ) := by
  rintro ι _ B X hc cut rank size ⟨a,off,reads⟩
  have act := Shrinking.active cut rank size.ge
  have ones : X.indicator (1 : ι → ZMod 2) ∈ B := by
    have mem : (1 : X → ZMod 2) ∈ sectionSpace B X := by
      rw [(triple_section hc act size).2]
      exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨x,hx,hz,he⟩ := mem_sectionSpace.mp mem
    suffices X.indicator (1 : ι → ZMod 2) = x by rwa [this]
    funext i
    by_cases hi : i ∈ X
    · rw [Set.indicator_of_mem hi]
      exact (congrFun he ⟨i,hi⟩).symm
    rw [Set.indicator_of_notMem hi]
    exact (congrFun hz ⟨i,hi⟩).symm
  obtain ⟨i,j,k,shape,ij,ik,_,sum⟩ := pair_reading size ones a off reads
    ((simple_connected hc).live a (Set.mem_univ _))
  have hi : i ∈ X := by simp [shape]
  have miss : i ∉ ({j,k} : Set ι) := by simp [ij,ik]
  refine ⟨{j,k},{i},by rw [shape]; exact Set.subset_insert _ _,
    fun h ↦ miss (h hi),Set.singleton_subset_iff.mpr ⟨hi,miss⟩,
    Shrinking.holds cut (Set.singleton_subset_iff.mpr hi) (triple_pin hc act size i hi) ?_,?_⟩
  · intro x hx zero l hl
    rw [shape] at hl
    rcases hl with rfl | hl
    · exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨_,rfl⟩
    exact zero _ hl
  rintro u hu v hv ⟨x,_,ne⟩
  refine ⟨a,.inr off,fun y hy ↦ ?_⟩
  rw [sum y hy.1]
  rcases (show u = j ∨ u = k from hu) with rfl | rfl <;>
    rcases (show v = _ ∨ v = _ from hv) with rfl | rfl
  · exact (ne rfl).elim
  · rfl
  · exact add_comm _ _
  exact (ne rfl).elim

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Internal four-connectivity of a smallest linked frame

Exact rounding leaves a shore with at most one mark. A single mark can
be kept by linking and would span the entire shore, contradicting its
rank. A bare shore admits a proper movable replacement, using a donated
label as witness if rounding reduced the shore to a triple.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Binary Block Wing
open scoped Classical

variable {ι C : Type} [Fintype ι] [Fintype C]
    {B : Submodule (ZMod 2) (ι → ZMod 2)} {X : Set ι} {e : C → Fin 3 → ι}

namespace Rigidity

theorem lower (hc : ThreeConnected B) : Connected.Lower B 2 := by
  intro S left right
  have := hc.2 S
  omega

theorem marked_rank (h : Frame B e) (c : C) (sub : X ⊆ Set.range (e c)) : rk B X ≤ 2 := by
  have knows : Majorities.Knows B {e c 0,e c 1} X := by
    intro x hx zero i hi
    obtain ⟨j,rfl⟩ := sub hi
    have a := zero (e c 0) (by simp)
    have b := zero (e c 1) (by simp)
    fin_cases j
    · exact a
    · exact b
    exact (h.sums c x hx).trans (by rw [a,b,zero_add])
  have card : Nat.card ↥({e c 0,e c 1} : Set ι) = 2 := by
    rw [Nat.card_coe_set_eq]
    simp [(h.inj c).ne (by decide : (0 : Fin 3) ≠ 1)]
  exact knows.rank.trans ((Rounding.size B _).trans_eq card)

end Rigidity

theorem oneMark :
    open Matrix Module Function in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (e : C → Fin 3 → ι) (X : Set ι), Smallest B e → ThreeConnected B →
      cutOrder B X = 2 → 2 < rk B X → 2 < rk B Xᶜ →
      Clean e univ X → (side e univ X).card = 1 → False := by
  intro ι C _ _ B e X h hc eq left right clean one
  obtain ⟨c,only⟩ := card_eq_one.mp one
  let Q := Set.range (e c)
  have vote (d : C) : votes (e d) X ↔ d = c := by
    have mem : d ∈ side e univ X ↔ d = c := by rw [only,mem_singleton]
    simpa only [side,mem_filter,mem_univ,true_and] using mem
  have sub : Q ⊆ X := Set.range_subset_iff.mpr fun j ↦
    (clean c (mem_univ _) j).mpr ((vote c).mpr rfl)
  have bare : Bare e (X \ Q) := by
    rintro d j ⟨hit,out⟩
    have same := (vote d).mp ((clean d (mem_univ _) j).mp hit)
    subst d
    exact out (Set.mem_range_self j)
  have bound (S : Set ι) (qs : Q ⊆ S) (sx : S ⊆ X) : 2 ≤ cutOrder B S := by
    apply Rigidity.lower hc
    · have size := Set.ncard_le_ncard qs
      rw [show Q = Set.range (e c) from rfl,Set.ncard_range_of_injective (h.inj c),
        Nat.card_fin] at size
      rw [Nat.card_coe_set_eq]
      omega
    apply (right.le.trans (Rounding.size B Xᶜ)).trans
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (Set.compl_subset_compl.mpr sx)
  obtain ⟨H,pin,holds⟩ := link B X Q 2 sub bound
  have keep := stop B e X Q H h sub pin bare (Or.inl ⟨c,Set.Subset.rfl⟩)
    (by rw [eq]; exact holds)
  exact left.not_ge (Rigidity.marked_rank h.toFrame c keep)

namespace Rigidity

theorem exclude (h : Smallest B e) (hc : ThreeConnected B)
    (eq : cutOrder B X = 2) (left : 2 < rk B X) (right : 2 < rk B Xᶜ)
    (clean : Clean e univ X) (few : (side e univ X).card ≤ 1)
    (size : 4 ≤ Nat.card X ∨ ∃ a, Witness B X a) : False := by
  by_cases one : (side e univ X).card = 1
  · exact oneMark B e X h hc eq left right clean one
  have bare : Bare e X := by
    intro c j hit
    have vote : c ∈ side e univ X :=
      mem_filter.mpr ⟨mem_univ _,(clean c (mem_univ _) j).mp hit⟩
    have := card_pos.mpr (show (side e univ X).Nonempty from ⟨c,vote⟩)
    omega
  obtain ⟨Q,H,sub,proper,pin,holds,sums⟩ :
      ∃ Q H, Q ⊆ X ∧ ¬ X ⊆ Q ∧ H ⊆ X \ Q ∧ Holds B X Q H 2 ∧
        Sums (center B H) Q (Q ∪ Xᶜ) := by
    by_cases big : 4 ≤ Nat.card X
    · exact shrinkLarge B X hc eq left big
    have := Rounding.size B X
    exact shrinkTriple B X hc eq left (by omega) (size.resolve_left big)
  have move : Movable B e X Q H := Or.inr ⟨fun c j hit ↦ bare c j (sub hit),sums⟩
  exact proper (stop B e X Q H h sub pin (fun c j hit ↦ bare c j hit.1) move
    (by rw [eq]; exact holds))

end Rigidity

theorem rigid :
    open Matrix Module Function in
    ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
      (e : C → Fin 3 → ι), Smallest B e → InternalFour B := by
  intro ι C _ _ B e h
  have hc := three B e h
  refine ⟨hc.1,fun X ↦ ⟨hc.2 X,fun size opp ↦ ?_⟩⟩
  by_contra! fail
  have := hc.2 X
  have eq : cutOrder B X = 2 := by omega
  have simple := simpleFrame B e h
  have left : 2 < rk B X := by
    rw [← eq]
    exact simple.rank_gap (by rw [eq]; exact size)
  have right : 2 < rk B Xᶜ := by
    rw [← eq,← cutOrder_compl B X]
    exact simple.rank_gap (by rw [cutOrder_compl,eq]; exact opp)
  obtain ⟨T,clean,order,l,r,sz,op⟩ :=
    exactRound B e X 2 h.toFrame eq left right (Rigidity.lower hc)
  have lt : 2 < rk B T := l.symm ▸ left
  have rt : 2 < rk B Tᶜ := r.symm ▸ right
  by_cases few : (side e univ T).card ≤ 1
  · exact Rigidity.exclude h hc order lt rt clean few (sz.imp_left (size.trans ·))
  have link := h.links T
  exact Rigidity.exclude h hc ((cutOrder_compl B T).trans order) rt (by simpa using lt)
    (Thinning.clean_compl clean) (by omega) (op.imp_left (opp.trans ·))

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Deleting redundant coordinates in the marked wings

Lift a cut of the retained labels by assigning each hidden coordinate to
a shore that determines it. Such a shore always exists because a hidden
coordinate reads either zero or a retained triangle entry. Both projected
ranks on the lifted cut are therefore bounded by those on the original cut.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Binary Block Finset
open scoped Classical

namespace Compression

variable {ι C : Type} {V : Submodule (ZMod 2) (ι → ZMod 2)} {X : Set ι}
    {e : C → Fin 3 → ι} {r : C → Fin 3 → ↥X}

theorem lift_cut [Fintype ι]
    (cover : ∀ i ∉ X, (∀ x ∈ V, x i = 0) ∨ ∃ j : X, ∀ x ∈ V, x i = x j.val)
    (S : Set X) : ∃ T : Set ι, (∀ j : X, j.val ∈ T ↔ j ∈ S) ∧
      cutOrder V T ≤ cutOrder (project V X) S := by
  let left (i : ι) := ∀ x ∈ V, (∀ j ∈ S, x j.val = 0) → x i = 0
  let T := {i | if h : i ∈ X then (⟨i,h⟩ : X) ∈ S else left i}
  have keep (j : X) : j.val ∈ T ↔ j ∈ S := by simp [T]
  have hidden (i : ι) (hi : i ∉ X) : i ∈ T ↔ left i := by simp [T,hi]
  have first : Determines V S T := by
    intro x hx zero i hi
    by_cases h : i ∈ X
    · exact zero ⟨i,h⟩ ((keep _).mp hi)
    exact (hidden i h).mp hi x hx zero
  have second : Determines V Sᶜ Tᶜ := by
    intro x hx zero i hi
    by_cases h : i ∈ X
    · exact zero ⟨i,h⟩ fun mem ↦ hi ((keep _).mpr mem)
    rcases cover i h with dead | ⟨j,eq⟩
    · exact dead x hx
    rw [eq x hx]
    exact zero j fun mem ↦ hi ((hidden i h).mpr fun y hy hz ↦ (eq y hy).trans (hz j mem))
  refine ⟨T,keep,?_⟩
  have := first.rank
  have := second.rank
  have := finrank_project_le V X
  have := cutOrder_add_finrank V T
  have := cutOrder_add_finrank (project V X) S
  omega

theorem sides (eq : ∀ c j, (r c j).val = e c j) (M : Finset C) {T : Set ι} {S : Set X}
    (keep : ∀ j : X, j.val ∈ T ↔ j ∈ S) : side e M T = side r M S := by
  ext c
  have mem (j : Fin 3) : e c j ∈ T ↔ r c j ∈ S := by rw [← eq,keep]
  rw [side,side,mem_filter,mem_filter]
  simp only [votes,mem]

theorem triangle {a : Fin 3 → ι} {b : Fin 3 → ↥X}
    (h : Triangle V a) (eq : ∀ j, (b j).val = a j) : Triangle (project V X) b := by
  constructor
  · intro i j same
    exact h.1 ((eq i).symm.trans ((congrArg Subtype.val same).trans (eq j)))
  intro x y z
  rw [← h.2]
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,vals⟩
    exact ⟨w,hw,by simpa [eq] using vals⟩
  rintro ⟨w,hw,vals⟩
  exact ⟨_,mem_project.mpr ⟨w,hw,rfl⟩,by simpa [eq] using vals⟩

end Compression

theorem compress :
    open Matrix Module Function Wing in
    ∀ {ι C : Type} [Fintype ι] (V : Submodule (ZMod 2) (ι → ZMod 2))
      (p : ι → C) (M : Finset C) (e : ↥M → Fin 3 → ι),
      (∀ c : ↥M, ReadsAll V (fiber p c.val) (e c)) → Links V e univ 0 →
      ∃ (X : Set ι) (r : ↥M → Fin 3 → ↥X), Compression p M X e r ∧
        Separated r univ ∧ (∀ c, Triangle (project V X) (r c)) ∧ Links (project V X) r univ 0 := by
  intro ι C _ V p M e reads links
  let X := {i | p i ∉ M ∨ ∃ c j, i = e c j}
  let r : ↥M → Fin 3 → ↥X := fun c j ↦ ⟨e c j,Or.inr ⟨c,j,rfl⟩⟩
  have eq : ∀ c j, (r c j).val = e c j := fun _ _ ↦ rfl
  refine ⟨X,r,⟨eq,fun _ ↦ Iff.rfl⟩,?_,fun c ↦
    Compression.triangle (reads c).2.1 (eq c),?_⟩
  · intro c _ d _ ne i j same
    have left : p (r c i).val = c.val := (reads c).1 i
    have right : p (r d j).val = d.val := (reads d).1 j
    rw [same,right] at left
    exact ne (Subtype.ext left.symm)
  have cover (i : ι) (hi : i ∉ X) :
      (∀ x ∈ V, x i = 0) ∨ ∃ j : X, ∀ x ∈ V, x i = x j.val := by
    let c : ↥M := ⟨p i,by_contra fun h ↦ hi (Or.inl h)⟩
    rcases Representatives.formulas (reads c) i rfl with dead | ⟨j,hj⟩
    · exact Or.inl dead
    exact Or.inr ⟨r c j,hj⟩
  intro S
  obtain ⟨T,keep,le⟩ := Compression.lift_cut cover S
  have bound := links T
  have other : ∀ j : X, j.val ∈ Tᶜ ↔ j ∈ Sᶜ := fun j ↦ not_congr (keep j)
  rw [Compression.sides eq _ keep,Compression.sides eq _ other] at bound
  exact bound.trans (Nat.add_le_add_right le _)

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Reducing retained triangles to a network

Pass to a smallest tagged minor, classify its regular space and realize
every marked triple in that same graph. A panel found there lifts to
the original space without a change of comparison.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.GraphReduction

open Finset Binary Function
open scoped Classical

variable {ι C V : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {e : C → Fin 3 → ι}

theorem side_card (e : C → Fin 3 → ι) (L : Finset C) (S : Set ι) :
    (side (fun c : ↥L ↦ e c.val) univ S).card = (side e L S).card := by
  let f : ↥L → C := Subtype.val
  have eq : (side (fun c : ↥L ↦ e c.val) univ S).image f = side e L S := by
    ext c
    simp only [mem_image,side,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨d,hd,rfl⟩
      exact ⟨d.property,hd⟩
    rintro ⟨hc,hv⟩
    exact ⟨⟨c,hc⟩,hv,rfl⟩
  rw [← eq,card_image_of_injective _ (show Injective f from Subtype.val_injective)]

theorem frame {L : Finset C} (many : 6 ≤ L.card) (sep : Separated e L)
    (inj : ∀ c ∈ L, Injective (e c)) (sums : ∀ c ∈ L, SumLaw B (e c))
    (links : Links B e L 0) : Frame B (fun c : ↥L ↦ e c.val) := by
  refine ⟨by rwa [Fintype.card_coe],?_,fun c ↦ inj c c.property,fun c ↦ sums c c.property,?_⟩
  · exact fun c _ d _ ne ↦ sep _ c.property _ d.property (fun h ↦ ne (Subtype.ext h))
  intro S
  rw [side_card,side_card]
  exact links S

theorem restore_labels {L : Finset C} {n : ℕ}
    (ex : Exhibits B (fun c : ↥L ↦ e c.val) univ n) : Exhibits B e L n := by
  obtain ⟨τ,f,H,b,inj,_,distinct,off,eq⟩ := ex
  exact ⟨Subtype.val ∘ τ,f,H,b,Subtype.val_injective.comp inj,
    fun i ↦ (τ i).property,distinct,off,eq⟩

variable [Fintype ι] [Fintype C] [Fintype V]

theorem lower (bound : (
    open Matrix Module Block Wing in
    ∀ {ι V : Type} [Fintype ι] [Fintype V] (G : Ends ι V) (S : Set ι),
      cutOrder (tension G) S ≤ width G S - 1)) (G : Ends ι V) (cog : Bool)
    (h : Frame (model G cog) e) (S : Set ι) :
    2 * min (side e univ S).card (side e univ Sᶜ).card ≤ width G S - 1 := by
  have le := h.links S
  cases cog <;> simp [model] at le <;> exact le.trans (bound G S)

theorem network (bound : (
    open Matrix Module Block Wing in
    ∀ {ι V : Type} [Fintype ι] [Fintype V] (G : Ends ι V) (S : Set ι),
      cutOrder (tension G) S ≤ width G S - 1)) (reg : Regular B) (small : Smallest B e) :
    ∃ (v : ℕ) (G : Ends ι (Fin v)) (cog : Bool) (a : C → Fin 3 → Fin v),
      B = model G cog ∧ Network G cog e a := by
  have conn := rigid B e small
  have frame := small.toFrame
  have large : 11 ≤ Fintype.card ι := (by decide : 11 ≤ 18).trans frame.size
  have tri := (tripleTest B e frame).1
  obtain ⟨v,G,hg|hc⟩ := classify B reg conn large
  · subst B
    choose a form using fun c ↦ cycle G (e c) (tri c)
    exact ⟨v,G,false,a,rfl,frame,form,lower bound G false frame⟩
  have eq : B = dual (tension G) := by rw [← hc,dual_dual]
  subst B
  have dual_conn : InternalFour (tension G) := by
    refine ⟨conn.1,fun S ↦ ?_⟩
    simpa only [cutOrder_dual] using conn.2 S
  choose u a form using fun c ↦ star G (e c) dual_conn large (tri c)
  exact ⟨v,G,true,a,rfl,frame,fun c ↦ ⟨u c,form c⟩,lower bound G true frame⟩

theorem via_graphs (bound : (
    open Matrix Module Block Wing in
    ∀ {ι V : Type} [Fintype ι] [Fintype V] (G : Ends ι V) (S : Set ι),
      cutOrder (tension G) S ≤ width G S - 1)) :
    open Matrix Module Block Wing in
    GraphStep → Exteriors := by
  intro step n hn
  obtain ⟨l,run⟩ := step n hn
  refine ⟨max 6 l,?_⟩
  intro ι C _ R e L reg size sep inj sums links
  have h := frame (by omega : 6 ≤ L.card) sep inj sums links
  obtain ⟨κ,inst,U,r,regular,tag,small⟩ := minimize R _ reg h
  obtain ⟨v,G,cog,a,eq,net⟩ := network bound regular small
  have enough : l ≤ Fintype.card ↥L := by rw [Fintype.card_coe]; omega
  have ex := run G cog r a enough net
  rw [← eq] at ex
  refine ⟨R,by simp,restore_labels ?_⟩
  exact transport R _ U r univ n tag ex

end GroupOptimization.DeltaModularIP.Shared.Mark.GraphReduction

/-! # From the graph step to retained exterior panels -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

theorem viaGraphs :
    open Finset Matrix Module Binary Function Block Wing in
    open scoped Classical in
    GraphStep → Exteriors := GraphReduction.via_graphs boundaryRank

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Linked bad blocks from the regular exterior theorem -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

theorem bounded :
    Exteriors → MarkBound := by
  intro ext k a
  let n := k + 2 * (4 * a + 12) + 1
  obtain ⟨l,hl⟩ := ext n (by omega)
  obtain ⟨b,hb⟩ := thin (8 * a) l
  refine ⟨b,?_⟩
  intro ι C _ _ B P p I M hc hk sys cost bad link
  by_contra! big
  obtain ⟨e,_,reads⟩ := represent B P p I M hc sys bad
  have full := transfer B P p I M e sys link reads
  obtain ⟨X,r,comp,sep,tri,h⟩ := compress (center B I) p M e reads full
  have hr := (regularDistance_project_le (center B I) X).trans cost
  obtain ⟨R,hR,d,eq,loss⟩ := repair _ _ _ a hr (fun c _ _ hx ↦ (tri c).relation hx) h
  have m : b ≤ (univ : Finset ↥M).card := by simpa using big.le
  obtain ⟨L,sub,size,recovered⟩ := hb R r univ m sep eq loss
  obtain ⟨V,near,ex⟩ := hl R r L hR size
    (fun c hc d hd ↦ sep c (sub hc) d (sub hd)) (fun c _ ↦ (tri c).1)
    (fun c hc ↦ eq c (sub hc)) recovered
  have := count B p I M X e r V L sys.pins bad reads comp ex
  have := distance_triangle (project (center B I) X) R V
  omega

end GroupOptimization.DeltaModularIP.Shared.Mark

end

/-! # Choosing the sites and six labels for one room -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark.Rooms

open Matrix

variable {ι V : Type} {G : Ends ι V} {E : Set ι} {A B R : Set V}
    {a : Fin 3 → V} {r : Fin 3 → ι} {cog : Bool} {X : Fin 3 → Set V}

def sites (X : Fin 3 → Set V) (U T : Set V) : Site → Set V :=
  Sum.elim X (fun o ↦ if o then U else T)

theorem edge (h : LinkSets G E A B) : ∃ i ∈ E, across G i A B := by
  obtain ⟨x,hx,y,hy,i,hi,m⟩ := h
  exact ⟨i,hi,x,hx,y,hy,m⟩

theorem outside (h : CliqueThree G E X ∨ ∃ U, U ⊆ R ∧ Joined G E U ∧
      (∀ j, Disjoint U (X j)) ∧ CenterThree G E X U) :
    ∃ (U : Set V) (f : Fin 3 → ι) (b : Bool),
      U ⊆ R ∧ Joined G E U ∧ (∀ j, Disjoint U (X j)) ∧
      (∀ j, f j ∈ E) ∧ ∀ T, Reads G f (sites X U T) b true := by
  rcases h with clique | ⟨U,sub,joined,apart,links⟩
  · obtain ⟨i,hi,ei⟩ := edge (clique 0 1 (by decide))
    obtain ⟨j,hj,ej⟩ := edge (clique 0 2 (by decide))
    obtain ⟨k,hk,ek⟩ := edge (clique 1 2 (by decide))
    refine ⟨∅,![i,j,k],false,Set.empty_subset _,Joined.empty _ _,fun _ ↦ by simp,?_,?_⟩
    · intro t
      fin_cases t
      · exact hi
      · exact hj
      exact hk
    exact fun _ ↦ ⟨ei,ej,ek⟩
  choose f mem acrossU using fun j ↦ edge (links j)
  exact ⟨U,f,true,sub,joined,apart,mem,fun _ ↦ acrossU⟩

theorem inside (form : Form G cog r a) (mem : ∀ j, a j ∈ X j) :
    ∃ T, Joined G Set.univ T ∧ (∀ u ∈ T, IsStar G r u a) ∧
      ∀ U, Reads G r (sites X U T) cog false := by
  cases cog
  · obtain ⟨_,p,q,t⟩ := (show IsCycle G r a from form)
    exact ⟨∅,Joined.empty _ _,fun _ h ↦ h.elim, fun _ ↦
      ⟨⟨_,mem 0,_,mem 1,p⟩,⟨_,mem 0,_,mem 2,q⟩,⟨_,mem 1,_,mem 2,t⟩⟩⟩
  obtain ⟨u,star⟩ := (show ∃ u, IsStar G r u a from form)
  refine ⟨{u},Joined.single _ _ _,?_,?_⟩
  · rintro _ rfl
    exact star
  exact fun _ j ↦ ⟨_,mem j,u,rfl,(star.2.2.1 j).symm⟩

theorem single (form : Form G cog r a) (config : Configuration G E R (fun j ↦ {a j}))
    (clear : ∀ u, IsStar G r u a → u ∉ R) :
    ∃ (S : Site → Set V) (f : Fin 3 → ι) (b : Bool),
      (∀ j, f j ∈ E) ∧ Reads G r S cog false ∧ Reads G f S b true ∧
      (∀ j, Joined G Set.univ (S j)) ∧ (∀ j k, j ≠ k → Disjoint (S j) (S k)) ∧
      ∀ j, ∀ u ∈ S j, u ∈ R ∨ IsStar G r u a := by
  obtain ⟨X,hX,hsep,hout⟩ := config
  obtain ⟨U,f,b,sub,joined,apart,hf,readF⟩ := outside hout
  obtain ⟨T,ht,star,readR⟩ := inside (X := X) form (fun j ↦ (hX j).1 rfl)
  have dis : Disjoint T R := Set.disjoint_left.mpr fun u hu ↦ clear u (star u hu)
  refine ⟨sites X U T,f,b,hf,readR U,readF T,?_,?_,?_⟩
  · rintro (j|(_|_))
    · exact (hX j).2.2.mono (Set.subset_univ _)
    · exact ht
    exact joined.mono (Set.subset_univ _)
  · rintro (j|(_|_)) (k|(_|_)) ne
    · exact hsep j k (fun eq ↦ ne (congrArg Sum.inl eq))
    · exact (dis.mono_right (hX j).2.1).symm
    · exact (apart j).symm
    · exact dis.mono_right (hX k).2.1
    · exact (ne rfl).elim
    · exact dis.mono_right sub
    · exact apart k
    · exact (dis.mono_right sub).symm
    exact (ne rfl).elim
  rintro (j|(_|_)) u hu
  · exact .inl ((hX j).2.1 hu)
  · exact .inr (star u hu)
  exact .inl (sub hu)

end GroupOptimization.DeltaModularIP.Shared.Mark.Rooms

/-! # Recovering the six edge voltages from the contracted sites -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Block Wing

namespace Contraction

variable {ι V : Type} {G : Ends ι V} {S : Site → Set V}
    {v : V → ZMod 2} {q : Site → ZMod 2} {k : ZMod 2}

theorem edge (val : ∀ j, ∀ w ∈ S j, v w = q j + k)
    {t : ι} {i j : Site} (h : across G t (S i) (S j)) :
    G.diff v t = q i + q j := by
  obtain ⟨x,hx,y,hy,meet⟩ := h
  change v (G.head t) - v (G.tail t) = _
  rcases meet with ⟨p,r⟩ | ⟨p,r⟩
  · rw [p,r,val i x hx,val j y hy]
    exact (by decide : ∀ a b c : ZMod 2, b+c-(a+c) = a+b) _ _ _
  rw [p,r,val i x hx,val j y hy]
  exact (by decide : ∀ a b c : ZMod 2, a+c-(b+c) = a+b) _ _ _

theorem read (val : ∀ j, ∀ w ∈ S j, v w = q j + k)
    {r : Fin 3 → ι} {star outside : Bool} (h : Mark.Reads G r S star outside) (j : Fin 3) :
    G.diff v (r j) = voltage star (fun t ↦ q (.inl t)) (q (.inr outside)) j := by
  cases star with
  | true => exact edge val (h j)
  | false =>
    simp only [Mark.Reads,Bool.false_eq_true,ite_false] at h
    fin_cases j
    · exact edge val h.1
    · exact edge val h.2.1
    exact edge val h.2.2

end Contraction

theorem contractSites :
    open Finset Matrix Module Binary Function in
    open scoped Classical in
    ∀ {ι V : Type} {n : ℕ} (G : Ends ι V) (W : Set V) (S : Fin n → Site → Set V)
      (r f : Fin n → Fin 3 → ι) (cog : Bool) (b : Fin n → Bool),
      Sites G W S → (∀ i, Reads G (r i) (S i) cog false) →
      (∀ i, Reads G (f i) (S i) (b i) true) →
        ∃ H, Paints cog b (panel (tension G) H r f) := by
  intro ι V n G W S r f cog b h inside outside
  refine ⟨Contraction.pins G S,fun x ↦ ?_⟩
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    obtain ⟨⟨v,rfl⟩,zero⟩ := mem_center_iff.mp hy
    choose q val using Contraction.constant h zero i
    have agree (j) (w) (hw : w ∈ S i j) : v w = q j + 0 := by rw [add_zero,val j w hw]
    exact ⟨fun j ↦ q (.inl j),q (.inr false),q (.inr true),
      Contraction.read agree (inside i),Contraction.read agree (outside i)⟩
  intro paint
  choose a u z left right using paint
  let q (i : Fin n) : Site → ZMod 2 := Sum.elim (a i) (fun t ↦ if t then z i else u i)
  obtain ⟨v,k,pin,val⟩ := Contraction.extend h q
  refine ⟨G.diff v,mem_center_iff.mpr ⟨⟨v,rfl⟩,pin⟩,?_⟩
  funext ⟨i,t⟩
  cases t with
  | inl j => exact (Contraction.read (val i) (inside i) j).trans (left i j).symm
  | inr j => exact (Contraction.read (val i) (outside i) j).trans (right i j).symm

end GroupOptimization.DeltaModularIP.Shared.Mark

/-! # Simultaneous contraction of all rooms -/

namespace GroupOptimization.DeltaModularIP.Shared.Mark

open Finset

theorem realizeRooms :
    open Matrix Module Binary Function Block Wing in
    open scoped Classical in
    ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V] {n : ℕ}
      (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
      (τ : Fin n → C) (W : Set V) (R : Fin n → Set V), Network G cog e a →
      Rooms G e a τ W R → Exhibits (model G cog) e univ n := by
  intro ι C V _ _ _ n G cog e a τ W R net rooms
  choose S f b free target exterior joined apart whereAt using fun i ↦
    Rooms.single (net.form (τ i)) (rooms.config i) (fun u hu ↦ rooms.clear i u hu i)
  have sites : Sites G W S := by
    refine ⟨rooms.small,joined,apart,?_⟩
    rintro i k j l ne u ⟨hu,hv⟩
    rcases whereAt i j u hu with x|x <;> rcases whereAt k l u hv with y|y
    · exact rooms.share i k ne ⟨x,y⟩
    · exact (rooms.clear k u y i x).elim
    · exact (rooms.clear i u x k y).elim
    -- A shared star center would force an original edge into two marked triples.
    obtain ⟨t,ht⟩ := y.2.2.2 _ (x.2.2.1 0).incident.1
    exact (net.separate _ (mem_univ _) _ (mem_univ _) (rooms.inj.ne ne) 0 t ht.symm).elim
  obtain ⟨H,h⟩ := contractSites G W S (e ∘ τ) f cog b sites target exterior
  exact exhibitPaint G e τ f cog b H rooms.inj (fun i j k l ↦ Ne.symm (free k l i j)) h

end GroupOptimization.DeltaModularIP.Shared.Mark
