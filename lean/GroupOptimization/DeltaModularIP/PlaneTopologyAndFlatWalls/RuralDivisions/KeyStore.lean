import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.RuralDivisions.Ancestor

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical

namespace Disk

open Function (Bijective Injective Involutive Surjective comp_apply)
open GroupSFM.Machine hiding Small
open PlaneWall (Sphere)
open Interface (Operations)

section

open Shared Shared.WallGraph Shared.Torso
open Complex Metric

variable {V E : Type} {a b : E → V} {H : Set E} {m n : ℕ}

private theorem ruralDivisions_aux_trackMono {B : Set E} (h : B ⊆ H)
    (s x : V) (l : List V) :
    ruralDivisions_aux_track a b H s x l ≤ ruralDivisions_aux_track a b B s x l := by
  have gap (x y) : ruralDivisions_aux_gap a b H x y ≤ ruralDivisions_aux_gap a b B x y := by
    have inc : Adj a b B x y → Adj a b H x y := by
      rintro ⟨e,he,p⟩; exact ⟨e,h he,p⟩
    unfold ruralDivisions_aux_gap
    split_ifs <;> first | decide | grind
  induction l generalizing x with
  | nil => exact gap _ _
  | cons z l ih => exact Nat.add_le_add (gap _ _) (ih z)

private theorem ruralDivisions_aux_stripCost {B : Set E} (p : Fin (m+1) → V)
    (absent : ∀ i j, ¬ Adj a b B (p i) (p j)) (l : List V) (s : V) :
    ruralDivisions_aux_track a b B s (p 0) (List.ofFn (fun j : Fin m ↦ p j.succ) ++ l) =
    m + ruralDivisions_aux_track a b B s (p (Fin.last m)) l := by
  induction m with
  | zero => simp [Fin.last]
  | succ m ih =>
    rw [List.ofFn_succ,List.cons_append,ruralDivisions_aux_track]
    have f := ih (fun j ↦ p j.succ) (fun i j ↦ absent _ _)
    rw [f, ruralDivisions_aux_gap,ite_eq_right (absent _ _)]
    rw [show (Fin.last m).succ = Fin.last (m+1) from rfl]
    change 1 + (m + _) = m + 1 + _
    omega

private theorem ruralDivisions_aux_stripMissing (p : Fin (m+2) → V) (w : Fin n → V)
    {e : Fin (m+1) → E} (row : Rural.Strip a b H p e) :
    2 * ruralDivisions_aux_missing a b H
        (List.ofFn (Rural.ring (p 0) (p (Fin.last (m+1))) w)) + (m+1) ≤
      2 * ruralDivisions_aux_missing a b (Rural.shed a b H p) (List.ofFn (Fin.append p w)) := by
  let B := Rural.shed a b H p
  have miss (i j) : ¬ Adj a b B (p i) (p j) := by
    rintro ⟨d,⟨_,h⟩,⟨s,t⟩|⟨s,t⟩⟩
    · exact h.elim (fun u ↦ u ⟨_,s.symm⟩) (fun u ↦ u ⟨_,t.symm⟩)
    exact h.elim (fun u ↦ u ⟨_,s.symm⟩) (fun u ↦ u ⟨_,t.symm⟩)
  have le := ruralDivisions_aux_trackMono (a := a) (b := b) (show B ⊆ H from fun _ h ↦ h.1)
    (p 0) (p (Fin.last (m+1))) (List.ofFn w)
  rw [Rural.ring,List.ofFn_cons,List.ofFn_cons,ruralDivisions_aux_missing,
    ruralDivisions_aux_track,List.ofFn_fin_append,List.ofFn_succ,List.cons_append,
    ruralDivisions_aux_missing,ruralDivisions_aux_stripCost p miss]
  have cost : 2 * ruralDivisions_aux_gap a b H (p 0) (p (Fin.last (m+1))) ≤ m + 1 := by
    cases m with
    | zero =>
      have edge : Adj a b H (p 0) (p (Fin.last 1)) := ⟨_,row.edges 0,row.across 0⟩
      rw [ruralDivisions_aux_gap,ite_eq_left edge]; decide
    | succ k => unfold ruralDivisions_aux_gap; split <;> omega
  unfold B at le ⊢
  omega

private def ruralDivisions_aux_sparseRim (a b : E → V) (H : Set E) (p : Fin n → V) : Prop :=
  Rural.simple a b H → H.ncard + 2 * ruralDivisions_aux_missing a b H (List.ofFn p) ≤
    4 * (vertices a b H ∪ Set.range p).ncard

private theorem ruralDivisions_aux_sparsity [Fintype V] [Fintype E]
    {p : Fin n → V} {A : Set V} (fit : Rural.Fit a b H A p)
    (simple : Rural.simple a b H) : H.ncard ≤ 4 * A.ncard := by
  suffices h : ruralDivisions_aux_sparseRim a b H p by
    exact (Nat.le_add_right _ _).trans ((h simple).trans
      (Nat.mul_le_mul_left _ (Set.ncard_le_ncard (Set.union_subset fit.inside fit.rim))))
  apply Rural.inductionRule a b (fun {_} ↦ ruralDivisions_aux_sparseRim a b) _ H A p fit
  constructor
  · intro n p inj _
    have le (l : List V) : ruralDivisions_aux_missing a b ∅ l ≤ 2 * l.length := by
      induction l with
      | nil => exact le_rfl
      | cons x l ih =>
        have h := ruralDivisions_aux_missingCons a b ∅ x l
        rw [List.length_cons]; omega
    have sz := le (List.ofFn p)
    rw [List.length_ofFn] at sz
    rw [Set.ncard_empty,show vertices a b ∅ = ∅ by simp [vertices],Set.empty_union,
      Set.ncard_range_of_injective inj,Nat.card_fin]
    omega
  · intro n p L e out same _ simple
    rcases same with h|⟨j,hj,m⟩
    · exact (simple.1 _ (Set.mem_insert _ _) h).elim
    have eq := simple.2 e (Set.mem_insert _ _) j (.inr hj) m
    exact (out (eq.symm ▸ hj)).elim
  · intro n p L i ih simple
    have eq : Set.range (Rural.rot p i) = Set.range p := by
      ext z
      simp only [Set.mem_range,Rural.rot]
      exact ⟨fun ⟨j,h⟩ ↦ ⟨_,h⟩,fun ⟨j,h⟩ ↦ ⟨j-i,by rwa [sub_add_cancel]⟩⟩
    specialize ih simple
    rwa [ruralDivisions_aux_cycleFin,ruralDivisions_aux_cycle,eq] at ih
  · intro n p L s out miss ih simple
    specialize ih simple
    have add := ruralDivisions_aux_missingCons a b L s (List.ofFn p)
    have eq : vertices a b L ∪ Set.range (Fin.cons s p) =
        insert s (vertices a b L ∪ Set.range p) := by rw [Fin.range_cons]; ext; simp
    rw [List.ofFn_cons,eq,Set.ncard_insert_of_notMem (by simp [out,miss])]
    omega
  intro m n p w L e row _ ih simple
  have sub : Rural.shed a b L p ⊆ L := fun _ h ↦ h.1
  specialize ih ⟨fun j hj ↦ simple.1 j (sub hj),
    fun j hj k hk ↦ simple.2 j (sub hj) k (sub hk)⟩
  rw [ruralDivisions_aux_active p w row] at ih
  have count : L.ncard ≤ (Rural.shed a b L p).ncard + (m+1) := by
    calc L.ncard = (Rural.shed a b L p ∪ Set.range e).ncard := congrArg Set.ncard row.cover
         _ ≤ _ := by simpa [Set.ncard_range_of_injective row.inj] using
            Set.ncard_union_le (Rural.shed a b L p) (Set.range e)
  have cost := ruralDivisions_aux_stripMissing p w row
  omega

private theorem ruralDivisions_aux_stitch (p : Fin (m+2) → V) (w : Fin n → V)
    (H : Set E) (e : Fin (m+1) → E) (row : Rural.Strip a b H p e)
    (old : ruralDivisions_aux_plot a b (Rural.shed a b H p) (Fin.append p w)) :
    ruralDivisions_aux_plot a b H (Rural.ring (p 0) (p (Fin.last (m+1))) w) := by
  intro simple t ht
  let B := Rural.shed a b H p
  let q := Fin.append p w
  let A := vertices a b B ∪ Set.range q
  have small : Rural.simple a b B := ⟨fun i h ↦ simple.1 i h.1,
    fun i h j k ↦ simple.2 i h.1 j k.1⟩
  obtain ⟨u,start,stop,ord⟩ := ruralDivisions_aux_interpolate m t ht
  let s := Fin.append u (fun j : Fin n ↦ t j.succ.succ)
  obtain ⟨v,P,web,angles,ink⟩ := old small s ord
  let I (i : Fin (m+2)) := Fin.castAdd n i
  have atP (i) : v (p i) = ruralDivisions_aux_at (u i) := by
    simpa only [s,I,Fin.append_left] using angles (I i)
  have atW (j) : v (w j) = ruralDivisions_aux_at (t j.succ.succ) := by
    simpa only [s,Fin.append_right] using angles (Fin.natAdd (m+2) j)
  have pv (i) : p i ∈ A := .inr ⟨I i,Fin.append_left _ _ i⟩
  have mu : StrictMono u := by
    intro i j le
    have h := ord.1 (show I i < I j from le)
    unfold I at h
    simpa only [Fin.append_left] using h
  have span (i j) : s j < u i + 2 * Real.pi := by
    simpa only [s,I,Fin.append_left] using ord.2 (I i) j
  have rev (i j) : u i < s j + 2 * Real.pi := by
    simpa only [s,I,Fin.append_left] using ord.2 j (I i)
  have narrow (i j) : u i < u j + 2 * Real.pi := by
    simpa only [s,I,Fin.append_left] using span j (I i)
  let L (i : Fin (m+1)) := Set.Icc (u i.castSucc) (u i.succ)
  let D i := ruralDivisions_aux_at '' L i
  let Q := Function.extend e D (fun _ ↦ ∅)
  have val (i) : Q (e i) = D i := row.inj.extend_apply _ _ i
  have edge (i : Fin (m+1)) : jordanCurves_aux_arc (D i) (v (p i.castSucc)) (v (p i.succ)) := by
    rw [atP,atP]
    exact ruralDivisions_aux_atEdge (mu Fin.castSucc_lt_succ) (narrow _ _)
  have shape : ∀ k ∈ Set.range e, jordanCurves_aux_arc (Q k) (v (a k)) (v (b k)) := by
    rintro _ ⟨i,rfl⟩
    rw [val]
    rcases row.across i with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]; exact edge i
    rw [l,r]; exact jordanCurves_aux_reverse (edge i)
  have side : ∀ k ∈ Set.range e, Q k ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨i,rfl⟩
    rw [val]
    rintro _ ⟨r,_,rfl⟩
    exact ruralDivisions_aux_atSphere _
  have vertex : ∀ k ∈ Set.range e, ∀ x ∈ A, v x ∈ Q k → a k = x ∨ b k = x := by
    rintro _ ⟨i,rfl⟩ x hx h
    have boundary := ruralDivisions_aux_notOn (side _ ⟨i,rfl⟩ h)
    obtain ⟨_,⟨j,rfl⟩,eq⟩ := (ink (.inl ⟨x,hx,rfl⟩)).resolve_left boundary
    have xj := web.one (show q j ∈ A from .inr ⟨j,rfl⟩) hx eq
    rw [val] at h
    obtain ⟨r,hr,er⟩ := h
    have er' : r = s j := ruralDivisions_aux_atInj
      ((span _ j).trans_le (add_le_add_left hr.1 _))
      (hr.2.trans_lt (rev _ j)) (er.trans (eq.symm.trans (angles j)))
    have lo : I i.castSucc ≤ j := ord.1.le_iff_le.mp (by
      change s (I i.castSucc) ≤ s j
      rw [← er']
      simpa only [s,I,Fin.append_left] using hr.1)
    have hi : j ≤ I i.succ := ord.1.le_iff_le.mp (by
      change s j ≤ s (I i.succ)
      rw [← er']
      simpa only [s,I,Fin.append_left] using hr.2)
    have alt : j = I i.castSucc ∨ j = I i.succ := by
      unfold I at lo hi ⊢
      simp only [Fin.le_def,Fin.val_castAdd,Fin.val_succ,Fin.val_castSucc] at lo hi
      rcases (show j.val = i.val ∨ j.val = i.val+1 by omega) with h|h
      · exact .inl (Fin.ext h)
      exact .inr (Fin.ext h)
    rw [← xj]
    rcases alt with rfl|rfl <;> simp only [q,I,Fin.append_left] <;>
      rcases row.across i with ⟨l,r⟩|⟨l,r⟩ <;> first | exact .inl l | exact .inr r
  have cross (i j : Fin (m+1)) (lt : i < j) : D i ∩ D j ⊆ v '' A := by
    rintro _ ⟨⟨r,hr,rfl⟩,z,hz,eq⟩
    have e' := ruralDivisions_aux_atInj
      (hr.2.trans_lt ((narrow _ _).trans_le (add_le_add_left hz.1 _)))
      (hz.2.trans_lt ((narrow _ _).trans_le (add_le_add_left hr.1 _))) eq
    have le := mu.monotone (show i.succ ≤ j.castSucc from lt)
    have re := le_antisymm hr.2 ((le.trans hz.1).trans_eq e')
    exact ⟨_,pv i.succ,(atP _).trans (congrArg _ re.symm)⟩
  have meet : ∀ i ∈ Set.range e, ∀ j ∈ Set.range e, i ≠ j → Q i ∩ Q j ⊆ v '' A := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    rw [val,val]
    rcases lt_or_gt_of_ne (show i ≠ j from fun x ↦ ne (x ▸ rfl)) with l|l
    · exact cross _ _ l
    rw [Set.inter_comm]
    exact cross _ _ l
  have bd : v '' A ⊆ closedBall 0 1 := by
    intro z hz
    rcases ink (.inl hz) with h|⟨_,⟨i,rfl⟩,rfl⟩
    · exact ball_subset_closedBall h
    rw [angles]; exact sphere_subset_closedBall (ruralDivisions_aux_atSphere _)
  have act := ruralDivisions_aux_active p w row
  have ends : vertices a b (B ∪ Set.range e) ⊆ A := by
    rw [← show H = B ∪ Set.range e from row.cover]
    exact Set.subset_union_left.trans act.symm.subset
  obtain ⟨R,all,closed⟩ := ruralDivisions_aux_addRim web
    (ink.trans (Set.union_subset_union Set.Subset.rfl (Set.image_mono Set.subset_union_right)))
    ends Q shape side vertex meet bd
  rw [← show H = B ∪ Set.range e from row.cover] at all closed
  rw [← act]
  apply ruralDivisions_aux_contract all closed
  intro i
  cases i using Fin.cases with
  | zero => simp [Rural.ring,atP,start]
  | succ j =>
    cases j using Fin.cases with
    | zero => simp [Rural.ring,atP,stop]
    | succ k => simp [Rural.ring,atW]

/-- Graph Minors XIII, (8.5). The induction for an uncrossed,
four-linked society realizes its simple graph with prescribed rim angles. -/
private theorem ruralDivisions_aux_coreWeb [Fintype V] [Fintype E]
    {p : Fin n → V} {A : Set V} (fit : Rural.Fit a b H A p) :
    ruralDivisions_aux_plot a b H p := by
  apply Rural.inductionRule a b (fun {_} ↦ ruralDivisions_aux_plot a b) _ H A p fit
  exact ⟨fun p ↦ ruralDivisions_aux_blank a b p,
    fun p L e out h _ ↦ ruralDivisions_aux_extra a b p L e out h,
    fun p _ i ↦ ruralDivisions_aux_rotate p i,
    fun p _ s ↦ ruralDivisions_aux_isolatedRim p s,
    fun p w L e row _ ↦ ruralDivisions_aux_stitch p w L e row⟩

private theorem ruralDivisions_aux_asArc {P : Set ℂ} {x y : ℂ}
    (p : jordanCurves_aux_arc P x y) :
    Arc (PlaneWall.liftPlane P) (x : Sphere) (y : Sphere) := by
  obtain ⟨Q,i,rfl⟩ := p
  let e := Equiv.ofInjective Q i
  have c : Continuous e := Q.continuous.subtype_mk _
  exact ⟨c.homeoOfEquivCompactToT2.trans
      (OnePoint.isOpenEmbedding_coe.toIsEmbedding.homeomorphImage _),
    congrArg (fun z : ℂ ↦ (z : Sphere)) Q.source,congrArg (fun z : ℂ ↦ (z : Sphere)) Q.target⟩

private def ruralDivisions_aux_quarter (i : Fin 4) := (i.val : ℝ) * (Real.pi/2)

private theorem ruralDivisions_aux_quarters : ruralDivisions_aux_ordered ruralDivisions_aux_quarter := by
  constructor
  · exact fun i j lt ↦ mul_lt_mul_of_pos_right
      (Nat.cast_lt.mpr (show i.val < j.val from lt)) (by positivity)
  intro i j
  have h := mul_lt_mul_of_pos_right (show (j.val : ℝ) < 4 by exact_mod_cast j.isLt)
    (show 0 < Real.pi/2 by positivity)
  unfold ruralDivisions_aux_quarter
  linarith [show (0 : ℝ) ≤ i.val * (Real.pi/2) by positivity]

private theorem ruralDivisions_aux_circle :
    Circular (PlaneWall.liftPlane (sphere (0 : ℂ) 1))
      (fun i : Fin 4 ↦ (ruralDivisions_aux_at (ruralDivisions_aux_quarter i) : Sphere)) := by
  let t := ruralDivisions_aux_quarter
  let d := Real.pi/2
  let J (i : Fin 4) := Set.Icc (t i) (t i + d)
  let z (i : Fin 4) := (ruralDivisions_aux_at (t i) : Sphere)
  let A i := PlaneWall.liftPlane (ruralDivisions_aux_at '' J i)
  have pos : 0 < d := by unfold d; positivity
  have last (i) : (ruralDivisions_aux_at (t i + d) : Sphere) = z (next 3 i) := by
    apply congrArg (fun w : ℂ ↦ (w : Sphere))
    have e : t i + d = t (next 3 i) ∨ t i + d = t (next 3 i) + 2 * Real.pi := by
      have nextval : ∀ j : Fin 4, (next 3 j).val = (j.val+1)%4 := by decide
      unfold t ruralDivisions_aux_quarter
      rw [nextval]
      fin_cases i <;> norm_num [d] <;> first | left; ring1 | right; ring1
    rcases e with e|e <;> simp [e,ruralDivisions_aux_at]
  have bounds {i r} (h : r ∈ J i) : 0 ≤ r ∧ r ≤ 2 * Real.pi := by
    have cap : (i.val : ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
    have h1 := h.1
    have h2 := h.2
    unfold t ruralDivisions_aux_quarter at h1 h2
    unfold d at h2
    exact ⟨(by positivity : 0 ≤ i.val * (Real.pi/2)).trans h1,
      by linarith [mul_le_mul_of_nonneg_right cap Real.pi_pos.le]⟩
  have stop (i j : Fin 4) (ne : i ≠ j) : A i ∩ A j ⊆ {z i,z (next 3 i)} := by
    rintro _ ⟨⟨_,⟨r,hr,rfl⟩,rfl⟩,_,⟨s,hs,rfl⟩,e⟩
    by_cases l : t i = r
    · exact .inl (l ▸ rfl)
    by_cases u : r = t i + d
    · exact .inr (u.symm ▸ last i)
    have lo := hr.1.lt_of_ne l
    have hi := hr.2.lt_of_ne u
    have ri : 0 < r := lt_of_le_of_lt (by unfold t ruralDivisions_aux_quarter; positivity) lo
    have bound := (bounds (i := i) (Set.right_mem_Icc.mpr
      (show t i ≤ t i + d by linarith))).2
    have sr : s = r := ruralDivisions_aux_atInj
      (by linarith [(bounds hs).1]) (by linarith [(bounds hs).2]) (OnePoint.coe_injective e)
    subst s
    have gap {i j : Fin 4} (h : i < j) : t i + d ≤ t j := by
      have step : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
      unfold t ruralDivisions_aux_quarter d
      linarith [mul_le_mul_of_nonneg_right step Real.pi_pos.le]
    rcases lt_or_gt_of_ne ne with h|h
    · exact (hi.not_ge ((gap h).trans hs.1)).elim
    exact (lo.not_ge (hs.2.trans (gap h))).elim
  refine ⟨fun _ _ eq ↦ ruralDivisions_aux_rimInj ruralDivisions_aux_quarters
    (OnePoint.coe_injective eq),?_,.inr ⟨A,?_,?_,?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,ruralDivisions_aux_atSphere _,rfl⟩
  · intro i
    have p := ruralDivisions_aux_asArc (ruralDivisions_aux_atEdge
      (show t i < t i + d by linarith) (by unfold d; linarith [Real.pi_pos]))
    rw [last i] at p
    exact p
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i ↦ Set.image_mono ?_) ?_
    · rintro _ ⟨r,_,rfl⟩
      exact ruralDivisions_aux_atSphere _
    rintro _ ⟨w,hw,rfl⟩
    have mem : (⟨w,hw⟩ : Circle) ∈ Circle.exp '' Set.Icc 0 (0+2*Real.pi) := by
      rw [Circle.periodic_exp.image_Icc (by positivity),Circle.exp_surjective.range_eq]
      trivial
    obtain ⟨s,⟨l,u⟩,e⟩ := mem
    have cover : ∃ i, s ∈ J i := by
      rcases le_or_gt s d with a|a
      · exact ⟨0,by simpa [J,t,ruralDivisions_aux_quarter] using And.intro l a⟩
      rcases le_or_gt s (2*d) with b|b
      · exact ⟨1,by norm_num [J,t,ruralDivisions_aux_quarter,d]; unfold d at *; constructor <;> linarith⟩
      rcases le_or_gt s (3*d) with c|c
      · exact ⟨2,by norm_num [J,t,ruralDivisions_aux_quarter,d]; unfold d at *; constructor <;> linarith⟩
      exact ⟨3,by norm_num [J,t,ruralDivisions_aux_quarter,d]; unfold d at *; constructor <;> linarith⟩
    obtain ⟨i,hi⟩ := cover
    exact Set.mem_iUnion.mpr ⟨i,_,⟨s,hi,congrArg Subtype.val e⟩,rfl⟩
  exact fun i j ne _ h ↦ ⟨stop _ _ ne h,stop _ _ ne.symm ⟨h.2,h.1⟩⟩

private theorem ruralDivisions_aux_halve {P : Set ℂ} {x y : ℂ}
    (arc : jordanCurves_aux_arc P x y) :
    ∃ z ∈ P \ {x,y}, ∃ L R, jordanCurves_aux_arc L z x ∧ jordanCurves_aux_arc R z y ∧
      L ∪ R = P ∧ L ∩ R ⊆ {z} := by
  obtain ⟨f,h,rfl⟩ := arc
  have i := jordanCurves_aux_injExtend f h
  let t : ℝ := 1/2
  have l : 0 < t := by norm_num [t]
  have r : t < 1 := by norm_num [t]
  have ls : Set.Icc 0 t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc le_rfl r.le
  have rs : Set.Icc t 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc l.le le_rfl
  have left := jordanCurves_aux_interval f.continuous_extend l (i.mono ls)
  have right := jordanCurves_aux_interval f.continuous_extend r (i.mono rs)
  rw [f.extend_zero] at left
  rw [f.extend_one] at right
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨l.le,r.le⟩
  refine ⟨_,⟨⟨⟨_,ht⟩,(f.extend_apply ht).symm⟩,?_⟩,_,_,jordanCurves_aux_reverse left,right,?_,?_⟩
  · rintro (e|e)
    · exact l.ne' (i ht (Set.left_mem_Icc.mpr zero_le_one) (e.trans f.extend_zero.symm))
    exact r.ne (i ht (Set.right_mem_Icc.mpr zero_le_one)
      ((show f.extend t = y from e).trans f.extend_one.symm))
  · rw [← Set.image_union,Set.Icc_union_Icc_eq_Icc l.le r.le]
    exact f.image_extend_of_subset Set.Subset.rfl
  rintro _ ⟨⟨a,ha,rfl⟩,b,hb,eq⟩
  exact congrArg f.extend (le_antisymm ha.2 (hb.1.trans_eq (i (rs hb) (ls ha) eq)))

private theorem ruralDivisions_aux_arcInterior {P : Set ℂ} {x y : ℂ}
    (p : jordanCurves_aux_arc P x y) :
    IsPreconnected (P \ {x,y}) ∧ closure (P \ {x,y}) = P := by
  obtain ⟨f,inj,rfl⟩ := p
  have i := jordanCurves_aux_injExtend f inj
  have e : Set.range f \ {x,y} = f.extend '' Set.Ioo 0 1 := by
    rw [← f.image_extend_of_subset Set.Subset.rfl]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t,ht,rfl⟩,off⟩
      exact ⟨t,⟨ht.1.lt_of_ne (fun h ↦ off (.inl ((congrArg f.extend h.symm).trans f.extend_zero))),
        ht.2.lt_of_ne (fun h ↦ off (.inr ((congrArg f.extend h).trans f.extend_one)))⟩,rfl⟩
    rintro _ ⟨s,hs,rfl⟩
    have h := Set.Ioo_subset_Icc_self hs
    refine ⟨⟨_,h,rfl⟩,?_⟩
    rintro (k|k)
    · exact hs.1.ne' (i h (Set.left_mem_Icc.mpr zero_le_one) (k.trans f.extend_zero.symm))
    exact hs.2.ne (i h (Set.right_mem_Icc.mpr zero_le_one)
      ((show f.extend s = y from k).trans f.extend_one.symm))
  refine ⟨by rw [e]; exact isPreconnected_Ioo.image _ f.continuous_extend.continuousOn,
    Set.Subset.antisymm (closure_minimal Set.sdiff_subset (isCompact_range f.continuous).isClosed) ?_⟩
  rw [e,← f.image_extend_of_subset Set.Subset.rfl]
  have eq : unitInterval = closure (Set.Ioo (0 : ℝ) 1) := (closure_Ioo zero_ne_one).symm
  rw [eq]
  exact image_closure_subset_closure_image f.continuous_extend

/-- Draw the three spokes by two successive crosscuts. At each boundary
point an arc can still enter one of the three resulting regions. -/
private theorem ruralDivisions_aux_fork {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    {x y z : ℂ} (hx : x ∈ frontier U) (hy : y ∈ frontier U) (hz : z ∈ frontier U)
    (ne : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ c ∈ U, ∃ L R Q, jordanCurves_aux_arc L c x ∧ jordanCurves_aux_arc R c y ∧
      jordanCurves_aux_arc Q c z ∧ L \ {x} ⊆ U ∧ R \ {y} ⊆ U ∧ Q \ {z} ⊆ U ∧
      L ∩ R ⊆ {c} ∧ L ∩ Q ⊆ {c} ∧ R ∩ Q ⊆ {c} ∧
      ∀ w ∈ frontier U, ∃ F t, jordanCurves_aux_arc F w t ∧
        F \ {w} ⊆ U \ (L ∪ R ∪ Q) := by
  obtain ⟨P,p,inside⟩ := jordanCurves_aux_bridge dom hx hy ne
  obtain ⟨c,hc,L,R,l,r,lr,m⟩ := ruralDivisions_aux_halve p
  have cu := inside hc
  have cx : c ≠ x := fun e ↦ hc.2 (.inl e)
  have cy : c ≠ y := fun e ↦ hc.2 (.inr e)
  have zw : z ∉ U := fun h ↦ hz.2 (dom.1.interior_eq.symm.subset h)
  have cz : c ≠ z := fun e ↦ zw (e ▸ cu)
  have lp : L ⊆ P := Set.subset_union_left.trans lr.subset
  have rp : R ⊆ P := Set.subset_union_right.trans lr.subset
  obtain ⟨S,T,s,t,ps,disjointST,u,cov,zs⟩ :
      ∃ S T, jordanCurves_aux_domain S ∧ jordanCurves_aux_domain T ∧ P ⊆ frontier S ∧
        Disjoint S T ∧ U \ P = S ∪ T ∧ closure S ∪ closure T = closure U ∧ z ∈ closure S := by
    obtain ⟨S,T,s,t,ps,pt,dt,u,cov,_⟩ := jordanCurves_aux_split dom hx hy ne p inside
    rcases cov.symm.subset hz.1 with h|h
    · exact ⟨S,T,s,t,ps,dt,u,cov,h⟩
    exact ⟨T,S,t,s,pt,dt.symm,u.trans (Set.union_comm _ _),(Set.union_comm _ _).trans cov,h⟩
  have ss : S ⊆ U \ P := Set.subset_union_left.trans u.symm.subset
  have tt : T ⊆ U \ P := Set.subset_union_right.trans u.symm.subset
  have fs := ps hc.1
  have fz : z ∈ frontier S := ⟨zs,fun h ↦ zw (ss (interior_subset h)).1⟩
  obtain ⟨Q,q,iq⟩ := jordanCurves_aux_bridge s fs fz cz
  have pq : P ∩ Q ⊆ {c} := by
    rintro w ⟨hp,hq⟩
    by_cases e : w = c
    · exact e
    have wz : w ≠ z := by
      rintro rfl
      exact zw (inside ⟨hp,fun h ↦ h.elim xz.symm yz.symm⟩)
    exact ((ss (iq ⟨hq,fun h ↦ h.elim e wz⟩)).2 hp).elim
  have lsub : L \ {x} ⊆ U := by
    rintro w ⟨hl,off⟩
    refine inside ⟨lp hl,?_⟩
    rintro (e|rfl)
    · exact off e
    exact cy (Eq.symm (m ⟨hl,jordanCurves_aux_arcEnds r (.inr rfl)⟩))
  have rsub : R \ {y} ⊆ U := by
    rintro w ⟨hr,off⟩
    refine inside ⟨rp hr,?_⟩
    rintro (rfl|e)
    · exact cx (Eq.symm (m ⟨jordanCurves_aux_arcEnds l (.inr rfl),hr⟩))
    exact off e
  have qsub : Q \ {z} ⊆ U := by
    rintro w ⟨hw,off⟩
    by_cases eq : w = c
    · exact eq.symm ▸ cu
    exact (ss (iq ⟨hw,fun e ↦ e.elim eq off⟩)).1
  refine ⟨c,cu,L,R,Q,l,r,q,lsub,rsub,qsub,m,?_,?_,?_⟩
  · exact fun _ h ↦ pq ⟨lp h.1,h.2⟩
  · exact fun _ h ↦ pq ⟨rp h.1,h.2⟩
  rw [lr]
  intro w hw
  have access {D : Set ℂ} (d : jordanCurves_aux_domain D)
      (sub : D ⊆ U \ (P ∪ Q)) (cl : w ∈ closure D) :
      ∃ F t, jordanCurves_aux_arc F w t ∧ F \ {w} ⊆ U \ (P ∪ Q) := by
    have fw : w ∈ frontier D :=
      ⟨cl,fun h ↦ hw.2 (dom.1.interior_eq.symm.subset (sub (interior_subset h)).1)⟩
    obtain ⟨t,ht⟩ := d.2.1.nonempty
    obtain ⟨F,subF,a⟩ := jordanCurves_aux_toBoundary d fw ht
    exact ⟨F,t,jordanCurves_aux_reverse a,fun _ h ↦ sub ((subF h.1).resolve_left h.2)⟩
  rcases cov.symm.subset hw.1 with h|h
  · obtain ⟨A,B,da,db,_,_,_,sides,all,_⟩ := jordanCurves_aux_split s fs fz cz q iq
    have inner : A ∪ B ⊆ U \ (P ∪ Q) := by
      intro a ha
      have b := sides.symm.subset ha
      exact ⟨(ss b.1).1,fun e ↦ e.elim (ss b.1).2 b.2⟩
    rcases all.symm.subset h with a|b
    · exact access da (Set.subset_union_left.trans inner) a
    exact access db (Set.subset_union_right.trans inner) b
  apply access t _ h
  intro a ha
  refine ⟨(tt ha).1,?_⟩
  rintro (b|b)
  · exact (tt ha).2 b
  have off : a ∉ ({c,z} : Set ℂ) := by
    rintro (rfl|rfl)
    · exact (tt ha).2 hc.1
    exact zw (tt ha).1
  exact Set.disjoint_left.mp disjointST (iq ⟨b,off⟩) ha

private theorem ruralDivisions_aux_boundedSide {K : Set ℂ} (curve : jordanCurves_aux_curve K)
    (bound : K ⊆ closedBall 0 1) :
    ∃ U, jordanCurves_aux_domain U ∧ frontier U = K ∧ U ⊆ ball 0 1 := by
  obtain ⟨U,W,ou,_,cu,_,dw,fu,_,_,r,_,_,far⟩ := jordanCurves_aux_jordan curve.some
  have off : Disjoint U K := by
    rw [← fu]
    exact Set.disjoint_left.mpr fun _ h k ↦ k.2 (ou.interior_eq.symm.subset h)
  have face : jordanCurves_aux_face K U := ⟨ou,cu,off,fu.subset⟩
  obtain ⟨z,hz⟩ := NormedField.exists_lt_norm ℂ (max r 1)
  have wz := far (show z ∈ (closedBall (0 : ℂ) r)ᶜ from fun h ↦
    (lt_of_le_of_lt (le_max_left _ _) hz).not_ge (by simpa using h))
  have b := jordanCurves_aux_avoidFace face (jordanCurves_aux_exterior zero_lt_one)
    (Set.disjoint_left.mpr fun _ h k ↦ h (bound k))
    (show z ∈ (closedBall (0 : ℂ) 1)ᶜ from fun h ↦
      (lt_of_le_of_lt (le_max_right _ _) hz).not_ge (by simpa using h))
    (fun h ↦ Set.disjoint_left.mp dw h wz)
  have sub : U ⊆ closedBall 0 1 := fun _ hu ↦ by_contra fun h ↦ Set.disjoint_left.mp b h hu
  exact ⟨U,⟨ou,cu,(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal sub isClosed_closedBall),fu.symm ▸ curve⟩,fu,
    (interior_maximal sub ou).trans (interior_closedBall _ one_ne_zero).subset⟩

open ruralDivisions_aux_Flap

section

variable {A : Set V} {v : V → ℂ} {P : E → Set ℂ} {x y z : V} {i j k : E}

/-- Each mark on an edge is a label of a discarded component, a
singleton, or the endpoint set of a simple edge of the core. -/
private theorem ruralDivisions_aux_tagBound {u m : ℕ} (G : Graph (Fin u) (Fin m))
    (c : Fin 4 → Fin u) (Z : Set (Fin u))
    (fit : Rural.Fit Prod.fst Prod.snd (roads G.tail G.head Set.univ Set.univ Z) Z c) :
    (ruralDivisions_aux_labels G c (ruralDivisions_aux_mark G (List.finRange m) Z)).ncard ≤ 7*u := by
  let t := ruralDivisions_aux_mark G (List.finRange m) Z
  let R := roads G.tail G.head Set.univ Set.univ Z
  have cnt : (base R).ncard ≤ 4 * u := by
    apply (ruralDivisions_aux_sparsity (baseFit fit) (coreSimple R)).trans
    apply Nat.mul_le_mul_left
    exact le_trans Set.ncard_image_le (by
      simpa using Set.ncard_le_ncard (Set.subset_univ Z))
  let pair : Link (Fin u) → Set (Fin u) :=
    Sum.elim (fun a ↦ {a.1,a.2}) (fun _ ↦ ∅)
  let boundary := ruralDivisions_aux_border G (List.finRange m) Z
  let one (v : Fin u) := ({v} : Set (Fin u))
  have pairIn {x y : Fin u} (ne : x ≠ y) (adj : Adj Prod.fst Prod.snd R x y) :
      ({x,y} : Set (Fin u)) ∈ pair '' base R := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨Sum.inl (x,y),⟨(x,y),⟨lt,adj⟩,rfl⟩,rfl⟩
    exact ⟨Sum.inl (y,x),⟨(y,x),⟨gt,adj.flip⟩,rfl⟩,Set.pair_comm _ _⟩
  have sub : t '' Set.univ ⊆ Set.range boundary ∪ Set.range one ∪ pair '' base R := by
    rintro _ ⟨e,_,rfl⟩
    unfold t ruralDivisions_aux_mark
    split
    · exact Or.inl (Or.inl ⟨_,rfl⟩)
    next h =>
      split
      · exact Or.inl (Or.inl ⟨_,rfl⟩)
      next k =>
        by_cases eq : G.tail e = G.head e
        · exact Or.inl (Or.inr ⟨G.head e,by simp [one,eq]⟩)
        apply Or.inr
        apply pairIn eq
        exact ⟨(G.tail e,G.head e),⟨not_not.mp h,not_not.mp k,eq,
          Or.inl ⟨e,trivial,Or.inl ⟨rfl,rfl⟩⟩⟩,Or.inl ⟨rfl,rfl⟩⟩
  have bound (S : Set (Fin u)) : S.ncard ≤ u := by
    simpa using Set.ncard_le_ncard (Set.subset_univ S)
  have range (f : Fin u → Set (Fin u)) : (Set.range f).ncard ≤ u := by
    rw [← Set.image_univ]
    exact le_trans Set.ncard_image_le (bound _)
  change (ruralDivisions_aux_labels G c t).ncard ≤ 7*u
  rw [ruralDivisions_aux_labels]
  apply (Set.ncard_union_le _ _).trans
  apply le_trans (Nat.add_le_add (Set.ncard_le_ncard sub) (le_trans Set.ncard_image_le (bound _)))
  apply le_trans (Nat.add_le_add_right (Set.ncard_union_le _ _) u)
  have first := (Set.ncard_union_le _ _).trans (Nat.add_le_add (range boundary) (range one))
  have third : (pair '' base R).ncard ≤ 4*u := le_trans Set.ncard_image_le cnt
  omega

private theorem ruralDivisions_aux_edgeArc (web : ruralDivisions_aux_web a b A H v P)
    (xy : Edge a b H x y i) : jordanCurves_aux_arc (P i) (v x) (v y) := by
  have q := web.arc _ xy.mem
  rcases xy.ends with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at q
  · exact q
  exact jordanCurves_aux_reverse q

private theorem ruralDivisions_aux_joint (web : ruralDivisions_aux_web a b A H v P)
    (xy : Edge a b H x y i) (xz : Edge a b H x z j) (ne : y ≠ z) :
    P i ∩ P j ⊆ {v x} := by
  intro t ht
  obtain ⟨w,hw,rfl⟩ := web.meet i xy.mem j xz.mem (xy.split xz ne) ht
  have l := (xy.inc w).mp (web.vertex _ xy.mem w hw ht.1)
  have r := (xz.inc w).mp (web.vertex _ xz.mem w hw ht.2)
  exact congrArg v (l.resolve_right fun e ↦ (r.elim (fun f ↦ xy.diff (f.symm.trans e))
    (fun f ↦ ne (e.symm.trans f))))

/-- Propagate exterior membership from the rim along edges of the
drawing. An edge with one exterior end cannot enter the bounded face
without crossing its cycle. -/
private theorem ruralDivisions_aux_drain (web : ruralDivisions_aux_web a b A H v P)
    {p : Fin 4 → V} (active : A = vertices a b H ∪ Set.range p)
    {S : Set V} (drain : Drains a b H p S)
    {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    (rim : ∀ n, v (p n) ∉ U)
    (onCycle : ∀ w ∈ A, v w ∈ frontier U ↔ w ∈ S)
    (boundary : ∀ i ∈ H, a i ∈ S → b i ∈ S → P i ⊆ frontier U)
    (roads : ∀ i ∈ H, P i ⊆ frontier U ∨
      Disjoint (P i \ {v (a i),v (b i)}) (frontier U)) :
    Disjoint U (ruralDivisions_aux_ink A H v P) := by
  have out {t} (ht : t ∈ frontier U) : t ∉ U :=
    fun m ↦ ht.2 (dom.1.interior_eq.symm.subset m)
  have follow (i) (hi : i ∈ H) (w : V) (hw : w ∈ A)
      (inc : Angular.incident a b w i) (off : w ∉ S) (ext : v w ∉ U) :
      Disjoint (P i) U := by
    have outside : v w ∉ frontier U := mt (onCycle _ hw).mp off
    have atEnd : v w ∈ P i := jordanCurves_aux_arcEnds (web.arc _ hi)
      (inc.imp (fun h ↦ congrArg v h.symm) (fun h ↦ congrArg v h.symm))
    have sep := (roads i hi).resolve_left (fun h ↦ outside (h atEnd))
    obtain ⟨pre,eq⟩ := ruralDivisions_aux_arcInterior (web.arc i hi)
    have sub : closure U ∩ (P i \ {v (a i),v (b i)}) ⊆ U := by
      rintro t ⟨h,k⟩
      rw [closure_eq_self_union_frontier] at h
      exact h.resolve_right fun r ↦ Set.disjoint_left.mp sep k r
    apply Set.disjoint_left.mpr
    intro t ht tu
    obtain ⟨t',tu',tp'⟩ := mem_closure_iff.mp (eq.symm.subset ht) U dom.1 tu
    have inside := pre.subset_of_closure_inter_subset dom.1 ⟨t',tp',tu'⟩ sub
    have cw := closure_mono inside (eq.symm.subset atEnd)
    rw [closure_eq_self_union_frontier] at cw
    exact cw.elim ext outside
  have all := drain {w | v w ∉ U} (fun n _ ↦ rim n) (by
    rintro u us hu w _ ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact fun h ↦ Set.disjoint_left.mp
        (follow i hi _ (web.ends (.inl ⟨_,hi,rfl⟩)) (.inl rfl) us hu)
        (jordanCurves_aux_arcEnds (web.arc _ hi) (.inr rfl)) h
    exact fun h ↦ Set.disjoint_left.mp
      (follow i hi _ (web.ends (.inr ⟨_,hi,rfl⟩)) (.inr rfl) us hu)
      (jordanCurves_aux_arcEnds (web.arc _ hi) (.inl rfl)) h)
  have vertex (w) (hw : w ∈ A) : v w ∉ U := by
    by_cases h : w ∈ S
    · exact out ((onCycle w hw).mpr h)
    rw [active] at hw
    rcases hw with (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)|⟨n,rfl⟩
    · exact (all _ hi).1 h
    · exact (all _ hi).2 h
    exact rim _
  apply Set.disjoint_left.mpr
  rintro t ht (⟨w,hw,rfl⟩|h)
  · exact vertex w hw ht
  obtain ⟨i,m⟩ := Set.mem_iUnion.mp h
  obtain ⟨hi,hp⟩ := Set.mem_iUnion.mp m
  have left := web.ends (.inl ⟨i,hi,rfl⟩)
  have right := web.ends (.inr ⟨i,hi,rfl⟩)
  by_cases l : a i ∈ S
  · by_cases r : b i ∈ S
    · exact out (boundary _ hi l r hp) ht
    exact Set.disjoint_left.mp (follow _ hi _ right (.inr rfl) r (vertex _ right)) hp ht
  exact Set.disjoint_left.mp (follow _ hi _ left (.inl rfl) l (vertex _ left)) hp ht

end

section

variable {A : Set V} {v : V → ℂ} {P : E → Set ℂ} {x y z : V} {i j k : E}

private theorem ruralDivisions_aux_triangle (web : ruralDivisions_aux_web a b A H v P)
    {p : Fin 4 → V} (active : A = vertices a b H ∪ Set.range p)
    (rim : ∀ n, v (p n) ∈ sphere 0 1)
    (bound : ruralDivisions_aux_ink A H v P ⊆ closedBall 0 1)
    (xy : Edge a b H x y i) (xz : Edge a b H x z j) (yz : Edge a b H y z k)
    (only : ∀ t ∈ H, a t ∈ ({x,y,z} : Set V) → b t ∈ ({x,y,z} : Set V) →
      t = i ∨ t = j ∨ t = k)
    (drain : Drains a b H p {x,y,z}) :
    ∃ U, jordanCurves_aux_domain U ∧ U ⊆ ball 0 1 ∧
      jordanCurves_aux_face (ruralDivisions_aux_ink A H v P) U ∧
      ∀ w ∈ A, v w ∈ frontier U ↔ w ∈ ({x,y,z} : Set V) := by
  let K := P i ∪ P k ∪ P j
  have yx : Edge a b H y x i := ⟨xy.mem,xy.ends.symm,xy.diff.symm⟩
  have zx : Edge a b H z x j := ⟨xz.mem,xz.ends.symm,xz.diff.symm⟩
  have zy : Edge a b H z y k := ⟨yz.mem,yz.ends.symm,yz.diff.symm⟩
  have l := ruralDivisions_aux_edgeArc web xy
  have r := ruralDivisions_aux_edgeArc web yz
  have s := ruralDivisions_aux_edgeArc web xz
  have curve : jordanCurves_aux_curve K := by
    apply jordanCurves_aux_join (jordanCurves_aux_append l r
      (ruralDivisions_aux_joint web yx yz xz.diff)) s
    rintro t ⟨h|h,g⟩
    · exact .inl (ruralDivisions_aux_joint web xy xz yz.diff ⟨h,g⟩)
    exact .inr (ruralDivisions_aux_joint web zy zx xy.diff.symm ⟨h,g⟩)
  have sub : K ⊆ ruralDivisions_aux_ink A H v P := by
    rintro t ((h|h)|h)
    · exact .inr (Set.mem_biUnion xy.mem h)
    · exact .inr (Set.mem_biUnion yz.mem h)
    exact .inr (Set.mem_biUnion xz.mem h)
  obtain ⟨U,dom,fu,inside⟩ := ruralDivisions_aux_boundedSide curve (sub.trans bound)
  have onCycle (w) (hw : w ∈ A) : v w ∈ frontier U ↔ w ∈ ({x,y,z} : Set V) := by
    rw [fu]
    constructor
    · rintro ((h|h)|h)
      · exact ((xy.inc w).mp (web.vertex _ xy.mem w hw h)).imp id Or.inl
      · exact .inr ((yz.inc w).mp (web.vertex _ yz.mem w hw h))
      exact ((xz.inc w).mp (web.vertex _ xz.mem w hw h)).imp id Or.inr
    rintro (rfl|rfl|rfl)
    · exact .inl (.inl (jordanCurves_aux_arcEnds l (.inl rfl)))
    · exact .inl (.inr (jordanCurves_aux_arcEnds r (.inl rfl)))
    exact .inr (jordanCurves_aux_arcEnds s (.inr rfl))
  refine ⟨U,dom,inside,⟨dom.1,dom.2.1,?_,fu.subset.trans sub⟩,onCycle⟩
  apply ruralDivisions_aux_drain web active drain dom
    (fun n h ↦ ruralDivisions_aux_notOn (rim n) (inside h)) onCycle
  · intro t ht l r
    rw [fu]
    rcases only t ht l r with rfl|rfl|rfl
    · exact fun _ h ↦ .inl (.inl h)
    · exact fun _ h ↦ .inr h
    exact fun _ h ↦ .inl (.inr h)
  intro t ht
  rw [fu]
  by_cases eq : t = i ∨ t = j ∨ t = k
  · left
    rcases eq with rfl|rfl|rfl
    · exact fun _ h ↦ .inl (.inl h)
    · exact fun _ h ↦ .inr h
    exact fun _ h ↦ .inl (.inr h)
  right
  apply Set.disjoint_left.mpr
  rintro w ⟨h,off⟩ g
  have hit : w ∈ v '' A := by
    rcases g with (f|f)|f
    · exact web.meet _ ht _ xy.mem (fun e ↦ eq (.inl e)) ⟨h,f⟩
    · exact web.meet _ ht _ yz.mem (fun e ↦ eq (.inr (.inr e))) ⟨h,f⟩
    exact web.meet _ ht _ xz.mem (fun e ↦ eq (.inr (.inl e))) ⟨h,f⟩
  obtain ⟨u,hu,rfl⟩ := hit
  exact off ((web.vertex t ht u hu h).imp
    (fun e ↦ congrArg v e.symm) (fun e ↦ congrArg v e.symm))

end

/-- The part of a star that excludes the tips of its arms. -/
private def ruralDivisions_aux_body (v : V → ℂ) (S : Set V) (c : ℂ) (L : V → Set ℂ) :=
  insert c (⋃ x ∈ S, L x \ {v x})

private structure ruralDivisions_aux_star (v : V → ℂ) (S : Set V) (c : ℂ) (L : V → Set ℂ) :
    Prop where
  arc : ∀ x ∈ S, jordanCurves_aux_arc (L x) c (v x)
  meet : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → L x ∩ L y ⊆ {c}

private theorem ruralDivisions_aux_starPair {v : V → ℂ} {x y : V} (xy : x ≠ y)
    {P : Set ℂ} (arc : jordanCurves_aux_arc P (v x) (v y)) :
    ∃ c L, ruralDivisions_aux_star v {x,y} c L ∧
      ruralDivisions_aux_body v {x,y} c L ⊆ P \ {v x,v y} := by
  classical
  obtain ⟨c,hc,A,B,l,r,ab,m⟩ := ruralDivisions_aux_halve arc
  let L (w : V) := if w = x then A else B
  have lx : L x = A := by simp [L]
  have ly : L y = B := by simp [L, xy.symm]
  refine ⟨c,L,⟨?_,?_⟩,?_⟩
  · rintro w (rfl|rfl)
    · rwa [lx]
    rwa [ly]
  · rintro w (rfl|rfl) t (rfl|rfl) h
    · exact (h rfl).elim
    · rwa [lx,ly]
    · rw [ly,lx,Set.inter_comm]
      exact m
    exact (h rfl).elim
  rintro z (rfl|h)
  · exact hc
  obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
  obtain ⟨hw',ha⟩ := Set.mem_iUnion.mp hw
  rcases hw' with rfl|rfl
  · rw [lx] at ha
    refine ⟨ab.subset (.inl ha.1),?_⟩
    rintro (e|e)
    · exact ha.2 e
    have g : z = c := m ⟨ha.1,jordanCurves_aux_arcEnds r (.inr e)⟩
    exact hc.2 (.inr (g.symm.trans e))
  rw [ly] at ha
  refine ⟨ab.subset (.inr ha.1),?_⟩
  rintro (e|e)
  · have g : z = c := m ⟨jordanCurves_aux_arcEnds l (.inr e),ha.1⟩
    exact hc.2 (.inl (g.symm.trans e))
  exact ha.2 e

private theorem ruralDivisions_aux_starTriple {v : V → ℂ} {x y z : V}
    {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    (hx : v x ∈ frontier U) (hy : v y ∈ frontier U) (hz : v z ∈ frontier U)
    (xy : v x ≠ v y) (xz : v x ≠ v z) (yz : v y ≠ v z) :
    ∃ c L, ruralDivisions_aux_star v {x,y,z} c L ∧
      ruralDivisions_aux_body v {x,y,z} c L ⊆ U ∧
      ∀ w ∈ frontier U, ∃ F t, jordanCurves_aux_arc F w t ∧
        F \ {w} ⊆ U \ ruralDivisions_aux_body v {x,y,z} c L := by
  classical
  obtain ⟨c,cu,A,B,C,l,r,q,sa,sb,sc,ab,ac,bc,free⟩ :=
    ruralDivisions_aux_fork dom hx hy hz xy xz yz
  let L (w : V) := if w = x then A else if w = y then B else C
  have lx : L x = A := by simp [L]
  have ly : L y = B := by simp [L,show y ≠ x from fun e ↦ xy (congrArg v e.symm)]
  have lz : L z = C := by
    simp [L,show z ≠ x from fun e ↦ xz (congrArg v e.symm),
      show z ≠ y from fun e ↦ yz (congrArg v e.symm)]
  have sub : ruralDivisions_aux_body v {x,y,z} c L ⊆ U ∩ (A ∪ B ∪ C) := by
    rintro t (rfl|h)
    · exact ⟨cu,.inr (jordanCurves_aux_arcEnds q (.inl rfl))⟩
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
    obtain ⟨hw',ha⟩ := Set.mem_iUnion.mp hw
    rcases hw' with rfl|rfl|rfl
    · rw [lx] at ha
      exact ⟨sa ha,.inl (.inl ha.1)⟩
    · rw [ly] at ha
      exact ⟨sb ha,.inl (.inr ha.1)⟩
    rw [lz] at ha
    exact ⟨sc ha,.inr ha.1⟩
  refine ⟨c,L,⟨?_,?_⟩,sub.trans Set.inter_subset_left,?_⟩
  · rintro w (rfl|rfl|rfl) <;> first | rwa [lx] | rwa [ly] | rwa [lz]
  · rintro w (rfl|rfl|rfl) t (rfl|rfl|rfl) h <;>
      first | exact (h rfl).elim | (simp only [lx,ly,lz]; first | assumption |
        (rwa [Set.inter_comm]))
  intro w hw
  obtain ⟨F,t,f,fs⟩ := free w hw
  exact ⟨F,t,f,fun _ h ↦ ⟨(fs h).1,fun k ↦ (fs h).2 (sub k).2⟩⟩

private theorem ruralDivisions_aux_starOne {v : V → ℂ} {x : V} {W D F : Set ℂ} {y : ℂ}
    (op : IsOpen W) (atx : v x ∈ W) (f : jordanCurves_aux_arc F (v x) y)
    (inside : F \ {v x} ⊆ D) :
    ∃ c L, ruralDivisions_aux_star v {x} c L ∧ ruralDivisions_aux_body v {x} c L ⊆ W ∩ D := by
  obtain ⟨g,inj,rfl⟩ := f
  have h := jordanCurves_aux_injExtend g inj
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp (op.preimage g.continuous_extend)
    0 (by simpa using atx)
  let t : ℝ := min (r/2) 1
  have l : 0 < t := lt_min (by linarith) zero_lt_one
  have s : Set.Icc 0 t ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc le_rfl (min_le_right _ _)
  let C := g.extend '' Set.Icc 0 t
  have c := jordanCurves_aux_interval g.continuous_extend l (h.mono s)
  rw [g.extend_zero] at c
  have ne : g.extend t ≠ v x := by
    intro e
    exact l.ne' (h (s (Set.right_mem_Icc.mpr l.le)) (Set.left_mem_Icc.mpr zero_le_one)
      (e.trans g.extend_zero.symm))
  have short : C \ {v x} ⊆ W ∩ D := by
    rintro _ ⟨⟨a,ha,rfl⟩,off⟩
    have ar : a < r := (ha.2.trans (min_le_left _ _)).trans_lt (by linarith)
    exact ⟨sub (show a ∈ ball (0 : ℝ) r by simpa [Real.norm_of_nonneg ha.1] using ar),
      inside ⟨⟨⟨_,s ha⟩,(g.extend_apply (s ha)).symm⟩,off⟩⟩
  refine ⟨g.extend t,fun _ ↦ C,⟨?_,?_⟩,?_⟩
  · rintro _ rfl
    exact jordanCurves_aux_reverse c
  · rintro _ rfl _ rfl h
    exact (h rfl).elim
  simp only [ruralDivisions_aux_body,Set.biUnion_singleton]
  exact Set.insert_subset (short ⟨⟨_,Set.right_mem_Icc.mpr l.le,rfl⟩,ne⟩) short

private theorem ruralDivisions_aux_apartFaces {X U W : Set ℂ}
    (s : jordanCurves_aux_face X U) (t : jordanCurves_aux_face X W)
    (ne : U ≠ W) : Disjoint U W := by
  by_contra bad
  apply ne
  apply Set.Subset.antisymm
  · exact fun _ h ↦ by_contra fun k ↦ bad (jordanCurves_aux_avoidFace t s.2.1.2 s.2.2.1 h k)
  exact fun _ h ↦ by_contra fun k ↦ bad (jordanCurves_aux_avoidFace s t.2.1.2 t.2.2.1 h k).symm

private theorem ruralDivisions_aux_coreActive [Finite V] {A : Set V} {p : Fin n → V}
    (fit : Rural.Fit a b H A p) : A = vertices a b H ∪ Set.range p := by
  apply Set.Subset.antisymm _ (Set.union_subset fit.inside fit.rim)
  intro w hw
  by_contra off
  have sub : ({w} : Set V) ⊆ A \ Set.range p :=
    Set.singleton_subset_iff.mpr ⟨hw,fun h ↦ off (.inr h)⟩
  have big := fit.four _ sub (Set.singleton_nonempty w)
  have none : fringe a b H (A \ {w}) {w} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨_,_,rfl,i,hi,⟨l,_⟩|⟨_,l⟩⟩
    · exact off (.inl (.inl ⟨_,hi,l⟩))
    exact off (.inl (.inr ⟨_,hi,l⟩))
  simp [none] at big

/-- A two-node flap takes an open edge and a three-node flap takes an
open face. In both cases the supporting set determines the node set. -/
private structure ruralDivisions_aux_zone (v : V → ℂ) (Z : Set V) (H : Set E)
    (P : E → Set ℂ) (X : Set ℂ) (S : Set V) (c : ℂ) (L : V → Set ℂ) (D : Set ℂ) :
    Prop where
  star : ruralDivisions_aux_star v S c L
  part : ruralDivisions_aux_body v S c L ⊆ D
  sub : D ⊆ ball 0 1 \ (v '' Z)
  site : (∃ e ∈ H, D ⊆ P e ∧ ∀ w ∈ Z, v w ∈ P e ↔ w ∈ S) ∨
    (jordanCurves_aux_face X D ∧ (∀ w ∈ Z, v w ∈ frontier D ↔ w ∈ S) ∧
      ∀ w ∈ frontier D, ∃ F t, jordanCurves_aux_arc F w t ∧
        F \ {w} ⊆ D \ ruralDivisions_aux_body v S c L)

private theorem ruralDivisions_aux_zones [LinearOrder V] [Fintype V]
    {R : Set (V × V)} {Z S : Set V} {p : Fin 4 → V} {v : Node V → ℂ}
    {P : Link V → Set ℂ} (fit : Rural.Fit Prod.fst Prod.snd R Z p)
    (web : ruralDivisions_aux_web src dst (pt '' Z) (base R) v P)
    (rim : ∀ n, v (pt (p n)) ∈ sphere 0 1)
    (bound : ruralDivisions_aux_ink (pt '' Z) (base R) v P ⊆
      ball 0 1 ∪ v '' Set.range (pt ∘ p))
    (h : Suitable R Z S) (large : 2 ≤ S.ncard) :
    ∃ c L D, ruralDivisions_aux_zone (v ∘ pt) Z (base R) P
      (ruralDivisions_aux_ink (pt '' Z) (base R) v P) S c L D := by
  have inj : Set.InjOn (v ∘ pt) Z := fun _ hw _ ht eq ↦
    Sum.inl.inj (web.one ⟨_,hw,rfl⟩ ⟨_,ht,rfl⟩ eq)
  rcases large.eq_or_lt with e|e
  · obtain ⟨x,y,ne,rfl⟩ := Set.ncard_eq_two.mp e.symm
    obtain ⟨j,xy⟩ := h.link (x := x) (y := y) (by simp) (by simp) ne
    have arc := ruralDivisions_aux_edgeArc web xy
    obtain ⟨c,L,st,part⟩ := ruralDivisions_aux_starPair (v := v ∘ pt) ne arc
    have marks (w) (hw : w ∈ Z) : v (pt w) ∈ P j ↔ w ∈ ({x,y} : Set V) := by
      constructor
      · intro hit
        exact ((xy.inc _).mp (web.vertex _ xy.mem _ ⟨w,hw,rfl⟩ hit)).imp
          Sum.inl.inj Sum.inl.inj
      rintro (rfl|rfl)
      · exact jordanCurves_aux_arcEnds (ruralDivisions_aux_edgeArc web xy) (.inl rfl)
      exact jordanCurves_aux_arcEnds (ruralDivisions_aux_edgeArc web xy) (.inr rfl)
    refine ⟨c,L,_,st,part,?_,.inl ⟨j,xy.mem,Set.sdiff_subset,marks⟩⟩
    rintro t ⟨ht,off⟩
    have free : t ∉ (v ∘ pt) '' Z := by
      rintro ⟨w,hw,rfl⟩
      exact off (((marks w hw).mp ht).imp (congrArg (v ∘ pt)) (congrArg (v ∘ pt)))
    refine ⟨(bound (.inr (Set.mem_biUnion xy.mem ht))).resolve_right ?_,free⟩
    rintro ⟨_,⟨n,rfl⟩,rfl⟩
    exact free ⟨p n,fit.rim ⟨n,rfl⟩,rfl⟩
  obtain ⟨x,y,z,dxy,dxz,dyz,rfl⟩ := Set.ncard_eq_three.mp (le_antisymm h.size e)
  obtain ⟨j,xy⟩ := h.link (x := x) (y := y) (by simp) (by simp) dxy
  obtain ⟨k,xz⟩ := h.link (x := x) (y := z) (by simp) (by simp) dxz
  obtain ⟨i,yz⟩ := h.link (x := y) (y := z) (by simp) (by simp) dyz
  have drain := noPocket (B := ∅) fit (by simp) h (by simp)
  rw [show drawn R ∅ = base R by simp [drawn]] at drain
  simp only [Set.image_insert_eq,Set.image_singleton] at drain
  have cl : ruralDivisions_aux_ink (pt '' Z) (base R) v P ⊆ closedBall 0 1 := by
    apply bound.trans (Set.union_subset ball_subset_closedBall _)
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact sphere_subset_closedBall (rim n)
  obtain ⟨U,dom,small,face,onU⟩ := ruralDivisions_aux_triangle web
    (ruralDivisions_aux_coreActive (baseFit fit)) rim cl xy xz yz
    (fun t ht ↦ triangleOnly xy xz yz ∅ t (.inl ht)) drain
  have labels (w) (hw : w ∈ Z) : v (pt w) ∈ frontier U ↔ w ∈ ({x,y,z} : Set V) := by
    simpa [pt] using (onU (pt w) ⟨w,hw,rfl⟩)
  have hx := h.retained (show x ∈ ({x,y,z} : Set V) from .inl rfl)
  have hy := h.retained (show y ∈ ({x,y,z} : Set V) from .inr (.inl rfl))
  have hz := h.retained (show z ∈ ({x,y,z} : Set V) from .inr (.inr rfl))
  obtain ⟨c,L,st,part,gap⟩ := ruralDivisions_aux_starTriple (v := v ∘ pt)
    (x := x) (y := y) (z := z) dom ((labels x hx).mpr (by simp)) ((labels y hy).mpr (by simp))
    ((labels z hz).mpr (by simp)) (inj.ne hx hy dxy) (inj.ne hx hz dxz) (inj.ne hy hz dyz)
  refine ⟨c,L,U,st,part,?_,.inr ⟨face,labels,gap⟩⟩
  intro t ht
  refine ⟨small ht,?_⟩
  rintro ⟨w,hw,rfl⟩
  exact Set.disjoint_left.mp face.2.2.1 ht (.inl ⟨_,⟨w,hw,rfl⟩,rfl⟩)

section

variable {I : Type} {T : Set I} {Z : Set V} {N : I → Set V} {v : V → ℂ}
    {P : E → Set ℂ} {X : Set ℂ} {c : I → ℂ} {L : I → V → Set ℂ} {D : I → Set ℂ}

private theorem ruralDivisions_aux_separate
    (sub : ∀ i, N i ⊆ Z) (inj : Injective N)
    (inc : ∀ e ∈ H, P e ⊆ X)
    (meet : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → P e ∩ P f ⊆ v '' Z)
    (zones : ∀ i ∈ T, ruralDivisions_aux_zone v Z H P X (N i) (c i) (L i) (D i)) :
    T.PairwiseDisjoint D := by
  intro i hi j hj ne
  have same {K : Set ℂ} (a : ∀ w ∈ Z, v w ∈ K ↔ w ∈ N i)
      (b : ∀ w ∈ Z, v w ∈ K ↔ w ∈ N j) : False := by
    apply ne
    apply inj
    exact Set.Subset.antisymm
      (fun w h ↦ (b _ (sub i h)).mp ((a _ (sub i h)).mpr h))
      (fun w h ↦ (a _ (sub j h)).mp ((b _ (sub j h)).mpr h))
  rcases (zones i hi).site with ⟨e,he,se,ae⟩|⟨s,as',_⟩ <;>
    rcases (zones j hj).site with ⟨f,hf,sf,af⟩|⟨t,at',_⟩
  · have diff : e ≠ f := by rintro rfl; exact same ae af
    exact Set.disjoint_left.mpr fun _ h k ↦ ((zones i hi).sub h).2
      (meet _ he _ hf diff ⟨se h,sf k⟩)
  · exact t.2.2.1.symm.mono_left (se.trans (inc e he))
  · exact s.2.2.1.mono_right (sf.trans (inc f hf))
  exact ruralDivisions_aux_apartFaces s t fun e ↦ same as' (by rw [e]; exact at')

/-- Use a spare sector of a triangular face when the node is on its
boundary. Otherwise the chosen arc is shortened off all closed faces. -/
private theorem ruralDivisions_aux_spur [Finite I]
    (inc : ∀ e ∈ H, P e ⊆ X)
    (zones : ∀ i ∈ T, ruralDivisions_aux_zone v Z H P X (N i) (c i) (L i) (D i))
    (apart : T.PairwiseDisjoint D) {x : V} (hx : v x ∈ X)
    (free : ruralDivisions_aux_free X (v x)) {W : Set ℂ} (op : IsOpen W) (mem : v x ∈ W) :
    ∃ o M, ruralDivisions_aux_star v {x} o M ∧
      ruralDivisions_aux_body v {x} o M ⊆ W ∩ (ball 0 1 \ X) ∧
      ∀ i ∈ T, Disjoint (ruralDivisions_aux_body v {x} o M)
        (ruralDivisions_aux_body v (N i) (c i) (L i)) := by
  let J := {i ∈ T | jordanCurves_aux_face X (D i)}
  by_cases touch : ∃ i ∈ J, v x ∈ closure (D i)
  · obtain ⟨i,⟨hi,s⟩,cl⟩ := touch
    have off := Set.disjoint_left.mp s.2.2.1.symm hx
    have bd : v x ∈ frontier (D i) := ⟨cl,fun h ↦ off (interior_subset h)⟩
    have site := (zones i hi).site.resolve_left (by
      rintro ⟨e,he,d,_⟩
      obtain ⟨y,hy⟩ := s.2.1.nonempty
      exact Set.disjoint_left.mp s.2.2.1 hy (inc _ he (d hy)))
    obtain ⟨F,y,f,sub⟩ := site.2.2 _ bd
    obtain ⟨o,M,st,part⟩ := ruralDivisions_aux_starOne (v := v) (x := x) op mem f sub
    refine ⟨o,M,st,?_,?_⟩
    · intro w hw
      have k := part hw
      exact ⟨k.1,((zones i hi).sub k.2.1).1,Set.disjoint_left.mp s.2.2.1 k.2.1⟩
    intro j hj
    by_cases eq : i = j
    · subst j
      exact Set.disjoint_left.mpr fun _ h ↦ (part h).2.2
    exact (apart hi hj eq).mono (fun _ h ↦ (part h).2.1) (zones j hj).part
  let K := ⋃ i ∈ J, closure (D i)
  have closed : IsClosed K := J.toFinite.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have off : v x ∉ K := by
    intro h
    obtain ⟨i,m⟩ := Set.mem_iUnion.mp h
    obtain ⟨hi,w⟩ := Set.mem_iUnion.mp m
    exact touch ⟨i,hi,w⟩
  obtain ⟨F,y,f,sub⟩ := free
  obtain ⟨o,M,st,part⟩ := ruralDivisions_aux_starOne (v := v) (x := x)
    (op.sdiff closed) ⟨mem,off⟩ f sub
  refine ⟨o,M,st,fun _ h ↦ ⟨(part h).1.1,(part h).2⟩,?_⟩
  intro i hi
  apply Set.disjoint_left.mpr
  intro w hw k
  have dw := (zones i hi).part k
  rcases (zones i hi).site with ⟨e,he,s,_⟩|⟨s,_⟩
  · exact (part hw).2.2 (inc _ he (s dw))
  exact (part hw).1.2 (Set.mem_biUnion (show i ∈ J from ⟨hi,s⟩) (subset_closure dw))

end

section

variable {I : Type} [Finite I] {N : I → Set V} {Z : Set V} {v : V → ℂ} {P : E → Set ℂ}
    {X : Set ℂ}

/-- Choose the incidence stars simultaneously. The singletons occupy
pairwise disjoint small neighborhoods of their respective nodes. -/
private theorem ruralDivisions_aux_stars [Finite V]
    (sub : ∀ i, N i ⊆ Z) (inj : Injective N) (one : Set.InjOn v Z)
    (ink : v '' Z ⊆ X) (inc : ∀ e ∈ H, P e ⊆ X)
    (meet : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → P e ∩ P f ⊆ v '' Z)
    (free : ∀ x ∈ Z, ruralDivisions_aux_free X (v x))
    (zones : ∀ i, 2 ≤ (N i).ncard → ∃ c L D, ruralDivisions_aux_zone v Z H P X (N i) c L D) :
    ∃ (c : I → ℂ) (L : I → V → Set ℂ), (∀ i, (N i).Nonempty → ruralDivisions_aux_star v (N i) (c i) (L i) ∧
      ruralDivisions_aux_body v (N i) (c i) (L i) ⊆ ball 0 1 \ (v '' Z)) ∧
      ∀ i j, (N i).Nonempty → (N j).Nonempty → i ≠ j →
        Disjoint (ruralDivisions_aux_body v (N i) (c i) (L i))
          (ruralDivisions_aux_body v (N j) (c j) (L j)) := by
  classical
  let T := {i | 2 ≤ (N i).ncard}
  choose! c L D good using zones
  have big : ∀ i ∈ T, ruralDivisions_aux_zone v Z H P X (N i) (c i) (L i) (D i) := good
  have apart := ruralDivisions_aux_separate sub inj inc meet big
  obtain ⟨W,w,sep⟩ := (Set.finite_range v).t2_separation
  have singleton (i) (live : (N i).Nonempty) (small : i ∉ T) :
      ∃ o M, ruralDivisions_aux_star v (N i) o M ∧
        ruralDivisions_aux_body v (N i) o M ⊆ ball 0 1 \ (v '' Z) ∧
        (∃ x ∈ Z, N i = {x} ∧ ruralDivisions_aux_body v (N i) o M ⊆ W (v x)) ∧
        ∀ j ∈ T, Disjoint (ruralDivisions_aux_body v (N i) o M)
          (ruralDivisions_aux_body v (N j) (c j) (L j)) := by
    have pos := (Set.ncard_pos (Set.toFinite _)).mpr live
    change ¬ 2 ≤ (N i).ncard at small
    obtain ⟨x,e⟩ := Set.ncard_eq_one.mp (show (N i).ncard = 1 by omega)
    have hx := sub i (show x ∈ N i by rw [e]; exact Set.mem_singleton x)
    obtain ⟨o,M,st,part,out⟩ := ruralDivisions_aux_spur inc big apart
      (ink ⟨x,hx,rfl⟩) (free _ hx) (w _).2 (w _).1
    rw [e]
    exact ⟨o,M,st,fun _ h ↦ ⟨(part h).2.1,fun b ↦ (part h).2.2 (ink b)⟩,
      ⟨x,hx,rfl,fun _ h ↦ (part h).1⟩,out⟩
  choose! o M sm using singleton
  refine ⟨fun i ↦ if i ∈ T then c i else o i,fun i ↦ if i ∈ T then L i else M i,?_,?_⟩
  · intro i live
    dsimp only
    split_ifs with h
    · exact ⟨(big i h).star,(big i h).part.trans (big i h).sub⟩
    exact ⟨(sm i live h).1,(sm i live h).2.1⟩
  intro i j li lj ne
  dsimp only
  split_ifs with hi hj hj
  · exact (apart hi hj ne).mono (big i hi).part (big j hj).part
  · exact ((sm j lj hj).2.2.2 i hi).symm
  · exact (sm i li hi).2.2.2 j hj
  obtain ⟨x,hx,ex,sx⟩ := (sm i li hi).2.2.1
  obtain ⟨y,hy,ey,sy⟩ := (sm j lj hj).2.2.1
  have diff : v x ≠ v y := one.ne hx hy fun e ↦ ne
    (inj (ex.trans ((congrArg (fun t ↦ ({t} : Set V)) e).trans ey.symm)))
  exact (sep (Set.mem_range_self x) (Set.mem_range_self y) diff).mono sx sy

end

/-- Place unused labels at unused points of the unit circle. -/
private theorem ruralDivisions_aux_spare [Finite V] (v : V → ℂ) :
    ∃ f : V → ℂ, Injective f ∧ ∀ x, f x ∈ sphere 0 1 \ Set.range v := by
  have inf : (sphere (0 : ℂ) 1).Infinite := by
    have inj : Set.InjOn ruralDivisions_aux_at (Set.Ioo 0 Real.pi) := by
      intro a ha b hb eq
      exact ruralDivisions_aux_atInj (by linarith [ha.1,hb.2,Real.pi_pos])
        (by linarith [hb.1,ha.2,Real.pi_pos]) eq
    apply ((Set.Ioo_infinite Real.pi_pos).image inj).mono
    rintro _ ⟨s,_,rfl⟩
    exact ruralDivisions_aux_atSphere s
  let e := Set.Infinite.natEmbedding _ (inf.sdiff (Set.finite_range v))
  let := Fintype.ofFinite V
  let g := Fintype.equivFin V
  exact ⟨fun x ↦ (e (g x).val).val,fun _ _ eq ↦
    g.injective (Fin.ext (e.injective (Subtype.ext eq))),fun _ ↦ (e _).property⟩

private theorem ruralDivisions_aux_finish [Finite V] {G : Graph V E} {A : Set V}
    {p : Fin 4 → V} {v : V → ℂ} {P : E → Set ℂ}
    (one : Set.InjOn v A) (bound : ∀ x ∈ A, v x ∈ closedBall 0 1)
    (rim : ∀ i, p i ∈ A ∧ v (p i) = ruralDivisions_aux_at (ruralDivisions_aux_quarter i))
    (ends : ∀ i, G.tail i ∈ A ∧ G.head i ∈ A ∧ G.tail i ≠ G.head i)
    (arc : ∀ i, jordanCurves_aux_arc (P i) (v (G.tail i)) (v (G.head i)))
    (inside : ∀ i, P i ⊆ ball 0 1 ∪ v '' A)
    (vertex : ∀ i x, x ∈ A → v x ∈ P i → x = G.tail i ∨ x = G.head i)
    (meet : ∀ i j, i ≠ j → P i ∩ P j ⊆ v '' A) :
    ruralDivisions_aux_embedded G p := by
  classical
  obtain ⟨f,inj,spare⟩ := ruralDivisions_aux_spare v
  let w : V → ℂ := fun x ↦ if x ∈ A then v x else f x
  have active {x} (h : x ∈ A) : w x = v x := by simp [w,h]
  have wi : Injective w := by
    intro x y e
    unfold w at e
    split_ifs at e with h k k
    · exact one h k e
    · exact ((spare y).2 ⟨x,e⟩).elim
    · exact ((spare x).2 ⟨y,e.symm⟩).elim
    exact inj e
  let u : V ↪ Sphere := ⟨fun x ↦ (w x : Sphere),OnePoint.coe_injective.comp wi⟩
  let Q i := PlaneWall.liftPlane (P i)
  have shape (i) : if G.tail i = G.head i then Curve (Q i) ∧ u (G.tail i) ∈ Q i
      else Arc (Q i) (u (G.tail i)) (u (G.head i)) := by
    simp only [ite_eq_right (ends i).2.2]
    change Arc _ (w _ : Sphere) (w _ : Sphere)
    rw [active (ends i).1,active (ends i).2.1]
    exact ruralDivisions_aux_asArc (arc i)
  have hits (i x) (h : u x ∈ Q i) : x = G.tail i ∨ x = G.head i := by
    obtain ⟨t,ht,e⟩ := h
    have tw : t = w x := OnePoint.coe_injective e
    subst t
    by_cases hx : x ∈ A
    · rw [active hx] at ht
      exact vertex i x hx ht
    have eq : w x = f x := by simp [w,hx]
    rw [eq] at ht
    rcases inside i ht with h|⟨y,_,g⟩
    · exact (ruralDivisions_aux_notOn (spare x).1 h).elim
    exact ((spare x).2 ⟨y,g⟩).elim
  have crosses (i j) (ne : i ≠ j) : Q i ∩ Q j ⊆ Set.range u := by
    rintro _ ⟨⟨z,hz,rfl⟩,t,ht,e⟩
    have eq : t = z := OnePoint.coe_injective e
    subst t
    obtain ⟨x,hx,rfl⟩ := meet i j ne ⟨hz,ht⟩
    exact ⟨x,congrArg (fun z : ℂ ↦ (z : Sphere)) (active hx)⟩
  refine ⟨⟨u,Q,shape,hits,crosses⟩,?_,?_⟩
  · rintro _ (⟨x,rfl⟩|h)
    · refine ⟨w x,?_,rfl⟩
      by_cases hx : x ∈ A
      · rw [active hx]; exact bound x hx
      simpa [w,hx] using sphere_subset_closedBall (spare x).1
    obtain ⟨i,z,hz,rfl⟩ := Set.mem_iUnion.mp h
    refine ⟨z,?_,rfl⟩
    rcases inside i hz with h|⟨x,hx,rfl⟩
    · exact ball_subset_closedBall h
    exact bound x hx
  change Circular _ (u ∘ p)
  have eq : u ∘ p = fun i ↦ (ruralDivisions_aux_at (ruralDivisions_aux_quarter i) : Sphere) :=
    funext fun i ↦ congrArg (fun z : ℂ ↦ (z : Sphere)) ((active (rim i).1).trans (rim i).2)
  rw [eq]
  exact ruralDivisions_aux_circle

private theorem ruralDivisions_aux_starDrawing [Finite V] {I : Type} [Finite I]
    {N : I → Set V} {p : Fin 4 → V} {Z : Set V} {v : V → ℂ}
    {c : I → ℂ} {L : I → V → Set ℂ} (sub : ∀ i, N i ⊆ Z)
    (one : Set.InjOn v Z) (bound : ∀ x ∈ Z, v x ∈ closedBall 0 1)
    (rim : ∀ i, p i ∈ Z ∧ v (p i) = ruralDivisions_aux_at (ruralDivisions_aux_quarter i))
    (stars : ∀ i, (N i).Nonempty → ruralDivisions_aux_star v (N i) (c i) (L i) ∧
      ruralDivisions_aux_body v (N i) (c i) (L i) ⊆ ball 0 1 \ (v '' Z))
    (apart : ∀ i j, (N i).Nonempty → (N j).Nonempty → i ≠ j →
      Disjoint (ruralDivisions_aux_body v (N i) (c i) (L i))
        (ruralDivisions_aux_body v (N j) (c j) (L j))) :
    ruralDivisions_aux_embedded (ruralDivisions_aux_allNodes N) (Sum.inr ∘ p) := by
  let A : Set (I ⊕ V) := {w | Sum.elim (fun i ↦ (N i).Nonempty) (fun x ↦ x ∈ Z) w}
  let u := Sum.elim c v
  let P (e : {p : I × V // p.2 ∈ N p.1}) := L e.val.1 e.val.2
  let B (i) := ruralDivisions_aux_body v (N i) (c i) (L i)
  have center (i) : c i ∈ B i := .inl rfl
  have miss (i) (h : (N i).Nonempty) (x) (hx : x ∈ Z) : c i ≠ v x :=
    fun e ↦ ((stars i h).2 (center i)).2 ⟨x,hx,e.symm⟩
  have ci (i j) (h : (N i).Nonempty) (k : (N j).Nonempty) (e : c i = c j) : i = j :=
    by_contra fun ne ↦ Set.disjoint_left.mp (apart i j h k ne) (center i) (e.symm ▸ center j)
  have covered (i x) (hx : x ∈ N i) {t : ℂ} (ht : t ∈ L i x) (ne : t ≠ v x) : t ∈ B i :=
    .inr (Set.mem_biUnion hx ⟨ht,ne⟩)
  have ua (i) (h : (N i).Nonempty) : c i ∈ u '' A := ⟨Sum.inl i,h,rfl⟩
  have ub (x) (h : x ∈ Z) : v x ∈ u '' A := ⟨Sum.inr x,h,rfl⟩
  apply ruralDivisions_aux_finish (A := A) (P := P) (v := u)
  · rintro (i|x) h (j|y) k eq
    · exact congrArg Sum.inl (ci i j h k eq)
    · exact (miss i h y k eq).elim
    · exact (miss j k x h eq.symm).elim
    exact congrArg Sum.inr (one h k eq)
  · rintro (i|x) h
    · exact ball_subset_closedBall ((stars i h).2 (center i)).1
    exact bound x h
  · exact fun i ↦ rim i
  · rintro ⟨⟨i,x⟩,hx⟩
    exact ⟨⟨x,hx⟩,sub i hx,Sum.inl_ne_inr⟩
  · rintro ⟨⟨i,x⟩,hx⟩
    exact (stars i ⟨x,hx⟩).1.arc x hx
  · rintro ⟨⟨i,x⟩,hx⟩ t ht
    by_cases e : t = v x
    · exact .inr (e.symm ▸ ub x (sub i hx))
    exact .inl ((stars i ⟨x,hx⟩).2 (covered i x hx ht e)).1
  · rintro ⟨⟨i,x⟩,hx⟩ (j|y) h hit
    · have atj := covered i x hx (t := c j) hit (miss j h x (sub i hx))
      have e : j = i := by_contra fun ne ↦
        Set.disjoint_left.mp (apart j i h ⟨x,hx⟩ ne) (center j) atj
      exact .inl (congrArg Sum.inl e)
    right
    apply congrArg Sum.inr
    apply one h (sub i hx)
    exact by_contra fun ne ↦ ((stars i ⟨x,hx⟩).2
      (covered i x hx (t := v y) hit ne)).2 ⟨y,h,rfl⟩
  rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ ne t ⟨hi,hj⟩
  by_cases e : i = j
  · subst j
    have diff : x ≠ y := fun eq ↦ ne (Subtype.ext (Prod.ext rfl eq))
    have eq : t = c i := (stars i ⟨x,hx⟩).1.meet x hx y hy diff ⟨hi,hj⟩
    exact eq.symm ▸ ua i ⟨x,hx⟩
  by_cases l : t = v x
  · exact l.symm ▸ ub x (sub i hx)
  by_cases r : t = v y
  · exact r.symm ▸ ub y (sub j hy)
  exact (Set.disjoint_left.mp (apart i j ⟨x,hx⟩ ⟨y,hy⟩ e)
    (covered _ _ hx hi l) (covered _ _ hy hj r)).elim

/-- Graph Minors XIII (8.6), drawing the incidence graph. The four-linked
core supplies a plane drawing with ordered boundary. Its open edges and
the triangular faces carry the stars with two and three nodes. -/
theorem ruralDivisions_aux_geometric [Fintype V] {G : Graph V E}
    {p : Fin 4 → V} {Z : Set V} {D : Flaps V E}
    (inj : Injective p) (flat : ¬ ruralDivisions_aux_cross G p)
    (record : ruralDivisions_aux_record G p Z D) : rural G p D := by
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let R := roads G.tail G.head Set.univ Set.univ Z
  let N := D.nodes G p
  obtain ⟨div,fit,_,labels⟩ := ruralDivisions_aux_recordSound inj flat record
  have good (i) : Suitable R Z (N i) :=
    ⟨(labels i).1,(div.2.2.2.2.2 i).2.1,fun x hx y hy ne ↦
      ⟨(x,y),(labels i).2 x hx y hy ne,.inl ⟨rfl,rfl⟩⟩⟩
  have bf := baseFit fit
  obtain ⟨v,P,web,rim,bound⟩ := ruralDivisions_aux_coreWeb bf (coreSimple R) _
    ruralDivisions_aux_quarters
  rw [← ruralDivisions_aux_coreActive bf] at web bound
  let X := ruralDivisions_aux_ink (pt '' Z) (base R) v P
  have sph (i) : v (pt (p i)) ∈ sphere 0 1 := by
    change v ((pt ∘ p) i) ∈ _
    rw [rim]
    exact ruralDivisions_aux_atSphere _
  have one : Set.InjOn (v ∘ pt) Z :=
    fun _ hx _ hy e ↦ Sum.inl.inj (web.one ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩ e)
  have sub (i) : N i ⊆ Z := (good i).retained
  have ink : (v ∘ pt) '' Z ⊆ X := by
    rw [Set.image_comp]
    exact Set.subset_union_left
  have inc (e) (he : e ∈ base R) : P e ⊆ X := fun _ h ↦ .inr (Set.mem_biUnion he h)
  have meet (e) (he : e ∈ base R) (f) (hf : f ∈ base R) (ne : e ≠ f) :
      P e ∩ P f ⊆ (v ∘ pt) '' Z := by
    rw [Set.image_comp]
    exact web.meet _ he _ hf ne
  obtain ⟨c,L,st,apart⟩ := ruralDivisions_aux_stars sub div.2.2.2.1 one ink inc meet
    (fun x hx ↦ web.free _ ⟨x,hx,rfl⟩)
    (fun i ↦ ruralDivisions_aux_zones fit web sph bound (good i))
  apply ruralDivisions_aux_restrictNodes div
  refine ruralDivisions_aux_starDrawing sub one ?_
    (fun i ↦ ⟨fit.rim ⟨i,rfl⟩,rim i⟩) st apart
  intro x hx
  rcases bound (ink ⟨x,hx,rfl⟩) with h|⟨_,⟨i,rfl⟩,e⟩
  · exact ball_subset_closedBall h
  exact e ▸ sphere_subset_closedBall (sph i)

end

namespace ruralDivisions_aux_instance

open ruralDivisions_aux_expr (lit peek)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:65 " -ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.sub
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

/-- For the last grouping in (8.6) enumerate each distinct label exactly
once. Zero is reserved for an item which contributes no label. Thus an
isolated noncorner, with empty label, has key one. -/
def key (i : ruralDivisions_aux_instance) (S : Set (Fin i.u)) :=
  ruralDivisions_aux_indexAt S i.u + 1

def vertexKey (i : ruralDivisions_aux_instance) (x : Fin i.u) :=
  if x ∈ ruralDivisions_aux_isolated i.graph then i.key (ruralDivisions_aux_label i.corners x)
  else 0

def edgeKey (i : ruralDivisions_aux_instance) (e : Fin i.m) :=
  i.key (i.edgeLabels e)

private def allLabels (i : ruralDivisions_aux_instance) :=
  ruralDivisions_aux_labels i.graph i.corners i.edgeLabels

private theorem keyInj (i : ruralDivisions_aux_instance) : Injective i.key :=
  fun _ _ h ↦ ruralDivisions_aux_indexAt.inj (Nat.add_right_cancel h)

private theorem keyPos (i : ruralDivisions_aux_instance) (S) : 0 < i.key S := Nat.succ_pos _

theorem vertexKeyEq (i : ruralDivisions_aux_instance) (x : Fin i.u) (S) :
    i.vertexKey x = i.key S ↔
      x ∈ ruralDivisions_aux_isolated i.graph ∧ ruralDivisions_aux_label i.corners x = S := by
  by_cases hx : x ∈ ruralDivisions_aux_isolated i.graph
  · simp [vertexKey,hx,i.keyInj.eq_iff]
  simp [vertexKey,hx,(i.keyPos S).ne]

theorem edgeKeyEq (i : ruralDivisions_aux_instance) (e : Fin i.m) (S) :
    i.edgeKey e = i.key S ↔ e ∈ ruralDivisions_aux_edges i.edgeLabels S := by
  change i.key (i.edgeLabels e) = i.key S ↔ True ∧ i.edgeLabels e = S
  rw [true_and,i.keyInj.eq_iff]

private theorem keyRange (i : ruralDivisions_aux_instance) :
    i.key '' i.allLabels = (Set.range i.edgeKey ∪ Set.range i.vertexKey) \ {0} := by
  ext a
  constructor
  · rintro ⟨S,mem,rfl⟩
    refine ⟨?_,(i.keyPos S).ne'⟩
    rcases mem with ⟨e,_,rfl⟩|⟨x,hx,rfl⟩
    · exact .inl ⟨e,rfl⟩
    exact .inr ⟨x,(i.vertexKeyEq x _).mpr ⟨hx,rfl⟩⟩
  rintro ⟨⟨e,rfl⟩|⟨x,rfl⟩,ne⟩
  · exact ⟨_,.inl ⟨e,trivial,rfl⟩,rfl⟩
  by_cases hx : x ∈ ruralDivisions_aux_isolated i.graph
  · exact ⟨_,.inr ⟨x,hx,rfl⟩,((i.vertexKeyEq x _).mpr ⟨hx,rfl⟩).symm⟩
  exact (ne (show i.vertexKey x = 0 by simp [vertexKey,hx])).elim

private theorem labelLimit (i : ruralDivisions_aux_instance)
    (flat : ¬ ruralDivisions_aux_cross i.graph i.corners) : i.allLabels.ncard ≤ 7*i.u := by
  obtain ⟨sub,small,four,_⟩ := coreAt.properties i
  have fit := (ruralDivisions_aux_plane i.distinct flat sub small four).1
  exact ruralDivisions_aux_tagBound i.graph i.corners (i.coreAt i.u) fit

open Shared.WallGraph in
private theorem isolatedIff (i : ruralDivisions_aux_instance) (x : Fin i.u) :
    x ∈ ruralDivisions_aux_isolated i.graph ↔
      ruralDivisions_aux_link (i.row false x) = 0 ∧ ruralDivisions_aux_link (i.row true x) = 0 := by
  have empty (b : Bool) : ruralDivisions_aux_link (i.row b x) = 0 ↔
      ∀ e, i.endpoint b e ≠ x := by
    have spec : i.row b x = [] ↔ ∀ e, i.endpoint b e ≠ x := by
      rw [List.eq_nil_iff_forall_not_mem]
      simp only [row,ruralDivisions_aux_occMem,Set.mem_univ,true_and]
    rw [← spec]
    cases i.row b x <;> simp [ruralDivisions_aux_link]
  rw [empty,empty]
  change x ∉ vertices i.graph.tail i.graph.head Set.univ ↔
    (∀ e, i.graph.tail e ≠ x) ∧ (∀ e, i.graph.head e ≠ x)
  simp [vertices]

def edgeKeyExpr := peek labelAddr +ᵣ lit 1

private def aloneExpr :=
  lit 1 -ᵣ ruralDivisions_aux_firstPtr false (peek (lit 23)) -ᵣ
    ruralDivisions_aux_firstPtr true (peek (lit 23))

def cornerExpr :=
  peek (peek (lit 33) +ᵣ (lit 2 *ᵣ peek (lit 23) +ᵣ lit 1))

def vertexKeyExpr := aloneExpr *ᵣ (cornerExpr *ᵣ (peek (lit 23) +ᵣ lit 1) +ᵣ lit 1)

/-- Read-only arrays used while enumerating and displaying the flaps. -/
structure labelData (i : ruralDivisions_aux_instance) (B p : ℕ) (m : ℕ → ℕ) : Prop where
  data : i.tables B m
  rimBase : m 33 = i.rim
  base : m 34 = p
  low : i.rim + 2*i.u ≤ p
  high : p+i.m ≤ B
  size : (i.u+1)^3 ≤ B
  targets : ∀ x : i.node, m (i.rim+i.rank x) = if x ∈ i.terminals then 1 else 0
  labels : ∀ e : Fin i.m, m (p+e.val) = ruralDivisions_aux_indexAt (i.edgeLabels e) i.u

variable {i : ruralDivisions_aux_instance} {B p s : ℕ} {m n : ℕ → ℕ}

theorem labelState.data (h : i.labelState B p i.u m) : i.labelData B p m :=
  ⟨h.input.data,h.rimBase,h.base,h.low,h.high,h.room,h.targets,h.labels⟩

theorem labelData.keep (h : i.labelData B p m)
    (same : ∀ j, j < p+i.m → (j < 7 ∨ j = 33 ∨ j = 34 ∨ 39 ≤ j) → n j = m j) :
    i.labelData B p n := by
  have lo : 49 ≤ i.limit := by unfold limit; omega
  have floor := i.flagsLow
  have base := h.low
  have eq : i.rim = i.flags+i.u := rfl
  refine ⟨h.data.change (fun j hj ↦ same j (by omega) (by omega)),
    (same 33 (by omega) (by decide)).trans h.rimBase,
    (same 34 (by omega) (by decide)).trans h.base,h.low,h.high,h.size,?_,?_⟩
  · intro x
    have := i.rankBound x
    exact (same _ (by omega) (by omega)).trans (h.targets x)
  exact fun e ↦ (same _ (by omega) (by omega)).trans (h.labels e)

theorem labelData.edge (h : i.labelData B p m) {e : Fin i.m}
    (hs : s ≤ 17) (pos : m 23 = e.val) :
    ruralDivisions_aux_expr.read B m s edgeKeyExpr (i.edgeKey e) := by
  have lo : 49 ≤ i.limit := by unfold limit; omega
  have floor := i.flagsLow
  have base := h.low
  have eq : i.rim = i.flags+i.u := rfl
  have hi := h.high
  exact .plus (.peek (.plus (.peek (.lit (by omega) (by omega)) (by decide) h.base)
      (.peek (.lit (by omega) (by omega)) (by decide) pos) (by omega))
    (.inr (by omega)) (h.labels e)) (.lit (by omega) (by omega))
      ((ruralDivisions_aux_indexAt.bound (i.sizeLabel e) i.u).trans_le h.size)

private theorem labelData.alone (h : i.labelData B p m) {x : Fin i.u}
    (hs : s ≤ 16) (pos : m 23 = x.val) :
    ruralDivisions_aux_expr.read B m s aloneExpr
      (if x ∈ ruralDivisions_aux_isolated i.graph then 1 else 0) := by
  have room := h.data.room
  unfold limit at room
  have eq : (if x ∈ ruralDivisions_aux_isolated i.graph then 1 else 0 : ℕ) =
      1-ruralDivisions_aux_link (i.row false x)-ruralDivisions_aux_link (i.row true x) := by
    rw [isolatedIff]
    split <;> omega
  rw [eq]
  exact .minus (.minus (.lit (by omega) (by omega))
    (h.data.firstPtr false (by omega) (.peek (.lit (by omega) (by omega)) (by decide) pos))
    (by omega))
    (h.data.firstPtr true (by omega) (.peek (.lit (by omega) (by omega)) (by decide) pos))
    (by omega)

theorem labelData.corner (h : i.labelData B p m) {x : Fin i.u}
    (hs : s ≤ 16) (pos : m 23 = x.val) :
    ruralDivisions_aux_expr.read B m s cornerExpr (if x ∈ Set.range i.corners then 1 else 0) := by
  have lo : 49 ≤ i.limit := by unfold limit; omega
  have floor := i.flagsLow
  have base := h.low
  have eq : i.rim = i.flags+i.u := rfl
  have hi := h.high
  have hit : (x,true) ∈ i.terminals ↔ x ∈ Set.range i.corners := by simp [terminals]
  have target := h.targets (x,true)
  rw [hit] at target
  exact .peek (.plus (.peek (.lit (by omega) (by omega)) (by decide) h.rimBase)
    (.plus (.times (.lit (by omega) (by omega))
      (.peek (.lit (by omega) (by omega)) (by decide) pos) (by omega))
      (.lit (by omega) (by omega)) (by omega)) (by omega)) (.inr (by omega))
      (by by_cases hx : x ∈ Set.range i.corners <;> simpa [rank,hx] using target)

theorem labelData.vertex (h : i.labelData B p m) {x : Fin i.u}
    (hs : s ≤ 15) (pos : m 23 = x.val) :
    ruralDivisions_aux_expr.read B m s vertexKeyExpr (i.vertexKey x) := by
  have room := h.data.room
  unfold limit at room
  have eq : i.vertexKey x =
      (if x ∈ ruralDivisions_aux_isolated i.graph then 1 else 0) *
        ((if x ∈ Set.range i.corners then 1 else 0)*(x.val+1)+1) := by
    unfold vertexKey key
    rw [ruralDivisions_aux_indexAt.isolated]
    split_ifs <;> simp
  rw [eq]
  have le : (if x ∈ Set.range i.corners then 1 else 0 : ℕ)*(x.val+1) ≤ i.u := by
    split <;> simp <;> omega
  refine .times (h.alone (by omega) pos)
    (.plus (.times (h.corner (by omega) pos) (.plus
      (.peek (.lit (by omega) (by omega)) (by decide) pos)
      (.lit (by omega) (by omega)) (by omega)) (by omega))
      (.lit (by omega) (by omega)) (by omega)) ?_
  split <;> simp only [one_mul,zero_mul] <;> omega

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add

def keyStart (i : ruralDivisions_aux_instance) (p : ℕ) := p+i.m

def seenBase (i : ruralDivisions_aux_instance) (p : ℕ) := i.keyStart p+i.m+i.u

private def seenAddr := peek (lit 25) +ᵣ peek (lit 26)

private def addKey :=
  seq (seq (ruralDivisions_aux_assign (peek (lit 24)) (peek (lit 26)))
    (ruralDivisions_aux_assign seenAddr (lit 1))) (ruralDivisions_aux_incr 24)

private def saveKey :=
  ruralDivisions_aux_select (peek seenAddr) (lit 1) addKey .empty

/-- Cell 24 points to the next free entry in the list. The bit table
starting at cell 25's address contains one extra mark, at zero. -/
structure keyStore (i : ruralDivisions_aux_instance) (B p r : ℕ)
    (U : Set ℕ) (m : ℕ → ℕ) : Prop where
  data : i.labelData B p m
  size : r ≤ i.m+i.u
  ptr : m 24 = i.keyStart p+r
  start : m 25 = i.seenBase p
  space : i.seenBase p+(i.u+1)^3 ≤ B
  zero : 0 ∈ U
  seen : ∀ x, x ≤ (i.u+1)^3 → m (i.seenBase p+x) = if x ∈ U then 1 else 0
  entries : ∀ j < r, m (i.keyStart p+j) ∈ U \ {0}
  cover : ∀ x ∈ U, x ≠ 0 → ∃ j < r, m (i.keyStart p+j) = x
  uniq : ∀ j < r, ∀ k < r, m (i.keyStart p+j) = m (i.keyStart p+k) → j = k

variable {i : ruralDivisions_aux_instance} {B p r a x : ℕ} {U : Set ℕ} {m : ℕ → ℕ}

theorem labelData.lower (h : i.labelData B p m) : 49 ≤ p := by
  have lo : 49 ≤ i.limit := by unfold limit; omega
  have floor := i.flagsLow
  have base := h.low
  have eq : i.rim = i.flags+i.u := rfl
  omega

private theorem keyStore.temp (h : i.keyStore B p r U m)
    (ha : a = 23 ∨ a = 26) (v : ℕ) : i.keyStore B p r U (update m a v) := by
  have lo := h.data.lower
  have beginK : i.keyStart p = p+i.m := rfl
  have endKeys : i.seenBase p = i.keyStart p+i.m+i.u := rfl
  have keep (j) (ne : j ≠ a) : update m a v j = m j := Function.update_of_ne ne _ _
  refine ⟨h.data.keep (fun j _ hj ↦ keep j (by omega)),h.size,
    (keep 24 (by omega)).trans h.ptr,(keep 25 (by omega)).trans h.start,h.space,h.zero,
    fun y hy ↦ (keep _ (by omega)).trans (h.seen y hy),?_,?_,?_⟩
  · intro j hj
    rw [keep _ (by omega)]
    exact h.entries j hj
  · intro y hy nz
    obtain ⟨j,hj,eq⟩ := h.cover y hy nz
    exact ⟨j,hj,(keep _ (by omega)).trans eq⟩
  intro j hj k hk eq
  rw [keep _ (by omega),keep _ (by omega)] at eq
  exact h.uniq j hj k hk eq

private theorem keyStore.append (h : i.keyStore B p r U m) (free : r < i.m+i.u)
    (value : m 26 = x) (small : x ≤ (i.u+1)^3) (fresh : x ∉ U) :
    ∃ n, ruralDivisions_aux_effect addKey B m addKey.length n ∧ n 23 = m 23 ∧
      i.keyStore B p (r+1) (insert x U) n := by
  let d := i.keyStart p
  let b := i.seenBase p
  have dEq : d = p+i.m := rfl
  have bEq : b = d+i.m+i.u := rfl
  have lo := h.data.lower
  have room : b+(i.u+1)^3 ≤ B := h.space
  have ptr : m 24 = d+r := h.ptr
  have start : m 25 = b := h.start
  have nz : x ≠ 0 := fun eq ↦ fresh (eq.symm ▸ h.zero)
  let v := update m (d+r) x
  let w := update v (b+x) 1
  let n := update w 24 (d+r+1)
  have oldV (j) (hj : j ≠ d+r) : v j = m j := Function.update_of_ne hj _ _
  have oldW (j) (hj : j ≠ d+r) (off : j ≠ b+x) : w j = m j :=
    (Function.update_of_ne off _ v).trans (oldV j hj)
  have keep (j) (hj : j ≠ d+r) (off : j ≠ b+x) (ne : j ≠ 24) : n j = m j :=
    (Function.update_of_ne ne _ w).trans (oldW j hj off)
  have unit := h.data.data.unit
  have a := ruralDivisions_aux_effect.assign (B := B) unit
    (.peek (.lit (by decide) (by omega)) (by decide) ptr)
    (.peek (.lit (by decide) (by omega)) (by decide) value)
  have mark := ruralDivisions_aux_effect.assign (B := B) ((oldV 2 (by omega)).trans unit)
    (.plus (.peek (.lit (by decide) (by omega)) (by decide) ((oldV 25 (by omega)).trans start))
      (.peek (.lit (by decide) (by omega)) (by decide) ((oldV 26 (by omega)).trans value))
      (by omega)) (.lit (by decide) (show 1 ≤ B by omega))
  have inc := ruralDivisions_aux_effect.incr (B := B) (a := 24)
    ((oldW 2 (by omega) (by omega)).trans unit) (by decide) (by omega)
    ((oldW 24 (by omega) (by omega)).trans ptr) (by omega)
  have last : n (d+r) = x := by
    simp [n,w,v,show d+r ≠ 24 by omega,show d+r ≠ b+x by omega]
  have prev (j) (hj : j < r) : n (d+j) = m (d+j) := keep _ (by omega) (by omega) (by omega)
  have readNew (j) (hj : j < r+1) : n (d+j) = x ↔ j = r := by
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|lt
    · exact iff_of_true last rfl
    rw [prev j lt]
    have member : m (d+j) ∈ U := (h.entries j lt).1
    exact iff_of_false (fun eq ↦ fresh (eq ▸ member)) lt.ne
  refine ⟨n,(a.seq mark).seq inc,keep 23 (by omega) (by omega) (by decide),
    h.data.keep (fun j hj keepJ ↦ keep j (by omega) (by omega) (by omega)),free,
    ?_,(keep 25 (by omega) (by omega) (by decide)).trans start,h.space,
    Set.mem_insert_of_mem _ h.zero,?_,?_,?_,?_⟩
  · change n 24 = d+(r+1)
    rw [← Nat.add_assoc]
    exact Function.update_self ..
  · intro y hy
    by_cases eq : y = x
    · subst y
      change n (b+x) = _
      simp [n,w,show b+x ≠ 24 by omega]
    have saved : n (b+y) = m (b+y) := keep _ (by omega) (by omega) (by omega)
    change n (b+y) = _
    rw [saved,h.seen y hy]
    simp [eq]
  · intro j hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|lt
    · rw [last]
      exact ⟨Set.mem_insert _ _,nz⟩
    rw [prev j lt]
    exact ⟨Set.mem_insert_of_mem _ (h.entries j lt).1,(h.entries j lt).2⟩
  · rintro y (rfl|hy) ne
    · exact ⟨r,Nat.lt_succ_self _,last⟩
    obtain ⟨j,hj,eq⟩ := h.cover y hy ne
    exact ⟨j,by omega,(prev j hj).trans eq⟩
  intro j hj k hk eq
  by_cases l : j = r
  · exact l.trans ((readNew k hk).mp (eq.symm.trans ((readNew j hj).mpr l))).symm
  by_cases g : k = r
  · exact ((readNew j hj).mp (eq.trans ((readNew k hk).mpr g))).trans g.symm
  exact h.uniq j (by omega) k (by omega)
    ((prev j (by omega)).symm.trans (eq.trans (prev k (by omega))))

private theorem keyStore.save (h : i.keyStore B p r U m) (free : r < i.m+i.u)
    (value : m 26 = x) (small : x ≤ (i.u+1)^3) :
    ∃ n t, ruralDivisions_aux_effect saveKey B m saveKey.length n ∧ n 23 = m 23 ∧
      t ≤ r+1 ∧ i.keyStore B p t (insert x U) n := by
  have lo := h.data.lower
  have floor : i.seenBase p = p+i.m+i.m+i.u := rfl
  have room := h.space
  have read : ruralDivisions_aux_expr.read B m 7 (peek seenAddr) (if x ∈ U then 1 else 0) :=
    .peek (.plus (.peek (.lit (by decide) (by omega)) (by decide) h.start)
      (.peek (.lit (by decide) (by omega)) (by decide) value) (by omega))
      (.inr (by omega)) (h.seen x small)
  have one : ruralDivisions_aux_expr.read B m 8 (lit 1) 1 := .lit (by decide) (by omega)
  by_cases hx : x ∈ U
  · rw [if_pos hx] at read
    rw [Set.insert_eq_of_mem hx]
    exact ⟨m,r,.right h.data.data.unit read one le_rfl .empty h.data.data.unit,rfl,by omega,h⟩
  rw [if_neg hx] at read
  obtain ⟨n,run,pos,done⟩ := h.append free value small hx
  exact ⟨n,r+1,.left h.data.data.unit read one (by decide) run,pos,le_rfl,done⟩

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private def collectStep (x : ruralDivisions_aux_expr) :=
  seq (seq (ruralDivisions_aux_assign (lit 26) x) saveKey) (ruralDivisions_aux_incr 23)

private def collectPass (reg : ℕ) (x : ruralDivisions_aux_expr) :=
  seq (ruralDivisions_aux_assign (lit 23) (lit 0))
    (ruralDivisions_aux_whileLT 23 reg (collectStep x))

private def collectTime (reg : ℕ) (x : ruralDivisions_aux_expr) (k : ℕ) :=
  (ruralDivisions_aux_assign (lit 23) (lit 0)).length +
    ruralDivisions_aux_selectTime (peek (lit 23)) (peek (lit reg)) (k*((collectStep x).length+1))

variable {i : ruralDivisions_aux_instance} {B p r k : ℕ} {U : Set ℕ} {m : ℕ → ℕ}

private theorem keyStore.consume (h : i.keyStore B p r U m)
    (x : ruralDivisions_aux_expr) (reg : ℕ) (low : reg < 7) (f : Fin k → ℕ)
    (size : ∀ {v}, i.labelData B p v → v reg = k)
    (read : ∀ {v}, i.labelData B p v → ∀ j : Fin k, v 23 = j.val →
      ruralDivisions_aux_expr.read B v 8 x (f j))
    (bound : ∀ j, f j ≤ (i.u+1)^3) (free : r+k ≤ i.m+i.u) :
    ∃ n t, ruralDivisions_aux_effect (collectPass reg x) B m (collectTime reg x k) n ∧
      t ≤ r+k ∧ i.keyStore B p t (U ∪ Set.range f) n := by
  let V (a : ℕ) := U ∪ f '' {j | j.val < a}
  have first : V 0 = U := by ext; simp [V]
  have next (j : Fin k) : V (j.val+1) = insert (f j) (V j.val) := by
    ext y
    constructor
    · rintro (hy|⟨z,hz,rfl⟩)
      · exact .inr (.inl hy)
      change z.val < j.val+1 at hz
      rcases (Nat.lt_succ_iff.mp hz).eq_or_lt with eq|lt
      · exact .inl (congrArg f (Fin.ext eq))
      exact .inr (.inr ⟨z,lt,rfl⟩)
    rintro (rfl|hy|⟨z,hz,rfl⟩)
    · exact .inr ⟨j,Nat.lt_succ_self _,rfl⟩
    · exact .inl hy
    exact .inr ⟨z,Nat.lt_succ_of_lt hz,rfl⟩
  have last : V k = U ∪ Set.range f := by
    have all : {j : Fin k | j.val < k} = Set.univ := by ext j; simp
    simp only [V,all,Set.image_univ]
  have lower := h.data.lower
  have hi := h.data.high
  have lim : k ≤ B := by
    have := h.data.data.room
    unfold limit at this
    omega
  let I (a : ℕ) (v : ℕ → ℕ) := v 23 = a ∧ ∃ t ≤ r+a, i.keyStore B p t (V a) v
  let v₀ := update m 23 0
  have init := ruralDivisions_aux_effect.assign h.data.data.unit
    (.lit (by decide) (show 23 ≤ B by omega)) (.lit (by decide) (Nat.zero_le _))
  have zero : I 0 v₀ := by
    refine ⟨Function.update_self ..,r,le_rfl,?_⟩
    rw [first]
    exact h.temp (.inl rfl) 0
  have test (a) (_ : a ≤ k) (v) (hv : I a v) : v 23 < v reg ↔ a < k := by
    obtain ⟨pos,t,_,state⟩ := hv
    rw [pos,size state.data]
  have body (a) (ha : a < k) (v) (hv : I a v) :
      ∃ w, ruralDivisions_aux_effect (collectStep x) B v (collectStep x).length w ∧
        I (a+1) w := by
    let j : Fin k := ⟨a,ha⟩
    obtain ⟨pos,t,lt,state⟩ := hv
    have fetch := ruralDivisions_aux_effect.assign state.data.data.unit
      (.lit (by decide) (show 26 ≤ B by omega)) (read state.data j pos)
    have loaded := state.temp (a := 26) (.inr rfl) (f j)
    obtain ⟨w,d,saved,same,le,done⟩ := loaded.save (by omega) (Function.update_self ..) (bound j)
    have atA : w 23 = a := by simpa [pos] using same
    have inc := ruralDivisions_aux_effect.incr (a := 23) (B := B)
      done.data.data.unit (by decide) (by omega) atA (by omega)
    refine ⟨_,(fetch.seq saved).seq inc,Function.update_self ..,d,by omega,?_⟩
    change i.keyStore B p d (V (j.val+1)) _
    rw [next]
    exact done.temp (.inl rfl) _
  obtain ⟨n,run,_,t,le,done⟩ := ruralDivisions_aux_effect.whileLT
    (x := 23) (y := reg) (B := B) (I := I) (by decide) (Or.inl low) (by omega) (by omega)
    (show v₀ 2 = 1 by simp [v₀,h.data.data.unit]) k zero test body
  rw [last] at done
  exact ⟨n,t,init.seq run,le,done⟩

private def collectKeys :=
  seq (collectPass 6 edgeKeyExpr) (collectPass 4 vertexKeyExpr)

private def keyTime (u m : ℕ) :=
  collectTime 6 edgeKeyExpr m + collectTime 4 vertexKeyExpr u

def usedKeys (i : ruralDivisions_aux_instance) :=
  ({0} ∪ Set.range i.edgeKey) ∪ Set.range i.vertexKey

private theorem keyStore.collect (h : i.keyStore B p 0 {0} m) :
    ∃ n t, ruralDivisions_aux_effect collectKeys B m (keyTime i.u i.m) n ∧
      i.keyStore B p t i.usedKeys n := by
  have edgeBound (e : Fin i.m) : i.edgeKey e ≤ (i.u+1)^3 :=
    ruralDivisions_aux_indexAt.bound (i.sizeLabel e) i.u
  have vertexBound (x : Fin i.u) : i.vertexKey x ≤ (i.u+1)^3 := by
    unfold vertexKey
    split
    · have card : (ruralDivisions_aux_label i.corners x).ncard ≤ 3 :=
        (Set.ncard_le_ncard (show ruralDivisions_aux_label i.corners x ⊆ {x} from
          Set.inter_subset_left)).trans (by simp)
      exact ruralDivisions_aux_indexAt.bound card i.u
    exact Nat.zero_le _
  obtain ⟨v,r,edge,le,done⟩ := h.consume edgeKeyExpr 6 (by decide) i.edgeKey
    (fun t ↦ t.data.edges) (fun t _ pos ↦ t.edge (by decide) pos) edgeBound (by omega)
  obtain ⟨n,t,vert,_,keys⟩ := done.consume vertexKeyExpr 4 (by decide) i.vertexKey
    (fun d ↦ d.data.vertices) (fun d _ pos ↦ d.vertex (by decide) pos) vertexBound (by omega)
  exact ⟨n,t,edge.seq vert,keys⟩

/-- The emitted keys enumerate the mathematical node sets. The bound
uses planarity only after the two-paths test has failed. -/
private theorem keyStore.enumeration (h : i.keyStore B p r i.usedKeys m) :
    ∃ s : Fin r → Set (Fin i.u), Injective s ∧ Set.range s = i.allLabels ∧
      ∀ j : Fin r, m (i.keyStart p+j.val) = i.key (s j) := by
  have range : i.usedKeys \ {0} = i.key '' i.allLabels := by
    rw [i.keyRange]
    ext y
    simp only [usedKeys,Set.mem_sdiff,Set.mem_union,Set.mem_singleton_iff]
    tauto
  have chooseLabel (j : Fin r) : ∃ S ∈ i.allLabels, i.key S = m (i.keyStart p+j.val) := by
    have hit := h.entries j j.isLt
    rw [range] at hit
    exact hit
  choose s mem value using chooseLabel
  refine ⟨s,?_,?_,fun j ↦ (value j).symm⟩
  · intro a b eq
    exact Fin.ext (h.uniq a a.isLt b b.isLt
      ((value a).symm.trans ((congrArg i.key eq).trans (value b))))
  apply Set.Subset.antisymm (Set.range_subset_iff.mpr mem)
  intro S hS
  have hit : i.key S ∈ i.usedKeys \ {0} := by
    rw [range]
    exact ⟨S,hS,rfl⟩
  obtain ⟨j,hj,eq⟩ := h.cover _ hit.1 (i.keyPos S).ne'
  exact ⟨⟨j,hj⟩,i.keyInj ((value ⟨j,hj⟩).trans eq)⟩

theorem keyStore.flaps (h : i.keyStore B p r i.usedKeys m)
    (flat : ¬ ruralDivisions_aux_cross i.graph i.corners) :
    r ≤ 7*i.u ∧ ∃ s : Fin r → Set (Fin i.u),
      rural i.graph i.corners (ruralDivisions_aux_group i.graph i.corners i.edgeLabels s) ∧
      ∀ j : Fin r, m (i.keyStart p+j.val) = i.key (s j) := by
  obtain ⟨s,inj,ran,eq⟩ := h.enumeration
  have size := Set.ncard_range_of_injective inj
  rw [ran,Nat.card_fin] at size
  exact ⟨size ▸ i.labelLimit flat,s,
    ruralDivisions_aux_geometric i.distinct flat (i.labelRecord inj ran),eq⟩

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add

private def initKeys :=
  seq (seq (ruralDivisions_aux_assign (lit 24) (peek (lit 34) +ᵣ peek (lit 6)))
    (ruralDivisions_aux_assign (lit 25) (peek (lit 24) +ᵣ peek (lit 6) +ᵣ peek (lit 4))))
    (ruralDivisions_aux_assign (peek (lit 25)) (lit 1))

def groupCode := seq initKeys collectKeys

variable {i : ruralDivisions_aux_instance} {B p r : ℕ} {m n : ℕ → ℕ}

private theorem labelState.initKeys (h : i.labelState B p i.u m)
    (room : i.seenBase p+(i.u+1)^3 ≤ B) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_instance.initKeys B m
      ruralDivisions_aux_instance.initKeys.length n ∧ i.keyStore B p 0 {0} n := by
  let d := i.keyStart p
  let b := i.seenBase p
  have dEq : d = p+i.m := rfl
  have bEq : b = d+i.m+i.u := rfl
  have big : b+(i.u+1)^3 ≤ B := room
  have lo := h.data.lower
  let v := update m 24 d
  let w := update v 25 b
  let z := update w b 1
  have oldV (j) (ne : j ≠ 24) : v j = m j := Function.update_of_ne ne _ _
  have oldW (j) (l : j ≠ 24) (r : j ≠ 25) : w j = m j :=
    (Function.update_of_ne r _ v).trans (oldV j l)
  have oldZ (j) (l : j ≠ 24) (r : j ≠ 25) (t : j ≠ b) : z j = m j :=
    (Function.update_of_ne t _ w).trans (oldW j l r)
  have hv : i.labelData B p v := h.data.keep (fun j _ hj ↦ oldV j (by omega))
  have hw : i.labelData B p w := h.data.keep (fun j _ hj ↦ oldW j (by omega) (by omega))
  have first := ruralDivisions_aux_effect.assign (B := B) h.input.data.unit
    (.lit (by decide) (show 24 ≤ B by omega))
    (.plus (.peek (.lit (by decide) (by omega)) (by decide) h.base)
      (.peek (.lit (by decide) (by omega)) (by decide) h.input.data.edges) h.high)
  have next := ruralDivisions_aux_effect.assign (B := B) hv.data.unit
    (.lit (by decide) (show 25 ≤ B by omega))
    (.plus (.plus (.peek (.lit (by decide) (by omega)) (by decide)
        (show v 24 = d from Function.update_self ..))
      (.peek (.lit (by decide) (by omega)) (by decide) hv.data.edges) (by omega))
      (.peek (.lit (by decide) (by omega)) (by decide) hv.data.vertices) (by omega))
  have mark := ruralDivisions_aux_effect.assign (B := B) hw.data.unit
    (.peek (.lit (by decide) (by omega)) (by decide) (show w 25 = b from Function.update_self ..))
    (.lit (by decide) (show 1 ≤ B by omega))
  have data : i.labelData B p z :=
    h.data.keep (fun j hj live ↦ oldZ j (by omega) (by omega) (by omega))
  refine ⟨z,(first.seq next).seq mark,data,Nat.zero_le _,?_,?_,room,rfl,?_,?_,?_,?_⟩
  · change z 24 = d
    simp [z,w,v,show 24 ≠ b by omega]
  · change z 25 = b
    simp [z,w,show 25 ≠ b by omega]
  · intro x _
    change z (b+x) = _
    by_cases e : x = 0
    · simp [e,z]
    rw [oldZ (b+x) (by omega) (by omega) (by omega),h.fresh (b+x) (by omega)]
    simp [e]
  · exact fun _ hj ↦ (Nat.not_lt_zero _ hj).elim
  · exact fun _ hx nz ↦ (nz hx).elim
  exact fun _ hj ↦ (Nat.not_lt_zero _ hj).elim

private theorem keyStore.agree (h : i.keyStore B p r i.usedKeys m)
    (same : ruralDivisions_aux_agree 7 m n) : i.keyStore B p r i.usedKeys n := by
  have lo := h.data.lower
  have beginK : i.keyStart p = p+i.m := rfl
  have endK : i.seenBase p = i.keyStart p+i.m+i.u := rfl
  have held (j) (hj : 23 ≤ j) := (same j (.inr hj)).symm
  have eq (j) : n (i.keyStart p+j) = m (i.keyStart p+j) := held _ (by omega)
  refine ⟨h.data.keep (fun j _ live ↦ (same j (by omega)).symm),h.size,
    (held _ (by decide)).trans h.ptr,(held _ (by decide)).trans h.start,h.space,h.zero,
    fun x hx ↦ (held _ (by omega)).trans (h.seen x hx),?_,?_,?_⟩
  · intro j hj
    rw [eq]
    exact h.entries j hj
  · intro x hx ne
    obtain ⟨j,hj,value⟩ := h.cover x hx ne
    exact ⟨j,hj,(eq j).trans value⟩
  intro j hj k hk e
  exact h.uniq j hj k hk ((eq j).symm.trans (e.trans (eq k)))

private theorem keyTimeBound (u m : ℕ) :
    initKeys.length+keyTime u m ≤ (initKeys.length+keyTime 1 1)*(m+u+1) := by
  let n := m+u+1
  have c (k : ℕ) : k ≤ k*n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have add {x y a b : ℕ} (l : x ≤ a*n) (r : y ≤ b*n) : x+y ≤ (a+b)*n := by
    rw [Nat.add_mul]; exact Nat.add_le_add l r
  have cost (reg x k) (le : k ≤ n) : collectTime reg x k ≤ collectTime reg x 1*n := by
    have mul (a) : k*a ≤ 1*a*n := by
      rw [one_mul,Nat.mul_comm k a]
      exact Nat.mul_le_mul_left a le
    exact add (c _) (add (c _) (add (c _) (add (mul _) (c _))))
  exact add (c _) (add (cost _ _ m (by unfold n; omega)) (cost _ _ u (by unfold n; omega)))

theorem keySpace (i : ruralDivisions_aux_instance) :
    i.seenBase (i.counts i.u)+(i.u+1)^3 ≤ (i.u+i.m+2)^11 := by
  let n := i.u+i.m+2
  have pos : 2 ≤ n := by unfold n; omega
  have base : n ≤ n^9 := Nat.le_self_pow (by decide) _
  have mem : i.counts i.u ≤ n^9 := i.countBound
  have cubic : (i.u+1)^3 ≤ n^9 :=
    (Nat.pow_le_pow_left (by unfold n; omega : i.u+1 ≤ n) 3).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have mul := Nat.mul_le_mul_left (n^9) (Nat.pow_le_pow_left pos 2)
  have eq : (i.u+i.m+2)^11 = n^9*n^2 := (pow_add n 9 2)
  have le : i.m+i.u ≤ n := by unfold n; omega
  rw [eq]
  unfold seenBase keyStart
  norm_num at mul
  omega

def groupCost := initKeys.length+keyTime 1 1

theorem labelState.group (h : i.labelState B (i.counts i.u) i.u m)
    (space : (i.u+i.m+2)^11 ≤ B) (bound : ∀ j, m j ≤ B) :
    ∃ n r, ruralDivisions_aux_runs groupCode B m (groupCost*(i.u+1)*(i.m+i.u+1)) n ∧
      (∀ j, n j ≤ B) ∧ i.keyStore B (i.counts i.u) r i.usedKeys n := by
  obtain ⟨v,init,empty⟩ := h.initKeys (i.keySpace.trans space)
  obtain ⟨w,r,run,keys⟩ := empty.collect
  obtain ⟨n,steps,safe,same⟩ := (init.seq run) m bound (fun _ _ ↦ rfl)
  have time : groupCost ≤ groupCost*(i.u+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact ⟨n,r,steps.mono ((keyTimeBound i.u i.m).trans (Nat.mul_le_mul_right _ time)),
    safe,keys.agree same⟩

end ruralDivisions_aux_instance

section

open GraphRAM
open Function (update)

/-- The cross test and the selected search have private arrays. Position j
of the first array is at 40+2j, and position j of the other at 41+2j. -/
def ruralDivisions_aux_bank (a j : ℕ) := a+2*j

private def ruralDivisions_aux_indirect : Instruction → Option ℕ
  | .load _ x | .store x _ => some x
  | _ => none

private def ruralDivisions_aux_realOp (a p : ℕ) : Instruction → Instruction
  | .one j => .one (ruralDivisions_aux_bank a j)
  | .add j x y => .add (ruralDivisions_aux_bank a j) (ruralDivisions_aux_bank a x)
      (ruralDivisions_aux_bank a y)
  | .mul j x y => .mul (ruralDivisions_aux_bank a j) (ruralDivisions_aux_bank a x)
      (ruralDivisions_aux_bank a y)
  | .sub j x y => .sub (ruralDivisions_aux_bank a j) (ruralDivisions_aux_bank a x)
      (ruralDivisions_aux_bank a y)
  | .load j _ => .load (ruralDivisions_aux_bank a j) 7
  | .store _ y => .store 7 (ruralDivisions_aux_bank a y)
  | .branchLT x y t => .branchLT (ruralDivisions_aux_bank a x) (ruralDivisions_aux_bank a y) (p+3*t)

private def ruralDivisions_aux_triple (a p : ℕ) (op : Instruction) :=
  let j := ruralDivisions_aux_bank a ((ruralDivisions_aux_indirect op).getD 0)
  [Instruction.add 7 j j, .add 7 7 (a-10), ruralDivisions_aux_realOp a p op]

def ruralDivisions_aux_translate (a : ℕ) (l : List Instruction) :
    ruralDivisions_aux_fragment where
  length := 3*l.length
  place p := l.flatMap (ruralDivisions_aux_triple a p)
  size p := by
    induction l with
    | nil => rfl
    | cons op l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
      rfl

structure ruralDivisions_aux_localMem (a B : ℕ) (m v : ℕ → ℕ) : Prop where
  safe : ∀ j, m j ≤ B
  ptr : m (a-10) = a
  tape : ∀ j, m (ruralDivisions_aux_bank a j) = v j

def ruralDivisions_aux_away (a : ℕ) (m n : ℕ → ℕ) : Prop :=
  ∀ j, j ≠ 7 → (∀ k, j ≠ ruralDivisions_aux_bank a k) → n j = m j

variable {a B D p q t : ℕ} {m n v w : ℕ → ℕ} {code l : List Instruction}

private theorem ruralDivisions_aux_tripleAt {op : Instruction}
    (fit : ruralDivisions_aux_contains code p ((ruralDivisions_aux_translate a l).place p))
    (read : l[q]? = some op) :
    ruralDivisions_aux_contains code (p+3*q) (ruralDivisions_aux_triple a p op) := by
  have aux (r) (h : ruralDivisions_aux_contains code r (l.flatMap (ruralDivisions_aux_triple a p))) :
      ruralDivisions_aux_contains code (r+3*q) (ruralDivisions_aux_triple a p op) := by
    clear fit
    induction l generalizing q r with
    | nil => simp at read
    | cons x l ih =>
      rw [List.flatMap_cons] at h
      obtain ⟨f,g⟩ := h.split
      cases q with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at read
        subst x
        simpa using f
      | succ q =>
        rw [List.getElem?_cons_succ] at read
        change ruralDivisions_aux_contains code (r+3) _ at g
        rw [show r+3*(q+1) = r+3+3*q by omega]
        exact ih read _ g
  exact aux _ fit

private theorem ruralDivisions_aux_localMem.put (h : ruralDivisions_aux_localMem a B m v)
    (ha : 40 ≤ a) (j x : ℕ) (hx : x ≤ B) :
    ruralDivisions_aux_localMem a B (update m (ruralDivisions_aux_bank a j) x) (update v j x) ∧
      ruralDivisions_aux_away a m (update m (ruralDivisions_aux_bank a j) x) := by
  refine ⟨⟨ruralDivisions_aux_boundedWrite h.safe hx,?_,?_⟩,?_⟩
  · rw [Function.update_of_ne (by unfold ruralDivisions_aux_bank; omega),h.ptr]
  · intro k
    by_cases e : k = j
    · simp [e]
    rw [Function.update_of_ne (by unfold ruralDivisions_aux_bank; omega),
      Function.update_of_ne e,h.tape]
  exact fun _ _ ne ↦ Function.update_of_ne (ne _) _ _

private theorem ruralDivisions_aux_localMem.temp (h : ruralDivisions_aux_localMem a B m v)
    (ha : 40 ≤ a) {x : ℕ} (hx : x ≤ B) :
    ruralDivisions_aux_localMem a B (update m 7 x) v := by
  refine ⟨ruralDivisions_aux_boundedWrite h.safe hx,?_,?_⟩
  · rw [Function.update_of_ne (by omega),h.ptr]
  intro k
  rw [Function.update_of_ne (by unfold ruralDivisions_aux_bank; omega),h.tape]

private theorem ruralDivisions_aux_localMem.real (h : ruralDivisions_aux_localMem a B m v)
    (ha : 40 ≤ a) {op : Instruction}
    (addr : m 7 = ruralDivisions_aux_bank a (v ((ruralDivisions_aux_indirect op).getD 0)))
    (act : step q v op = (t,w)) (safe : ∀ j, w j ≤ B) :
    ∃ n, (∀ p, step (p+3*q+2) m (ruralDivisions_aux_realOp a p op) = (p+3*t,n)) ∧
      ruralDivisions_aux_localMem a B n w ∧ ruralDivisions_aux_away a m n := by
  have take {j b : ℕ} (ok : ∀ k, update v j b k ≤ B) : b ≤ B := by simpa using ok j
  have same : ruralDivisions_aux_away a m m := fun _ _ _ ↦ rfl
  have next (p : ℕ) : p+3*q+2+1 = p+3*(q+1) := by omega
  cases op with
  | branchLT x y r =>
    simp only [step,Prod.mk.injEq] at act
    obtain ⟨rfl,rfl⟩ := act
    refine ⟨m,?_,h,same⟩
    intro p
    simp only [ruralDivisions_aux_realOp,step,h.tape,next]
    split <;> rfl
  | _ =>
    simp only [step,Prod.mk.injEq] at act
    obtain ⟨rfl,rfl⟩ := act
    simp only [ruralDivisions_aux_indirect,Option.getD] at addr
    simp only [ruralDivisions_aux_realOp,step,h.tape,addr,next]
    refine ⟨_,fun _ ↦ rfl,h.put ha _ _ ?_⟩
    exact take safe

private theorem ruralDivisions_aux_localMem.instruction (h : ruralDivisions_aux_localMem a B m v)
    (ha : 40 ≤ a) (room : a+2*D ≤ B) {op : Instruction}
    (act : step q v op = (t,w)) (before : ∀ j, v j ≤ D) (after : ∀ j, w j ≤ D) :
    ∃ n, (∀ code p, ruralDivisions_aux_contains code (p+3*q) (ruralDivisions_aux_triple a p op) →
        ruralDivisions_aux_cpuHistory code B (p+3*q) m 3 (p+3*t) n) ∧
      ruralDivisions_aux_localMem a B n w ∧ ruralDivisions_aux_away a m n := by
  let j := (ruralDivisions_aux_indirect op).getD 0
  have le := before j
  have r := h.temp ha (show 2*v j ≤ B by omega)
  have s := r.temp ha (show ruralDivisions_aux_bank a (v j) ≤ B by unfold ruralDivisions_aux_bank; omega)
  obtain ⟨n,done,hn,away⟩ := s.real ha (Function.update_self ..) act
    (fun z ↦ (after z).trans (by omega))
  refine ⟨n,fun code p fit ↦ .next fit.head.1 ?_ r.safe (.next fit.head.2.head.1 ?_ s.safe
    (.next fit.head.2.head.2.head.1 (done p) hn.safe .done)),hn,?_⟩
  · simp only [step,h.tape,two_mul,j]
  · simp only [step,Function.update_self,r.ptr,ruralDivisions_aux_bank,Nat.add_comm]
  intro x hx ne
  rw [away x hx ne,Function.update_of_ne hx,Function.update_of_ne hx]

end

section

open GraphRAM

/-- Execute a graph algorithm in either array, with cost three per step.
The cell used for address arithmetic is the only clobber outside the array. -/
theorem ruralDivisions_aux_localMem.call {a B D t : ℕ} {m : ℕ → ℕ}
    {code : List Instruction} {i : ruralDivisions_aux_instance} {out : Value}
    (h : ruralDivisions_aux_localMem a B m i.initialMemory) (ha : 40 ≤ a)
    (room : a+2*D ≤ B) (run : Exec code t D i.input out) :
    ∃ n dst, ruralDivisions_aux_runs (ruralDivisions_aux_translate a code) B m (3*t) n ∧
      (∀ j, n j ≤ B) ∧ ruralDivisions_aux_away a m n ∧ GraphRAM.Layout out dst ∧
      n (ruralDivisions_aux_bank a 0) = dst.length ∧
      ∀ j : Fin dst.length, n (ruralDivisions_aux_bank a (j.val+1)) = dst.get j := by
  obtain ⟨src,dst,k,pc,v,source,layout,le,init,mem,steps,stop,safe,len,entries⟩ := run
  obtain rfl := ruralDivisions_aux_uniqueLayout source i.layout
  have initial : v 0 = i.initialMemory := funext mem
  have execute (s : ℕ) (hs : s ≤ k) :
      ∃ n, ruralDivisions_aux_localMem a B n (v s) ∧ ruralDivisions_aux_away a m n ∧
        ∀ l p, ruralDivisions_aux_contains l p ((ruralDivisions_aux_translate a code).place p) →
          ruralDivisions_aux_cpuHistory l B p m (3*s) (p+3*pc s) n := by
    induction s with
    | zero =>
      refine ⟨m,initial.symm ▸ h,fun _ _ _ ↦ rfl,fun l p _ ↦ ?_⟩
      rw [init,Nat.mul_zero,Nat.add_zero]
      exact .done
    | succ s ih =>
      obtain ⟨w,localW,away,past⟩ := ih (by omega)
      obtain ⟨op,read,act⟩ := steps s hs
      obtain ⟨n,next,localN,keep⟩ := localW.instruction ha room act (safe _ (by omega)) (safe _ hs)
      refine ⟨n,localN,fun j hj ne ↦ (keep j hj ne).trans (away j hj ne),?_⟩
      intro l p fit
      rw [Nat.mul_succ]
      exact (past l p fit).append (next _ _ (ruralDivisions_aux_tripleAt fit read))
  obtain ⟨n,endN,keep,history⟩ := execute k le_rfl
  refine ⟨n,dst,?_,endN.safe,keep,layout,(endN.tape _).trans len,
    fun j ↦ (endN.tape _).trans (entries j)⟩
  intro l p fit
  refine ⟨3*k,Nat.mul_le_mul_left _ le,?_⟩
  have last := history l p fit
  rw [stop] at last
  exact last

end

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

/-- Reconstitute the seven leading cells after opening the workspace.
Cells 30 and 31 will be the two offset registers. -/
private def restoreTags :=
  seq (seq (seq (ruralDivisions_aux_assign (lit 33) (lit 3))
    (ruralDivisions_aux_assign (lit 34) (lit 3)))
    (seq (ruralDivisions_aux_assign (lit 35) (lit 2))
      (ruralDivisions_aux_assign (lit 37) (lit 4))))
    (seq (seq (ruralDivisions_aux_assign (lit 30) (lit 40))
        (ruralDivisions_aux_assign (lit 31) (lit 41)))
      (ruralDivisions_aux_assign (lit 1) (lit 0)))

private def restoreSizes :=
  seq (seq (ruralDivisions_aux_assign (lit 32) (lit 5 *ᵣ peek (lit 6) +ᵣ lit 16))
    (ruralDivisions_aux_assign (lit 23) (peek (lit 32) +ᵣ lit 1)))
    (seq (ruralDivisions_aux_assign (lit 36) (peek (lit 4)))
      (ruralDivisions_aux_assign (lit 38) (peek (lit 6))))

private def expandStep :=
  seq (ruralDivisions_aux_assign (lit 23) (.bin .sub (peek (lit 23)) (lit 1)))
    (seq (ruralDivisions_aux_assign (lit 40 +ᵣ lit 2 *ᵣ peek (lit 23))
        (peek (lit 32 +ᵣ peek (lit 23))))
      (ruralDivisions_aux_assign (lit 41 +ᵣ lit 2 *ᵣ peek (lit 23))
        (peek (lit 32 +ᵣ peek (lit 23)))))

private def expand :=
  seq (seq restoreTags restoreSizes) (expandStep.againLT 1 23)

private structure expanding (i : ruralDivisions_aux_instance) (k : ℕ) (m : ℕ → ℕ) : Prop where
  zero : m 1 = 0
  unit : m 2 = 1
  even : m 30 = 40
  odd : m 31 = 41
  pos : m 23 = i.flatInput.length+1-k
  src : ∀ j < i.flatInput.length+1-k, m (32+j) = i.initialMemory j
  both : ∀ a, 40 ≤ a → a ≤ 41 → ∀ j, i.flatInput.length+1-k ≤ j →
    m (ruralDivisions_aux_bank a j) = i.initialMemory j

variable {i : ruralDivisions_aux_instance} {B k : ℕ} {m : ℕ → ℕ}

set_option maxHeartbeats 700000 in
private theorem restore (h : ruralDivisions_aux_shifting B i.initialMemory (i.initialMemory 0-6) m)
    (room : 41+2*i.flatInput.length ≤ B) :
    ∃ n, ruralDivisions_aux_effect (restoreTags.seq restoreSizes) B m
      (restoreTags.length+restoreSizes.length) n ∧ i.expanding 0 n := by
  have size := i.length
  have vertices : m 4 = i.u := h.vertices
  have edges : m 6 = i.m := h.edges
  have store (j x : ℕ) (hj : j ≤ B) (hx : x ≤ B) {v : ℕ → ℕ} (unit : v 2 = 1) :=
    ruralDivisions_aux_effect.assign unit (.lit (by decide) hj) (.lit (by decide) hx)
  have a := store 33 3 (by omega) (by omega) h.unit
  have b := store 34 3 (by omega) (by omega) (show update m 33 3 2 = 1 by simp [h.unit])
  have ab := a.seq b
  let v := update (update m 33 3) 34 3
  have c := store 35 2 (by omega) (by omega) (show v 2 = 1 by simp [v,h.unit])
  have d := store 37 4 (by omega) (by omega) (show update v 35 2 2 = 1 by simp [v,h.unit])
  let w := update (update v 35 2) 37 4
  have e := store 30 40 (by omega) (by omega) (show w 2 = 1 by simp [w,v,h.unit])
  have f := store 31 41 (by omega) (by omega) (show update w 30 40 2 = 1 by simp [w,v,h.unit])
  let z := update (update w 30 40) 31 41
  have g := store 1 0 (by omega) (by omega) (show z 2 = 1 by simp [z,w,v,h.unit])
  let t := update z 1 0
  have tags : ruralDivisions_aux_effect restoreTags B m restoreTags.length t :=
    (ab.seq (c.seq d)).seq ((e.seq f).seq g)
  have one : t 2 = 1 := by simp [t,z,w,v,h.unit]
  have dim : t 6 = i.m := by simp [t,z,w,v,edges]
  have n := ruralDivisions_aux_effect.assign (B := B) one
    (.lit (by decide) (show 32 ≤ B by omega)) (.plus (.times
      (.lit (by decide) (show 5 ≤ B by omega)) (.peek (.lit (by decide) (by omega))
        (by decide) dim) (by omega)) (.lit (by decide) (show 16 ≤ B by omega)) (by omega))
  rw [← size] at n
  let u := update t 32 i.flatInput.length
  have cursor := ruralDivisions_aux_effect.assign (B := B) (show u 2 = 1 by simp [u,one])
    (.lit (by decide) (show 23 ≤ B by omega)) (.plus (.peek (.lit (by decide) (by omega))
      (by decide) (show u 32 = i.flatInput.length from Function.update_self ..))
      (.lit (by decide) (show 1 ≤ B by omega)) (by omega))
  let x := update u 23 (i.flatInput.length+1)
  have vert := ruralDivisions_aux_effect.assign (B := B) (show x 2 = 1 by simp [x,u,one])
    (.lit (by decide) (show 36 ≤ B by omega)) (.peek (.lit (by decide) (by omega))
      (by decide) (show x 4 = i.u by simp [x,u,t,z,w,v,vertices]))
  let y := update x 36 i.u
  have edge := ruralDivisions_aux_effect.assign (B := B) (show y 2 = 1 by simp [y,x,u,one])
    (.lit (by decide) (show 38 ≤ B by omega)) (.peek (.lit (by decide) (by omega))
      (by decide) (show y 6 = i.m by simp [y,x,u,dim]))
  let r := update y 38 i.m
  have keep (j) (hj : 38 < j) : r j = m j := by
    simp only [r,y,x,u,t,z,w,v]
    repeat rw [Function.update_of_ne (by omega)]
  have start : i.initialMemory 0 = i.flatInput.length := rfl
  refine ⟨r,tags.seq ((n.seq cursor).seq (vert.seq edge)),?_,?_,?_,?_,?_,?_,?_⟩
  · simp [r,y,x,u,t]
  · simp [r,y,x,u,one]
  · simp [r,y,x,u,t,z]
  · simp [r,y,x,u,t,z]
  · simp [r,y,x]
  · intro j hj
    by_cases small : j ≤ 6
    · interval_cases j <;> simp [r,y,x,u,t,z,w,v,initialMemory,flatInput]
    rw [Nat.add_comm,keep _ (by omega),h.moved _ (by omega) (by omega)]
  intro a ha _ j hj
  have lo : i.flatInput.length+32 < ruralDivisions_aux_bank a j := by
    unfold ruralDivisions_aux_bank; omega
  rw [keep _ (by omega),h.free _ (by omega)]
  unfold initialMemory
  rw [List.getElem?_eq_none (by rw [List.length_cons]; omega),
    List.getElem?_eq_none (by rw [List.length_cons]; omega)]

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

variable {i : ruralDivisions_aux_instance} {B k : ℕ} {m : ℕ → ℕ}

private theorem expanding.advance (h : i.expanding k m)
    (room : 41+2*i.flatInput.length ≤ B) (hk : k ≤ i.flatInput.length) :
    ∃ n, ruralDivisions_aux_effect expandStep B m expandStep.length n ∧
      i.expanding (k+1) n ∧ (n 1 < n 23 ↔ k < i.flatInput.length) := by
  let j := i.flatInput.length-k
  have pos : m 23 = j+1 := h.pos.trans (by unfold j; omega)
  have drop : i.flatInput.length+1-(k+1) = j := by unfold j; omega
  have le : j ≤ i.flatInput.length := Nat.sub_le _ _
  have val := h.src j (by omega)
  let v := update m 23 j
  have sub := ruralDivisions_aux_effect.assign (B := B) h.unit
    (.lit (by decide) (show 23 ≤ B by omega))
    (.minus (.peek (.lit (by decide) (by omega)) (by decide) pos)
      (.lit (by decide) (show 1 ≤ B by omega)) (by omega))
  rw [Nat.add_sub_cancel] at sub
  have copy (a) (ha : 40 ≤ a) (la : a ≤ 41) (w : ℕ → ℕ) (one : w 2 = 1)
      (addr : w 23 = j) (source : w (32+j) = i.initialMemory j) :=
    ruralDivisions_aux_effect.assign (B := B) one
      (.plus (.lit (by decide) (show a ≤ B by omega))
        (.times (.lit (by decide) (show 2 ≤ B by omega))
        (.peek (.lit (by decide) (by omega)) (by decide) addr) (by omega)) (by omega))
      (.peek (.plus (.lit (by decide) (show 32 ≤ B by omega))
        (.peek (.lit (by decide) (by omega)) (by decide) addr) (by omega)) (.inr (by omega)) source)
  have left := copy 40 (by decide) (by decide) v (by simp [v,h.unit]) (Function.update_self ..)
    (by rw [show v (32+j) = m (32+j) from Function.update_of_ne (by omega) _ _,val])
  let w := update v (40+2*j) (i.initialMemory j)
  have right := copy 41 (by decide) (by decide) w
    (by simp [w,v,h.unit,show 2 ≠ 40+2*j by omega]) (by simp [w,v,show 23 ≠ 40+2*j by omega])
    (by simp [w,v,show 32+j ≠ 40+2*j by omega,show 32+j ≠ 23 by omega,val])
  let n := update w (41+2*j) (i.initialMemory j)
  have keep (x) (l : x ≠ 23) (u : x ≠ 40+2*j) (r : x ≠ 41+2*j) : n x = m x := by
    simp [n,w,v,l,u,r]
  have zero : n 1 = 0 := (keep _ (by omega) (by omega) (by omega)).trans h.zero
  have atJ : n 23 = j := by simp [n,w,v,show 23 ≠ 41+2*j by omega,show 23 ≠ 40+2*j by omega]
  refine ⟨n,sub.seq (left.seq right),⟨zero,
    (keep _ (by omega) (by omega) (by omega)).trans h.unit,
    (keep _ (by omega) (by omega) (by omega)).trans h.even,
    (keep _ (by omega) (by omega) (by omega)).trans h.odd,atJ.trans drop.symm,?_,?_⟩,?_⟩
  · intro x hx
    rw [keep _ (by omega) (by omega) (by omega),h.src _ (by omega)]
  · intro a ha la x hx
    by_cases e : x = j
    · subst x
      interval_cases a <;> simp [ruralDivisions_aux_bank,n,w,show 40+2*j ≠ 41+2*j by omega]
    rw [keep _ (by unfold ruralDivisions_aux_bank; omega)
      (by unfold ruralDivisions_aux_bank; omega) (by unfold ruralDivisions_aux_bank; omega)]
    exact h.both a ha la x (by omega)
  rw [zero,atJ]
  unfold j
  omega

def splitInputArrays := ruralDivisions_aux_room.seq expand

def arrayCost :=
  64+restoreTags.length+restoreSizes.length+17*(expandStep.length+1)

theorem splitRun (i : ruralDivisions_aux_instance) (u : i.u ≤ B)
    (room : 41+2*i.flatInput.length ≤ B) :
    ∃ n, ruralDivisions_aux_runs splitInputArrays B i.initialMemory
        (arrayCost*(i.u+1)*(i.m+i.u+1)) n ∧
      n 1 = 0 ∧ n 2 = 1 ∧ ruralDivisions_aux_localMem 40 B n i.initialMemory ∧
        ruralDivisions_aux_localMem 41 B n i.initialMemory := by
  have size := i.length
  have len : i.initialMemory 0 = i.flatInput.length := rfl
  obtain ⟨m,first,shift⟩ := ruralDivisions_aux_roomRun (i.smallInput u (by omega))
    (by omega) rfl rfl rfl (by omega)
  obtain ⟨v,tags,init⟩ := restore shift room
  obtain ⟨w,copies,h⟩ := ruralDivisions_aux_effect.loop (x := 1) (y := 23)
    (I := i.expanding) (a := expandStep) (d := expandStep.length) (B := B)
    (by decide) (by decide) i.flatInput.length init (fun _ le _ state ↦ state.advance room le)
  obtain ⟨n,rest,safe,same⟩ := (tags.seq copies) m shift.bound (fun _ _ ↦ rfl)
  have tape (a : ℕ) (ha : 40 ≤ a) (la : a ≤ 41) (j : ℕ) :
      n (ruralDivisions_aux_bank a j) = i.initialMemory j :=
    (same _ (.inr (by unfold ruralDivisions_aux_bank; omega))).symm.trans
      (h.both a ha la j (by omega))
  refine ⟨n,(first.seq rest).mono ?_,(same _ (by decide)).symm.trans h.zero,
    (same _ (by decide)).symm.trans h.unit,
    ⟨safe,(same 30 (by decide)).symm.trans h.even,tape 40 (by decide) (by decide)⟩,
    ⟨safe,(same 31 (by decide)).symm.trans h.odd,tape 41 (by decide) (by decide)⟩⟩
  apply le_trans _ (Nat.mul_le_mul_right (i.m+i.u+1)
    (Nat.le_mul_of_pos_right arrayCost (Nat.succ_pos i.u)))
  unfold arrayCost
  generalize expandStep.length+1 = d
  have hi := Nat.mul_le_mul_right d (show i.flatInput.length+1 ≤ 17*(i.m+i.u+1) by omega)
  rw [Nat.mul_right_comm] at hi
  rw [Nat.add_mul (64+restoreTags.length+restoreSizes.length),Nat.add_mul (64+restoreTags.length),Nat.add_mul 64]
  have := Nat.le_mul_of_pos_right restoreTags.length (by omega : 0 < i.m+i.u+1)
  have := Nat.le_mul_of_pos_right restoreSizes.length (by omega : 0 < i.m+i.u+1)
  omega

end ruralDivisions_aux_instance

section

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

/-- Collect the odd positions, in decreasing order, into the interval
beginning at 43 plus the length. A write never hits an unread position. -/
private def ruralDivisions_aux_packStart :=
  seq (ruralDivisions_aux_assign (lit 27) (lit 43 +ᵣ peek (lit 41)))
    (ruralDivisions_aux_assign (lit 28) (peek (lit 27) +ᵣ peek (lit 41)))

private def ruralDivisions_aux_packStep :=
  seq (ruralDivisions_aux_assign (lit 41) (.bin .sub (peek (lit 41)) (lit 1)))
    (ruralDivisions_aux_assign (peek (lit 27) +ᵣ peek (lit 41))
      (peek (lit 43 +ᵣ lit 2 *ᵣ peek (lit 41))))

def ruralDivisions_aux_packOut :=
  seq (seq ruralDivisions_aux_packStart (ruralDivisions_aux_packStep.againLT 1 41))
    ruralDivisions_aux_ship

private structure ruralDivisions_aux_collating (l : List ℕ) (k : ℕ) (m : ℕ → ℕ) : Prop where
  zero : m 1 = 0
  unit : m 2 = 1
  start : m 27 = 43+l.length
  finish : m 28 = 43+l.length+l.length
  pos : m 41 = l.length-k
  src : ∀ j : Fin l.length, j.val < l.length-k → m (43+2*j.val) = l.get j
  dst : ∀ j : Fin l.length, l.length-k ≤ j.val → m (43+l.length+j.val) = l.get j

variable {B k : ℕ} {m : ℕ → ℕ} {l : List ℕ}

private theorem ruralDivisions_aux_collating.step (h : ruralDivisions_aux_collating l k m)
    (room : 43+2*l.length ≤ B) (hk : k < l.length) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_packStep B m ruralDivisions_aux_packStep.length n ∧
      ruralDivisions_aux_collating l (k+1) n ∧ (n 1 < n 41 ↔ k < l.length-1) := by
  let j : Fin l.length := ⟨l.length-(k+1),by omega⟩
  have idx : j.val = l.length-(k+1) := rfl
  have old := h.src j (by omega)
  let v := update m 41 j.val
  let n := update v (43+l.length+j.val) (l.get j)
  have sub := ruralDivisions_aux_effect.assign (B := B) h.unit
    (.lit (by decide) (show 41 ≤ B by omega)) (.minus
      (.peek (.lit (by decide) (by omega)) (by decide) h.pos)
      (.lit (by decide) (show 1 ≤ B by omega)) (by omega))
  rw [show l.length-k-1 = j.val by omega] at sub
  have atJ : v 41 = j.val := Function.update_self ..
  have start : v 27 = 43+l.length := by simp [v,h.start]
  have one : v 2 = 1 := by simp [v,h.unit]
  have move := ruralDivisions_aux_effect.assign (B := B) one (.plus
    (.peek (.lit (by decide) (by omega)) (by decide) start)
    (.peek (.lit (by decide) (by omega)) (by decide) atJ) (by omega))
    (.peek (.plus (.lit (by decide) (show 43 ≤ B by omega))
      (.times (.lit (by decide) (show 2 ≤ B by omega))
        (.peek (.lit (by decide) (by omega)) (by decide) atJ) (by omega)) (by omega))
      (.inr (by omega)) (show v (43+2*j.val) = l.get j by
        rw [show v (43+2*j.val) = m (43+2*j.val) from Function.update_of_ne (by omega) _ _,old]))
  have keep (x) (hx : x ≠ 41) (ne : x ≠ 43+l.length+j.val) : n x = m x := by simp [n,v,hx,ne]
  have pos : n 41 = j.val := (Function.update_of_ne (by omega) _ v).trans atJ
  have zero := (keep 1 (by omega) (by omega)).trans h.zero
  refine ⟨n,sub.seq move,⟨zero,(keep 2 (by omega) (by omega)).trans h.unit,
    (keep _ (by omega) (by omega)).trans h.start,(keep _ (by omega) (by omega)).trans h.finish,
    pos.trans idx,?_,?_⟩,?_⟩
  · intro x hx
    rw [keep _ (by omega) (by omega),h.src _ (by omega)]
  · intro x hx
    by_cases e : x.val = j.val
    · rw [Fin.ext e]
      exact Function.update_self ..
    rw [keep _ (by omega) (by omega),h.dst _ (by omega)]
  rw [zero,pos]
  omega

def ruralDivisions_aux_packCost :=
  ruralDivisions_aux_packStart.length+ruralDivisions_aux_packStep.length+19

theorem ruralDivisions_aux_packOutRun (bound : ∀ j, m j ≤ B)
    (zero : m 1 = 0) (unit : m 2 = 1) (room : 43+2*l.length ≤ B) (long : 5 ≤ l.length)
    (len : m (ruralDivisions_aux_bank 41 0) = l.length)
    (cells : ∀ j : Fin l.length, m (ruralDivisions_aux_bank 41 (j.val+1)) = l.get j) :
    ∃ n, ruralDivisions_aux_runs ruralDivisions_aux_packOut B m
        (ruralDivisions_aux_packCost*l.length) n ∧
      n 0 = l.length ∧ ∀ j : Fin l.length, n (j.val+1) = l.get j := by
  change m 41 = l.length at len
  let v := update m 27 (43+l.length)
  let w := update v 28 (43+l.length+l.length)
  have a := ruralDivisions_aux_effect.assign (B := B) unit (.lit (by decide) (show 27 ≤ B by omega))
    (.plus (.lit (by decide) (show 43 ≤ B by omega))
      (.peek (.lit (by decide) (by omega)) (by decide) len) (by omega))
  have b := ruralDivisions_aux_effect.assign (B := B) (show v 2 = 1 by simp [v,unit])
    (.lit (by decide) (show 28 ≤ B by omega)) (.plus
      (.peek (.lit (by decide) (by omega)) (by decide) (show v 27 = 43+l.length from Function.update_self ..))
      (.peek (.lit (by decide) (by omega)) (by decide) (show v 41 = l.length by simp [v,len])) (by omega))
  have init : ruralDivisions_aux_collating l 0 w := by
    refine ⟨by simp [w,v,zero],by simp [w,v,unit],by simp [w,v],Function.update_self ..,
      by simp [w,v,len],?_,fun j hj ↦ (Nat.not_le_of_lt j.isLt hj).elim⟩
    intro j _
    rw [← cells j,show ruralDivisions_aux_bank 41 (j.val+1) = 43+2*j.val by
      unfold ruralDivisions_aux_bank; omega]
    simp [w,v,show 43+2*j.val ≠ 27 by omega,show 43+2*j.val ≠ 28 by omega]
  obtain ⟨x,run,h⟩ := ruralDivisions_aux_effect.loop (x := 1) (y := 41) (B := B)
    (a := ruralDivisions_aux_packStep) (d := ruralDivisions_aux_packStep.length)
    (I := ruralDivisions_aux_collating l) (by decide) (by decide) (l.length-1) init
    (fun _ hk _ inv ↦ inv.step room (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l.length)] at run h
  have start : ruralDivisions_aux_effect ruralDivisions_aux_packStart B m
      ruralDivisions_aux_packStart.length w := a.seq b
  obtain ⟨y,copy,safe,agree⟩ := (start.seq run) m bound (fun _ _ ↦ rfl)
  obtain ⟨n,last,out⟩ := ruralDivisions_aux_shipRun (l := l) safe
    ((agree 2 (by decide)).symm.trans h.unit) ((agree 27 (by decide)).symm.trans h.start)
    ((agree 28 (by decide)).symm.trans h.finish) (by omega) long
    (fun j ↦ (agree _ (.inr (by omega))).symm.trans (h.dst j (by omega)))
  refine ⟨n,(copy.seq last).mono ?_,out⟩
  have := Nat.le_mul_of_pos_right ruralDivisions_aux_packStart.length (by omega : 0 < l.length)
  unfold ruralDivisions_aux_packCost
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm l.length]
  omega

end
end Disk
end GroupOptimization.DeltaModularIP
end
