import GeneralDeltaChallenges.AstraRegularHub
import GeneralDeltaIP.Paper3.KpConclusion

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag Paper.S3 Signed Routing
open Module (finrank)
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {n s j : ℕ}
  {U W A X : Space E} {P Q : Set E} {t : E → E}
  {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin j)}
  {R Y : Set M} {B : Set (M ⊕ E)} {r : Fin n → M} {p : M → M}
  {L : Fin n → Set (M ⊕ E)} {q : Edge n → E}


omit [Fintype E] in
theorem pinned_local (cells : Pair.Cells A t f) (cls : Classes A P t f p)
    {a b : M} (ne : p a ≠ p b) {e : E} {x : Bits E} (hx : x ∈ A)
    (sub : support x ⊆ insert e P) (val : f x = pair a b) :
    ∃ (w : Bits E) (u v : M), LocalWord A P t e w ∧ f w = pair u v ∧
      p u = p a ∧ p v = p b ∧ u ∈ boundary A t f (t e) ∧ v ∈ boundary A t f (t e) := by
  let D := t ⁻¹' {t e}
  let w := D.indicator x
  have mem : w ∈ A := cells.1 {t e} x hx
  have dx : support w ⊆ D := Set.support_indicator_subset ..
  have wx : support w ⊆ support x := fun i hi ↦ by
    change x i ≠ 0
    exact fun h ↦ hi ((Set.indicator_of_mem (dx hi) x).trans h)
  have off : support (x-w) ⊆ P := by
    intro i hi
    by_contra hit
    by_cases eq : i = e
    · subst i
      exact hi (sub_eq_zero.mpr (Set.indicator_of_mem (show e ∈ D from rfl) x).symm)
    have z : x i = 0 := by_contra fun h ↦ (sub h).elim eq hit
    have z' : w i = 0 := by_contra fun h ↦ wx h z
    exact hi (sub_eq_zero.mpr (z.trans z'.symm))
  have pins : f (x-w) ∈ pinTrace A P f :=
    ⟨_,Pair.mem_onSet.mpr ⟨A.sub_mem hx mem,off⟩,rfl⟩
  rw [← cls.ker,LinearMap.mem_ker,map_sub,map_sub,sub_eq_zero,val,collapse_pair] at pins
  have live := ScalarChoices.nonzero ne
  have nz : f w ≠ 0 := fun h ↦ live (by rw [pins,h,map_zero])
  have one : w e = 1 := by
    by_contra miss
    have z : w e = 0 := by revert miss; generalize w e = b; revert b; decide
    have pin : support w ⊆ P := by
      intro i hi
      exact (sub (wx hi)).resolve_left (fun eq ↦ hi (eq.symm ▸ z))
    have bad : f w ∈ pinTrace A P f := ⟨_,Pair.mem_onSet.mpr ⟨mem,pin⟩,rfl⟩
    rw [← cls.ker,LinearMap.mem_ker] at bad
    exact live (pins.trans bad)
  obtain ⟨u,v,ne',hv⟩ := Pins.local_pair cells mem dx nz
  rw [hv,collapse_pair] at pins
  have loc : LocalWord A P t e w := ⟨mem,one,Set.subset_inter (wx.trans sub) dx⟩
  have mem' : w ∈ privateSpace A t (t e) := Pair.mem_onSet.mpr ⟨mem,dx⟩
  have left : u ∈ boundary A t f (t e) := ⟨_,⟨w,mem',hv⟩,mem_pair.mpr (.inl ⟨rfl,ne'⟩)⟩
  have right : v ∈ boundary A t f (t e) := ⟨_,⟨w,mem',hv⟩,mem_pair.mpr (.inr ⟨rfl,ne'⟩)⟩
  rcases orient_pair ne pins.symm with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨_,_,_,loc,hv,ha,hb,left,right⟩
  exact ⟨_,v,u,loc,hv.trans (add_comm ..),hb,ha,right,left⟩

theorem build_region (large : ∀ τ : Edge n → E, (∀ c, (τ ⁻¹' {c}).ncard ≤ 9) →
      ∃ a : Fin s ↪o Fin n, Injective (τ ∘ onEdges a))
    (disp : SplitDisplay U ∅ 0 t A W f g) (sub : B ⊆ retained Y)
    (cl : Closed (stars (boundary A t f)) (retained Y) B) (pin : Pinned A P Q f Y B r) :
    ∃ (q : Edge s → E) (p : M → M) (v : Fin s → M),
      Set.range q ⊆ Q ∧ Region A P t f q p v Y B := by
  obtain ⟨p,cls⟩ := pinClasses A P t f disp.cells
  have inj : Injective (p ∘ r) := fun i j eq ↦
    by_contra fun ne ↦ pin.distinct i j ne ((cls.same ..).mp eq)
  choose q hq x hx sub' val using pin.labels
  choose w u v words using fun e : Edge n ↦ pinned_local disp.cells cls
    (show p (r e.val.1) ≠ p (r e.val.2) from inj.ne e.property.ne) (hx e) (sub' e) (val e)
  obtain ⟨a,distinct⟩ := large (t ∘ q) (by
    intro i
    let D := boundary A t f i
    have bound : D.ncard ≤ 3 := disp.boundary_small _
    have cost : (D ×ˢ D).ncard ≤ 9 := by
      rw [Set.ncard_prod]
      exact Nat.mul_le_mul bound bound
    apply le_trans _ cost
    apply Set.ncard_le_ncard_of_injOn (fun e ↦ (u e,v e))
    · intro e he
      unfold D
      rw [show i = t (q e) from Eq.symm he]
      exact (words e).2.2.2.2
    intro e _ d _ eq
    apply Subtype.ext
    apply Prod.ext
    · apply inj
      exact (words e).2.2.1.symm.trans
        ((congrArg p (congrArg Prod.fst eq)).trans (words d).2.2.1)
    · apply inj
      exact (words e).2.2.2.1.symm.trans
        ((congrArg p (congrArg Prod.snd eq)).trans (words d).2.2.2.1))
  have model : ClassModel A P t f (q ∘ onEdges a) p (r ∘ a) := by
    refine ⟨cls,inj.comp a.injective,distinct,?_⟩
    intro e
    obtain ⟨loc,read,left,right,_⟩ := words (onEdges a e)
    exact ⟨_,_,_,loc,read,left,right⟩
  obtain ⟨L,full,align⟩ := classBranches A P t f _ p _ model disp.boundary_small
  have away (i : Fin s) (x) (eq : p x = p ((r ∘ a) i)) : x ∉ Y :=
    pin.away _ _ ((cls.same ..).mp eq)
  have cut := closedModel _ _ _ _ full cl (by
    rintro i _ hi ⟨x,hy,rfl⟩
    exact away i _ ((align i _).mp hi) hy)
    (fun i ↦ ⟨_,(align i _).mpr rfl,pin.reps (a i)⟩)
  refine ⟨_,_,_,?_,model,sub,cl,away,fun i ↦ pin.reps (a i),_,cut,
    fun _ ↦ Set.inter_subset_right,?_⟩
  · rintro _ ⟨e,rfl⟩
    exact hq _
  intro i x
  exact and_comm.trans (and_congr_right fun _ ↦ align _ _)
theorem complete_clear (disp : SplitDisplay U ∅ 0 t A W f g)
    (zero : ∀ i, ∀ u ∈ publicPart B, ∀ w ∈ publicPart B, u ≠ w → ∀ x,
        Pair.Elementary (privateSpace A t i) x → f x = pair u w → g x = 0) :
    Cleared A t f g (publicPart B) := by
  refine ⟨zero,?_⟩
  intro i hit inside x hx
  have comp : Component A (t ⁻¹' {i}) := by
    obtain ⟨u,_,⟨w,hw,rfl⟩,nz⟩ := hit
    have nw : w ≠ 0 := by
      rintro rfl
      exact nz (by simp)
    obtain ⟨e,he⟩ := Function.ne_iff.mp nw
    have eq : t e = i := (Pair.mem_onSet.mp hw).2 he
    rw [← eq]
    exact disp.indecomposable e
  obtain ⟨rank,pairs,get⟩ := contactPairs A _ comp f
    (fun z hz ↦ disp.cells.2.1 _ hz.1) (disp.boundary_small i)
  funext β
  let h := (LinearMap.proj β).comp g
  have vanish (y) (hy : y ∈ (privateSpace A t i).map f) (ny : y ≠ 0) :
      ¬ ∃ z, Pair.Elementary (privateSpace A t i) z ∧ f z = y ∧ h z = 1 := by
    obtain ⟨w,hw,rfl⟩ := hy
    obtain ⟨a,ha,b,hb,ne,read⟩ := pairs _ hw ny
    rintro ⟨z,elem,eq,one⟩
    change g z β = 1 at one
    rw [zero i _ (inside ha) _ (inside hb) ne _ elem (eq.trans read),Pi.zero_apply] at one
    exact zero_ne_one one
  rcases scalarDichotomy A _ comp f h rank with ⟨σ,fixed⟩|free
  · change h x = 0
    rw [fixed x hx]
    by_cases n : f x = 0
    · rw [n,zero_dotProduct]
    obtain ⟨a,ha,b,hb,ne,read⟩ := pairs _ hx n
    obtain ⟨w,elem,eq⟩ := get _ ha _ hb ne
    rw [read,← eq,← fixed _ elem.1]
    change g w β = 0
    rw [zero i _ (inside ha) _ (inside hb) ne _ elem eq,Pi.zero_apply]
  obtain ⟨u,y,hy,nz⟩ := hit
  have n : y ≠ 0 := fun e ↦ nz (congrFun e u)
  have bad := free _ hy n 1 (vanish _ hy n)
  obtain ⟨_,_,z,hz,nz',ne⟩ := bad _ hy n 1 (vanish _ hy n)
  exact (ne (bad _ hz nz' 1 (vanish _ hz nz')).1.symm).elim
theorem second_contact (folded : Folded U X t f g R Y P q p r L) (e : Edge n) :
    ∃ v ∈ sees X t f R (t (q e)), Sum.inl v ∈ L e.val.2 := by
  obtain ⟨x,hx,supp,eq⟩ := folded.labels.pair e
  let D := t ⁻¹' {t (q e)}
  let y := D.indicator x
  have hy : y ∈ X := folded.visible.pieces.1 {t (q e)} x hx
  have sub : support (x-y) ⊆ P := by
    intro j hj
    have out : j ∉ D := fun h ↦ hj (sub_eq_zero.mpr (Set.indicator_of_mem h x).symm)
    have nz : x j ≠ 0 := fun h ↦ hj (sub_eq_zero.mpr (h.trans (Set.indicator_of_notMem out x).symm))
    exact (supp nz).resolve_left (fun h ↦ out (h.symm ▸ (show q e ∈ D from rfl)))
  have pins := folded.labels.pins _ (X.sub_mem hx hy) sub
  rw [map_sub,map_sub,sub_eq_zero] at pins
  have hit : collapse p (f y) (p (r e.val.2)) ≠ 0 := by
    rw [← pins,eq,collapse_pair]
    exact mem_pair.mpr (.inr ⟨rfl,folded.labels.distinct.ne e.property.ne⟩)
  rw [collapse_apply] at hit
  obtain ⟨v,hv,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hit
  have pv : p v = p (r e.val.2) := Set.mem_toFinset.mp hv
  have vr := (folded.visible.live y hy nz).resolve_right (folded.away _ _ pv)
  obtain ⟨j,hj,bd⟩ := folded.visible.pieces.1.boundary_witness hy nz
  have inside : j ∈ D := by
    by_contra out
    exact hj (Set.indicator_of_notMem out x)
  rw [show t j = t (q e) from inside] at bd
  exact ⟨v,⟨bd,vr⟩,(folded.ordinary _ _).mpr ⟨vr,pv⟩⟩

omit [Fintype M] in
theorem triple_cost (T : E → Set M) (small : ∀ i, (T i).ncard ≤ 3)
    (S : Set E) :
    (⋃ i ∈ S, T i).ncard ≤ 3 * S.ncard := by
  have h := S.toFinite
  induction S, h using Set.Finite.induction_on with
  | empty => simp
  | @insert i S out f ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem out f,Nat.mul_add,Nat.mul_one,add_comm _ 3]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add (small i) ih)

theorem many_outside (model : Folded W X t f g R Y P q p r L) (sub : Set.range q ⊆ Q)
    (D B : Set (M ⊕ E)) (cut : Cut (stars (sees X t f R)) D B) (miss : Misses L D) :
    n ≤ (D ∩ B).ncard + 3 * (survives (sees X t f R) t Q D).ncard + 1 := by
  let T := sees X t f R
  let S := survives T t Q D
  let F : Set (M ⊕ E) := Sum.inl '' (⋃ i ∈ S, T i)
  let I := {i | ¬ Disjoint (L i) D}
  let J := {i | ¬ Disjoint (L i) F}
  have first : I.ncard ≤ (D ∩ B).ncard :=
    hitBound _ _ ∅ _ _ model.full ⟨cut,Set.empty_subset _,miss⟩
  have last : J.ncard ≤ 3 * S.ncard :=
    (Signed.touched _ model.full.2.1 F).trans (le_trans Set.ncard_image_le
      (triple_cost T model.visible.small S))
  have bad (e : Edge n) (ha : e.val.1 ∉ I ∪ J) (hb : e.val.2 ∉ I ∪ J) : False := by
    obtain ⟨v,hv,vL⟩ := model.first_contact e
    obtain ⟨w,hw,wL⟩ := second_contact model e
    have ne : v ≠ w := fun eq ↦ Set.disjoint_left.mp (model.full.2.1 e.property.ne)
      vL (eq.symm ▸ wL)
    have high : t (q e) ∈ S := by
      refine ⟨⟨q e,sub ⟨e,rfl⟩,rfl⟩,?_⟩
      by_contra! few
      exact ne ((Set.ncard_le_one (Set.toFinite _)).mp (Nat.le_of_lt_succ few) v
        ⟨hv,fun h ↦ ha (.inl (Set.not_disjoint_iff.mpr ⟨_,vL,h⟩))⟩ w
        ⟨hw,fun h ↦ hb (.inl (Set.not_disjoint_iff.mpr ⟨_,wL,h⟩))⟩)
    exact ha (.inr (Set.not_disjoint_iff.mpr
      ⟨_,vL,v,Set.mem_iUnion₂.mpr ⟨_,high,hv⟩,rfl⟩))
  have one : (I ∪ J)ᶜ.ncard ≤ 1 := by
    apply (Set.ncard_le_one (Set.toFinite _)).mpr
    intro i hi l hl
    rcases lt_trichotomy i l with lt|eq|gt
    · exact (bad ⟨(i,l),lt⟩ hi hl).elim
    · exact eq
    exact (bad ⟨(l,i),gt⟩ hl hi).elim
  have total := Set.ncard_add_ncard_compl (I ∪ J)
  rw [Nat.card_fin] at total
  rw [← total]
  exact Nat.add_le_add ((Set.ncard_union_le ..).trans (Nat.add_le_add first last)) one

open Paper.S3.Kp

theorem hubLocalization : HubLocalization := by
  intro k j z
  obtain ⟨w,select⟩ := second_region k j
  obtain ⟨b,place⟩ := localize (k + 2 * cliqueBound k) j (z+w)
  refine ⟨z+w+b,?_⟩
  intro s big hs
  obtain ⟨m,hm,step⟩ := select s hs
  obtain ⟨N,pick⟩ := rainbow m 9
  refine ⟨N,?_⟩
  intro E M _ _ n U A R P Q t f g Y B r large flag near disp small sub cl pin zero
  obtain ⟨q,p,v,tags,model⟩ := build_region (s := m) (fun τ ↦ pick n large τ) disp sub cl pin
  have clear := complete_clear disp zero
  let _ : Nonempty M := ⟨v ⟨0,by omega⟩⟩
  let _ : Nonempty E := ⟨q ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩⟩
  obtain ⟨U₁,V,g₁,Z,B',c,r',tiny,cost,join,close,reg,shown,clear',through⟩ :=
    step U _ A R ∅ P t f g q p v Y B flag disp model clear rfl near
  obtain ⟨X,t',D,v',L,model'⟩ := ready shown reg hs clear' through
  have le : U₁ ≤ V := join ▸ le_sup_left
  obtain ⟨H,dim,same⟩ := quotient_words le close
  have price : distance U (V ⊓ dual H) ≤ cliqueBound k := by rwa [same]
  have size := (Set.ncard_union_le ..).trans (Nat.add_le_add small tiny)
  obtain ⟨A',Z',incl,_,marks,low,rank⟩ :=
    place V H X t' f g₁ D (Y ∪ Z) P _ p v' L size model' dim (nearby_flag flag price) (by omega)
  let H₀ := Submodule.span (ZMod 2) A'
  have less : H₀ ≤ H := Submodule.span_le.mpr incl
  have drop : distance (V ⊓ dual H) (V ⊓ dual H₀) ≤ cliqueBound (k + 2 * cliqueBound k) := by
    rw [inf_comm V,inf_comm V]
    apply (distance_inf_le ..).trans
    rw [distance_dual,distance_comm,distance_of_le less]
    exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact rank)
  have folded := model'.toFolded
  refine ⟨M,inferInstance,V,H₀,X,t',f,g₁,D,Y ∪ Z,L,
    (distance_triangle ..).trans (Nat.add_le_add price drop),
    (Submodule.finrank_mono less).trans dim,size.trans (by omega),folded.duality,folded.visible,
    allTraversals _ _ _ _ _ _ folded.visible,moveSpoke _ _ _ _ _ _ folded.visible,folded.full,
    many_outside folded ((Set.range_comp_subset_range ..).trans tags),?_⟩
  obtain ⟨I,J,⟨cut,inside,miss⟩,bound⟩ := low
  refine ⟨I,J,cut,miss,bound.trans (by omega),?_⟩
  exact loc_span folded.visible (fun _ h ↦ h) (fun _ h ↦ h) A'
    (fun w hw ↦ (marks w hw).trans (fun u hu ↦ inside ⟨u,hu,rfl⟩))

end GroupOptimization.GeneralDeltaIP.Astra.Regular
