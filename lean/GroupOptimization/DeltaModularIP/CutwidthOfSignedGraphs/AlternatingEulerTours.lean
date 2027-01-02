import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.AlternatingEulerToursHelpers
import GroupOptimization.DeltaModularIP.Shared.Flow.Lengths

noncomputable section

namespace GroupOptimization.DeltaModularIP

variable {V E : Type}

open Cutwidth

variable [Fintype V] [Fintype E]

open Finset

variable [DecidableEq V]

variable {H' : SignedGraph V E} {a q b : ℕ}

open Shared.Flow GainGraphs
open private Shared.Flow.Equality.telescope from GroupOptimization.DeltaModularIP.Shared.Flow.Equality

section

omit [Fintype V] [DecidableEq V]

omit [Fintype E] in
private theorem alternatingEulerTours_aux_close (f : E → Dart V) (S : Finset E)
    (x : State V) (zero : ∑ e ∈ S, Values f e = 0)
    (touch : ∃ e ∈ S, (f e).tail.1 = x.1 ∨ (f e).head.1 = x.1) :
    ∃ L : List (E × Bool), Follows (gainLift f (fun _ ↦ ())) x L x ∧
      (L.map Prod.fst).Nodup ∧ L ≠ [] ∧ ∀ e ∈ L, e.1 ∈ S := by
  classical
  obtain ⟨e,he,ht⟩ := touch
  let g (i : E) := sgn x.2 * Values f i x.1
  have hn : g e ≠ 0 := by
    have ne := (f e).diff
    rcases ht with h|h
    · have h' : x.1 ≠ (f e).head.1 := h ▸ ne
      simp [g, Values,Dart.val,atom,h,h',sgn]; split_ifs <;> decide
    · have h' : x.1 ≠ (f e).tail.1 := h ▸ ne.symm
      simp [g, Values,Dart.val,atom,h,h',sgn]; split_ifs <;> decide
  obtain ⟨i,hi,hp⟩ : ∃ i ∈ S, 0 < g i := by
    by_contra! h
    have neg := sum_neg' h ⟨e,he,lt_of_le_of_ne (h e he) hn⟩
    unfold g at neg
    rw [← mul_sum, ← Finset.sum_apply, zero] at neg
    simp at neg
  let γ := fun _ : E ↦ ()
  let D := gainLift f γ
  obtain ⟨a,ha,tail⟩ : ∃ a : E × Bool, a.1 ∈ S ∧ D.tail a = x := by
    rcases Trail.direction (f i) x hp with h|h
    · exact ⟨(i,true),hi,h⟩
    exact ⟨(i,false),hi,h⟩
  have rest : ∑ e ∈ S.erase a.1, Values f e = atom (D.head a) - atom x := by
    rw [← add_sum_erase _ _ ha] at zero
    rw [eq_neg_of_add_eq_zero_right zero, Values, (Equality.reading f γ a).value,
      neg_sub, ← tail]
  obtain ⟨L,hw,hnd,sub⟩ := Trail.route f γ _ _ _ rest
  refine ⟨a::L, ⟨tail,hw⟩, List.nodup_cons.mpr ⟨?_,hnd⟩, by simp, ?_⟩
  · intro h
    obtain ⟨b,hb,h⟩ := List.mem_map.mp h
    exact (mem_erase.mp (sub b hb)).1 h
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hm
  · exact ha
  exact (mem_erase.mp (sub b hm)).2

/-- A longest closed trail from x uses every edge incident with a visited vertex.
The unused edges still sum to zero, so any such edge would allow a splice. -/
private theorem alternatingEulerTours_aux_max (f : E → Dart V) (x : State V)
    (zero : ∑ e, Values f e = 0) :
    let D := gainLift f (fun _ ↦ ())
    ∃ L : List (E × Bool), Follows D x L x ∧ (L.map Prod.fst).Nodup ∧
      ∀ w ∈ x :: L.map D.head, ∀ i, (f i).tail.1 = w.1 ∨ (f i).head.1 = w.1 →
        i ∈ L.map Prod.fst := by
  classical
  let D := gainLift f (fun _ ↦ ())
  let A := univ.filter fun S : Finset E ↦ ∃ L : List (E × Bool),
    Follows D x L x ∧ (L.map Prod.fst).Nodup ∧ (L.map Prod.fst).toFinset = S
  have ha : ∅ ∈ A := mem_filter.mpr ⟨mem_univ _, [], rfl, by simp, rfl⟩
  obtain ⟨S, hs, max⟩ := exists_max_image A card ⟨∅,ha⟩
  obtain ⟨L, hw, nd, rfl⟩ := (mem_filter.mp hs).2
  refine ⟨L,hw,nd,?_⟩
  intro w hw' i ht
  by_contra hi
  have rest : ∑ e ∈ (L.map Prod.fst).toFinsetᶜ, Values f e = 0 := by
    have eq := sum_add_sum_compl (L.map Prod.fst).toFinset (Values f)
    rw [List.sum_toFinset _ nd, Shared.Flow.Equality.telescope hw, sub_self, zero_add,zero] at eq
    exact eq
  obtain ⟨M,hm,nm,ne,sub⟩ := alternatingEulerTours_aux_close f _ w rest
    ⟨i,mem_compl.mpr (by simpa using hi),ht⟩
  obtain ⟨P,Q,hpq,hp,hq⟩ : ∃ P Q, L = P ++ Q ∧ Follows D x P w ∧ Follows D w Q x := by
    rcases List.mem_cons.mp hw' with rfl|h
    · exact ⟨[],L,rfl,rfl,hw⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    obtain ⟨P,Q,rfl⟩ := List.mem_iff_append.mp he
    obtain ⟨y,hy,htail,hr⟩ := (follows_append _ _).mp hw
    exact ⟨P ++ [e],Q,by simp,(follows_append _ _).mpr ⟨y,hy,htail,rfl⟩,hr⟩
  subst L
  let N := P ++ M ++ Q
  have hn : Follows D x N x :=
    (follows_append _ _).mpr ⟨w,(follows_append _ _).mpr ⟨w,hp,hm⟩,hq⟩
  have dj (e) (he : e ∈ M.map Prod.fst) : e ∉ P.map Prod.fst ∧ e ∉ Q.map Prod.fst := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    simpa only [List.map_append,List.mem_toFinset,List.mem_append,not_or] using
      mem_compl.mp (sub a ha)
  have nn : (N.map Prod.fst).Nodup := by
    simp only [N,List.map_append,List.nodup_append,List.mem_append] at nd ⊢
    grind
  have le := max _ (mem_filter.mpr ⟨mem_univ _, N,hn,nn,rfl⟩)
  rw [List.toFinset_card_of_nodup nn,List.toFinset_card_of_nodup nd] at le
  simp only [N,List.length_map,List.length_append] at le
  have := List.length_pos_iff.mpr ne
  omega

end

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem alternatingEulerTours_aux_join (H : SignedGraph V E) (h : Loopless H)
    (e : E) : (underlying H).Adj (H.left e) (H.right e) :=
  ⟨h e, Or.inl ⟨e,Or.inl ⟨rfl,rfl⟩⟩⟩

private theorem alternatingEulerTours_aux_exist (hH : BalancedEnds H' a q b)
    (C : (underlying H').ConnectedComponent) (hC : (componentEdges H' C).Nonempty) :
    Nonempty (EulerTour H' C) := by
  classical
  obtain ⟨e₀,h₀,_⟩ := hC
  let u (s : ℤˣ) := decide (s = 1)
  let d (c : Bool) : ℤˣ := if c then 1 else -1
  have ud (s : ℤˣ) : d (u s) = s := by
    rcases Int.units_eq_one_or s with h|h <;> simp [h,u,d]
  have du (s : ℤˣ) : d (!(u s)) = -s := by
    rcases Int.units_eq_one_or s with h|h <;> simp [h,u,d]
  have sg (s : ℤˣ) : sgn (u s) = (s : ℤ) := by
    rcases Int.units_eq_one_or s with h|h <;> simp [h,u,sgn]
  let f (e : E) : Dart V :=
    ⟨(H'.left e, u (H'.ε e)),(H'.right e, u (-H'.ε' e)),hH.loopless e⟩
  let D := gainLift f (fun _ ↦ ())
  let x : State V := (H'.left e₀,true)
  have zero : ∑ e, Values f e = 0 := by
    funext v
    rw [Finset.sum_apply]
    change ∑ e, Values f e v = 0
    rw [← hH.zero v]
    apply sum_congr rfl
    intro e _
    simp [Values,Dart.val,atom,f,sg,SignedGraph.incidence,sub_eq_add_neg]
    split <;> simp
  obtain ⟨L,hw,nd,full⟩ := alternatingEulerTours_aux_max f x zero
  have pos : 0 < L.length := by
    have h := full x (by simp) e₀ (Or.inl rfl)
    cases L <;> simp at h ⊢
  let w (i : Fin L.length) := D.head (L.get i)
  let e (i : Fin L.length) := (L.get i).1
  have einj : Function.Injective e := by
    intro i j he
    have inj := List.nodup_iff_injective_get.mp nd
    have eq : (L.map Prod.fst).get ⟨i.val,by simp⟩ =
        (L.map Prod.fst).get ⟨j.val,by simp⟩ := by
      simpa [e,List.get_eq_getElem] using he
    exact Fin.ext (congrArg (@Fin.val (L.map Prod.fst).length) (inj eq))
  have idx := WalkIndices.endpoints hw
  have nxt (i) : w i = D.tail (L.get (SignedGraph.next i)) := by
    by_cases h : i.val + 1 < L.length
    · exact (idx i).2.1 _ (Nat.mod_eq_of_lt h).symm
    have hh : i.val + 1 = L.length := by omega
    exact ((idx i).2.2 hh).trans ((idx _).1 (by simp [SignedGraph.next,hh])).symm
  let τ : AlternatingClosedTrail H' := {
    n := L.length
    positive := pos
    v := fun i ↦ (w i).1
    e := ⟨e,einj⟩
    d := fun i ↦ d (w i).2
    step := by
      intro i
      dsimp only
      rw [nxt]
      generalize SignedGraph.next i = j
      change H'.CoverArc (L.get j).1 ((D.tail (L.get j)).1,d (D.tail (L.get j)).2)
        ((D.head (L.get j)).1,d (D.head (L.get j)).2)
      generalize L.get j = t
      rcases t with ⟨a,_|_⟩ <;> simp [D,gainLift,f,mate,ud,du,SignedGraph.CoverArc,SignedGraph.mate] }
  have ends (t : E × Bool) :
      (D.tail t).1 = H'.left t.1 ∧ (D.head t).1 = H'.right t.1 ∨
      (D.tail t).1 = H'.right t.1 ∧ (D.head t).1 = H'.left t.1 := by
    rcases t with ⟨_,_|_⟩
    · exact Or.inr ⟨rfl,rfl⟩
    exact Or.inl ⟨rfl,rfl⟩
  have walk {a b} {M : List (E × Bool)} (h : Follows D a M b)
      (ha : a.1 ∈ C.supp) : ∀ t ∈ M, t.1 ∈ componentEdges H' C := by
    induction M generalizing a with
    | nil => simp
    | cons t M ih =>
      obtain ⟨rfl,hw⟩ := h
      have eq := SimpleGraph.ConnectedComponent.sound
        (alternatingEulerTours_aux_join H' hH.loopless t.1).reachable
      have hl : H'.left t.1 ∈ C.supp ↔ H'.right t.1 ∈ C.supp := by
        rw [C.mem_supp_iff,C.mem_supp_iff,eq]
      have hb : (D.head t).1 ∈ C.supp ∧ t.1 ∈ componentEdges H' C := by
        change _ ∧ H'.left t.1 ∈ C.supp ∧ H'.right t.1 ∈ C.supp
        rcases ends t with ⟨p,q⟩|⟨p,q⟩ <;> rw [p] at ha <;> rw [q] <;> tauto
      intro t' ht'
      rcases List.mem_cons.mp ht' with rfl|h'
      · exact hb.2
      exact ih hw hb.1 _ h'
  have sub (i : Fin L.length) := walk hw h₀ _ (List.get_mem L i)
  have hx : x.1 ∈ Set.range τ.v :=
    ⟨⟨L.length-1,by change _ < L.length; omega⟩,congrArg Prod.fst ((idx _).2.2 (by simp; omega))⟩
  have use {v} (hv : v ∈ Set.range τ.v) (a : E) (ha : H'.left a = v ∨ H'.right a = v) :
      a ∈ Set.range τ.e := by
    obtain ⟨i,rfl⟩ := hv
    have mem := full (w i) (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_,List.get_mem L i,rfl⟩)) a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨j,rfl⟩
  have endpoints (a) (ha : a ∈ Set.range τ.e) :
      H'.left a ∈ Set.range τ.v ∧ H'.right a ∈ Set.range τ.v := by
    obtain ⟨i,rfl⟩ := ha
    have head : (D.head (L.get i)).1 ∈ Set.range τ.v := ⟨i,rfl⟩
    have tail : (D.tail (L.get i)).1 ∈ Set.range τ.v := by
      by_cases hi : i.val = 0
      · rw [(idx i).1 hi]; exact hx
      have ii : i.val < L.length := i.isLt
      let j : Fin L.length := ⟨i.val-1,by omega⟩
      exact ⟨j,congrArg Prod.fst ((idx j).2.1 i (by dsimp [j]; omega))⟩
    change H'.left (L.get i).1 ∈ _ ∧ H'.right (L.get i).1 ∈ _
    rcases ends (L.get i) with ⟨p,q⟩|⟨p,q⟩ <;> rw [p] at tail <;> rw [q] at head <;> tauto
  have all : C.supp ⊆ Set.range τ.v := by
    intro v hv
    obtain ⟨P⟩ := SimpleGraph.ConnectedComponent.exact
      (((C.mem_supp_iff _).mp h₀).trans ((C.mem_supp_iff _).mp hv).symm)
    suffices ∀ {u v}, (underlying H').Walk u v → u ∈ Set.range τ.v → v ∈ Set.range τ.v from
      this P hx
    intro u v p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro hu
      apply ih
      rcases h.2 with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact (endpoints a (use hu a (.inl rfl))).2
      · exact (endpoints a (use hu a (.inr rfl))).1
      · exact (endpoints a (use hu a (.inr rfl))).1
      · exact (endpoints a (use hu a (.inl rfl))).2
  refine ⟨⟨τ,Set.Subset.antisymm ?_ all,Set.Subset.antisymm ?_ ?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    change (D.head (L.get i)).1 ∈ C.supp
    rcases ends (L.get i) with h|h <;> rw [h.2]
    · exact (sub i).2
    exact (sub i).1
  · rintro _ ⟨i,rfl⟩
    exact sub i
  · exact fun a h ↦ use (all h.1) a (.inl rfl)

variable {C : (underlying H').ConnectedComponent}

omit [Fintype V] in
private theorem alternatingEulerTours_aux_visits (hH : BalancedEnds H' a q b)
    (τ : EulerTour H' C) (v : V) (d : ℤˣ) (S : Finset (Fin τ.n))
    (hs : ∀ i ∈ S, τ.v i = v ∧ τ.d i = d) : S.card ≤ aPlus a b := by
  classical
  by_contra! h
  let k := aPlus a b
  obtain ⟨D,sub,sz⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ S.card from h)
  let p : Fin (k+1) ↪o Fin τ.n := D.orderEmbOfFin sz
  have good (i) := hs (p i) (sub (D.orderEmbOfFin_mem sz i))
  have zero (i j : Fin (k+1)) (h : i ≤ j) (x) :
      ∑ e ∈ (Ioc (p i) (p j)).map τ.e, H'.incidence x e = 0 := by
    rw [alternatingEulerTours_aux_sum τ x _ _ (p.monotone h),
      (good i).1,(good i).2,(good j).1,(good j).2,sub_self]
  let U := Ioc (p 0) (p (Fin.last k))
  let W (i : Fin k) := Ioc (p i.castSucc) (p i.succ)
  have subU (i) : W i ⊆ U := Ioc_subset_Ioc (p.monotone (Fin.zero_le _))
    (p.monotone (Fin.le_last _))
  have before (i j : Fin k) (hij : i < j) : Disjoint (W i) (W j) := by
    have le := p.monotone (show i.succ ≤ j.castSucc from hij)
    exact disjoint_left.mpr fun x hi hj ↦ (mem_Ioc.mp hj).1.not_ge ((mem_Ioc.mp hi).2.trans le)
  have all (x) : ∑ e ∈ univ.map τ.e, H'.incidence x e = 0 := by
    rw [sum_map, ← Equiv.sum_comp (finRotate τ.n) (fun i ↦ H'.incidence x (τ.e i))]
    simp only [alternatingEulerTours_aux_rotate,alternatingEulerTours_aux_diff,sum_sub_distrib]
    rw [← funext (@alternatingEulerTours_aux_rotate τ.n),
      Equiv.sum_comp (finRotate τ.n) (fun i ↦ if x = τ.v i then (τ.d i : ℤ) else 0),sub_self]
  let F : Fin (k+1) → Finset (Fin τ.n) := Fin.cases Uᶜ W
  have pair : Pairwise fun i j ↦ Disjoint (F i) (F j) := by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (h rfl).elim
    · exact disjoint_left.mpr fun _ hi hj ↦ mem_compl.mp hi (subU _ hj)
    · exact disjoint_left.mpr fun _ hi hj ↦ mem_compl.mp hj (subU _ hi)
    · rcases lt_or_gt_of_ne (mt (congrArg Fin.succ) h) with lt|gt
      · exact before _ _ lt
      exact (before _ _ gt).symm
  apply hH.words
  refine ⟨fun i ↦ (F i).map τ.e,?_,fun i j h ↦ (disjoint_map τ.e).mpr (pair h)⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    change H'.Word (Uᶜ.map τ.e)
    refine ⟨⟨τ.e (p 0),mem_map.mpr ⟨_,by simp [U],rfl⟩⟩,fun x ↦ ?_⟩
    have t := sum_add_sum_compl U (fun i ↦ H'.incidence x (τ.e i))
    have z := zero 0 _ (Fin.le_last _) x
    have y := all x
    rw [sum_map] at z y ⊢
    rwa [show ∑ i ∈ U, H'.incidence x (τ.e i) = 0 from z,zero_add,y] at t
  | succ i =>
    exact ⟨⟨_,mem_map.mpr ⟨_,mem_Ioc.mpr ⟨p.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ),le_rfl⟩,rfl⟩⟩,
      zero _ _ (show i.castSucc < i.succ from Fin.castSucc_lt_succ).le⟩

/-- Lemma L.2 (Alternating Euler tours). Each component of H⁺ with an edge admits
an alternating Euler tour. Each vertex occurs at most 2a⁺ times on the tour and
has degree at most 4a⁺. -/
theorem alternatingEulerTours (hH : BalancedEnds H' a q b)
    (C : (underlying H').ConnectedComponent) (hC : (componentEdges H' C).Nonempty) :
    Nonempty (EulerTour H' C) ∧ ∀ τ : EulerTour H' C, ∀ v ∈ C.supp,
      (Finset.univ.filter fun i ↦ τ.v i = v).card ≤ 2 * aPlus a b ∧
      degree H' v ≤ 4 * aPlus a b := by
  classical
  refine ⟨alternatingEulerTours_aux_exist hH C hC, ?_⟩
  intro τ v hv
  let S := univ.filter fun i ↦ τ.v i = v
  have bound : S.card ≤ 2 * aPlus a b := by
    rw [two_mul, ← card_filter_add_card_filter_not (s := S) (fun i ↦ τ.d i = 1)]
    apply Nat.add_le_add
    · exact alternatingEulerTours_aux_visits hH τ v 1 _ fun i hi ↦
        ⟨(mem_filter.mp (mem_filter.mp hi).1).2, (mem_filter.mp hi).2⟩
    · exact alternatingEulerTours_aux_visits hH τ v (-1) _ fun i hi ↦
        ⟨(mem_filter.mp (mem_filter.mp hi).1).2,
          (Int.units_eq_one_or (τ.d i)).resolve_left (mem_filter.mp hi).2⟩
  refine ⟨bound,?_⟩
  have sub : (univ.filter fun e ↦ H'.left e = v ∨ H'.right e = v) ⊆
      S.map τ.e ∪ S.image (fun i ↦ τ.e (SignedGraph.next i)) := by
    intro e he
    have ha := (mem_filter.mp he).2
    have hc : e ∈ Set.range τ.e := by
      rw [τ.edges]
      have eq := SimpleGraph.ConnectedComponent.sound
        (alternatingEulerTours_aux_join H' hH.loopless e).reachable
      have hl : H'.left e ∈ C.supp ↔ H'.right e ∈ C.supp := by
        rw [C.mem_supp_iff,C.mem_supp_iff,eq]
      change H'.left e ∈ C.supp ∧ H'.right e ∈ C.supp
      rcases ha with rfl|rfl <;> tauto
    obtain ⟨j,rfl⟩ := hc
    obtain ⟨i,hi⟩ := (finRotate τ.n).surjective j
    rw [alternatingEulerTours_aux_rotate] at hi
    subst j
    have hh := τ.step i
    simp only [SignedGraph.CoverArc,SignedGraph.mate,Prod.mk.injEq] at hh
    have hor : τ.v (SignedGraph.next i) = v ∨ τ.v i = v := by grind
    rcases hor with h|h
    · exact mem_union_left _ (mem_map.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    ((Nat.add_le_add (card_map ..).le card_image_le).trans (by omega)))

end GroupOptimization.DeltaModularIP
end
