import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.ImprovementStepHelpers
import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.MultiplicativeWeightsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

open SignedFlows
open Filter Topology Finset
open Shared.Flow
open VertexLengths

section

open GroupSFM GroupSFM.Machine Graphic.Grid

/-! ### The numbered search realizes the successive minimum-distance settlements -/

section

variable {V E : Type} (D : NetworkOpt.Digraph Unit n m) (H : GainMultidigraph V E Unit)
  (φ : Fin n ≃ V) (ψ : Fin m ≃ E) (ht : ∀ j, H.tail (ψ j) = φ (D.tail j))
  (hh : ∀ j, H.head (ψ j) = φ (D.head j)) (w : E → ℚ) (s : Fin n)

private def multiplicativeWeights_aux_tablePaths (T : multiplicativeWeights_aux_Table n m) (v : V) :=
  if φ.symm v ∈ T.seen then some ((T.paths (φ.symm v)).map ψ) else none

include ht hh in
private theorem multiplicativeWeights_aux_tableCandidate (T : multiplicativeWeights_aux_Table n m) (hs : s ∈ T.seen)
    (v : V) (p : List E) :
    Candidate H (φ s) (multiplicativeWeights_aux_tablePaths φ ψ T) v p ↔
      ∃ e, multiplicativeWeights_aux_front D T e ∧ v = φ (D.head e) ∧
        p = (T.paths (D.tail e)).map ψ ++ [ψ e] := by
  have unset : ∀ u, multiplicativeWeights_aux_tablePaths φ ψ T (φ u) = none ↔ u ∉ T.seen :=
    fun u ↦ by simp [multiplicativeWeights_aux_tablePaths]
  constructor
  · rintro ⟨hv,⟨rfl,_⟩|⟨a,q,rfl,hq,rfl⟩⟩
    · exact ((unset _).mp hv hs).elim
    obtain ⟨e,rfl⟩ := ψ.surjective a
    rw [hh] at hv ⊢
    rw [ht] at hq
    by_cases h : D.tail e ∈ T.seen
    · have eq : (T.paths (D.tail e)).map ψ = q := by simpa [multiplicativeWeights_aux_tablePaths,h] using hq
      exact ⟨e,⟨h,(unset _).mp hv⟩,rfl,by rw [eq]⟩
    simp [multiplicativeWeights_aux_tablePaths,h] at hq
  rintro ⟨e,⟨a,b⟩,rfl,rfl⟩
  exact ⟨(unset _).mpr b,.inr ⟨ψ e,_,hh e,by simp [ht,multiplicativeWeights_aux_tablePaths,a],rfl⟩⟩

include ht hh in
private theorem multiplicativeWeights_aux_tableSettles (T : multiplicativeWeights_aux_Table n m) (hs : s ∈ T.seen)
    (e : Fin m) (he : multiplicativeWeights_aux_best D (w ∘ ψ) T e) :
    settle H w (φ s) (multiplicativeWeights_aux_tablePaths φ ψ T)
      (multiplicativeWeights_aux_tablePaths φ ψ (multiplicativeWeights_aux_settle D T e)) := by
  refine ⟨_,_,(multiplicativeWeights_aux_tableCandidate D H φ ψ ht hh s T hs _ _).mpr ⟨e,he.1,rfl,rfl⟩,?_,?_⟩
  · intro u q hq
    obtain ⟨j,hj,rfl,rfl⟩ := (multiplicativeWeights_aux_tableCandidate D H φ ψ ht hh s T hs _ _).mp hq
    simpa only [List.map_append,List.map_map,List.sum_append,List.map_singleton,
      List.sum_singleton,multiplicativeWeights_aux_dist,Function.comp_apply] using he.2 j hj
  funext v
  obtain ⟨i,rfl⟩ := φ.surjective v
  by_cases h : i = D.head e <;>
    simp [multiplicativeWeights_aux_tablePaths,multiplicativeWeights_aux_settle,h]

include ht hh in
private theorem multiplicativeWeights_aux_tableDijkstra (hw : 0 ≤ w) :
    DijkstraRun H w (φ s)
      (multiplicativeWeights_aux_tablePaths φ ψ (multiplicativeWeights_aux_search D (w ∘ ψ) s n)) := by
  let c := w ∘ ψ
  have nn : 0 ≤ c := fun j ↦ hw (ψ j)
  let T := multiplicativeWeights_aux_search D c s
  constructor
  · suffices ∀ r, Relation.ReflTransGen (settle H w (φ s)) (fun _ ↦ none)
        (multiplicativeWeights_aux_tablePaths φ ψ (T r)) from this n
    intro r
    induction r with
    | zero =>
      apply Relation.ReflTransGen.single
      refine ⟨φ s,[],⟨rfl,.inl ⟨rfl,rfl⟩⟩,?_,?_⟩
      · rintro _ _ ⟨_,⟨rfl,rfl⟩|⟨_,_,_,h,_⟩⟩
        · exact le_rfl
        cases h
      funext v
      obtain ⟨i,rfl⟩ := φ.surjective v
      simp [T,multiplicativeWeights_aux_search,multiplicativeWeights_aux_tablePaths,Function.update_apply]
    | succ r ih =>
      rw [show T (r+1) = multiplicativeWeights_aux_advance D c (T r)
        from Function.iterate_succ_apply' ..,multiplicativeWeights_aux_advance]
      split
      next h =>
        have hs := (multiplicativeWeights_aux_invariant D c s nn r).1.1
        exact ih.tail (multiplicativeWeights_aux_tableSettles D H φ ψ ht hh w s (T r) hs _ (pick_spec h))
      exact ih
  obtain ⟨valid,all⟩ := multiplicativeWeights_aux_shortest D c s nn
  intro v p hp
  obtain ⟨e,⟨a,b⟩,_⟩ := (multiplicativeWeights_aux_tableCandidate D H φ ψ ht hh s (T n) valid.1 v p).mp hp
  exact b (all _ ((T n).paths (D.tail e) ++ [e])
    ((follows_append _ _).mpr ⟨_,(valid.2 _ a).1,rfl,rfl⟩))

end
end

section

open GroupSFM GroupSFM.Machine Graphic.Grid GroupConstrainedIP

/-! ### Arbitrary legal shortest-path replies -/

section

variable {V E : Type} [Fintype V] [Fintype E] (D : GainMultidigraph V E Unit)
  (w : E → ℚ) (s : V)

private def multiplicativeWeights_aux_seen (p : V → Option (List E)) := univ.filter fun v ↦ p v ≠ none

omit [Fintype E] in
private theorem multiplicativeWeights_aux_bigger {p : V → Option (List E)} {v : V} {l : List E}
    (h : p v = none) :
    (multiplicativeWeights_aux_seen (Function.update p v (some l))).card = (multiplicativeWeights_aux_seen p).card + 1 := by
  have eq : multiplicativeWeights_aux_seen (Function.update p v (some l)) = insert v (multiplicativeWeights_aux_seen p) := by
    ext i
    by_cases e : i = v <;> simp [multiplicativeWeights_aux_seen,e]
  rw [eq,card_insert_of_notMem (by simp [multiplicativeWeights_aux_seen,h])]

private theorem multiplicativeWeights_aux_existsDijkstra : ∃ p, DijkstraRun D w s p := by
  suffices ∀ r (p : V → Option (List E)), Fintype.card V ≤ (multiplicativeWeights_aux_seen p).card + r →
      Relation.ReflTransGen (settle D w s) (fun _ ↦ none) p → ∃ q, DijkstraRun D w s q from
    this (Fintype.card V) _ (Nat.le_add_left _ _) .refl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro p b hp
    by_cases ex : ∃ l v, Candidate D s p v l
    · let L := insert [] (univ.image fun e ↦ (p (D.tail e)).getD [] ++ [e])
      let A := L.filter fun l ↦ ∃ v, Candidate D s p v l
      have mem (l v) (h : Candidate D s p v l) : l ∈ A := by
        refine mem_filter.mpr ⟨?_,v,h⟩
        rcases h.2 with ⟨_,rfl⟩|⟨e,q,_,eq,rfl⟩
        · exact mem_insert_self ..
        exact mem_insert_of_mem (mem_image.mpr ⟨e,mem_univ _,by simp [eq]⟩)
      obtain ⟨l,v,h⟩ := ex
      obtain ⟨q,hq,hmin⟩ := exists_min_image A (fun q ↦ (q.map w).sum) ⟨_,mem l v h⟩
      obtain ⟨u,hu⟩ := (mem_filter.mp hq).2
      let f := Function.update p u (some q)
      have eq : (multiplicativeWeights_aux_seen f).card = (multiplicativeWeights_aux_seen p).card + 1 := multiplicativeWeights_aux_bigger hu.1
      have le := card_le_univ (multiplicativeWeights_aux_seen f)
      exact ih (r-1) (by omega) f (by omega)
        (hp.tail ⟨u,q,hu,fun i t ht ↦ hmin _ (mem _ _ ht),rfl⟩)
    exact ⟨p,hp,fun v l h ↦ ex ⟨l,v,h⟩⟩

private def multiplicativeWeights_aux_settled (p : V → Option (List E)) :=
  ∀ v l, p v = some l → Follows D s l v ∧
    (∀ q, Follows D s q v → (l.map w).sum ≤ (q.map w).sum) ∧
    l.length ≤ (multiplicativeWeights_aux_seen p).card

omit [Fintype E] in
private theorem multiplicativeWeights_aux_frontier (hw : 0 ≤ w) {p : V → Option (List E)}
    (hp : multiplicativeWeights_aux_settled D w s p) {v : V} {l : List E}
    (h : Follows D s l v) (hv : p v = none) :
    ∃ u q, Candidate D s p u q ∧ (q.map w).sum ≤ (l.map w).sum := by
  induction l using List.reverseRecOn generalizing v with
  | nil => exact ⟨v,[],⟨hv,.inl ⟨(show s = v from h).symm,rfl⟩⟩,le_rfl⟩
  | append_singleton l e ih =>
    obtain ⟨x,hx,hf⟩ := (follows_append l [e]).mp h
    obtain ⟨rfl,rfl⟩ : D.tail e = x ∧ D.head e = v := hf
    cases he : p (D.tail e) with
    | none =>
      obtain ⟨u,q,hq,le⟩ := ih hx he
      refine ⟨u,q,hq,le.trans ?_⟩
      simpa using le_add_of_nonneg_right (a := (l.map w).sum) (hw e)
    | some t =>
      refine ⟨_,t ++ [e],⟨hv,.inr ⟨e,t,rfl,he,rfl⟩⟩,?_⟩
      simpa using add_le_add ((hp _ _ he).2.1 _ hx) (le_refl (w e))

omit [Fintype E] in
/-- Korte and Vygen, Theorem 7.3. At each settlement the first unsettled vertex
on a competing path bounds the new distance, independently of ties. -/
private theorem multiplicativeWeights_aux_dijkstra (hw : 0 ≤ w) {p : V → Option (List E)}
    (run : DijkstraRun D w s p) :
    multiplicativeWeights_aux_settled D w s p ∧ ∀ v l, Follows D s l v → ∃ q, p v = some q := by
  have ok : multiplicativeWeights_aux_settled D w s p := by
    have tr := run.1
    clear run
    induction tr with
    | refl => intro _ _ h; cases h
    | @tail p q _ step ih =>
      obtain ⟨v,t,c,least,rfl⟩ := step
      intro u l h
      rw [multiplicativeWeights_aux_bigger c.1]
      by_cases e : u = v
      · subst u
        simp only [Function.update_self,Option.some.injEq] at h
        subst l
        refine ⟨?_,fun q hq ↦ ?_,?_⟩
        · rcases c.2 with ⟨rfl,rfl⟩|⟨e,r,rfl,he,rfl⟩
          · rfl
          exact (follows_append _ _).mpr ⟨_,(ih _ _ he).1,rfl,rfl⟩
        · obtain ⟨x,r,hr,le⟩ := multiplicativeWeights_aux_frontier D w s hw ih hq c.1
          exact (least _ _ hr).trans le
        rcases c.2 with ⟨_,rfl⟩|⟨e,r,_,he,rfl⟩
        · simp
        simpa using (ih _ _ he).2.2
      rw [Function.update_of_ne e] at h
      have a := ih _ _ h
      exact ⟨a.1,a.2.1,Nat.le_succ_of_le a.2.2⟩
  refine ⟨ok,fun v l hl ↦ ?_⟩
  cases h : p v with
  | some t => exact ⟨t,rfl⟩
  | none =>
    obtain ⟨u,q,hq,_⟩ := multiplicativeWeights_aux_frontier D w s hw ok hl h
    exact (run.2 u q hq).elim

end
end

section

open GroupSFM GroupSFM.Machine Graphic.Grid GroupConstrainedIP

attribute [local instance] multiplicativeWeights_aux_Input.add

local notation "MI" => multiplicativeWeights_aux_Input

private def multiplicativeWeights_aux_binary (i : MI) := i.n + i.m + i.k + i.P.size

private theorem multiplicativeWeights_aux_binaryLe (i : MI) : multiplicativeWeights_aux_binary i ≤ multiplicativeWeights_aux_size i :=
  Nat.add_le_add_left (Nat.size_le_self _) _

private def multiplicativeWeights_aux_data (i : MI) :=
  Value.pair (.rat i.P) (.pair (.pricedGraph i.group i.graph) (.fractions i.a))

private def multiplicativeWeights_aux_limit (i : MI) := 4*i.P*i.n

private abbrev multiplicativeWeights_aux_cycles (i : MI) := List (SimpleCycle i.graph.D)

private def multiplicativeWeights_aux_log (i : MI) (L : multiplicativeWeights_aux_cycles i) : multiplicativeWeights_aux_History i.m :=
  ⟨L.length,fun j ↦ (L.get j).arcs⟩

private def multiplicativeWeights_aux_price (i : MI) (L : multiplicativeWeights_aux_cycles i) :=
  multiplicativeWeights_aux_y i.graph.D (4*i.P) (multiplicativeWeights_aux_log i L)

private def multiplicativeWeights_aux_costs (i : MI) (L : multiplicativeWeights_aux_cycles i) :=
  multiplicativeWeights_aux_len i.graph.D i.graph.price.val (i.a.val 0) (4*i.P) (multiplicativeWeights_aux_log i L)

private def multiplicativeWeights_aux_carry (i : MI) (L : multiplicativeWeights_aux_cycles i) :=
  Value.pair (multiplicativeWeights_aux_data i) (multiplicativeWeights_aux_store (multiplicativeWeights_aux_log i L))

private def multiplicativeWeights_aux_command (i : MI) (L : multiplicativeWeights_aux_cycles i) :=
  if i.n = 0 then improvementStep_aux_return (.pair (.bit true) (.rats (0 : Fin i.n → ℚ)))
  else if L.length = multiplicativeWeights_aux_limit i then improvementStep_aux_return (.pair (.bit false) (multiplicativeWeights_aux_store (multiplicativeWeights_aux_log i L)))
  else improvementStep_aux_ask (multiplicativeWeights_aux_carry i L) (.rats (multiplicativeWeights_aux_price i L))

private theorem multiplicativeWeights_aux_log_cons (i : MI) (C : SimpleCycle i.graph.D) (L : multiplicativeWeights_aux_cycles i) :
    multiplicativeWeights_aux_log i (C::L) = multiplicativeWeights_aux_push (multiplicativeWeights_aux_log i L) C.arcs := by
  unfold multiplicativeWeights_aux_log multiplicativeWeights_aux_push
  congr 1
  funext j
  induction j using Fin.cases <;> simp

private theorem multiplicativeWeights_aux_roundPrice (i : MI) (L : multiplicativeWeights_aux_cycles i) :
    multiplicativeWeights_aux_price i L = roundLengths i.P L := by
  have count (v : Fin i.n) : multiplicativeWeights_aux_occ i.graph.D (multiplicativeWeights_aux_log i L) v =
      L.countP (fun C ↦ decide (v ∈ C.verts)) := by
    have b {r} (p : Fin r → Prop) [DecidablePred p] :
        (univ.filter p).card = ∑ j, if p j then 1 else 0 := by simp
    unfold multiplicativeWeights_aux_occ
    rw [b]
    induction L with
    | nil => simp [multiplicativeWeights_aux_log]
    | cons C L ih =>
      rw [multiplicativeWeights_aux_log_cons]
      change (∑ a : Fin ((multiplicativeWeights_aux_log i L).1+1), if v ∈ ((multiplicativeWeights_aux_push (multiplicativeWeights_aux_log i L) C.arcs).2 a).map i.graph.D.tail then 1 else 0) = _
      rw [Fin.sum_univ_succ]
      simp only [multiplicativeWeights_aux_push,Fin.cons_zero,Fin.cons_succ,ih,
        List.countP_cons,decide_eq_true_eq,SimpleCycle.verts,List.mem_toFinset,add_comm]
  funext v
  simp only [multiplicativeWeights_aux_price,multiplicativeWeights_aux_y,multiplicativeWeights_aux_total,multiplicativeWeights_aux_u,count,roundLengths,Nat.cast_mul,Nat.cast_ofNat]

private theorem multiplicativeWeights_aux_nonneg (i : MI) (L : multiplicativeWeights_aux_cycles i) : 0 ≤ multiplicativeWeights_aux_costs i L :=
  fun e ↦ add_nonneg (div_nonneg (i.cost e) i.pos.le) ((multiplicativeWeights_aux_budget i.graph.D (4*i.P) (multiplicativeWeights_aux_log i L)).1 _)

private def multiplicativeWeights_aux_inv (i : MI) (L : multiplicativeWeights_aux_cycles i) :=
  (∀ c ∈ L, c.gain ≠ 0 ∧ (c.arcs.map i.graph.price.val).sum < i.a.val 0) ∧
    multiplicativeWeights_aux_total i.graph.D (multiplicativeWeights_aux_log i L) ≤ i.n * (1+1/((4*i.P : ℕ):ℚ))^L.length

/-- The potential bounds the incidence count even at intermediate rounds. Each
stored cycle contributes at least one incidence, so the entire history is short. -/
private theorem multiplicativeWeights_aux_historyBound (i : MI) (L : multiplicativeWeights_aux_cycles i)
    (lt : L.length < multiplicativeWeights_aux_limit i) (inv : multiplicativeWeights_aux_inv i L) : L.length ≤ i.n * (3*i.n) := by
  have lim : multiplicativeWeights_aux_total i.graph.D (multiplicativeWeights_aux_log i L) < 2^(3*i.n) := by
    refine inv.2.trans_lt (lt_of_le_of_lt ?_ (multiplicativeWeights_aux_exp (4*i.P) i.n (Nat.mul_pos (by decide) i.big)))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) lt.le) (by positivity)
  have bound (v : Fin i.n) : multiplicativeWeights_aux_occ i.graph.D (multiplicativeWeights_aux_log i L) v < 3*i.n := by
    have le : multiplicativeWeights_aux_u i.graph.D (multiplicativeWeights_aux_log i L) v ≤ multiplicativeWeights_aux_total i.graph.D (multiplicativeWeights_aux_log i L) :=
      single_le_sum (f := multiplicativeWeights_aux_u i.graph.D (multiplicativeWeights_aux_log i L)) (fun _ _ ↦ (multiplicativeWeights_aux_pos _ _ _).le) (mem_univ v)
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp (le.trans_lt lim)
  let hit := fun (j : Fin L.length) (v : Fin i.n) ↦
    if v ∈ (L.get j).arcs.map i.graph.D.tail then (1 : ℕ) else 0
  calc
    L.length = ∑ _ : Fin L.length, (1 : ℕ) := by simp
    _ ≤ ∑ j, ∑ v, hit j v := by
      refine sum_le_sum fun j _ ↦ ?_
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (L.get j).nonempty
      have hv := List.mem_map_of_mem (f := i.graph.D.tail) ha
      exact le_trans (by unfold hit; rw [ite_eq_left hv] : 1 ≤ hit j (i.graph.D.tail a))
        (single_le_sum (f := hit j) (fun _ _ ↦ Nat.zero_le _) (mem_univ _))
    _ = ∑ v, multiplicativeWeights_aux_occ i.graph.D (multiplicativeWeights_aux_log i L) v := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      simp [hit,multiplicativeWeights_aux_occ,multiplicativeWeights_aux_log]
      congr 1
    _ ≤ ∑ _v : Fin i.n, 3*i.n := sum_le_sum fun v _ ↦ (bound v).le
    _ = _ := by simp

private structure multiplicativeWeights_aux_Resume where
  i : MI
  L : multiplicativeWeights_aux_cycles i
  le : L.length < multiplicativeWeights_aux_limit i
  inv : multiplicativeWeights_aux_inv i L
  paths : Fin i.n → Fin i.n × i.G → Option (List (Fin i.m × i.G))
  run : ∀ v, DijkstraRun (cover i.graph.D) (fun e ↦ multiplicativeWeights_aux_costs i L e.1) (v,0) (paths v)

local notation "MR" => multiplicativeWeights_aux_Resume

private def multiplicativeWeights_aux_cell (j : MR) (v : Fin j.i.n) (k : Fin j.i.k) :=
  j.paths v (v,j.i.group k)

private def multiplicativeWeights_aux_row (j : MR) (v : Fin j.i.n) (k : Fin j.i.k) : Value :=
  match multiplicativeWeights_aux_cell j v k with
  | none => .pair (.bit false) (.bit false)
  | some p => .pair (.bit true) (.ofList (fun e ↦ .idx e.1.val) p)

private def multiplicativeWeights_aux_reply (j : MR) := Value.vec j.i.n fun v ↦ .vec j.i.k (multiplicativeWeights_aux_row j v)

private def multiplicativeWeights_aux_path (j : MR) (v : Fin j.i.n) (k : Fin j.i.k) :=
  ((multiplicativeWeights_aux_cell j v k).getD []).map Prod.fst

private def multiplicativeWeights_aux_short (j : MR) (t : Fin (j.i.n*j.i.k)) :=
  let v := Graphic.Grid.row t
  let k := Graphic.Grid.col t
  j.i.group k ≠ 0 ∧ (multiplicativeWeights_aux_cell j v k).isSome = true ∧
    ((multiplicativeWeights_aux_path j v k).map (multiplicativeWeights_aux_costs j.i j.L)).sum < 1

private def multiplicativeWeights_aux_goodPath (j : MR) (t : Fin (j.i.n*j.i.k)) :=
  multiplicativeWeights_aux_path j (Graphic.Grid.row t) (Graphic.Grid.col t)

set_option maxHeartbeats 800000 in
private theorem multiplicativeWeights_aux_get (j : MR) (t) (h : multiplicativeWeights_aux_short j t) :
    let l := multiplicativeWeights_aux_goodPath j t
    shortWalk (n := j.i.n) j.i.group (multiplicativeWeights_aux_costs j.i j.L) (multiplicativeWeights_aux_reply j) l ∧
      ∃ C : SimpleCycle j.i.graph.D, C.arcs = RationalWalks.extract j.i.graph.D ⊥ l ∧
        C.gain ≠ 0 ∧ C.arcs.Sublist l ∧ (C.arcs.map (multiplicativeWeights_aux_costs j.i j.L)).sum < 1 := by
  let _ := Fintype.ofEquiv _ j.i.group
  let v := Graphic.Grid.row t
  let k := Graphic.Grid.col t
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h.2.1
  have eq : multiplicativeWeights_aux_goodPath j t = p.map Prod.fst := by
    simp [multiplicativeWeights_aux_goodPath,multiplicativeWeights_aux_path,hp]
  dsimp only
  rw [eq]
  have len : ((p.map Prod.fst).map (multiplicativeWeights_aux_costs j.i j.L)).sum < 1 := eq ▸
    (show ((multiplicativeWeights_aux_goodPath j t).map (multiplicativeWeights_aux_costs j.i j.L)).sum < 1 from h.2.2)
  refine ⟨⟨multiplicativeWeights_aux_row j,v,k,rfl,h.1,?_,len⟩,?_⟩
  · unfold multiplicativeWeights_aux_row
    rw [hp]
    exact congrArg (Value.pair (.bit true)) (Value.list_map (fun e : Fin j.i.m ↦ .idx e.val) Prod.fst p).symm
  have best := multiplicativeWeights_aux_dijkstra (cover j.i.graph.D) (fun e ↦ multiplicativeWeights_aux_costs j.i j.L e.1) _ (fun e ↦ multiplicativeWeights_aux_nonneg j.i j.L e.1) (j.run v)
  have fl := (best.1 _ _ hp).1
  obtain ⟨f,g⟩ := certifiedCheapSurvivingSubgraphs_aux_proj fl
  have ne : ((p.map Prod.fst).map j.i.graph.D.gain).sum ≠ 0 := by
    intro hz
    apply h.1
    simpa only [hz,add_zero] using g
  obtain ⟨C,eq,hg,sub⟩ := RationalWalks.extract_correct
    (show RationalWalks.Outside j.i.graph.D ⊥ (p.map Prod.fst) from ⟨⟨v,f⟩,ne⟩)
  exact ⟨C,eq,hg,sub,(testForFixedSubgroup_aux_QuotientTest.testForFixedSubgroup_aux_subcost
    (multiplicativeWeights_aux_nonneg j.i j.L) sub).trans_lt len⟩

private theorem multiplicativeWeights_aux_noShort (j : MR) (no : ¬ ∃ t, multiplicativeWeights_aux_short j t) :
    ¬ ∃ p, shortWalk (n := j.i.n) j.i.group (multiplicativeWeights_aux_costs j.i j.L) (multiplicativeWeights_aux_reply j) p := by
  rintro ⟨p,rows,v,k,eq,ne,hp,lt⟩
  have a := congrFun (eq_of_heq (Value.vec.inj eq).2) v
  have b := congrFun (eq_of_heq (Value.vec.inj a).2) k
  change multiplicativeWeights_aux_row j v k = _ at b
  have f := b.trans hp
  apply no
  refine ⟨pack v k,?_⟩
  simp only [multiplicativeWeights_aux_short,row_pack,col_pack,multiplicativeWeights_aux_path]
  unfold multiplicativeWeights_aux_row at f
  cases h : multiplicativeWeights_aux_cell j v k with
  | none => simp [h] at f
  | some q =>
    rw [h] at f
    have g : Value.pathIds (q.map Prod.fst) = .pathIds p :=
      (Value.list_map _ Prod.fst q).trans (Value.pair.inj f).2
    have e : q.map Prod.fst = p := by
      apply List.ext_get (Value.vec.inj g).1
      intro a ha hb
      have he := congrArg (fun x ↦ Prim.eval .get (.pair x (.idx a))) g
      simp [Value.pathIds,Value.list,Prim.eval,hb] at he
      exact Fin.ext (by simpa using he.choose_spec)
    exact ⟨ne,rfl,by simpa [e] using lt⟩

set_option maxHeartbeats 800000 in
private theorem multiplicativeWeights_aux_charges (j : MR) (no : ¬ ∃ t, multiplicativeWeights_aux_short j t) :
    Charges j.i.graph.D j.i.graph.price.val (j.i.a.val 0) (4*j.i.P) (multiplicativeWeights_aux_price j.i j.L) := by
  let _ := Fintype.ofEquiv _ j.i.group
  refine ⟨multiplicativeWeights_aux_budget j.i.graph.D (4*j.i.P) (multiplicativeWeights_aux_log j.i j.L),fun C hc ↦ ?_⟩
  obtain ⟨l,fl,pl⟩ := certifiedCheapSurvivingSubgraphs_aux_lift
    (show Follows j.i.graph.D C.start C.arcs C.start from C.closed ▸ C.follows) 0
  rw [zero_add] at fl
  have best := multiplicativeWeights_aux_dijkstra (cover j.i.graph.D) (fun e ↦ multiplicativeWeights_aux_costs j.i j.L e.1) _ (fun e ↦ multiplicativeWeights_aux_nonneg j.i j.L e.1) (j.run C.start)
  obtain ⟨p,hp⟩ := best.2 _ _ fl
  have le := (best.1 _ _ hp).2.1 _ fl
  let k := j.i.group.symm C.gain
  have ek : j.i.group k = C.gain := j.i.group.apply_symm_apply _
  have f : multiplicativeWeights_aux_cell j C.start k = some p := by unfold multiplicativeWeights_aux_cell; rw [ek]; exact hp
  by_contra! lt
  apply no
  refine ⟨pack C.start k,?_⟩
  simp only [multiplicativeWeights_aux_short,row_pack,col_pack,multiplicativeWeights_aux_path,f,Option.isSome_some,Option.getD_some,true_and]
  refine ⟨by rw [ek]; exact hc,?_⟩
  rw [List.map_map]
  refine le.trans_lt ?_
  change (l.map (multiplicativeWeights_aux_costs j.i j.L ∘ Prod.fst)).sum < 1
  rw [← List.map_map,pl]
  exact lt

private def multiplicativeWeights_aux_chosen (j : MR) (h : ∃ t, multiplicativeWeights_aux_short j t) :=
  (multiplicativeWeights_aux_get j (pick h) (pick_spec h)).2.choose

private def multiplicativeWeights_aux_after (j : MR) :=
  if h : ∃ t, multiplicativeWeights_aux_short j t then multiplicativeWeights_aux_command j.i (multiplicativeWeights_aux_chosen j h :: j.L)
  else improvementStep_aux_return (.pair (.bit true) (.rats (multiplicativeWeights_aux_price j.i j.L)))

private theorem multiplicativeWeights_aux_commandCode {Ω : Type*} {E : Env Ω} {i : Ω → MI}
    {L : ∀ u, multiplicativeWeights_aux_cycles (i u)}
    (ha : SP E (fun u ↦ multiplicativeWeights_aux_data (i u)))
    (hs : SP E (fun u ↦ multiplicativeWeights_aux_store (multiplicativeWeights_aux_log (i u) (L u)))) :
    SP E (fun u ↦ multiplicativeWeights_aux_command (i u) (L u)) := by
  have hn := ha.snd.fst.fst
  have hb : SP E (fun u ↦ .rat ((4*(i u).P : ℕ) : ℚ)) :=
    ((Run.const E 4).castQ.mulQ ha.fst).congr fun u ↦ by simp
  have y := multiplicativeWeights_aux_yReg hn ha.snd.fst.snd.fst.fst hs hb
  have full : SP E (fun u ↦ .bit (decide ((L u).length = multiplicativeWeights_aux_limit (i u)))) :=
    (hs.len.castQ.eqQ (hb.mulQ hn.castQ)).iff fun u ↦ by
      change (((L u).length : ℚ) = ((4*(i u).P : ℕ) : ℚ) * (i u).n) ↔ _
      rw [← Nat.cast_mul,Nat.cast_inj]
      rfl
  have zero : SP E (fun u ↦ .rats (0 : Fin (i u).n → ℚ)) :=
    hn.vector fun F _ _ ↦ Run.zeroQ F
  have seed := (Run.one E).both (Run.oneQ E)
  have save := (Run.zero E).both (seed.both (ha.both hs))
  exact (hn.eq (Run.zero E)).ite ((Run.yes E).both ((Run.yes E).both zero))
    (full.ite ((Run.yes E).both ((Run.no E).both hs))
      ((Run.no E).both (save.both y)))

private theorem multiplicativeWeights_aux_initialCode {E : Env MI} (ha : SP E multiplicativeWeights_aux_data) :
    SP E (fun i ↦ multiplicativeWeights_aux_command i []) := by
  refine multiplicativeWeights_aux_commandCode ha ?_
  exact (Run.nil E fun i (p : List (Fin i.m)) ↦ .pathIds p).congr fun _ ↦
    congrArg (Value.vec 0) (funext fun j ↦ Fin.elim0 j)

section

variable {Ω : Type*} {E : Env Ω} {j : Ω → MR}
  (h : SP E (fun u ↦ multiplicativeWeights_aux_reply (j u)))
  (g : SP E (fun u ↦ .group (j u).i.group))
  (t : ∀ u, Fin ((j u).i.n * (j u).i.k)) (ht : SP E (fun u ↦ .idx (t u).val))

include h g ht in
private theorem multiplicativeWeights_aux_read :
    SP E (fun u ↦ .bit (decide ((multiplicativeWeights_aux_cell (j u) (Graphic.Grid.row (t u)) (Graphic.Grid.col (t u))).isSome = true))) ∧
    SP E (fun u ↦ .pathIds (multiplicativeWeights_aux_goodPath (j u) (t u))) := by
  have a := h.len.gridRow g.snd.len ht
  have b : SP E (fun u ↦ .idx (Graphic.Grid.col (t u)).val) := g.snd.len.unpackVertex h.len ht
  let p u := multiplicativeWeights_aux_cell (j u) (Graphic.Grid.row (t u)) (Graphic.Grid.col (t u))
  have row : SP E (fun u ↦ .pair (.bit (p u).isSome)
      (if (p u).isSome then .pathIds (multiplicativeWeights_aux_goodPath (j u) (t u)) else .bit false)) := by
    refine ((h.get a).get b).congr fun u ↦ ?_
    unfold multiplicativeWeights_aux_row multiplicativeWeights_aux_goodPath multiplicativeWeights_aux_path p
    cases multiplicativeWeights_aux_cell (j u) (Graphic.Grid.row (t u)) (Graphic.Grid.col (t u)) with
    | none => rfl
    | some l =>
      exact congrArg (Value.pair (.bit true))
        (Value.list_map (fun e : Fin (j u).i.m ↦ .idx e.val) Prod.fst l).symm
  refine ⟨row.fst.holds,row.fst.holds.branchOn ?_ ?_⟩
  · exact fun _ l ↦ (row.snd.pull l).congr fun u ↦ ite_eq_left u.property
  intro F l
  refine (Run.nil F fun u (e : Fin (j u.val).i.m) ↦ .idx e.val).congr fun u ↦ ?_
  have eq : p u.val = none := Option.not_isSome_iff_eq_none.mp u.property
  change _ = Value.pathIds ((p u.val).getD [] |>.map Prod.fst)
  rw [eq]
  rfl

include h g ht in
private theorem multiplicativeWeights_aux_shortCode (w : SP E (fun u ↦ .rats (multiplicativeWeights_aux_costs (j u).i (j u).L))) :
    SP E (fun u ↦ .bit (decide (multiplicativeWeights_aux_short (j u) (t u)))) := by
  obtain ⟨live,path⟩ := multiplicativeWeights_aux_read h g t ht
  have b : SP E (fun u ↦ .idx (Graphic.Grid.col (t u)).val) := g.snd.len.unpackVertex h.len ht
  have r := (b.eqFin g.fst).neg.conj (live.conj ((path.pathSum w).ltQ (Run.oneQ E)))
  exact r.iff fun u ↦ by simp [multiplicativeWeights_aux_short,multiplicativeWeights_aux_goodPath,Equiv.eq_symm_apply,Graphic.Grid.col]

end

private theorem multiplicativeWeights_aux_resumeCode {E : Env MR}
    (hs : SP E (fun j ↦ multiplicativeWeights_aux_carry j.i j.L)) (h : SP E multiplicativeWeights_aux_reply) : SP E multiplicativeWeights_aux_after := by
  have x := hs.fst
  have graph := x.snd.fst
  have group := testForFixedSubgroup_aux_Test.testForFixedSubgroup_aux_table graph.snd.snd.snd.fst
  have a := x.snd.snd.fractionValues.entry (j := fun _ ↦ (0 : Fin 1)) (Run.zero E)
  have hb : SP E (fun j ↦ .rat ((4*j.i.P : ℕ) : ℚ)) :=
    ((Run.const E 4).castQ.mulQ x.fst).congr fun j ↦ by simp
  have y := multiplicativeWeights_aux_yReg graph.fst graph.snd.fst.fst hs.snd hb
  have price := graph.snd.snd.fst.fractionValues
  have w : SP E (fun j ↦ .rats (multiplicativeWeights_aux_costs j.i j.L)) := by
    refine price.len.vector fun _ l e ↦ ?_
    exact (((price.pull l).entry e).divQ (a.pull l) (fun j ↦ j.1.i.pos.ne')).addQ
      ((y.pull l).entry ((graph.snd.fst.snd.pull l).get e))
  have count := graph.fst.mul group.snd.len
  have test := count.any (R := multiplicativeWeights_aux_short) fun _ l t ↦
    multiplicativeWeights_aux_shortCode (h.pull l) (group.pull l) _ t (w.pull l)
  refine test.branchOn ?_ ?_
  · intro F r
    let k := fun j : {j // ∃ t, multiplicativeWeights_aux_short j t} ↦ pick j.property
    have hk : SP F (fun j ↦ .idx (k j).val) :=
      (count.pull r).selectIndex (R := fun j ↦ multiplicativeWeights_aux_short j.val) (fun j ↦ j.property)
        fun _ l t ↦ multiplicativeWeights_aux_shortCode (h.pull (l.trans r)) (group.pull (l.trans r)) _ t
          (w.pull (l.trans r))
    have p := (multiplicativeWeights_aux_read (h.pull r) (group.pull r) k hk).2
    have mask : SP E (fun j ↦ .mask (Toll.mask j.i.group ⊥)) := by
      refine group.snd.len.mask fun _ l a ↦ (a.eqFin (group.fst.pull l)).iff fun i ↦ ?_
      simp [Toll.mask,Equiv.eq_symm_apply]
    have cycle := Run.testForFixedSubgroup_aux_pathExtract (group.pull r) (mask.pull r)
      (graph.snd.fst.fst.pull r) (graph.snd.snd.snd.snd.pull r) p
    let L := fun j : {j // ∃ t, multiplicativeWeights_aux_short j t} ↦ multiplicativeWeights_aux_chosen j.val j.property :: j.val.L
    have step : SP F (fun j ↦ multiplicativeWeights_aux_store (multiplicativeWeights_aux_log j.val.i (L j))) := by
      refine (multiplicativeWeights_aux_pushCode (hs.snd.pull r) cycle).congr fun j ↦ ?_
      unfold L
      rw [multiplicativeWeights_aux_log_cons]
      exact congrArg (fun l ↦ multiplicativeWeights_aux_store (multiplicativeWeights_aux_push (multiplicativeWeights_aux_log j.val.i j.val.L) l))
        (multiplicativeWeights_aux_get _ _ (pick_spec j.property)).2.choose_spec.1.symm
    exact (multiplicativeWeights_aux_commandCode (L := L) (x.pull r) step).congr fun j ↦ by
      rw [multiplicativeWeights_aux_after,dite_eq_left j.property]
  intro F r
  exact ((Run.yes F).both ((Run.yes F).both (y.pull r))).congr fun j ↦ by
    rw [multiplicativeWeights_aux_after,dite_eq_right j.property]; rfl

private theorem multiplicativeWeights_aux_limitTime : Time multiplicativeWeights_aux_size multiplicativeWeights_aux_limit := by
  have n : Time multiplicativeWeights_aux_size multiplicativeWeights_aux_Input.n := Small.base.mono fun i ↦ by unfold multiplicativeWeights_aux_size; omega
  have p : Time multiplicativeWeights_aux_size multiplicativeWeights_aux_Input.P := Small.base.mono fun i ↦ by unfold multiplicativeWeights_aux_size; omega
  exact ((Small.const 4).mul p).mul n

private theorem multiplicativeWeights_aux_replyWidth (j : MR) : (multiplicativeWeights_aux_reply j).width = 0 := by
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ ↦ Finset.sup_le fun k _ ↦ ?_)
  unfold multiplicativeWeights_aux_row
  split
  · exact le_rfl
  exact max_le le_rfl (Finset.sup_le fun _ _ ↦ le_rfl)

private theorem multiplicativeWeights_aux_pathLength (j : MR) (v : Fin j.i.n) (k : Fin j.i.k)
    (p) (h : multiplicativeWeights_aux_cell j v k = some p) : p.length ≤ j.i.n*j.i.k := by
  let _ := Fintype.ofEquiv _ j.i.group
  have best := multiplicativeWeights_aux_dijkstra (cover j.i.graph.D) (fun e ↦ multiplicativeWeights_aux_costs j.i j.L e.1) _
    (fun e ↦ multiplicativeWeights_aux_nonneg j.i j.L e.1) (j.run v)
  have b := (best.1 _ _ h).2.2.trans (card_le_univ _)
  simpa only [Fintype.card_prod,Fintype.card_fin,← Fintype.card_congr j.i.group] using b

private def multiplicativeWeights_aux_packed (i : MI) := start (multiplicativeWeights_aux_data i)

private def multiplicativeWeights_aux_budgetFor (i : MI) (b : ℕ) := (multiplicativeWeights_aux_src i).width ≤ b

private theorem multiplicativeWeights_aux_packedFits :
    Seed.Integral.Fits multiplicativeWeights_aux_binary multiplicativeWeights_aux_budgetFor multiplicativeWeights_aux_packed := by
  have hn : Time multiplicativeWeights_aux_binary multiplicativeWeights_aux_Input.n := Small.base.mono fun i ↦ by unfold multiplicativeWeights_aux_binary; omega
  have hm : Time multiplicativeWeights_aux_binary multiplicativeWeights_aux_Input.m := Small.base.mono fun i ↦ by unfold multiplicativeWeights_aux_binary; omega
  have hk : Time multiplicativeWeights_aux_binary multiplicativeWeights_aux_Input.k := Small.base.mono fun i ↦ by unfold multiplicativeWeights_aux_binary; omega
  refine ⟨WordCost.pair (.const 4) (WordCost.pair (.const 1) (WordCost.pair
    (roundingCycles_aux_Bounds.roundingCycles_aux_graph hn hm hk)
    (WordCost.fractions (.const 1)))),?_⟩
  have old : Small multiplicativeWeights_aux_binary multiplicativeWeights_aux_budgetFor (fun i ↦ (multiplicativeWeights_aux_src i).width) :=
    Small.budget fun _ _ h ↦ h
  refine (old.max ((Small.base.add (.const 2)).of_time)).mono fun i ↦ ?_
  simp only [multiplicativeWeights_aux_packed,multiplicativeWeights_aux_data,multiplicativeWeights_aux_src,start,Value.width,RationalTape.ratSize,
    Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast,multiplicativeWeights_aux_binary]
  have : (1 : ℕ).size = 1 := by decide
  omega

private theorem multiplicativeWeights_aux_resumeFits :
    Seed.Integral.Fits (fun j : MR ↦ multiplicativeWeights_aux_binary j.i) (fun j b ↦ (multiplicativeWeights_aux_src j.i).width ≤ b)
      (fun j ↦ .pair (improvementStep_aux_saved (multiplicativeWeights_aux_carry j.i j.L)) (multiplicativeWeights_aux_reply j)) := by
  let N := fun j : MR ↦ multiplicativeWeights_aux_binary j.i
  have hn : Time N (fun j ↦ j.i.n) := Small.base.mono fun j ↦ by unfold N multiplicativeWeights_aux_binary; omega
  have hm : Time N (fun j ↦ j.i.m) := Small.base.mono fun j ↦ by unfold N multiplicativeWeights_aux_binary; omega
  have hk : Time N (fun j ↦ j.i.k) := Small.base.mono fun j ↦ by unfold N multiplicativeWeights_aux_binary; omega
  have hl : Time N (fun j ↦ j.L.length) :=
    (hn.mul ((Small.const 3).mul hn)).mono fun j ↦ multiplicativeWeights_aux_historyBound j.i j.L j.le j.inv
  have log : Time N (fun j ↦ (multiplicativeWeights_aux_store (multiplicativeWeights_aux_log j.i j.L)).words) := by
    refine WordCost.vec hl (((((hn.mul hm).add hn).add (.const 1)).pull Sigma.fst).mono fun t ↦ ?_)
    have b : (t.1.L.get t.2).arcs.length ≤ t.1.i.n := by
      simpa using (t.1.L.get t.2).nodupVerts.length_le_card
    refine (Value.list_words (w := t.1.i.m) (fun e _ ↦ e.isLt)).trans ?_
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ b) b) _
  have rep : Time N (fun j ↦ (multiplicativeWeights_aux_reply j).words) := by
    have d := hn.mul hk
    have b := (((d.mul hm).add d).add (.const 1)).add (.const 1)
    refine WordCost.vec hn (WordCost.vec (hk.pull Sigma.fst)
      ((((b.add (.const 1)).pull Sigma.fst).pull Sigma.fst).mono fun t ↦ ?_))
    unfold multiplicativeWeights_aux_row
    split
    · simp [Value.words]
    next p h =>
      have le := multiplicativeWeights_aux_pathLength _ _ _ p h
      rw [Value.words,Value.words,add_comm 1]
      refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
      refine (Value.list_words (xs := p) (enc := fun e : Fin t.1.1.i.m × t.1.1.i.G ↦ .idx e.1.val) (w := t.1.1.i.m) (fun e _ ↦ e.1.isLt)).trans ?_
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ le) le) _
  have data : Time N (fun j ↦ (multiplicativeWeights_aux_data j.i).words) :=
    (multiplicativeWeights_aux_packedFits.1.pull multiplicativeWeights_aux_Resume.i).mono fun j ↦ by
      change (multiplicativeWeights_aux_data j.i).words ≤ (start (multiplicativeWeights_aux_data j.i)).words
      rw [start,Value.words]; omega
  refine ⟨WordCost.pair (WordCost.pair (.const 1)
    (WordCost.pair (.const 4) (WordCost.pair data log))) rep, (multiplicativeWeights_aux_packedFits.2.pull multiplicativeWeights_aux_Resume.i).mono ?_⟩
  intro j
  have z : (multiplicativeWeights_aux_store (multiplicativeWeights_aux_log j.i j.L)).width ≤ 0 :=
    Finset.sup_le fun _ _ ↦ Value.list_width fun _ _ ↦ le_rfl
  simp only [improvementStep_aux_saved,multiplicativeWeights_aux_carry,multiplicativeWeights_aux_packed,start,Value.width,multiplicativeWeights_aux_replyWidth]
  omega

private theorem multiplicativeWeights_aux_extend (j : MR) (inv : multiplicativeWeights_aux_inv j.i j.L) (h : ∃ t, multiplicativeWeights_aux_short j t) :
    multiplicativeWeights_aux_inv j.i (multiplicativeWeights_aux_chosen j h :: j.L) := by
  have b : 0 < 4*j.i.P := Nat.mul_pos (by decide) j.i.big
  obtain ⟨_,hg,_,short⟩ := (multiplicativeWeights_aux_get j _ (pick_spec h)).2.choose_spec
  obtain ⟨cost,step⟩ := multiplicativeWeights_aux_growth _ _ _ _ _ j.i.cost j.i.pos b (multiplicativeWeights_aux_chosen j h) short
  refine ⟨fun c hc ↦ ?_,?_⟩
  · rcases List.mem_cons.mp hc with rfl|old
    · exact ⟨hg,cost⟩
    exact inv.1 c old
  rw [multiplicativeWeights_aux_log_cons,List.length_cons,pow_succ,← mul_assoc]
  exact step.trans (mul_le_mul_of_nonneg_right inv.2 (by positivity))

private theorem multiplicativeWeights_aux_all (i : MI) (L : multiplicativeWeights_aux_cycles i) (inv : multiplicativeWeights_aux_inv i L) (eq : L.length = multiplicativeWeights_aux_limit i) :
    multiplicativeWeights_aux_accept i (.pair (.bit false) (multiplicativeWeights_aux_store (multiplicativeWeights_aux_log i L))) := by
  right
  unfold multiplicativeWeights_aux_limit at eq
  rw [← eq]
  refine ⟨L.get,rfl,fun j ↦ inv.1 _ (List.get_mem ..),fun v ↦ ?_⟩
  have h : (univ.filter fun j ↦ v ∈ (L.get j).verts).card = multiplicativeWeights_aux_occ i.graph.D (multiplicativeWeights_aux_log i L) v := by
    unfold multiplicativeWeights_aux_occ
    apply congrArg Finset.card
    apply filter_congr
    intro j _
    simp [SimpleCycle.verts,multiplicativeWeights_aux_log]
  rw [h]
  have le : multiplicativeWeights_aux_u i.graph.D (multiplicativeWeights_aux_log i L) v ≤ multiplicativeWeights_aux_total i.graph.D (multiplicativeWeights_aux_log i L) :=
    single_le_sum (f := multiplicativeWeights_aux_u i.graph.D (multiplicativeWeights_aux_log i L)) (fun _ _ ↦ (multiplicativeWeights_aux_pos _ _ _).le) (mem_univ v)
  apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp
  refine (le.trans inv.2).trans_lt ?_
  rw [eq]
  exact multiplicativeWeights_aux_exp _ _ (Nat.mul_pos (by decide) i.big)

private def multiplicativeWeights_aux_oracle (i : MI) :=
  dijkstraRound i.group i.graph.D i.graph.price.val (i.a.val 0)

private def multiplicativeWeights_aux_advanceRound (i : MI) :=
  roundStep i.group i.graph.D i.graph.price.val (i.a.val 0) i.P

private def multiplicativeWeights_aux_resumeInput (j : MR) :=
  Value.pair (improvementStep_aux_saved (multiplicativeWeights_aux_carry j.i j.L)) (multiplicativeWeights_aux_reply j)

/-! ### Separate bounds for word operations and rational register sizes

The external index for Π takes Π + 1 words. The arithmetic routines instead
receive its rational value. In the short conversion loop each intermediate
integer is at most Π. -/

section

open Seed.Euclidean

variable {Ω : Type*}

private def multiplicativeWeights_aux_Fits (i : Ω → MI) (x : Ω → Value) :=
  Time (fun u ↦ multiplicativeWeights_aux_size (i u)) (fun u ↦ (x u).words) ∧
    Small (fun u ↦ multiplicativeWeights_aux_binary (i u)) (fun u ↦ multiplicativeWeights_aux_budgetFor (i u)) (fun u ↦ (x u).width)

private def multiplicativeWeights_aux_Runs (i : Ω → MI) (x : Ω → Value) (q : ICode) (y : Ω → Value) :=
  ∃ t : Ω → Cost, (∀ u, IExec q (x u) (t u) (y u)) ∧
    Time (fun u ↦ multiplicativeWeights_aux_size (i u)) (fun u ↦ (t u).time) ∧
    Small (fun u ↦ multiplicativeWeights_aux_binary (i u)) (fun u ↦ multiplicativeWeights_aux_budgetFor (i u)) (fun u ↦ (t u).bits)

private theorem multiplicativeWeights_aux_widen {i : Ω → MI} {z : Ω → ℕ}
    (h : Time (fun u ↦ multiplicativeWeights_aux_binary (i u)) z) : Time (fun u ↦ multiplicativeWeights_aux_size (i u)) z := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun u b hb ↦ (hd u b hb).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right (multiplicativeWeights_aux_binaryLe _) _) _) _)⟩

variable {i : Ω → MI} {x y z : Ω → Value} {p q : ICode}

private theorem multiplicativeWeights_aux_Runs.small (h : Seed.Integral.Runs (fun u ↦ multiplicativeWeights_aux_binary (i u))
    (fun u ↦ multiplicativeWeights_aux_budgetFor (i u)) x p y) : multiplicativeWeights_aux_Runs i x p y := by
  obtain ⟨t,run,ht,hb⟩ := h
  exact ⟨t,run,multiplicativeWeights_aux_widen ht,hb⟩

private theorem multiplicativeWeights_aux_Runs.out (h : multiplicativeWeights_aux_Runs i x p y) : multiplicativeWeights_aux_Fits i y := by
  obtain ⟨_,e,ht,hb⟩ := h
  exact ⟨ht.mono fun u ↦ (integer_sized (e u)).2.2.2.1,
    hb.mono fun u ↦ (integer_sized (e u)).2.2.2.2⟩

private theorem multiplicativeWeights_aux_Runs.comp (h : multiplicativeWeights_aux_Runs i x p y) (g : multiplicativeWeights_aux_Runs i y q z) :
    multiplicativeWeights_aux_Runs i x (.comp p q) z := by
  obtain ⟨t,a,ht,hb⟩ := h
  obtain ⟨s,b,st,sb⟩ := g
  exact ⟨fun u ↦ (t u).join (s u), fun u ↦ .comp (a u) (b u),
    (ht.add st).add (.const 1),hb.max sb⟩

private theorem multiplicativeWeights_aux_Runs.pair (h : multiplicativeWeights_aux_Runs i x p y) (g : multiplicativeWeights_aux_Runs i x q z) :
    multiplicativeWeights_aux_Runs i x (.pair p q) (fun u ↦ .pair (y u) (z u)) := by
  have xy := (h.out.1.add g.out.1).add (.const 1)
  have op := ((((Small.const 1).add h.out.1).add g.out.1).add xy).pow 2
  have bits := h.out.2.max g.out.2
  obtain ⟨s,a,st,sb⟩ := h
  obtain ⟨t,b,ht,hb⟩ := g
  exact ⟨fun u ↦ .pair (s u) (t u) (y u) (z u), fun u ↦ .pair (a u) (b u),
    ((st.add ht).add (.const 1)).add op,(sb.max hb).max bits⟩

private theorem multiplicativeWeights_aux_Fits.prim (h : multiplicativeWeights_aux_Fits i x) (op : Prim) (k : multiplicativeWeights_aux_Fits i y)
    (e : ∀ u, op.eval (x u) = some (y u)) :
    multiplicativeWeights_aux_Runs i x (.rational (.prim op)) y :=
  ⟨_,fun u ↦ .rational (.prim (e u)),((h.1.add k.1).add (.const 1)).pow 2,h.2.max k.2⟩

private theorem multiplicativeWeights_aux_Fits.first (h : multiplicativeWeights_aux_Fits i (fun u ↦ .pair (x u) (y u))) :
    multiplicativeWeights_aux_Runs i (fun u ↦ .pair (x u) (y u)) (.rational (.prim .fst)) x :=
  h.prim .fst ⟨h.1.mono fun u ↦ by rw [Value.words]; omega,
    h.2.mono fun _ ↦ le_max_left ..⟩ (fun _ ↦ rfl)

private theorem multiplicativeWeights_aux_Fits.second (h : multiplicativeWeights_aux_Fits i (fun u ↦ .pair (x u) (y u))) :
    multiplicativeWeights_aux_Runs i (fun u ↦ .pair (x u) (y u)) (.rational (.prim .snd)) y :=
  h.prim .snd ⟨h.1.mono fun u ↦ by rw [Value.words]; omega,
    h.2.mono fun _ ↦ le_max_right ..⟩ (fun _ ↦ rfl)

private theorem multiplicativeWeights_aux_Fits.both (h : multiplicativeWeights_aux_Fits i x) (k : multiplicativeWeights_aux_Fits i y) :
    multiplicativeWeights_aux_Fits i (fun u ↦ .pair (x u) (y u)) :=
  ⟨WordCost.pair h.1 k.1,h.2.max k.2⟩

private theorem multiplicativeWeights_aux_Fits.pull {Ω' : Type*} (h : multiplicativeWeights_aux_Fits i x) (f : Ω' → Ω) :
    multiplicativeWeights_aux_Fits (fun u ↦ i (f u)) (fun u ↦ x (f u)) :=
  ⟨h.1.pull f,h.2.pull f⟩

private theorem multiplicativeWeights_aux_Fits.nat {a : Ω → ℕ} (ha : ∀ u, a u ≤ (i u).P) :
    multiplicativeWeights_aux_Fits i (fun u ↦ .rat (a u)) := by
  refine ⟨.const 1,((Small.base.add (.const 2)).of_time).mono fun u ↦ ?_⟩
  simp only [Value.width,RationalTape.ratSize,Rat.num_natCast,Int.natAbs_natCast,
    Rat.den_natCast,multiplicativeWeights_aux_binary]
  have := Nat.size_le_size (ha u)
  have : (1 : ℕ).size = 1 := by decide
  omega

end

private theorem multiplicativeWeights_aux_castBudget :
    ∃ p, multiplicativeWeights_aux_Runs id multiplicativeWeights_aux_src p multiplicativeWeights_aux_packed := by
  have raw : multiplicativeWeights_aux_Fits id multiplicativeWeights_aux_src := ⟨multiplicativeWeights_aux_words,Small.budget fun _ _ h ↦ h⟩
  have rest := raw.second
  have count := rest.comp rest.out.first
  have unit := raw.first.comp raw.first.out.second
  have diff := unit.pair unit
  have z : multiplicativeWeights_aux_Fits id (fun _ ↦ .rat 0) := ⟨.const 1,.const _⟩
  have init := diff.comp (diff.out.prim .subQ z (fun _ ↦ by simp [Prim.eval]))
  let V := Steps multiplicativeWeights_aux_Input.P
  let val := fun r : ℕ ↦ Value.rat r
  let ix := fun j : V ↦ j.1
  have hi : multiplicativeWeights_aux_Fits ix (fun j : V ↦ .idx j.2.val) :=
    ⟨Small.base.mono fun j ↦ Nat.le_trans j.2.isLt (by unfold ix multiplicativeWeights_aux_size; omega),.const 0⟩
  have arg := (raw.pull ix).both
    (hi.both (multiplicativeWeights_aux_Fits.nat (a := fun j ↦ j.2.val) fun j ↦ j.2.isLt.le))
  have old := arg.second.comp arg.second.out.second
  have left := arg.first.comp arg.first.out.first
  have one := left.comp left.out.second
  have add := old.pair one
  have step := add.comp (add.out.prim .addQ
    (multiplicativeWeights_aux_Fits.nat (a := fun j ↦ j.2.val+1) (fun j ↦ j.2.isLt))
      (fun j ↦ by simp [Prim.eval]))
  obtain ⟨s,hs,ht,hb⟩ := count
  obtain ⟨t,ht',tt,tb⟩ := init
  obtain ⟨c,hc,ct,cb⟩ := step
  have hp : Time multiplicativeWeights_aux_size multiplicativeWeights_aux_Input.P := Small.base.mono fun u ↦ by unfold multiplicativeWeights_aux_size; omega
  have mt : Time multiplicativeWeights_aux_size (fun i ↦ (Cost.many fun j ↦ c ⟨i,j⟩).time) :=
    (Small.sum (f := fun i j ↦ (c ⟨i,j⟩).time) ct hp).add ((hp.add (.const 1)).pow 2)
  have mb : Small multiplicativeWeights_aux_binary multiplicativeWeights_aux_budgetFor (fun i ↦ (Cost.many fun j ↦ c ⟨i,j⟩).bits) :=
    Small.sup (f := fun i j ↦ (c ⟨i,j⟩).bits) cb
  have cast : ∃ p, multiplicativeWeights_aux_Runs id multiplicativeWeights_aux_src p (fun i ↦ .rat i.P) := by
    have hzero (i : MI) := ht' i
    simp only [show Value.rat 0 = val 0 by simp [val]] at hzero
    refine ⟨.loop _ _ _,fun i ↦ (s i).join ((t i).join (.many fun j ↦ c ⟨i,j⟩)),
      fun i ↦ .loop (y := val) (hs i) (hzero i) (fun j ↦ hc ⟨i,j⟩),
      (ht.add ((tt.add mt).add (.const 1))).add (.const 1),hb.max (tb.max mb)⟩
  obtain ⟨_,convert⟩ := cast
  exact ⟨_,raw.first.pair (convert.pair (rest.comp rest.out.second))⟩

private theorem multiplicativeWeights_aux_tag {Ω : Type*} {i : Ω → MI} {x y : Ω → Value} {k : ℕ}
    (h : multiplicativeWeights_aux_Fits i (fun u ↦ .pair (.pair (.idx k) (x u)) (y u))) :
    multiplicativeWeights_aux_Runs i (fun u ↦ .pair (.pair (.idx k) (x u)) (y u)) improvementStep_aux_tag
      (fun _ ↦ .bit (decide (k = 0))) := by
  have p := h.first.comp h.first.out.first
  have zero : multiplicativeWeights_aux_Fits i (fun _ ↦ .idx 0) := ⟨.const 1,.const 0⟩
  have z := (p.pair p).comp ((p.pair p).out.prim .sub zero
    (fun _ ↦ by simp [Prim.eval]))
  exact (p.pair z).comp ((p.pair z).out.prim .eq ⟨.const 1,.const 0⟩ (fun _ ↦ rfl))

private theorem multiplicativeWeights_aux_controls {p q : ICode}
    (init : multiplicativeWeights_aux_Runs id multiplicativeWeights_aux_src p (fun i ↦ multiplicativeWeights_aux_command i []))
    (next : multiplicativeWeights_aux_Runs multiplicativeWeights_aux_Resume.i multiplicativeWeights_aux_resumeInput q multiplicativeWeights_aux_after) :
    ∃ d e, 1 ≤ e ∧
      (∀ i, improvementStep_aux_bench (.branch improvementStep_aux_tag q p) (multiplicativeWeights_aux_size i) (multiplicativeWeights_aux_src i).width d e
        (multiplicativeWeights_aux_src i) (multiplicativeWeights_aux_command i []) (multiplicativeWeights_aux_binary i)) ∧
      ∀ j : MR, improvementStep_aux_bench (.branch improvementStep_aux_tag q p) (multiplicativeWeights_aux_size j.i) (multiplicativeWeights_aux_src j.i).width d e
        (multiplicativeWeights_aux_resumeInput j) (multiplicativeWeights_aux_after j) (multiplicativeWeights_aux_binary j.i) := by
  have a : multiplicativeWeights_aux_Fits id multiplicativeWeights_aux_src := ⟨multiplicativeWeights_aux_words,Small.budget fun _ _ h ↦ h⟩
  have b : multiplicativeWeights_aux_Fits multiplicativeWeights_aux_Resume.i multiplicativeWeights_aux_resumeInput := ⟨multiplicativeWeights_aux_widen (i := multiplicativeWeights_aux_Resume.i) multiplicativeWeights_aux_resumeFits.1,multiplicativeWeights_aux_resumeFits.2⟩
  obtain ⟨s',hs',hst',hsb'⟩ := multiplicativeWeights_aux_tag (k := 1) (i := id) (x := fun _ ↦ .rat 1)
    (y := fun i ↦ .pair (.idx i.P) (.pair (.pricedGraph i.group i.graph) (.fractions i.a))) a
  obtain ⟨t',ht',htt',htb'⟩ := multiplicativeWeights_aux_tag (k := 0) (i := multiplicativeWeights_aux_Resume.i)
    (x := fun j ↦ start (multiplicativeWeights_aux_carry j.i j.L)) (y := multiplicativeWeights_aux_reply) b
  obtain ⟨s,hs,hst,hsb⟩ := init
  obtain ⟨t,ht,htt,htb⟩ := next
  obtain ⟨d,hd⟩ := Time.bound ((hst'.add hst).add (.const 1))
  obtain ⟨d',hd'⟩ := Time.bound ((htt'.add htt).add (.const 1))
  obtain ⟨e,he⟩ := hsb'.max hsb
  obtain ⟨e',he'⟩ := htb'.max htb
  refine ⟨max d d',max e e'+1,Nat.succ_pos _,fun i ↦
    ⟨_,.branchF (hs' i) (hs i),(hd i).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)),
      (he i (multiplicativeWeights_aux_src i).width le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩,
    fun j ↦ ⟨_,.branchT (ht' j) (ht j),
      (hd' j).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..)),
      (he' j (multiplicativeWeights_aux_src j.i).width le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩⟩

private theorem multiplicativeWeights_aux_Runs.pull {Ω Ω' : Type*} {i : Ω → MI} {p : ICode} {x y : Ω → Value}
    (h : multiplicativeWeights_aux_Runs i x p y) (f : Ω' → Ω) :
    multiplicativeWeights_aux_Runs (fun u ↦ i (f u)) (fun u ↦ x (f u)) p (fun u ↦ y (f u)) := by
  obtain ⟨t,e,a,b⟩ := h
  exact ⟨t ∘ f,fun u ↦ e (f u),a.pull f,b.pull f⟩

open GroupConstrainedIP.Certificates TrimodularIP.Program in
private theorem multiplicativeWeights_aux_controllers :
    ∃ q d e, 1 ≤ e ∧
      (∀ i, improvementStep_aux_bench q (multiplicativeWeights_aux_size i) (multiplicativeWeights_aux_src i).width d e (multiplicativeWeights_aux_src i) (multiplicativeWeights_aux_command i []) (multiplicativeWeights_aux_binary i)) ∧
      ∀ j : MR, improvementStep_aux_bench q (multiplicativeWeights_aux_size j.i) (multiplicativeWeights_aux_src j.i).width d e (multiplicativeWeights_aux_resumeInput j) (multiplicativeWeights_aux_after j)
        (multiplicativeWeights_aux_binary j.i) := by
  let D : Env MI := ⟨fun _ ↦ silent,multiplicativeWeights_aux_binary,multiplicativeWeights_aux_packed,multiplicativeWeights_aux_budgetFor,multiplicativeWeights_aux_packedFits.1,multiplicativeWeights_aux_packedFits.2⟩
  let F : Env MR := ⟨fun _ ↦ silent,fun j ↦ multiplicativeWeights_aux_binary j.i,multiplicativeWeights_aux_resumeInput,
    fun j ↦ multiplicativeWeights_aux_budgetFor j.i,multiplicativeWeights_aux_resumeFits.1,multiplicativeWeights_aux_resumeFits.2⟩
  have p : Act D multiplicativeWeights_aux_packed := Act.arg _ rfl
  have a : Act F multiplicativeWeights_aux_resumeInput := Act.arg _ rfl
  obtain ⟨l,hl⟩ := mapAct p.fst p.snd fun _ h ↦ multiplicativeWeights_aux_initialCode h
  obtain ⟨r,hr⟩ := mapAct a.fst.snd.fst (a.fst.snd.snd.pair a.snd)
    fun _ h ↦ multiplicativeWeights_aux_resumeCode h.fst h.snd
  obtain ⟨_,pack⟩ := multiplicativeWeights_aux_castBudget
  exact ⟨_,multiplicativeWeights_aux_controls (pack.comp (multiplicativeWeights_aux_Runs.small (i := id) (p := l) hl))
    (multiplicativeWeights_aux_Runs.small (i := multiplicativeWeights_aux_Resume.i) (p := r) hr)⟩

private theorem multiplicativeWeights_aux_live (i : MI) (L : multiplicativeWeights_aux_cycles i) :
    ∃ a z, multiplicativeWeights_aux_oracle i (.rats (multiplicativeWeights_aux_price i L)) a z := by
  let _ := Fintype.ofEquiv _ i.group
  choose p hp using fun v : Fin i.n ↦ multiplicativeWeights_aux_existsDijkstra (cover i.graph.D)
    (fun e ↦ multiplicativeWeights_aux_costs i L e.1) (v,0)
  exact ⟨_,_,rfl,multiplicativeWeights_aux_price i L,p,rfl,(multiplicativeWeights_aux_budget i.graph.D (4*i.P) (multiplicativeWeights_aux_log i L)).1,hp,rfl⟩

private theorem multiplicativeWeights_aux_unpack (i : MI) (L : multiplicativeWeights_aux_cycles i) (lt : L.length < multiplicativeWeights_aux_limit i) (inv : multiplicativeWeights_aux_inv i L) {a z}
    (h : multiplicativeWeights_aux_oracle i (.rats (multiplicativeWeights_aux_price i L)) a z) :
    a = .answer (.rats (multiplicativeWeights_aux_price i L)) z ∧ ∃ p hp, z = multiplicativeWeights_aux_reply ⟨i,L,lt,inv,p,hp⟩ := by
  obtain ⟨rfl,y,p,eq,_,hp,rfl⟩ := h
  have : multiplicativeWeights_aux_price i L = y := funext fun v ↦
    Value.rat.inj (congrFun (eq_of_heq (Value.vec.inj eq).2) v)
  subst y
  refine ⟨rfl,p,hp,?_⟩
  refine Value.vec_eq rfl fun v v' e ↦ ?_
  obtain rfl := Fin.ext e
  refine Value.vec_eq rfl fun k k' e ↦ ?_
  obtain rfl := Fin.ext e
  simp only [multiplicativeWeights_aux_row,multiplicativeWeights_aux_cell]
  cases p v (v,i.group k) <;> rfl

private def multiplicativeWeights_aux_reachable (i : MI) (req : Value) :=
  ∃ L : multiplicativeWeights_aux_cycles i, L.length < multiplicativeWeights_aux_limit i ∧
    multiplicativeWeights_aux_inv i L ∧ req = .rats (multiplicativeWeights_aux_price i L)

private def multiplicativeWeights_aux_stage (q : ICode) (d e : ℕ) (i : MI)
    (r w : ℕ) (s : RoundState i.graph.D) (x : Value) :=
  improvementStep_aux_stage q (multiplicativeWeights_aux_oracle i)
    (fun s req z t ↦ multiplicativeWeights_aux_reachable i req ∧ multiplicativeWeights_aux_advanceRound i s req z t)
    (roundResult i.P) (multiplicativeWeights_aux_accept i)
    True (multiplicativeWeights_aux_size i) (multiplicativeWeights_aux_src i).width d e r w s x (multiplicativeWeights_aux_binary i)

private theorem multiplicativeWeights_aux_proof {q : ICode} {d e : ℕ} (ep : 1 ≤ e)
    (resume : ∀ j : MR, improvementStep_aux_bench q (multiplicativeWeights_aux_size j.i) (multiplicativeWeights_aux_src j.i).width d e (multiplicativeWeights_aux_resumeInput j) (multiplicativeWeights_aux_after j) (multiplicativeWeights_aux_binary j.i))
    (i : MI) (r : ℕ) (L : multiplicativeWeights_aux_cycles i) (inv : multiplicativeWeights_aux_inv i L)
    (count : L.length + r = multiplicativeWeights_aux_limit i) (x : Value)
    (run : improvementStep_aux_bench q (multiplicativeWeights_aux_size i) (multiplicativeWeights_aux_src i).width d e x (multiplicativeWeights_aux_command i L) (multiplicativeWeights_aux_binary i)) :
    multiplicativeWeights_aux_stage q d e i r 0 (.search L) x := by
  induction r generalizing L x with
  | zero =>
    simp only [add_zero] at count
    by_cases hn : i.n = 0
    · rw [multiplicativeWeights_aux_command,ite_eq_left hn] at run
      refine improvementStep_aux_done run ?_ (.inl ⟨0,rfl,⟨fun _ ↦ le_rfl,?_⟩,?_⟩)
      · simp [roundResult,hn]
      · simp
      · intro C
        have := C.start.isLt
        omega
    rw [multiplicativeWeights_aux_command,ite_eq_right hn,ite_eq_left count] at run
    exact improvementStep_aux_done run (by rw [roundResult,ite_eq_right hn]; exact ⟨count,rfl⟩)
      (multiplicativeWeights_aux_all i L inv count)
  | succ r ih =>
    have lt : L.length < multiplicativeWeights_aux_limit i := by omega
    have hn : i.n ≠ 0 := fun h ↦ by simp [multiplicativeWeights_aux_limit,h] at lt
    rw [multiplicativeWeights_aux_command,ite_eq_right hn,ite_eq_right lt.ne] at run
    refine improvementStep_aux_send ep run (multiplicativeWeights_aux_live i L) ?_
    intro a z hz
    obtain ⟨rfl,p,runP,rfl⟩ := multiplicativeWeights_aux_unpack i L lt inv hz
    let j : MR := ⟨i,L,lt,inv,p,runP⟩
    have zw := multiplicativeWeights_aux_replyWidth j
    refine ⟨rfl,fun _ ↦ zw,?_⟩
    have next := resume j
    by_cases h : ∃ t, multiplicativeWeights_aux_short j t
    · let C := multiplicativeWeights_aux_chosen j h
      refine ⟨.search (C::L),⟨⟨L,lt,inv,rfl⟩,?_⟩,?_⟩
      · have a := multiplicativeWeights_aux_get j _ (pick_spec h)
        have hs := a.2.choose_spec
        rw [multiplicativeWeights_aux_advanceRound,roundStep,← multiplicativeWeights_aux_roundPrice]
        exact ⟨rfl,.inr ⟨_,C,a.1,hs.2.1,hs.2.2.1,rfl⟩⟩
      · rw [multiplicativeWeights_aux_after,dite_eq_left h] at next
        rw [multiplicativeWeights_aux_replyWidth]
        exact ih (C::L) (multiplicativeWeights_aux_extend j inv h) (by rw [List.length_cons]; omega) _ next
    refine ⟨.charged (multiplicativeWeights_aux_price i L),⟨⟨L,lt,inv,rfl⟩,?_⟩,?_⟩
    · rw [multiplicativeWeights_aux_advanceRound,roundStep,← multiplicativeWeights_aux_roundPrice]
      exact ⟨rfl,.inl ⟨rfl,multiplicativeWeights_aux_noShort j h⟩⟩
    rw [multiplicativeWeights_aux_after,dite_eq_right h] at next
    rw [multiplicativeWeights_aux_replyWidth]
    exact improvementStep_aux_done next rfl (.inl ⟨_,rfl,multiplicativeWeights_aux_charges j h⟩)

/-! ### Executing the successive settlements -/

private abbrev multiplicativeWeights_aux_Job := Steps (fun j : MR ↦ j.i.n)

local notation "MJ" => multiplicativeWeights_aux_Job

private def multiplicativeWeights_aux_capacity (j : MJ) := j.1.i.n * j.1.i.k

private def multiplicativeWeights_aux_G (j : MJ) := multiplicativeWeights_aux_lift j.1.i.group j.1.i.graph.D

private def multiplicativeWeights_aux_weight (j : MJ) : Fin (j.1.i.m * j.1.i.k) → ℚ :=
  multiplicativeWeights_aux_costs j.1.i j.1.L ∘ Graphic.Grid.row

private def multiplicativeWeights_aux_source (j : MJ) := pack j.2 (j.1.i.group.symm 0)

private def multiplicativeWeights_aux_A (j : MJ) (r : ℕ) := multiplicativeWeights_aux_search (multiplicativeWeights_aux_G j) (multiplicativeWeights_aux_weight j) (multiplicativeWeights_aux_source j) r

private def multiplicativeWeights_aux_busy (j : MJ) (r : ℕ) := ∃ a, multiplicativeWeights_aux_best (multiplicativeWeights_aux_G j) (multiplicativeWeights_aux_weight j) (multiplicativeWeights_aux_A j r) a

private def multiplicativeWeights_aux_paths (j : MJ) (r : ℕ) :=
  multiplicativeWeights_aux_tablePaths (multiplicativeWeights_aux_number j.1.i.group) (multiplicativeWeights_aux_number j.1.i.group) (multiplicativeWeights_aux_A j r)

private def multiplicativeWeights_aux_pairIn (j : MR) := Value.pair (multiplicativeWeights_aux_src j.i) (.rats (multiplicativeWeights_aux_price j.i j.L))

private def multiplicativeWeights_aux_input (j : MJ) := Value.pair (multiplicativeWeights_aux_pairIn j.1) (.idx j.2.val)

private def multiplicativeWeights_aux_state (j : MJ) (r : ℕ) := Value.pair (multiplicativeWeights_aux_input j) (multiplicativeWeights_aux_encode (multiplicativeWeights_aux_A j r))

private theorem multiplicativeWeights_aux_next (j : MJ) (r) :
    multiplicativeWeights_aux_A j (r+1) = multiplicativeWeights_aux_advance (multiplicativeWeights_aux_G j) (multiplicativeWeights_aux_weight j) (multiplicativeWeights_aux_A j r) := Function.iterate_succ_apply' ..

private theorem multiplicativeWeights_aux_emptyPath {n m : ℕ} (D : NetworkOpt.Digraph Unit n m)
    (w : Fin m → ℚ) (s : Fin n) (r : ℕ) (v : Fin n) (h : v ∉ (multiplicativeWeights_aux_search D w s r).seen) :
    (multiplicativeWeights_aux_search D w s r).paths v = [] := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show multiplicativeWeights_aux_search D w s (r+1) = multiplicativeWeights_aux_advance D w (multiplicativeWeights_aux_search D w s r)
      from Function.iterate_succ_apply' ..,multiplicativeWeights_aux_advance] at h ⊢
    split at h
    next e =>
      rw [dite_eq_left e]
      simp only [multiplicativeWeights_aux_settle,mem_insert,not_or] at h
      simp only [multiplicativeWeights_aux_settle,ite_eq_right h.1,ih h.2]
    next e => rw [dite_eq_right e]; exact ih h

private theorem multiplicativeWeights_aux_stateEq (j : MJ) (r : ℕ) :
    multiplicativeWeights_aux_state j r = .pair (multiplicativeWeights_aux_input j) (pathTable j.1.i.group (multiplicativeWeights_aux_paths j r)) := by
  refine congrArg (Value.pair (multiplicativeWeights_aux_input j)) (congrArg (Value.vec _) ?_)
  funext b
  change Value.pair (.bit (decide (b ∈ (multiplicativeWeights_aux_A j r).seen))) (.pathIds ((multiplicativeWeights_aux_A j r).paths b)) =
    .pair (.bit ((multiplicativeWeights_aux_paths j r (multiplicativeWeights_aux_number j.1.i.group b)).isSome))
      (.ofList (fun a ↦ .idx ((multiplicativeWeights_aux_number j.1.i.group).symm a).val)
        ((multiplicativeWeights_aux_paths j r (multiplicativeWeights_aux_number j.1.i.group b)).getD []))
  simp only [multiplicativeWeights_aux_paths,multiplicativeWeights_aux_tablePaths,Equiv.symm_apply_apply]
  by_cases h : b ∈ (multiplicativeWeights_aux_A j r).seen
  · simp only [h,ite_true,decide_true,Option.isSome_some,Option.getD_some]
    refine congrArg (Value.pair _) ?_
    change _ = Value.list (fun a ↦ .idx ((multiplicativeWeights_aux_number j.1.i.group).symm a).val)
      (((multiplicativeWeights_aux_A j r).paths b).map (multiplicativeWeights_aux_number j.1.i.group))
    rw [Value.list_map]
    simp [Value.pathIds]
  have empty : (multiplicativeWeights_aux_A j r).paths b = [] := multiplicativeWeights_aux_emptyPath _ _ _ r _ h
  simp only [h,ite_false,empty,decide_false,Option.isSome_none,Option.getD_none]
  exact congrArg (Value.pair (.bit false)) (Value.vec_eq rfl (fun i ↦ Fin.elim0 i))

private theorem multiplicativeWeights_aux_invSearch (j : MJ) (r) :
    multiplicativeWeights_aux_valid (multiplicativeWeights_aux_G j) (multiplicativeWeights_aux_weight j) (multiplicativeWeights_aux_source j) (multiplicativeWeights_aux_A j r) ∧
      (r ≤ (multiplicativeWeights_aux_A j r).seen.card ∨ ¬ multiplicativeWeights_aux_busy j r) :=
  multiplicativeWeights_aux_invariant _ _ _ (fun a ↦ multiplicativeWeights_aux_nonneg j.1.i j.1.L (Graphic.Grid.row a)) r

private theorem multiplicativeWeights_aux_stops (j : MJ) : ¬ multiplicativeWeights_aux_busy j (multiplicativeWeights_aux_capacity j) := by
  intro h
  obtain ⟨a,ha⟩ := h
  have b := (multiplicativeWeights_aux_invSearch j (multiplicativeWeights_aux_capacity j)).2.resolve_right (not_not.mpr ⟨a,ha⟩)
  have all : (multiplicativeWeights_aux_A j (multiplicativeWeights_aux_capacity j)).seen = univ :=
    eq_univ_of_card _ (le_antisymm (card_le_univ _) (by simpa [multiplicativeWeights_aux_capacity] using b))
  exact ha.1.2 (by rw [all]; exact mem_univ _)

private def multiplicativeWeights_aux_end (j : MJ) := Nat.find (show ∃ r, ¬ multiplicativeWeights_aux_busy j r from ⟨_,multiplicativeWeights_aux_stops j⟩)

private theorem multiplicativeWeights_aux_endLe (j : MJ) : multiplicativeWeights_aux_end j ≤ multiplicativeWeights_aux_capacity j := Nat.find_min' _ (multiplicativeWeights_aux_stops j)

private theorem multiplicativeWeights_aux_atEnd (j : MJ) : ¬ multiplicativeWeights_aux_busy j (multiplicativeWeights_aux_end j) := by
  unfold multiplicativeWeights_aux_end
  exact Nat.find_spec (show ∃ r, ¬ multiplicativeWeights_aux_busy j r from
    ⟨_,multiplicativeWeights_aux_stops j⟩)

private theorem multiplicativeWeights_aux_before (j : MJ) {r : ℕ} (h : r < multiplicativeWeights_aux_end j) : multiplicativeWeights_aux_busy j r :=
  not_not.mp (Nat.find_min _ h)

private theorem multiplicativeWeights_aux_same (j : MJ) : multiplicativeWeights_aux_A j (multiplicativeWeights_aux_capacity j) = multiplicativeWeights_aux_A j (multiplicativeWeights_aux_end j) := by
  suffices ∀ r, multiplicativeWeights_aux_end j ≤ r → multiplicativeWeights_aux_A j r = multiplicativeWeights_aux_A j (multiplicativeWeights_aux_end j) from this _ (multiplicativeWeights_aux_endLe j)
  intro r h
  induction r, h using Nat.le_induction with
  | base => rfl
  | succ r _ ih =>
    have e := multiplicativeWeights_aux_atEnd j
    unfold multiplicativeWeights_aux_busy at e
    rw [multiplicativeWeights_aux_next,ih,multiplicativeWeights_aux_advance,dite_eq_right e]

private def multiplicativeWeights_aux_move (j : MJ) := settle (cover j.1.i.graph.D)
  (fun a ↦ multiplicativeWeights_aux_costs j.1.i j.1.L a.1) (j.2,0)

private theorem multiplicativeWeights_aux_origin (j : MJ) : multiplicativeWeights_aux_move j (fun _ ↦ none) (multiplicativeWeights_aux_paths j 0) := by
  refine ⟨(j.2,0),[],⟨rfl,.inl ⟨rfl,rfl⟩⟩,?_,?_⟩
  · rintro _ _ ⟨_,⟨_,rfl⟩|⟨_,_,_,h,_⟩⟩
    · exact le_rfl
    cases h
  funext v
  have eq : multiplicativeWeights_aux_number j.1.i.group (multiplicativeWeights_aux_source j) = (j.2,0) := by simp [multiplicativeWeights_aux_number,multiplicativeWeights_aux_source,pack]
  simp [multiplicativeWeights_aux_paths,multiplicativeWeights_aux_tablePaths,multiplicativeWeights_aux_A,multiplicativeWeights_aux_search,Equiv.symm_apply_eq,eq,Function.update_apply]

private theorem multiplicativeWeights_aux_moves (j : MJ) (r : Fin (multiplicativeWeights_aux_end j)) :
    multiplicativeWeights_aux_move j (multiplicativeWeights_aux_paths j r.val) (multiplicativeWeights_aux_paths j (r.val+1)) := by
  have h := multiplicativeWeights_aux_before j r.isLt
  have eq : multiplicativeWeights_aux_number j.1.i.group (multiplicativeWeights_aux_source j) = (j.2,0) := by simp [multiplicativeWeights_aux_number,multiplicativeWeights_aux_source,pack]
  unfold multiplicativeWeights_aux_move multiplicativeWeights_aux_paths
  unfold multiplicativeWeights_aux_busy at h
  rw [multiplicativeWeights_aux_next,multiplicativeWeights_aux_advance,dite_eq_left h,← eq]
  exact multiplicativeWeights_aux_tableSettles (multiplicativeWeights_aux_G j) (cover j.1.i.graph.D)
    (multiplicativeWeights_aux_number j.1.i.group) (multiplicativeWeights_aux_number j.1.i.group)
    (multiplicativeWeights_aux_number_tail j.1.i.group j.1.i.graph.D) (multiplicativeWeights_aux_number_head j.1.i.group j.1.i.graph.D)
    (fun e ↦ multiplicativeWeights_aux_costs j.1.i j.1.L e.1) (multiplicativeWeights_aux_source j) (multiplicativeWeights_aux_A j r.val)
    (multiplicativeWeights_aux_invSearch j r.val).1.1 (pick h) (pick_spec h)

private def multiplicativeWeights_aux_fixed (i : MI) (L : multiplicativeWeights_aux_cycles i) (lt : L.length < multiplicativeWeights_aux_limit i)
    (inv : multiplicativeWeights_aux_inv i L) : MR where
  i := i
  L := L
  le := lt
  inv := inv
  paths v := multiplicativeWeights_aux_tablePaths (multiplicativeWeights_aux_number i.group) (multiplicativeWeights_aux_number i.group)
    (multiplicativeWeights_aux_round i.group i.graph.D (multiplicativeWeights_aux_costs i L) v)
  run v := by
    have r := multiplicativeWeights_aux_tableDijkstra (multiplicativeWeights_aux_lift i.group i.graph.D) (cover i.graph.D)
      (multiplicativeWeights_aux_number i.group) (multiplicativeWeights_aux_number i.group) (multiplicativeWeights_aux_number_tail i.group i.graph.D)
      (multiplicativeWeights_aux_number_head i.group i.graph.D) (fun e ↦ multiplicativeWeights_aux_costs i L e.1)
      (pack v (i.group.symm 0)) (fun e ↦ multiplicativeWeights_aux_nonneg i L e.1)
    rw [show multiplicativeWeights_aux_number i.group (pack v (i.group.symm 0)) = (v,0) by
      simp [multiplicativeWeights_aux_number,pack]] at r
    exact r

private theorem multiplicativeWeights_aux_fixedCell (i : MI) (L : multiplicativeWeights_aux_cycles i) (lt : L.length < multiplicativeWeights_aux_limit i)
    (inv : multiplicativeWeights_aux_inv i L) (v : Fin i.n) (k : Fin i.k) :
    let A := multiplicativeWeights_aux_round i.group i.graph.D (multiplicativeWeights_aux_costs i L) v
    multiplicativeWeights_aux_row (multiplicativeWeights_aux_fixed i L lt inv) v k =
      if pack v k ∈ A.seen then
        .pair (.bit true) (.pathIds ((A.paths (pack v k)).map Graphic.Grid.row))
      else .pair (.bit false) (.bit false) := by
  have eq : (multiplicativeWeights_aux_number i.group).symm (v,i.group k) = pack v k := by
    simp [multiplicativeWeights_aux_number,pack]
  let A := multiplicativeWeights_aux_round i.group i.graph.D (multiplicativeWeights_aux_costs i L) v
  have cell : multiplicativeWeights_aux_cell (multiplicativeWeights_aux_fixed i L lt inv) v k = if pack v k ∈ A.seen then
      some ((A.paths (pack v k)).map (multiplicativeWeights_aux_number i.group)) else none := by
    change multiplicativeWeights_aux_tablePaths (multiplicativeWeights_aux_number i.group) (multiplicativeWeights_aux_number i.group) A (v,i.group k) = _
    unfold multiplicativeWeights_aux_tablePaths
    rw [eq]
  change _ = if pack v k ∈ A.seen then
    Value.pair (.bit true) (.pathIds ((A.paths (pack v k)).map Graphic.Grid.row))
    else .pair (.bit false) (.bit false)
  unfold multiplicativeWeights_aux_row
  rw [cell]
  by_cases h : pack v k ∈ A.seen
  · simp only [ite_eq_left h]
    refine congrArg (Value.pair (.bit true)) ?_
    change Value.list (fun a : Fin i.m × i.G ↦ .idx a.1.val)
      ((A.paths (pack v k)).map (multiplicativeWeights_aux_number i.group)) =
      Value.list (fun a : Fin i.m ↦ .idx a.val) ((A.paths (pack v k)).map Graphic.Grid.row)
    rw [Value.list_map,Value.list_map]
    rfl
  simp only [ite_eq_right h]

private theorem multiplicativeWeights_aux_stepCodes {Ω : Type*} {E : Env Ω} (j : Ω → MJ) (r : Ω → ℕ)
    (a : SP E (fun u ↦ multiplicativeWeights_aux_data (j u).1.i))
    (y : SP E (fun u ↦ .rats (multiplicativeWeights_aux_price (j u).1.i (j u).1.L)))
    (table : SP E (fun u ↦ multiplicativeWeights_aux_encode (multiplicativeWeights_aux_A (j u) (r u)))) :
    SP E (fun u ↦ .bit (decide (multiplicativeWeights_aux_busy (j u) (r u)))) ∧
    SP E (fun u ↦ multiplicativeWeights_aux_encode (multiplicativeWeights_aux_A (j u) (r u + 1))) := by
  have graph := a.snd.fst
  have group := testForFixedSubgroup_aux_Test.testForFixedSubgroup_aux_table graph.snd.snd.snd.fst
  have scale := a.snd.snd.fractionValues.entry (j := fun _ ↦ (0 : Fin 1)) (Run.zero E)
  have price := graph.snd.snd.fst.fractionValues
  have ht := graph.snd.fst.fst
  have hh := graph.snd.fst.snd
  have w : SP E (fun u ↦ .rats (multiplicativeWeights_aux_costs (j u).1.i (j u).1.L)) := by
    refine price.len.vector fun _ l k ↦ ?_
    exact (((price.pull l).entry k).divQ (scale.pull l) (fun u ↦ (j u.1).1.i.pos.ne')).addQ
      ((y.pull l).entry ((hh.pull l).get k))
  obtain ⟨tail,head,cost⟩ := multiplicativeWeights_aux_coverCode ht hh group graph.snd.snd.snd.snd w
  refine ⟨?_,(multiplicativeWeights_aux_advanceCode tail head cost table).congr fun u ↦ by rw [multiplicativeWeights_aux_next]; rfl⟩
  exact (tail.len.any (R := fun u ↦ multiplicativeWeights_aux_best (multiplicativeWeights_aux_G (j u)) (multiplicativeWeights_aux_weight (j u)) (multiplicativeWeights_aux_A (j u) (r u)))
    fun _ l e ↦ multiplicativeWeights_aux_bestCode (tail.pull l) (head.pull l) (cost.pull l) (table.pull l) e).iff
      fun _ ↦ Iff.rfl

private theorem multiplicativeWeights_aux_projectCode {Ω : Type*} {E : Env Ω} {j : Ω → MR}
    {v : ∀ u, Fin (j u).i.n} (a : SP E (fun u ↦ multiplicativeWeights_aux_data (j u).i))
    (table : SP E (fun u ↦ multiplicativeWeights_aux_encode
      (multiplicativeWeights_aux_round (j u).i.group (j u).i.graph.D (multiplicativeWeights_aux_costs (j u).i (j u).L) (v u))))
    (src : SP E (fun u ↦ .idx (v u).val)) :
    SP E (fun u ↦ .vec (j u).i.k
      (multiplicativeWeights_aux_row (multiplicativeWeights_aux_fixed (j u).i (j u).L (j u).le (j u).inv) (v u))) := by
  have graph := a.snd.fst
  have group := testForFixedSubgroup_aux_Test.testForFixedSubgroup_aux_table graph.snd.snd.snd.fst
  have ht := graph.snd.fst.fst
  have hk := group.snd.len
  have ids : SP E (fun u ↦ .indices fun b : Fin ((j u).i.m * (j u).i.k) ↦
      (Graphic.Grid.row b).val) :=
    (ht.len.mul hk).vec fun _ l b ↦ (ht.len.pull l).gridRow (hk.pull l) b
  refine hk.vec fun D l k ↦ ?_
  have cell := (table.pull l).get ((hk.pull l).packIndex (src.pull l) k)
  exact (cell.fst.ite ((Run.yes D).both (cell.snd.pathMap (ids.pull l)))
    ((Run.no D).both (Run.no D))).congr fun u ↦ (multiplicativeWeights_aux_fixedCell ..).symm

open GroupConstrainedIP.Certificates TrimodularIP.Program in
private theorem multiplicativeWeights_aux_requestFits :
    Seed.Integral.Fits (fun j : MR ↦ multiplicativeWeights_aux_binary j.i) (fun j b ↦ (multiplicativeWeights_aux_src j.i).width ≤ b)
      (fun j ↦ .pair (multiplicativeWeights_aux_packed j.i) (.rats (multiplicativeWeights_aux_price j.i j.L))) := by
  let E : Env MR := ⟨fun _ ↦ silent,fun j ↦ multiplicativeWeights_aux_binary j.i,multiplicativeWeights_aux_resumeInput,
    fun j b ↦ (multiplicativeWeights_aux_src j.i).width ≤ b,multiplicativeWeights_aux_resumeFits.1,multiplicativeWeights_aux_resumeFits.2⟩
  have a : Act E (fun j ↦ .pair (improvementStep_aux_saved (multiplicativeWeights_aux_carry j.i j.L)) (multiplicativeWeights_aux_reply j)) := Act.arg _ rfl
  have src : Act E (fun j ↦ multiplicativeWeights_aux_packed j.i) := a.fst.snd.fst.pair a.fst.snd.snd.fst
  have y : Act E (fun j ↦ .rats (multiplicativeWeights_aux_price j.i j.L)) :=
    mapAct a.fst.snd.fst a.fst.snd.snd fun D h ↦
      multiplicativeWeights_aux_yReg h.fst.snd.fst.fst h.fst.snd.fst.snd.fst.fst h.snd
        (((Run.const D 4).castQ.mulQ h.fst.fst).congr fun j ↦ by simp)
  obtain ⟨_,r⟩ := src.pair y
  exact r.out

namespace multiplicativeWeights_aux_Dijkstra

open GroupConstrainedIP.Certificates TrimodularIP.Program Seed.Euclidean

private def size (j : MR) := multiplicativeWeights_aux_size j.i

private def budget (j : MR) (b : ℕ) := (multiplicativeWeights_aux_src j.i).width ≤ b

private def request (j : MR) := Value.rats (multiplicativeWeights_aux_price j.i j.L)

private def data (j : MR) := Value.pair (multiplicativeWeights_aux_src j.i) (request j)

private def rowReply (j : MR) (v : Fin j.i.n) :=
  Value.vec j.i.k (multiplicativeWeights_aux_row (multiplicativeWeights_aux_fixed j.i j.L j.le j.inv) v)

private abbrev Source := Steps (fun j : MR ↦ j.i.n)

private abbrev sourceSize (u : Source) := size u.1

private abbrev sourceBudget (u : Source) := budget u.1

private def multiplicativeWeights_aux_bin (j : MR) := multiplicativeWeights_aux_binary j.i

private def multiplicativeWeights_aux_raw (j : MJ) := j.1.i

private def multiplicativeWeights_aux_compact (j : MJ) :=
  Value.pair (.pair (multiplicativeWeights_aux_packed j.1.i) (request j.1)) (.idx j.2.val)

private def multiplicativeWeights_aux_compactState (j : MJ) (r : ℕ) :=
  Value.pair (multiplicativeWeights_aux_compact j) (multiplicativeWeights_aux_encode (multiplicativeWeights_aux_A j r))

private theorem multiplicativeWeights_aux_rawFits : multiplicativeWeights_aux_Fits multiplicativeWeights_aux_Resume.i data := by
  have a : multiplicativeWeights_aux_Fits id multiplicativeWeights_aux_src := ⟨multiplicativeWeights_aux_words,Small.budget fun _ _ h ↦ h⟩
  exact (a.pull multiplicativeWeights_aux_Resume.i).both
    (multiplicativeWeights_aux_Runs.small (i := multiplicativeWeights_aux_Resume.i) multiplicativeWeights_aux_requestFits.second).out

private theorem countRuns : multiplicativeWeights_aux_Runs multiplicativeWeights_aux_Resume.i data sourceCount (fun j ↦ .idx j.i.n) := by
  have n : Time size (fun j ↦ j.i.n) :=
    Small.base.mono fun j ↦ by unfold size multiplicativeWeights_aux_size; omega
  have fit : multiplicativeWeights_aux_Fits multiplicativeWeights_aux_Resume.i (fun j ↦ .idx j.i.n) := ⟨n.add (.const 1),.const 0⟩
  obtain ⟨t,run,ht,hb⟩ := multiplicativeWeights_aux_rawFits.second.comp
    (multiplicativeWeights_aux_rawFits.second.out.prim .len fit (fun _ ↦ rfl))
  refine ⟨t,fun j ↦ ?_,ht,hb⟩
  have h := run j
  generalize t j = cost at h ⊢
  cases h with
  | comp a b =>
    cases a with
    | rational a =>
      cases b with
      | rational b => exact .rational (.comp a b)

private theorem searchExec {j : MR} {v : Fin j.i.n} {t : Cost} {search : DijkstraCode}
    (h : search.Search j.i.group j.i.graph.D (multiplicativeWeights_aux_costs j.i j.L)
      (data j) v t (rowReply j v)) :
    Program.Exec (.comp (.code search.init)
      (.comp (.whileLoop (.code search.test) (.code search.update)) (.code search.project)))
        (.pair (data j) (.idx v.val)) t (rowReply j v) ∧ t.silent := by
  obtain ⟨r,paths,first,last,read,tests,steps,init,_,loop,stop,_,project,_,rfl⟩ := h
  refine ⟨.comp (.code init) (.comp ?_ (.code project)),?_⟩
  · exact .whileLoop (y := fun k ↦ .pair (.pair (data j) (.idx v.val))
      (pathTable j.i.group (paths k))) (a := tests) (b := steps)
      (fun i ↦ .code (loop i).1) (fun i ↦ .code (loop i).2.1) (.code stop)
  exact (Seed.Integral.noCalls init).join
    (((Cost.silent.many (fun i ↦ (Seed.Integral.noCalls (loop i).1).join
      (Seed.Integral.noCalls (loop i).2.1))).join (Seed.Integral.noCalls stop)).join
        (Seed.Integral.noCalls project))

private theorem multiplicativeWeights_aux_capacityTime : Time (fun j : MJ ↦ multiplicativeWeights_aux_binary j.1.i) multiplicativeWeights_aux_capacity := by
  have hn : Time (fun j : MJ ↦ multiplicativeWeights_aux_binary j.1.i) (fun j ↦ j.1.i.n) :=
    Small.base.mono fun j ↦ by unfold multiplicativeWeights_aux_binary; omega
  have hk : Time (fun j : MJ ↦ multiplicativeWeights_aux_binary j.1.i) (fun j ↦ j.1.i.k) :=
    Small.base.mono fun j ↦ by unfold multiplicativeWeights_aux_binary; omega
  exact hn.mul hk

private theorem multiplicativeWeights_aux_inputFits : Seed.Integral.Fits (fun j : MJ ↦ multiplicativeWeights_aux_binary j.1.i) sourceBudget multiplicativeWeights_aux_compact := by
  have hn : Time (fun j : MJ ↦ multiplicativeWeights_aux_binary j.1.i) (fun j ↦ j.1.i.n) :=
    Small.base.mono fun j ↦ by unfold multiplicativeWeights_aux_binary; omega
  exact ⟨WordCost.pair (multiplicativeWeights_aux_requestFits.1.pull Sigma.fst) (hn.mono fun j ↦ j.2.isLt),
    (multiplicativeWeights_aux_requestFits.2.pull Sigma.fst).max (.const 0)⟩

private theorem multiplicativeWeights_aux_stateFits {Ω : Type*} (j : Ω → MJ) (r : Ω → ℕ)
    (h : ∀ u, r u ≤ multiplicativeWeights_aux_capacity (j u)) :
    Seed.Integral.Fits (fun u ↦ multiplicativeWeights_aux_binary (j u).1.i) (fun u ↦ sourceBudget (j u))
      (fun u ↦ multiplicativeWeights_aux_compactState (j u) (r u)) := by
  have hm : Time (fun j : MJ ↦ multiplicativeWeights_aux_binary j.1.i) (fun j ↦ j.1.i.m) :=
    Small.base.mono fun j ↦ by unfold multiplicativeWeights_aux_binary; omega
  have hk : Time (fun j : MJ ↦ multiplicativeWeights_aux_binary j.1.i) (fun j ↦ j.1.i.k) :=
    Small.base.mono fun j ↦ by unfold multiplicativeWeights_aux_binary; omega
  have t := multiplicativeWeights_aux_capacityTime.pull j
  refine ⟨WordCost.pair (multiplicativeWeights_aux_inputFits.1.pull j) ?_, (multiplicativeWeights_aux_inputFits.2.pull j).max ?_⟩
  · have b := ((t.mul ((hm.mul hk).pull j)).add t).add (.const 1)
    refine WordCost.vec t (WordCost.pair (.const 1) ((b.pull Sigma.fst).mono fun i ↦ ?_))
    have p := (multiplicativeWeights_aux_length (multiplicativeWeights_aux_G (j i.1)) (multiplicativeWeights_aux_weight (j i.1)) (multiplicativeWeights_aux_source (j i.1))
      (r i.1) i.2).trans (h i.1)
    refine (Value.list_words (w := (j i.1).1.i.m * (j i.1).1.i.k) (fun a _ ↦ a.isLt)).trans ?_
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ p) p) _
  refine (Small.const 0).mono fun i ↦ Finset.sup_le fun _ _ ↦ ?_
  exact max_le le_rfl (Value.list_width fun _ _ ↦ le_rfl)

private theorem multiplicativeWeights_aux_argFits : multiplicativeWeights_aux_Fits multiplicativeWeights_aux_raw multiplicativeWeights_aux_input := by
  have n : Time sourceSize (fun j ↦ j.1.i.n) :=
    Small.base.mono fun j ↦ by unfold sourceSize size multiplicativeWeights_aux_size; omega
  exact (multiplicativeWeights_aux_rawFits.pull Sigma.fst).both ⟨n.mono fun j ↦ j.2.isLt,.const 0⟩

private theorem multiplicativeWeights_aux_prepare : ∃ q, multiplicativeWeights_aux_Runs multiplicativeWeights_aux_raw multiplicativeWeights_aux_input q multiplicativeWeights_aux_compact := by
  obtain ⟨_,cast⟩ := multiplicativeWeights_aux_castBudget
  have a := multiplicativeWeights_aux_argFits.first
  have b := (a.comp a.out.first).comp (cast.pull multiplicativeWeights_aux_raw)
  exact ⟨_,(b.pair (a.comp a.out.second)).pair multiplicativeWeights_aux_argFits.second⟩

private theorem multiplicativeWeights_aux_argState {Ω : Type*} (j : Ω → MJ) (r : Ω → ℕ)
    (h : ∀ u, r u ≤ multiplicativeWeights_aux_capacity (j u)) :
    multiplicativeWeights_aux_Fits (fun u ↦ multiplicativeWeights_aux_raw (j u)) (fun u ↦ multiplicativeWeights_aux_state (j u) (r u)) :=
  (multiplicativeWeights_aux_argFits.pull j).both (multiplicativeWeights_aux_Runs.small (i := fun u ↦ multiplicativeWeights_aux_raw (j u))
    (multiplicativeWeights_aux_stateFits j r h).second).out

private theorem multiplicativeWeights_aux_prepareState {Ω : Type*} (j : Ω → MJ) (r : Ω → ℕ)
    (h : ∀ u, r u ≤ multiplicativeWeights_aux_capacity (j u)) :
    ∃ q, multiplicativeWeights_aux_Runs (fun u ↦ multiplicativeWeights_aux_raw (j u)) (fun u ↦ multiplicativeWeights_aux_state (j u) (r u)) q
      (fun u ↦ multiplicativeWeights_aux_compactState (j u) (r u)) := by
  obtain ⟨_,pre⟩ := multiplicativeWeights_aux_prepare
  have fit := multiplicativeWeights_aux_argState j r h
  exact ⟨_,(fit.first.comp (pre.pull j)).pair fit.second⟩

private theorem multiplicativeWeights_aux_beginRuns : ∃ q, multiplicativeWeights_aux_Runs multiplicativeWeights_aux_raw multiplicativeWeights_aux_input q (fun j ↦ multiplicativeWeights_aux_state j 0) := by
  let E : Env MJ := ⟨fun _ ↦ silent,fun j ↦ multiplicativeWeights_aux_binary j.1.i,multiplicativeWeights_aux_compact,sourceBudget,
    multiplicativeWeights_aux_inputFits.1,multiplicativeWeights_aux_inputFits.2⟩
  have arg : Act E multiplicativeWeights_aux_compact := Act.arg _ rfl
  suffices Act E (fun j ↦ multiplicativeWeights_aux_encode (multiplicativeWeights_aux_A j 0)) by
    obtain ⟨_,code⟩ := this
    obtain ⟨_,pre⟩ := multiplicativeWeights_aux_prepare
    have identity := multiplicativeWeights_aux_argFits.first.pair multiplicativeWeights_aux_argFits.second
    exact ⟨_,identity.pair (pre.comp (multiplicativeWeights_aux_Runs.small code))⟩
  refine mapAct arg.fst.fst.fst arg fun D a ↦ ?_
  have graph := a.fst.fst.snd.snd.fst
  have group := testForFixedSubgroup_aux_Test.testForFixedSubgroup_aux_table graph.snd.snd.snd.fst
  have idx : SP D (fun j ↦ .idx (multiplicativeWeights_aux_source j).val) := group.snd.len.packIndex a.snd group.fst
  refine (graph.fst.mul group.snd.len).vec fun F l k ↦ ?_
  exact ((k.eqFin (idx.pull l)).both
    (Run.nil F fun u (e : Fin (u.1.1.i.m * u.1.1.i.k)) ↦ .idx e.val)).congr fun u ↦ by
      simp [multiplicativeWeights_aux_A,multiplicativeWeights_aux_search]; rfl

private abbrev multiplicativeWeights_aux_Visit := Steps (fun j : MJ ↦ multiplicativeWeights_aux_end j + 1)

private theorem multiplicativeWeights_aux_loopRuns :
    let R := fun q z ↦ multiplicativeWeights_aux_Runs (fun i : multiplicativeWeights_aux_Visit ↦ multiplicativeWeights_aux_raw i.1) (fun i ↦ multiplicativeWeights_aux_state i.1 i.2.val) q z
    (∃ q, R q (fun i ↦ .bit (decide (multiplicativeWeights_aux_busy i.1 i.2.val)))) ∧
    (∃ q, R q (fun i ↦ multiplicativeWeights_aux_state i.1 (i.2.val + 1))) := by
  let j := fun i : multiplicativeWeights_aux_Visit ↦ i.1
  let r := fun i : multiplicativeWeights_aux_Visit ↦ i.2.val
  have bound : ∀ i, r i ≤ multiplicativeWeights_aux_capacity (j i) :=
    fun i ↦ (Nat.le_of_lt_succ i.2.isLt).trans (multiplicativeWeights_aux_endLe _)
  have fit := multiplicativeWeights_aux_stateFits j r bound
  let E : Env multiplicativeWeights_aux_Visit := ⟨fun _ ↦ silent,fun i ↦ multiplicativeWeights_aux_binary i.1.1.i,
    fun i ↦ multiplicativeWeights_aux_compactState i.1 i.2.val,fun i ↦ sourceBudget i.1,fit.1,fit.2⟩
  have arg : Act E (fun i ↦ multiplicativeWeights_aux_compactState i.1 i.2.val) := Act.arg _ rfl
  have seed := arg.fst.fst.fst.fst
  obtain ⟨_,pre⟩ := multiplicativeWeights_aux_prepareState j r bound
  constructor
  · obtain ⟨_,code⟩ := mapAct seed arg fun D a ↦
      (multiplicativeWeights_aux_stepCodes j r a.fst.fst.fst.snd a.fst.fst.snd a.snd).1
    exact ⟨_,pre.comp (multiplicativeWeights_aux_Runs.small code)⟩
  obtain ⟨_,code⟩ := mapAct seed arg fun D a ↦
    (multiplicativeWeights_aux_stepCodes j r a.fst.fst.fst.snd a.fst.fst.snd a.snd).2
  exact ⟨_,(multiplicativeWeights_aux_argState j r bound).first.pair (pre.comp (multiplicativeWeights_aux_Runs.small code))⟩

private theorem multiplicativeWeights_aux_readRuns : ∃ q, multiplicativeWeights_aux_Runs multiplicativeWeights_aux_raw
    (fun j ↦ multiplicativeWeights_aux_state j (multiplicativeWeights_aux_end j)) q (fun j ↦ rowReply j.1 j.2) := by
  have fit := multiplicativeWeights_aux_stateFits id multiplicativeWeights_aux_end multiplicativeWeights_aux_endLe
  let E : Env MJ := ⟨fun _ ↦ silent,fun j ↦ multiplicativeWeights_aux_binary j.1.i,fun j ↦ multiplicativeWeights_aux_compactState j (multiplicativeWeights_aux_end j),
    sourceBudget,fit.1,fit.2⟩
  have arg : Act E (fun j ↦ multiplicativeWeights_aux_compactState j (multiplicativeWeights_aux_end j)) := Act.arg _ rfl
  suffices Act E (fun j ↦ rowReply j.1 j.2) by
    obtain ⟨_,code⟩ := this
    obtain ⟨_,pre⟩ := multiplicativeWeights_aux_prepareState id multiplicativeWeights_aux_end multiplicativeWeights_aux_endLe
    exact ⟨_,pre.comp (multiplicativeWeights_aux_Runs.small code)⟩
  refine mapAct arg.fst.fst.fst.fst arg fun D a ↦ ?_
  apply multiplicativeWeights_aux_projectCode (j := Sigma.fst) (v := Sigma.snd) a.fst.fst.fst.snd _ a.fst.snd
  exact a.snd.congr fun j ↦ congrArg multiplicativeWeights_aux_encode (multiplicativeWeights_aux_same j).symm

private theorem rowEq (j : MR) (v : Fin j.i.n) :
    Value.vec j.i.k (multiplicativeWeights_aux_row j v) = pathRow j.i.group (j.paths v) v := by
  refine Value.vec_eq rfl fun k k' eq ↦ ?_
  obtain rfl := Fin.ext eq
  unfold multiplicativeWeights_aux_row multiplicativeWeights_aux_cell
  cases j.paths v (v,j.i.group k) <;> rfl

private theorem searches :
    ∃ (search : DijkstraCode) (t : Source → Cost),
      (∀ u, search.Search u.1.i.group u.1.i.graph.D
        (multiplicativeWeights_aux_costs u.1.i u.1.L) (data u.1) u.2 (t u) (rowReply u.1 u.2)) ∧
      Time sourceSize (fun u ↦ (t u).time) ∧ Small (fun u : Source ↦ multiplicativeWeights_aux_bin u.1) sourceBudget (fun u ↦ (t u).bits) := by
  obtain ⟨init,first,initExec,initTime,initBits⟩ := multiplicativeWeights_aux_beginRuns
  obtain ⟨⟨test,testCost,testExec,testTime,testBits⟩,⟨update,updateCost,updateExec,updateTime,updateBits⟩⟩ :=
    multiplicativeWeights_aux_loopRuns
  obtain ⟨project,read,projectExec,readTime,readBits⟩ := multiplicativeWeights_aux_readRuns
  let embed (u : Steps multiplicativeWeights_aux_end) : multiplicativeWeights_aux_Visit := ⟨u.1,u.2.castSucc⟩
  let stop (u : Source) : multiplicativeWeights_aux_Visit := ⟨u,Fin.last (multiplicativeWeights_aux_end u)⟩
  let loopCost (u : Source) (i : Fin (multiplicativeWeights_aux_end u)) :=
    (testCost (embed ⟨u,i⟩)).join (updateCost (embed ⟨u,i⟩))
  let total (u : Source) :=
    (first u).join (((Cost.many (loopCost u)).join (testCost (stop u))).join (read u))
  have ht : Time sourceSize multiplicativeWeights_aux_end :=
    (multiplicativeWeights_aux_widen (i := multiplicativeWeights_aux_raw) multiplicativeWeights_aux_capacityTime).mono multiplicativeWeights_aux_endLe
  have loopTime : Time sourceSize (fun u ↦ (Cost.many (loopCost u)).time) :=
    (Small.sum (f := fun u i ↦ (loopCost u i).time)
      (((testTime.add updateTime).add (.const 1)).pull embed) ht).add ((ht.add (.const 1)).pow 2)
  have loopBits : Small (fun u : Source ↦ multiplicativeWeights_aux_bin u.1) sourceBudget (fun u ↦ (Cost.many (loopCost u)).bits) :=
    Small.sup (f := fun u i ↦ (loopCost u i).bits) ((testBits.max updateBits).pull embed)
  refine ⟨⟨init,test,update,project⟩,total,?_,?_,?_⟩
  · intro u
    have hin := initExec u
    have hout := projectExec u
    have hend := testExec (stop u)
    change IExec test (multiplicativeWeights_aux_state u (multiplicativeWeights_aux_end u))
      (testCost (stop u)) (.bit (decide (multiplicativeWeights_aux_busy u (multiplicativeWeights_aux_end u)))) at hend
    simp only [multiplicativeWeights_aux_stateEq] at hin hout
    rw [multiplicativeWeights_aux_stateEq,decide_eq_false (multiplicativeWeights_aux_atEnd u)] at hend
    have final : multiplicativeWeights_aux_paths u (multiplicativeWeights_aux_end u) =
        (multiplicativeWeights_aux_fixed u.1.i u.1.L u.1.le u.1.inv).paths u.2 := by
      unfold multiplicativeWeights_aux_paths
      rw [← multiplicativeWeights_aux_same]
      rfl
    refine ⟨multiplicativeWeights_aux_end u,multiplicativeWeights_aux_paths u,first u,
      testCost (stop u),read u,fun i ↦ testCost (embed ⟨u,i⟩),fun i ↦ updateCost (embed ⟨u,i⟩),
      hin,multiplicativeWeights_aux_origin u,?_,hend,?_,hout,?_,rfl⟩
    · intro i
      have htest := testExec (embed ⟨u,i⟩)
      have hstep := updateExec (embed ⟨u,i⟩)
      change IExec test (multiplicativeWeights_aux_state u i.val) (testCost (embed ⟨u,i⟩))
        (.bit (decide (multiplicativeWeights_aux_busy u i.val))) at htest
      rw [multiplicativeWeights_aux_stateEq,decide_eq_true (multiplicativeWeights_aux_before u i.isLt)] at htest
      simp only [multiplicativeWeights_aux_stateEq] at hstep
      exact ⟨htest,hstep,multiplicativeWeights_aux_moves u i⟩
    · rw [final]
      exact ((multiplicativeWeights_aux_fixed u.1.i u.1.L u.1.le u.1.inv).run u.2).2
    rw [final]
    exact rowEq (multiplicativeWeights_aux_fixed u.1.i u.1.L u.1.le u.1.inv) u.2
  · exact (initTime.add ((((loopTime.add (testTime.pull stop)).add (.const 1)).add readTime).add
      (.const 1))).add (.const 1)
  exact initBits.max ((loopBits.max (testBits.pull stop)).max readBits)

end multiplicativeWeights_aux_Dijkstra

private def multiplicativeWeights_aux_implementsBinary (search : DijkstraCode) (l f : ℕ) :=
  ∀ i : MI, ∀ req, multiplicativeWeights_aux_reachable i req →
    improvementStep_aux_solverWorks (dijkstraSearches search) (multiplicativeWeights_aux_src i)
      (multiplicativeWeights_aux_oracle i)
      (search.Round i.group i.graph.D i.graph.price.val (i.a.val 0) (multiplicativeWeights_aux_src i))
      ((multiplicativeWeights_aux_size i + 2)^l)
      ((multiplicativeWeights_aux_binary i + (multiplicativeWeights_aux_src i).width + 2)^f) req

open multiplicativeWeights_aux_Dijkstra in
private theorem multiplicativeWeights_aux_implementedBinary :
    ∃ search d e, multiplicativeWeights_aux_implementsBinary search d e := by
  have hn : Time size (fun j ↦ j.i.n) := countRuns.out.1.mono fun _ ↦ Nat.le_succ _
  obtain ⟨search,t,rows,ht,hb⟩ := searches
  obtain ⟨s,len,st,sb⟩ := countRuns
  have mt : Time size (fun j ↦ (Cost.many (fun v ↦ t ⟨j,v⟩)).time) :=
    (Small.sum (f := fun j v ↦ (t ⟨j,v⟩).time) ht hn).add ((hn.add (.const 1)).pow 2)
  have mb : Small multiplicativeWeights_aux_bin budget (fun j ↦ (Cost.many (fun v ↦ t ⟨j,v⟩)).bits) :=
    Small.sup (f := fun j v ↦ (t ⟨j,v⟩).bits) hb
  obtain ⟨d,hd⟩ := Time.bound ((st.add mt).add (.const 1))
  obtain ⟨e,he⟩ := sb.max mb
  refine ⟨search,d,e,?_⟩
  rintro i _ ⟨L,lt,inv,rfl⟩
  let j := multiplicativeWeights_aux_fixed i L lt inv
  let c := fun v : Fin j.i.n ↦ t ⟨j,v⟩
  have each (v : Fin j.i.n) := searchExec (j := j) (v := v) (rows ⟨j,v⟩)
  have b := Seed.Euclidean.integer_sized (len j)
  refine ⟨(s j).join (.many c),multiplicativeWeights_aux_reply j,?_,?_,hd j,
    he j (multiplicativeWeights_aux_src j.i).width le_rfl,?_,?_,?_,?_,?_⟩
  · exact Program.Exec.tab (b := c) (y := rowReply j) (.code (len j)) (fun v ↦ (each v).1)
  · exact (Seed.Integral.noCalls (len j)).join (Cost.silent.many fun v ↦ (each v).2)
  · exact b.2.1.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  · exact b.2.2.1.trans (le_max_left ..)
  · rw [multiplicativeWeights_aux_replyWidth]
    exact Nat.zero_le _
  · change multiplicativeWeights_aux_oracle j.i (request j) _ (multiplicativeWeights_aux_reply j)
    refine ⟨rfl,multiplicativeWeights_aux_price j.i j.L,j.paths,rfl,
      (multiplicativeWeights_aux_budget j.i.graph.D (4*j.i.P)
        (multiplicativeWeights_aux_log j.i j.L)).1,j.run,?_⟩
    refine Value.vec_eq rfl fun v v' eq ↦ ?_
    obtain rfl := Fin.ext eq
    exact rowEq j v
  exact ⟨multiplicativeWeights_aux_price i L,s j,c,rowReply j,rfl,len j,fun v ↦ rows ⟨j,v⟩,rfl,rfl⟩

private theorem multiplicativeWeights_aux_finish :
    ∃ (q : ICode) (search : DijkstraCode) (d e : ℕ), ∀ i : MI,
      let post := fun (t : Cost) out ↦
        t.time ≤ (multiplicativeWeights_aux_size i+2)^d ∧ t.bits ≤ (i.n+i.m+i.k+i.P.size+(multiplicativeWeights_aux_src i).width+2)^e ∧ multiplicativeWeights_aux_accept i out
      chargedStages q (dijkstraSearches search) (multiplicativeWeights_aux_src i) (multiplicativeWeights_aux_oracle i)
        (fun request t reply ↦ t.time ≤ (multiplicativeWeights_aux_size i+2)^d ∧
          t.bits ≤ (i.n+i.m+i.k+i.P.size+(multiplicativeWeights_aux_src i).width+2)^e ∧
          search.Round i.group i.graph.D i.graph.price.val (i.a.val 0)
            (multiplicativeWeights_aux_src i) request t reply)
        (multiplicativeWeights_aux_advanceRound i)
        (roundResult i.P) (multiplicativeWeights_aux_limit i) (.search []) (multiplicativeWeights_aux_src i) post post := by
  obtain ⟨search,l,f,solver⟩ := multiplicativeWeights_aux_implementedBinary
  obtain ⟨q,d,e,ep,first,resume⟩ := multiplicativeWeights_aux_controllers
  obtain ⟨D,bd⟩ := improvementStep_aux_time multiplicativeWeights_aux_limitTime d
  obtain ⟨D',bt⟩ := improvementStep_aux_chargedTime multiplicativeWeights_aux_limitTime D l
  let work := max D (max D' l)
  let width := max e f
  refine ⟨q,search,work,width,fun i ↦ ?_⟩
  have init : multiplicativeWeights_aux_inv i [] := by
    refine ⟨by simp,?_⟩
    have empty (v : Fin i.n) : multiplicativeWeights_aux_occ i.graph.D (multiplicativeWeights_aux_log i []) v = 0 :=
      card_eq_zero.mpr (eq_empty_of_forall_notMem fun j ↦ Fin.elim0 j)
    simp [multiplicativeWeights_aux_total,multiplicativeWeights_aux_u,empty]
  obtain ⟨_,p,hv,hr⟩ := multiplicativeWeights_aux_proof ep resume i (multiplicativeWeights_aux_limit i) [] init (by simp) _ (first i)
  let check := fun request (t : Cost) reply ↦
    t.time ≤ (multiplicativeWeights_aux_size i+2)^work ∧ t.bits ≤ (multiplicativeWeights_aux_binary i+(multiplicativeWeights_aux_src i).width+2)^width ∧
    search.Round i.group i.graph.D i.graph.price.val (i.a.val 0) (multiplicativeWeights_aux_src i) request t reply
  have runs : ∀ req, multiplicativeWeights_aux_reachable i req →
      improvementStep_aux_solverWorks (dijkstraSearches search) (multiplicativeWeights_aux_src i) (multiplicativeWeights_aux_oracle i) check
        ((multiplicativeWeights_aux_size i+2)^l) ((multiplicativeWeights_aux_binary i+(multiplicativeWeights_aux_src i).width+2)^f) req := by
    intro req ok
    obtain ⟨t,y,run,quiet,ht,hb,xw,xb,yb,hy,trace⟩ := solver i req ok
    exact ⟨t,y,run,quiet,ht,hb,xw,xb,yb,hy,
      ht.trans (Nat.pow_le_pow_right (by omega) (by unfold work; omega)),
      hb.trans (Nat.pow_le_pow_right (by omega) (le_max_right ..)),trace⟩
  obtain ⟨valid,served,charged⟩ :=
    improvementStep_aux_chargePlan (solve := multiplicativeWeights_aux_oracle i) (fun _ _ _ h ↦ h.1) runs hv hr
  refine ⟨p,valid,improvementStep_aux_mono hr ?_,served,improvementStep_aux_mono charged ?_⟩
  · rintro t out ⟨time,bits,seen,h⟩
    simp only [seen trivial,max_self,add_zero] at bits
    exact ⟨(time.trans (bd i)).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)),
      bits.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)),h⟩
  rintro t out ⟨a,⟨time,bits,seen,h⟩,ht,hb,_,_⟩
  simp only [seen trivial,max_self,add_zero] at bits
  have bound := ht.trans ((Nat.add_le_add_right (time.trans (bd i)) _).trans (bt i))
  exact ⟨bound.trans (Nat.pow_le_pow_right (by omega) (by unfold work; omega)),
    hb.trans (max_le (bits.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
      (Nat.pow_le_pow_right (by omega) (le_max_right ..))),h⟩

end

/-- Lemma M.5 (Multiplicative weights). Return nonnegative vertex lengths of sum at most 4Π
that give every simple cycle of nonzero label length at least one, or return 4Πn simple cycles
of nonzero label, each of original weight below a₀. Counting repetitions, each vertex occurs
fewer than 3n times. Each of at most 4Πn rounds runs n Dijkstra searches on Γ̃. The bounds cover
the controller and each reachable round for any tie breaking, and the full run with the fixed
search program. The input gives Π as an index, the graph with rational weights, the group table
and the rational scale a₀. Here m counts arcs and k is the group order. The work bound uses Π
and the register width bound uses its binary length. -/
theorem multiplicativeWeights :
    ∃ (program : ICode) (search : DijkstraCode) (d e : ℕ), ∀ (g «Π» : ℕ), 1 ≤ «Π» →
      ∀ {n m k : ℕ} (G : Type) [AddCommGroup G] (group : Fin k ≃ G),
        k ≤ g → ∀ (Γ : NetworkOpt.PricedGraph G n m) (a₀ : IP.Fractions 1),
          Γ.D.Loopless → 0 ≤ Γ.price.val → 0 < a₀.val 0 →
          let input := start (.pair (.idx «Π») (.pair (.pricedGraph group Γ) (.fractions a₀)))
          let s := n + m + k + «Π»
          let post := fun (t : Cost) out ↦
            t.time ≤ (s + 2)^d ∧ t.bits ≤ (n + m + k + «Π».size + input.width + 2)^e ∧
            WeightsReply Γ.D Γ.price.val (a₀.val 0) «Π» out
          -- Only y varies. Each round also needs the graph, weights, table and scale in `input`.
          -- The first `post` covers the controller for all legal replies. The second also charges
          -- the fixed search on its own run. Replies carry only bits and arc indices, so their
          -- register width is zero, but `Cost.answer` still charges for their words.
          chargedStages program (dijkstraSearches search) input
            (dijkstraRound group Γ.D Γ.price.val (a₀.val 0))
            (fun request t reply ↦
              t.time ≤ (s + 2)^d ∧ t.bits ≤ (n + m + k + «Π».size + input.width + 2)^e ∧
              search.Round group Γ.D Γ.price.val (a₀.val 0) input request t reply)
            (roundStep group Γ.D Γ.price.val (a₀.val 0) «Π») (roundResult «Π»)
            (4 * «Π» * n) (.search []) input post post := by
  obtain ⟨q,search,d,e,run⟩ := multiplicativeWeights_aux_finish
  exact ⟨q,search,d,e,fun _ P hp {n m k} G inst group _ Γ a _ hw ha ↦
    run ⟨n,m,k,P,G,inst,group,Γ,a,hp,hw,ha⟩⟩

end GroupOptimization.DeltaModularIP
end
