import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Characters
import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.AnchoredFencesHelpers
import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.Damage
import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.Marking

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Fence
open GainGraphs hiding Character

/-! ## Statements -/

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

open SignedGraph
open scoped Classical

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

private theorem returnNetwork_aux_cut {B : Buffers p r} (valid : O.Valid B w) (F : Alternating Ξ r w) :
    Nonempty (Cut F O) := by
  obtain ⟨a,_,b,c,_,_⟩ := valid
  have pos : 0 < p.cL := by unfold Parameters.cL; omega
  have step (z : Port O w) :
      ∃ d : Gap .fence r w, d.src.2 = z.2.val ∧ O.Link d ∧ (d.src ∈ O.cells r w ↔ z.1 = .A) := by
    obtain ⟨_|_,j,hj⟩ := z
    · let u : Cell r w := (⟨O.i₁-1,by omega⟩,j)
      let v : Cell r w := (⟨O.i₁,by omega⟩,j)
      have h : Down .fence u v := ⟨rfl,.inl (Nat.sub_add_cancel (by omega))⟩
      have m : u ∈ O.cells r w := ⟨⟨by simp [u]; omega,by simp [u]; omega⟩,hj⟩
      exact ⟨⟨u,v,.inr h⟩,rfl,⟨h,.inl ⟨m,fun t ↦ (lt_irrefl O.i₁) t.1.2⟩⟩,
        fun _ ↦ rfl,fun _ ↦ m⟩
    · let u : Cell r w := (⟨O.i₀-1,by omega⟩,j)
      let v : Cell r w := (⟨O.i₀,by omega⟩,j)
      have h : Down .fence u v := ⟨rfl,.inl (Nat.sub_add_cancel (by omega))⟩
      have m : u ∉ O.cells r w := fun t ↦ (Nat.sub_lt (by omega : 0 < O.i₀) Nat.one_pos).not_ge t.1.1
      exact ⟨⟨u,v,.inr h⟩,rfl,⟨h,.inr ⟨m,⟨⟨le_rfl,show O.i₀ < O.i₁ by omega⟩,hj⟩⟩⟩,
        fun t ↦ (m t).elim,fun e ↦ nomatch e⟩
  choose d hd h using step
  have arc (z) := List.exists_mem_of_ne_nil _ (F.links (d z)).2.1
  choose f hf using arc
  exact ⟨d,hd,h,f,hf⟩

private theorem returnNetwork_aux_arcs {a b : E × Bool} (ha : a ∈ Ξ.arcs) (hb : b ∈ Ξ.arcs)
    (e : a.1 = b.1) : a = b := by
  obtain ⟨i,_|_⟩ := a <;> obtain ⟨j,_|_⟩ := b <;> change i = j at e <;> subst j
  · rfl
  · have h : (H.right i,H.ε' i) = (H.right i,-H.ε' i) :=
      Ξ.one (Ξ.ends _ ha).1 (Ξ.ends _ hb).2 rfl
    have he := (Prod.mk.inj h).2
    rcases Int.units_eq_one_or (H.ε' i) with s|s <;> simp [s] at he
  · have h : (H.left i,H.ε i) = (H.left i,-H.ε i) :=
      Ξ.one (Ξ.ends _ ha).1 (Ξ.ends _ hb).2 rfl
    have he := (Prod.mk.inj h).2
    rcases Int.units_eq_one_or (H.ε i) with s|s <;> simp [s] at he
  · rfl

private theorem returnNetwork_aux_verts {x y : State V} {L : List (E × Bool)} (h : Follows (cover H) x L y) :
    L.map (cover H).tail ++ [y] = x :: L.map (cover H).head := by
  induction L generalizing x with
  | nil => obtain rfl : x = y := h; rfl
  | cons a L ih => simp [h.1,ih h.2]

private theorem returnNetwork_aux_ends {P : ArcPath (cover H)} {a : E × Bool} (ha : a ∈ P.arcs) :
    (cover H).tail a ∈ sites P ∧ (cover H).head a ∈ sites P ∧
    (cover H).tail a ≠ P.finish ∧ (cover H).head a ≠ P.start := by
  have ht := List.mem_map_of_mem (f := (cover H).tail) ha
  have hh := List.mem_map_of_mem (f := (cover H).head) ha
  have nd := P.simple
  change (P.start :: P.arcs.map (cover H).head).Nodup at nd
  have e := returnNetwork_aux_verts P.follows
  refine ⟨?_,List.mem_cons_of_mem _ hh,?_,fun eq ↦ (List.nodup_cons.mp nd).1 (eq ▸ hh)⟩
  · change _ ∈ P.start :: P.arcs.map (cover H).head
    rw [← e]
    exact List.mem_append_left _ ht
  · rw [← e] at nd
    exact fun eq ↦ (List.nodup_append.mp nd).2.2 _ ht _ List.mem_cons_self eq

private theorem returnNetwork_aux_gapEnds {d : Gap .fence r w} {a : E × Bool} (ha : a ∈ (F.gap d).arcs) :
    ((cover H).tail a = (F.ξ d.src).finish ∨ (cover H).tail a ∈ interior (F.gap d)) ∧
    ((cover H).head a = (F.ξ d.dst).start ∨ (cover H).head a ∈ interior (F.gap d)) := by
  obtain ⟨s,t,f,g⟩ := returnNetwork_aux_ends ha
  rw [← (F.links d).2.2.1,← (F.links d).2.2.2]
  constructor
  · exact or_iff_not_imp_left.mpr fun h ↦ ⟨s,by simp [h,f]⟩
  · exact or_iff_not_imp_left.mpr fun h ↦ ⟨t,by simp [h,g]⟩

private theorem returnNetwork_aux_gapUnique {d e : Gap .fence r w} {a : E × Bool}
    (ha : a ∈ (F.gap d).arcs) (hb : a ∈ (F.gap e).arcs) : d = e := by
  by_contra ne
  have same {x : State V} {u v : Cell r w} (s : x ∈ sites (F.ξ u) ∨ x ∈ interior (F.gap d))
      (t : x ∈ sites (F.ξ v) ∨ x ∈ interior (F.gap e)) : u = v := by
    by_contra diff
    rcases s with s|s <;> rcases t with t|t
    · exact Set.disjoint_left.mp (F.apart diff) s t
    · exact Set.disjoint_left.mp (F.fresh _ _) t s
    · exact Set.disjoint_left.mp (F.fresh _ _) s t
    · exact Set.disjoint_left.mp (F.separate ne) s t
  obtain ⟨s,t⟩ := returnNetwork_aux_gapEnds ha
  obtain ⟨u,v⟩ := returnNetwork_aux_gapEnds hb
  have x : d.src = e.src := by
    apply same (x := (cover H).tail a)
    · rcases s with s|s
      · rw [s]; exact .inl (marking_aux_finish _)
      · exact .inr s
    · rcases u with u|u
      · rw [u]; exact .inl (marking_aux_finish _)
      · exact .inr u
  have y : d.dst = e.dst := by
    apply same (x := (cover H).head a)
    · rcases t with t|t
      · rw [t]; exact .inl List.mem_cons_self
      · exact .inr t
    · rcases v with v|v
      · rw [v]; exact .inl List.mem_cons_self
      · exact .inr v
  cases d; cases e
  exact ne (Gap.mk.injEq .. |>.mpr ⟨x,y⟩)

private theorem returnNetwork_aux_inj (C : Cut F O) : Function.Injective (fun z ↦ (C.arc z).1) := by
  intro z t h
  have e := returnNetwork_aux_arcs ((F.links (C.link z)).1.2 _ (C.chosen z))
    ((F.links (C.link t)).1.2 _ (C.chosen t)) h
  have eq := returnNetwork_aux_gapUnique (C.chosen z) (show C.arc z ∈ (F.gap (C.link t)).arcs by rw [e]; exact C.chosen t)
  refine Prod.ext ?_ (Subtype.ext ((C.column z).symm.trans (eq.symm ▸ C.column t)))
  have sides := (C.side z).2
  rw [eq,(C.side t).2] at sides
  cases hz : z.1 <;> cases ht : t.1 <;> simp_all

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

variable [DecidableEq E] [DecidableEq V]

private def returnNetwork_aux_paired (C : Cut F O) (S : Finset C.Edge) :=
  ∀ z, Sum.inr (z,false) ∈ S ↔ Sum.inr (z,true) ∈ S

omit [DecidableEq V] in
private theorem returnNetwork_aux_fiber {S : Finset C.Edge} (both : returnNetwork_aux_paired C S) {e : E}
    (he : e ∈ S.image C.original) :
    (∃ a : {e // C.Keep e}, e = a.val ∧ {i ∈ S | C.original i = e} = {Sum.inl a}) ∨
    ∃ z, e = (C.arc z).1 ∧ {i ∈ S | C.original i = e} = {Sum.inr (z,false),Sum.inr (z,true)} := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  rcases i with a|⟨z,b⟩
  · refine .inl ⟨a,rfl,?_⟩
    ext x
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨_,e⟩
      rcases x with t|⟨t,c⟩
      · exact congrArg Sum.inl (Subtype.ext e)
      · exact (a.property.1 t e).elim
    · rintro rfl
      exact ⟨hi,rfl⟩
  · refine .inr ⟨z,rfl,?_⟩
    have hs : Sum.inr (z,false) ∈ S ∧ Sum.inr (z,true) ∈ S := by
      cases b
      · exact ⟨hi,(both z).mp hi⟩
      · exact ⟨(both z).mpr hi,hi⟩
    ext x
    rw [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨_,e⟩
      rcases x with a|⟨t,c⟩
      · exact (a.property.1 z e.symm).elim
      · obtain rfl := returnNetwork_aux_inj C (show (C.arc t).1 = (C.arc z).1 from e)
        cases c
        · exact .inl rfl
        · exact .inr rfl
    · rintro (rfl|rfl)
      · exact ⟨hs.1,rfl⟩
      · exact ⟨hs.2,rfl⟩

omit [Fintype G] in
private theorem returnNetwork_aux_word {γ : E → G} (zero : ZeroLabel F γ)
    (C : Cut F O) (S : Finset C.Edge) (word : C.hat.Word S) :
    returnNetwork_aux_paired C S ∧ H.Word (S.image C.original) ∧
      (∑ e ∈ S.image C.original, γ e) = ∑ e ∈ S, C.hatLabel γ e := by
  have both : returnNetwork_aux_paired C S := by
    intro z
    have test (e : C.Edge) : C.hat.incidence (.inr z) e =
        (if Sum.inr (z,false) = e then 1 else 0) - (if Sum.inr (z,true) = e then 1 else 0) := by
      rcases e with a|⟨t,_|_⟩ <;> simp [incidence,Cut.hat]
      split <;> simp
    have h := word.2 (.inr z)
    simp only [test,sum_sub_distrib,sum_ite_eq] at h
    by_cases a : Sum.inr (z,false) ∈ S <;> by_cases b : Sum.inr (z,true) ∈ S <;>
      simp [a,b] at h ⊢
  have maps : ∀ i ∈ S, C.original i ∈ S.image C.original := fun _ h ↦ mem_image_of_mem _ h
  refine ⟨both,⟨word.1.image _,?_⟩,?_⟩
  · intro v
    rw [← word.2 (.inl v),← sum_fiberwise_of_maps_to maps (C.hat.incidence (.inl v))]
    apply sum_congr rfl
    intro e he
    rcases returnNetwork_aux_fiber both he with ⟨a,rfl,h⟩|⟨z,rfl,h⟩
    · rw [h,sum_singleton]
      simp [incidence,Cut.hat]
    · rw [h,sum_insert (by simp),sum_singleton]
      cases eq : C.arc z with
      | mk e b =>
        cases b <;> simp [incidence,Cut.hat,cover,SignedCycles.cover,eq]
        exact add_comm ..
  · rw [← sum_fiberwise_of_maps_to maps (C.hatLabel γ)]
    apply sum_congr rfl
    intro e he
    rcases returnNetwork_aux_fiber both he with ⟨a,rfl,h⟩|⟨z,rfl,h⟩
    · rw [h,sum_singleton]; rfl
    · have hz := zero (C.arc z) (.inr ⟨_,trivial,trivial,C.chosen z⟩)
      rw [h,sum_insert (by simp),sum_singleton,hz]
      exact (zero_add _).symm

omit [DecidableEq V] in
private theorem returnNetwork_aux_sign {S : Finset C.Edge} (both : returnNetwork_aux_paired C S) :
    (∏ e ∈ S.image C.original, H.σ e) = ∏ e ∈ S, C.hat.σ e := by
  have maps : ∀ i ∈ S, C.original i ∈ S.image C.original := fun _ h ↦ mem_image_of_mem _ h
  rw [← prod_fiberwise_of_maps_to maps C.hat.σ]
  apply prod_congr rfl
  intro e he
  rcases returnNetwork_aux_fiber both he with ⟨a,rfl,h⟩|⟨z,rfl,h⟩
  · rw [h,prod_singleton]; rfl
  · rw [h,prod_insert (by simp),prod_singleton]
    cases eq : C.arc z with
    | mk e b =>
      cases b <;> simp [σ,Cut.hat,cover,SignedCycles.cover,eq,mul_comm]

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

private theorem returnNetwork_aux_next {m : ℕ} (i : Fin m) :
    ((next i).val = i.val+1 ∧ i.val+1 < m) ∨ ((next i).val = 0 ∧ i.val+1 = m) := by
  by_cases h : i.val+1 < m
  · exact .inl ⟨Nat.mod_eq_of_lt h,h⟩
  · have e : i.val+1 = m := by omega
    exact .inr ⟨by simp [next,e],e⟩

private theorem returnNetwork_aux_nextInj {m : ℕ} : Function.Injective (@next m) := by
  intro i j e
  rcases returnNetwork_aux_next i with h|h <;> rcases returnNetwork_aux_next j with k|k <;> omega

private theorem returnNetwork_aux_nextOnto {m : ℕ} : Function.Surjective (@next m) :=
  Finite.surjective_of_injective returnNetwork_aux_nextInj

private def returnNetwork_aux_rank {m : ℕ} (i j : Fin m) :=
  if i < j then j.val else m+j.val

private theorem returnNetwork_aux_min {n m : ℕ} (f : Fin m ↪o Fin n) (i j : Fin m) :
    returnNetwork_aux_rank (f i) (f (next i)) ≤ returnNetwork_aux_rank (f i) (f j) := by
  unfold returnNetwork_aux_rank
  simp only [OrderEmbedding.lt_iff_lt]
  have le (k l : Fin m) (h : k ≤ l) : (f k).val ≤ (f l).val := f.monotone h
  rcases returnNetwork_aux_next i with h|h
  · have a : i < next i := by omega
    rw [ite_eq_left a]
    split
    · exact le _ _ (by omega)
    · omega
  · rw [ite_eq_right (show ¬i < next i by omega),ite_eq_right (show ¬i < j by omega)]
    exact Nat.add_le_add_left (le _ _ (by omega)) _

private theorem returnNetwork_aux_nextOne {n m : ℕ} (f : Fin m ↪o Fin n) (i : Fin m)
    (h : next (f i) ∈ Set.range f) : f (next i) = next (f i) := by
  obtain ⟨j,h⟩ := h
  have s := returnNetwork_aux_min f i j
  rw [h] at s
  unfold returnNetwork_aux_rank at s
  rcases returnNetwork_aux_next (f i) with a|a <;> split_ifs at s <;> omega

private theorem returnNetwork_aux_nextTwo {n m : ℕ} (f : Fin m ↪o Fin n) (i : Fin m)
    (q : next (f i) ∉ Set.range f) (h : next (next (f i)) ∈ Set.range f) :
    f (next i) = next (next (f i)) := by
  obtain ⟨j,h⟩ := h
  have s := returnNetwork_aux_min f i j
  rw [h] at s
  have ne : f (next i) ≠ next (f i) := fun e ↦ q ⟨_,e⟩
  have ne' : f i ≠ next (f i) := fun e ↦ q ⟨_,e⟩
  unfold returnNetwork_aux_rank at s
  rcases returnNetwork_aux_next (f i) with a|a <;> rcases returnNetwork_aux_next (next (f i)) with b|b <;>
    split_ifs at s <;> omega

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

private def returnNetwork_aux_tip (C : Cut F O) (z : Port O w) (b : Bool) : V :=
  if b then ((cover H).head (C.arc z)).1 else ((cover H).tail (C.arc z)).1

private theorem returnNetwork_aux_tipJoin (C : Cut F O) (z : Port O w) (b : Bool) :
    H.Joins (C.arc z).1 (returnNetwork_aux_tip C z b) (returnNetwork_aux_tip C z (!b)) := by
  unfold returnNetwork_aux_tip
  cases e : C.arc z with
  | mk i d => cases b <;> cases d <;> simp [Joins,cover,SignedCycles.cover]

private theorem returnNetwork_aux_at {e : C.Edge} {x : V ⊕ Port O w} {z : Port O w}
    (h : C.hat.Joins e x (.inr z)) :
    ∃ b, e = .inr (z,b) ∧ x = .inl (returnNetwork_aux_tip C z b) := by
  rcases e with e|⟨t,_|_⟩
  · simp [Joins,Cut.hat] at h
  · simp [Joins,Cut.hat] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨false,rfl,rfl⟩
  · simp [Joins,Cut.hat] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨true,rfl,rfl⟩

private theorem returnNetwork_aux_turn (D : C.hat.Cycle) {i : Fin D.length} {z : Port O w}
    (h : D.vertex (next i) = .inr z) :
    ∃ b, D.edge i = .inr (z,b) ∧ D.vertex i = .inl (returnNetwork_aux_tip C z b) ∧
      D.edge (next i) = .inr (z,!b) ∧ D.vertex (next (next i)) = .inl (returnNetwork_aux_tip C z (!b)) := by
  have a := D.follows i
  have t := D.follows (next i)
  rw [h] at a t
  obtain ⟨b,hb,x⟩ := returnNetwork_aux_at (C := C) a
  obtain ⟨c,hc,y⟩ := returnNetwork_aux_at (C := C) (e := D.edge (next i))
    (x := D.vertex (next (next i))) (z := z) (Or.symm t)
  have diff : b ≠ c := by
    intro eq
    subst c
    have e := D.edge.injective (hb.trans hc.symm)
    rw [← e,x] at h
    cases h
  have eq : c = !b := by revert diff; cases b <;> cases c <;> decide
  subst c
  exact ⟨b,hb,x,hc,y⟩

private theorem returnNetwork_aux_old {e : C.Edge} {v v' : V}
    (h : C.hat.Joins e (.inl v) (.inl v')) : H.Joins (C.original e) v v' := by
  rcases e with e|⟨z,_|_⟩ <;> simp [Joins,Cut.hat,Cut.original] at h ⊢
  exact h

private theorem returnNetwork_aux_port {D : C.hat.Cycle} {i : Fin D.length} {z : Port O w} {b : Bool}
    (e : D.edge i = .inr (z,b)) : D.vertex i = .inr z ∨ D.vertex (next i) = .inr z := by
  have h := D.follows i
  rw [e] at h
  cases b <;> simp only [Joins,Cut.hat] at h
  · exact h.elim (fun k ↦ .inr k.2.symm) (fun k ↦ .inl k.2.symm)
  · exact h.elim (fun k ↦ .inl k.1.symm) (fun k ↦ .inr k.1.symm)

private theorem returnNetwork_aux_cyclePair [DecidableEq E] (D : C.hat.Cycle) :
    returnNetwork_aux_paired C (univ.image D.edge) := by
  intro z
  have both {i : Fin D.length} (h : D.vertex i = .inr z) (b : Bool) :
      Sum.inr (z,b) ∈ univ.image D.edge := by
    obtain ⟨j,rfl⟩ := returnNetwork_aux_nextOnto i
    obtain ⟨c,eq,_,eq',_⟩ := returnNetwork_aux_turn D h
    rcases (show b = c ∨ b = !c by cases b <;> cases c <;> decide) with rfl|rfl
    · exact mem_image.mpr ⟨_,mem_univ _,eq⟩
    · exact mem_image.mpr ⟨_,mem_univ _,eq'⟩
  constructor <;> intro h <;> obtain ⟨i,_,e⟩ := mem_image.mp h <;>
    exact (returnNetwork_aux_port (D := D) e).elim (fun x ↦ both x _) (fun x ↦ both x _)

private theorem returnNetwork_aux_cycleInj (D : C.hat.Cycle) {i j : Fin D.length}
    {v u : V} (a : D.vertex i = .inl v) (b : D.vertex j = .inl u)
    (eq : C.original (D.edge i) = C.original (D.edge j)) : i = j := by
  cases e : D.edge i with
  | inl t =>
    rw [e] at eq
    cases g : D.edge j with
    | inl s =>
      rw [g] at eq
      exact D.edge.injective (e.trans ((congrArg Sum.inl (Subtype.ext eq)).trans g.symm))
    | inr z =>
      rw [g] at eq
      exact (t.property.1 z.1 eq.symm).elim
  | inr z =>
    obtain ⟨z,c⟩ := z
    rw [e] at eq
    cases g : D.edge j with
    | inl t =>
      rw [g] at eq
      exact (t.property.1 z eq).elim
    | inr t =>
      obtain ⟨t,d⟩ := t
      rw [g] at eq
      obtain rfl := returnNetwork_aux_inj C (show (C.arc z).1 = (C.arc t).1 from eq)
      have x := (returnNetwork_aux_port (D := D) e).resolve_left (by simp [a])
      have y := (returnNetwork_aux_port (D := D) g).resolve_left (by simp [b])
      exact returnNetwork_aux_nextInj (D.vertex.injective (x.trans y.symm))

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

/-- Enumerate just the old vertices in cyclic order. Between successive old vertices
there is either one unchanged edge or a pair of halves at a single port. -/
private theorem returnNetwork_aux_cycle [DecidableEq E] (C : Cut F O) (D : C.hat.Cycle) :
    ∃ D' : H.Cycle, C.Contracts D D' ∧ (D.Unbalanced → D'.Unbalanced) := by
  let T := univ.filter fun i ↦ ∃ v, D.vertex i = .inl v
  have old {i} {v : V} (e : D.vertex i = .inl v) : i ∈ T := mem_filter.mpr ⟨mem_univ _,v,e⟩
  have port {i} {z : Port O w} (e : D.vertex i = .inr z) : i ∉ T := by
    intro mem
    obtain ⟨v,h⟩ := (mem_filter.mp mem).2
    rw [e] at h
    cases h
  have pos : 0 < T.card := by
    let i : Fin D.length := ⟨0,D.positive⟩
    apply card_pos.mpr
    cases eq : D.vertex (next i) with
    | inl v => exact ⟨_,old eq⟩
    | inr z =>
      obtain ⟨_,_,e,_⟩ := returnNetwork_aux_turn D eq
      exact ⟨_,old e⟩
  let f := T.orderEmbOfFin rfl
  have range : Set.range f = T := range_orderEmbOfFin _ _
  have has (i) : ∃ v, D.vertex (f i) = .inl v :=
    (mem_filter.mp (T.orderEmbOfFin_mem rfl i)).2
  choose v hv using has
  have vi : Function.Injective v := by
    intro i j h
    exact f.injective (D.vertex.injective ((hv i).trans (by rw [h,hv])))
  let e (i) := C.original (D.edge (f i))
  have ei : Function.Injective e := fun i j h ↦
    f.injective (returnNetwork_aux_cycleInj D (hv i) (hv j) h)
  have step (i) : H.Joins (e i) (v i) (v (next i)) := by
    cases eq : D.vertex (next (f i)) with
    | inl u =>
      have a := returnNetwork_aux_nextOne f i (by rw [range]; exact old eq)
      have h := D.follows (f i)
      rw [hv i,← a,hv] at h
      exact returnNetwork_aux_old (C := C) h
    | inr z =>
      obtain ⟨b,hb,x,_,y⟩ := returnNetwork_aux_turn D eq
      have a := returnNetwork_aux_nextTwo f i (by rw [range]; exact port eq) (by rw [range]; exact old y)
      rw [hv] at x
      rw [← a,hv] at y
      unfold e
      rw [hb,Sum.inl.inj x,Sum.inl.inj y]
      exact returnNetwork_aux_tipJoin C z b
  let D' : H.Cycle := ⟨_,pos,⟨v,vi⟩,⟨e,ei⟩,step⟩
  have er : Set.range D'.edge = C.original '' Set.range D.edge := by
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨f i,rfl⟩,rfl⟩
    rintro ⟨_,⟨i,rfl⟩,rfl⟩
    cases eq : D.vertex i with
    | inl x =>
      obtain ⟨j,rfl⟩ := show i ∈ Set.range f by rw [range]; exact old eq
      exact ⟨j,rfl⟩
    | inr z =>
      obtain ⟨i,rfl⟩ := returnNetwork_aux_nextOnto i
      obtain ⟨b,s,x,t,_⟩ := returnNetwork_aux_turn D eq
      obtain ⟨j,rfl⟩ := show i ∈ Set.range f by rw [range]; exact old x
      refine ⟨j,?_⟩
      change C.original (D.edge (f j)) = _
      rw [s,t]; rfl
  refine ⟨D',⟨er,?_⟩,?_⟩
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨f i,hv i⟩
    rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := show i ∈ Set.range f by rw [range]; exact old hi
    exact ⟨j,Sum.inl.inj ((hv j).symm.trans hi)⟩
  · have im : univ.image D'.edge = (univ.image D.edge).image C.original := by
      apply coe_injective
      simp [er]
    intro h
    unfold Cycle.Unbalanced at h ⊢
    rw [← prod_image D'.edge.injective.injOn (f := H.σ),im,returnNetwork_aux_sign (returnNetwork_aux_cyclePair D),
      prod_image D.edge.injective.injOn]
    exact h

private theorem returnNetwork_aux_disjoint {D L : C.hat.Cycle} {D' L' : H.Cycle}
    (d : C.Contracts D D') (l : C.Contracts L L')
    (h : Disjoint (Set.range D.vertex) (Set.range L.vertex)) :
    Disjoint (Set.range D'.vertex) (Set.range L'.vertex) := by
  rw [d.2,l.2]
  exact Set.disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp h a b

private theorem returnNetwork_aux_outside (C : Cut F O) (q : ℕ) (bound : C.hat.PackingAtMost q) :
    C.exterior.PackingAtMost q := by
  let lift (D : C.exterior.Cycle) : C.hat.Cycle :=
    ⟨_,D.positive,D.vertex.trans (Function.Embedding.subtype _),
      D.edge.trans (Function.Embedding.subtype _),by
        intro i
        rcases D.follows i with ⟨s,t⟩|⟨s,t⟩
        · exact .inl ⟨congrArg Subtype.val s,congrArg Subtype.val t⟩
        · exact .inr ⟨congrArg Subtype.val s,congrArg Subtype.val t⟩⟩
  rintro ⟨D,h,d⟩
  apply bound
  refine ⟨fun i ↦ lift (D i),h,?_⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,rfl⟩ ⟨b,e⟩
  exact Set.disjoint_left.mp (d ne) ⟨a,rfl⟩ ⟨b,Subtype.ext e⟩

omit [Fintype G] in
private theorem returnNetwork_aux_contract [DecidableEq V] [DecidableEq E] {γ : E → G}
    (zero : ZeroLabel F γ) (C : Cut F O) : C.Contraction γ := by
  refine ⟨returnNetwork_aux_word zero C,?_,?_,?_⟩
  · intro D h
    obtain ⟨L,l,g⟩ := returnNetwork_aux_cycle C D
    exact ⟨L,l,g h⟩
  · intro D L h
    obtain ⟨D',d,_⟩ := returnNetwork_aux_cycle C D
    obtain ⟨L',l,_⟩ := returnNetwork_aux_cycle C L
    exact ⟨D',L',d,l,returnNetwork_aux_disjoint d l h⟩
  · intro q bound
    suffices h : C.hat.PackingAtMost q from ⟨h,returnNetwork_aux_outside C q h⟩
    rintro ⟨D,h,d⟩
    choose L c g using fun i ↦ returnNetwork_aux_cycle C (D i)
    exact bound ⟨L,fun i ↦ g i (h i),fun i j ne ↦ returnNetwork_aux_disjoint (c i) (c j) (d ne)⟩

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

local notation "Route" => thinningToLabelZero_aux_route
local notation "catR" => thinningToLabelZero_aux_append

private theorem returnNetwork_aux_refl {U : Set (State V)} {A : Set (E × Bool)} {x : State V}
    (hx : x ∈ U) : Route H U A x x := by
  exact ⟨[],rfl,by simp,by simpa⟩

private theorem returnNetwork_aux_cross {S : Set (Cell r w)} {U : Set (State V)} {u : Cell r w}
    (h : ∀ x ∈ F.states S, x ∈ U) (hu : u ∈ S) :
    Route H U (F.arcs S) (F.ξ u).start (F.ξ u).finish :=
  ⟨_,(F.ξ u).follows,fun _ ha ↦ .inl ⟨u,hu,ha⟩,fun _ hx ↦ h _ (.inl ⟨u,hu,hx⟩)⟩

private theorem returnNetwork_aux_gap {S : Set (Cell r w)} {U : Set (State V)} {u v : Cell r w}
    (h : ∀ x ∈ F.states S, x ∈ U) (hu : u ∈ S) (hv : v ∈ S)
    (e : Across u v ∨ Down .fence u v) :
    Route H U (F.arcs S) (F.ξ u).finish (F.ξ v).start := by
  let d : Gap .fence r w := ⟨u,v,e⟩
  rw [show (F.ξ u).finish = _ from (F.links d).2.2.1.symm,
    show (F.ξ v).start = _ from (F.links d).2.2.2.symm]
  exact ⟨_,(F.gap d).follows,fun _ ha ↦ .inr ⟨d,hu,hv,ha⟩,fun _ hx ↦ h _ (.inr ⟨d,hu,hv,hx⟩)⟩

private theorem returnNetwork_aux_ringSeg {S : Set (Cell r w)} {U : Set (State V)}
    (h : ∀ x ∈ F.states S, x ∈ U) (j : Fin w) (i k : Fin r) (le : i ≤ k)
    (inside : ∀ z, i ≤ z → z ≤ k → (z,j) ∈ S) :
    Route H U (F.arcs S) (F.ξ (i,j)).start (F.ξ (k,j)).finish := by
  obtain ⟨k,hk⟩ := k
  induction k with
  | zero =>
    have e : i = ⟨0,hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero le)
    subst i
    exact returnNetwork_aux_cross h (inside _ le_rfl le_rfl)
  | succ k ih =>
    rcases le.eq_or_lt with eq|lt
    · subst i; exact returnNetwork_aux_cross h (inside _ le_rfl le_rfl)
    let z : Fin r := ⟨k,by omega⟩
    have iz : i ≤ z := Nat.le_of_lt_succ lt
    have zk : z ≤ ⟨k+1,hk⟩ := Nat.le_succ _
    have a := inside z iz zk
    have b := inside _ le le_rfl
    exact catR (ih z.isLt iz (fun _ hi hz ↦ inside _ hi (hz.trans zk)))
      (catR (returnNetwork_aux_gap h a b (.inr ⟨rfl,.inl rfl⟩)) (returnNetwork_aux_cross h b))

private theorem returnNetwork_aux_spoke {S : Set (Cell r w)} {U : Set (State V)} (safe : ∀ x ∈ F.states S, x ∈ U)
    (i : Fin r) (j k : Fin w) (dir : if i.val % 2 = 0 then j ≤ k else k ≤ j)
    (inside : ∀ z : Fin w, min j k ≤ z → z ≤ max j k → (i,z) ∈ S) :
    Route H U (F.arcs S) (F.ξ (i,j)).start (F.ξ (i,k)).finish ∧
    Route H U (F.arcs S) (F.ξ (i,j)).start (F.ξ (i,k)).start ∧
    Route H U (F.arcs S) (F.ξ (i,j)).finish (F.ξ (i,k)).finish := by
  generalize he : Nat.dist j.val k.val = n
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    by_cases eq : j = k
    · subst j
      have hk := inside k (min_le_left ..) (le_max_left ..)
      exact ⟨returnNetwork_aux_cross safe hk,returnNetwork_aux_refl (safe _ (.inl ⟨_,hk,List.mem_cons_self⟩)),
        returnNetwork_aux_refl (safe _ (.inl ⟨_,hk,marking_aux_finish _⟩))⟩
    have lt : thinningToLabelZero_aux_pos (i,j) < thinningToLabelZero_aux_pos (i,k) := by
      simp only [thinningToLabelZero_aux_pos]
      split at dir <;> split_ifs <;> omega
    obtain ⟨⟨i',z⟩,hz⟩ := thinningToLabelZero_aux_step _ _ lt
    have e : i = i' := hz.1
    subst i'
    have hz' : if i.val % 2 = 0 then j.val + 1 = z.val else z.val + 1 = j.val := hz.2
    have bet : min j k ≤ z ∧ z ≤ max j k := by
      simp only [Fin.le_def, Fin.val_min, Fin.val_max]
      split_ifs at dir hz' <;> omega
    have h₁ := inside j (min_le_left ..) (le_max_left ..)
    have h₂ := inside z bet.1 bet.2
    have tail := ih (Nat.dist z.val k.val) (by
      unfold Nat.dist at *
      split_ifs at dir hz' <;> omega) z (by split_ifs at * <;> omega)
      (fun a l m ↦ inside _ ((le_min bet.1 (min_le_right ..)).trans l)
        (m.trans (max_le bet.2 (le_max_right ..)))) rfl
    have step := returnNetwork_aux_gap safe h₁ h₂ (.inl hz)
    have start := catR (returnNetwork_aux_cross safe h₁) step
    exact ⟨catR start tail.1,catR start tail.2.1,catR step tail.1⟩

private theorem returnNetwork_aux_along {S : Set (Cell r w)} {U : Set (State V)} (h : ∀ x ∈ F.states S, x ∈ U)
    (j : Fin w) (i k : Fin r) (le : i ≤ k)
    (inside : ∀ z, i ≤ z → z ≤ k → (z,j) ∈ S) :
    Route H U (F.arcs S) (F.ξ (i,j)).start (F.ξ (k,j)).start ∧
    Route H U (F.arcs S) (F.ξ (i,j)).finish (F.ξ (k,j)).finish := by
  have hi := inside i le_rfl le
  have hk := inside k le le_rfl
  rcases le.eq_or_lt with eq|lt
  · subst k
    exact ⟨returnNetwork_aux_refl (h _ (.inl ⟨_,hi,List.mem_cons_self⟩)),
      returnNetwork_aux_refl (h _ (.inl ⟨_,hi,marking_aux_finish _⟩))⟩
  let a : Fin r := ⟨k.val-1,by omega⟩
  let b : Fin r := ⟨i.val+1,by omega⟩
  have ia : i ≤ a := by change i.val ≤ k.val-1; omega
  have ak : a ≤ k := Nat.sub_le ..
  have ib : i ≤ b := Nat.le_succ _
  have bk : b ≤ k := lt
  exact ⟨catR (returnNetwork_aux_ringSeg h j i a ia (fun z l u ↦ inside z l (u.trans ak)))
    (returnNetwork_aux_gap h (inside a ia ak) hk (.inr ⟨rfl,.inl (Nat.sub_add_cancel (by omega))⟩)),
    catR (returnNetwork_aux_gap h hi (inside b ib bk) (.inr ⟨rfl,.inl rfl⟩))
      (returnNetwork_aux_ringSeg h j b k bk (fun z l u ↦ inside z (ib.trans l) u))⟩

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

local notation "Route" => thinningToLabelZero_aux_route
local notation "catR" => thinningToLabelZero_aux_append

private theorem returnNetwork_aux_orient {a : E × Bool} (P : V → Prop) :
    (P (H.left a.1) ∧ P (H.right a.1)) ↔
      P ((cover H).tail a).1 ∧ P ((cover H).head a).1 := by
  rcases a with ⟨_,_|_⟩
  · exact and_comm
  · rfl

private theorem returnNetwork_aux_linkOut (C : Cut F O) (z : Port O w) {a : E × Bool}
    (ha : a ∈ (F.gap (C.link z)).arcs) :
    (z.1 = .B → ((cover H).tail a).1 ∉ boxVertices F O) ∧
    (z.1 = .A → ((cover H).head a).1 ∉ boxVertices F O) := by
  let d := C.link z
  have link := (C.side z).1.2
  have cell {x : State V} {u : Cell r w} (hx : x ∈ sites (F.ξ u))
      (h : x.1 ∈ boxVertices F O) : u ∈ O.cells r w := by
    obtain ⟨b,hb,s,_,v⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom F (S := {u}) (.inl ⟨u,rfl,hx⟩)
    obtain ⟨y,hy,eq⟩ := h
    obtain ⟨c,hc,t,_,g⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom F hy
    rw [eq] at g
    rw [← marking_aux_partition hb hc v g,Set.mem_singleton_iff.mp s] at t
    exact t
  have int {x : State V} (hx : x ∈ interior (F.gap d)) (h : x.1 ∈ boxVertices F O) : False := by
    obtain ⟨y,hy,eq⟩ := h
    obtain ⟨c,hc,s,t,g⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom F hy
    rw [eq] at g
    have m : x.1 ∈ Prod.fst '' interior (F.gap d) := ⟨_,hx,rfl⟩
    have e := marking_aux_partition hc (show (⟨d.src,d.dst,_⟩ : Atom V r w) ∈ F.atoms
      from ⟨⟨_,m⟩,.inr ⟨d,rfl⟩⟩) g m
    rw [e] at s t
    exact link.elim (fun a ↦ a.2 t) (fun a ↦ a.1 s)
  obtain ⟨s,t⟩ := returnNetwork_aux_gapEnds ha
  constructor
  · intro hz h
    rcases s with s|s
    · rw [s] at h
      have e := (C.side z).2.mp (cell (marking_aux_finish _) h)
      simp [hz] at e
    · exact int s h
  · intro hz h
    rcases t with t|t
    · rw [t] at h
      have m := (C.side z).2.mpr hz
      exact link.elim (fun a ↦ a.2 (cell List.mem_cons_self h)) (fun a ↦ a.1 m)
    · exact int t h

private theorem returnNetwork_aux_linkNoGrid (C : Cut F O) (z : Port O w) {a : E × Bool}
    (ha : a ∈ (F.gap (C.link z)).arcs) : ¬ Cut.BoxGrid F O a.1 := by
  intro grid
  have h := (returnNetwork_aux_orient (a := a) (· ∈ boxVertices F O)).mp grid.2
  cases e : z.1
  · exact (returnNetwork_aux_linkOut C z ha).2 e h.2
  · exact (returnNetwork_aux_linkOut C z ha).1 e h.1

private theorem returnNetwork_aux_other (C : Cut F O) (z : Port O w) {a : E × Bool}
    (ha : a ∈ (F.gap (C.link z)).arcs) (t : Port O w) {b : E × Bool}
    (hb : b ∈ (F.gap (C.link t)).arcs) (eq : a.1 = b.1) : z = t ∧ a = b := by
  have e := returnNetwork_aux_arcs ((F.links _).1.2 _ ha) ((F.links _).1.2 _ hb) eq
  subst b
  have l := returnNetwork_aux_gapUnique ha hb
  refine ⟨Prod.ext ?_ (Subtype.ext ((C.column z).symm.trans (l.symm ▸ C.column t))),rfl⟩
  have sides := (C.side z).2
  rw [l,(C.side t).2] at sides
  cases hz : z.1 <;> cases ht : t.1 <;> simp [hz,ht] at sides ⊢

private theorem returnNetwork_aux_keep (C : Cut F O) (z : Port O w) {a : E × Bool}
    (ha : a ∈ (F.gap (C.link z)).arcs) (ne : a ≠ C.arc z) : C.Keep a.1 := by
  refine ⟨?_,.inr (.inr ⟨z,a,ha,rfl⟩)⟩
  intro t h
  obtain ⟨rfl,e⟩ := returnNetwork_aux_other C z ha t (C.chosen t) h.symm
  exact ne e

private theorem returnNetwork_aux_split (P : ArcPath (cover H)) {a : E × Bool} (ha : a ∈ P.arcs) :
    Route H (sites P) {b | b ∈ P.arcs ∧ P.arcs.idxOf b < P.arcs.idxOf a}
        P.start ((cover H).tail a) ∧
    Route H (sites P) {b | b ∈ P.arcs ∧ P.arcs.idxOf a < P.arcs.idxOf b}
        ((cover H).head a) P.finish := by
  obtain ⟨l,m,eq⟩ := List.append_of_mem ha
  have nd := (List.nodup_cons.mp P.simple).2.of_map (cover H).head
  rw [eq] at nd
  have dis := (List.nodup_append.mp nd).2.2
  have al : a ∉ l := fun h ↦ dis _ h _ List.mem_cons_self rfl
  have am := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have atA : P.arcs.idxOf a = l.length := by
    rw [eq,List.idxOf_append_of_notMem al,List.idxOf_cons_self,Nat.add_zero]
  have follows := P.follows
  rw [eq,follows_append] at follows
  obtain ⟨x,u,v⟩ := follows
  rw [Follows] at v
  have sites' : P.toWalk.verts = (P.start :: l.map (cover H).head) ++
      ((cover H).head a :: m.map (cover H).head) := by simp [Walk.verts,eq]
  rw [atA]
  refine ⟨⟨l,v.1.symm ▸ u,?_,?_⟩,⟨m,v.2,?_,?_⟩⟩
  · intro b h
    exact ⟨by rw [eq]; exact List.mem_append_left _ h,by
      rw [eq,List.idxOf_append_of_mem h]; exact List.idxOf_lt_length_of_mem h⟩
  · intro y h
    change y ∈ P.toWalk.verts
    rw [sites']; exact List.mem_append_left _ h
  · intro b h
    have ne : a ≠ b := fun e ↦ am (e.symm ▸ h)
    have t := List.mem_cons_of_mem a h
    have bl : b ∉ l := fun e ↦ dis _ e _ t rfl
    exact ⟨by rw [eq]; exact List.mem_append_right _ t,by
      rw [eq,List.idxOf_append_of_notMem bl,List.idxOf_cons_ne _ ne]; omega⟩
  · intro y h
    change y ∈ P.toWalk.verts
    rw [sites']; exact List.mem_append_right _ h

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

local notation "Route" => thinningToLabelZero_aux_route
local notation "catR" => thinningToLabelZero_aux_append

private def returnNetwork_aux_oldState (O : Fence.Box) (w : ℕ) (x : State V) : State (V ⊕ Port O w) :=
  (.inl x.1,x.2)

private def returnNetwork_aux_portState (V : Type) (z : Port O w) : State (V ⊕ Port O w) :=
  (.inr z,-1)

private theorem returnNetwork_aux_oldEnds {a : E × Bool} (e : C.Keep a.1) :
    (cover C.hat).tail (.inl ⟨a.1,e⟩,a.2) = returnNetwork_aux_oldState O w ((cover H).tail a) ∧
    (cover C.hat).head (.inl ⟨a.1,e⟩,a.2) = returnNetwork_aux_oldState O w ((cover H).head a) := by
  rcases a with ⟨_,_|_⟩ <;> exact ⟨rfl,rfl⟩

private theorem returnNetwork_aux_lift {U : Set (State V)} {A : Set (E × Bool)}
    {S : Set (State (V ⊕ Port O w))} {T : Set (C.Edge × Bool)} {x y : State V}
    (path : Route H U A x y)
    (safe : ∀ z ∈ U, returnNetwork_aux_oldState O w z ∈ S)
    (keep : ∀ a ∈ A, ∃ e : C.Keep a.1, (Sum.inl ⟨a.1,e⟩,a.2) ∈ T) :
    Route C.hat S T (returnNetwork_aux_oldState O w x) (returnNetwork_aux_oldState O w y) := by
  obtain ⟨L,h,ar,st⟩ := path
  induction L generalizing x with
  | nil =>
    rw [Follows] at h
    subst y
    exact returnNetwork_aux_refl (safe x (st _ List.mem_cons_self))
  | cons a L ih =>
    rw [Follows] at h
    obtain ⟨e,mem⟩ := keep a (ar _ List.mem_cons_self)
    obtain ⟨m,f,g,t⟩ := ih h.2 (fun b hb ↦ ar _ (List.mem_cons_of_mem a hb))
      (fun _ hx ↦ st _ (List.mem_cons_of_mem _ hx))
    obtain ⟨u,v⟩ := returnNetwork_aux_oldEnds (C := C) e
    refine ⟨_ :: m,⟨u.trans (congrArg _ h.1),v.symm ▸ f⟩,?_,?_⟩
    · intro b hb
      exact (List.mem_cons.mp hb).elim (fun eq ↦ eq.symm ▸ mem) (g b)
    · rw [List.map_cons,v]
      intro z hz
      exact (List.mem_cons.mp hz).elim (fun eq ↦ eq.symm ▸ safe _ (st _ List.mem_cons_self)) (t z)

private def returnNetwork_aux_net (C : Cut F O) (X : Finset (V ⊕ Port O w)) :=
  Route C.hat {x | x.1 ∉ X} {a | C.NetworkArc a}

private theorem returnNetwork_aux_grid (C : Cut F O) {X : Finset (V ⊕ Port O w)} {S : Set (Cell r w)}
    (sub : S ⊆ O.cells r w) (free : ∀ x ∈ F.states S, Sum.inl x.1 ∉ X)
    {x y} (path : Route H (F.states S) (F.arcs S) x y) :
    returnNetwork_aux_net C X (returnNetwork_aux_oldState O w x) (returnNetwork_aux_oldState O w y) := by
  refine returnNetwork_aux_lift path free ?_
  intro a ha
  have prop : a ∈ Ξ.arcs ∧ a ∈ F.arcs Set.univ ∧
      ((cover H).tail a).1 ∈ boxVertices F O ∧ ((cover H).head a).1 ∈ boxVertices F O := by
    rcases ha with ⟨u,hu,m⟩|⟨d,s,t,m⟩
    · exact ⟨(F.crossings _).2 _ m,.inl ⟨u,trivial,m⟩,
        ⟨_,.inl ⟨u,sub hu,(returnNetwork_aux_ends m).1⟩,rfl⟩,⟨_,.inl ⟨u,sub hu,(returnNetwork_aux_ends m).2.1⟩,rfl⟩⟩
    · exact ⟨(F.links _).1.2 _ m,.inr ⟨d,trivial,trivial,m⟩,
        ⟨_,.inr ⟨d,sub s,sub t,(returnNetwork_aux_ends m).1⟩,rfl⟩,⟨_,.inr ⟨d,sub s,sub t,(returnNetwork_aux_ends m).2.1⟩,rfl⟩⟩
  have grid : Cut.BoxGrid F O a.1 :=
    ⟨⟨a,prop.2.1,rfl⟩,(returnNetwork_aux_orient (a := a) (· ∈ boxVertices F O)).mpr prop.2.2⟩
  have e : C.Keep a.1 := ⟨fun z eq ↦ returnNetwork_aux_linkNoGrid C z (C.chosen z) (eq.symm ▸ grid),
    .inr (.inl grid)⟩
  exact ⟨e,.inl grid,prop.1⟩

private theorem returnNetwork_aux_inner (C : Cut F O) {X : Finset (V ⊕ Port O w)} {z : Port O w}
    (intact : Cut.Intact F X z) :
    (z.1 = .B → returnNetwork_aux_net C X (returnNetwork_aux_portState V z)
      (returnNetwork_aux_oldState O w (F.ξ (C.link z).dst).start)) ∧
    (z.1 = .A → returnNetwork_aux_net C X (returnNetwork_aux_oldState O w (F.ξ (C.link z).src).finish)
      (returnNetwork_aux_portState V z)) := by
  let L := F.gap (C.link z)
  have free (x) (h : x ∈ sites L) : Sum.inl x.1 ∉ X :=
    intact.1 x (.inr ⟨C.link z,C.column z,((C.side z).1.1.1).symm.trans (C.column z),h⟩)
  obtain ⟨pref,suff⟩ := returnNetwork_aux_split L (C.chosen z)
  rw [(F.links (C.link z)).2.2.1] at pref
  rw [(F.links (C.link z)).2.2.2] at suff
  have hp := intact.2 z rfl
  have ends := returnNetwork_aux_ends (C.chosen z)
  constructor
  · intro side
    apply thinningToLabelZero_aux_append (y := returnNetwork_aux_oldState O w ((cover H).head (C.arc z)))
    · refine ⟨[(.inr (z,true),true)],⟨rfl,?_⟩,?_,?_⟩
      · simp [Follows,cover,Cut.hat,SignedCycles.cover,returnNetwork_aux_oldState]
      · intro a ha
        rw [List.mem_singleton.mp ha]
        exact ⟨side,rfl⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hp
        · rw [List.mem_singleton.mp hx]; exact free _ ends.2.1
    · refine returnNetwork_aux_lift suff free ?_
      rintro a ⟨ha,gt⟩
      have e := returnNetwork_aux_keep C z ha (fun eq ↦ gt.ne (congrArg L.arcs.idxOf eq.symm))
      refine ⟨e,.inr ⟨z,a,ha,rfl,?_⟩,(F.links _).1.2 _ ha⟩
      simpa [side] using gt
  · intro side
    apply thinningToLabelZero_aux_append (y := returnNetwork_aux_oldState O w ((cover H).tail (C.arc z)))
    · refine returnNetwork_aux_lift pref free ?_
      rintro a ⟨ha,lt⟩
      have e := returnNetwork_aux_keep C z ha (fun eq ↦ lt.ne (congrArg L.arcs.idxOf eq))
      refine ⟨e,.inr ⟨z,a,ha,rfl,?_⟩,(F.links _).1.2 _ ha⟩
      simpa [side] using lt
    · refine ⟨[(.inr (z,false),true)],⟨rfl,rfl⟩,?_,?_⟩
      · intro a ha
        rw [List.mem_singleton.mp ha]
        exact ⟨side,rfl⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact free _ ends.1
        · rw [List.mem_singleton.mp hx]; exact hp

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

local notation "Route" => thinningToLabelZero_aux_route
local notation "catR" => thinningToLabelZero_aux_append

private theorem returnNetwork_aux_intact (F : Alternating Ξ r w) (X : Finset (V ⊕ Port O w))
    {T : Finset (Port O w)} (size : X.card < T.card) {d : Side} (side : ∀ z ∈ T, z.1 = d) :
    ∃ z ∈ T, Cut.Intact F X z := by
  let A := univ.filter fun j ↦ ¬ zeroLabelFenceFromRootedWall_aux_safe F X.toLeft {u | u.2 = j}
  let col (z : Port O w) := z.2.val
  have ca : A.card ≤ X.toLeft.card :=
    anchoredFences_aux_hits F X.toLeft (fun j ↦ {u | u.2 = j}) (fun _ _ ne ↦ Set.disjoint_left.mpr
      fun _ a b ↦ ne (Eq.trans (Eq.symm a) b))
  have inj : Set.InjOn col T := fun z hz y hy eq ↦
    Prod.ext ((side _ hz).trans (side _ hy).symm) (Subtype.ext eq)
  have h : (A ∪ X.toRight.image col).card < (T.image col).card := by
    rw [card_image_of_injOn inj]
    exact (card_union_le _ _).trans_lt ((Nat.add_le_add ca card_image_le).trans_lt
      (by rw [card_toLeft_add_card_toRight]; exact size))
  obtain ⟨_,hz0,no⟩ := exists_mem_notMem_of_card_lt_card h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hz0
  refine ⟨z,hz,?_,?_⟩
  · intro x hx g
    exact no (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fun free ↦
      free x hx (mem_toLeft.mpr g)⟩))
  · intro y eq g
    exact no (mem_union_right _ (mem_image.mpr ⟨y,mem_toRight.mpr g,congrArg Subtype.val eq⟩))

private theorem returnNetwork_aux_levels (C : Cut F O) (z : Port O w) :
    (z.1 = .B → (C.link z).src.1.val + 1 = O.i₀ ∧ (C.link z).dst.1.val = O.i₀) ∧
    (z.1 = .A → (C.link z).src.1.val + 1 = O.i₁ ∧ (C.link z).dst.1.val = O.i₁) := by
  obtain ⟨⟨⟨col,h|⟨h,_⟩⟩,l⟩,s⟩ := C.side z
  · have sc : (C.link z).src.2.val ∈ Set.Ico O.j₀ O.j₁ := by rw [C.column]; exact z.2.property
    have tc := sc
    rw [col] at tc
    constructor
    · intro b
      have ns : (C.link z).src ∉ O.cells r w := fun g ↦ by have := s.mp g; simp [b] at this
      have t := l.resolve_left (fun g ↦ ns g.1)
      obtain ⟨⟨lo,hi⟩,_⟩ := t.2
      have : ¬ (O.i₀ ≤ (C.link z).src.1.val ∧ (C.link z).src.1.val < O.i₁) := fun g ↦ ns ⟨g,sc⟩
      omega
    · intro a
      have m := s.mpr a
      have t := l.resolve_right (fun g ↦ g.1 m)
      obtain ⟨⟨lo,hi⟩,_⟩ := m
      have : ¬ (O.i₀ ≤ (C.link z).dst.1.val ∧ (C.link z).dst.1.val < O.i₁) := fun g ↦ t.2 ⟨g,tc⟩
      omega
  · cases h

private theorem returnNetwork_aux_connect {B : Buffers p r} (valid : O.Valid B w)
    (C : Cut F O) {X : Finset (V ⊕ Port O w)} (size : X.card < p.jStar)
    {z t : Port O w} (hz : Cut.Intact F X z) (ht : Cut.Intact F X t)
    (b : z.1 = .B) (a : t.1 = .A) :
    returnNetwork_aux_net C X (returnNetwork_aux_portState V z) (returnNetwork_aux_portState V t) := by
  have sz := (returnNetwork_aux_levels C z).1 b
  have st := (returnNetwork_aux_levels C t).2 a
  have left : (C.link z).dst.2 = z.2.val := ((C.side z).1.1.1).symm.trans (C.column z)
  have fit : O.i₀+2*(X.toLeft.card+1) ≤ O.i₁ := by
    have := valid.1
    have : X.toLeft.card ≤ X.card := card_toLeft_le
    have : 2*p.jStar ≤ p.cL := by unfold Parameters.cL; omega
    omega
  obtain ⟨i,lo,hi,safe,dir⟩ := anchoredFences_aux_row F X.toLeft O.i₀ (fit.trans (by
    have := valid.2.2.2.1; omega)) z.2.val t.2.val
  let S (j : Fin w) := {u : Cell r w | u ∈ O.cells r w ∧ u.2 = j}
  let R := {u : Cell r w | u ∈ O.cells r w ∧ u.1 = i}
  have col (q : Port O w) (ok : Cut.Intact F X q) :
      ∀ x ∈ F.states (S q.2.val), Sum.inl x.1 ∉ X := by
    rintro x (⟨u,h,m⟩|⟨d,s,t,m⟩)
    · exact ok.1 _ (.inl ⟨u,h.2,m⟩)
    · exact ok.1 _ (.inr ⟨d,s.2,t.2,m⟩)
  have row : ∀ x ∈ F.states R, Sum.inl x.1 ∉ X :=
    fun x h g ↦ anchoredFences_aux_narrow safe (show R ⊆ {u | u.1 = i} from fun _ e ↦ e.2)
      _ h (mem_toLeft.mpr g)
  have inz : (C.link z).dst.1 ≤ i := by omega
  have out : i ≤ (C.link t).src.1 := by omega
  have inp := (returnNetwork_aux_inner C hz).1 b
  have fin := (returnNetwork_aux_inner C ht).2 a
  rw [show (C.link z).dst = ((C.link z).dst.1,z.2.val) from Prod.ext rfl left] at inp
  rw [show (C.link t).src = ((C.link t).src.1,t.2.val) from Prod.ext rfl (C.column t)] at fin
  apply catR inp
  refine catR ?_ fin
  have vert (q : Port O w) (l h : Fin r) (e : l ≤ h)
      (u : O.i₀ ≤ l.val) (v : h.val < O.i₁) :=
    returnNetwork_aux_along (F := F) (S := S q.2.val) (U := F.states (S q.2.val)) (fun _ g ↦ g) q.2.val l h e
      (fun _ x y ↦ ⟨⟨⟨le_trans u x,lt_of_le_of_lt y v⟩,q.2.property⟩,rfl⟩)
  have m := returnNetwork_aux_spoke (F := F) (S := R) (U := F.states R) (fun _ g ↦ g) i _ _ dir (by
    intro j h k
    have ⟨l₁,h₁⟩ := z.2.property
    have ⟨l₂,h₂⟩ := t.2.property
    simp only [Fin.le_def,Fin.val_min,Fin.val_max] at h k
    exact ⟨⟨⟨lo,hi.trans_le fit⟩,⟨(le_min l₁ l₂).trans h,k.trans_lt (max_lt h₁ h₂)⟩⟩,rfl⟩)
  exact catR (returnNetwork_aux_grid C (S := S z.2.val) (fun _ e ↦ e.1) (col z hz) (vert z _ _ inz (by omega) (by omega)).1)
    (catR (returnNetwork_aux_grid C (S := R) (fun _ e ↦ e.1) row m.1)
      (returnNetwork_aux_grid C (S := S t.2.val) (fun _ e ↦ e.1) (col t ht) (vert t _ _ out lo (by omega)).2))

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

local notation "Route" => thinningToLabelZero_aux_route
local notation "catR" => thinningToLabelZero_aux_append

private def returnNetwork_aux_network (C : Cut F O) : GainMultidigraph (State (V ⊕ Port O w))
    {a // C.NetworkArc a} ℤ where
  tail a := (cover C.hat).tail a.val
  head a := (cover C.hat).head a.val
  gain _ := 0

private theorem returnNetwork_aux_netWalk {X : Finset (V ⊕ Port O w)} {x y}
    (h : returnNetwork_aux_net C X x y) :
    ∃ W : Walk (returnNetwork_aux_network C), W.start = x ∧ W.finish = y ∧ ∀ v ∈ W.verts, v.1 ∉ X := by
  obtain ⟨l,p,m,s⟩ := h
  induction l generalizing x with
  | nil =>
    refine ⟨⟨_,_,[],show x = y from p⟩,rfl,rfl,?_⟩
    exact fun v h ↦ s v h
  | cons a l ih =>
    rw [Follows] at p
    obtain ⟨⟨x',y',l',f⟩,e,t,u⟩ := ih p.2 (fun _ h ↦ m _ (List.mem_cons_of_mem _ h))
      (fun _ h ↦ s _ (List.mem_cons_of_mem _ h))
    change x' = _ at e
    subst x'
    refine ⟨⟨x,y',⟨a,m a List.mem_cons_self⟩::l',⟨p.1,f⟩⟩,rfl,t,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact s _ List.mem_cons_self
    · exact u _ hv

private theorem returnNetwork_aux_netPath (P : ArcPath (returnNetwork_aux_network C)) :
    ∃ Q : ArcPath (cover C.hat), Q.start = P.start ∧ Q.finish = P.finish ∧
      Q.toWalk.verts = P.toWalk.verts ∧ ∀ a ∈ Q.arcs, C.NetworkArc a := by
  have transfer {x y l} (h : Follows (returnNetwork_aux_network C) x l y) :
      Follows (cover C.hat) x (l.map Subtype.val) y := by
    induction l generalizing x with
    | nil => exact h
    | cons a l ih => exact ⟨h.1,ih h.2⟩
  let W : Walk (cover C.hat) := ⟨_,_,_,transfer P.follows⟩
  have e : W.verts = P.toWalk.verts := by
    simp only [W,Walk.verts,List.map_map]; rfl
  refine ⟨⟨W,e.symm ▸ P.simple⟩,rfl,rfl,e,?_⟩
  intro a ha
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
  exact a.property

/-- Apply Lemma H.1 to the subgraph of forward network arcs. Limiting the arc type
keeps each output path in the network even in the presence of parallel edges. -/
private theorem returnNetwork_aux_linkage [Fintype V] {B : Buffers p r} (valid : O.Valid B w)
    (C : Cut F O) : C.Linkage p := by
  intro n hn D A sd sa hd ha
  let : Fintype Side := Fintype.ofList [.A,.B] (by rintro (_|_) <;> simp)
  let f : Port O w → State (V ⊕ Port O w) := returnNetwork_aux_portState V
  have inj : Function.Injective f := fun _ _ eq ↦ Sum.inr.inj (congrArg Prod.fst eq)
  have test (Z : Finset (State (V ⊕ Port O w))) (size : Z.card < n) :
      ∃ P : Walk (returnNetwork_aux_network C), P.start ∈ D.image f ∧ P.finish ∈ A.image f ∧ P.Avoids Z := by
    let X := Z.image Prod.fst
    have small : X.card < n := card_image_le.trans_lt size
    obtain ⟨z,hz,free⟩ := returnNetwork_aux_intact F X (small.trans_eq sd.symm) hd
    obtain ⟨t,ht,safe⟩ := returnNetwork_aux_intact F X (small.trans_eq sa.symm) ha
    obtain ⟨P,h,k,ok⟩ := returnNetwork_aux_netWalk (returnNetwork_aux_connect valid C (small.trans_le hn) free safe (hd z hz) (ha t ht))
    exact ⟨P,mem_image.mpr ⟨z,hz,h.symm⟩,mem_image.mpr ⟨t,ht,k.symm⟩,
      fun _ a b ↦ ok _ a (mem_image_of_mem _ b)⟩
  obtain ⟨L,s,t⟩ := mengersTheorem (returnNetwork_aux_network C).digraph (D.image f) (A.image f) n (by
    intro X size
    obtain ⟨P,h,k,a⟩ := test X size
    obtain ⟨Q,u,v,e⟩ := WallAccess.dirWalk_of_walk P
    exact ⟨_,h,_,k,Q,u,v,fun x hx ↦ a _ (e ▸ hx)⟩)
  choose P a b c using fun i ↦ WallAccess.arcPath_of_dirPath (D := returnNetwork_aux_network C) (L.paths i)
  choose Q d e g m using fun i ↦ returnNetwork_aux_netPath (P i)
  let M : ArcLinkage (cover C.hat) n :=
    ⟨Q,fun i j ne ↦ by dsimp only; rw [g,g,c,c]; exact L.disjoint ne⟩
  have sm : M.starts = univ.image (fun i ↦ (M.path i).start) := by
    unfold ArcLinkage.starts
    congr 1
    exact Subsingleton.elim _ _
  have tm : M.ends = univ.image (fun i ↦ (M.path i).finish) := by
    unfold ArcLinkage.ends
    congr 1
    exact Subsingleton.elim _ _
  refine ⟨M,eq_of_subset_of_card_le ?_ ?_,eq_of_subset_of_card_le ?_ ?_,m⟩
  · change M.starts ⊆ D.image f
    rw [sm]
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact s (mem_image.mpr ⟨i,mem_univ _,((d i).trans (a i)).symm⟩)
  · change (D.image f).card ≤ M.starts.card
    have unique : Function.Injective (fun i ↦ (M.path i).start) := by
      intro i j eq
      by_contra ne
      exact M.disjoint ne List.mem_cons_self (by rw [show (M.path i).start = _ from eq]; exact List.mem_cons_self)
    rw [card_image_of_injective _ inj,sd,sm,card_image_of_injective _ unique,
      card_univ,Fintype.card_fin]
  · change M.ends ⊆ A.image f
    rw [tm]
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact t (mem_image.mpr ⟨i,mem_univ _,((e i).trans (b i)).symm⟩)
  · change (A.image f).card ≤ M.ends.card
    have unique : Function.Injective (fun i ↦ (M.path i).finish) := by
      intro i j eq
      by_contra ne
      exact M.disjoint ne (marking_aux_finish _) (by rw [show (M.path i).finish = _ from eq]; exact marking_aux_finish _)
    rw [card_image_of_injective _ inj,sa,tm,card_image_of_injective _ unique,
      card_univ,Fintype.card_fin]

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

variable {γ : E → G} {Y : Set V} {x y z : State V} {g h : G}

private def returnNetwork_aux_way (H : SignedGraph V E) (γ : E → G) (Y : Set V)
    (x y : State V) (g : G) :=
  ∃ W : Walk (cover H), W.start = x ∧ W.finish = y ∧ Survives W Y ∧ Fence.label γ W = g

omit [Fintype G] in
private theorem returnNetwork_aux_join (a : returnNetwork_aux_way H γ Y x y g) (b : returnNetwork_aux_way H γ Y y z h) :
    returnNetwork_aux_way H γ Y x z (g+h) := by
  obtain ⟨L,rfl,rfl,hL,rfl⟩ := a
  obtain ⟨M,he,rfl,hM,rfl⟩ := b
  refine ⟨⟨L.start,M.finish,L.arcs ++ M.arcs,
    (follows_append ..).mpr ⟨_,L.follows,he ▸ M.follows⟩⟩,rfl,rfl,?_,by simp [Fence.label]⟩
  intro u hu
  simp only [Walk.verts,List.map_append,← List.cons_append,List.mem_append] at hu
  exact hu.elim (hL _) fun hx ↦ hM _ (List.mem_cons_of_mem _ hx)

omit [Fintype G] in
private theorem returnNetwork_aux_rev (a : returnNetwork_aux_way H γ Y x y g) :
    returnNetwork_aux_way H γ Y (mate y) (mate x) g := by
  obtain ⟨⟨s,t,l,hl⟩,rfl,rfl,h,rfl⟩ := a
  change ∀ z ∈ s :: l.map (cover H).head, z.1 ∉ Y at h
  change returnNetwork_aux_way H γ Y (mate t) (mate s) (l.map (γ ∘ Prod.fst)).sum
  induction l generalizing s with
  | nil =>
    rw [Follows] at hl
    subst t
    exact ⟨⟨_,_,[],rfl⟩,rfl,rfl,fun v hv ↦ by
      rw [List.mem_singleton.mp hv]; exact h s List.mem_cons_self,rfl⟩
  | cons a l ih =>
    rw [Follows] at hl
    simp only [List.map_cons,List.sum_cons]
    rw [add_comm]
    apply returnNetwork_aux_join (ih _ hl.2 (fun _ hz ↦ h _ (List.mem_cons_of_mem _ hz)))
    rw [← hl.1] at h ⊢
    have ht := h _ List.mem_cons_self
    have hh := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have back : Follows (cover H) (mate ((cover H).head a)) [(a.1,!a.2)]
        (mate ((cover H).tail a)) := by
      rcases a with ⟨e,_|_⟩ <;> simp [Follows,cover,SignedCycles.cover,mate]
    refine ⟨⟨_,_,_,back⟩,rfl,rfl,?_,by simp [Fence.label]⟩
    intro u hu
    change u ∈ mate ((cover H).head a) :: [(cover H).head (a.1,!a.2)] at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hh
    · rw [List.mem_singleton.mp hu,show (cover H).head (a.1,!a.2) =
        mate ((cover H).tail a) from back.2]
      exact ht

private theorem returnNetwork_aux_detect {Ω : Finset V → Set (State V)} (gen : Generating H γ p.P Ω)
    (χ : Character G) (ne : χ ≠ 0) {X : Finset V} (size : X.card ≤ p.P)
    (hx : WithComponent H Ω X x) :
    ∃ g, returnNetwork_aux_way H γ X x x g ∧ χ g ≠ 0 := by
  obtain ⟨_,_,cl⟩ := gen X size
  have cycle : ∃ L : SimpleCycle (cover H), (∀ y ∈ L.toWalk.verts, y ∈ Ω X) ∧
      χ (Fence.label γ L.toWalk) ≠ 0 := by
    by_contra! all
    apply ne
    have top : (⊤ : AddSubgroup G) ≤ χ.ker := by
      rw [← cl,AddSubgroup.closure_le]
      rintro _ ⟨L,h,rfl⟩
      exact all L h
    exact DFunLike.ext _ _ fun g ↦ top (show g ∈ (⊤ : AddSubgroup G) from trivial)
  obtain ⟨L,m,h⟩ := cycle
  have cy : returnNetwork_aux_way H γ X L.start L.start (Fence.label γ L.toWalk) := by
    refine ⟨L.toWalk,rfl,L.closed,?_,rfl⟩
    intro y hy
    exact anchoredFences_aux_fst (zeroLabelFenceFromRootedWall_aux_component gen size (m _ hy) y (m _ hy)).1
  obtain ⟨⟨U,s,t,a⟩,⟨V',u,v,b⟩⟩ := hx _ (m _ List.mem_cons_self)
  have left : returnNetwork_aux_way H γ X x L.start (Fence.label γ U) := ⟨U,s,t,a,rfl⟩
  have right : returnNetwork_aux_way H γ X L.start x (Fence.label γ V') := ⟨V',u,v,b,rfl⟩
  by_cases test : χ (Fence.label γ U + Fence.label γ V') = 0
  · refine ⟨_,returnNetwork_aux_join (returnNetwork_aux_join left cy) right,?_⟩
    rw [add_right_comm,map_add,test,zero_add]; exact h
  · exact ⟨_,returnNetwork_aux_join left right,test⟩

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

/-- Keep the accumulated label in G. Comparing its image under the character
gives the test, and each state still has at most |G| copies. -/
private def returnNetwork_aux_colors (H : SignedGraph V E) (γ : E → G) :
    GainMultidigraph (State V × G) ((E × Bool) × G) ℤ where
  tail a := ((cover H).tail a.1,a.2)
  head a := ((cover H).head a.1,a.2+γ a.1.1)
  gain _ := 0

omit [Fintype G] in
private theorem returnNetwork_aux_colorWalk {γ : E → G} {X : Finset (State V × G)} {x y : State V} {g : G}
    (path : returnNetwork_aux_way H γ (↑(X.image fun z ↦ z.1.1)) x y g) (u : G) :
    ∃ W : Walk (returnNetwork_aux_colors H γ), W.start = (x,u) ∧ W.finish = (y,u+g) ∧ W.Avoids X := by
  obtain ⟨⟨x,y,l,f⟩,rfl,rfl,h,rfl⟩ := path
  change ∀ z ∈ x :: l.map (cover H).head, z.1 ∉ X.image (fun z ↦ z.1.1) at h
  change ∃ W : Walk (returnNetwork_aux_colors H γ), W.start = (x,u) ∧
    W.finish = (y,u+(l.map (γ ∘ Prod.fst)).sum) ∧ W.Avoids X
  induction l generalizing x u with
  | nil =>
    rw [Follows] at f
    subst y
    refine ⟨⟨(x,u),(x,u),[],rfl⟩,rfl,by simp,?_⟩
    intro z hz a
    rw [List.mem_singleton.mp hz] at a
    exact h _ List.mem_cons_self (mem_image_of_mem (fun z : State V × G ↦ z.1.1) a)
  | cons b l ih =>
    rw [Follows] at f
    obtain ⟨⟨v,w,t,s⟩,e,d,a⟩ := ih (u+γ b.1) _ f.2 (fun _ g ↦ h _ (List.mem_cons_of_mem _ g))
    change v = _ at e
    subst v
    refine ⟨⟨(x,u),w,(b,u)::t,⟨Prod.ext f.1 rfl,s⟩⟩,rfl,?_,?_⟩
    · simpa [add_assoc] using d
    intro z hz g
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h _ List.mem_cons_self (mem_image_of_mem (fun z : State V × G ↦ z.1.1) g)
    · exact a _ hz g

omit [Fintype G] in
private theorem returnNetwork_aux_projection {γ : E → G} (P : ArcPath (returnNetwork_aux_colors H γ)) :
    ∃ W : Walk (cover H), W.start = P.start.1 ∧ W.finish = P.finish.1 ∧
      W.verts = P.toWalk.verts.map Prod.fst ∧ P.start.2 + Fence.label γ W = P.finish.2 := by
  have proj {x y l} (h : Follows (returnNetwork_aux_colors H γ) x l y) :
      Follows (cover H) x.1 (l.map Prod.fst) y.1 ∧
        x.2 + (l.map fun a ↦ γ a.1.1).sum = y.2 := by
    induction l generalizing x with
    | nil =>
      rw [Follows] at h
      subst y; exact ⟨rfl,by simp⟩
    | cons a l ih =>
      rw [Follows] at h
      rw [← h.1]
      obtain ⟨f,s⟩ := ih h.2
      exact ⟨⟨rfl,f⟩,by simp only [List.map_cons,List.sum_cons,← add_assoc]; exact s⟩
  obtain ⟨f,s⟩ := proj P.follows
  refine ⟨⟨_,_,_,f⟩,rfl,rfl,?_,?_⟩
  · simp only [Walk.verts,List.map_cons,List.map_map]; rfl
  · simp only [Fence.label,List.map_map]; exact s

private theorem returnNetwork_aux_visits {γ : E → G} {n : ℕ} (P : ArcLinkage (returnNetwork_aux_colors H γ) n)
    (x : State V) : ∑ i, ((P.path i).toWalk.verts.map Prod.fst).count x ≤ Fintype.card G := by
  have count (l : List (State V × G)) :
      (l.map Prod.fst).count x = ∑ g : G, l.count (x,g) := by
    induction l with
    | nil => simp
    | cons z l ih =>
      obtain ⟨y,g⟩ := z
      simp only [List.map_cons,List.count_cons,beq_iff_eq,Prod.mk.injEq,sum_add_distrib,ih]
      by_cases e : y = x <;> simp [e]
  simp_rw [count]
  rw [sum_comm]
  apply le_trans _ (show ∑ _ : G, (1 : ℕ) ≤ Fintype.card G by simp)
  refine sum_le_sum fun g _ ↦ ?_
  by_cases h : ∃ i, (x,g) ∈ (P.path i).toWalk.verts
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i]
    · exact List.nodup_iff_count_le_one.mp (P.path i).simple _
    · exact fun k _ ne ↦ List.count_eq_zero_of_not_mem (fun hk ↦ P.disjoint ne hk hi)
    · simp
  · push Not at h
    simp [List.count_eq_zero_of_not_mem (h _)]

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

private def returnNetwork_aux_theta (Ξ : OneState H) (g : G) (x : State V) := if x ∈ Ξ.states then (0 : G) else g

private def returnNetwork_aux_test (Ξ : OneState H) (γ : E → G) (χ : Character G) (g : G)
    (W : Walk (cover H)) :=
  χ (returnNetwork_aux_theta Ξ g W.start) + χ (Fence.label γ W) ≠ χ (returnNetwork_aux_theta Ξ g W.finish)

attribute [-simp] List.map_take in
private theorem returnNetwork_aux_rule {B : Buffers p r} (γ : E → G) (χ : Character G) (g : G)
    (L : WalkFamily F (.inner B)) (all : ∀ i, returnNetwork_aux_test Ξ γ χ g (L.walk i)) :
    Rule L (returnNetwork_aux_test Ξ γ χ g) := by
  intro i S zero last mem
  let M := L.walk i
  let value (k) := χ (returnNetwork_aux_theta Ξ g M.start) + χ (((M.arcs.take k).map (γ ∘ Prod.fst)).sum)
  let test (k : ℕ) := ∃ x, M.verts[k]? = some x ∧ value k = χ (returnNetwork_aux_theta Ξ g x)
  let A := S.filter test
  have ne : A.Nonempty := ⟨0,mem_filter.mpr ⟨zero,M.start,rfl,by simp [value]⟩⟩
  let k := A.max' ne
  obtain ⟨hk,x,hx,bx⟩ := mem_filter.mp (A.max'_mem ne)
  have lt : k < M.arcs.length := by
    have le := (List.getElem?_eq_some_iff.mp hx).choose
    simp only [Walk.verts,List.length_cons,List.length_map] at le
    change M.verts[k]? = some x at hx
    by_contra! h
    have eq : k = M.arcs.length := by unfold k at *; omega
    rw [eq,Walk.verts,marking_aux_last M.follows] at hx
    change value k = _ at bx
    rw [eq,← Option.some.inj hx] at bx
    apply all i
    simpa [returnNetwork_aux_test,Fence.label,M,value] using bx
  let T := S.filter (k < ·)
  have non : T.Nonempty := ⟨_,mem_filter.mpr ⟨last,lt⟩⟩
  let l := T.min' non
  obtain ⟨hl,kl⟩ := mem_filter.mp (T.min'_mem non)
  obtain ⟨y,hy,_⟩ := mem l hl
  obtain ⟨η,seg,h₁,h₂⟩ := zeroLabelFenceFromRootedWall_aux_segment M hx hy kl
  refine ⟨k,hk,l,hl,?_,η,seg,?_⟩
  · exact fun j hj h ↦ h.2.not_ge (T.min'_le _ (mem_filter.mpr ⟨hj,h.1⟩))
  intro h
  apply (show k < l from kl).not_ge (A.le_max' _ (mem_filter.mpr ⟨hl,y,hy,?_⟩))
  have e : M.arcs.take l = M.arcs.take k ++ η.arcs := by
    rw [seg.2.2.2,← List.take_add,Nat.add_sub_of_le (show k ≤ l from kl.le)]
  rw [h₁,h₂,← bx] at h
  unfold value
  rw [e,List.map_append,List.sum_append,map_add,← add_assoc]
  exact h

/-- Lift a detecting walk through a surviving nail and apply Lemma H.1 in the
labelled cover. The projection counts repeated visits with multiplicity. -/
private theorem returnNetwork_aux_family [Fintype V] {Ω : Finset V → Set (State V)} {γ : E → G}
    (gen : Generating H γ p.P Ω) {B : Buffers p r} (nail : NailProperty F B Ω p.P)
    (χ : Character G) (ne : χ ≠ 0) (g : G) :
    ∃ L : WalkFamily F (.inner B), p.P ≤ L.size ∧ Rule L (returnNetwork_aux_test Ξ γ χ g) := by
  let N (x : State V) := InnerNail F (.inner B) x.1
  let S := univ.filter fun z : State V × G ↦ N z.1 ∧ χ z.2 = χ (returnNetwork_aux_theta Ξ g z.1)
  let T := univ.filter fun z : State V × G ↦ N z.1 ∧ χ z.2 ≠ χ (returnNetwork_aux_theta Ξ g z.1)
  obtain ⟨D,s,t⟩ := mengersTheorem (returnNetwork_aux_colors H γ).digraph S T p.P (by
    intro X size
    let Z := X.image fun x ↦ x.1.1
    have sz : Z.card ≤ p.P := card_image_le.trans size.le
    obtain ⟨u,hu,h⟩ := nail Z sz
    have start : ∃ x : State V, N x ∧ WithComponent H Ω Z x := by
      rcases h with h|h
      · exact ⟨_,⟨u,hu,.inl rfl⟩,h⟩
      · exact ⟨_,⟨u,hu,.inr rfl⟩,h⟩
    obtain ⟨x,hx,ok⟩ := start
    obtain ⟨v,path,diff⟩ := returnNetwork_aux_detect gen χ ne sz ok
    obtain ⟨M,a,b,c⟩ := returnNetwork_aux_colorWalk (X := X) path (returnNetwork_aux_theta Ξ g x)
    obtain ⟨W,start,finish,verts⟩ := WallAccess.dirWalk_of_walk M
    refine ⟨(x,returnNetwork_aux_theta Ξ g x),mem_filter.mpr ⟨mem_univ _,hx,rfl⟩,
      (x,returnNetwork_aux_theta Ξ g x+v),mem_filter.mpr ⟨mem_univ _,hx,?_⟩,
      W,start.trans a,finish.trans b,fun y hy ↦ c _ (verts ▸ hy)⟩
    simpa [map_add] using diff)
  choose P a b c using fun i ↦ WallAccess.arcPath_of_dirPath (D := returnNetwork_aux_colors H γ) (D.paths i)
  let L : ArcLinkage (returnNetwork_aux_colors H γ) p.P := ⟨P,fun i j ne ↦ by
    dsimp only; rw [c,c]; exact D.disjoint ne⟩
  choose W first last verts gain using fun i ↦ returnNetwork_aux_projection (P i)
  have beg (i) : N (P i).start.1 ∧ χ (P i).start.2 = χ (returnNetwork_aux_theta Ξ g (P i).start.1) :=
    (mem_filter.mp (s (mem_image.mpr ⟨i,mem_univ _,(a i).symm⟩))).2
  have fin (i) : N (P i).finish.1 ∧ χ (P i).finish.2 ≠ χ (returnNetwork_aux_theta Ξ g (P i).finish.1) :=
    (mem_filter.mp (t (mem_image.mpr ⟨i,mem_univ _,(b i).symm⟩))).2
  have good (i) : returnNetwork_aux_test Ξ γ χ g (W i) := by
    unfold returnNetwork_aux_test
    rw [first,last,← (beg i).2,← map_add,gain]
    exact (fin i).2
  have pos (i) : (W i).arcs ≠ [] := by
    intro e
    have h := (W i).follows
    rw [e,Follows] at h
    apply good i
    simp [Fence.label,e,h]
  have visits (x) : ∑ i, (W i).verts.count x ≤ Fintype.card G := by
    simp_rw [verts]
    exact returnNetwork_aux_visits L x
  let R : WalkFamily F (.inner B) :=
    ⟨p.P,W,pos,fun i ↦ by rw [first]; exact (beg i).1,
      fun i ↦ by rw [last]; exact (fin i).1,visits⟩
  exact ⟨R,le_rfl,returnNetwork_aux_rule γ χ g R good⟩

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

/-- Index the tests by nonzero characters and elements of G. The character count
of Lemma I.4 applies via the embedding of the additive circle into ℂ. -/
private theorem returnNetwork_aux_tests (p : Parameters G) :
    ∃ t ≤ p.T, ∃ (χ : Fin t → Character G) (g : Fin t → G), (∀ i, χ i ≠ 0) ∧
      ∀ ψ : Character G, ψ ≠ 0 → ∀ v : G, ∃ i, χ i = ψ ∧ g i = v := by
  let f (ψ : Character G) : AddChar G ℂ := {
    toFun := fun v ↦ (AddCircle.toCircle (ψ v) : ℂ)
    map_zero_eq_one' := by simp
    map_add_eq_mul' := fun a b ↦ by simp [AddCircle.toCircle_add] }
  have inj : Function.Injective f := by
    intro ψ χ eq
    ext v
    apply AddCircle.injective_toCircle one_ne_zero
    exact Subtype.ext (DFunLike.congr_fun eq v)
  let : Fintype (Character G) := Fintype.ofInjective f inj
  have small : Fintype.card (Character G) ≤ Fintype.card G :=
    (Fintype.card_le_of_injective f inj).trans_eq
      (GroupOptimization.DeltaModularIP.Cut.characters G).1
  let T := G × {χ : Character G // χ ≠ 0}
  let e := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T,?_,fun i ↦ (e i).2.val,fun i ↦ (e i).1,fun i ↦ (e i).2.property,?_⟩
  · unfold T Parameters.T
    rw [Fintype.card_prod,Fintype.card_subtype_compl (fun ψ : Character G ↦ ψ = 0)]
    simp only [Fintype.card_subtype_eq]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right small 1)).trans (Nat.le_add_right ..)
  · intro ψ h v
    exact ⟨e.symm (v,⟨ψ,h⟩),by simp,by simp⟩

private theorem returnNetwork_aux_adj {a : Atom V r w} (ha : a ∈ F.atoms) :
    a.src.1.val ≤ a.dst.1.val ∧ a.dst.1.val ≤ a.src.1.val+1 ∧
    a.src.2.val ≤ a.dst.2.val+1 ∧ a.dst.2.val ≤ a.src.2.val+1 := by
  rcases ha.2 with ⟨u,rfl|rfl|rfl⟩|⟨d,rfl⟩
  · simp
  · simp
  · simp
  · dsimp
    rcases d.follows with ⟨e,h⟩|⟨e,h|⟨h,_⟩⟩
    · split at h <;> omega
    · omega
    · cases h

private def returnNetwork_aux_far (p : Parameters G) (O : Fence.Box) (a : Atom V r w) :=
  a.src.1.val+p.cL < O.i₀ ∨ O.i₁+p.cL ≤ a.src.1.val

private theorem returnNetwork_aux_select (A : Finset (Atom V r w)) (size : A.card ≤ 2*p.T*p.M)
    {O : Fin p.cN → Fence.Box} (sep : Separated p O) :
    ∃ i, ∀ a ∈ A, returnNetwork_aux_far p (O i) a := by
  by_contra! bad
  choose a ha hit using bad
  have mem (i) : (a i).src.1.val ∈ Set.Ico ((O i).i₀-p.cL) ((O i).i₁+p.cL) := by
    have h := hit i
    unfold returnNetwork_aux_far at h
    constructor <;> omega
  have inj : Function.Injective a := by
    intro i j eq
    by_contra ne
    have t := mem i
    rw [eq] at t
    exact Set.disjoint_left.mp (sep.1 ne) t (mem j)
  have h := card_le_card_of_injOn (s := univ) (t := A) a (fun i _ ↦ ha i) inj.injOn
  rw [card_univ,Fintype.card_fin] at h
  have e : p.cN = 10*(p.T*p.M)+10 := by unfold Parameters.cN; ring
  rw [Nat.mul_assoc] at size
  omega

private def returnNetwork_aux_contact (F : Alternating Ξ r w) (B : Buffers p r)
    (O : Fence.Box) (X : Finset V) (x : State V) :=
  ∃ a ∈ markingAtoms F (.inner B), x.1 ∈ a.vertices ∧ returnNetwork_aux_far p O a ∧ ¬ Spoiled F X a

private def returnNetwork_aux_supply (F : Alternating Ξ r w) (B : Buffers p r)
    (O : Fence.Box) (γ : E → G) :=
  ∀ X : Finset V, X.card ≤ p.m → ∀ χ : Character G, χ ≠ 0 → ∀ g,
    ∃ W : Walk (cover H), Survives W (↑X ∪ forbidden F O) ∧
      returnNetwork_aux_contact F B O X W.start ∧ returnNetwork_aux_contact F B O X W.finish ∧ returnNetwork_aux_test Ξ γ χ g W

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

/-- The assigned row of each marked atom excludes at most one box. Every forbidden
vertex of the selected box belongs to an eligible atom in its enlarged row interval. -/
private theorem returnNetwork_aux_choose [Fintype V] [Fintype E] (hH : Loopless H)
    {γ : E → G} {Ω : Finset V → Set (State V)} (gen : Generating H γ p.P Ω)
    {B : Buffers p r} (nail : NailProperty F B Ω p.P)
    {O : Fin p.cN → Fence.Box} (boxes : UsableBoxes F B O) :
    ∃ k, returnNetwork_aux_supply F B (O k) γ := by
  obtain ⟨t,ht,χ,g,ne,all⟩ := returnNetwork_aux_tests p
  choose L sizes rules using fun i ↦ returnNetwork_aux_family gen nail (χ i) (ne i) (g i)
  let Q := fun i ↦ returnNetwork_aux_test Ξ γ (χ i) (g i)
  obtain ⟨A⟩ := marking p H hH Ξ F (.inner B) t ht L Q rules sizes
  have sz : A.marked.card ≤ 2*p.T*p.M :=
    A.bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht))
  obtain ⟨k,far⟩ := returnNetwork_aux_select A.marked sz boxes.1
  refine ⟨k,?_⟩
  intro X size ψ nonzero z
  obtain ⟨i,rfl,rfl⟩ := all ψ nonzero z
  obtain ⟨j,free,clean⟩ := (damage p H hH Ξ F (.inner B) t ht L Q rules sizes A X size).2.2.2.2.2 i
  let W := A.η i j
  have close {a : Atom V r w} (ha : a ∈ F.atoms) (h : a.src ∈ (O k).cells r w ∨
      a.dst ∈ (O k).cells r w) :
      a ∈ markingAtoms F (.inner B) ∧ ¬ returnNetwork_aux_far p (O k) a := by
    obtain ⟨_,_,l,u,_,_⟩ := (boxes.2 k).1
    have ⟨e,f,_⟩ := returnNetwork_aux_adj ha
    have : 1 ≤ p.cL := by unfold Parameters.cL; omega
    change (a ∈ F.atoms ∧ B.Inner a.src.1 ∧ B.Inner a.dst.1) ∧ _
    unfold Buffers.Inner returnNetwork_aux_far
    rcases h with ⟨⟨a,b⟩,_⟩|⟨⟨a,b⟩,_⟩ <;> exact ⟨⟨ha,by omega⟩,by omega⟩
  refine ⟨W,?_,?_,?_,A.property i j⟩
  · intro x hx h
    obtain ⟨_,a,ha,m,v⟩ := zeroLabelFenceFromRootedWall_aux_forbidden (h.resolve_left (free _ hx))
    have ok := close ha v
    exact ok.2 (far _ (A.covered i j _ hx _ ok.1 m))
  · obtain ⟨s,_,⟨x,hx,a,ha,mem⟩,_,_,e,_⟩ := A.piece i j
    rw [Option.some.inj (hx.symm.trans e)] at mem
    exact ⟨a,ha,mem,far _ (A.covered i j _ List.mem_cons_self _ ha mem),clean _ ha.1 (.inl mem)⟩
  · obtain ⟨_,s,_,⟨x,hx,a,ha,mem⟩,_,_,e,_⟩ := A.piece i j
    rw [Option.some.inj (hx.symm.trans e)] at mem
    have last : W.finish ∈ W.verts := List.mem_of_getElem? (marking_aux_last W.follows)
    exact ⟨a,ha,mem,far _ (A.covered i j _ last _ ha mem),clean _ ha.1 (.inr mem)⟩

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

local notation "Route" => thinningToLabelZero_aux_route
local notation "catR" => thinningToLabelZero_aux_append

private theorem returnNetwork_aux_index (P : ArcPath (cover H)) {a : E × Bool} (ha : a ∈ P.arcs) :
    P.toWalk.verts[P.arcs.idxOf a]? = some ((cover H).tail a) ∧
    P.toWalk.verts[P.arcs.idxOf a+1]? = some ((cover H).head a) := by
  have lt := List.idxOf_lt_length_of_mem ha
  have get : P.arcs[P.arcs.idxOf a]? = some a := by
    rw [List.getElem?_eq_getElem lt,List.getElem_idxOf]
  constructor
  · unfold Walk.verts
    rw [← returnNetwork_aux_verts P.follows,List.getElem?_append_left (by simpa using lt),
      List.getElem?_map,get]; rfl
  · unfold Walk.verts
    rw [List.getElem?_cons_succ,List.getElem?_map,get]; rfl

private theorem returnNetwork_aux_oneIndex (P : ArcPath (cover H)) {i j : ℕ} {x y : State V}
    (a : P.toWalk.verts[i]? = some x) (b : P.toWalk.verts[j]? = some y) (e : x = y) :
    i = j := by
  obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨v,rfl⟩ := List.getElem?_eq_some_iff.mp b
  exact P.simple.getElem_inj_iff.mp e

private def returnNetwork_aux_near (C : Cut F O) (z : Port O w) (i : ℕ) : Prop :=
  let k := (F.gap (C.link z)).arcs.idxOf (C.arc z)
  if z.1 = .A then i ≤ k else k < i

private def returnNetwork_aux_insidePort (C : Cut F O) (z : Port O w) (v : V) :=
  ∃ (x : State V) (i : ℕ), x.1 = v ∧ (F.gap (C.link z)).toWalk.verts[i]? = some x ∧ returnNetwork_aux_near C z i

private theorem returnNetwork_aux_insideSite {z : Port O w} {v : V} (h : returnNetwork_aux_insidePort C z v)
    (off : v ∉ boxVertices F O) :
    ∃ x ∈ interior (F.gap (C.link z)), x.1 = v := by
  obtain ⟨x,i,rfl,m,near⟩ := h
  refine ⟨x,⟨List.mem_of_getElem? m,?_⟩,rfl⟩
  have lt := List.idxOf_lt_length_of_mem (C.chosen z)
  have side := (C.side z).2
  unfold returnNetwork_aux_near at near
  dsimp only at near
  rintro (a|a)
  · have eq : i = 0 := returnNetwork_aux_oneIndex _ m rfl a
    have inside : (C.link z).src ∈ O.cells r w := side.mpr (by split at near <;> first | assumption | omega)
    apply off
    rw [a,(F.links _).2.2.1]
    exact ⟨_,.inl ⟨_,inside,marking_aux_finish _⟩,rfl⟩
  · have e := Set.mem_singleton_iff.mp a
    have eq := returnNetwork_aux_oneIndex _ m (marking_aux_last (F.gap (C.link z)).follows) e
    have n : z.1 ≠ .A := by intro h; rw [ite_eq_left h] at near; omega
    have inside := ((C.side z).1.2.resolve_left (fun h ↦ n (side.mp h.1))).2
    apply off
    rw [e,(F.links _).2.2.2]
    exact ⟨_,.inl ⟨_,inside,List.mem_cons_self⟩,rfl⟩

private theorem returnNetwork_aux_notOutside {v : V} (h : ¬ C.Outside (.inl v))
    (off : v ∉ boxVertices F O) : ∃ z, returnNetwork_aux_insidePort C z v := by
  change ¬ ∀ e, C.Inner e → C.hat.left e ≠ .inl v ∧ C.hat.right e ≠ .inl v at h
  push Not at h
  obtain ⟨e,inner,bad⟩ := h
  have endpt : C.hat.left e = .inl v ∨ C.hat.right e = .inl v := or_iff_not_imp_left.mpr bad
  rcases e with e|⟨z,_|_⟩
  · have old : H.left e.val = v ∨ H.right e.val = v := endpt.imp Sum.inl.inj Sum.inl.inj
    rcases (show Cut.BoxGrid F O e.val ∨ ∃ t, C.TowardBox t e.val from inner) with grid|⟨z,a,ha,eq,lt⟩
    · exact (off (old.elim (fun m ↦ m ▸ grid.2.1) (fun m ↦ m ▸ grid.2.2))).elim
    have h := mt (returnNetwork_aux_orient (H := H) (a := a) (· ≠ v)).mpr (show ¬ (H.left a.1 ≠ v ∧ H.right a.1 ≠ v)
      by rw [eq]; exact fun s ↦ old.elim s.1 s.2)
    have pos := returnNetwork_aux_index _ ha
    refine ⟨z,?_⟩
    by_cases m : ((cover H).tail a).1 = v
    · exact ⟨_,_,m,pos.1,by unfold returnNetwork_aux_near; split_ifs at * <;> omega⟩
    · exact ⟨_,_,Classical.byContradiction fun g ↦ h ⟨m,g⟩,pos.2,
        by unfold returnNetwork_aux_near; split_ifs at * <;> omega⟩
  · have side : z.1 = .A := inner
    exact ⟨z,_,_,Sum.inl.inj (endpt.resolve_right (by simp [Cut.hat])),(returnNetwork_aux_index _ (C.chosen z)).1,
      by simp [returnNetwork_aux_near,side]⟩
  · have side : z.1 = .B := inner
    exact ⟨z,_,_,Sum.inl.inj (endpt.resolve_left (by simp [Cut.hat])),(returnNetwork_aux_index _ (C.chosen z)).2,
      by simp [returnNetwork_aux_near,side]⟩

private theorem returnNetwork_aux_unblocked (C : Cut F O) {v : V} (h : v ∉ forbidden F O) :
    C.Outside (.inl v) := by
  by_contra bad
  have off : v ∉ boxVertices F O := fun a ↦ h (.inl a)
  obtain ⟨z,hz⟩ := returnNetwork_aux_notOutside bad off
  exact h (.inr ⟨_,(C.side z).1,returnNetwork_aux_insideSite hz off⟩)

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

local notation "Route" => thinningToLabelZero_aux_route
local notation "catR" => thinningToLabelZero_aux_append

private theorem returnNetwork_aux_stubOutside {z : Port O w} {x : State V} {i : ℕ}
    (h : (F.gap (C.link z)).toWalk.verts[i]? = some x)
    (far : ¬ returnNetwork_aux_near C z i) (off : x.1 ∉ boxVertices F O) : C.Outside (.inl x.1) := by
  by_contra no
  obtain ⟨t,ht⟩ := returnNetwork_aux_notOutside no off
  obtain ⟨y,hy,e⟩ := returnNetwork_aux_insideSite ht off
  have hx : x ∈ sites (F.gap (C.link z)) := List.mem_of_getElem? h
  obtain rfl := Ξ.one ((F.links _).1.1 hy.1) ((F.links _).1.1 hx) e
  have eq : C.link t = C.link z := by
    by_contra ne
    apply Set.disjoint_left.mp (F.separate ne) hy
    refine ⟨hx,?_⟩
    rintro (a|a)
    · apply Set.disjoint_left.mp (F.fresh _ (C.link z).src) hy
      rw [a,(F.links _).2.2.1]; exact marking_aux_finish _
    · apply Set.disjoint_left.mp (F.fresh _ (C.link z).dst) hy
      rw [Set.mem_singleton_iff.mp a,(F.links _).2.2.2]; exact List.mem_cons_self
  have tz : t = z := by
    refine Prod.ext ?_ (Subtype.ext ((C.column t).symm.trans (eq.symm ▸ C.column z)))
    have sides := (C.side t).2
    rw [eq,(C.side z).2] at sides
    cases hz : z.1 <;> cases ht : t.1 <;> simp [hz,ht] at sides ⊢
  subst t
  obtain ⟨y,j,e,g,n⟩ := ht
  have a := returnNetwork_aux_oneIndex _ g h (Ξ.one ((F.links _).1.1 (List.mem_of_getElem? g))
    ((F.links _).1.1 hx) e)
  exact far (a ▸ n)

private theorem returnNetwork_aux_stubEnds (C : Cut F O) (z : Port O w) {a : E × Bool}
    (ha : a ∈ (F.gap (C.link z)).arcs) :
    (z.1 = .B → (F.gap (C.link z)).arcs.idxOf a ≤ (F.gap (C.link z)).arcs.idxOf (C.arc z) →
      C.Outside (.inl ((cover H).tail a).1)) ∧
    (z.1 = .A → (F.gap (C.link z)).arcs.idxOf (C.arc z) ≤ (F.gap (C.link z)).arcs.idxOf a →
      C.Outside (.inl ((cover H).head a).1)) := by
  have pos := returnNetwork_aux_index _ ha
  exact ⟨fun e le ↦ returnNetwork_aux_stubOutside (z := z) pos.1 (by simpa [returnNetwork_aux_near,e]) ((returnNetwork_aux_linkOut C z ha).1 e),
    fun e le ↦ returnNetwork_aux_stubOutside (z := z) pos.2 (by simpa [returnNetwork_aux_near,e]) ((returnNetwork_aux_linkOut C z ha).2 e)⟩

private def returnNetwork_aux_ban (C : Cut F O) (X : Finset (V ⊕ Port O w)) :=
  {v | v ∈ X ∨ ¬ C.Outside v}

private def returnNetwork_aux_ext (C : Cut F O) (γ : E → G) (X : Finset (V ⊕ Port O w)) :=
  returnNetwork_aux_way C.hat (C.hatLabel γ) (returnNetwork_aux_ban C X)

omit [Fintype G] in
private theorem returnNetwork_aux_zero {γ : E → G} {X : Finset (V ⊕ Port O w)}
    {x y : State (V ⊕ Port O w)}
    (h : Route C.hat {u | u.1 ∉ returnNetwork_aux_ban C X} {a | C.hatLabel γ a.1 = 0} x y) :
    returnNetwork_aux_ext C γ X x y 0 := by
  obtain ⟨l,hl,a,s⟩ := h
  exact ⟨⟨_,_,l,hl⟩,rfl,rfl,s,List.sum_eq_zero fun v hv ↦ by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact a _ hi⟩

omit [Fintype G] in
/-- Follow the outer part of a split link, including the half incident to the port.
Simplicity of the original link separates the stub from every inner edge. -/
private theorem returnNetwork_aux_stub (C : Cut F O) {γ : E → G} (zero : ZeroLabel F γ)
    {X : Finset (V ⊕ Port O w)} {z : Port O w} (intact : Cut.Intact F X z) :
    (z.1 = .A → returnNetwork_aux_ext C γ X (returnNetwork_aux_portState V z)
      (returnNetwork_aux_oldState O w (F.ξ (C.link z).dst).start) 0) ∧
    (z.1 = .B → returnNetwork_aux_ext C γ X (returnNetwork_aux_oldState O w (F.ξ (C.link z).src).finish)
      (returnNetwork_aux_portState V z) 0) := by
  let L := F.gap (C.link z)
  have free (x) (h : x ∈ sites L) (off : C.Outside (.inl x.1)) :
      Sum.inl x.1 ∉ returnNetwork_aux_ban C X := fun m ↦ m.elim
    (intact.1 x (.inr ⟨C.link z,C.column z,((C.side z).1.1.1).symm.trans (C.column z),h⟩))
    (fun g ↦ g off)
  have hp : Sum.inr z ∉ returnNetwork_aux_ban C X := fun m ↦ m.elim (intact.2 z rfl) (fun g ↦ g trivial)
  have ends := returnNetwork_aux_ends (C.chosen z)
  have ok := returnNetwork_aux_stubEnds C z (C.chosen z)
  obtain ⟨⟨l,p,a,s⟩,⟨m,q,b,t⟩⟩ := returnNetwork_aux_split L (C.chosen z)
  let U := {x : State V | Sum.inl x.1 ∉ returnNetwork_aux_ban C X}
  constructor
  · intro side
    have u := free _ ends.2.1 (ok.2 side le_rfl)
    have tail : Route H U {a | a ∈ L.arcs ∧ L.arcs.idxOf (C.arc z) < L.arcs.idxOf a}
        ((cover H).head (C.arc z)) L.finish := by
      refine ⟨m,q,b,?_⟩
      intro x hx
      apply free x (t x hx)
      rcases List.mem_cons.mp hx with rfl|h
      · exact ok.2 side le_rfl
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact (returnNetwork_aux_stubEnds C z (b _ hi).1).2 side (b _ hi).2.le
    rw [show L.finish = _ from (F.links (C.link z)).2.2.2] at tail
    apply returnNetwork_aux_zero
    apply thinningToLabelZero_aux_append (y := returnNetwork_aux_oldState O w ((cover H).head (C.arc z)))
    · refine ⟨[(.inr (z,true),true)],⟨rfl,?_⟩,?_,?_⟩
      · simp [Follows,cover,Cut.hat,SignedCycles.cover,returnNetwork_aux_oldState]
      · intro a ha; rw [List.mem_singleton.mp ha]; rfl
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hp
        · rw [List.mem_singleton.mp hx]; exact u
    · refine returnNetwork_aux_lift tail (fun _ h ↦ h) ?_
      rintro i ⟨hi,gt⟩
      exact ⟨returnNetwork_aux_keep C z hi (fun e ↦ gt.ne (congrArg L.arcs.idxOf e.symm)),
        zero i (.inr ⟨_,trivial,trivial,hi⟩)⟩
  · intro side
    have u := free _ ends.1 (ok.1 side le_rfl)
    have pref : Route H U {a | a ∈ L.arcs ∧ L.arcs.idxOf a < L.arcs.idxOf (C.arc z)}
        L.start ((cover H).tail (C.arc z)) := by
      refine ⟨l,p,a,?_⟩
      intro x hx
      apply free x (s x hx)
      rw [← returnNetwork_aux_verts p] at hx
      rcases List.mem_append.mp hx with h|h
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
        exact (returnNetwork_aux_stubEnds C z (a _ hi).1).1 side (a _ hi).2.le
      · rw [List.mem_singleton.mp h]; exact ok.1 side le_rfl
    rw [show L.start = _ from (F.links (C.link z)).2.2.1] at pref
    apply returnNetwork_aux_zero
    apply thinningToLabelZero_aux_append (y := returnNetwork_aux_oldState O w ((cover H).tail (C.arc z)))
    · refine returnNetwork_aux_lift pref (fun _ h ↦ h) ?_
      rintro i ⟨hi,lt⟩
      exact ⟨returnNetwork_aux_keep C z hi (fun e ↦ lt.ne (congrArg L.arcs.idxOf e)),
        zero i (.inr ⟨_,trivial,trivial,hi⟩)⟩
    · refine ⟨[(.inr (z,false),true)],⟨rfl,rfl⟩,?_,?_⟩
      · intro a ha; rw [List.mem_singleton.mp ha]; rfl
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact u
        · rw [List.mem_singleton.mp hx]; exact hp

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

local notation "Route" => thinningToLabelZero_aux_route
local notation "catR" => thinningToLabelZero_aux_append

omit [Fintype G] in
private theorem returnNetwork_aux_map {V' E' : Type} {J : SignedGraph V' E'}
    {γ : E → G} {δ : E' → G} {Y : Set V} {Z : Set V'}
    (R : State V → State V' → Prop)
    (uniq : ∀ x u v, R x u → R x v → u = v)
    (safe : ∀ x u, R x u → x.1 ∉ Y → u.1 ∉ Z)
    (step : ∀ a, ((cover H).tail a).1 ∉ Y → ((cover H).head a).1 ∉ Y →
      ∃ b, R ((cover H).tail a) ((cover J).tail b) ∧ R ((cover H).head a) ((cover J).head b) ∧
        δ b.1 = γ a.1)
    {x y u v g} (a : R x u) (b : R y v) (path : returnNetwork_aux_way H γ Y x y g) : returnNetwork_aux_way J δ Z u v g := by
  obtain ⟨⟨s,t,l,f⟩,rfl,rfl,h,rfl⟩ := path
  change R s u at a
  change R t v at b
  change ∀ z ∈ s :: l.map (cover H).head, z.1 ∉ Y at h
  change returnNetwork_aux_way J δ Z u v (l.map (γ ∘ Prod.fst)).sum
  induction l generalizing s u with
  | nil =>
    rw [Follows] at f
    subst t
    obtain rfl := uniq _ _ _ a b
    exact ⟨⟨_,_,[],rfl⟩,rfl,rfl,fun x hx ↦ by
      rw [List.mem_singleton.mp hx]; exact safe s _ a (h _ List.mem_cons_self),rfl⟩
  | cons c l ih =>
    rw [Follows] at f
    have nt := h _ List.mem_cons_self
    have nh := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨d,dc,dh,e⟩ := step c (by rw [f.1]; exact nt) nh
    rw [f.1] at dc
    have start := uniq _ _ _ dc a
    rw [List.map_cons,List.sum_cons]
    apply returnNetwork_aux_join (y := (cover J).head d)
    · refine ⟨⟨u,_,[d],⟨start,rfl⟩⟩,rfl,rfl,?_,by simpa [Fence.label] using e⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact safe _ _ a nt
      · rw [List.mem_singleton.mp hx]; exact safe _ _ dh nh
    · apply ih <;> first | exact dh | exact f.2 | exact fun _ hz ↦ h _ (List.mem_cons_of_mem _ hz)

omit [Fintype G] in
private theorem returnNetwork_aux_record (C : Cut F O) {γ : E → G} {X : Finset (V ⊕ Port O w)}
    {x y g} (path : returnNetwork_aux_way H γ (↑X.toLeft ∪ forbidden F O) x y g) :
    returnNetwork_aux_ext C γ X (returnNetwork_aux_oldState O w x) (returnNetwork_aux_oldState O w y) g := by
  refine returnNetwork_aux_map (fun a b ↦ returnNetwork_aux_oldState O w a = b) (fun _ _ _ i j ↦ i.symm.trans j)
    ?_ ?_ rfl rfl path
  · rintro a _ rfl h m
    exact m.elim (fun i ↦ h (.inl (mem_toLeft.mpr i)))
      (fun i ↦ i (returnNetwork_aux_unblocked C (fun g ↦ h (.inr g))))
  · intro a s t
    have both := (returnNetwork_aux_orient (H := H) (a := a) (· ∉ forbidden F O)).mpr
      ⟨fun h ↦ s (.inr h),fun h ↦ t (.inr h)⟩
    have keep : C.Keep a.1 := by
      refine ⟨?_,.inl both⟩
      intro z e
      rw [← e] at both
      obtain ⟨u,v⟩ := (returnNetwork_aux_orient (H := H) (a := C.arc z) (· ∉ forbidden F O)).mp both
      obtain ⟨l,h⟩ := returnNetwork_aux_gapEnds (C.chosen z)
      rcases (C.side z).1.2 with ⟨m,_⟩|⟨_,m⟩
      · apply u
        rcases l with l|l
        · rw [l]; exact .inl ⟨_,.inl ⟨_,m,marking_aux_finish _⟩,rfl⟩
        · exact .inr ⟨_,(C.side z).1,_,l,rfl⟩
      · apply v
        rcases h with h|h
        · rw [h]; exact .inl ⟨_,.inl ⟨_,m,List.mem_cons_self⟩,rfl⟩
        · exact .inr ⟨_,(C.side z).1,_,h,rfl⟩
    exact ⟨(.inl ⟨_,keep⟩,a.2),(returnNetwork_aux_oldEnds (C := C) keep).1.symm,
      (returnNetwork_aux_oldEnds (C := C) keep).2.symm,rfl⟩

private def returnNetwork_aux_dep (V : Type) (z : Port O w) : State (V ⊕ Port O w) :=
  (.inr z,if z.1 = .A then -1 else 1)

omit [Fintype G] in
private theorem returnNetwork_aux_export {γ : E → G} {X : Finset (V ⊕ Port O w)}
    {z t : Port O w} {g : G} (hz : Cut.Intact F X z) (ht : Cut.Intact F X t)
    (path : returnNetwork_aux_ext C γ X (returnNetwork_aux_dep V z) (mate (returnNetwork_aux_dep V t)) g) :
    C.ExteriorWalk γ X z.1 t.1 g := by
  refine ⟨z,t,rfl,rfl,hz,ht,?_⟩
  change returnNetwork_aux_way C.exterior (fun a ↦ C.hatLabel γ a.val) {v | v.val ∈ X} (C.dep z) (mate (C.dep t)) g
  let R (x : State (V ⊕ Port O w)) (y : State {v // C.Outside v}) := x = (y.1.val,y.2)
  refine returnNetwork_aux_map R ?_ ?_ ?_ (show R (returnNetwork_aux_dep V z) (C.dep z) from rfl)
    (show R (mate (returnNetwork_aux_dep V t)) (mate (C.dep t)) from rfl) path
  · intro x u v a b
    have e := Prod.mk.inj (Eq.trans (Eq.symm a) b)
    exact Prod.ext (Subtype.ext e.1) e.2
  · intro x u h free d
    unfold R at h
    subst x
    exact free (.inl d)
  · intro a s m
    have both := (returnNetwork_aux_orient (H := C.hat) (a := a) C.Outside).mpr
      ⟨Classical.byContradiction fun h ↦ s (.inr h),Classical.byContradiction fun h ↦ m (.inr h)⟩
    refine ⟨(⟨a.1,both⟩,a.2),?_⟩
    rcases a with ⟨_,_|_⟩ <;> exact ⟨rfl,rfl,rfl⟩

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

local notation "Route" => thinningToLabelZero_aux_route
local notation "catR" => thinningToLabelZero_aux_append

variable {X : Finset V} {x y : State V}

private def returnNetwork_aux_lane (F : Alternating Ξ r w) (X : Finset V) (O : Fence.Box) :=
  Route H {x | x.1 ∉ ↑X ∪ forbidden F O} (F.arcs Set.univ)

omit [Fintype G] in
private theorem returnNetwork_aux_laneWay {γ : E → G} (zero : ZeroLabel F γ) {Z : Finset (V ⊕ Port O w)}
    (C : Cut F O) (h : returnNetwork_aux_lane F Z.toLeft O x y) :
    returnNetwork_aux_ext C γ Z (returnNetwork_aux_oldState O w x) (returnNetwork_aux_oldState O w y) 0 := by
  obtain ⟨l,hl,a,s⟩ := h
  exact returnNetwork_aux_record C ⟨⟨_,_,l,hl⟩,rfl,rfl,s,List.sum_eq_zero fun v hv ↦ by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact zero i (a i hi)⟩

private theorem returnNetwork_aux_laneOf {S : Set (Cell r w)} (free : zeroLabelFenceFromRootedWall_aux_safe F X S)
    (off : Disjoint S (O.cells r w)) (h : Route H (F.states S) (F.arcs S) x y) :
    returnNetwork_aux_lane F X O x y := by
  obtain ⟨l,hl,a,s⟩ := h
  refine ⟨l,hl,?_,fun z hz ↦ anchoredFences_aux_away free off z (s _ hz)⟩
  intro b hb
  rcases a b hb with ⟨u,_,m⟩|⟨d,_,_,m⟩
  · exact .inl ⟨u,trivial,m⟩
  · exact .inr ⟨d,trivial,trivial,m⟩

private def returnNetwork_aux_band (O : Fence.Box) (i k : Fin r) :=
  k.val < O.i₀ ∨ O.i₁ ≤ i.val

private def returnNetwork_aux_part (i k : Fin r) (j : Fin w) : Set (Cell r w) :=
  {u | i ≤ u.1 ∧ u.1 ≤ k ∧ u.2 = j}

private theorem returnNetwork_aux_move {i k m : Fin r} {j t : Fin w} (ik : i ≤ k) (km : k ≤ m)
    (band : returnNetwork_aux_band O i m)
    (first : zeroLabelFenceFromRootedWall_aux_safe F X (returnNetwork_aux_part i k j)) (last : zeroLabelFenceFromRootedWall_aux_safe F X (returnNetwork_aux_part k m t))
    (row : zeroLabelFenceFromRootedWall_aux_safe F X {u | u.1 = k}) (dir : if k.val % 2 = 0 then j ≤ t else t ≤ j) :
    returnNetwork_aux_lane F X O (F.ξ (i,j)).start (F.ξ (m,t)).start ∧
    returnNetwork_aux_lane F X O (F.ξ (i,j)).finish (F.ξ (m,t)).finish ∧
    returnNetwork_aux_lane F X O (F.ξ (i,j)).start (F.ξ (m,t)).finish := by
  have clear (S : Set (Cell r w)) (sub : ∀ u ∈ S, i ≤ u.1 ∧ u.1 ≤ m) :
      Disjoint S (O.cells r w) := by
    apply Set.disjoint_left.mpr
    rintro u hu ⟨⟨a,b⟩,_⟩
    have := sub u hu
    unfold returnNetwork_aux_band at band
    omega
  have l := clear _ (show ∀ u ∈ returnNetwork_aux_part i k j, i ≤ u.1 ∧ u.1 ≤ m from
    fun _ h ↦ ⟨h.1,h.2.1.trans km⟩)
  have h := clear _ (show ∀ u ∈ returnNetwork_aux_part k m t, i ≤ u.1 ∧ u.1 ≤ m from
    fun _ h ↦ ⟨ik.trans h.1,h.2.1⟩)
  have a := clear {u | u.1 = k} (fun _ e ↦ by change _ = k at e; rw [e]; exact ⟨ik,km⟩)
  have left := returnNetwork_aux_along (F := F) (S := returnNetwork_aux_part i k j) (U := F.states (returnNetwork_aux_part i k j))
    (fun _ h ↦ h) j i k ik (fun _ x y ↦ ⟨x,y,rfl⟩)
  have right := returnNetwork_aux_along (F := F) (S := returnNetwork_aux_part k m t) (U := F.states (returnNetwork_aux_part k m t))
    (fun _ h ↦ h) t k m km (fun _ x y ↦ ⟨x,y,rfl⟩)
  have start := returnNetwork_aux_spoke (F := F) (S := {u | u.1 = k}) (U := F.states {u | u.1 = k})
    (fun _ h ↦ h) k j t dir (fun _ _ _ ↦ rfl)
  exact ⟨catR (returnNetwork_aux_laneOf first l left.1) (catR (returnNetwork_aux_laneOf row a start.2.1) (returnNetwork_aux_laneOf last h right.1)),
    catR (returnNetwork_aux_laneOf first l left.2) (catR (returnNetwork_aux_laneOf row a start.2.2) (returnNetwork_aux_laneOf last h right.2)),
    catR (returnNetwork_aux_laneOf first l left.1) (catR (returnNetwork_aux_laneOf row a start.1) (returnNetwork_aux_laneOf last h right.2))⟩

private theorem returnNetwork_aux_long {i m : Fin r} {j t : Fin w} (fit : i.val+2*(X.card+1) ≤ m.val+1)
    (band : returnNetwork_aux_band O i m) (s : zeroLabelFenceFromRootedWall_aux_safe F X {u | u.2 = j}) (e : zeroLabelFenceFromRootedWall_aux_safe F X {u | u.2 = t}) :
    returnNetwork_aux_lane F X O (F.ξ (i,j)).start (F.ξ (m,t)).start ∧
    returnNetwork_aux_lane F X O (F.ξ (i,j)).finish (F.ξ (m,t)).finish ∧
    returnNetwork_aux_lane F X O (F.ξ (i,j)).start (F.ξ (m,t)).finish := by
  obtain ⟨k,h,u,row,dir⟩ := anchoredFences_aux_row F X i.val (by omega) j t
  exact returnNetwork_aux_move (k := k) h (by omega) band (anchoredFences_aux_narrow s (fun _ e ↦ e.2.2))
    (anchoredFences_aux_narrow e (fun _ e ↦ e.2.2)) row dir

private theorem returnNetwork_aux_slice {A : Set (E × Bool)} {U : Set (State V)} {L : List (E × Bool)}
    (f : Follows (cover H) x L y) (a : ∀ b ∈ L, b ∈ A)
    (s : ∀ v ∈ x :: L.map (cover H).head, v ∈ U) {z : State V}
    (h : z ∈ x :: L.map (cover H).head) :
    Route H U A x z ∧ Route H U A z y := by
  induction L generalizing x with
  | nil =>
    rw [List.map_nil,List.mem_singleton] at h
    subst z
    exact ⟨returnNetwork_aux_refl (s _ List.mem_cons_self),⟨_,f,a,s⟩⟩
  | cons b L ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨returnNetwork_aux_refl (s _ List.mem_cons_self),⟨_,f,a,s⟩⟩
    rw [Follows] at f
    obtain ⟨l,r⟩ := ih f.2 (fun _ t ↦ a _ (List.mem_cons_of_mem _ t))
      (fun _ t ↦ s _ (List.mem_cons_of_mem _ t)) h
    refine ⟨catR ?_ l,r⟩
    refine ⟨[b],⟨f.1,rfl⟩,fun _ t ↦ (List.mem_singleton.mp t).symm ▸ a b List.mem_cons_self,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|t
    · exact s _ List.mem_cons_self
    · rw [List.mem_singleton.mp t]; exact s _ (List.mem_cons_of_mem _ List.mem_cons_self)

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

local notation "Route" => thinningToLabelZero_aux_route
local notation "catR" => thinningToLabelZero_aux_append

variable {X : Finset V} {a : Atom V r w}

private theorem returnNetwork_aux_clean (a : Atom V r w) (h : ¬ Spoiled F X a) :
    zeroLabelFenceFromRootedWall_aux_safe F X {u | Nat.dist a.src.1.val u.1.val ≤ 3} ∨
    zeroLabelFenceFromRootedWall_aux_safe F X {u | Nat.dist a.src.2.val u.2.val ≤ 3} := by
  by_contra! bad
  have hit {n : ℕ} (f : Cell r w → Fin n)
      (no : ¬ zeroLabelFenceFromRootedWall_aux_safe F X {u | Nat.dist (f a.src).val (f u).val ≤ 3}) :
      ∃ i ∈ dirty F X f, Nat.dist (f a.src).val i.val ≤ 3 := by
    unfold zeroLabelFenceFromRootedWall_aux_safe at no
    push Not at no
    obtain ⟨x,hx,m⟩ := no
    obtain ⟨b,hb,s,_,t⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom F hx
    exact ⟨_,⟨b,hb,⟨_,t,m⟩,.inl rfl⟩,s⟩
  exact h ⟨hit Prod.fst bad.1,hit Prod.snd bad.2⟩

private theorem returnNetwork_aux_pass (ha : a ∈ F.atoms) (clean : ¬ Spoiled F X a)
    {x : State V} (fwd : x ∈ Ξ.states) (mem : x.1 ∈ a.vertices)
    (band : returnNetwork_aux_band O a.src.1 a.dst.1) :
    returnNetwork_aux_lane F X O (F.ξ a.src).start x ∧ returnNetwork_aux_lane F X O x (F.ξ a.dst).finish := by
  let S : Set (Cell r w) := {a.src,a.dst}
  obtain ⟨e₁,e₂,e₃,e₄⟩ := returnNetwork_aux_adj ha
  have free : zeroLabelFenceFromRootedWall_aux_safe F X S := by
    rcases returnNetwork_aux_clean _ clean with row|col
    · apply anchoredFences_aux_narrow row
      rintro u (hu|h)
      · rw [hu]; simp
      rw [Set.mem_singleton_iff.mp h]
      simp only [Set.mem_ofPred_eq]
      unfold Nat.dist; omega
    · apply anchoredFences_aux_narrow col
      rintro u (hu|h)
      · rw [hu]; simp
      rw [Set.mem_singleton_iff.mp h]
      simp only [Set.mem_ofPred_eq]
      unfold Nat.dist; omega
  have off : Disjoint S (O.cells r w) := by
    apply Set.disjoint_left.mpr
    rintro u hu ⟨⟨l,h⟩,_⟩
    unfold returnNetwork_aux_band at band
    rcases hu with eq|eq
    · rw [eq] at l h; omega
    · rw [Set.mem_singleton_iff.mp eq] at l h; omega
  have cast := fun {y z} (q : Route H (F.states S) (F.arcs S) y z) ↦ returnNetwork_aux_laneOf free off q
  obtain ⟨y,hy,eq,g⟩ := marking_aux_origin ha mem
  obtain rfl := Ξ.one hy fwd eq
  have s : a.src ∈ S := .inl rfl
  have t : a.dst ∈ S := .inr rfl
  rcases g with ⟨u,hu,rfl⟩|⟨d,hd,rfl⟩
  · have h := returnNetwork_aux_slice (U := F.states S) (A := F.arcs S) (F.ξ u).follows
      (fun b hb ↦ .inl ⟨u,s,hb⟩) (fun z hz ↦ .inl ⟨u,s,hz⟩) hu
    exact ⟨cast h.1,cast h.2⟩
  · have h := returnNetwork_aux_slice (U := F.states S) (A := F.arcs S) (F.gap d).follows
      (fun b hb ↦ .inr ⟨d,s,t,hb⟩) (fun z hz ↦ .inr ⟨d,s,t,hz⟩) hd.1
    rw [(F.links d).2.2.1,(F.links d).2.2.2] at h
    have idS : ∀ z ∈ F.states S, z ∈ F.states S := fun _ h ↦ h
    exact ⟨cast (catR (returnNetwork_aux_cross idS s) h.1),cast (catR h.2 (returnNetwork_aux_cross idS t))⟩

/-- Use a buffer transfer when the incident columns are clean. Otherwise transfer
within the clean rows immediately before and after the contact. -/
private theorem returnNetwork_aux_via (ha : a ∈ F.atoms) (clean : ¬ Spoiled F X a)
    {x : State V} (fwd : x ∈ Ξ.states) (mem : x.1 ∈ a.vertices)
    {i m : Fin r} {j t : Fin w} (band : returnNetwork_aux_band O i m)
    (l : i.val+2*(X.card+1) ≤ a.src.1.val) (u : a.dst.1.val+2*(X.card+1) ≤ m.val)
    (s : zeroLabelFenceFromRootedWall_aux_safe F X {z | z.2 = j}) (e : zeroLabelFenceFromRootedWall_aux_safe F X {z | z.2 = t}) :
    returnNetwork_aux_lane F X O (F.ξ (i,j)).start x ∧ returnNetwork_aux_lane F X O x (F.ξ (m,t)).finish := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := returnNetwork_aux_adj ha
  have off {b c : Fin r} (h : i ≤ b) (k : c ≤ m) : returnNetwork_aux_band O b c := by
    unfold returnNetwork_aux_band at *; omega
  obtain ⟨left,right⟩ := returnNetwork_aux_pass ha clean fwd mem (off (by omega) (by omega))
  suffices returnNetwork_aux_lane F X O (F.ξ (i,j)).start (F.ξ a.src).start ∧
      returnNetwork_aux_lane F X O (F.ξ a.dst).finish (F.ξ (m,t)).finish from
    ⟨catR this.1 left,catR right this.2⟩
  rcases returnNetwork_aux_clean _ clean with row|col
  · obtain ⟨b,b₁,b₂,_,dir⟩ := anchoredFences_aux_row F ∅ (a.src.1.val-2) (by simp; omega) j a.src.2
    obtain ⟨c,c₁,c₂,_,dir'⟩ := anchoredFences_aux_row F ∅ (a.dst.1.val+1) (by simp; omega) a.dst.2 t
    simp only [card_empty] at b₂ c₂
    have band' (z : Cell r w) (h : b ≤ z.1) (k : z.1 ≤ c) : Nat.dist a.src.1.val z.1.val ≤ 3 := by
      unfold Nat.dist; omega
    have mid (k : Fin r) (h : b ≤ k) (g : k ≤ c) : zeroLabelFenceFromRootedWall_aux_safe F X {z | z.1 = k} := by
      apply anchoredFences_aux_narrow row
      rintro z (hz : z.1 = k)
      subst k
      exact band' z h g
    have safe₁ : zeroLabelFenceFromRootedWall_aux_safe F X (returnNetwork_aux_part b a.src.1 a.src.2) :=
      anchoredFences_aux_narrow row (fun z hz ↦ band' z hz.1 (hz.2.1.trans (by omega)))
    have safe₂ : zeroLabelFenceFromRootedWall_aux_safe F X (returnNetwork_aux_part a.dst.1 c a.dst.2) :=
      anchoredFences_aux_narrow row (fun z hz ↦ band' z ((show b ≤ a.dst.1 by omega).trans hz.1) hz.2.1)
    exact ⟨(returnNetwork_aux_move (i := i) (by omega) (by omega) (off le_rfl (by omega))
        (anchoredFences_aux_narrow s (fun _ h ↦ h.2.2)) safe₁ (mid b le_rfl (by omega)) dir).1,
      (returnNetwork_aux_move (m := m) (by omega) (by omega) (off (by omega) le_rfl)
        safe₂ (anchoredFences_aux_narrow e (fun _ h ↦ h.2.2)) (mid c (by omega) le_rfl) dir').2.1⟩
  · have ok (k : Fin w) (h : Nat.dist a.src.2.val k.val ≤ 3) :
        zeroLabelFenceFromRootedWall_aux_safe F X {z | z.2 = k} := by
      apply anchoredFences_aux_narrow col
      rintro z (hz : z.2 = k)
      subst k; exact h
    exact ⟨(returnNetwork_aux_long (m := a.src.1) (by omega) (off le_rfl (by omega)) s
        (ok a.src.2 (by simp))).1,
      (returnNetwork_aux_long (i := a.dst.1) (by omega) (off (by omega) le_rfl)
        (ok a.dst.2 (by unfold Nat.dist; omega)) e).2.1⟩

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

local notation "Route" => thinningToLabelZero_aux_route
local notation "catR" => thinningToLabelZero_aux_append

variable {γ : E → G} {X : Finset (V ⊕ Port O w)} {B : Buffers p r}

private def returnNetwork_aux_exit (F : Alternating Ξ r w) (d : Side) (k : Fin w) :=
  if d = .A then bottom F k else mate (top F k)

private theorem returnNetwork_aux_ports (F : Alternating Ξ r w) (valid : O.Valid B w) (size : X.card ≤ p.b)
    (d : Side) : ∃ z : Port O w, z.1 = d ∧ Cut.Intact F X z := by
  have l := valid.2.1
  have u := valid.2.2.2.2.2
  let f (i : Fin p.cL) : Port O w :=
    (d,⟨⟨O.j₀+i.val,by omega⟩,⟨Nat.le_add_right ..,show O.j₀+i.val < O.j₁ by omega⟩⟩)
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg (fun z : Port O w ↦ z.2.val.val) h))
  have small : X.card < (univ.image f).card := by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    unfold Parameters.cL Parameters.m
    omega
  have same (z) (hz : z ∈ univ.image f) : z.1 = d := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rfl
  obtain ⟨z,hz,ok⟩ := returnNetwork_aux_intact F X small same
  exact ⟨z,same z hz,ok⟩

private theorem returnNetwork_aux_switch (C : Cut F O) (γ : E → G) (usable : Usable p F O)
    (size : X.card ≤ p.b) (d : Side) :
    ∃ j k g, zeroLabelFenceFromRootedWall_aux_safe F X.toLeft {u | u.2 = j} ∧ zeroLabelFenceFromRootedWall_aux_safe F X.toLeft {u | u.2 = k} ∧
      returnNetwork_aux_ext C γ X (returnNetwork_aux_oldState O w (returnNetwork_aux_exit F d j)) (mate (returnNetwork_aux_oldState O w (returnNetwork_aux_exit F d k))) g := by
  let T := univ.filter fun j ↦ ¬ zeroLabelFenceFromRootedWall_aux_safe F X.toLeft {u | u.2 = j}
  have st : T.card ≤ X.toLeft.card := anchoredFences_aux_hits F X.toLeft (fun j ↦ {u | u.2 = j})
    (fun _ _ ne ↦ Set.disjoint_left.mpr fun _ a b ↦ ne (Eq.trans (Eq.symm a) b))
  let f (k) := (returnNetwork_aux_exit F d k).1
  let Y := X.toLeft ∪ T.image f
  have sy : Y.card ≤ p.m := by
    have : X.toLeft.card ≤ X.card := card_toLeft_le
    exact (card_union_le _ _).trans ((Nat.add_le_add_left
      (show (T.image f).card ≤ T.card from card_image_le) _).trans
        (by unfold Parameters.m; omega))
  have s : Switch H (↑Y ∪ forbidden F O) (Set.range (returnNetwork_aux_exit F d)) := by
    cases d
    · exact (usable Y sy).1
    · exact (usable Y sy).2
  obtain ⟨_,⟨j,rfl⟩,_,⟨k,rfl⟩,path⟩ := s
  have free (i) (h : f i ∉ ↑Y ∪ forbidden F O) : zeroLabelFenceFromRootedWall_aux_safe F X.toLeft {u | u.2 = i} := by
    by_contra no
    exact h (.inl (mem_union_right _ (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,no⟩))))
  obtain ⟨W,u,v,h⟩ := show Reaches H _ _ _ from path
  have tail := anchoredFences_aux_fst (zeroLabelFenceFromRootedWall_aux_reverse path)
  refine ⟨j,k,Fence.label γ W,free j (anchoredFences_aux_fst path),free k tail,?_⟩
  exact returnNetwork_aux_record C (x := returnNetwork_aux_exit F d j) (y := mate (returnNetwork_aux_exit F d k)) (g := Fence.label γ W)
    ⟨W,u,v,fun x hx g ↦ h x hx (g.imp_left fun m ↦ mem_union_left _ m),rfl⟩

private theorem returnNetwork_aux_fit (p : Parameters G) (size : X.card ≤ p.b) :
    2*(X.toLeft.card+1)+3 ≤ p.cL := by
  have h : X.toLeft.card ≤ X.card := card_toLeft_le
  unfold Parameters.cL Parameters.m
  omega

private theorem returnNetwork_aux_column {z : Port O w} (intact : Cut.Intact F X z) :
    zeroLabelFenceFromRootedWall_aux_safe F X.toLeft {u | u.2 = z.2.val} :=
  fun _ hx h ↦ intact.1 _ hx (mem_toLeft.mp h)

private theorem returnNetwork_aux_arm (C : Cut F O) (zero : ZeroLabel F γ) (valid : O.Valid B w)
    (size : X.card ≤ p.b) {z : Port O w} (intact : Cut.Intact F X z)
    {k : Fin w} (free : zeroLabelFenceFromRootedWall_aux_safe F X.toLeft {u | u.2 = k}) :
    returnNetwork_aux_ext C γ X (returnNetwork_aux_dep V z) (returnNetwork_aux_oldState O w (returnNetwork_aux_exit F z.1 k)) 0 := by
  have fit := returnNetwork_aux_fit p size
  have lower := valid.2.2.2.1
  have upper := valid.2.2.1
  have col := returnNetwork_aux_column intact
  cases d : z.1
  · have S := (returnNetwork_aux_stub C zero intact).1 d
    have a := (returnNetwork_aux_levels C z).2 d
    have eq := ((C.side z).1.1.1).symm.trans (C.column z)
    rw [show (C.link z).dst = ((C.link z).dst.1,z.2.val) from Prod.ext rfl eq] at S
    let m : Fin r := ⟨r-1,Nat.sub_lt F.rows Nat.one_pos⟩
    have q := (returnNetwork_aux_long (i := (C.link z).dst.1) (m := m) (O := O)
      (by simp only [m]; omega) (.inr a.2.ge) col free).2.2
    have j := returnNetwork_aux_join S (returnNetwork_aux_laneWay zero C q)
    rw [zero_add] at j
    rw [show returnNetwork_aux_dep V z = returnNetwork_aux_portState V z by simp [returnNetwork_aux_dep,returnNetwork_aux_portState,d]]
    exact j
  · have S := (returnNetwork_aux_stub C zero intact).2 d
    have a := (returnNetwork_aux_levels C z).1 d
    rw [show (C.link z).src = ((C.link z).src.1,z.2.val) from Prod.ext rfl (C.column z)] at S
    have q := (returnNetwork_aux_long (i := ⟨0,F.rows⟩) (m := (C.link z).src.1) (O := O)
      (by dsimp; omega) (.inl (by omega)) free col).2.2
    have j := returnNetwork_aux_rev (returnNetwork_aux_join (returnNetwork_aux_laneWay zero C q) S)
    rw [zero_add] at j
    rw [show returnNetwork_aux_dep V z = mate (returnNetwork_aux_portState V z) by simp [returnNetwork_aux_dep,returnNetwork_aux_portState,d,mate]]
    exact j

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

local notation "Route" => thinningToLabelZero_aux_route
local notation "catR" => thinningToLabelZero_aux_append

variable {γ : E → G} {X : Finset (V ⊕ Port O w)} {B : Buffers p r}

private theorem returnNetwork_aux_access (C : Cut F O) (zero : ZeroLabel F γ)
    (size : X.card ≤ p.b)
    (z : Side → Port O w) (side : ∀ d, (z d).1 = d) (intact : ∀ d, Cut.Intact F X (z d))
    (k : Side → Fin w) (free : ∀ d, zeroLabelFenceFromRootedWall_aux_safe F X.toLeft {u | u.2 = k d})
    {x : State V} (contact : returnNetwork_aux_contact F B O X.toLeft x) :
    ∃ (d : Side) (y : State V), (x = y ∨ x = mate y) ∧
      (if d = .A then y ∈ Ξ.states else mate y ∈ Ξ.states) ∧
      returnNetwork_aux_ext C γ X (returnNetwork_aux_dep V (z d)) (returnNetwork_aux_oldState O w y) 0 ∧
      returnNetwork_aux_ext C γ X (returnNetwork_aux_oldState O w y) (returnNetwork_aux_oldState O w (returnNetwork_aux_exit F d (k d))) 0 := by
  obtain ⟨a,⟨ha,src,dst⟩,mem,far,clean⟩ := contact
  obtain ⟨y,fwd,e,_⟩ := marking_aux_origin ha mem
  have eq := anchoredFences_aux_sides x y e.symm
  rw [← e] at mem
  change B.Inner a.src.1 at src
  change B.Inner a.dst.1 at dst
  have ⟨s,_⟩ := src
  have ⟨_,t⟩ := dst
  have ⟨_,adj,_⟩ := returnNetwork_aux_adj ha
  have l := B.above
  have h := B.below
  have fit := returnNetwork_aux_fit p size
  rcases far with high|low
  · let b := z .B
    have d : b.1 = .B := side _
    have rows := (returnNetwork_aux_levels C b).1 d
    have stub := (returnNetwork_aux_stub C zero (intact .B)).2 d
    change returnNetwork_aux_ext C γ X (returnNetwork_aux_oldState O w (F.ξ (C.link b).src).finish) (returnNetwork_aux_portState V b) 0 at stub
    rw [show (C.link b).src = ((C.link b).src.1,b.2.val) from Prod.ext rfl (C.column b)] at stub
    obtain ⟨lft,rgt⟩ := returnNetwork_aux_via ha clean fwd mem (i := ⟨0,F.rows⟩) (m := (C.link b).src.1)
      (O := O) (.inl (by omega)) (by dsimp; omega) (by omega) (free .B) (returnNetwork_aux_column (intact .B))
    have path := returnNetwork_aux_rev (returnNetwork_aux_join (returnNetwork_aux_laneWay zero C rgt) stub)
    rw [zero_add] at path
    have twice : mate (mate y) = y := by simp [mate]
    refine ⟨.B,mate y,eq.elim (fun a ↦ .inr (a.trans twice.symm)) Or.inl,
      by simpa [twice] using fwd,?_,?_⟩
    · rw [show returnNetwork_aux_dep V (z .B) = mate (returnNetwork_aux_portState V b) by
        simp [returnNetwork_aux_dep,returnNetwork_aux_portState,side,mate,b]]
      exact path
    · exact returnNetwork_aux_rev (returnNetwork_aux_laneWay zero C lft)
  · let b := z .A
    have d : b.1 = .A := side _
    have rows := (returnNetwork_aux_levels C b).2 d
    have stub := (returnNetwork_aux_stub C zero (intact .A)).1 d
    change returnNetwork_aux_ext C γ X (returnNetwork_aux_portState V b) (returnNetwork_aux_oldState O w (F.ξ (C.link b).dst).start) 0 at stub
    have col := ((C.side b).1.1.1).symm.trans (C.column b)
    rw [show (C.link b).dst = ((C.link b).dst.1,b.2.val) from Prod.ext rfl col] at stub
    let m : Fin r := ⟨r-1,Nat.sub_lt F.rows Nat.one_pos⟩
    obtain ⟨lft,rgt⟩ := returnNetwork_aux_via ha clean fwd mem (i := (C.link b).dst.1) (m := m)
      (O := O) (.inr rows.2.ge) (by omega) (by simp only [m]; omega)
      (returnNetwork_aux_column (intact .A)) (free .A)
    have path := returnNetwork_aux_join stub (returnNetwork_aux_laneWay zero C lft)
    rw [zero_add] at path
    refine ⟨.A,y,eq,fwd,?_,returnNetwork_aux_laneWay zero C rgt⟩
    rw [show returnNetwork_aux_dep V (z .A) = returnNetwork_aux_portState V b by simp [returnNetwork_aux_dep,returnNetwork_aux_portState,side,b]]
    exact path

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

local notation "Route" => thinningToLabelZero_aux_route
local notation "catR" => thinningToLabelZero_aux_append

variable {γ : E → G} {X : Finset (V ⊕ Port O w)} {B : Buffers p r}

/-- Offset for the departure side in the character calculation. The mate of an
approach supplies the corresponding exit, so the same offset handles both. -/
private def returnNetwork_aux_price (g : G) (d : Side) := if d = .A then (0 : G) else g

private theorem returnNetwork_aux_mateTheta {x : State V} (h : returnNetwork_aux_contact F B O X.toLeft x) (g : G) :
    returnNetwork_aux_contact F B O X.toLeft (mate x) ∧ returnNetwork_aux_theta Ξ g x + returnNetwork_aux_theta Ξ g (mate x) = g := by
  refine ⟨h,?_⟩
  obtain ⟨a,ha,m,_⟩ := h
  obtain ⟨y,fwd,e,_⟩ := marking_aux_origin ha.1 m
  rcases anchoredFences_aux_sides x y e.symm with rfl|rfl
  · simp [returnNetwork_aux_theta,fwd,zeroLabelFenceFromRootedWall_aux_mates Ξ fwd]
  · have rev := zeroLabelFenceFromRootedWall_aux_mates Ξ fwd
    rw [show mate (mate y) = y by simp [mate]]
    simp only [returnNetwork_aux_theta,ite_eq_right rev,ite_eq_left fwd,add_zero]

private theorem returnNetwork_aux_approach (C : Cut F O) (zero : ZeroLabel F γ)
    (size : X.card ≤ p.b)
    (z : Side → Port O w) (side : ∀ d, (z d).1 = d) (intact : ∀ d, Cut.Intact F X (z d))
    (k : Side → Fin w) (free : ∀ d, zeroLabelFenceFromRootedWall_aux_safe F X.toLeft {u | u.2 = k d})
    (v : Side → G) (back : ∀ d, returnNetwork_aux_ext C γ X (returnNetwork_aux_dep V (z d))
      (mate (returnNetwork_aux_oldState O w (returnNetwork_aux_exit F d (k d)))) (v d))
    (χ : Character G) (sum : χ (v .A + v .B) = 0)
    {x : State V} (contact : returnNetwork_aux_contact F B O X.toLeft x) :
    ∃ d g, returnNetwork_aux_ext C γ X (returnNetwork_aux_dep V (z d)) (returnNetwork_aux_oldState O w x) g ∧
      χ g + χ (returnNetwork_aux_price (v .A) d) = χ (returnNetwork_aux_theta Ξ (v .A) x) := by
  obtain ⟨d,y,eq,dir,enter,leave⟩ := returnNetwork_aux_access C zero size z side intact k free contact
  have price : returnNetwork_aux_theta Ξ (v .A) y = returnNetwork_aux_price (v .A) d := by
    cases d
    · have hy : y ∈ Ξ.states := dir
      simp [returnNetwork_aux_theta,returnNetwork_aux_price,hy]
    · have hy : mate y ∈ Ξ.states := dir
      have h : y ∉ Ξ.states := fun h ↦ zeroLabelFenceFromRootedWall_aux_mates Ξ h hy
      simp [returnNetwork_aux_theta,returnNetwork_aux_price,h]
  rcases eq with rfl|rfl
  · exact ⟨d,0,enter,by rw [map_zero,zero_add,price]⟩
  · have path := returnNetwork_aux_join (back d) (returnNetwork_aux_rev leave)
    rw [add_zero] at path
    refine ⟨d,v d,path,?_⟩
    have eq := (returnNetwork_aux_mateTheta (X := X) contact (v .A)).2
    rw [show mate (mate y) = y by simp [mate],price] at eq
    cases d
    · simp [returnNetwork_aux_price] at eq ⊢
      rw [eq]
    · simp [returnNetwork_aux_price] at eq ⊢
      rw [eq,map_zero,add_comm,← map_add,sum]

omit [Fintype G] in
private theorem returnNetwork_aux_total (C : Cut F O) (γ : E → G) (χ : Character G)
    (v : Side → G) (same : ∀ d, C.ExteriorWalk γ X d d (v d))
    (cross : ∀ g, C.ExteriorWalk γ X .A .B g → χ g = 0)
    (pair : ∀ g h, C.ExteriorWalk γ X .A .A g → C.ExteriorWalk γ X .B .B h → χ (g+h) = 0)
    {z t : Port O w} (hz : Cut.Intact F X z) (ht : Cut.Intact F X t)
    {g} (path : returnNetwork_aux_ext C γ X (returnNetwork_aux_dep V z) (mate (returnNetwork_aux_dep V t)) g) :
    χ g + χ (returnNetwork_aux_price (v .A) z.1) + χ (returnNetwork_aux_price (v .A) t.1) = χ (v .A) := by
  have walk := returnNetwork_aux_export hz ht path
  have rev : returnNetwork_aux_ext C γ X (returnNetwork_aux_dep V t) (mate (returnNetwork_aux_dep V z)) g := by
    have h := returnNetwork_aux_rev path
    rw [show mate (mate (returnNetwork_aux_dep V t)) = returnNetwork_aux_dep V t by simp [mate]] at h
    exact h
  have other := returnNetwork_aux_export ht hz rev
  have s := pair _ _ (same .A) (same .B)
  cases a : z.1 <;> cases b : t.1 <;> rw [a,b] at walk other <;> simp [returnNetwork_aux_price]
  · have h := pair g _ walk (same .B)
    rw [map_add] at h s
    exact add_right_cancel (h.trans s.symm)
  · exact cross _ walk
  · exact cross _ other
  · have h := pair _ g (same .A) walk
    rw [map_add,add_comm] at h
    exact h

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w : ℕ} {p : Parameters G}
  {F : Alternating Ξ r w} {O : Fence.Box} {C : Cut F O}

local notation "Route" => thinningToLabelZero_aux_route
local notation "catR" => thinningToLabelZero_aux_append

variable {γ : E → G} {X : Finset (V ⊕ Port O w)} {B : Buffers p r}

private theorem returnNetwork_aux_detection (C : Cut F O) (zero : ZeroLabel F γ)
    (valid : O.Valid B w) (usable : Usable p F O) (supply : returnNetwork_aux_supply F B O γ) :
    C.Detection p γ := by
  intro X size
  choose z side intact using returnNetwork_aux_ports F valid size
  choose j k v fj fk switch using returnNetwork_aux_switch C γ usable size
  have arm (d : Side) {i : Fin w} (h : zeroLabelFenceFromRootedWall_aux_safe F X.toLeft {u | u.2 = i}) :
      returnNetwork_aux_ext C γ X (returnNetwork_aux_dep V (z d)) (returnNetwork_aux_oldState O w (returnNetwork_aux_exit F d i)) 0 := by
    have a := returnNetwork_aux_arm C zero valid size (intact d) h
    rw [side] at a
    exact a
  have back (d) : returnNetwork_aux_ext C γ X (returnNetwork_aux_dep V (z d)) (mate (returnNetwork_aux_oldState O w (returnNetwork_aux_exit F d (k d)))) (v d) := by
    have a := returnNetwork_aux_join (arm d (fj d)) (switch d)
    rw [zero_add] at a
    exact a
  have same (d) : C.ExteriorWalk γ X d d (v d) := by
    have a := returnNetwork_aux_join (back d) (returnNetwork_aux_rev (arm d (fk d)))
    rw [add_zero] at a
    have h := returnNetwork_aux_export (intact d) (intact d) a
    rw [side] at h
    exact h
  refine ⟨⟨_,same .A⟩,⟨_,same .B⟩,?_⟩
  intro χ ne
  by_contra no
  have cross (g) (h : C.ExteriorWalk γ X .A .B g) : χ g = 0 :=
    Classical.byContradiction fun e ↦ no (.inl ⟨g,h,e⟩)
  have pair (g h) (a : C.ExteriorWalk γ X .A .A g) (b : C.ExteriorWalk γ X .B .B h) :
      χ (g+h) = 0 := Classical.byContradiction fun e ↦ no (.inr ⟨g,h,a,b,e⟩)
  have small : X.toLeft.card ≤ p.m := card_toLeft_le.trans (by unfold Parameters.m; omega)
  obtain ⟨W,free,src,dst,bad⟩ := supply _ small χ ne (v .A)
  have sum := pair _ _ (same .A) (same .B)
  obtain ⟨d,g,start,hg⟩ := returnNetwork_aux_approach C zero size z side intact k fk v back χ sum src
  obtain ⟨finish,eq⟩ := returnNetwork_aux_mateTheta (X := X) dst (v .A)
  obtain ⟨e,h,last,hh⟩ := returnNetwork_aux_approach C zero size z side intact k fk v back χ sum finish
  have mid := returnNetwork_aux_record C (γ := γ) (X := X) (x := W.start) (y := W.finish)
    (g := Fence.label γ W) ⟨W,rfl,rfl,free,rfl⟩
  have rev : returnNetwork_aux_ext C γ X (returnNetwork_aux_oldState O w W.finish) (mate (returnNetwork_aux_dep V (z e))) h := by
    have f := returnNetwork_aux_rev last
    rw [show mate (returnNetwork_aux_oldState O w (mate W.finish)) = returnNetwork_aux_oldState O w W.finish by simp [mate,returnNetwork_aux_oldState]] at f
    exact f
  have total := returnNetwork_aux_total C γ χ v same cross pair (intact d) (intact e)
    (returnNetwork_aux_join (returnNetwork_aux_join start mid) rev)
  rw [side,side,map_add,map_add] at total
  apply bad
  have endSum := congrArg χ eq
  rw [map_add] at endSum
  apply (add_left_inj (χ (returnNetwork_aux_theta Ξ (v .A) (mate W.finish)))).mp
  rw [endSum,← hg,← hh,← total]
  abel

end

/-- Lemma J.6 (Return network). For some usable box and every cut, contraction preserves words and
unbalanced cycle packings. The network links any ν inputs to any ν outputs for ν ≤ j_*.
After deleting at most b vertices, exterior AA and BB walks exist and each nontrivial character
detects an exterior AB label or the sum of an exterior AA label and an exterior BB label. -/
theorem returnNetwork [DecidableEq V] [DecidableEq E] (p : Parameters G)
    (H : SignedGraph V E) (hH : Loopless H) (γ : E → G)
    (Ω : Finset V → Set (State V)) (hΩ : Generating H γ p.P Ω)
    (Ξ : OneState H) {r w : ℕ} (F : Alternating Ξ r w) (B : Buffers p r)
    (hzero : ZeroLabel F γ) (hnail : NailProperty F B Ω p.P)
    (O : Fin p.cN → Fence.Box) (hboxes : UsableBoxes F B O) :
    ∃ k, Nonempty (Cut F (O k)) ∧
      ∀ C : Cut F (O k), C.Contraction γ ∧ C.Linkage p ∧ C.Detection p γ := by
  obtain ⟨k,supply⟩ := returnNetwork_aux_choose hH hΩ hnail hboxes
  obtain ⟨valid,usable⟩ := hboxes.2 k
  exact ⟨k,returnNetwork_aux_cut valid F,fun C ↦
    ⟨returnNetwork_aux_contract hzero C,returnNetwork_aux_linkage valid C,
      returnNetwork_aux_detection C hzero valid usable supply⟩⟩

end GroupOptimization.DeltaModularIP
end
