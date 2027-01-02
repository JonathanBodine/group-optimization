import GroupOptimization.DeltaModularIP.Shared.Flow.EqualityGeometry
import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.Definitions
import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.ThinningToLabelZeroHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Fence
open GainGraphs hiding Character

/-! ## Statements -/

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

open SignedGraph
open scoped Classical

section

omit [Fintype V] [Fintype E] [Fintype G]

variable {H : SignedGraph V E} {Ξ : OneState H} {r w w' : ℕ}

/-- Integrate the labels along one path, starting at the prescribed value. -/
private theorem thinningToLabelZero_aux_local (γ : E → G) (P : ArcPath (cover H)) (g : G) :
    ∃ f : State V → G, f P.start = g ∧ f P.finish = g + Fence.label γ P.toWalk ∧
      ∀ a ∈ P.arcs, (cover H).tail a ∈ sites P ∧ (cover H).head a ∈ sites P ∧
        f ((cover H).head a) = f ((cover H).tail a) + γ a.1 := by
  rcases P with ⟨⟨x,y,l,h⟩,nd⟩
  change (x :: l.map (cover H).head).Nodup at nd
  change ∃ f : State V → G, f x = g ∧ f y = g + (l.map (γ ∘ Prod.fst)).sum ∧
    ∀ a ∈ l, (cover H).tail a ∈ x :: l.map (cover H).head ∧
      (cover H).head a ∈ x :: l.map (cover H).head ∧
      f ((cover H).head a) = f ((cover H).tail a) + γ a.1
  induction l generalizing x g with
  | nil => exact ⟨fun _ ↦ g, by simp⟩
  | cons a l ih =>
    rw [Follows] at h
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨f, hs, he, ok⟩ := ih (g + γ a.1) _ h.2 nd.2
    let f' := Function.update f x g
    have same (z) (hz : z ∈ (cover H).head a :: l.map (cover H).head) :
        f' z = f z := Function.update_of_ne (by rintro rfl; exact nd.1 hz) _ _
    refine ⟨f', Function.update_self _ _ _, ?_, ?_⟩
    · rw [same y (List.mem_of_getElem? (marking_aux_last h.2)), he]
      simp [add_assoc]
    intro e hem
    rw [List.map_cons]
    rcases List.mem_cons.mp hem with rfl | hem
    · rw [h.1, same _ List.mem_cons_self, hs, show f' x = g from Function.update_self _ _ _]
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · obtain ⟨ht, hh, eq⟩ := ok e hem
      rw [same _ ht, same _ hh]
      exact ⟨List.mem_cons_of_mem _ ht, List.mem_cons_of_mem _ hh, eq⟩

private theorem thinningToLabelZero_aux_extend (Ξ : OneState H) (f : State V → G) :
    ∃ φ : State V → G, Potential φ ∧ ∀ x ∈ Ξ.states, φ x = f x := by
  let val (x : State V) := if x ∈ Ξ.states then f x else 0
  refine ⟨fun x ↦ val x - val (mate x), ?_, ?_⟩
  · intro x
    dsimp only
    rw [show mate (mate x) = x by simp [mate], neg_sub]
  · intro x hx
    have hn : mate x ∉ Ξ.states := by
      intro h
      have he := congrArg Prod.snd (Ξ.one h hx rfl)
      change -x.2 = x.2 at he
      rcases Int.units_eq_one_or x.2 with e | e <;> rw [e] at he <;> revert he <;> decide
    simp [val, hx, hn]

/-- Glue crossing potentials first, then the interiors of the gaps.
Only the gaps satisfying the endpoint equation are needed. -/
private theorem thinningToLabelZero_aux_glue (F : Alternating Ξ r w) (γ : E → G)
    (base : Cell r w → G) :
    ∃ φ : State V → G, Potential φ ∧
      (∀ u, ∀ a ∈ (F.ξ u).arcs, shift H γ φ a.1 = 0) ∧
      ∀ d, base d.dst = base d.src + Fence.label γ (F.ξ d.src).toWalk +
        Fence.label γ (F.gap d).toWalk → ∀ a ∈ (F.gap d).arcs, shift H γ φ a.1 = 0 := by
  choose f fs fe fa using fun u ↦ thinningToLabelZero_aux_local γ (F.ξ u) (base u)
  choose g gs ge ga using fun d ↦ thinningToLabelZero_aux_local γ (F.gap d)
    (base d.src + Fence.label γ (F.ξ d.src).toWalk)
  let val (x : State V) :=
    if h : ∃ u, x ∈ sites (F.ξ u) then f h.choose x
    else if h : ∃ d, x ∈ interior (F.gap d) then g h.choose x else 0
  obtain ⟨φ, hp, agree⟩ := thinningToLabelZero_aux_extend Ξ val
  have cell (u) (x) (hx : x ∈ sites (F.ξ u)) : φ x = f u x := by
    have h : ∃ v, x ∈ sites (F.ξ v) := ⟨u,hx⟩
    have he : h.choose = u := Classical.byContradiction fun hn ↦
      Set.disjoint_left.mp (F.apart hn) h.choose_spec hx
    rw [agree x ((F.crossings u).1 hx)]
    unfold val
    rw [dite_eq_left h, he]
  have zero (P : ArcPath (cover H)) (ψ : State V → G)
      (ha : ∀ a ∈ P.arcs, (cover H).tail a ∈ sites P ∧ (cover H).head a ∈ sites P ∧
        ψ ((cover H).head a) = ψ ((cover H).tail a) + γ a.1)
      (ok : ∀ x ∈ sites P, φ x = ψ x) (a) (h : a ∈ P.arcs) : shift H γ φ a.1 = 0 := by
    have arc : H.CoverArc a.1 ((cover H).tail a) ((cover H).head a) := by
      rcases a with ⟨e, _ | _⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
    obtain ⟨ht, hh, eq⟩ := ha a h
    rw [shifts_aux_arc H γ hp _ _ _ arc, ok _ ht, ok _ hh, eq]
    abel
  refine ⟨φ, hp, fun u ↦ zero _ _ (fa u) (cell u), ?_⟩
  intro d hd
  apply zero _ _ (ga d)
  intro x hx
  by_cases hs : x = (F.gap d).start
  · rw [hs, gs, (F.links d).2.2.1, cell _ _ (marking_aux_finish _), fe]
  by_cases ht : x = (F.gap d).finish
  · rw [ht, ge, (F.links d).2.2.2, cell d.dst _ List.mem_cons_self, fs, hd]
  have hi : x ∈ interior (F.gap d) := ⟨hx, by simp [hs,ht]⟩
  have hc : ¬∃ u, x ∈ sites (F.ξ u) := by
    rintro ⟨u,hu⟩
    exact Set.disjoint_left.mp (F.fresh d u) hi hu
  have h : ∃ e, x ∈ interior (F.gap e) := ⟨d,hi⟩
  have he : h.choose = d := Classical.byContradiction fun hn ↦
    Set.disjoint_left.mp (F.separate hn) h.choose_spec hi
  rw [agree x ((F.links d).1.1 hx)]
  unfold val
  rw [dite_eq_right hc, dite_eq_left h, he]

local notation "pos" => thinningToLabelZero_aux_pos

private theorem thinningToLabelZero_aux_across {u v : Cell r w} :
    Across u v ↔ u.1 = v.1 ∧ pos u + 1 = pos v := by
  unfold Across thinningToLabelZero_aux_pos
  apply and_congr_right
  intro h
  rw [h]
  split <;> omega

private theorem thinningToLabelZero_aux_pos_inj {u v : Cell r w} (h : u.1 = v.1)
    (e : pos u = pos v) : u = v := by
  refine Prod.ext h (Fin.ext ?_)
  unfold thinningToLabelZero_aux_pos at e
  rw [h] at e
  split at e <;> omega

private theorem thinningToLabelZero_aux_prefix {n : ℕ} (idx : Cell r w → ℕ)
    (line : Cell r w → Fin n)
    (h : ∀ u v : Cell r w, line u = line v → idx u = idx v → u = v)
    (cost : Cell r w → Cell r w → G) :
    ∃ f : Cell r w → G, ∀ u v, line u = line v → idx u + 1 = idx v →
      f v = f u + cost u v := by
  let S (i : Fin n) (k : ℕ) (u : Cell r w) := line u = i ∧ idx u = k
  let c (i : Fin n) (k : ℕ) :=
    if hu : ∃ u, S i k u then
      if hv : ∃ v, S i (k+1) v then cost hu.choose hv.choose else 0
    else 0
  refine ⟨fun u ↦ ∑ k ∈ Finset.range (idx u), c (line u) k, ?_⟩
  intro u v he hn
  have hu : ∃ x, S (line u) (idx u) x := ⟨u,rfl,rfl⟩
  have hv : ∃ x, S (line u) (idx u + 1) x := ⟨v,he.symm,hn.symm⟩
  have e : c (line u) (idx u) = cost u v := by
    unfold c
    rw [dite_eq_left hu, dite_eq_left hv,
      h _ _ hu.choose_spec.1 hu.choose_spec.2,
      h _ _ (hv.choose_spec.1.trans he) (hv.choose_spec.2.trans hn)]
  dsimp only
  rw [← he, ← hn, Finset.sum_range_succ, e]

local notation "liftC" => thinningToLabelZero_aux_lift

private theorem thinningToLabelZero_aux_order (j : Fin w ↪o Fin w') {u v : Cell r w}
    (h : u.1 = v.1) : pos (liftC j u) < pos (liftC j v) ↔ pos u < pos v := by
  have h₁ : (j u.2).val < (j v.2).val ↔ u.2.val < v.2.val := j.lt_iff_lt
  have h₂ : (j v.2).val < (j u.2).val ↔ v.2.val < u.2.val := j.lt_iff_lt
  simp only [thinningToLabelZero_aux_pos, thinningToLabelZero_aux_lift, h]
  by_cases e : v.1.val % 2 = 0 <;> simp only [e, ↓reduceIte] <;> omega

local notation "Route" => thinningToLabelZero_aux_route

private def thinningToLabelZero_aux_band (F : Alternating Ξ r w)
    (u v : Cell r w) : Set (State V) :=
  {x | (∃ z : Cell r w, u.1 = z.1 ∧ pos u < pos z ∧ pos z < pos v ∧ x ∈ sites (F.ξ z)) ∨
    ∃ d : Gap .fence r w, Across d.src d.dst ∧ u.1 = d.src.1 ∧ pos u ≤ pos d.src ∧
      pos d.src < pos v ∧ x ∈ interior (F.gap d)}

local notation "band" => thinningToLabelZero_aux_band

private theorem thinningToLabelZero_aux_traverse (F : Alternating Ξ r w)
    (u v : Cell r w) (he : u.1 = v.1) (lt : pos u < pos v)
    (S : Set (State V)) (hs : (F.ξ u).finish ∈ S) (ht : (F.ξ v).start ∈ S)
    (hb : band F u v ⊆ S) :
    Route H S (F.arcs {z | z.1 = u.1}) (F.ξ u).finish (F.ξ v).start := by
  generalize hn : pos v - pos u = n
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    obtain ⟨z,hz⟩ := thinningToLabelZero_aux_step u v lt
    have ⟨row,next⟩ := thinningToLabelZero_aux_across.mp hz
    let d : Gap .fence r w := ⟨u,z,.inl hz⟩
    have hzv := row.symm.trans he
    have cross (h : z ≠ v) : sites (F.ξ z) ⊆ S := by
      have ne : pos z ≠ pos v := fun h' ↦ h (thinningToLabelZero_aux_pos_inj hzv h')
      exact fun _ hx ↦ hb (.inl ⟨z,row,by omega,by omega,hx⟩)
    have step : Route H S (F.arcs {z | z.1 = u.1}) (F.ξ u).finish (F.ξ z).start := by
      have sr : (F.gap d).start = (F.ξ u).finish := (F.links d).2.2.1
      have ds : (F.gap d).finish = (F.ξ z).start := (F.links d).2.2.2
      rw [← sr, ← ds]
      refine ⟨_, (F.gap d).follows, fun a ha ↦ .inr ⟨d,rfl,row.symm,ha⟩, ?_⟩
      intro x hx
      by_cases h : x ∈ ({(F.gap d).start, (F.gap d).finish} : Set _)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sr, ds] at h
        rcases h with rfl | rfl
        · exact hs
        · by_cases h : z = v
          · rwa [h]
          · exact cross h List.mem_cons_self
      exact hb (.inr ⟨d,hz,rfl,le_rfl,lt,⟨hx,h⟩⟩)
    by_cases h : z = v
    · rwa [h] at step
    have follow : Route H S (F.arcs {z | z.1 = u.1}) (F.ξ z).start (F.ξ z).finish :=
      ⟨_,(F.ξ z).follows,fun a ha ↦ .inl ⟨z,row.symm,ha⟩,fun _ hx ↦ cross h hx⟩
    apply thinningToLabelZero_aux_append (thinningToLabelZero_aux_append step follow)
    have ne : pos z ≠ pos v := fun h' ↦ h (thinningToLabelZero_aux_pos_inj hzv h')
    rw [row]
    refine ih (pos v - pos z) (by omega) z hzv (by omega)
      (cross h (marking_aux_finish _)) ?_ rfl
    rintro x (⟨t,hr,l,k,hx⟩ | ⟨e,ha,hr,l,k,hx⟩)
    · exact hb (.inl ⟨t,row.trans hr,by omega,k,hx⟩)
    · exact hb (.inr ⟨e,ha,row.trans hr,by omega,k,hx⟩)

private theorem thinningToLabelZero_aux_rowGap (F : Alternating Ξ r w)
    (u v : Cell r w) (he : u.1 = v.1) (lt : pos u < pos v) :
    ∃ P : ArcPath (cover H), P.start = (F.ξ u).finish ∧ P.finish = (F.ξ v).start ∧
      (∀ a ∈ P.arcs, a ∈ F.arcs {z | z.1 = u.1}) ∧ interior P ⊆ band F u v ∧
      InSheet Ξ P := by
  let S := insert (F.ξ u).finish (insert (F.ξ v).start (band F u v))
  obtain ⟨P,s,t,ar,st⟩ := thinningToLabelZero_aux_path
    (thinningToLabelZero_aux_traverse F u v he lt S (.inl rfl) (.inr (.inl rfl))
      (fun _ h ↦ .inr (.inr h)))
  refine ⟨P,s,t,ar,?_,?_,?_⟩
  · rintro x ⟨hx,hn⟩
    rcases st hx with h | h | h
    · exact (hn (.inl (h.trans s.symm))).elim
    · exact (hn (.inr (h.trans t.symm))).elim
    · exact h
  · intro x hx
    rcases st hx with h | h | ⟨z,_,_,_,h⟩ | ⟨d,_,_,_,_,h⟩
    · rw [h]; exact (F.crossings u).1 (marking_aux_finish _)
    · rw [h]; exact (F.crossings v).1 List.mem_cons_self
    · exact (F.crossings z).1 h
    · exact (F.links d).1.1 h.1
  · intro a ha
    rcases ar a ha with ⟨z,_,h⟩ | ⟨d,_,_,h⟩
    · exact (F.crossings z).2 a h
    · exact (F.links d).1.2 a h

private theorem thinningToLabelZero_aux_newGap (F : Alternating Ξ r w')
    (j : Fin w ↪o Fin w') (d : Gap .fence r w) :
    ∃ P : ArcPath (cover H), InSheet Ξ P ∧ P.arcs ≠ [] ∧
      P.start = (F.ξ (liftC j d.src)).finish ∧ P.finish = (F.ξ (liftC j d.dst)).start ∧
      ((Across d.src d.dst ∧ interior P ⊆ band F (liftC j d.src) (liftC j d.dst) ∧
        ∀ a ∈ P.arcs, a ∈ F.arcs {z | z.1 = d.src.1}) ∨
       (Down .fence d.src d.dst ∧ ∃ g : Gap .fence r w',
          g.src = liftC j d.src ∧ g.dst = liftC j d.dst ∧ P = F.gap g)) := by
  rcases d.follows with h | h
  · obtain ⟨he,hl⟩ := thinningToLabelZero_aux_across.mp h
    have lt := (thinningToLabelZero_aux_order j he).mpr (by omega)
    obtain ⟨P,s,t,ar,sub,ins⟩ := thinningToLabelZero_aux_rowGap F _ _ he lt
    refine ⟨P,ins,?_,s,t,.inl ⟨h,sub,ar⟩⟩
    intro em
    have hf := P.follows
    rw [em,Follows,s,t] at hf
    have ne : liftC j d.src ≠ liftC j d.dst := fun e ↦ lt.ne (congrArg pos e)
    apply Set.disjoint_left.mp (F.apart ne) (marking_aux_finish _)
    rw [hf]
    exact List.mem_cons_self
  · have down : Down .fence (liftC j d.src) (liftC j d.dst) :=
      ⟨congrArg j h.1, h.2⟩
    let g : Gap .fence r w' := ⟨_, _, .inr down⟩
    exact ⟨F.gap g, (F.links g).1, (F.links g).2.1, (F.links g).2.2.1,
      (F.links g).2.2.2, .inr ⟨h,g,rfl,rfl,rfl⟩⟩

private theorem thinningToLabelZero_aux_avoid (F : Alternating Ξ r w')
    (j : Fin w ↪o Fin w') {u v : Cell r w} (h : Across u v) (z : Cell r w) :
    Disjoint (band F (liftC j u) (liftC j v)) (sites (F.ξ (liftC j z))) := by
  apply Set.disjoint_left.mpr
  rintro x (⟨a,hr,l,t,hx⟩ | ⟨d,_,_,_,_,hx⟩) hy
  · have e : a = liftC j z := Classical.byContradiction fun hn ↦
      Set.disjoint_left.mp (F.apart hn) hx hy
    subst a
    change u.1 = z.1 at hr
    have l' := (thinningToLabelZero_aux_order j hr).mp l
    have t' := (thinningToLabelZero_aux_order j (hr.symm.trans h.1)).mp t
    have := (thinningToLabelZero_aux_across.mp h).2
    omega
  · exact Set.disjoint_left.mp (F.fresh _ _) hx hy

private theorem thinningToLabelZero_aux_vertical (F : Alternating Ξ r w')
    (j : Fin w ↪o Fin w') (u v : Cell r w) {d : Gap .fence r w'} (h : d.src.1 ≠ d.dst.1) :
    Disjoint (band F (liftC j u) (liftC j v)) (interior (F.gap d)) := by
  apply Set.disjoint_left.mpr
  rintro x (⟨a,_,_,_,hx⟩ | ⟨e,he,_,_,_,hx⟩) hy
  · exact Set.disjoint_left.mp (F.fresh _ _) hy hx
  · have ne : e ≠ d := by rintro rfl; exact h he.1
    exact Set.disjoint_left.mp (F.separate ne) hx hy

private theorem thinningToLabelZero_aux_between (F : Alternating Ξ r w')
    (j : Fin w ↪o Fin w') {d e : Gap .fence r w} (hne : d ≠ e)
    (hd : Across d.src d.dst) (he : Across e.src e.dst) :
    Disjoint (band F (liftC j d.src) (liftC j d.dst))
      (band F (liftC j e.src) (liftC j e.dst)) := by
  have no (i : ℕ) (hr : (liftC j d.src).1 = (liftC j e.src).1)
      (a : pos (liftC j d.src) ≤ i) (b : i < pos (liftC j d.dst))
      (c : pos (liftC j e.src) ≤ i) (g : i < pos (liftC j e.dst)) : False := by
    change d.src.1 = e.src.1 at hr
    have h₁ := (thinningToLabelZero_aux_order j (hr.trans he.1)).mp (a.trans_lt g)
    have h₂ := (thinningToLabelZero_aux_order j (hr.symm.trans hd.1)).mp (c.trans_lt b)
    obtain ⟨rd,pd⟩ := thinningToLabelZero_aux_across.mp hd
    obtain ⟨re,pe⟩ := thinningToLabelZero_aux_across.mp he
    have src := thinningToLabelZero_aux_pos_inj hr (by omega)
    have dst := thinningToLabelZero_aux_pos_inj (rd.symm.trans (hr.trans re)) (by omega)
    apply hne
    cases d; cases e
    rw [Gap.mk.injEq]; exact ⟨src,dst⟩
  apply Set.disjoint_left.mpr
  rintro x (⟨z,r₁,a,b,hx⟩ | ⟨f,_,r₁,a,b,hx⟩)
    (⟨y,r₂,c,g,hy⟩ | ⟨k,_,r₂,c,g,hy⟩)
  · have eq : z = y := Classical.byContradiction fun hn ↦ Set.disjoint_left.mp (F.apart hn) hx hy
    subst y
    exact no _ (r₁.trans r₂.symm) a.le b c.le g
  · exact Set.disjoint_left.mp (F.fresh _ _) hy hx
  · exact Set.disjoint_left.mp (F.fresh _ _) hx hy
  · have eq : f = k := Classical.byContradiction fun hn ↦
      Set.disjoint_left.mp (F.separate hn) hx hy
    subst k
    exact no _ (r₁.trans r₂.symm) a b c g

private theorem thinningToLabelZero_aux_trim (F : Alternating Ξ r w')
    (hw : 0 < w) (j : Fin w ↪o Fin w') :
    ∃ F' : Alternating Ξ r w, Trimmed F j F' := by
  choose P sheet ne src dst kind using thinningToLabelZero_aux_newGap F j
  have inj : Function.Injective (thinningToLabelZero_aux_lift (r := r) j) :=
    by
      intro u v h
      have e := Prod.mk.inj h
      exact Prod.ext e.1 (j.injective e.2)
  have vert {d : Gap .fence r w} (h : Down .fence d.src d.dst) :
      d.src.1.val + 1 = d.dst.1.val := h.2.resolve_right fun k ↦ by cases k.1
  have splitV {d : Gap .fence r w} (h : Down .fence d.src d.dst)
      {g : Gap .fence r w'} (s : g.src = liftC j d.src) (t : g.dst = liftC j d.dst) :
      g.src.1 ≠ g.dst.1 := by
    rw [s,t]
    change d.src.1 ≠ d.dst.1
    have := vert h
    omega
  let F' : Alternating Ξ r w := {
    rows := F.rows
    cols := hw
    dimensions := by simp
    ξ := fun u ↦ F.ξ (liftC j u)
    gap := P
    crossings := fun _ ↦ F.crossings _
    split := by simp
    apart := fun _ _ h ↦ F.apart (inj.ne h)
    links := fun d ↦ ⟨sheet d, ne d, src d, dst d⟩
    fresh := by
      intro d u
      rcases kind d with ⟨h,b,_⟩ | ⟨_,g,_,_,e⟩
      · exact Disjoint.mono_left b (thinningToLabelZero_aux_avoid F j h u)
      · rw [e]; exact F.fresh _ _
    separate := by
      intro d e hn
      rcases kind d with ⟨hd,b,_⟩ | ⟨hd,g,s,t,q⟩ <;>
        rcases kind e with ⟨he,b',_⟩ | ⟨he,g',s',t',q'⟩
      · exact Disjoint.mono b b' (thinningToLabelZero_aux_between F j hn hd he)
      · rw [q']
        exact Disjoint.mono_left b
          (thinningToLabelZero_aux_vertical F j _ _ (splitV he s' t'))
      · rw [q]
        exact (Disjoint.mono_left b'
          (thinningToLabelZero_aux_vertical F j _ _ (splitV hd s t))).symm
      · rw [q,q']
        apply F.separate
        rintro rfl
        have a := inj (s.symm.trans s')
        have c := inj (t.symm.trans t')
        apply hn
        cases d; cases e
        rw [Gap.mk.injEq]; exact ⟨a,c⟩ }
  refine ⟨F',fun _ _ ↦ rfl,?_,?_⟩
  · rintro i a (⟨u,h,ha⟩ | ⟨d,h,k,ha⟩)
    · exact .inl ⟨liftC j u,h,ha⟩
    · change d.src.1 = i at h
      change d.dst.1 = i at k
      rcases kind d with ⟨_,_,ar⟩ | ⟨hd,_⟩
      · subst i; exact ar a ha
      · have := vert hd
        omega
  · rintro k a (⟨u,h,ha⟩ | ⟨d,h,l,ha⟩)
    · exact .inl ⟨liftC j u,congrArg j h,ha⟩
    · change d.src.2 = k at h
      change d.dst.2 = k at l
      rcases kind d with ⟨hd,_,_⟩ | ⟨_,g,s,t,q⟩
      · have := hd.2
        split at this <;> omega
      · change a ∈ (P d).arcs at ha
        rw [q] at ha
        exact .inr ⟨g, (congrArg Prod.snd s).trans (congrArg j h),
          (congrArg Prod.snd t).trans (congrArg j l), ha⟩

/-- Record the row and column prefix labels at the start of each crossing. -/
private theorem thinningToLabelZero_aux_labels (F : Alternating Ξ r w') (γ : E → G) :
    ∃ R C : Cell r w' → G, ∀ d : Gap .fence r w',
      let z := Fence.label γ (F.ξ d.src).toWalk + Fence.label γ (F.gap d).toWalk
      (Across d.src d.dst → R d.dst = R d.src + z) ∧
      (Down .fence d.src d.dst → C d.dst = C d.src + z) := by
  let cost (u v : Cell r w') := if h : Across u v ∨ Down .fence u v then
    Fence.label γ (F.ξ u).toWalk + Fence.label γ (F.gap ⟨u,v,h⟩).toWalk else 0
  obtain ⟨R,hr⟩ := thinningToLabelZero_aux_prefix pos Prod.fst
    (fun _ _ ↦ thinningToLabelZero_aux_pos_inj) cost
  obtain ⟨C,hc⟩ := thinningToLabelZero_aux_prefix (fun u ↦ u.1.val) Prod.snd
    (fun _ _ a b ↦ Prod.ext (Fin.ext b) a) cost
  refine ⟨R,C,fun d ↦ ?_⟩
  have eq : cost d.src d.dst = Fence.label γ (F.ξ d.src).toWalk +
      Fence.label γ (F.gap d).toWalk := by unfold cost; rw [dite_eq_left d.follows]
  dsimp only
  rw [← eq]
  constructor
  · intro h
    obtain ⟨a,b⟩ := thinningToLabelZero_aux_across.mp h
    exact hr _ _ a b
  · intro h
    exact hc _ _ h.1 (h.2.resolve_right fun k ↦ by cases k.1)

end

/-- Lemma J.2 (Thinning to label zero). Keep w columns in increasing order
and all rows. A potential makes the trimmed fence have label zero. The lines
are subpaths of the old ones and the retained crossings are unchanged. -/
theorem thinningToLabelZero (hG : 2 ≤ Fintype.card G)
    (H : SignedGraph V E) (hH : Loopless H) (γ : E → G) (Ξ : OneState H)
    (r w w' : ℕ) (hw : 1 ≤ w) (hw' : w * Fintype.card G ^ (2 * r) ≤ w')
    (F : Alternating Ξ r w') :
    ∃ (j : Fin w ↪o Fin w') (φ : State V → G) (F' : Alternating Ξ r w),
      Potential φ ∧ Trimmed F j F' ∧ ZeroLabel F' (shift H γ φ) := by
  obtain ⟨R,C,step⟩ := thinningToLabelZero_aux_labels F γ
  let color (k : Fin w') (i : Fin r) := R (i,k) - C (i,k)
  have sz : Fintype.card (Fin r → G) * w < w' := by
    rw [Fintype.card_fun, Fintype.card_fin, mul_comm]
    apply lt_of_lt_of_le _ hw'
    exact Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by omega) (by have := F.rows; omega)) hw
  obtain ⟨j,eq⟩ := Shared.Flow.Equality.Geometry.fiber color sz
  obtain ⟨F',trim⟩ := thinningToLabelZero_aux_trim F hw j
  let offset := color (j ⟨0,hw⟩)
  let base (u : Cell r w') := R u - offset u.1
  have kept (u : Cell r w') (k : Fin w) (e : u.2 = j k) : base u = C u := by
    have h : R u - C u = offset u.1 := by
      simpa only [color, ← e, Prod.mk.eta] using congrFun (eq k ⟨0,hw⟩) u.1
    unfold base
    rw [← h]
    abel
  obtain ⟨φ,pot,cross,gap⟩ := thinningToLabelZero_aux_glue F γ base
  have row (i : Fin r) (a) (ha : a ∈ F'.arcs {u | u.1 = i}) : shift H γ φ a.1 = 0 := by
    rcases trim.2.1 i ha with ⟨u,_,h⟩ | ⟨d,hs,ht,h⟩
    · exact cross u a h
    have e : d.src.1 = d.dst.1 := Eq.trans hs (Eq.symm ht)
    have hor : Across d.src d.dst := by
      rcases d.follows with h | ⟨_, h | ⟨h,_⟩⟩
      · exact h
      · omega
      · cases h
    refine gap d ?_ a h
    unfold base
    rw [(step d).1 hor, e]
    abel
  have col (k : Fin w) (a) (ha : a ∈ F'.arcs {u | u.2 = k}) : shift H γ φ a.1 = 0 := by
    rcases trim.2.2 k ha with ⟨u,_,h⟩ | ⟨d,hs,ht,h⟩
    · exact cross u a h
    have e : d.src.2 = d.dst.2 := Eq.trans hs (Eq.symm ht)
    have vert : Down .fence d.src d.dst := by
      rcases d.follows with ⟨_,h⟩ | h
      · split at h <;> omega
      · exact h
    refine gap d ?_ a h
    rw [kept _ k ht, kept _ k hs, (step d).2 vert, add_assoc]
  refine ⟨j,φ,F',pot,trim,?_⟩
  rintro a (⟨u,_,ha⟩ | ⟨d,_,_,ha⟩)
  · exact row u.1 a (.inl ⟨u,rfl,ha⟩)
  rcases d.follows with h | h
  · exact row d.src.1 a (.inr ⟨d,rfl,h.1.symm,ha⟩)
  · exact col d.src.2 a (.inr ⟨d,rfl,h.1.symm,ha⟩)

end GroupOptimization.DeltaModularIP
end
