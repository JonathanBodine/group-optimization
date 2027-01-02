import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.FlatDividingSubwalls.Budget

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical
open PlaneWall (Sphere)

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}



section

open Shared Set
open Shared.Wall (Site Link lo)
open Shared.Tracks (owner far)
open Shared.WallGraph

variable {M : WallGraph.Drawing G.tail G.head univ r} {D : Set U} {t l d : ℕ}

def flatDividingSubwalls_aux_owner : flatDividingSubwalls_aux_tag r → Option (Site r)
  | none => none
  | some (.inl x) => some x
  | some (.inr e) => some (lo r e)

def flatDividingSubwalls_aux_own (M : WallGraph.Drawing G.tail G.head univ r) (v : U) := flatDividingSubwalls_aux_owner (flatDividingSubwalls_aux_tags M v)

theorem flatDividingSubwalls_aux_ownAt (x) : flatDividingSubwalls_aux_own M (M.nodes x) = some (owner M.d x) := by
  rw [flatDividingSubwalls_aux_own,flatDividingSubwalls_aux_tagAt]
  cases x <;> rfl

private theorem flatDividingSubwalls_aux_ownNone (v) : flatDividingSubwalls_aux_own M v = none ↔ v ∉ range M.nodes := by
  rw [← flatDividingSubwalls_aux_tagsNone]
  unfold flatDividingSubwalls_aux_own
  rcases flatDividingSubwalls_aux_tags M v with _|(p|e) <;> simp [flatDividingSubwalls_aux_owner]

theorem flatDividingSubwalls_aux_ownSome {v : U} {p : Site r} (h : flatDividingSubwalls_aux_own M v = some p) :
    ∃ x, M.nodes x = v ∧ owner M.d x = p := by
  have h' : v ∈ range M.nodes := by
    by_contra n
    rw [(flatDividingSubwalls_aux_ownNone v).mpr n] at h
    contradiction
  obtain ⟨x,rfl⟩ := h'
  exact ⟨x,rfl,Option.some.inj ((flatDividingSubwalls_aux_ownAt x).symm.trans h)⟩

end





section

open Set Shared
open Shared.Wall (Link Site)
open Shared.Tracks (col)

variable {H : Wall G r} {W : Wall G (h+1)}

private theorem flatDividingSubwalls_aux_pointFinite (r : ℕ) : Finite (Point r) := by
  let f : Point r → Fin (2*r+1) × Fin (r+1) :=
    fun i ↦ (⟨i.val.1,Nat.lt_succ_of_le i.property.2.1⟩,
      ⟨i.val.2,Nat.lt_succ_of_le i.property.2.2.2.1⟩)
  exact Finite.of_injective f (fun p q e ↦ Subtype.ext (Prod.ext
    (congrArg (fun a ↦ a.1.val) e) (congrArg (fun a ↦ a.2.val) e)))

theorem flatDividingSubwalls_aux_mapFinite (r h : ℕ) : Finite (flatDividingSubwalls_aux_map r h) := by
  let _ := flatDividingSubwalls_aux_pointFinite r
  let _ := flatDividingSubwalls_aux_pointFinite (h+1)
  unfold flatDividingSubwalls_aux_map
  infer_instance

private theorem flatDividingSubwalls_aux_mapInj (f : flatDividingSubwalls_aux_map r h) : Function.Injective f.val := by
  obtain ⟨a,b,_,_,_,_,g⟩ := f.property
  intro p q e
  have eq := congrArg Subtype.val e
  rw [g,g] at eq
  simp only [Prod.ext_iff,add_left_inj] at eq
  exact Subtype.ext (Prod.ext eq.1 eq.2)

private theorem flatDividingSubwalls_aux_edgeMapInj (f : flatDividingSubwalls_aux_map r h) : Function.Injective (flatDividingSubwalls_aux_edgeMap f) := by
  intro e g eq
  have he := congrArg Subtype.val eq
  exact Subtype.ext (Prod.ext (flatDividingSubwalls_aux_mapInj f (Prod.mk.inj he).1) (flatDividingSubwalls_aux_mapInj f (Prod.mk.inj he).2))

def flatDividingSubwalls_aux_routeMap (H : Wall G r) (full : H.omitted = ∅)
    (f : flatDividingSubwalls_aux_map r h) (e : WallEdge (h+1)) : ↥(H.omittedᶜ) := ⟨flatDividingSubwalls_aux_edgeMap f e,by simp [full]⟩

def flatDividingSubwalls_aux_make (H : Wall G r) (full : H.omitted = ∅)
    (hh : 2 ≤ h) (f : flatDividingSubwalls_aux_map r h) : Wall G (h+1) where
  order := by omega
  vertex := ⟨H.vertex ∘ f.val,H.vertex.injective.comp (flatDividingSubwalls_aux_mapInj f)⟩
  omitted := ∅
  route e := H.route (flatDividingSubwalls_aux_routeMap H full f e.val)
  ends e := H.ends _
  fresh e := (H.fresh (flatDividingSubwalls_aux_routeMap H full f e.val)).mono_right (by
    rintro _ ⟨p,rfl⟩
    exact ⟨f.val p,rfl⟩)
  apart := fun _ _ ne ↦ H.apart (fun eq ↦ ne (Subtype.ext
    (flatDividingSubwalls_aux_edgeMapInj f (congrArg Subtype.val eq))))
  separate := fun _ _ ne ↦ H.separate (fun eq ↦ ne (Subtype.ext
    (flatDividingSubwalls_aux_edgeMapInj f (congrArg Subtype.val eq))))

theorem flatDividingSubwalls_aux_made (H : Wall G r) (full : H.omitted = ∅)
    (hh : 2 ≤ h) (he : Even h) (f : flatDividingSubwalls_aux_map r h) :
    subwall H (flatDividingSubwalls_aux_make H full hh f) := by
  obtain ⟨a,b,ha,hb,w,t,g⟩ := f.property
  exact ⟨⟨hh,he,rfl⟩,a,b,ha,hb,w,t,fun p ↦ ⟨_,g p,rfl⟩,
    fun e ↦ ⟨flatDividingSubwalls_aux_routeMap H full f e.val,rfl⟩⟩

theorem flatDividingSubwalls_aux_represents (full : H.omitted = ∅) (hh : 2 ≤ h) (sub : subwall H W) :
    ∃ f : flatDividingSubwalls_aux_map r h, W = flatDividingSubwalls_aux_make H full hh f := by
  obtain ⟨⟨_,_,all⟩,a,b,ha,hb,w,t,g,copy⟩ := sub
  choose p coords vertex using g
  let f : flatDividingSubwalls_aux_map r h := ⟨p,a,b,ha,hb,w,t,coords⟩
  have steps (e) : W.route e = H.route (flatDividingSubwalls_aux_routeMap H full f e.val) := by
    obtain ⟨i,eq⟩ := copy e
    have h := W.ends e
    rw [eq,vertex,vertex] at h
    have v := H.ends i
    have he : i = flatDividingSubwalls_aux_routeMap H full f e.val := by
      exact Subtype.ext (Subtype.ext (Prod.ext (H.vertex.injective (v.1.symm.trans h.1))
        (H.vertex.injective (v.2.symm.trans h.2))))
    exact eq.trans (congrArg H.route he)
  refine ⟨f,?_⟩
  have emb : W.vertex = (flatDividingSubwalls_aux_make H full hh f).vertex := Function.Embedding.ext vertex
  cases W with
  | mk order nodes omitted route ends fresh apart separate =>
    change omitted = ∅ at all
    subst omitted
    change nodes = _ at emb
    subst nodes
    have e : route = (flatDividingSubwalls_aux_make H full hh f).route := funext steps
    subst route
    rfl

end

section

open Shared Set
open Shared.Wall (Site Link lo hi)

variable {H : Wall G r} {M : WallGraph.Drawing G.tail G.head univ r}

def flatDividingSubwalls_aux_here (p : Point r) (z : flatDividingSubwalls_aux_tag r) := flatDividingSubwalls_aux_xy (flatDividingSubwalls_aux_original z) = p.val

private def flatDividingSubwalls_aux_line (e : WallEdge r) (i : Link r) :=
  flatDividingSubwalls_aux_xy (some (lo r i)) = e.val.1.val ∧ flatDividingSubwalls_aux_xy (some (hi r i)) = e.val.2.val

private def flatDividingSubwalls_aux_there (e : WallEdge r) (z : flatDividingSubwalls_aux_tag r) :=
  ∃ i, z = some (.inr i) ∧ flatDividingSubwalls_aux_line e i

theorem flatDividingSubwalls_aux_hereIff (idx : flatDividingSubwalls_aux_index H M) (p : Point r) (v : U) :
    flatDividingSubwalls_aux_here p (flatDividingSubwalls_aux_tags M v) ↔ H.vertex p = v := by
  have read (q) : flatDividingSubwalls_aux_xy (some q) = (idx.s q).val := (idx.coords q).symm
  refine ⟨?_,?_⟩
  · unfold flatDividingSubwalls_aux_here
    intro eq
    have live : v ∈ range M.nodes := by
      by_contra n
      rw [(flatDividingSubwalls_aux_tagsNone v).mpr n] at eq
      have h : 0 = p.val.1 := congrArg Prod.fst eq
      have := p.property.1
      omega
    obtain ⟨q|⟨e,j⟩,rfl⟩ := live
    · rw [flatDividingSubwalls_aux_tagAt] at eq
      have e : idx.s q = p := Subtype.ext ((read q).symm.trans eq)
      exact e ▸ (idx.nodes q).symm
    rw [flatDividingSubwalls_aux_tagAt] at eq
    have h : 0 = p.val.1 := congrArg Prod.fst eq
    have := p.property.1
    omega
  rintro rfl
  obtain ⟨q,rfl⟩ := idx.s.surjective p
  rw [← idx.nodes,flatDividingSubwalls_aux_here,flatDividingSubwalls_aux_tagAt]
  exact read q

private theorem flatDividingSubwalls_aux_lineIff (idx : flatDividingSubwalls_aux_index H M) (e : ↥(H.omittedᶜ)) (i : Link r) :
    flatDividingSubwalls_aux_line e.val i ↔ idx.t i = e := by
  have eq : flatDividingSubwalls_aux_xy (some (lo r i)) = (idx.t i).val.val.1.val ∧
      flatDividingSubwalls_aux_xy (some (hi r i)) = (idx.t i).val.val.2.val := by
    rw [idx.ends]
    exact ⟨(idx.coords _).symm,(idx.coords _).symm⟩
  unfold flatDividingSubwalls_aux_line
  rw [eq.1,eq.2]
  exact ⟨fun h ↦ Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))),
    by rintro rfl;exact ⟨rfl,rfl⟩⟩

private theorem flatDividingSubwalls_aux_thereIff (idx : flatDividingSubwalls_aux_index H M) (e : ↥(H.omittedᶜ)) (v : U) :
    flatDividingSubwalls_aux_there e.val (flatDividingSubwalls_aux_tags M v) ↔ v ∈ (H.route e).internal := by
  obtain ⟨i,rfl⟩ := idx.t.surjective e
  rw [← idx.mid]
  constructor
  · rintro ⟨k,h,eq⟩
    obtain rfl := idx.t.injective ((flatDividingSubwalls_aux_lineIff idx _ _).mp eq)
    have live : v ∈ range M.nodes := by
      by_contra n
      rw [(flatDividingSubwalls_aux_tagsNone v).mpr n] at h
      contradiction
    obtain ⟨q|⟨l,j⟩,rfl⟩ := live
    · rw [flatDividingSubwalls_aux_tagAt] at h;cases h
    rw [flatDividingSubwalls_aux_tagAt] at h
    cases Sum.inr.inj (Option.some.inj h)
    exact ⟨_,rfl⟩
  rintro ⟨j,rfl⟩
  exact ⟨i,flatDividingSubwalls_aux_tagAt _,(flatDividingSubwalls_aux_lineIff idx _ _).mpr rfl⟩

private theorem flatDividingSubwalls_aux_stepIff (idx : flatDividingSubwalls_aux_index H M) (e : ↥(H.omittedᶜ)) (a : E) :
    a ∈ range (H.route e).e ↔ a ∈ range M.steps ∧
      ∃ j, flatDividingSubwalls_aux_line e.val j ∧ flatDividingSubwalls_aux_both (flatDividingSubwalls_aux_tags M) j (G.tail a) (G.head a) := by
  obtain ⟨i,rfl⟩ := idx.t.surjective e
  rw [← idx.steps]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨⟨_,rfl⟩,i,(flatDividingSubwalls_aux_lineIff idx _ _).mpr rfl,flatDividingSubwalls_aux_known i j⟩
  rintro ⟨ha,j,h,ok⟩
  obtain rfl := idx.t.injective ((flatDividingSubwalls_aux_lineIff idx _ _).mp h)
  exact (flatDividingSubwalls_aux_linkRead _ _ ha).mp ok

end

section

open Shared Set

variable {H : Wall G r} {M : WallGraph.Drawing G.tail G.head univ r}
    (full : H.omitted = ∅) (hh : 2 ≤ h) (f : flatDividingSubwalls_aux_map r h)

private abbrev flatDividingSubwalls_aux_links (h : ℕ) := ↥((∅ : Set (WallEdge (h+1)))ᶜ)

def flatDividingSubwalls_aux_inWall (f : flatDividingSubwalls_aux_map r h) (z : flatDividingSubwalls_aux_tag r) :=
  (∃ p, flatDividingSubwalls_aux_here (f.val p) z) ∨ ∃ e : flatDividingSubwalls_aux_links h, flatDividingSubwalls_aux_there (flatDividingSubwalls_aux_edgeMap f e.val) z

def flatDividingSubwalls_aux_inRim (f : flatDividingSubwalls_aux_map r h) (z : flatDividingSubwalls_aux_tag r) :=
  (∃ p : Point (h+1), (p.val.2 = 1 ∨ p.val.2 = h+1 ∨ p.val.1 ≤ 2 ∨ 2*(h+1) ≤ p.val.1+1) ∧
    flatDividingSubwalls_aux_here (f.val p) z) ∨ ∃ e : flatDividingSubwalls_aux_links h, flatDividingSubwalls_aux_there (flatDividingSubwalls_aux_edgeMap f e.val) z ∧
      let x := e.val.val.1.val
      let y := e.val.val.2.val
      (x.2 = y.2 ∧ (x.2 = 1 ∨ x.2 = h+1)) ∨ y.1 ≤ 2 ∨ 2*(h+1) ≤ x.1+1

def flatDividingSubwalls_aux_inSteps (f : flatDividingSubwalls_aux_map r h) (x y : flatDividingSubwalls_aux_tag r) :=
  ∃ e : flatDividingSubwalls_aux_links h, ∃ i, flatDividingSubwalls_aux_line (flatDividingSubwalls_aux_edgeMap f e.val) i ∧ flatDividingSubwalls_aux_onLink i x ∧ flatDividingSubwalls_aux_onLink i y

def flatDividingSubwalls_aux_nodeCode (f : flatDividingSubwalls_aux_map r h) (z : flatDividingSubwalls_aux_tag r) :=
  if p : ∃ q, flatDividingSubwalls_aux_here (f.val q) z then p.choose.val else (0,0)

theorem flatDividingSubwalls_aux_readVertices (idx : flatDividingSubwalls_aux_index H M) (v : U) :
    flatDividingSubwalls_aux_inWall f (flatDividingSubwalls_aux_tags M v) ↔ v ∈ (flatDividingSubwalls_aux_make H full hh f).vertices := by
  unfold flatDividingSubwalls_aux_inWall Wall.vertices
  rw [mem_union,mem_range,mem_iUnion]
  exact or_congr (exists_congr fun p ↦ flatDividingSubwalls_aux_hereIff idx _ v)
    (exists_congr fun e ↦ flatDividingSubwalls_aux_thereIff idx (flatDividingSubwalls_aux_routeMap H full f e.val) v)

theorem flatDividingSubwalls_aux_readRim (idx : flatDividingSubwalls_aux_index H M) (v : U) :
    flatDividingSubwalls_aux_inRim f (flatDividingSubwalls_aux_tags M v) ↔ v ∈ (flatDividingSubwalls_aux_make H full hh f).rim := by
  exact or_congr (exists_congr fun p ↦ and_congr_right fun _ ↦ flatDividingSubwalls_aux_hereIff idx _ v)
    (exists_congr fun e ↦ and_congr_left fun _ ↦ flatDividingSubwalls_aux_thereIff idx (flatDividingSubwalls_aux_routeMap H full f e.val) v)

theorem flatDividingSubwalls_aux_readSteps (idx : flatDividingSubwalls_aux_index H M) (a : E) :
    a ∈ range M.steps ∧ flatDividingSubwalls_aux_inSteps f (flatDividingSubwalls_aux_tags M (G.tail a)) (flatDividingSubwalls_aux_tags M (G.head a)) ↔
      a ∈ (flatDividingSubwalls_aux_make H full hh f).steps := by
  unfold Wall.steps
  rw [mem_iUnion]
  refine ⟨?_,?_⟩
  · rintro ⟨ha,e,ok⟩
    exact ⟨e,(flatDividingSubwalls_aux_stepIff idx (flatDividingSubwalls_aux_routeMap H full f e.val) a).mpr ⟨ha,ok⟩⟩
  rintro ⟨e,he⟩
  obtain ⟨ha,ok⟩ := (flatDividingSubwalls_aux_stepIff idx (flatDividingSubwalls_aux_routeMap H full f e.val) a).mp he
  exact ⟨ha,e,ok⟩

theorem flatDividingSubwalls_aux_subCode {u m : ℕ} {Γ : Graph (Fin u) (Fin m)} {H : Wall Γ r}
    {M : WallGraph.Drawing Γ.tail Γ.head univ r} (full : H.omitted = ∅) (idx : flatDividingSubwalls_aux_index H M) :
    wallCode (flatDividingSubwalls_aux_make H full hh f) =
      .pair (setCode (flatDividingSubwalls_aux_make H full hh f).steps)
        (.vec u fun v ↦ flatDividingSubwalls_aux_pairCode (flatDividingSubwalls_aux_nodeCode f (flatDividingSubwalls_aux_tags M v))) := by
  let W := flatDividingSubwalls_aux_make H full hh f
  apply congrArg (Value.pair (setCode W.steps))
  apply congrArg (Value.vec u)
  funext v
  have read (p) : flatDividingSubwalls_aux_here (f.val p) (flatDividingSubwalls_aux_tags M v) ↔ W.vertex p = v := flatDividingSubwalls_aux_hereIff idx _ v
  unfold flatDividingSubwalls_aux_nodeCode
  split
  · rename_i live
    have b := (exists_congr read).mpr live
    rw [dite_eq_left b]
    have eq : live.choose = b.choose := W.vertex.injective
      (live.choose_spec.trans ((read _).mp b.choose_spec).symm)
    rw [eq];rfl
  rename_i miss
  rw [dite_eq_right (fun h ↦ miss ((exists_congr read).mp h))]
  rfl

end








section

open Set

variable {Ω : Type} {u : Ω → ℕ} {k n : ℕ}

def flatDividingSubwalls_aux_selected (Y : Set (Fin k)) (j : ℕ) := ∃ y ∈ Y, y.val = j

def flatDividingSubwalls_aux_part (D : Set (Fin n)) (Y : Set (Fin k)) :=
  {v | ∃ i : Fin (flatDividingSubwalls_aux_sorted D).length, flatDividingSubwalls_aux_selected Y i.val ∧ (flatDividingSubwalls_aux_sorted D).get i = v}

theorem flatDividingSubwalls_aux_length (D : Set (Fin n)) : (flatDividingSubwalls_aux_sorted D).length = D.ncard := by
  rw [Set.ncard_eq_toFinset_card',flatDividingSubwalls_aux_sorted,Finset.length_sort]

theorem flatDividingSubwalls_aux_canPick {X D : Set (Fin n)} (small : D.ncard < k) (sub : X ⊆ D) :
    ∃ Y : Set (Fin k), flatDividingSubwalls_aux_part D Y = X := by
  let l := flatDividingSubwalls_aux_sorted D
  have lt : l.length < k := (flatDividingSubwalls_aux_length D).trans_lt small
  let Y : Set (Fin k) := {y | ∃ i : Fin l.length, y.val = i.val ∧ l.get i ∈ X}
  refine ⟨Y,Set.ext fun v ↦ ?_⟩
  constructor
  · rintro ⟨i,⟨y,⟨j,eq,mem⟩,val⟩,rfl⟩
    have same : j = i := Fin.ext (eq.symm.trans val)
    exact same ▸ mem
  intro h
  have mem : v ∈ l := by simpa [l,flatDividingSubwalls_aux_sorted] using sub h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  exact ⟨i,⟨⟨i.val,i.isLt.trans lt⟩,⟨i,rfl,h⟩,rfl⟩,rfl⟩

end




section

variable {p t k : ℕ}

def flatDividingSubwalls_aux_translates (hh : 2 ≤ h) (f : Fin t → flatDividingSubwalls_aux_map (r+1) h)
    (i : flatDividingSubwalls_aux_inp r) (j : Fin t) := flatDividingSubwalls_aux_make i.H i.full.2.2 hh (f j)

def flatDividingSubwalls_aux_valid (p : ℕ) (hh : 2 ≤ h) (D : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u))
    (Y : Set (Fin k)) (f : Fin t → flatDividingSubwalls_aux_map (r+1) h) (i : flatDividingSubwalls_aux_inp r) :=
  flatFamily i.H p t h (flatDividingSubwalls_aux_part (D i) Y) (flatDividingSubwalls_aux_translates hh f i)

-- Graph Minors XIII (9.6)–(9.7). Once the first bounded deletion is
-- known, all smaller choices can be tested in a fixed order, using the
-- order of the deleted vertex numbers to refer to each subset.
end

section

open Set

variable {p t k : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

-- Test the deletion bound, pairwise disjointness and avoidance
-- of the deletion before testing the compasses.
private def flatDividingSubwalls_aux_admissible (p : ℕ) (hh : 2 ≤ h) (D : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u))
    (Y : Set (Fin k)) (f : Fin t → flatDividingSubwalls_aux_map (r+1) h) (i : flatDividingSubwalls_aux_inp r) :=
  let X := flatDividingSubwalls_aux_part (D i) Y
  let W := flatDividingSubwalls_aux_translates hh f i
  X.ncard < p.choose 2 ∧ Pairwise (fun j l ↦ Disjoint (W j).vertices (W l).vertices) ∧
    ∀ j, Disjoint X (W j).vertices

private theorem flatDividingSubwalls_aux_trial.family (free : flatDividingSubwalls_aux_scratch P) (hh : 2 ≤ h) (he : Even h)
    (D : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) (Y : Set (Fin k)) (f : Fin t → flatDividingSubwalls_aux_map (r+1) h)
    (basic : flatDividingSubwalls_aux_trial r P (flatDividingSubwalls_aux_admissible p hh D Y f))
    (setup : ∀ j, flatDividingSubwalls_aux_schedule r P (fun i ↦ flatDividingSubwalls_aux_siteReady (i := i) (P i) (flatDividingSubwalls_aux_translates hh f i j)
      (i.G.induced (flatDividingSubwalls_aux_part (D i) Y)ᶜ ∪ i.H.steps))) :
    flatDividingSubwalls_aux_trial r P (flatDividingSubwalls_aux_valid p hh D Y f) := by
  let W := fun j i ↦ flatDividingSubwalls_aux_translates hh f i j
  let A := fun i : flatDividingSubwalls_aux_inp r ↦ i.G.induced (flatDividingSubwalls_aux_part (D i) Y)ᶜ ∪ i.H.steps
  have sub (j) (i : flatDividingSubwalls_aux_inp r) : subwall i.H (W j i) :=
    flatDividingSubwalls_aux_made i.H i.full.2.2 hh he (f j)
  have each := fun j ↦ flatDividingSubwalls_aux_trial.wall (W j) A (sub j) (setup j)
  have all := flatDividingSubwalls_aux_trial.all (R := fun j i ↦ (W j i).flat (A i) ∧ dividing i.H (W j i) (A i))
    free each
  apply (flatDividingSubwalls_aux_trial.and free basic all).congr
  intro i
  constructor
  · rintro ⟨⟨size,apart,avoid⟩,ok⟩
    exact ⟨size,apart,fun j ↦ ⟨sub j i,avoid j,ok j⟩⟩
  rintro ⟨size,apart,ok⟩
  exact ⟨⟨size,apart,fun j ↦ (ok j).2.1⟩,fun j ↦ (ok j).2.2⟩

end

section

variable {p t k : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

private theorem flatDividingSubwalls_aux_trial.admissible (s : flatDividingSubwalls_aux_stable P) (hh : 2 ≤ h)
    (D : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) (Y : Set (Fin k)) (f : Fin t → flatDividingSubwalls_aux_map (r+1) h)
    (cut : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ flatDividingSubwalls_aux_part (D i) Y))
    (live : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (flatDividingSubwalls_aux_translates hh f i j).vertices)) :
    flatDividingSubwalls_aux_trial r P (flatDividingSubwalls_aux_admissible p hh D Y f) := by
  let J := {e : Fin t × Fin t // e.1 ≠ e.2}
  let A (e : J) (i : flatDividingSubwalls_aux_inp r) :=
    Disjoint (flatDividingSubwalls_aux_translates hh f i e.val.1).vertices (flatDividingSubwalls_aux_translates hh f i e.val.2).vertices
  have pair := flatDividingSubwalls_aux_trial.all (R := A) s.scratch fun e ↦
    flatDividingSubwalls_aux_trial.disjoint s (live e.val.1) (live e.val.2)
  let B (j : Fin t) (i : flatDividingSubwalls_aux_inp r) :=
    Disjoint (flatDividingSubwalls_aux_part (D i) Y) (flatDividingSubwalls_aux_translates hh f i j).vertices
  have avoid := flatDividingSubwalls_aux_trial.all (R := B) s.scratch fun j ↦ flatDividingSubwalls_aux_trial.disjoint s cut (live j)
  apply (flatDividingSubwalls_aux_trial.and s.scratch (flatDividingSubwalls_aux_trial.small s cut (p.choose 2))
    (flatDividingSubwalls_aux_trial.and s.scratch pair avoid)).congr
  intro i
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun b j l ne ↦ b ⟨(j,l),ne⟩,fun b e ↦ b e.property⟩

end

section

open Shared Set

variable {p t k c d : ℕ} {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

-- The coordinates of a corner in a translated wall are fixed before
-- the input graph is read. Only its vertex number has to be found.
theorem flatDividingSubwalls_aux_cornerPoint (hh : 2 ≤ h) (he : Even h) (j : Fin 4) :
    ∃ q : Point (h+1), ∀ {U E : Type} {G : Graph U E} (W : Wall G (h+1))
      (x : Fin 4 → U), W.corners x → x j = W.vertex q := by
  let y : Fin 4 → ℕ × ℕ := ![(2,1),(2*(h+1),1),(2*(h+1)-1,h+1),(1,h+1)]
  have odd : ¬Even (h+1) := by simp [Nat.even_add_one,he]
  have site : ∃ q : Point (h+1), q.val = y j := by
    refine ⟨⟨y j,?_⟩,rfl⟩
    fin_cases j <;> simp [y,odd] <;> omega
  obtain ⟨q,eq⟩ := site
  refine ⟨q,?_⟩
  intro U E G W x hx
  obtain ⟨a,ha,b⟩ := hx j
  have same : a = q := by
    apply Subtype.ext
    simpa only [eq,y,odd,↓reduceIte] using b
  exact same ▸ ha

-- A label is either an original site, the identity of a subdivided
-- link, or the outside label. This test never inspects an unbounded
-- word describing the whole wall.
theorem flatDividingSubwalls_aux_trial.validate (a : flatDividingSubwalls_aux_archive c d P) (gap : c+3 ≤ d)
    (hh : 2 ≤ h) (he : Even h)
    (M : ∀ i : flatDividingSubwalls_aux_inp r, WallGraph.Drawing i.G.tail i.G.head univ (r+1))
    (idx : ∀ i, flatDividingSubwalls_aux_index i.H (M i))
    (tags : ∀ z, flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .vertices)
      (fun j ↦ flatDividingSubwalls_aux_tags (M j.1) j.2 = z))
    (steps : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ i.H.steps))
    (D : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) (Y : Set (Fin k))
    (cut : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ flatDividingSubwalls_aux_part (D i) Y))
    (left : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .edges)
      (fun z ↦ z.1.G.tail z.2 ∈ flatDividingSubwalls_aux_part (D z.1) Y))
    (right : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .edges)
      (fun z ↦ z.1.G.head z.2 ∈ flatDividingSubwalls_aux_part (D z.1) Y))
    (f : Fin t → flatDividingSubwalls_aux_map (r+1) h) : flatDividingSubwalls_aux_trial r P (flatDividingSubwalls_aux_valid p hh D Y f) := by
  let W := flatDividingSubwalls_aux_translates hh f
  let A (i : flatDividingSubwalls_aux_inp r) := i.G.induced (flatDividingSubwalls_aux_part (D i) Y)ᶜ ∪ i.H.steps
  have edges : flatDividingSubwalls_aux_maskKey P .edges A := (left.neg.and right.neg).or steps
  have host : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ i.H.vertices) := by
    apply (flatDividingSubwalls_aux_pred.table tags (fun z ↦ z ≠ none)).congr
    intro z
    erw [ne_eq,flatDividingSubwalls_aux_tagsNone (M := M z.1) z.2,not_not,(flatDividingSubwalls_aux_ranges (idx z.1)).1]
    rfl
  have live (j) : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (W i j).vertices) := by
    apply (flatDividingSubwalls_aux_pred.table tags (flatDividingSubwalls_aux_inWall (f j))).congr
    exact fun z ↦ flatDividingSubwalls_aux_readVertices z.1.full.2.2 hh (f j) (idx z.1) z.2
  have rim (j) : flatDividingSubwalls_aux_maskKey P .vertices (fun i ↦ (W i j).rim) := by
    apply (flatDividingSubwalls_aux_pred.table tags (flatDividingSubwalls_aux_inRim (f j))).congr
    exact fun z ↦ flatDividingSubwalls_aux_readRim z.1.full.2.2 hh (f j) (idx z.1) z.2
  apply flatDividingSubwalls_aux_trial.family a.stable.scratch hh he D Y f
    (flatDividingSubwalls_aux_trial.admissible a.stable hh D Y f cut live)
  intro j
  choose x corner' _inj _rim using fun i ↦
    flatDividingSubwalls_aux_corners (W := W i j) (flatDividingSubwalls_aux_made i.H i.full.2.2 hh he (f j)).1
  apply a.setup gap (fun i ↦ W i j) A x corner' _ edges host (live j) (rim j)
  intro l
  obtain ⟨q,same⟩ := flatDividingSubwalls_aux_cornerPoint hh he l
  apply (flatDividingSubwalls_aux_pred.table tags (flatDividingSubwalls_aux_here ((f j).val q))).congr
  intro z
  erw [flatDividingSubwalls_aux_hereIff (idx z.1) _ z.2,Set.mem_singleton_iff,same (W z.1 j) _ (corner' z.1)]
  exact eq_comm

end

section

open Shared Set
open Shared.Wall (Site Link lo hi)
open Shared.Subdivision (source target)

variable {M : WallGraph.Drawing G.tail G.head univ r}

-- Stop a scan from one original site before entering any other
-- original site. It sees exactly the interiors of the incident links.
private def flatDividingSubwalls_aux_rayRoom (M : WallGraph.Drawing G.tail G.head univ r) (p : Site r) :=
  {v | flatDividingSubwalls_aux_original (flatDividingSubwalls_aux_tags M v) = none ∨ flatDividingSubwalls_aux_tags M v = some (.inl p)}

private def flatDividingSubwalls_aux_onRay (M : WallGraph.Drawing G.tail G.head univ r) (p : Site r) (v : U) :=
  G.reaches (flatDividingSubwalls_aux_rayRoom M p) (range M.steps) (M.nodes (.inl p)) v

private theorem flatDividingSubwalls_aux_onRay.root (p : Site r) :
    flatDividingSubwalls_aux_onRay M p (M.nodes (.inl p)) := by
  have h : M.nodes (.inl p) ∈ flatDividingSubwalls_aux_rayRoom M p := .inr (flatDividingSubwalls_aux_tagAt _)
  exact ⟨h,h,.refl⟩

private theorem flatDividingSubwalls_aux_onRay.advance {p : Site r} {x y : U} (a : flatDividingSubwalls_aux_onRay M p x)
    (tag : flatDividingSubwalls_aux_original (flatDividingSubwalls_aux_tags M y) = none) {e : E} (mem : e ∈ range M.steps)
    (adj : G.joins e x y) : flatDividingSubwalls_aux_onRay M p y :=
  ⟨a.1,.inl tag,a.2.2.tail ⟨a.2.1,.inl tag,e,mem,adj⟩⟩

private theorem flatDividingSubwalls_aux_onRay.loEnd (i : Link r) (j : Fin (M.d i)) :
    flatDividingSubwalls_aux_onRay M (lo r i) (M.nodes (.inr ⟨i,j⟩)) := by
  have go (k : Fin (M.d i+1)) :
      flatDividingSubwalls_aux_onRay M (lo r i) (M.nodes (source (lo r) M.d ⟨i,k⟩)) := by
    induction k using Fin.induction with
    | zero => simpa [source] using (flatDividingSubwalls_aux_onRay.root (M := M) (lo r i))
    | succ k ih =>
      have e : G.joins (M.steps ⟨i,k.castSucc⟩) (M.nodes (source (lo r) M.d ⟨i,k.castSucc⟩))
          (M.nodes (.inr ⟨i,k⟩)) := by
        simpa [target] using (show G.joins (M.steps ⟨i,k.castSucc⟩)
          (M.nodes (source (lo r) M.d ⟨i,k.castSucc⟩))
          (M.nodes (target (hi r) M.d ⟨i,k.castSucc⟩)) from M.reads _)
      have y := ih.advance (by rw [flatDividingSubwalls_aux_tagAt]; rfl) ⟨_,rfl⟩ e
      simpa [source] using y
  simpa [source] using go j.succ

private theorem flatDividingSubwalls_aux_onRay.hiEnd (i : Link r) (j : Fin (M.d i)) :
    flatDividingSubwalls_aux_onRay M (hi r i) (M.nodes (.inr ⟨i,j⟩)) := by
  have go (k : Fin (M.d i+1)) :
      flatDividingSubwalls_aux_onRay M (hi r i) (M.nodes (target (hi r) M.d ⟨i,k⟩)) := by
    induction k using Fin.reverseInduction with
    | last => simpa [target] using (flatDividingSubwalls_aux_onRay.root (M := M) (hi r i))
    | cast k ih =>
      have e : G.joins (M.steps ⟨i,k.succ⟩) (M.nodes (.inr ⟨i,k⟩))
          (M.nodes (target (hi r) M.d ⟨i,k.succ⟩)) := by
        simpa [source] using (show G.joins (M.steps ⟨i,k.succ⟩)
          (M.nodes (source (lo r) M.d ⟨i,k.succ⟩))
          (M.nodes (target (hi r) M.d ⟨i,k.succ⟩)) from M.reads _)
      have rev : G.joins (M.steps ⟨i,k.succ⟩) (M.nodes (target (hi r) M.d ⟨i,k.succ⟩))
          (M.nodes (.inr ⟨i,k⟩)) := Or.symm e
      have y := ih.advance (by rw [flatDividingSubwalls_aux_tagAt]; rfl) ⟨_,rfl⟩ rev
      simpa [target] using y
  simpa [target] using go j.castSucc

private theorem flatDividingSubwalls_aux_onRay.locate {p : Site r} {v : U} (a : flatDividingSubwalls_aux_onRay M p v) :
    flatDividingSubwalls_aux_tags M v = some (.inl p) ∨
      ∃ i : Link r, flatDividingSubwalls_aux_tags M v = some (.inr i) ∧ (p = lo r i ∨ p = hi r i) := by
  obtain ⟨_,_,walk⟩ := a
  induction walk with
  | refl => exact .inl (flatDividingSubwalls_aux_tagAt _)
  | @tail x y _ step ih =>
    obtain ⟨atX,room,_,⟨⟨i,j⟩,rfl⟩,adj⟩ := step
    obtain ⟨hx,hy⟩ := (flatDividingSubwalls_aux_bothEnds (x := flatDividingSubwalls_aux_tags M) (i := i) adj).mp (flatDividingSubwalls_aux_known i j)
    rcases room with room|root
    · have mid : flatDividingSubwalls_aux_tags M y = some (.inr i) := by
        generalize flatDividingSubwalls_aux_tags M y = z at hy room ⊢
        rcases z with _|(q|k) <;> simp [flatDividingSubwalls_aux_onLink,flatDividingSubwalls_aux_original] at hy room ⊢
        exact hy
      refine .inr ⟨i,mid,?_⟩
      rcases ih atX with root|⟨k,e,ends⟩
      · rw [root] at hx
        exact hx
      rw [e] at hx
      have eq : k = i := hx
      exact eq ▸ ends
    exact .inl root

private theorem flatDividingSubwalls_aux_onRay.label (M : WallGraph.Drawing G.tail G.head univ r)
    (v : U) (i : Link r) :
    flatDividingSubwalls_aux_tags M v = some (.inr i) ↔ flatDividingSubwalls_aux_original (flatDividingSubwalls_aux_tags M v) = none ∧
      flatDividingSubwalls_aux_onRay M (lo r i) v ∧ flatDividingSubwalls_aux_onRay M (hi r i) v := by
  constructor
  · intro tag
    have live : v ∈ range M.nodes := by
      by_contra out
      rw [(flatDividingSubwalls_aux_tagsNone v).mpr out] at tag
      contradiction
    obtain ⟨p|⟨k,j⟩,rfl⟩ := live
    · simp [flatDividingSubwalls_aux_tagAt,flatDividingSubwalls_aux_tagOf] at tag
    rw [flatDividingSubwalls_aux_tagAt] at tag
    have eq : k = i := Sum.inr.inj (Option.some.inj tag)
    subst i
    exact ⟨by rw [flatDividingSubwalls_aux_tagAt]; rfl,flatDividingSubwalls_aux_onRay.loEnd k j,flatDividingSubwalls_aux_onRay.hiEnd k j⟩
  rintro ⟨off,l,h⟩
  rcases l.locate with a|⟨j,b,c⟩
  · simp [a,flatDividingSubwalls_aux_original] at off
  rcases h.locate with a|⟨k,e,f⟩
  · simp [a,flatDividingSubwalls_aux_original] at off
  have eq : j = k := Sum.inr.inj (Option.some.inj (b.symm.trans e))
  subst k
  rw [flatDividingSubwalls_aux_onlyLink c f]
  exact b

end

section

open Shared Set
open Shared.Wall (Site Link lo hi)

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {c d : ℕ}
    {M : ∀ i : flatDividingSubwalls_aux_inp r, WallGraph.Drawing i.G.tail i.G.head univ (r+1)}

private theorem flatDividingSubwalls_aux_readCoord {i : flatDividingSubwalls_aux_inp r}
    {N : WallGraph.Drawing i.G.tail i.G.head univ (r+1)}
    (idx : flatDividingSubwalls_aux_index i.H N) (v : Fin i.u) :
    flatDividingSubwalls_aux_coords i v = flatDividingSubwalls_aux_xy (flatDividingSubwalls_aux_original (flatDividingSubwalls_aux_tags N v)) := by
  have q := (flatDividingSubwalls_aux_coordinates i.H).choose_spec.symm.trans (flatDividingSubwalls_aux_indexCoords idx)
  have e := congrFun (eq_of_heq (Value.vec.inj (Value.pair.inj q).2).2) v
  simp only [flatDividingSubwalls_aux_pairCode,Value.pair.injEq,Value.idx.injEq] at e
  exact Prod.ext e.1 e.2

private theorem flatDividingSubwalls_aux_stable.original (s : flatDividingSubwalls_aux_stable P)
    (idx : ∀ i, flatDividingSubwalls_aux_index i.H (M i)) (p : Option (Site (r+1))) :
    flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ flatDividingSubwalls_aux_original (flatDividingSubwalls_aux_tags (M z.1) z.2) = p) := by
  have x := (s.coord false).eq (flatDividingSubwalls_aux_key.const (flatDividingSubwalls_aux_xy p).1)
  have y := (s.coord true).eq (flatDividingSubwalls_aux_key.const (flatDividingSubwalls_aux_xy p).2)
  apply (x.and y).congr
  intro z
  change (flatDividingSubwalls_aux_coords z.1 z.2).1 = (flatDividingSubwalls_aux_xy p).1 ∧ (flatDividingSubwalls_aux_coords z.1 z.2).2 = (flatDividingSubwalls_aux_xy p).2 ↔ _
  erw [← Prod.ext_iff,flatDividingSubwalls_aux_readCoord (idx z.1) z.2]
  exact flatDividingSubwalls_aux_xyInj.eq_iff

private theorem flatDividingSubwalls_aux_stable.site (s : flatDividingSubwalls_aux_stable P)
    (idx : ∀ i, flatDividingSubwalls_aux_index i.H (M i)) (p : Site (r+1)) :
    flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ flatDividingSubwalls_aux_tags (M z.1) z.2 = some (.inl p)) := by
  apply (s.original idx (some p)).congr
  intro z
  generalize h : flatDividingSubwalls_aux_tags (M z.1) z.2 = u
  rcases u with _|(q|k) <;> simp [flatDividingSubwalls_aux_original]

theorem flatDividingSubwalls_aux_rootIff {N : WallGraph.Drawing G.tail G.head univ r} (p : Site r) (v : U) :
    flatDividingSubwalls_aux_tags N v = some (.inl p) ↔ v = N.nodes (.inl p) := by
  constructor
  · intro h
    have live : v ∈ range N.nodes := by
      by_contra n
      rw [(flatDividingSubwalls_aux_tagsNone v).mpr n] at h
      contradiction
    obtain ⟨q|⟨k,j⟩,rfl⟩ := live
    · rw [flatDividingSubwalls_aux_tagAt] at h
      have e : q = p := Sum.inl.inj (Option.some.inj h)
      rw [e]
    simp [flatDividingSubwalls_aux_tagAt,flatDividingSubwalls_aux_tagOf] at h
  rintro rfl
  exact flatDividingSubwalls_aux_tagAt _

private theorem flatDividingSubwalls_aux_archive.oneRay (a : flatDividingSubwalls_aux_archive c d P) (room : c+3 ≤ d)
    (idx : ∀ i, flatDividingSubwalls_aux_index i.H (M i))
    (steps : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ i.H.steps)) (p : Site (r+1)) :
    ∃ Q, flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive (c+3) d Q ∧ (∀ i w, Q i w → P i w) ∧
      flatDividingSubwalls_aux_maskKey Q .vertices (fun i ↦ {v | flatDividingSubwalls_aux_onRay (M i) p v}) := by
  let X (i : flatDividingSubwalls_aux_inp r) : Set (Fin i.u) := {(M i).nodes (.inl p)}
  let S (i : flatDividingSubwalls_aux_inp r) := flatDividingSubwalls_aux_rayRoom (M i) p
  let A (i : flatDividingSubwalls_aux_inp r) := range (M i).steps
  have orig := a.stable.site idx p
  have root : flatDividingSubwalls_aux_maskKey P .vertices X := orig.congr fun z ↦ flatDividingSubwalls_aux_rootIff p _
  have allow : flatDividingSubwalls_aux_maskKey P .vertices S := (a.stable.original idx none).or orig
  have edges : flatDividingSubwalls_aux_maskKey P .edges A := by
    have eq : A = (fun i ↦ i.H.steps) := funext fun i ↦ (flatDividingSubwalls_aux_ranges (idx i)).2
    rw [eq]
    exact steps
  have sub (i) : X i ⊆ S i := singleton_subset_iff.mpr (.inr (flatDividingSubwalls_aux_tagAt _))
  obtain ⟨Q,run,t,keep,k⟩ := a.reach room edges allow root sub
  refine ⟨Q,run,t,keep,?_⟩
  apply flatDividingSubwalls_aux_pred.congr k
  intro z
  constructor
  · rintro ⟨v,hv,path⟩
    have eq : v = (M z.1).nodes (.inl p) := hv
    subst v
    exact path
  exact fun h ↦ ⟨_,rfl,h⟩

-- The number of scans is fixed by the prescribed elementary wall.
-- Each scan uses at most u sweeps of the edge table.
private theorem flatDividingSubwalls_aux_archive.rays (a : flatDividingSubwalls_aux_archive c d P)
    (idx : ∀ i, flatDividingSubwalls_aux_index i.H (M i))
    (steps : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ i.H.steps)) (L : Finset (Site (r+1)))
    (room : c+3*L.card ≤ d) :
    ∃ Q, flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive (c+3*L.card) d Q ∧ (∀ i w, Q i w → P i w) ∧
      ∀ p ∈ L, flatDividingSubwalls_aux_maskKey Q .vertices (fun i ↦ {v | flatDividingSubwalls_aux_onRay (M i) p v}) := by
  induction L using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,mul_zero,add_zero]
    exact ⟨P,(flatDividingSubwalls_aux_pass.fixed flatDividingSubwalls_aux_fast.idle (fun _ _ h ↦ h)).schedule,a,
      fun _ _ p ↦ p,fun p h ↦ (Finset.notMem_empty p h).elim⟩
  | @insert p L fresh ih =>
    rw [Finset.card_insert_of_notMem fresh,Nat.mul_succ,← add_assoc] at room ⊢
    obtain ⟨Q,run,b,sub,done⟩ := ih (by omega)
    obtain ⟨R,next,g,keep,test⟩ := b.oneRay room idx (steps.restrict sub) p
    refine ⟨R,run.seq next,g,fun i w h ↦ sub i w (keep i w h),?_⟩
    intro q h
    rcases Finset.mem_insert.mp h with rfl|old
    · exact test
    exact (done q old).restrict keep

private theorem flatDividingSubwalls_aux_archive.labels (a : flatDividingSubwalls_aux_archive c d P)
    (idx : ∀ i, flatDividingSubwalls_aux_index i.H (M i)) (steps : flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ i.H.steps))
    (room : c+3*Fintype.card (Site (r+1)) ≤ d) :
    ∃ Q, flatDividingSubwalls_aux_schedule r P Q ∧ flatDividingSubwalls_aux_archive (c+3*Fintype.card (Site (r+1))) d Q ∧
      (∀ i w, Q i w → P i w) ∧
      ∀ k, flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt Q .vertices) (fun z ↦ flatDividingSubwalls_aux_tags (M z.1) z.2 = k) := by
  obtain ⟨Q,s,b,keep,ray⟩ := a.rays idx steps Finset.univ (by simpa using room)
  rw [Finset.card_univ] at b
  have link (i : Link (r+1)) :
      flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt Q .vertices) (fun z ↦ flatDividingSubwalls_aux_tags (M z.1) z.2 = some (.inr i)) := by
    have paths := flatDividingSubwalls_aux_pred.and (ray (lo _ i) (Finset.mem_univ _)) (ray (hi _ i) (Finset.mem_univ _))
    exact ((b.stable.original idx none).and paths).congr fun z ↦
      (flatDividingSubwalls_aux_onRay.label (M z.1) z.2 i).symm
  have someTag (x : Site (r+1) ⊕ Link (r+1)) :
      flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt Q .vertices) (fun z ↦ flatDividingSubwalls_aux_tags (M z.1) z.2 = some x) := by
    cases x with
    | inl p => exact b.stable.site idx p
    | inr i => exact link i
  refine ⟨Q,s,b,keep,?_⟩
  rintro (_|x)
  · apply (flatDividingSubwalls_aux_pred.some _ someTag).neg.congr
    intro z
    generalize flatDividingSubwalls_aux_tags (M z.1) z.2 = v
    cases v <;> simp
  exact someTag x

end

section

open Shared Set
open Shared.Wall (Site)

def flatDividingSubwalls_aux_tableCount (r : ℕ) := 1+3*Fintype.card (Site (r+1))

-- The drawing supplies the mathematical interpretation of the labels.
-- The only input to this computation is the graph and the wall code.
theorem flatDividingSubwalls_aux_prepare (c d : ℕ) (room : flatDividingSubwalls_aux_tableCount r ≤ d)
    (M : ∀ i : flatDividingSubwalls_aux_inp r, WallGraph.Drawing i.G.tail i.G.head univ (r+1))
    (idx : ∀ i, flatDividingSubwalls_aux_index i.H (M i)) :
    ∃ P, flatDividingSubwalls_aux_schedule r (flatDividingSubwalls_aux_clean c) P ∧ flatDividingSubwalls_aux_archive (flatDividingSubwalls_aux_tableCount r) d P ∧
      flatDividingSubwalls_aux_maskKey P .edges (fun i ↦ i.H.steps) ∧
      ∀ k, flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .vertices) (fun z ↦ flatDividingSubwalls_aux_tags (M z.1) z.2 = k) := by
  have enough : 0 < d := by unfold flatDividingSubwalls_aux_tableCount at room; omega
  have a := flatDividingSubwalls_aux_initialTables.archive (r := r) c d
  have first := (flatDividingSubwalls_aux_pass.allocate c d).seq (a.steps enough)
  have s := a.readSteps enough
  have b := a.append .edges flatDividingSubwalls_aux_wallFlag
  obtain ⟨P,run,g,sub,tags⟩ := b.labels idx s room
  exact ⟨P,first.schedule.seq run,g,s.restrict sub,tags⟩

private theorem flatDividingSubwalls_aux_sortedPosition (D : Set (Fin n)) (j : Fin (flatDividingSubwalls_aux_sorted D).length) :
    flatDividingSubwalls_aux_prefixSize D ((flatDividingSubwalls_aux_sorted D).get j).val = j.val := by
  let l := flatDividingSubwalls_aux_sorted D
  have ord : StrictMono l.get := D.toFinset.sortedLT_sort.strictMono_get
  let v (a : Fin j.val) := l.get ⟨a.val,a.isLt.trans j.isLt⟩
  have inj : Injective v := by
    intro x y e
    exact Fin.ext (congrArg (@Fin.val l.length) (ord.injective e))
  have mem (u : Fin n) : u ∈ l ↔ u ∈ D := by simp [l,flatDividingSubwalls_aux_sorted]
  have eq : {u ∈ D | u.val < (l.get j).val} = range v := by
    ext u
    constructor
    · rintro ⟨h,lt⟩
      obtain ⟨a,rfl⟩ := List.mem_iff_get.mp ((mem _).mpr h)
      have smaller : a < j := ord.lt_iff_lt.mp lt
      exact ⟨⟨a.val,smaller⟩,rfl⟩
    rintro ⟨a,rfl⟩
    exact ⟨(mem _).mp (List.get_mem _ _),ord (show (⟨a.val,a.isLt.trans j.isLt⟩ : Fin l.length) < j
      from a.isLt)⟩
  change {u ∈ D | u.val < (l.get j).val}.ncard = _
  rw [eq,ncard_range_of_injective inj,Nat.card_fin]

theorem flatDividingSubwalls_aux_partIff {k : ℕ} (D : Set (Fin n)) (Y : Set (Fin k)) (u : Fin n) :
    u ∈ flatDividingSubwalls_aux_part D Y ↔ u ∈ D ∧ flatDividingSubwalls_aux_selected Y (flatDividingSubwalls_aux_prefixSize D u.val) := by
  have mem (v) : v ∈ flatDividingSubwalls_aux_sorted D ↔ v ∈ D := by simp [flatDividingSubwalls_aux_sorted]
  constructor
  · rintro ⟨j,chosen,rfl⟩
    rw [flatDividingSubwalls_aux_sortedPosition]
    exact ⟨(mem _).mp (List.get_mem _ _),chosen⟩
  rintro ⟨h,sel⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((mem _).mpr h)
  exact ⟨j,by rwa [flatDividingSubwalls_aux_sortedPosition] at sel,rfl⟩

end

section

open Set

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {c d k : ℕ}

def flatDividingSubwalls_aux_lookupSet (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop)
    (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) :=
  ∀ (t : flatDividingSubwalls_aux_port) (v : ∀ z : flatDividingSubwalls_aux_rowIndex r t, Fin z.1.u),
    flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P t) (fun z ↦ (v z).val) →
      flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P t) (fun z ↦ v z ∈ X z.1)

private theorem flatDividingSubwalls_aux_key.selected {Ω : Type} {Q : Ω → flatDividingSubwalls_aux_mem → Prop} {x : Ω → ℕ}
    (a : flatDividingSubwalls_aux_key Q x) (Y : Set (Fin k)) :
    flatDividingSubwalls_aux_pred Q (fun i ↦ flatDividingSubwalls_aux_selected Y (x i)) := by
  apply (flatDividingSubwalls_aux_pred.some (fun j : Y ↦ fun i ↦ j.val.val = x i)
    (fun j ↦ (flatDividingSubwalls_aux_key.const j.val.val).eq a)).congr
  intro i
  exact ⟨fun ⟨j,e⟩ ↦ ⟨j.val,j.property,e⟩,fun ⟨j,h,e⟩ ↦ ⟨⟨j,h⟩,e⟩⟩

-- Record the bit and the rank separately. Both can then be read at
-- arbitrary endpoints, independently of the order of the edge list.
theorem flatDividingSubwalls_aux_archive.subsets (a : flatDividingSubwalls_aux_archive c d P) (gap : c+2 ≤ d)
    (D : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) (mask : flatDividingSubwalls_aux_maskKey P .vertices D) :
    ∃ Q, flatDividingSubwalls_aux_pass r P Q ∧ flatDividingSubwalls_aux_archive (c+2) d Q ∧ (∀ i w, Q i w → P i w) ∧
      ∀ Y : Set (Fin k), flatDividingSubwalls_aux_lookupSet Q (fun i ↦ flatDividingSubwalls_aux_part (D i) Y) := by
  let bit (z : flatDividingSubwalls_aux_rowIndex r .vertices) := flatDividingSubwalls_aux_flag (z.2 ∈ D z.1)
  let num := flatDividingSubwalls_aux_before (t := .vertices) D
  let R := flatDividingSubwalls_aux_withColumn P c .vertices bit
  let Q := flatDividingSubwalls_aux_withColumn R (c+1) .vertices num
  have first : flatDividingSubwalls_aux_pass r P R := a.fill (by omega) (v := bit) mask
    (fun z ↦ flatDividingSubwalls_aux_flag.small z.1 _)
  have mid : flatDividingSubwalls_aux_archive (c+1) d R := a.append .vertices bit
  have second : flatDividingSubwalls_aux_pass r R Q := mid.rank (by omega) (mask.restrict (fun _ _ p ↦ p.1))
  have final : flatDividingSubwalls_aux_archive (c+2) d Q := mid.append .vertices num
  refine ⟨Q,first.seq second,final,fun _ _ p ↦ p.1.1,?_⟩
  intro Y t v key
  have heap (z : flatDividingSubwalls_aux_rowIndex r t) (w) (p : flatDividingSubwalls_aux_rowAt Q t z w) :=
    final.stable.heap z.1 w p.1
  have val : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt Q t) (fun z ↦ v z ∈ D z.1) :=
    flatDividingSubwalls_aux_column.read (c := c) (t := .vertices) (v := bit) Sigma.fst heap
      (fun z w p ↦ (flatDividingSubwalls_aux_slot.mono (show c+1 ≤ d by omega) z.1).trans (final.size _ _ p.1).room)
      (fun _ _ p ↦ p.1.1.2) v key
  have rank : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt Q t) (fun z ↦ flatDividingSubwalls_aux_prefixSize (D z.1) (v z).val) :=
    flatDividingSubwalls_aux_column.read (c := c+1) (t := .vertices) (v := num) Sigma.fst heap
      (fun z w p ↦ (flatDividingSubwalls_aux_slot.mono gap z.1).trans (final.size _ _ p.1).room)
      (fun _ _ p ↦ p.1.2) v key
  exact (val.and (rank.selected Y)).congr fun z ↦ (flatDividingSubwalls_aux_partIff (D z.1) Y (v z)).symm

end


section

variable {P Q R : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

theorem flatDividingSubwalls_aux_pass.weaken (a : flatDividingSubwalls_aux_pass r P Q)
    (post : ∀ i m, Q i m → R i m) : flatDividingSubwalls_aux_pass r P R := by
  obtain ⟨C,c,d,run⟩ := a
  refine ⟨C,c,d,?_⟩
  intro i n m lo b h
  obtain ⟨z,s,bz,e⟩ := run i lo b h
  exact ⟨z,s,bz,post i z e⟩

def flatDividingSubwalls_aux_tape (b : ℕ) (l : List ℕ) (w : flatDividingSubwalls_aux_mem) :=
  ∀ j v, l[j]? = some v → w (b+j) = v

-- The output occupies a consecutive interval above the permanent
-- tables. A pass may overwrite any cell in that interval.
structure flatDividingSubwalls_aux_writable (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop)
    (b : flatDividingSubwalls_aux_inp r → ℕ) (l : flatDividingSubwalls_aux_inp r → List ℕ) : Prop where
  stable : flatDividingSubwalls_aux_stable P
  low : ∀ i w, P i w → 38 < b i
  high : ∀ i w, P i w → b i + (l i).length ≤ w 38
  small : ∀ i w, P i w → ∀ v ∈ l i, v ≤ w 38
  write : ∀ i w, P i w → ∀ j v, b i ≤ j → j < b i + (l i).length → v ≤ w 38 →
    P i (update w j v)

structure flatDividingSubwalls_aux_printable (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop)
    (l : flatDividingSubwalls_aux_inp r → List ℕ) : Prop where
  len : flatDividingSubwalls_aux_key P (fun i ↦ (l i).length)
  put : ∀ (R : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) (b : flatDividingSubwalls_aux_inp r → ℕ), (∀ i w, R i w → P i w) →
    flatDividingSubwalls_aux_key R b → flatDividingSubwalls_aux_writable R b l →
      flatDividingSubwalls_aux_pass r R (fun i w ↦ R i w ∧ flatDividingSubwalls_aux_tape (b i) (l i) w)

variable {l k : flatDividingSubwalls_aux_inp r → List ℕ}

private theorem flatDividingSubwalls_aux_printable.pull (a : flatDividingSubwalls_aux_printable P l)
    (sub : ∀ i w, Q i w → P i w) : flatDividingSubwalls_aux_printable Q l :=
  ⟨a.len.pull id sub,fun S b e ↦ a.put S b (fun i w p ↦ sub _ _ (e i w p))⟩

private theorem flatDividingSubwalls_aux_printable.empty : flatDividingSubwalls_aux_printable P (fun _ ↦ []) := by
  refine ⟨flatDividingSubwalls_aux_key.const 0,?_⟩
  intro R b _ _ ok
  apply ok.stable.reset.weaken
  exact fun _ _ p ↦ ⟨p.1,by simp [flatDividingSubwalls_aux_tape]⟩

private theorem flatDividingSubwalls_aux_printable.single {x : flatDividingSubwalls_aux_inp r → ℕ} (key : flatDividingSubwalls_aux_key P x) :
    flatDividingSubwalls_aux_printable P (fun i ↦ [x i]) := by
  refine ⟨flatDividingSubwalls_aux_key.const 1,?_⟩
  intro R b sub kb ok
  obtain ⟨f,fast,put⟩ := kb.write (key.pull id sub)
  apply flatDividingSubwalls_aux_pass.fixed ((flatDividingSubwalls_aux_fast.minus 20 2 2).comp fast)
  intro i w p
  have lo := ok.low i w p
  have hi : b i + 1 ≤ w 38 := ok.high i w p
  have le := ok.small i w p (x i) (by simp)
  have m : R i (update w 20 0) := ok.stable.keep i w _ p (fun j _ e ↦
    Function.update_of_ne (by omega) _ _)
  simp only [tsub_self]
  rw [put i _ m ((ok.stable.heap i _ m).stack (by simp)) (by omega) (by omega)
    (by omega) (by omega) (by simp; omega)]
  constructor
  · have m' : R i (update (update w 20 0) 19 0) := ok.stable.keep i _ _ m (fun _ _ e ↦
      Function.update_of_ne (by omega) _ _)
    exact ok.write i _ m' _ _ le_rfl (by simp) (by simpa)
  intro j v hj
  cases j with
  | zero => simpa using hj
  | succ j => simp at hj

private theorem flatDividingSubwalls_aux_printable.append (a : flatDividingSubwalls_aux_printable P l) (g : flatDividingSubwalls_aux_printable P k) :
    flatDividingSubwalls_aux_printable P (fun i ↦ l i ++ k i) := by
  refine ⟨(a.len.add g.len).congr (fun i ↦ List.length_append.symm),?_⟩
  intro R b sub kb ok
  have hi (i w) (p : R i w) : b i + (l i).length + (k i).length ≤ w 38 := by
    simpa only [List.length_append,add_assoc] using ok.high i w p
  have left : flatDividingSubwalls_aux_writable R b l := by
    refine ⟨ok.stable,ok.low,fun i w p ↦ by have := hi i w p; omega,
      fun i w p v h ↦ ok.small i w p v (List.mem_append_left _ h),?_⟩
    intro i w p j v le lt hv
    exact ok.write i w p j v le (by rw [List.length_append]; omega) hv
  let S (i : flatDividingSubwalls_aux_inp r) w := R i w ∧ flatDividingSubwalls_aux_tape (b i) (l i) w
  let c i := b i + (l i).length
  have right : flatDividingSubwalls_aux_writable S c k := by
    refine ⟨ok.stable.extra ?_,fun i w p ↦ (ok.low i w p.1).trans_le (Nat.le_add_right _ _),
      fun i w p ↦ hi i w p.1,
      fun i w p v h ↦ ok.small i w p.1 v (List.mem_append_right _ h),?_⟩
    · intro i w z p h eq j v hj
      have := ok.low i w p
      rw [eq _ (by omega) (by omega)]
      exact h j v hj
    intro i w p j v le lt hv
    unfold c at le lt
    refine ⟨ok.write i w p.1 j v (by omega) (by rw [List.length_append]; omega) hv,?_⟩
    intro m x hm
    have len := List.getElem?_eq_some_iff.mp hm
    rw [Function.update_of_ne (show b i+m ≠ j by obtain ⟨_,_⟩ := len; omega)]
    exact p.2 m x hm
  have ks : flatDividingSubwalls_aux_key S c := (kb.add (a.len.pull id sub)).pull id fun _ _ p ↦ p.1
  apply (a.put R b sub kb left).seq
  apply (g.put S c (fun i w p ↦ sub _ _ p.1) ks right).weaken
  intro i w p
  refine ⟨p.1.1,?_⟩
  intro j v hj
  by_cases lt : j < (l i).length
  · rw [List.getElem?_append_left lt] at hj
    exact p.1.2 j v hj
  rw [List.getElem?_append_right (by omega)] at hj
  rw [show b i+j = c i+(j-(l i).length) by unfold c; omega]
  exact p.2 _ v hj

theorem flatDividingSubwalls_aux_printable.cons {x : flatDividingSubwalls_aux_inp r → ℕ} (a : flatDividingSubwalls_aux_key P x)
    (g : flatDividingSubwalls_aux_printable P l) : flatDividingSubwalls_aux_printable P (fun i ↦ x i :: l i) :=
  (flatDividingSubwalls_aux_printable.single a).append g

end

section

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {t : flatDividingSubwalls_aux_port}
    {l : flatDividingSubwalls_aux_inp r → List ℕ}

-- One pass for each position within a row. Skipped input rows write
-- only to the scratch cell. All resulting offsets refer to the same
-- list, including when two scans specify the same cell.
private theorem flatDividingSubwalls_aux_printable.scatter {J : Type} [Fintype J]
    (len : flatDividingSubwalls_aux_key P (fun i ↦ (l i).length))
    {live : flatDividingSubwalls_aux_rowIndex r t → Prop} (active : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P t) live)
    {a v : J → flatDividingSubwalls_aux_rowIndex r t → ℕ}
    (addr : ∀ j, flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P t) (a j))
    (word : ∀ j, flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P t) (v j))
    (valid : ∀ j z, live z → (l z.1)[a j z]? = some (v j z))
    (cover : ∀ i k, k < (l i).length → ∃ j u, live ⟨i,u⟩ ∧ a j ⟨i,u⟩ = k) :
    flatDividingSubwalls_aux_printable P l := by
  refine ⟨len,?_⟩
  intro R b sub kb ok
  let wrote (i : flatDividingSubwalls_aux_inp r) (w : flatDividingSubwalls_aux_mem) (j : J) (n : ℕ) :=
    ∀ u : Fin (t.len i), u.val < n → live ⟨i,u⟩ → w (b i+a j ⟨i,u⟩) = v j ⟨i,u⟩
  let done (L : Finset J) (i : flatDividingSubwalls_aux_inp r) (w : flatDividingSubwalls_aux_mem) :=
    R i w ∧ ∀ j ∈ L, wrote i w j (t.len i)
  have build (L : Finset J) : flatDividingSubwalls_aux_pass r R (done L) := by
    induction L using Finset.induction_on with
    | empty =>
      exact flatDividingSubwalls_aux_pass.fixed flatDividingSubwalls_aux_fast.idle fun _ _ h ↦ ⟨h,by simp⟩
    | @insert j L _ ih =>
      let I i k w := done L i w ∧ wrote i w j k
      let dst (z : flatDividingSubwalls_aux_rowIndex r t) := if live z then b z.1+a j z else 3
      let src (z : flatDividingSubwalls_aux_rowIndex r t) := if live z then v j z else 0
      have proj (z w) (p : flatDividingSubwalls_aux_scanAt I t z w) : flatDividingSubwalls_aux_rowAt P t z w :=
        ⟨sub _ _ p.1.1.1,p.2⟩
      have dest : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt I t) dst :=
        (active.pull id proj).choose
          ((kb.pull Sigma.fst (fun _ _ p ↦ p.1.1.1)).add ((addr j).pull id proj))
          (flatDividingSubwalls_aux_key.const 3)
      have value : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_scanAt I t) src :=
        (active.choose (word j) (flatDividingSubwalls_aux_key.const 0)).pull id proj
      have bounds (z w) (p : flatDividingSubwalls_aux_scanAt I t z w) :
          (dst z = 3 ∨ 38 < dst z) ∧ dst z < w 38 ∧ src z ≤ w 38 := by
        have e := p.1.1.1
        have low := ok.low _ _ e
        have high := ok.high _ _ e
        by_cases h : live z
        · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp (valid j z h)
          simp only [dst,src,ite_eq_left h]
          exact ⟨.inr (by omega),by omega,ok.small _ _ e _ (List.mem_of_getElem? (valid j z h))⟩
        simp only [dst,src,ite_eq_right h]
        exact ⟨.inl trivial,by omega,Nat.zero_le _⟩
      apply ih.seq
      apply flatDividingSubwalls_aux_pass.scan t I dst src dest value
      · rintro i w ⟨p,h⟩
        refine ⟨⟨ok.stable.keep _ _ _ p ?_,?_⟩,fun u hu ↦ by omega⟩
        · intro m _ e
          simp [show m ≠ 20 by omega,show m ≠ 21 by omega]
        intro k hk u hu live'
        have := ok.low _ _ p
        rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
        exact h k hk u hu live'
      · exact fun _ _ _ p ↦ ok.stable.heap _ _ p.1.1
      · intro z w p
        obtain ⟨lo,hi,le⟩ := bounds z w p
        exact ⟨by omega,by omega,by omega,by omega,by omega,hi,le⟩
      · intro z w p
        have h := p.1.1.1
        have low := ok.low _ _ h
        have write : R z.1 (update w (dst z) (src z)) := by
          by_cases q : live z
          · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp (valid j z q)
            exact ok.write _ _ h _ _ (by simp [dst,q]) (by simp [dst,q,lt]) (bounds z w p).2.2
          apply ok.stable.keep _ _ _ h
          intro m ne _
          simp [dst,q,ne]
        have prev (k : J) (u : Fin (t.len z.1)) (q : live ⟨z.1,u⟩)
            (old : w (b z.1+a k ⟨z.1,u⟩) = v k ⟨z.1,u⟩) :
            flatDividingSubwalls_aux_tick w (dst z) (src z) z.2.val (b z.1+a k ⟨z.1,u⟩) = v k ⟨z.1,u⟩ := by
          rw [flatDividingSubwalls_aux_tick,Function.update_of_ne (by omega)]
          by_cases eq : b z.1+a k ⟨z.1,u⟩ = dst z
          · rw [eq,Function.update_self]
            by_cases live' : live z
            · simp only [dst,ite_eq_left live'] at eq
              have e := Nat.add_left_cancel eq
              simp only [src,ite_eq_left live']
              apply Option.some.inj
              rw [← valid j z live',← valid k _ q,e]
            simp only [dst,ite_eq_right live'] at eq
            omega
          rw [Function.update_of_ne eq,Function.update_of_ne (by omega),old]
        refine ⟨⟨ok.stable.keep _ _ _ write ?_,fun k hk u hu q ↦ prev k u q (p.1.1.2 k hk u hu q)⟩,?_⟩
        · intro m _ e
          simp [flatDividingSubwalls_aux_tick,Function.update_apply,show m ≠ 19 by omega,show m ≠ 21 by omega]
        intro u hu q
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with lt|eq
        · exact prev j u q (p.1.2 u lt q)
        rw [Fin.ext eq] at q ⊢
        rw [flatDividingSubwalls_aux_tick,Function.update_of_ne (by omega)]
        change update (update w 19 0) (dst z) (src z) (b z.1+a j z) = v j z
        simp only [dst,src,ite_eq_left (show live z from q),Function.update_self]
      intro i w p
      refine ⟨p.1.1,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|mem
      · exact p.2
      exact p.1.2 k mem
  apply (build Finset.univ).weaken
  intro i w p
  refine ⟨p.1,?_⟩
  intro k x e
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
  obtain ⟨j,u,q,rfl⟩ := cover i k lt
  rw [p.2 j (Finset.mem_univ _) u u.isLt q]
  exact Option.some.inj ((valid j _ q).symm.trans e)

end

section

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {t : flatDividingSubwalls_aux_port}

theorem flatDividingSubwalls_aux_printable.rows {n : flatDividingSubwalls_aux_inp r → ℕ} {d : ℕ} (pos : 0 < d)
    (a : ∀ i, Fin (n i) → List ℕ) (width : ∀ i u, (a i u).length = d)
    (len : flatDividingSubwalls_aux_key P n) {live : flatDividingSubwalls_aux_rowIndex r t → Prop} (active : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P t) live)
    {idx : flatDividingSubwalls_aux_rowIndex r t → ℕ} (rank : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P t) idx)
    (val : Fin d → flatDividingSubwalls_aux_rowIndex r t → ℕ)
    (data : ∀ j, flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P t) (val j))
    (valid : ∀ z, live z → ∃ u : Fin (n z.1), idx z = u.val ∧
      ∀ j : Fin d, (a z.1 u)[j.val]? = some (val j z))
    (cover : ∀ i (u : Fin (n i)), ∃ k, live ⟨i,k⟩ ∧ idx ⟨i,k⟩ = u.val) :
    flatDividingSubwalls_aux_printable P (fun i ↦ (List.ofFn (a i)).flatten) := by
  let off (j : Fin d) (z : flatDividingSubwalls_aux_rowIndex r t) := d * idx z + j.val
  have addr (j : Fin d) : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P t) (off j) :=
    ((flatDividingSubwalls_aux_key.const d).mul rank).add (flatDividingSubwalls_aux_key.const j.val)
  refine flatDividingSubwalls_aux_printable.scatter (a := off) (v := val) (((flatDividingSubwalls_aux_key.const d).mul len).congr
    (fun i ↦ (ruralDivisions_aux_rowLength (a i) (width i)).symm)) active addr data ?_ ?_
  · intro j z e
    obtain ⟨u,eq,h⟩ := valid z e
    unfold off
    rw [eq,ruralDivisions_aux_rowEntry (a z.1) (width z.1) u j.isLt,h]
  intro i k lt
  rw [ruralDivisions_aux_rowLength (a i) (width i),Nat.mul_comm] at lt
  let u : Fin (n i) := ⟨k/d,(Nat.div_lt_iff_lt_mul pos).mpr lt⟩
  obtain ⟨m,h,eq⟩ := cover i u
  refine ⟨⟨k%d,Nat.mod_lt _ pos⟩,m,h,?_⟩
  unfold off
  rw [eq,Nat.add_comm]
  exact Nat.mod_add_div k d

end

section

open Set

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {t : flatDividingSubwalls_aux_port}

def flatDividingSubwalls_aux_render (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) (y : flatDividingSubwalls_aux_inp r → Value) :=
  ∃ l, (∀ i, GraphRAM.Layout (y i) (l i)) ∧ flatDividingSubwalls_aux_printable P l

private theorem flatDividingSubwalls_aux_render.set (s : flatDividingSubwalls_aux_stable P)
    {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin (t.len i))} (mask : flatDividingSubwalls_aux_maskKey P t X)
    (num : flatDividingSubwalls_aux_key P (fun i ↦ (X i).ncard))
    (rank : flatDividingSubwalls_aux_key (flatDividingSubwalls_aux_rowAt P t) (flatDividingSubwalls_aux_before X)) :
    flatDividingSubwalls_aux_render P (fun i ↦ setCode (X i)) := by
  let L i := flatDividingSubwalls_aux_sorted (X i)
  let a (i) (u : Fin (L i).length) := [2,((L i).get u).val]
  let val (j : Fin 2) (z : flatDividingSubwalls_aux_rowIndex r t) := if j.val = 0 then 2 else z.2.val
  have len : flatDividingSubwalls_aux_key P (fun i ↦ (L i).length) := num.congr (fun i ↦ (flatDividingSubwalls_aux_length _).symm)
  have active : flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P t) (fun z ↦ z.2 ∈ X z.1) := mask
  refine ⟨fun i ↦ 4 :: (L i).length :: (List.ofFn (a i)).flatten,fun i ↦
    GraphRAM.Layout.vec (a := a i) (fun j ↦ .idx _),
    flatDividingSubwalls_aux_printable.cons (flatDividingSubwalls_aux_key.const 4) (flatDividingSubwalls_aux_printable.cons len ?_)⟩
  apply flatDividingSubwalls_aux_printable.rows (by decide : 0 < 2) a (fun _ _ ↦ rfl) len active rank val
  · intro j
    by_cases eq : j.val = 0
    · exact (flatDividingSubwalls_aux_key.const 2).congr (fun z ↦ by simp only [val,ite_eq_left eq])
    exact (s.row t).congr (fun z ↦ by simp only [val,ite_eq_right eq])
  · rintro ⟨i,k⟩ live
    have mem : k ∈ L i := by simpa [L,flatDividingSubwalls_aux_sorted] using live
    obtain ⟨u,rfl⟩ := List.mem_iff_get.mp mem
    refine ⟨u,flatDividingSubwalls_aux_sortedPosition (X i) u,?_⟩
    intro j
    fin_cases j <;> rfl
  intro i u
  refine ⟨(L i).get u,?_,flatDividingSubwalls_aux_sortedPosition (X i) u⟩
  have h := List.get_mem (L i) u
  change (L i).get u ∈ X i
  simpa [L,flatDividingSubwalls_aux_sorted] using h

end

section

variable {P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {c d : ℕ}

theorem flatDividingSubwalls_aux_archive.condition (a : flatDividingSubwalls_aux_archive c d P) (F : flatDividingSubwalls_aux_inp r → Prop) :
    flatDividingSubwalls_aux_archive c d (fun i w ↦ P i w ∧ F i) :=
  ⟨fun _ _ p ↦ a.base _ _ p.1,fun _ _ p ↦ a.size _ _ p.1,
    fun _ _ _ p lim keep ↦ ⟨a.retain _ _ _ p.1 lim keep,p.2⟩⟩

private theorem flatDividingSubwalls_aux_limits.shrink {e : ℕ} {i : flatDividingSubwalls_aux_inp r} {w}
    (sz : flatDividingSubwalls_aux_limits e i w) (le : d ≤ e) : flatDividingSubwalls_aux_limits d i w :=
  ⟨(flatDividingSubwalls_aux_slot.mono le _).trans sz.room,sz.spare,sz.bound⟩

-- Move the stack boundary out by a fixed number of slots. The cells
-- made available by this operation were zero above the former stack.
theorem flatDividingSubwalls_aux_archive.grow (a : flatDividingSubwalls_aux_archive c d P) (e : ℕ) :
    ∃ Q, flatDividingSubwalls_aux_pass r P Q ∧ flatDividingSubwalls_aux_archive c (d+e) Q ∧ ∀ i w, Q i w → P i w := by
  let Q (i : flatDividingSubwalls_aux_inp r) w := P i w ∧ flatDividingSubwalls_aux_limits (d+e) i w
  refine ⟨Q,?_,⟨fun i w p ↦ a.base i w p.1,fun _ _ p ↦ p.2,
    fun _ _ _ p s keep ↦ ⟨a.retain _ _ _ p.1 (s.shrink (by omega)) keep,s⟩⟩,fun _ _ p ↦ p.1⟩
  apply flatDividingSubwalls_aux_pass.fixed (((flatDividingSubwalls_aux_fast.literal 19 e (by decide)).comp
    (flatDividingSubwalls_aux_fast.times 19 19 15)).comp (flatDividingSubwalls_aux_fast.plus 38 38 19))
  intro i w p
  let k := e * flatDividingSubwalls_aux_origin i
  let z := update (update w 19 k) 38 (w 38+k)
  have old := a.size i w p
  have big := old.big
  have top : z 38 = w 38+k := Function.update_self ..
  have sz : flatDividingSubwalls_aux_limits (d+e) i z := by
    refine ⟨?_,?_,?_⟩
    · rw [top,flatDividingSubwalls_aux_slot,show d+e+1 = d+1+e by omega,add_mul]
      exact Nat.add_le_add_right old.room k
    · intro j lt
      rw [top] at lt
      simp [z,show j ≠ 38 by omega,show j ≠ 19 by omega,old.spare j (by omega)]
    intro j ne rng
    by_cases same : j = 38
    · rw [same]
    rw [top]
    have keep : z j = w j := by simp [z,same,show j ≠ 19 by omega]
    rw [keep]
    exact (old.bound j ne rng).trans (Nat.le_add_right _ _)
  have h : Q i z := by
    refine ⟨a.retain _ _ _ p (sz.shrink (by omega)) ?_,sz⟩
    intro j hj
    unfold flatDividingSubwalls_aux_permanent at hj
    simp [z,show j ≠ 19 by omega,show j ≠ 38 by omega]
  simpa [z,k,(a.base _ _ p).unit,(a.base _ _ p).base] using h

theorem flatDividingSubwalls_aux_archive.remember (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d)
    (v : flatDividingSubwalls_aux_inp r → ℕ) (bound : ∀ i, v i ≤ flatDividingSubwalls_aux_origin i)
    (obtainV : flatDividingSubwalls_aux_pass r P (fun i w ↦ P i w ∧ w 3 = v i)) :
    ∃ Q, flatDividingSubwalls_aux_pass r P Q ∧ flatDividingSubwalls_aux_archive (c+1) d Q ∧ (∀ i w, Q i w → P i w) ∧
      flatDividingSubwalls_aux_key Q v := by
  let Q (i : flatDividingSubwalls_aux_inp r) (w : flatDividingSubwalls_aux_mem) := P i w ∧ w (flatDividingSubwalls_aux_slot c i) = v i
  have addr (i w) (p : P i w) : flatDividingSubwalls_aux_slot c i < w 38 :=
    (Nat.lt_add_of_pos_right (show 0 < flatDividingSubwalls_aux_origin i by unfold flatDividingSubwalls_aux_origin; omega)).trans_le
      (by rw [← flatDividingSubwalls_aux_slot.next]; exact (flatDividingSubwalls_aux_slot.mono gap i).trans (a.size _ _ p).room)
  refine ⟨Q,?_,?_,fun _ _ p ↦ p.1,?_⟩
  · apply obtainV.seq
    apply flatDividingSubwalls_aux_pass.fixed (((flatDividingSubwalls_aux_fast.literal 19 (c+1) (by decide)).comp
      (flatDividingSubwalls_aux_fast.times 19 19 15)).comp (flatDividingSubwalls_aux_fast.store 19 3))
    rintro i w ⟨p,eq⟩
    have h := a.base i w p
    have lo := flatDividingSubwalls_aux_slot.big c i
    have high := addr i w p
    have small : v i ≤ w 38 := (bound i).trans (a.stable.heap _ _ p).gap
    have pre : P i (update w 19 (flatDividingSubwalls_aux_slot c i)) :=
      a.stable.keep i w _ p (fun _ _ rng ↦ Function.update_of_ne (by omega) _ _)
    have g : Q i (update (update w 19 (flatDividingSubwalls_aux_slot c i)) (flatDividingSubwalls_aux_slot c i) (v i)) := by
      refine ⟨a.retain _ _ _ pre ((a.size _ _ pre).set (by omega) (by simpa) (by simpa)) ?_,
        Function.update_self ..⟩
      intro j hj
      unfold flatDividingSubwalls_aux_permanent at hj
      exact Function.update_of_ne (by omega) _ _
    simpa [flatDividingSubwalls_aux_slot,eq,h.unit,h.base] using g
  · refine ⟨fun _ _ p ↦ a.base _ _ p.1,fun _ _ p ↦ a.size _ _ p.1,?_⟩
    intro i w z p lim keep
    refine ⟨a.reserve.retain _ _ _ p.1 lim keep,?_⟩
    rw [keep _ (.inr ⟨flatDividingSubwalls_aux_slot.big c i,by rw [flatDividingSubwalls_aux_slot.next]; unfold flatDividingSubwalls_aux_origin; omega⟩)]
    exact p.2
  apply (flatDividingSubwalls_aux_key.slot c id (fun i w p ↦ a.stable.heap i w p.1)).peek
  intro i w p
  have := flatDividingSubwalls_aux_slot.big c i
  exact ⟨addr _ _ p.1,by dsimp; omega,by dsimp; omega,by dsimp; omega,p.2⟩

private theorem flatDividingSubwalls_aux_archive.measure (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d) {t : flatDividingSubwalls_aux_port}
    {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin (t.len i))} (mask : flatDividingSubwalls_aux_maskKey P t X) :
    ∃ Q, flatDividingSubwalls_aux_pass r P Q ∧ flatDividingSubwalls_aux_archive (c+1) d Q ∧ (∀ i w, Q i w → P i w) ∧
      flatDividingSubwalls_aux_key Q (fun i ↦ (X i).ncard) := by
  refine a.remember gap _ ?_ (flatDividingSubwalls_aux_pass.card a.stable mask)
  intro i
  rw [← flatDividingSubwalls_aux_prefixSize.last]
  have bound := t.shorter i
  unfold flatDividingSubwalls_aux_origin
  exact (flatDividingSubwalls_aux_prefixSize.le _ _).trans (by omega)

end

section

variable {P Q : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop} {x y : flatDividingSubwalls_aux_inp r → Value}

private theorem flatDividingSubwalls_aux_render.pull (a : flatDividingSubwalls_aux_render P x) (sub : ∀ i w, Q i w → P i w) :
    flatDividingSubwalls_aux_render Q x := by
  obtain ⟨l,h,e⟩ := a
  exact ⟨l,h,e.pull sub⟩

private theorem flatDividingSubwalls_aux_render.pair (a : flatDividingSubwalls_aux_render P x) (b : flatDividingSubwalls_aux_render P y) :
    flatDividingSubwalls_aux_render P (fun i ↦ .pair (x i) (y i)) := by
  obtain ⟨l,h,e⟩ := a
  obtain ⟨k,g,f⟩ := b
  exact ⟨_,fun i ↦ .pair (h i) (g i),flatDividingSubwalls_aux_printable.cons (flatDividingSubwalls_aux_key.const 3) (e.append f)⟩

private theorem flatDividingSubwalls_aux_render.vec {f : flatDividingSubwalls_aux_inp r → Fin n → Value}
    (ready : ∀ j, flatDividingSubwalls_aux_render P (fun i ↦ f i j)) :
    flatDividingSubwalls_aux_render P (fun i ↦ .vec n (f i)) := by
  choose l layout put using ready
  have combine (n : ℕ) (l : Fin n → flatDividingSubwalls_aux_inp r → List ℕ) (h : ∀ j, flatDividingSubwalls_aux_printable P (l j)) :
      flatDividingSubwalls_aux_printable P (fun i ↦ (List.ofFn (fun j ↦ l j i)).flatten) := by
    induction n with
    | zero => simpa using (flatDividingSubwalls_aux_printable.empty (P := P))
    | succ n ih =>
      simp only [List.ofFn_succ,List.flatten_cons]
      exact (h 0).append (ih (fun j ↦ l j.succ) (fun j ↦ h j.succ))
  exact ⟨_,fun i ↦ GraphRAM.Layout.vec (a := fun j ↦ l j i) (fun j ↦ layout j i),
    flatDividingSubwalls_aux_printable.cons (flatDividingSubwalls_aux_key.const 4) (flatDividingSubwalls_aux_printable.cons (flatDividingSubwalls_aux_key.const n) (combine n l put))⟩

-- Extra columns used by one component of the answer are kept while
-- constructing later components. Only fixed arities are unrolled.
def flatDividingSubwalls_aux_format (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) (x : flatDividingSubwalls_aux_inp r → Value) :=
  ∀ {c d : ℕ} {Q : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}, flatDividingSubwalls_aux_archive c d Q → (∀ i w, Q i w → P i w) →
    ∃ b e R, flatDividingSubwalls_aux_pass r Q R ∧ flatDividingSubwalls_aux_archive b e R ∧ (∀ i w, R i w → Q i w) ∧ flatDividingSubwalls_aux_render R x

theorem flatDividingSubwalls_aux_render.format (a : flatDividingSubwalls_aux_render P x) : flatDividingSubwalls_aux_format P x := by
  intro c d Q h sub
  exact ⟨c,d,Q,flatDividingSubwalls_aux_pass.fixed flatDividingSubwalls_aux_fast.idle (fun _ _ p ↦ p),h,fun _ _ p ↦ p,a.pull sub⟩

theorem flatDividingSubwalls_aux_format.bit (k : Bool) : flatDividingSubwalls_aux_format P (fun _ ↦ .bit k) :=
  flatDividingSubwalls_aux_render.format ⟨fun _ ↦ [k.toNat],fun _ ↦ .bit k,flatDividingSubwalls_aux_printable.single (flatDividingSubwalls_aux_key.const _)⟩

theorem flatDividingSubwalls_aux_format.pair (a : flatDividingSubwalls_aux_format P x) (b : flatDividingSubwalls_aux_format P y) :
    flatDividingSubwalls_aux_format P (fun i ↦ .pair (x i) (y i)) := by
  intro c d Q h sub
  obtain ⟨_,_,R,pass,g,keep,out⟩ := a h sub
  obtain ⟨u,v,S,step,f,prior,out'⟩ := b g (fun _ _ p ↦ sub _ _ (keep _ _ p))
  exact ⟨u,v,S,pass.seq step,f,fun _ _ p ↦ keep _ _ (prior _ _ p),(out.pull prior).pair out'⟩

theorem flatDividingSubwalls_aux_format.vec {f : flatDividingSubwalls_aux_inp r → Fin n → Value}
    (ready : ∀ j, flatDividingSubwalls_aux_format P (fun i ↦ f i j)) : flatDividingSubwalls_aux_format P (fun i ↦ .vec n (f i)) := by
  intro c d Q h sub
  have build (L : Finset (Fin n)) : ∃ b e R, flatDividingSubwalls_aux_pass r Q R ∧ flatDividingSubwalls_aux_archive b e R ∧
      (∀ i w, R i w → Q i w) ∧ ∀ j ∈ L, flatDividingSubwalls_aux_render R (fun i ↦ f i j) := by
    induction L using Finset.induction_on with
    | empty =>
      exact ⟨c,d,Q,flatDividingSubwalls_aux_pass.fixed flatDividingSubwalls_aux_fast.idle (fun _ _ p ↦ p),h,fun _ _ p ↦ p,by simp⟩
    | @insert j L _ ih =>
      obtain ⟨_,_,R,pass,g,keep,out⟩ := ih
      obtain ⟨u,v,S,step,a,prior,out'⟩ := ready j g (fun _ _ p ↦ sub _ _ (keep _ _ p))
      refine ⟨u,v,S,pass.seq step,a,fun _ _ p ↦ keep _ _ (prior _ _ p),?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|old
      · exact out'
      exact (out k old).pull prior
  obtain ⟨b,e,R,pass,g,keep,out⟩ := build Finset.univ
  exact ⟨b,e,R,pass,g,keep,flatDividingSubwalls_aux_render.vec fun j ↦ out j (Finset.mem_univ _)⟩

theorem flatDividingSubwalls_aux_format.set {t : flatDividingSubwalls_aux_port} {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin (t.len i))}
    (mask : flatDividingSubwalls_aux_maskKey P t X) : flatDividingSubwalls_aux_format P (fun i ↦ setCode (X i)) := by
  intro c d Q h sub
  obtain ⟨R,run,g,old⟩ := h.grow (c+2)
  obtain ⟨S,step,a,keep,count⟩ := g.measure (by omega) (mask.restrict (fun _ _ p ↦ sub _ _ (old _ _ p)))
  have here : ∀ i w, S i w → Q i w := fun _ _ p ↦ old _ _ (keep _ _ p)
  have flag := mask.restrict (fun i w p ↦ sub i w (here i w p))
  let T := flatDividingSubwalls_aux_withColumn S (c+1) t (flatDividingSubwalls_aux_before X)
  have b : flatDividingSubwalls_aux_archive (c+2) (d+(c+2)) T := a.append t _
  refine ⟨_,_,T,(run.seq step).seq (a.rank (by omega) flag),b,
    fun _ _ p ↦ here _ _ p.1,flatDividingSubwalls_aux_render.set b.stable (flag.restrict (fun _ _ p ↦ p.1))
      (count.pull id (fun _ _ p ↦ p.1)) ?_⟩
  exact flatDividingSubwalls_aux_column.read (c := c+1) (t := t) (v := flatDividingSubwalls_aux_before X) (Q := flatDividingSubwalls_aux_rowAt T t) Sigma.fst
    (fun _ _ p ↦ b.stable.heap _ _ p.1)
    (fun z _ p ↦ (flatDividingSubwalls_aux_slot.mono (show c+2 ≤ d+(c+2) by omega) z.1).trans (b.size _ _ p.1).room)
    (fun _ _ p ↦ p.1.2) Sigma.snd (b.stable.row t)

end

section

variable {c d : ℕ} {P Q : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}
    {X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}

def flatDividingSubwalls_aux_endsMarked (P : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop)
    (X : ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)) :=
  flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .edges) (fun z ↦ z.1.G.tail z.2 ∈ X z.1) ∧
  flatDividingSubwalls_aux_pred (flatDividingSubwalls_aux_rowAt P .edges) (fun z ↦ z.1.G.head z.2 ∈ X z.1)

private theorem flatDividingSubwalls_aux_endsMarked.pull (a : flatDividingSubwalls_aux_endsMarked P X) (sub : ∀ i w, Q i w → P i w) :
    flatDividingSubwalls_aux_endsMarked Q X :=
  ⟨a.1.pull id (fun _ _ p ↦ ⟨sub _ _ p.1,p.2⟩),a.2.pull id (fun _ _ p ↦ ⟨sub _ _ p.1,p.2⟩)⟩

theorem flatDividingSubwalls_aux_archive.mark (a : flatDividingSubwalls_aux_archive c d P) (gap : c < d)
    (mask : flatDividingSubwalls_aux_maskKey P .vertices X) :
    ∃ R, flatDividingSubwalls_aux_pass r P R ∧ flatDividingSubwalls_aux_archive (c+1) d R ∧ (∀ i w, R i w → P i w) ∧
      flatDividingSubwalls_aux_lookupSet R X := by
  let bit (z : flatDividingSubwalls_aux_rowIndex r .vertices) := flatDividingSubwalls_aux_flag (z.2 ∈ X z.1)
  let R := flatDividingSubwalls_aux_withColumn P c .vertices bit
  have ar : flatDividingSubwalls_aux_archive (c+1) d R := a.append .vertices bit
  refine ⟨R,a.fill gap (v := bit) mask (fun z ↦ flatDividingSubwalls_aux_flag.small z.1 _),ar,fun _ _ p ↦ p.1,?_⟩
  intro t v key
  exact flatDividingSubwalls_aux_column.read (c := c) (t := .vertices) (v := bit) (Q := flatDividingSubwalls_aux_rowAt R t) Sigma.fst
    (fun _ _ p ↦ ar.stable.heap _ _ p.1)
    (fun z _ p ↦ (flatDividingSubwalls_aux_slot.mono gap z.1).trans (ar.size _ _ p.1).room)
    (fun _ _ p ↦ p.1.2) v key

-- Materialize a finite family of vertex labels. Both endpoints of
-- an edge can be read with a constant number of indirect accesses.
theorem flatDividingSubwalls_aux_archive.markEnds (a : flatDividingSubwalls_aux_archive c d P) {J : Type}
    {Y : J → ∀ i : flatDividingSubwalls_aux_inp r, Set (Fin i.u)}
    (mask : ∀ j, flatDividingSubwalls_aux_maskKey P .vertices (Y j)) (L : Finset J) (room : c+L.card ≤ d) :
    ∃ R, flatDividingSubwalls_aux_pass r P R ∧ flatDividingSubwalls_aux_archive (c+L.card) d R ∧ (∀ i w, R i w → P i w) ∧
      ∀ j ∈ L, flatDividingSubwalls_aux_endsMarked R (Y j) := by
  induction L using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,add_zero]
    exact ⟨P,flatDividingSubwalls_aux_pass.fixed flatDividingSubwalls_aux_fast.idle (fun _ _ p ↦ p),a,fun _ _ p ↦ p,by simp⟩
  | @insert j L fresh ih =>
    rw [Finset.card_insert_of_notMem fresh,← add_assoc] at room ⊢
    obtain ⟨R,run,g,sub,seen⟩ := ih (by omega)
    obtain ⟨T,step,h,keep,test⟩ := g.mark room ((mask j).restrict sub)
    refine ⟨T,run.seq step,h,fun _ _ p ↦ sub _ _ (keep _ _ p),?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|old
    · exact ⟨test .edges (fun z ↦ z.1.G.tail z.2) h.stable.tail,
        test .edges (fun z ↦ z.1.G.head z.2) h.stable.head⟩
    exact (seen k old).pull keep

end
end GroupOptimization.DeltaModularIP.Disk
end
