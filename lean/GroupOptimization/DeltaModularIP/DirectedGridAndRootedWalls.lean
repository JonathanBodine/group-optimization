import GroupOptimization.DeltaModularIP.DirectedGridTheorem
import GroupOptimization.DeltaModularIP.Shared.Packing.MarkedTypes
import GroupOptimization.GroupConstrainedIP.Lemmas.Location.Project

/-!
# Directed grids and rooted walls (Section 13.1)
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open GainGraphs SignedCycles
open scoped Classical

section DirectedGrid

open Elementary
open private denseIntersectionsGiveAWall_aux_bound.value
  from GroupOptimization.DeltaModularIP.DirectedGridTheorem
open private Parts owner owner_mem lift_wall survives_lift from GroupOptimization.EP.QuotientWallBridge
open private strong_image from GroupOptimization.Wall.Quotient

/-- Keep the numerical witnesses of the dense intersections lemma and the
bramble dichotomy (Lemmas H.8 and H.9). -/
private theorem directedGridForIntersectingBrambles_aux_core (q : ℕ) (hq : 2 ≤ q) :
    RootedWall.Unrooted.{0} q (tow 500 (max 128 q)) := by
  intro V _ _ D F hf large
  obtain ⟨z,ξ,hz,hξ,bound,contacts⟩ := denseIntersectionsGiveAWall.{0} q hq
  obtain ⟨T,ht,alt⟩ := brambleDichotomy.{0} q z ξ hq hz hξ
  have hit : BrambleWall.SimpleHittingNumberGe F T := fun X hx ↦ (ht bound).trans (large X hx)
  rcases alt V D F hf hit with w | ⟨A,p,r,Q,P,wl,anchor,hp,minimal,common⟩
  · exact w
  exact contacts V D A p r Q P wl anchor hp minimal common

variable {r : ℕ} {V E : Type} {Γ : GainMultidigraph V E Unit}

private def directedGridForIntersectingBrambles_aux_nail (x : WallEnd r) : LinkageWall.WallVert r :=
  if x.2.2 then LinkageWall.outNail (x.1,x.2.1) else LinkageWall.inNail (x.1,x.2.1)

local notation "nail" => directedGridForIntersectingBrambles_aux_nail

private theorem directedGridForIntersectingBrambles_aux_row (x : WallEnd r) :
    (nail x).1.1 = x.1 := by unfold directedGridForIntersectingBrambles_aux_nail; split <;> rfl

private theorem directedGridForIntersectingBrambles_aux_eq (x y : WallEnd r) :
    nail x = nail y ↔ x.1 = y.1 ∧ x.2.1 = y.2.1 ∧
      (x.2.2 = y.2.2 ∨ x.1.val = 0 ∨ x.1.val + 1 = r) := by
  obtain ⟨i,j,b⟩ := x
  obtain ⟨k,l,c⟩ := y
  have fst (i : Fin r) (j : Fin (2*r)) (b : Bool) : (nail (i,j,b)).1 = (i,j) := by
    cases b <;> rfl
  by_cases h : (i,j) = (k,l)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    cases b <;> cases c <;>
      simp [directedGridForIntersectingBrambles_aux_nail, LinkageWall.inNail,
        LinkageWall.outNail, heq_eq_eq, Fin.ext_iff] <;>
      unfold LinkageWall.lastHalf <;> split <;> omega
  · constructor
    · intro e
      exact (h ((fst ..).symm.trans ((congrArg Sigma.fst e).trans (fst ..)))).elim
    · rintro ⟨hi,hj,_⟩
      exact (h (Prod.ext hi hj)).elim

private theorem directedGridForIntersectingBrambles_aux_adj (e : WallEdges r) :
    (LinkageWall.CylindricalWall r).Adj (nail e.val.1) (nail e.val.2) := by
  obtain ⟨⟨⟨i,j,b⟩,⟨k,l,c⟩⟩,h⟩ := e
  simp only [WallArc] at h
  rcases h with ⟨rfl,rfl,hgrid⟩ | ⟨rfl,rfl,rfl,rfl,h,g⟩
  · refine Or.inr ⟨?_,rfl,rfl⟩
    change (FenceClosure.CylindricalGrid r).Adj (i,j) (k,l)
    rcases hgrid with ⟨hring,rfl⟩ | ⟨rfl,hspoke⟩
    · exact Or.inl ⟨hring,rfl⟩
    · refine Or.inr ⟨rfl,?_⟩
      simp only [Nat.even_iff] at hspoke
      split at hspoke
      · exact Or.inl ⟨by assumption,hspoke.symm⟩
      · exact Or.inr ⟨show j.val % 2 = 1 by omega,hspoke.symm⟩
  · refine Or.inl ⟨rfl,?_⟩
    change 0 + 1 = LinkageWall.lastHalf i
    simp [LinkageWall.lastHalf, h, g]

private theorem directedGridForIntersectingBrambles_aux_inj (e f : WallEdges r)
    (he : (nail e.val.1, nail e.val.2) = (nail f.val.1, nail f.val.2)) : e = f := by
  obtain ⟨h,k⟩ := Prod.mk.inj he
  obtain ⟨a,b,c⟩ := (directedGridForIntersectingBrambles_aux_eq _ _).mp h
  obtain ⟨d,g,_⟩ := (directedGridForIntersectingBrambles_aux_eq _ _).mp k
  have orient (u : WallEdges r) : u.val.2.2.2 = !u.val.1.2.2 ∧
      (u.val.1.2.2 = false → 0 < u.val.1.1.val ∧ u.val.1.1.val + 1 < r) := by
    rcases u.property with ⟨s,t,_⟩ | ⟨_,_,s,t,w⟩
    · simp [s,t]
    · simp [s,t,w]
  have hc : e.val.1.2.2 = f.val.1.2.2 := by
    by_contra hn
    have h1 := (orient e).2
    have h2 := (orient f).2
    have interior : 0 < e.val.1.1.val ∧ e.val.1.1.val + 1 < r := by
      by_cases he' : e.val.1.2.2 = false
      · exact h1 he'
      rw [a]
      apply h2
      cases p : f.val.1.2.2
      · rfl
      · exact (hn ((Bool.eq_true_of_not_eq_false he').trans p.symm)).elim
    rcases c with eq | h | h
    · exact hn eq
    · omega
    · omega
  exact Subtype.ext (Prod.ext (Prod.ext a (Prod.ext b hc))
    (Prod.ext d (Prod.ext g (by rw [(orient e).1,(orient f).1,hc]))))

open private classify from GroupOptimization.DeltaModularIP.Shared.Packing.MarkedTypes

private theorem directedGridForIntersectingBrambles_aux_transfer
    (W : LinkageWall.WallSubdivision Γ.digraph r) :
    ∃ D : WallSubdivision Γ r, ∀ i, D.ring i ⊆ RootedWall.ringVertices W i := by
  let adj := @directedGridForIntersectingBrambles_aux_adj r
  choose P hs ht he using fun e : WallEdges r ↦
    GroupConstrainedIP.Location.walkOfPath (D := Γ) (W.arcPath (adj e))
  let φ := fun x : WallEnd r ↦ W.branch (nail x)
  have start (e) : (P e).start = φ e.val.1 := (hs e).trans (W.endpoints (adj e)).1
  have finish (e) : (P e).finish = φ e.val.2 := (ht e).trans (W.endpoints (adj e)).2
  have middle (e) (u : V) (hu : u ∈ (P e).toWalk.verts) (h : u ≠ (P e).start)
      (k : u ≠ (P e).finish) : u ∈ (W.arcPath (adj e)).verts.tail.dropLast := by
    rw [he, ← List.dropLast_append_getLast (W.arcPath (adj e)).nonempty] at hu
    rcases List.mem_append.mp hu with g | g
    · exact (classify W (e := adj e) g).resolve_left (by rw [start] at h; exact h)
    · exact (k ((List.mem_singleton.mp g).trans (ht e).symm)).elim
  have inside (e) (u : V) (hu : u ∈ (P e).toWalk.verts) (no : u ∉ Set.range φ) :
      u ∈ (W.arcPath (adj e)).verts.tail.dropLast :=
    middle e u hu (fun h ↦ no ⟨_, (h.trans (start e)).symm⟩)
      (fun h ↦ no ⟨_, (h.trans (finish e)).symm⟩)
  refine ⟨⟨φ, fun x y ↦ W.branch.injective.eq_iff.trans
    (directedGridForIntersectingBrambles_aux_eq x y), P, start, finish, ?_, ?_, ?_⟩, ?_⟩
  · intro e h
    have hp := W.positiveLength (adj e)
    rw [← he] at hp
    simp [Walk.verts,h] at hp
  · rintro e _ hu ⟨x,rfl⟩
    by_contra! hh
    exact W.avoidsBranch (adj e) (nail x) (middle e _ hu hh.1 hh.2)
  · intro e f nef u hu hv
    by_contra no
    exact W.disjointInteriors (adj e) (adj f)
      (fun he ↦ nef (directedGridForIntersectingBrambles_aux_inj _ _ he))
      (inside e u hu no) (inside f u hv no)
  · rintro i u ⟨e,h1,h2,hu⟩
    refine ⟨_,_,adj e,(directedGridForIntersectingBrambles_aux_row _).trans h1,
      (directedGridForIntersectingBrambles_aux_row _).trans h2,?_⟩
    rw [← he]
    exact hu

private theorem directedGridForIntersectingBrambles_aux_cycle [Fintype V] [DecidableEq V]
    {A : Finset V} (h : Shared.Packing.Live Γ.digraph A) :
    ∃ C : SimpleCycle Γ, C.verts ⊆ A := by
  obtain ⟨S,sub,live,strong⟩ := Shared.Packing.strong_core h
  obtain ⟨x,hx⟩ := live.1
  obtain ⟨y,hy,e,he,hf⟩ := live.2 x hx
  obtain ⟨p,ps,pt,pv⟩ := strong.2 y hy x hx
  obtain ⟨Q,qs,qt,qv⟩ := GroupConstrainedIP.Location.walkOfPath (D := Γ) p
  have finish := qt.trans pt
  have follow : Follows Γ x (e :: Q.arcs) x := by
    rw [Follows, hf, ← ps, ← qs, ← finish]
    exact ⟨he.trans finish.symm,Q.follows⟩
  have simple := Q.simple
  rw [walk_verts_eq, finish, List.nodup_append] at simple
  have nd : ((e :: Q.arcs).map Γ.tail).Nodup := by
    rw [List.map_cons, he, List.nodup_cons]
    exact ⟨fun h ↦ simple.2.2 x h x (by simp) rfl,simple.1⟩
  refine ⟨⟨⟨x,x,e :: Q.arcs,follow⟩,rfl,by simp,nd⟩,?_⟩
  intro u hu
  simp only [SimpleCycle.verts, List.mem_toFinset, List.map_cons, he, List.mem_cons] at hu
  rcases hu with rfl | hu
  · exact sub hx
  apply sub
  apply pv
  rw [← qv, walk_verts_eq]
  exact List.mem_append_left _ hu

private theorem directedGridForIntersectingBrambles_aux_bramble [dec : DecidableEq V]
    {ℬ : Finset (Finset V)} (h : BrambleWall.IsIntersectingBramble Γ ℬ) :
    BrambleWall.SimpleIsIntersectingBramble Γ.digraph ℬ := by
  rw [Subsingleton.elim dec (Classical.typeDecidableEq V)] at h ⊢
  exact GroupConstrainedIP.Location.bramble_to h

open RootedWall BrambleWall Finset in
private theorem rootedWalls_aux_projected [Fintype V] [DecidableEq V]
    {D : Digraph V} {s k : ℕ} {Q : Finset V → Finset V} {ℬ : Finset (Finset V)}
    {P : Finset (Finset V)}
    (h : SimpleIsIntersectingBramble D ℬ) (hk : SimpleHittingNumberGe ℬ (max 1 (s-1)*k))
    (hq : Centers D ℬ s Q) (hf : FinalQuotient D Q s P) :
    ∃ ℱ, SimpleIsIntersectingBramble (quotientDigraph D P).val ℱ ∧ SimpleHittingNumberGe ℱ k := by
  let part : Parts P := hf.2.1
  let f (B : Finset V) := B.image (owner part)
  refine ⟨ℬ.image f,⟨?_,?_⟩,?_⟩
  · intro U hu
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hu
    exact strong_image part (h.1 _ hb)
  · intro U hu W hw
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hu
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hw
    obtain ⟨x,hx⟩ := h.2 _ hb _ hc
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    exact ⟨_,mem_inter.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩⟩
  · intro Y hit
    have charge (A : P) : ∃ X : Finset V, X.card ≤ max 1 (s-1) ∧
        ∀ B ∈ ℬ, (B ∩ A.val).Nonempty → (B ∩ X).Nonempty := by
      by_cases ha : 1 < A.val.card
      · obtain ⟨X,hx,_,hd⟩ := (hf.2.2.1 A).2 ha
        refine ⟨X,by omega,fun B hb hh ↦ not_disjoint_iff_nonempty_inter.mp fun hn ↦ ?_⟩
        obtain ⟨x,hx'⟩ := hh
        obtain ⟨hb',ha'⟩ := mem_inter.mp hx'
        exact disjoint_left.mp hd ha' ((hq X hx).2 _ hb hn hb')
      exact ⟨A.val,by omega,fun _ _ hh ↦ hh⟩
    choose X size use using charge
    have small : (Y.biUnion X).card ≤ Y.card * max 1 (s-1) :=
      card_biUnion_le_card_mul _ _ _ fun B _ ↦ size B
    have large : max 1 (s-1)*k ≤ (Y.biUnion X).card := by
      apply hk
      intro B hb
      obtain ⟨A,ha⟩ := hit _ (mem_image_of_mem f hb)
      obtain ⟨hm,hy⟩ := mem_inter.mp ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      obtain ⟨z,hz⟩ := use _ _ hb ⟨x,mem_inter.mpr ⟨hx,owner_mem part x⟩⟩
      obtain ⟨hz,hz'⟩ := mem_inter.mp hz
      exact ⟨z,mem_inter.mpr ⟨hz,mem_biUnion.mpr ⟨_,hy,hz'⟩⟩⟩
    rw [mul_comm] at small
    exact Nat.le_of_mul_le_mul_left (large.trans small) (by omega)

open RootedWall BrambleWall in
private theorem rootedWalls_aux_local [Fintype V] [DecidableEq V] {D : Digraph V} {s k : ℕ}
    {Q : Finset V → Finset V} {ℬ : Finset (Finset V)}
    (wall : Unrooted.{0} r k) (hr : 2 ≤ r)
    (h : SimpleIsIntersectingBramble D ℬ) (hk : SimpleHittingNumberGe ℬ (max 1 (s-1)*k))
    (hq : Centers D ℬ s Q) :
    ∃ W : LinkageWall.WallSubdivision D r, SurvivingRing W Q s := by
  obtain ⟨P,hf⟩ := final_for_components (fun X hx ↦ (hq X hx).1)
  obtain ⟨ℱ,hℱ,hhit⟩ := rootedWalls_aux_projected h hk hq hf
  obtain ⟨U⟩ := wall _ _ _ hℱ hhit
  obtain ⟨W,hw⟩ := lift_wall U hf.2.1 (fun B ↦ (hf.2.2.1 B).1)
  exact ⟨W,survives_lift hr hf hw⟩

private theorem rootedWalls_aux_bound {s : ℕ} (hrs : s < r) :
    s ≤ max 1 (s-1) * tow 500 (max 128 r) := by
  have bound (k : ℕ) : s ≤ tow k (max 128 r) := by
    rw [← denseIntersectionsGiveAWall_aux_bound.value]
    have start : r ≤ Elementary.tower 0 (max 128 r - 2) := by rw [Elementary.tower]; omega
    exact (hrs.le.trans start).trans
      (Elementary.tower_height (Nat.zero_le k) _)
  exact (bound 500).trans (Nat.le_mul_of_pos_left _ (by omega))

end DirectedGrid

/-- Theorem 13.1 (Directed grid theorem for intersecting brambles). Order at
least the stated height-500 tower forces a subdivided cylindrical wall of order
r and, in particular, r vertex-disjoint directed cycles. -/
theorem directedGridForIntersectingBrambles {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] (r : ℕ) (hr : 2 ≤ r) (Γ : GainMultidigraph V E Unit)
    (ℬ : Finset (Finset V)) (h : Bramble Γ ℬ (tow 500 (max 128 r))) :
    Nonempty (WallSubdivision Γ r) ∧
      ∃ C : Fin r → SimpleCycle Γ, Pairwise fun i j ↦ Disjoint (C i).verts (C j).verts := by
  obtain ⟨W⟩ := directedGridForIntersectingBrambles_aux_core r hr V Γ.digraph ℬ
    (directedGridForIntersectingBrambles_aux_bramble h.1) h.2
  obtain ⟨D,_⟩ := directedGridForIntersectingBrambles_aux_transfer (Γ := Γ) W
  obtain ⟨A,live,disj⟩ := Shared.Packing.wallRings hr W
  choose C sub using fun i ↦ directedGridForIntersectingBrambles_aux_cycle (Γ := Γ) (live i)
  exact ⟨⟨D⟩,C,fun i j hij ↦ (disj hij).mono (sub i) (sub j)⟩

/-- Lemma 13.2 (Rooted walls). The same wall works after every deletion of
fewer than s vertices, with a surviving ring in the bramble's strong component. -/
theorem rootedWalls {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (r s : ℕ) (hrs : s < r) (hs : 1 ≤ s) (Γ : GainMultidigraph V E Unit)
    (ℬ : Finset (Finset V)) (h : Bramble Γ ℬ (max 1 (s - 1) * tow 500 (max 128 r))) :
    ∃ D : WallSubdivision Γ r, ∀ X : Finset V, X.card < s →
      ∃ i, D.ring i ⊆ strongComponent Γ ℬ X := by
  have hb := directedGridForIntersectingBrambles_aux_bramble h.1
  have hk : BrambleWall.SimpleHittingNumberGe ℬ (max 1 (s-1) * tow 500 (max 128 r)) := h.2
  obtain ⟨Q,hq⟩ := RootedWall.centers hb hk (rootedWalls_aux_bound hrs)
  obtain ⟨W,hw⟩ := rootedWalls_aux_local
    (directedGridForIntersectingBrambles_aux_core r (by omega)) (by omega) hb hk hq
  obtain ⟨D,sub⟩ := directedGridForIntersectingBrambles_aux_transfer (Γ := Γ) W
  refine ⟨D,fun X hx ↦ ?_⟩
  obtain ⟨i,_,hi⟩ := hw X hx Finset.univ (by simpa using hx.trans hrs)
  have free : ∃ B ∈ ℬ, Disjoint B X := by
    by_contra! no
    exact (hx.trans_le (rootedWalls_aux_bound hrs)).not_ge
      (hk X fun B hB ↦ Finset.not_disjoint_iff_nonempty_inter.mp (no B hB))
  obtain ⟨B,hB,hd⟩ := free
  obtain ⟨w,hw⟩ := (hb.1 B hB).1
  have hw' := (hq X hx).2 B hB hd hw
  refine ⟨i,fun u hu ↦ ?_⟩
  have hu' : u ∈ Q X := hi (sub i hu)
  obtain ⟨p,hp,hf,ha⟩ := GroupConstrainedIP.Location.returnWalk (D := Γ)
    (GroupConstrainedIP.Location.same (hq X hx).1 hu' hw')
  obtain ⟨q,hq',ht,hb'⟩ := GroupConstrainedIP.Location.returnWalk (D := Γ)
    (GroupConstrainedIP.Location.same (hq X hx).1 hw' hu')
  exact ⟨B,hB,hd,w,hw,p,q,hp,hf,hq',ht,ha,hb'⟩

end GroupOptimization.DeltaModularIP
