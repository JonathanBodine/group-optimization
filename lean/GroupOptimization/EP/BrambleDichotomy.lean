module

public import GroupOptimization.Statements.BrambleWall
import all GroupOptimization.EP.MinimalLinkageWall
import all GroupOptimization.Digraph.WallSubdivision
import GroupOptimization.Digraph.Menger
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Intersecting brambles, rerouting, and the cylindrical wall -/

namespace GroupOptimization.BrambleWall

open GroupOptimization.DirectedPaths GroupOptimization.LinkageWall
open scoped Classical

universe u
variable {V : Type u} {D H : Digraph V} {p r z K : ℕ}

/-! ## Relative minimality and the contact bound -/

private def liftPath (P : DirPath H) (h : H ≤ D) : DirPath D :=
  ⟨⟨P.verts, P.nonempty, P.chain.imp fun _ _ e ↦ h e⟩, P.nodup⟩

private def liftFamily (U : Linkage H p) (h : H ≤ D) : Linkage D p :=
  ⟨fun i ↦ liftPath (U.paths i) h, U.disjoint⟩

private def inGraph (P : Linkage D p) (h : P.arcGraph ≤ H) : Linkage H p :=
  ⟨fun i ↦ Inside (P.paths i) (fun e ↦ h ⟨i,e⟩), P.disjoint⟩

private theorem arcs_le (P : Linkage D p) : P.arcGraph ≤ D := by
  rintro x y ⟨i, h⟩
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp h
  change j < ((P.paths i).verts.zip (P.paths i).verts.tail).length at hj
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hj
  simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact List.isChain_iff_getElem.mp (P.paths i).chain j (by omega)

/-- Minimize the set of used arcs outside the reference, keeping both endpoint sets fixed. -/
private theorem minimalReplacement [Fintype V] [DecidableEq V] (U : Linkage D p) (H : Digraph V)
    (hH : H ≤ D) : ∃ P : Linkage D p, P.starts = U.starts ∧ P.ends = U.ends ∧ RelMinimal P H := by
  classical
  let cost (P : Linkage D p) := (Finset.univ : Finset (V × V)).filter fun e ↦
    P.arcGraph.Adj e.1 e.2 ∧ ¬ H.Adj e.1 e.2
  have ex : ∃ n, ∃ P : Linkage D p, P.starts = U.starts ∧ P.ends = U.ends ∧ (cost P).card = n :=
    ⟨_, U, rfl, rfl, rfl⟩
  obtain ⟨P, hS, hT, hc⟩ := Nat.find_spec ex
  refine ⟨P, hS, hT, ?_⟩
  rintro x y used outside ⟨L, lS, lT⟩
  have inc : deleteArc (H ⊔ P.arcGraph) x y ≤ H ⊔ P.arcGraph := fun _ _ a ↦ a.1
  let R := liftFamily L (inc.trans (sup_le hH (arcs_le P)))
  have d : R.arcGraph ≤ deleteArc (H ⊔ P.arcGraph) x y := arcs_le L
  have sub : cost R ⊂ cost P := by
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨hr, hout⟩ := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((d hr).1).resolve_left hout, hout⟩
    · intro rev
      have mem : (x,y) ∈ cost P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, used, outside⟩
      exact (d (Finset.mem_filter.mp (rev mem)).2.1).2 rfl
  exact (Finset.card_lt_card sub).not_ge
    (hc.trans_le (Nat.find_min' ex ⟨R, lS.trans hS, lT.trans hT, rfl⟩))

/-- Repeatedly choose a fresh row retaining at least a δ/2 fraction of the columns. -/
private theorem countContacts (rel : Fin p → Fin r → Prop) {δ : ℝ} (hδ : 0 < δ)
    (δle : δ ≤ 1) (hp : 2 * (z : ℝ) / δ ≤ p)
    (heavy : Finset (Fin r)) (large : intersectionBound z K p δ ≤ heavy.card)
    (deg : ∀ j ∈ heavy, δ * p ≤ ((Finset.univ.filter fun i ↦ rel i j).card : ℝ)) :
    ∃ (I : Finset (Fin p)) (J : Finset (Fin r)), I.card = z ∧ K*p ≤ J.card ∧
      ∀ i ∈ I, ∀ j ∈ J, rel i j := by
  classical
  have size := (div_le_iff₀ hδ).mp hp
  have zp : z ≤ p := by
    have h := mul_le_mul_of_nonneg_left δle (Nat.cast_nonneg p)
    exact_mod_cast (show (z : ℝ) ≤ p by linarith)
  let goal (n : ℕ) := (K : ℝ) * p * (2 / δ)^n
  have step (n : ℕ) (I : Finset (Fin p)) (J : Finset (Fin r))
      (hI : I.card + n = z) (hJ : J ⊆ heavy) (amount : goal n ≤ J.card)
      (allRel : ∀ i ∈ I, ∀ j ∈ J, rel i j) :
      ∃ (I' : Finset (Fin p)) (J' : Finset (Fin r)), I'.card = z ∧ K*p ≤ J'.card ∧
        ∀ i ∈ I', ∀ j ∈ J', rel i j := by
    induction n generalizing I J with
    | zero =>
      refine ⟨I,J,by simpa using hI,?_,allRel⟩
      exact_mod_cast (show (K : ℝ)*p ≤ J.card by simpa [goal] using amount)
    | succ n ih =>
      let S : Finset (Fin p) := Finset.univ \ I
      have sCard : S.card = p - I.card := by simp [S,Finset.card_sdiff]
      have sPos : S.Nonempty := Finset.card_pos.mp (by omega)
      have degree (j : Fin r) (hj : j ∈ J) :
          δ * p / 2 ≤ ((S.bipartiteBelow rel j).card : ℝ) := by
        let orig := Finset.univ.filter fun i ↦ rel i j
        have eq : S.bipartiteBelow rel j = orig \ I := by
          ext i
          simp [S,orig,Finset.bipartiteBelow,and_comm]
        have loss := Finset.card_le_card_sdiff_add_card (s := orig) (t := I)
        rw [← eq] at loss
        have loss' : (orig.card : ℝ) ≤ (S.bipartiteBelow rel j).card + (I.card : ℝ) := by exact_mod_cast loss
        have hdeg : δ * p ≤ (orig.card : ℝ) := deg j (hJ hj)
        have hi : (I.card : ℝ) ≤ z := by exact_mod_cast (show I.card ≤ z by omega)
        linarith
      have someRow : ∃ i ∈ S, goal n ≤ ((J.bipartiteAbove rel i).card : ℝ) := by
        by_contra! small
        have h := Finset.card_nsmul_lt_card_nsmul_of_le_of_lt' rel sPos degree small
        simp only [nsmul_eq_mul] at h
        have bound : (S.card : ℝ) ≤ p := by exact_mod_cast (show S.card ≤ p by omega)
        have ng : 0 ≤ goal n := by dsimp [goal]; positivity
        have mul := mul_le_mul_of_nonneg_right bound ng
        have scale : goal (n+1) * δ = 2 * goal n := by
          dsimp [goal]
          rw [pow_succ]
          field_simp
        have prod := mul_le_mul_of_nonneg_right amount (show 0 ≤ δ * p / 2 by positivity)
        nlinarith [congrArg (· * (p : ℝ)) scale]
      obtain ⟨i,hi,keep⟩ := someRow
      exact ih (insert i I) (J.bipartiteAbove rel i)
        (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2]; omega)
        (fun j hj ↦ hJ (Finset.mem_filter.mp hj).1) keep (by
          intro x hx j hj
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact (Finset.mem_filter.mp hj).2
          · exact allRel x hx j (Finset.mem_filter.mp hj).1)
  exact step z ∅ heavy (by simp) (by rfl) ((Nat.ceil_le.mp large)) (by simp)

theorem intersectionRerouting [Fintype V] [DecidableEq V] (A : Finset V)
    (well : WellLinked D A) (noAlt : ¬ LinkageAlternative D z K) (hz : 1 ≤ z) :
    IntersectionRerouting D A z K := by
  intro δ p r hδ δle hp H hH Q U hQ anchor
  obtain ⟨P, starts, ends, minimal⟩ := minimalReplacement U Q.arcGraph hQ
  refine ⟨P, starts, ends, minimal, ?_⟩
  by_contra! many
  let rel (i : Fin p) (j : Fin r) := ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts
  let heavy := Finset.univ.filter fun j ↦ δ * p ≤ ((Finset.univ.filter fun i ↦ rel i j).card : ℝ)
  obtain ⟨I,J,hI,hJ,contacts⟩ := countContacts (K := K) rel hδ δle hp heavy
    (by unfold heavyReferenceCount at many; dsimp only [heavy,rel]; convert! many using 0; congr!)
    (by intro j hj; convert! (Finset.mem_filter.mp hj).2 using 0; congr!)
  have pos : 0 < (p : ℝ) := lt_of_lt_of_le (by positivity) hp
  exact noAlt ⟨A,p,r,liftFamily P hH,Q,by exact_mod_cast pos,well,anchor,minimal,I,J,hI,hJ,contacts⟩

/-! ## Selecting disjoint routes -/

private def subfamily {n m : ℕ} (P : Linkage D m) (e : Fin n ↪ Fin m) : Linkage D n :=
  ⟨fun i ↦ P.paths (e i), fun _ _ h ↦ P.disjoint (e.injective.ne h)⟩

private theorem startMember [DecidableEq V] (P : Linkage D p) (i : Fin p) :
    (P.paths i).start ∈ P.starts := Finset.mem_image_of_mem _ (Finset.mem_univ _)

private theorem endMember [DecidableEq V] (P : Linkage D p) (i : Fin p) :
    (P.paths i).finish ∈ P.ends := Finset.mem_image_of_mem _ (Finset.mem_univ _)

private theorem subEndpoints [DecidableEq V] {n : ℕ} (P : Linkage D p) (e : Fin n ↪ Fin p) :
    (subfamily P e).starts ⊆ P.starts ∧ (subfamily P e).ends ⊆ P.ends := by
  constructor <;> intro x hx <;> obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  · exact startMember P (e i)
  · exact endMember P (e i)

private theorem anchoredOfSubset [DecidableEq V] {n : ℕ} {Q : Linkage D r} {A : Finset V}
    (anc : AnchoredAt Q A) (P : Linkage D n) (hS : P.starts ⊆ Q.starts)
    (hT : P.ends ⊆ Q.ends) : AnchoredAt P A := by
  obtain ⟨⟨head, ha, he⟩, tail, te, ta⟩ := anc
  obtain ⟨e, eh⟩ := choose_indices (starts_inj P) (g := fun i ↦ (head.paths i).finish)
    (fun i ↦ show _ ∈ head.ends from he ▸ hS (startMember P i))
  obtain ⟨f, fh⟩ := choose_indices (ends_inj P) (g := fun i ↦ (tail.paths i).start)
    (fun i ↦ show _ ∈ tail.starts from te ▸ hT (endMember P i))
  exact ⟨⟨subfamily head e, (subEndpoints head e).1.trans ha,
    congrArg (Finset.univ.image ·) (funext eh).symm⟩,
    subfamily tail f, congrArg (Finset.univ.image ·) (funext fh).symm, (subEndpoints tail f).2.trans ta⟩

private def without (H : Digraph V) (avoid : List V) : Digraph V :=
  ⟨fun x y ↦ H.Adj x y ∧ x ∉ avoid ∧ y ∉ avoid⟩

private theorem verticesOfStart (P : DirPath D) (ok : V → Prop) (hs : ok P.start)
    (ha : ∀ {x y}, D.Adj x y → ok y) : ∀ x ∈ P.verts, ok x := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  cases j with
  | zero => simpa only [DirWalk.start,List.head_eq_getElem] using hs
  | succ j => exact ha (List.isChain_iff_getElem.mp P.chain j hj)

private theorem consRoutes {t : ℕ} (F : DirPath H) (R : Linkage H t)
    (hd : ∀ i, F.verts.Disjoint (R.paths i).verts) :
    ∃ S : Linkage H (t+1), S.paths 0 = F ∧ ∀ i, S.paths i.succ = R.paths i := by
  refine ⟨⟨Fin.cons F R.paths, ?_⟩,rfl,fun _ ↦ rfl⟩
  intro i j hij
  refine Fin.cases ?_ (fun a ↦ ?_) i j hij
  · intro b
    exact Fin.cases (fun ne ↦ (ne rfl).elim) (fun b _ ↦ hd b) b
  · intro b
    exact Fin.cases (fun _ ↦ (hd a).symm)
      (fun b ne ↦ R.disjoint (fun eq ↦ ne (congrArg Fin.succ eq))) b

set_option maxHeartbeats 650000 in
theorem disjointRouteSelection [Fintype V] [DecidableEq V] {A : Finset V} {L : ℕ → ℕ}
    (threshold : RouteThresholds z K L) (reroute : IntersectionRerouting D A z K) :
    DisjointRouteSelection D A L := by
  classical
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    intro H inc n U inputs
    by_cases t0 : t = 0
    · subst t
      have hn := (inputs 0).1
      rw [threshold.1] at hn
      let j : Fin (n 0) := ⟨0,hn⟩
      let F := inGraph (U 0) (inputs 0).2.1
      refine ⟨⟨fun _ ↦ F.paths j,?disj⟩,?_⟩
      case disj => intro i k ne; exact (ne (Fin.ext (by omega))).elim
      intro i
      have : i = 0 := Fin.ext (by omega)
      subst i
      exact ⟨startMember _ j,endMember _ j⟩
    have tpos : 1 ≤ t := by omega
    obtain ⟨p,hp,hl⟩ := threshold.2 t tpos
    let Q := U 0
    have families (i : Fin t) : ∃ P : Linkage H p, P.starts ⊆ (U i.succ).starts ∧
        P.ends ⊆ (U i.succ).ends ∧ heavyReferenceCount P Q (1/2) < intersectionBound z K p (1/2) := by
      let e : Fin p ↪ Fin (n i.succ) := Fin.castLEEmb (((le_max_left ..).trans hl).trans (inputs i.succ).1)
      let F := subfamily (U i.succ) e
      have hF : F.arcGraph ≤ H := by
        rintro x y ⟨j,hj⟩; exact (inputs i.succ).2.1 ⟨e j,hj⟩
      have hreal : 2 * (z : ℝ) / (1/2) ≤ p := by
        have := (le_max_left ..).trans hp
        have h : (4:ℝ)*z ≤ p := by exact_mod_cast (show 4*z ≤ p from this)
        linarith
      obtain ⟨P,hS,hT,_,bound⟩ := reroute (1/2) p _ (by norm_num) (by norm_num) hreal H inc Q
        (inGraph F hF) (inputs 0).2.1 (inputs 0).2.2
      refine ⟨P, ?_, ?_, bound⟩
      · rw [hS]; exact (subEndpoints (U i.succ) e).1
      · rw [hT]; exact (subEndpoints (U i.succ) e).2
    choose P hS hT hcount using families
    let hits (i : Fin t) (j : Fin (n 0)) (k : Fin p) :=
      ∃ x ∈ ((P i).paths k).verts, x ∈ (Q.paths j).verts
    let bad (i : Fin t) := Finset.univ.filter fun j ↦
      (1/2:ℝ)*p ≤ ((Finset.univ.filter (hits i j)).card : ℝ)
    have badSize (i) : (bad i).card ≤ intersectionBound z K p (1/2) := by
      apply le_of_lt
      unfold heavyReferenceCount at hcount
      dsimp only [bad,hits]
      convert! hcount i using 0; congr!
    have crowded := Finset.card_biUnion_le (s := Finset.univ) (t := bad)
    have sumBd := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ badSize i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at sumBd
    have room := (le_max_right ..).trans (hl.trans (inputs 0).1)
    obtain ⟨j,_,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := Finset.univ.biUnion bad)
      (t := Finset.univ) (by rw [Finset.card_univ,Fintype.card_fin]; omega)
    let F := (inGraph Q (inputs 0).2.1).paths j
    let G := without H F.verts
    have surv (i : Fin t) : ∃ R : Linkage D (L t), R.starts ⊆ (U i.succ).starts ∧
        R.ends ⊆ (U i.succ).ends ∧ R.arcGraph ≤ G ∧ ∀ x ∈ R.starts, x ∉ F.verts := by
      have light : j ∉ bad i := fun h ↦ fresh (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
      have small : ((Finset.univ.filter (hits i j)).card : ℝ) < (1/2:ℝ)*p :=
        lt_of_not_ge fun h ↦ light (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      let live := Finset.univ.filter fun k ↦ ¬hits i j k
      have partition := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := hits i j)
      change _ + live.card = _ at partition
      simp only [Finset.card_univ, Fintype.card_fin] at partition
      have half : 2*(Finset.univ.filter (hits i j)).card < p := by
        exact_mod_cast (show 2*((Finset.univ.filter (hits i j)).card : ℝ) < p by linarith)
      obtain ⟨e,he⟩ := take_labels live (show L t ≤ live.card by have := (le_max_right ..).trans hp; omega)
      let R := subfamily (P i) e.toEmbedding
      have avoids (k) : (R.paths k).verts.Disjoint F.verts :=
        fun {x} hx hy ↦ (Finset.mem_filter.mp (he k)).2 ⟨x,hx,hy⟩
      refine ⟨liftFamily R inc, (subEndpoints (P i) e.toEmbedding).1.trans (hS i),
        (subEndpoints (P i) e.toEmbedding).2.trans (hT i),?_,?_⟩
      · rintro x y ⟨k,edge⟩
        have mem := List.of_mem_zip edge
        exact ⟨arcs_le R ⟨k,edge⟩,avoids k mem.1,avoids k (List.mem_of_mem_tail mem.2)⟩
      · rintro x hx
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
        exact avoids k (List.head_mem _)
    choose R rs re rg rav using surv
    have gH : G ≤ H := fun _ _ h ↦ h.1
    obtain ⟨T,hts⟩ := ih tpos G (gH.trans inc) (fun _ ↦ L t) R
      (fun i ↦ ⟨le_rfl,rg i,anchoredOfSubset (inputs i.succ).2.2 _ (rs i) (re i)⟩)
    obtain ⟨S,s0,ss⟩ := consRoutes F (liftFamily T gH) (fun i ↦ List.Disjoint.symm
      (fun {x} hx ↦ verticesOfStart (T.paths i) (· ∉ F.verts) (rav i _ (hts i).1) (fun edge ↦ edge.2.2) x hx))
    refine ⟨S, fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i⟩
    · rw [s0]; exact ⟨startMember _ j,endMember _ j⟩
    · rw [ss]; exact ⟨rs k (hts k).1,re k (hts k).2⟩

/-! ## A bramble-hitting path with well-linked terminals -/

open GroupOptimization.FenceTraversals (pos pos_get lookup start_mem finish_mem slice_exact extremePositions)
open GroupOptimization.LinkedFence (join join_start join_finish)

private def point (D : Digraph V) (x : V) : DirPath D :=
  ⟨⟨[x],by simp,List.isChain_singleton x⟩,by simp⟩

private theorem head_not_tail (P : DirPath D) : P.start ∉ P.verts.tail := by
  have nd := P.nodup
  unfold DirPath.start DirWalk.start
  generalize P.toDirWalk.nonempty = hn
  generalize P.verts = l at *
  cases l with
  | nil => exact (hn rfl).elim
  | cons a l => exact nd.notMem

private theorem firstContact [DecidableEq V] (P : DirPath D) (C : Finset V)
    (hits : ∃ x ∈ P.verts, x ∈ C) :
    ∃ I : DirPath D, I.IsSubpath P ∧ I.start = P.start ∧ I.finish ∈ C ∧
      ∀ x ∈ I.verts, x ∈ C → x = I.finish := by
  obtain ⟨a,_,ha,_,least⟩ := extremePositions P (C : Set V) hits
  let fst : Fin P.verts.length := ⟨0,List.length_pos_iff.mpr P.nonempty⟩
  obtain ⟨I,sub,hs,ht,mem⟩ := slice_exact P fst a (Nat.zero_le _)
  refine ⟨I,sub,hs.trans (by simp [fst,DirWalk.start,List.head_eq_getElem]),ht ▸ ha,?_⟩
  intro x hx hc
  obtain ⟨hP,_,le⟩ := (mem x).mp hx
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hP
  rw [pos_get] at le
  have eq : j = a := le_antisymm le (least j hc).1
  exact eq ▸ ht.symm

/-- Extend a path that meets a bramble member only at its finish to the first
vertex of a missed member, retaining all old vertices. -/
private theorem extendHit [DecidableEq V] {B C : Finset V} (P : DirPath D)
    (b : SimpleIsStronglyConnectedSet D B) (ends : P.finish ∈ B)
    (only : ∀ x ∈ P.verts, x ∈ B → x = P.finish)
    (inter : (B ∩ C).Nonempty) (miss : ¬(C ∩ P.verts.toFinset).Nonempty) :
    ∃ R : DirPath D, P.verts ⊆ R.verts ∧ R.finish ∈ C ∧
      ∀ x ∈ R.verts, x ∈ C → x = R.finish := by
  obtain ⟨y,hy⟩ := inter
  obtain ⟨Q,hq,eq,inside⟩ := b.2 _ ends y (Finset.mem_inter.mp hy).1
  obtain ⟨I,sub,hstart,hend,hfirst⟩ := firstContact Q C
    ⟨Q.finish,finish_mem Q,eq ▸ (Finset.mem_inter.mp hy).2⟩
  have matchEnds : P.finish = I.start := (hstart.trans hq).symm
  let W := join P.toDirWalk I.toDirWalk matchEnds
  have repr : W.verts = P.verts ++ I.verts.tail := rfl
  have clean : P.verts.Disjoint I.verts.tail := by
    intro x hp ht
    have eq := only x hp (inside x (sub.sublist.subset (List.mem_of_mem_tail ht)))
    exact head_not_tail I ((eq.trans matchEnds) ▸ ht)
  let R : DirPath D := ⟨W, repr ▸ List.nodup_append'.mpr ⟨P.nodup,I.nodup.tail,clean⟩⟩
  have last : R.finish = I.finish := join_finish matchEnds
  refine ⟨R,fun _ hx ↦ List.mem_append_left _ hx,last ▸ hend,?_⟩
  intro x hx hc
  rcases List.mem_append.mp (show x ∈ P.verts ++ I.verts.tail from hx) with h | h
  · exact (miss ⟨x, Finset.mem_inter.mpr ⟨hc,List.mem_toFinset.mpr h⟩⟩).elim
  · exact (hfirst _ (List.mem_of_mem_tail h) hc).trans last.symm

private theorem hittingPath [DecidableEq V] {ℬ : Finset (Finset V)}
    (br : SimpleIsIntersectingBramble D ℬ) (non : ℬ.Nonempty) :
    ∃ P : DirPath D, ∀ B ∈ ℬ, (B ∩ P.verts.toFinset).Nonempty := by
  classical
  let missed (P : DirPath D) := ℬ.filter fun B ↦ ¬ (B ∩ P.verts.toFinset).Nonempty
  let good (P : DirPath D) := ∃ B ∈ ℬ, P.finish ∈ B ∧ ∀ x ∈ P.verts, x ∈ B → x = P.finish
  obtain ⟨B,hB⟩ := non
  obtain ⟨x,hx⟩ := (br.1 B hB).1
  have init : good (point D x) := ⟨B,hB,hx,fun _ h _ ↦ List.mem_singleton.mp h⟩
  have ex : ∃ n, ∃ P, good P ∧ (missed P).card = n := ⟨_,_,init,rfl⟩
  obtain ⟨P,⟨E,hE,hp,only⟩,size⟩ := Nat.find_spec ex
  refine ⟨P,?_⟩
  intro C hC
  by_contra miss
  obtain ⟨R,ext,hits,newOnly⟩ := extendHit P (br.1 _ hE) hp only (br.2 _ hE _ hC) miss
  have sub : missed R ⊆ missed P := by
    intro F hF
    obtain ⟨hb,notHit⟩ := Finset.mem_filter.mp hF
    refine Finset.mem_filter.mpr ⟨hb,fun ⟨w,hw⟩ ↦ notHit ⟨w,?_⟩⟩
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,List.mem_toFinset.mpr
      (ext (List.mem_toFinset.mp (Finset.mem_inter.mp hw).2))⟩
  have strict := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
    ⟨C, Finset.mem_filter.mpr ⟨hC,miss⟩,fun h ↦ (Finset.mem_filter.mp h).2
      ⟨R.finish,Finset.mem_inter.mpr ⟨hits,List.mem_toFinset.mpr (finish_mem _)⟩⟩⟩)
  exact strict.not_ge (size.trans_le (Nat.find_min' ex ⟨R,⟨C,hC,hits,newOnly⟩,rfl⟩))

private def CoversOn [DecidableEq V] (ℬ : Finset (Finset V)) (l : List V) (X : Finset V) :=
  ∀ B ∈ ℬ, (∃ x ∈ l, x ∈ B) → (B ∩ X).Nonempty

private def OrderOn [DecidableEq V] (ℬ : Finset (Finset V)) (l : List V) (n : ℕ) :=
  ∀ X : Finset V, CoversOn ℬ l X → n ≤ X.card

private theorem nonemptyOfOrder [DecidableEq V] {ℬ : Finset (Finset V)} {l : List V} {k : ℕ}
    (high : OrderOn ℬ l (k+1)) : l ≠ [] := by
  rintro rfl
  have := high ∅ (by simp [CoversOn])
  simp at this

private theorem balancedPrefix [DecidableEq V] {ℬ : Finset (Finset V)} {l : List V} {k : ℕ}
    (high : OrderOn ℬ l (k+1)) : ∃ a b : List V, l = a ++ b ∧ OrderOn ℬ a (k+1) ∧
      ∃ X, CoversOn ℬ a X ∧ X.card ≤ k+1 := by
  classical
  induction l using List.reverseRecOn with
  | nil => exact (nonemptyOfOrder high rfl).elim
  | append_singleton l x ih =>
    by_cases old : OrderOn ℬ l (k+1)
    · obtain ⟨a,b,rfl,ha,cover⟩ := ih old
      exact ⟨a,b++[x],List.append_assoc ..,ha,cover⟩
    · unfold OrderOn at old
      push Not at old
      obtain ⟨X,hX,hk⟩ := old
      refine ⟨l++[x],[],by simp,high,insert x X,?_,(Finset.card_insert_le ..).trans (by omega)⟩
      rintro B hB ⟨y,hy,mem⟩
      rcases List.mem_append.mp hy with h | h
      · obtain ⟨w,hw⟩ := hX _ hB ⟨y,h,mem⟩
        exact ⟨w,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
          Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2⟩⟩
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨y,Finset.mem_inter.mpr ⟨mem,Finset.mem_insert_self ..⟩⟩

private theorem splitOrder [DecidableEq V] {ℬ : Finset (Finset V)} {l : List V} {k n : ℕ}
    (high : OrderOn ℬ l (k+1+n)) :
    ∃ a b : List V, l = a ++ b ∧ OrderOn ℬ a (k+1) ∧ OrderOn ℬ b n := by
  obtain ⟨a,b,rfl,ha,X,cov,sz⟩ := balancedPrefix (k := k)
    (fun X h ↦ (Nat.le_add_right (k+1) n).trans (high X h))
  refine ⟨a,b,rfl,ha,fun Y hY ↦ ?_⟩
  have h := high (X ∪ Y) (by
    rintro B hB ⟨w,hw,hwb⟩
    rcases List.mem_append.mp hw with wA | wB
    · obtain ⟨v,hv⟩ := cov _ hB ⟨w,wA,hwb⟩
      exact ⟨v,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
        Finset.mem_union_left _ (Finset.mem_inter.mp hv).2⟩⟩
    · obtain ⟨v,hv⟩ := hY _ hB ⟨w,wB,hwb⟩
      exact ⟨v,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
        Finset.mem_union_right _ (Finset.mem_inter.mp hv).2⟩⟩)
  have := Finset.card_union_le X Y
  omega

private theorem unhitOn [DecidableEq V] {ℬ : Finset (Finset V)} {l : List V} {k : ℕ}
    (high : OrderOn ℬ l (k+1)) (X : Finset V) (small : X.card ≤ k) :
    ∃ B ∈ ℬ, Disjoint B X ∧ ∃ v ∈ l, v ∈ B := by
  classical
  by_contra! blocked
  have large := high X (by
    intro B hB hit
    by_contra miss
    obtain ⟨w,hw,wb⟩ := hit
    have disj : Disjoint B X := Finset.disjoint_left.mpr
      (fun x hx h ↦ miss ⟨x,Finset.mem_inter.mpr ⟨hx,h⟩⟩)
    exact blocked B hB disj w hw wb)
  omega

private def Port [DecidableEq V] (ℬ : Finset (Finset V)) (d : ℕ) (I : DirPath D) (m : V) :=
  m ∈ I.verts ∧ ∀ X : Finset V, X.card ≤ d → I.toDirWalk.Avoids X →
    (∃ B ∈ ℬ, Disjoint B X ∧ ∃ b ∈ B, WalkAvoiding D m b X) ∧
    (∃ C ∈ ℬ, Disjoint C X ∧ ∃ c ∈ C, WalkAvoiding D c m X)

private theorem pairedPort [DecidableEq V] {ℬ : Finset (Finset V)} {l r : List V} {d : ℕ}
    (left : OrderOn ℬ l (d+1)) (right : OrderOn ℬ r (d+1))
    (nd : (l++r).Nodup) (ch : (l++r).IsChain D.Adj) :
    ∃ (I : DirPath D) (m : V), I.verts = l++r ∧ Port ℬ d I m := by
  cases r with
  | nil => exact (nonemptyOfOrder right rfl).elim
  | cons m r =>
    let I : DirPath D := ⟨⟨l++m::r,by simp,ch⟩,nd⟩
    have frame := List.isChain_split.mp ch
    have pre : (l++[m]).Sublist (l++m::r) :=
      (List.append_sublist_append_left _).mpr (List.singleton_sublist.mpr (.head _))
    let inPath : DirPath D := ⟨⟨l++[m],by simp,frame.1⟩,
      nd.sublist pre⟩
    let outPath : DirPath D := ⟨⟨m::r,by simp,frame.2⟩,(List.nodup_append'.mp nd).2.1⟩
    have last : inPath.finish = m := by simp [inPath,DirWalk.finish]
    refine ⟨I,m,rfl,List.mem_append_right _ (.head _),?_⟩
    intro X hX clean
    have ci : inPath.toDirWalk.Avoids X := by
      intro v hv
      exact clean v (pre.subset hv)
    have co : outPath.toDirWalk.Avoids X := fun v hv ↦ clean v (List.mem_append_right _ hv)
    obtain ⟨B,hB,disB,b,hbr,hb⟩ := unhitOn right X hX
    obtain ⟨C,hC,disC,c,hcl,hc⟩ := unhitOn left X hX
    have hci : c ∈ inPath.verts := List.mem_append_left _ hcl
    refine ⟨⟨B,hB,disB,b,hb,OuterReturns.walk_segment outPath (start_mem _) hbr (start_first outPath b) co⟩,
      C,hC,disC,c,hc,?_⟩
    exact last ▸ OuterReturns.walk_segment inPath hci (finish_mem _) (end_last _ hci) ci

private theorem packPorts [DecidableEq V] (ℬ : Finset (Finset V)) (d n : ℕ)
    (l : List V) (nd : l.Nodup) (ch : l.IsChain D.Adj) (high : OrderOn ℬ l (2*n*(d+1))) :
    ∃ U : Linkage D n, ∀ i, (U.paths i).verts ⊆ l ∧ ∃ m, Port ℬ d (U.paths i) m := by
  induction n generalizing l with
  | zero => exact ⟨⟨Fin.elim0,fun i ↦ i.elim0⟩,fun i ↦ i.elim0⟩
  | succ n ih =>
    have eq : 2*(n+1)*(d+1) = d+1+(d+1+2*n*(d+1)) := by ring
    rw [eq] at high
    obtain ⟨a,s,rfl,ha,hs⟩ := splitOrder high
    obtain ⟨b,t,rfl,hb,ht⟩ := splitOrder hs
    rw [← List.append_assoc] at nd ch ⊢
    have frame := List.nodup_append'.mp nd
    obtain ⟨I,m,verts,port⟩ := pairedPort ha hb frame.1 ch.left_of_append
    obtain ⟨R,hr⟩ := ih t frame.2.1 ch.right_of_append ht
    obtain ⟨S,s0,ss⟩ := consRoutes I R (fun i ↦ by
      rw [verts]
      exact fun {v} hv hv' ↦ frame.2.2 hv ((hr i).1 hv'))
    refine ⟨S, fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i⟩
    · rw [s0]
      exact ⟨fun _ h ↦ List.mem_append_left _ (verts ▸ h),m,port⟩
    · rw [ss]
      exact ⟨fun _ h ↦ List.mem_append_right _ ((hr j).1 h),(hr j).2⟩

private theorem strongWalk [DecidableEq V] {B X : Finset V} {s t : V}
    (hB : SimpleIsStronglyConnectedSet D B) (free : Disjoint B X) (hs : s ∈ B) (ht : t ∈ B) :
    WalkAvoiding D s t X := by
  obtain ⟨P,a,b,inside⟩ := hB.2 s hs t ht
  exact ⟨P.toDirWalk,a,b,fun x hx ↦ Finset.disjoint_left.mp free (inside x hx)⟩

theorem hittingPathTerminals : HittingPathTerminals.{u} := by
  classical
  intro d hd V _ _ D ℬ br order
  have non : ℬ.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have := order ∅ (by simp [he])
    simp at this
    omega
  obtain ⟨P,hit⟩ := hittingPath br non
  have high : OrderOn ℬ P.verts (2*d*(d+1)) := by
    intro X hX
    apply order X
    intro B hB
    obtain ⟨x,hx⟩ := hit B hB
    exact hX _ hB ⟨x,List.mem_toFinset.mp (Finset.mem_inter.mp hx).2,(Finset.mem_inter.mp hx).1⟩
  obtain ⟨U,parts⟩ := packPorts ℬ d d P.verts P.nodup P.chain high
  choose m port using fun i ↦ (parts i).2
  let A := values m
  have inj := on_family_inj (L := U) (e := Function.Embedding.refl _) (fun i ↦ (port i).1)
  have size : A.card = d := values_card _ inj
  refine ⟨P,A,hit,?_,size,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr ((parts i).1 (port i).1)
  intro S T hS hT card
  apply Exists.elim ((setMenger D.val S T S.card).mpr ?_)
  · rintro L ⟨hs,ht⟩
    exact ⟨L,Finset.eq_of_subset_of_card_le hs (by simp),Finset.eq_of_subset_of_card_le ht (by simp [card])⟩
  intro X hx
  have clean (F : Finset V) (sub : F ⊆ A) (room : X.card < F.card) :
      ∃ i, m i ∈ F ∧ (U.paths i).toDirWalk.Avoids X := by
    by_contra! dirty
    let I := Finset.univ.filter fun i ↦ ¬ (U.paths i).toDirWalk.Avoids X
    have incl : F ⊆ I.image m := by
      intro x h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (sub h)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,dirty i h⟩,rfl⟩
    exact room.not_ge (((Finset.card_le_card incl).trans Finset.card_image_le).trans (bad_paths U X))
  obtain ⟨i,si,ci⟩ := clean S hS hx
  obtain ⟨j,tj,cj⟩ := clean T hT (card ▸ hx)
  have small := hx.le.trans ((Finset.card_le_card hS).trans size.le)
  obtain ⟨B,hB,freeB,b,hb,out⟩ := ((port i).2 X small ci).1
  obtain ⟨C,hC,freeC,c,hc,back⟩ := ((port j).2 X small cj).2
  obtain ⟨w,hw⟩ := br.2 B hB C hC
  exact ⟨m i,si,m j,tj,OuterReturns.walk_trans out (OuterReturns.walk_trans
    (strongWalk (br.1 _ hB) freeB hb (Finset.mem_inter.mp hw).1)
    (OuterReturns.walk_trans (strongWalk (br.1 _ hC) freeC (Finset.mem_inter.mp hw).2 hc) back))⟩

/-! ## The dichotomy threshold -/

/-! ## Finite selection of segments and carriers -/

/-- Count bad assignments by fixing all entries except the tested coordinate. -/
private theorem avoidConstraints {E : Type*} [Fintype E] {n m b : ℕ} (slot : E → Fin n)
    (bad : E → (Fin n → Fin m) → Finset (Fin m)) (bound : ∀ e f, (bad e f).card ≤ b)
    (indep : ∀ e f g, (∀ i, i ≠ slot e → f i = g i) → bad e f = bad e g)
    (room : Fintype.card E * b < m) : ∃ f : Fin n → Fin m, ∀ e, f (slot e) ∉ bad e f := by
  classical
  cases n with
  | zero => exact ⟨Fin.elim0,fun e ↦ (slot e).elim0⟩
  | succ n =>
    let zero : Fin m := ⟨0,by omega⟩
    let event (e : E) := Finset.univ.filter fun f ↦ f (slot e) ∈ bad e f
    have eventBound (e : E) : (event e).card ≤ m^n*b := by
      let i := slot e
      let ins (x : Fin m) (g : Fin n → Fin m) := Fin.insertNth (α := fun _ ↦ Fin m) i x g
      let fiber (g : Fin n → Fin m) := (bad e (ins zero g)).image fun x ↦ ins x g
      have inc : event e ⊆ Finset.univ.biUnion fiber := by
        intro f hf
        let g := i.removeNth f
        have same : bad e f = bad e (i.insertNth zero g) := by
          apply indep
          intro j ne
          obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
          simp [g,i,Fin.removeNth]
        exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _, Finset.mem_image.mpr
          ⟨f i,same ▸ (Finset.mem_filter.mp hf).2,by simp [ins,g]⟩⟩
      apply (Finset.card_le_card inc).trans
      simpa [Fintype.card_pi_const] using (Finset.card_biUnion_le_card_mul Finset.univ fiber b
        (fun g _ ↦ Finset.card_image_le.trans (bound e (i.insertNth zero g))))
    have unionBound := Finset.card_biUnion_le_card_mul Finset.univ event (m^n*b)
      (fun e _ ↦ eventBound e)
    rw [Finset.card_univ] at unionBound
    have allBound : (Finset.univ.biUnion event).card < (Finset.univ : Finset (Fin (n+1) → Fin m)).card := by
      simp only [Finset.card_univ,Fintype.card_pi_const,Fintype.card_fin,pow_succ]
      apply unionBound.trans_lt
      calc Fintype.card E * (m^n*b) = m^n * (Fintype.card E*b) := by ring
           _ < _ := Nat.mul_lt_mul_of_pos_left room (pow_pos (by omega) _)
    obtain ⟨f,_,hf⟩ := Finset.exists_mem_notMem_of_card_lt_card allBound
    exact ⟨f,fun e h ↦ hf (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h⟩⟩)⟩

private theorem selectPairs {n m b : ℕ} (bad : Fin m → Finset (Fin m))
    (bound : ∀ i, (bad i).card < b) (room : n^2*b < m) :
    ∃ pick : Fin n ↪ Fin m, ∀ i j, i ≠ j → pick j ∉ bad (pick i) := by
  classical
  let ban (e : Fin n × Fin n) (f : Fin n → Fin m) :=
    if e.1 = e.2 then ∅ else insert (f e.1) (bad (f e.1))
  obtain ⟨f,ok⟩ := avoidConstraints Prod.snd ban (b := b) (by
    intro e f; dsimp [ban]; split
    · simp
    · exact (Finset.card_insert_le ..).trans (bound _))
    (by intro e f g h; by_cases ne : e.1 = e.2
        · simp [ban,ne]
        · simp [ban,ne,h _ ne]) (by simpa [sq] using room)
  refine ⟨⟨f,?_⟩,?_⟩
  · intro i j eq
    by_contra ne
    have h := ok (i,j)
    simp [ban,ne,eq] at h
  · intro i j ne
    change f j ∉ bad (f i)
    exact fun h ↦ ok (i,j) (by simp [ban,ne,h])

private theorem selectTriples {n m b : ℕ} (bad : Fin m → Fin m → Finset (Fin m))
    (pos : 0 < b) (bound : ∀ i j, (bad i j).card ≤ b) (room : n^3*b < m) :
    ∃ pick : Fin n ↪ Fin m, ∀ i j k, i ≠ k → j ≠ k → i ≠ j → pick k ∉ bad (pick i) (pick j) := by
  classical
  let ban (e : (Fin n × Fin n) × Fin n) (f : Fin n → Fin m) : Finset (Fin m) :=
    if e.1.1 = e.2 ∨ e.1.2 = e.2 then ∅
    else if e.1.1 = e.1.2 then {f e.1.1} else bad (f e.1.1) (f e.1.2)
  obtain ⟨f,ok⟩ := avoidConstraints Prod.snd ban (b := b) (by
    intro e f; dsimp [ban]; split
    · simp
    · split
      · simpa using (show 1 ≤ b by omega)
      · exact bound ..) (by
    intro e f g h
    by_cases skip : e.1.1 = e.2 ∨ e.1.2 = e.2
    · simp [ban,skip]
    · simp [ban,skip,h _ (fun eq ↦ skip (Or.inl eq)), h _ (fun eq ↦ skip (Or.inr eq))])
    (by simpa [pow_succ,mul_assoc] using room)
  refine ⟨⟨f,?_⟩,?_⟩
  · intro i j eq
    by_contra ne
    have h := ok ((i,i),j)
    simp [ban,ne,eq] at h
  · intro i j k ik jk ij
    change f k ∉ bad (f i) (f j)
    exact fun h ↦ ok ((i,j),k) (by simpa [ban,ik,jk,ij] using h)

/-! ## Trimming routes away from protected vertices -/

private abbrev touches {G : Digraph V} (P : DirPath D) (Q : DirPath G) :=
  ∃ x ∈ P.verts, x ∈ Q.verts

private noncomputable def users {G : Digraph V} (P : Linkage D p) (Q : DirPath G) :=
  Finset.univ.filter fun i ↦ touches (P.paths i) Q

private theorem userMem {G : Digraph V} {P : Linkage D p} {Q : DirPath G} {i : Fin p}
    (h : touches (P.paths i) Q) : i ∈ users P Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

private noncomputable def heavy {G : Digraph V} (P : Linkage D p) (Q : Linkage G r) (δ : ℝ) :=
  Finset.univ.filter fun j ↦ δ * p ≤ ((users P (Q.paths j)).card : ℝ)

private theorem heavyCard {G : Digraph V} (P : Linkage D p) (Q : Linkage G r) (δ : ℝ) :
    (heavy P Q δ).card = heavyReferenceCount P Q δ := rfl

private theorem thinLight {n t : ℕ} (tpos : 0 < t) (enough : 2*n ≤ p)
    (cut : Fin t → Finset (Fin p))
    (light : ∀ i, ((cut i).card : ℝ) ≤ 1/(2*(t:ℝ))*p) :
    ∃ e : Fin n ↪ Fin p, ∀ i k, e k ∉ cut i := by
  classical
  have bd (i) : (cut i).card ≤ p/(2*t) := by
    apply Nat.le_div_iff_mul_le (by omega) |>.mpr
    have h := light i
    have h' : ((cut i).card : ℝ) ≤ p/(2*(t:ℝ)) := by simpa [div_eq_mul_inv,mul_comm] using h
    exact_mod_cast (le_div_iff₀ (show 0 < 2*(t:ℝ) by positivity)).mp h'
  let gone := Finset.univ.biUnion cut
  have size : gone.card ≤ t*(p/(2*t)) := by
    simpa using Finset.card_biUnion_le_card_mul Finset.univ cut (p/(2*t)) (fun i _ ↦ bd i)
  have half := Nat.div_mul_le_self p (2*t)
  have tw : p/(2*t)*(2*t) = 2*(t*(p/(2*t))) := by ring
  rw [tw] at half
  obtain ⟨e,he⟩ := take_labels (Finset.univ \ gone) (show n ≤ _ by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]; omega)
  exact ⟨e.toEmbedding, fun i k h ↦ (Finset.mem_sdiff.mp (he k)).2
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)⟩

private def onlyEnds (P : DirPath D) (M : Finset V) :=
  ∀ x ∈ P.verts, x ∈ M → x = P.start ∨ x = P.finish

private theorem betweenSites [DecidableEq V] (P : DirPath D) (S T : Finset V)
    (hs : P.start ∈ S) (ht : P.finish ∈ T) (_apart : Disjoint S T) :
    ∃ I : DirPath D, I.IsSubpath P ∧ I.start ∈ S ∧ I.finish ∈ T ∧ onlyEnds I (S ∪ T) := by
  obtain ⟨Q,sub,hq,hend,first⟩ := firstContact P T ⟨P.finish,finish_mem _,ht⟩
  obtain ⟨_,a,_,va,last⟩ := extremePositions Q (S : Set V) ⟨Q.start,start_mem _,hq ▸ hs⟩
  obtain ⟨b,hb⟩ := List.mem_iff_get.mp (finish_mem Q)
  have top : a ≤ b := by
    have h := end_last Q (List.get_mem Q.verts a)
    rw [← hb,pos_get,pos_get] at h
    exact h
  obtain ⟨I,sub',start,fin,mem⟩ := slice_exact Q a b top
  refine ⟨I,sub'.trans sub,start ▸ va,(fin.trans hb) ▸ hend,?_⟩
  intro x hx hst
  obtain ⟨inQ,ge,_⟩ := (mem x).mp hx
  rcases Finset.mem_union.mp hst with h | h
  · obtain ⟨k,rfl⟩ := List.mem_iff_get.mp inQ
    rw [pos_get] at ge
    have eq : k = a := le_antisymm (last k h).2 ge
    exact Or.inl (eq ▸ start.symm)
  · exact Or.inr ((first _ inQ h).trans (fin.trans hb).symm)

private theorem clipAnchors [DecidableEq V] {A : Finset V} (P : Linkage D p)
    (hs : P.starts ⊆ A) (ht : P.ends ⊆ A) (Q : Linkage D p)
    (sub : ∀ i, (Q.paths i).IsSubpath (P.paths i)) : AnchoredAt Q A := by
  have pref (i) := OuterReturns.slice (P.paths i) (start_mem _) ((sub i).sublist.subset (start_mem _))
    (start_first _ _)
  have suff (i) := OuterReturns.slice (P.paths i) ((sub i).sublist.subset (finish_mem _)) (finish_mem _)
    (end_last _ ((sub i).sublist.subset (finish_mem _)))
  choose L hL lS lT _ using pref
  choose R hR rS rT _ using suff
  let heads : Linkage D p := ⟨L,fun {i j} ne {v} hv hw ↦
    P.disjoint ne ((hL i).sublist.subset hv) ((hL j).sublist.subset hw)⟩
  let tails : Linkage D p := ⟨R,fun {i j} ne {v} hv hw ↦
    P.disjoint ne ((hR i).sublist.subset hv) ((hR j).sublist.subset hw)⟩
  exact ⟨⟨heads,(show heads.starts = P.starts from congrArg (Finset.univ.image ·) (funext lS)) ▸ hs,
    congrArg (Finset.univ.image ·) (funext lT)⟩,tails,congrArg (Finset.univ.image ·) (funext rS),
    (show tails.ends = P.ends from congrArg (Finset.univ.image ·) (funext rT)) ▸ ht⟩

private theorem clipFamily [DecidableEq V] {A M S T : Finset V} (P : Linkage D p)
    (sa : P.starts ⊆ A) (ta : P.ends ⊆ A) (hs : P.starts ⊆ S) (ht : P.ends ⊆ T)
    (apart : Disjoint S T) (cover : ∀ i x, x ∈ (P.paths i).verts → x ∈ M → x ∈ S ∪ T) :
    ∃ Q : Linkage D p, AnchoredAt Q A ∧ Q.starts ⊆ S ∧ Q.ends ⊆ T ∧ ∀ i, onlyEnds (Q.paths i) M := by
  choose I sub hS hT pure using fun i ↦ betweenSites (P.paths i) S T (hs (startMember P i))
    (ht (endMember P i)) apart
  let Q : Linkage D p := ⟨I,fun {i j} ne {v} hv hw ↦
    P.disjoint ne ((sub i).sublist.subset hv) ((sub j).sublist.subset hw)⟩
  refine ⟨Q,clipAnchors P sa ta Q sub,?_,?_,fun i x hx h ↦ pure i x hx
    (cover i x ((sub i).sublist.subset hx) h)⟩
  · rintro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact hS i
  · rintro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact hT i

private theorem routeOff [DecidableEq V] {A M : Finset V} {L : ℕ → ℕ} {t : ℕ}
    (routes : DisjointRouteSelection D A L) (ht : 1 ≤ t) (U : Fin t → Linkage D (L t))
    (anc : ∀ i, AnchoredAt (U i) A) (pure : ∀ i j, onlyEnds ((U i).paths j) M)
    (sep : ∀ i j, Disjoint (U i).starts (U j).ends) :
    ∃ R : Linkage D t, ∀ i, (R.paths i).start ∈ (U i).starts ∧
      (R.paths i).finish ∈ (U i).ends ∧ onlyEnds (R.paths i) M := by
  let G : Digraph V := ⟨fun x y ↦ ∃ i, (U i).arcGraph.Adj x y⟩
  have inc : G ≤ D := by rintro x y ⟨i,h⟩; exact arcs_le _ h
  obtain ⟨R,ends⟩ := routes t ht G inc _ U (fun i ↦ ⟨le_rfl,fun _ _ h ↦ ⟨i,h⟩,anc i⟩)
  refine ⟨liftFamily R inc,fun i ↦ ⟨(ends i).1,(ends i).2,?_⟩⟩
  intro x hx hm
  by_contra! middle
  let P := R.paths i
  change x ≠ P.start ∧ x ≠ P.finish at middle
  have zero : pos P x ≠ 0 := fun eq ↦ middle.1 ((List.idxOf_inj hx).mp (eq.trans (FenceTraversals.start_pos P).symm))
  have last : pos P x ≠ P.verts.length-1 := fun eq ↦ middle.2
    ((List.idxOf_inj hx).mp (eq.trans (FenceTraversals.finish_pos P).symm))
  have lim := List.idxOf_lt_length_of_mem (show x ∈ P.verts from hx)
  change pos P x < P.verts.length at lim
  have prev := List.isChain_iff_getElem.mp P.chain (pos P x-1) (by omega)
  have next := List.isChain_iff_getElem.mp P.chain (pos P x) (by omega)
  have pred : pos P x - 1 + 1 = pos P x := by omega
  obtain ⟨a,k,hk⟩ := prev
  obtain ⟨b,l,hl⟩ := next
  have p := arc_pos hk
  have q := arc_pos hl
  have ex : P.verts[pos P x] = x := lookup hx
  have ex' : P.verts[pos P x-1+1] = x := by simpa only [pred] using ex
  rw [ex'] at p
  rw [ex] at q
  have head := (pure b l x q.1 hm).resolve_right (by
    intro eq
    have last := end_last ((U b).paths l) q.2.1
    rw [q.2.2,eq] at last
    omega)
  have tail := (pure a k x p.2.1 hm).resolve_left (by
    intro eq
    have := FenceTraversals.start_pos ((U a).paths k)
    have he := congrArg (pos ((U a).paths k)) eq
    have hstep := p.2.2
    omega)
  exact Finset.disjoint_left.mp (sep b a) (head ▸ startMember _ l) (tail ▸ endMember _ k)

/-! ## Packing cycles through terminal blocks -/

/-- An ordered sample of terminals on one simple path. -/
private structure Track (D : Digraph V) (A : Finset V) (n : ℕ) where
  path : DirPath D
  index : Fin n ↪o Fin path.verts.length
  terminal : ∀ i, path.verts.get (index i) ∈ A

private theorem trackExists [DecidableEq V] {A : Finset V} {n : ℕ} (P : DirPath D)
    (onP : A ⊆ P.verts.toFinset) (room : n ≤ A.card) : Nonempty (Track D A n) := by
  classical
  let I := Finset.univ.filter fun i : Fin P.verts.length ↦ P.verts.get i ∈ A
  have cover : A ⊆ I.image P.verts.get := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (onP hx))
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  obtain ⟨e,he⟩ := take_labels I ((room.trans (Finset.card_le_card cover)).trans Finset.card_image_le)
  exact ⟨⟨P,e,fun i ↦ (Finset.mem_filter.mp (he i)).2⟩⟩

private structure Window (n : ℕ) where
  offset : ℕ
  width : ℕ
  pos : 0 < width
  fits : offset+width ≤ n

private def Window.idx {n} (w : Window n) (i : Fin w.width) : Fin n :=
  ⟨w.offset+i,by have := w.fits; omega⟩
private def Window.lo {n} (w : Window n) := w.idx ⟨0,w.pos⟩
private def Window.hi {n} (w : Window n) := w.idx ⟨w.width-1,by have := w.pos; omega⟩

namespace Track

variable [DecidableEq V] {A : Finset V} {n : ℕ} (F : Track D A n)
private def atIndex (i : Fin n) := F.path.verts.get (F.index i)

private theorem intervalSpec (w : Window n) :
    ∃ I : DirPath D, I.IsSubpath F.path ∧ I.start = F.atIndex w.lo ∧ I.finish = F.atIndex w.hi ∧
      ∀ x, x ∈ I.verts ↔ x ∈ F.path.verts ∧
        (F.index w.lo).val ≤ pos F.path x ∧ pos F.path x ≤ (F.index w.hi).val :=
  slice_exact _ _ _ (F.index.monotone (show w.lo ≤ w.hi by
    change w.offset+0 ≤ w.offset+(w.width-1); omega))

private noncomputable def block (w : Window n) := (F.intervalSpec w).choose

private theorem blockSpec (w : Window n) :
    (F.block w).IsSubpath F.path ∧ (F.block w).start = F.atIndex w.lo ∧
    (F.block w).finish = F.atIndex w.hi ∧ ∀ x, x ∈ (F.block w).verts ↔ x ∈ F.path.verts ∧
      (F.index w.lo).val ≤ pos F.path x ∧ pos F.path x ≤ (F.index w.hi).val :=
  (F.intervalSpec w).choose_spec

private def labels (w : Window n) := values fun i ↦ F.atIndex (w.idx i)

private theorem labelsCard (w : Window n) : (F.labels w).card = w.width := by
  apply values_card
  intro i j eq
  have e := F.path.nodup.get_inj_iff.mp eq
  have b := congrArg Fin.val (F.index.injective e)
  exact Fin.ext (Nat.add_left_cancel b)

private theorem labelsMem (w : Window n) : F.labels w ⊆ A ∩ (F.block w).verts.toFinset := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_inter.mpr ⟨F.terminal _,List.mem_toFinset.mpr (((F.blockSpec w).2.2.2 _).mpr ?_)⟩
  refine ⟨List.get_mem ..,?_,?_⟩ <;> rw [show pos F.path (F.atIndex (w.idx i)) = _ from pos_get ..]
  · apply F.index.monotone
    change w.offset+0 ≤ w.offset+i; omega
  · apply F.index.monotone
    change w.offset+i.val ≤ w.offset+(w.width-1); omega

private theorem blockMono {v w : Window n} (left : w.offset ≤ v.offset)
    (right : v.offset+v.width ≤ w.offset+w.width) : (F.block v).verts ⊆ (F.block w).verts := by
  intro x hx
  obtain ⟨h,a,b⟩ := ((F.blockSpec v).2.2.2 x).mp hx
  have lo : w.lo ≤ v.lo := by change w.offset+0 ≤ v.offset+0; omega
  have hi : v.hi ≤ w.hi := by
    change v.offset+(v.width-1) ≤ w.offset+(w.width-1)
    have := v.pos; have := w.pos; omega
  exact ((F.blockSpec w).2.2.2 x).mpr ⟨h,(show (F.index w.lo).val ≤ (F.index v.lo).val from F.index.monotone lo).trans a,
    b.trans (show (F.index v.hi).val ≤ (F.index w.hi).val from F.index.monotone hi)⟩

private theorem blockBefore {v w : Window n} (before : v.offset+v.width ≤ w.offset)
    {x y : V} (hx : x ∈ (F.block v).verts) (hy : y ∈ (F.block w).verts) :
    pos F.path x < pos F.path y := by
  have lt : v.hi < w.lo := by
    change v.offset+(v.width-1) < w.offset+0; have := v.pos; omega
  exact lt_of_le_of_lt (((F.blockSpec v).2.2.2 x).mp hx).2.2
    (lt_of_lt_of_le (F.index.strictMono lt) (((F.blockSpec w).2.2.2 y).mp hy).2.1)

private noncomputable def blockFamily {t : ℕ} (ws : Fin t → Window n)
    (ord : ∀ i j, i < j → (ws i).offset + (ws i).width ≤ (ws j).offset) : Linkage D t where
  paths i := F.block (ws i)
  disjoint := by
    intro i j ne x hx hy
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact (lt_irrefl _) (F.blockBefore (ord i j lt) hx hy)
    · exact (lt_irrefl _) (F.blockBefore (ord j i lt) hy hx)
end Track

private theorem anchoredTerminals [DecidableEq V] {A : Finset V} (P : Linkage D p)
    (hs : P.starts ⊆ A) (ht : P.ends ⊆ A) : AnchoredAt P A := by
  let single (f : Fin p → V) (inj : Function.Injective f) : Linkage D p :=
    ⟨fun i ↦ point D (f i), by
      intro i j ne x h g
      exact ne (inj ((List.mem_singleton.mp h).symm.trans (List.mem_singleton.mp g)))⟩
  exact ⟨⟨single _ (starts_inj P),hs,rfl⟩,single _ (ends_inj P),rfl,ht⟩

private theorem exactLink [DecidableEq V] {A S T : Finset V} (well : WellLinked D A)
    (hs : S ⊆ A) (ht : T ⊆ A) (cs : S.card = p) (ct : T.card = p) :
    ∃ U : Linkage D p, U.starts = S ∧ U.ends = T := by
  subst p
  exact well S T hs ht ct.symm

private theorem endpointSubset [DecidableEq V] (U : Linkage D p) {S T : Finset V}
    (hs : ∀ i, (U.paths i).start ∈ S) (ht : ∀ i, (U.paths i).finish ∈ T) :
    U.starts ⊆ S ∧ U.ends ⊆ T := by
  constructor <;> intro x h <;> obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  · exact hs i
  · exact ht i

private noncomputable def byIndex {ι : Type*} [Fintype ι] (Q : ι → DirPath D)
    (dis : Pairwise fun i j ↦ (Q i).verts.Disjoint (Q j).verts) : Linkage D (Fintype.card ι) :=
  ⟨fun i ↦ Q ((Fintype.equivFin ι).symm i),fun _ _ ne ↦ dis ((Fintype.equivFin ι).symm.injective.ne ne)⟩

private theorem around [DecidableEq V] {A : Finset V} (rr : IntersectionRerouting D A z K)
    {δ : ℝ} (hd : 0 < δ) (le : δ ≤ 1) (hp : 2*(z:ℝ)/δ ≤ p)
    {ι : Type*} [Fintype ι] (Q : ι → DirPath D) (dis : Pairwise fun i j ↦ (Q i).verts.Disjoint (Q j).verts)
    (anc : AnchoredAt (byIndex Q dis) A) (U : Linkage D p) :
    ∃ (P : Linkage D p) (E : Finset ι), P.starts = U.starts ∧ P.ends = U.ends ∧
      E.card < intersectionBound z K p δ ∧ ∀ i, i ∉ E → ((users P (Q i)).card : ℝ) < δ*p := by
  classical
  let L := byIndex Q dis
  obtain ⟨P,hS,hT,_,bound⟩ := rr δ p _ hd le hp D le_rfl L U (arcs_le L) anc
  let e := Fintype.equivFin ι
  let E := (heavy P L δ).map e.symm.toEmbedding
  refine ⟨P,E,hS,hT,by simpa [E,heavyCard] using bound,?_⟩
  intro i h
  apply lt_of_not_ge
  intro many
  apply h
  apply Finset.mem_map_equiv.mpr
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  simpa only [L,byIndex,e,Equiv.symm_symm,Equiv.symm_apply_apply] using! many

private structure CycleBlocks (D : Digraph V) [DecidableEq V] (A : Finset V) (s b p a : ℕ) where
  line : Linkage D s
  middle : Fin s → Linkage D (b+1)
  onLine : ∀ i j, ((middle i).paths j).verts ⊆ (line.paths i).verts
  lineTerm : ∀ i, (line.paths i).start ∈ A ∧ (line.paths i).finish ∈ A
  midTerm : ∀ i j, ((middle i).paths j).start ∈ A ∧ ((middle i).paths j).finish ∈ A
  early : Fin s → Finset V
  late : Fin s → Finset V
  ends : ∀ i, early i ⊆ A ∧ late i ⊆ A ∧ (early i).card = p ∧ (late i).card = p
  before : Fin s → Fin (b+1) → Finset V
  after : Fin s → Fin (b+1) → Finset V
  sides : ∀ i j, early i ⊆ before i j ∧ late i ⊆ after i j ∧ Disjoint (before i j) (after i j)
  inside : ∀ i j, before i j ∪ after i j ⊆ (line.paths i).verts.toFinset
  split : ∀ i j x, x ∈ (line.paths i).verts → x ∉ ((middle i).paths j).verts → x ∈ before i j ∪ after i j
  span : ∀ i j, ∀ x ∈ before i j, ∀ y ∈ after i j, ∃ P : DirPath D,
    P.start = x ∧ P.finish = y ∧ P.verts ⊆ (line.paths i).verts ∧ a ≤ (A ∩ P.verts.toFinset).card

private theorem blocksExist [DecidableEq V] {A : Finset V} {s b a : ℕ} (pa : 0 < p) (aa : 0 < a)
    (P : DirPath D) (onPath : A ⊆ P.verts.toFinset) (room : s*(2*p+(b+1)*a) ≤ A.card) :
    Nonempty (CycleBlocks D A s b p a) := by
  classical
  let w := 2*p+(b+1)*a
  obtain ⟨F⟩ := trackExists P onPath room
  let start (i : Fin s) := i.val*w
  have top (i : Fin s) : start i + w ≤ s*w := by
    simpa [start,Nat.succ_mul] using Nat.mul_le_mul_right w i.isLt
  let outer (i : Fin s) : Window (s*w) := ⟨start i,w,by dsimp [w]; omega,top i⟩
  let front (i : Fin s) : Window (s*w) := ⟨start i,p,pa,by have := top i; dsimp [w] at *; omega⟩
  let rear (i : Fin s) : Window (s*w) := ⟨start i+p+(b+1)*a,p,pa,by have := top i; dsimp [w] at *; omega⟩
  have endMid (i : Fin s) (j : Fin (b+1)) : start i+p+j.val*a+a ≤ start i+p+(b+1)*a := by
    have h := Nat.mul_le_mul_right a j.isLt
    rw [Nat.succ_mul] at h
    omega
  let mid (i : Fin s) (j : Fin (b+1)) : Window (s*w) := ⟨start i+p+j.val*a,a,aa,by
    have := top i; have := endMid i j; dsimp [w] at *; omega⟩
  let line := F.blockFamily outer (by
    intro i j lt; change i.val*w+w ≤ j.val*w; simpa [Nat.succ_mul] using Nat.mul_le_mul_right w lt)
  let middle i := F.blockFamily (mid i) (by
    intro j k lt; change start i+p+j.val*a+a ≤ start i+p+k.val*a
    have h := Nat.mul_le_mul_right a lt; rw [Nat.succ_mul] at h; omega)
  have sub (i j) := F.blockMono (v := mid i j) (w := outer i)
    (show start i ≤ start i+p+j.val*a by omega) (by
      change start i+p+j.val*a+a ≤ start i+w; have := endMid i j; dsimp [w]; omega)
  let before (i j) := (line.paths i).verts.toFinset.filter (fun x ↦
    pos F.path x < (F.index (mid i j).lo).val)
  let after (i j) := (line.paths i).verts.toFinset.filter (fun x ↦
    (F.index (mid i j).hi).val < pos F.path x)
  have on (u : Window (s*w)) : (F.block u).start ∈ A ∧ (F.block u).finish ∈ A :=
    ⟨(F.blockSpec u).2.1 ▸ F.terminal _,(F.blockSpec u).2.2.1 ▸ F.terminal _⟩
  refine ⟨⟨line,middle,sub,fun i ↦ on (outer i),fun i j ↦ on (mid i j),
    fun i ↦ F.labels (front i),fun i ↦ F.labels (rear i),fun i ↦
    ⟨(F.labelsMem _).trans Finset.inter_subset_left,(F.labelsMem _).trans Finset.inter_subset_left,
     F.labelsCard _,F.labelsCard _⟩,before,after,?_,?_,?_,?_⟩⟩
  · intro i j
    have ends := F.blockSpec (mid i j)
    have le : (F.index (mid i j).lo).val ≤ (F.index (mid i j).hi).val :=
      F.index.monotone (show (mid i j).lo ≤ (mid i j).hi by
        change _+0 ≤ _+(a-1); omega)
    refine ⟨?_,?_,Finset.disjoint_left.mpr (fun x h k ↦ by
      have := (Finset.mem_filter.mp h).2; have := (Finset.mem_filter.mp k).2; omega)⟩
    · intro x hx
      have m := List.mem_toFinset.mp (Finset.mem_inter.mp (F.labelsMem _ hx)).2
      have sub := F.blockMono (v := front i) (w := outer i) le_rfl
        (by change start i+p ≤ start i+w; dsimp [w]; omega)
      have lt := F.blockBefore (v := front i) (w := mid i j) (by change start i+p ≤ start i+p+j.val*a; omega)
        m (start_mem _)
      rw [ends.2.1] at lt
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (sub m),by simpa only [Track.atIndex,pos_get] using lt⟩
    · intro x hx
      have m := List.mem_toFinset.mp (Finset.mem_inter.mp (F.labelsMem _ hx)).2
      have sub := F.blockMono (v := rear i) (w := outer i) (by change start i ≤ start i+p+_; omega)
        (by change start i+p+_+p ≤ start i+w; dsimp [w]; omega)
      have lt := F.blockBefore (v := mid i j) (w := rear i) (endMid i j : (mid i j).offset+(mid i j).width ≤ (rear i).offset)
        (finish_mem _) m
      rw [ends.2.2.1] at lt
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (sub m),by simpa only [Track.atIndex,pos_get] using lt⟩
  · intro i j
    exact Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  · intro i j x hx hnot
    have inF := (F.blockSpec (outer i)).1.sublist.subset hx
    by_cases low : pos F.path x < (F.index (mid i j).lo).val
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,low⟩)
    apply Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,?_⟩)
    exact lt_of_not_ge (fun hi ↦ hnot (((F.blockSpec (mid i j)).2.2.2 x).mpr ⟨inF,le_of_not_gt low,hi⟩))
  · intro i j x hx y hy
    obtain ⟨mx,lx⟩ := Finset.mem_filter.mp hx
    obtain ⟨my,ly⟩ := Finset.mem_filter.mp hy
    have bounds := (F.blockSpec (mid i j)).2.2.2
    have mem (v) (hv : v ∈ (F.block (mid i j)).verts) := (bounds v).mp hv
    have ⟨_,lo,hi⟩ := mem _ (start_mem _)
    have ox := ((F.blockSpec (outer i)).2.2.2 x).mp (List.mem_toFinset.mp mx)
    have oy := ((F.blockSpec (outer i)).2.2.2 y).mp (List.mem_toFinset.mp my)
    obtain ⟨J,_,hs,ht,verts⟩ := OuterReturns.slice F.path ox.1 oy.1 (lx.le.trans (lo.trans (hi.trans ly.le)))
    refine ⟨J,hs,ht,fun z hz ↦ ((F.blockSpec (outer i)).2.2.2 z).mpr
      ⟨((verts z).mp hz).1,ox.2.1.trans ((verts z).mp hz).2.1,((verts z).mp hz).2.2.trans oy.2.2⟩,?_⟩
    rw [← show (F.labels (mid i j)).card = a from F.labelsCard _]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨za,zm⟩ := Finset.mem_inter.mp (F.labelsMem _ hz)
    obtain ⟨inF,l,h⟩ := mem z (List.mem_toFinset.mp zm)
    exact Finset.mem_inter.mpr ⟨za,List.mem_toFinset.mpr ((verts z).mpr ⟨inF,lx.le.trans l,h.trans ly.le⟩)⟩

private theorem interiorNe (P : DirPath D) {v} (hv : v ∈ P.verts.tail.dropLast) :
    v ≠ P.start ∧ v ≠ P.finish := by
  have len : 2 ≤ P.verts.length := by
    have := List.length_pos_iff.mpr (List.ne_nil_of_mem hv)
    simp only [List.length_dropLast,List.length_tail] at this
    omega
  have nd := (congrArg List.Nodup (path_frame P len)).mp P.nodup
  exact ⟨fun eq ↦ nd.notMem (List.mem_append_left _ (eq ▸ hv)),fun eq ↦
    (List.nodup_append'.mp nd.tail).2.2 hv (List.mem_singleton.mpr eq)⟩

private theorem closeAlong (I R : DirPath D) (s : I.start = R.finish) (t : I.finish = R.start)
    (ne : R.start ≠ R.finish) (clear : I.verts.Disjoint R.verts.tail.dropLast) :
    ∃ C : DirPath D, C.verts = I.verts ++ R.verts.tail.dropLast ∧ D.Adj C.finish C.start := by
  let W := join I.toDirWalk R.toDirWalk t
  have len := length_of_ne ne
  have tail : R.verts.tail ≠ [] := List.length_pos_iff.mp (by rw [List.length_tail]; omega)
  have rep : W.verts.dropLast = I.verts ++ R.verts.tail.dropLast :=
    List.dropLast_append_of_ne_nil tail
  have non : W.verts.dropLast ≠ [] := by rw [rep]; simp [I.nonempty]
  have nd : W.verts.dropLast.Nodup := by
    rw [rep]
    exact List.nodup_append'.mpr ⟨I.nodup,R.nodup.tail.sublist (List.dropLast_sublist _),clear⟩
  let C : DirPath D := ⟨⟨W.verts.dropLast,non,W.chain.dropLast⟩,nd⟩
  have head : C.start = I.start := by
    change (W.verts.dropLast).head _ = I.verts.head _
    simp only [rep,List.head_append_of_ne_nil I.nonempty]
  have h := W.chain.rel_getLast_dropLast non
  change D.Adj C.finish W.finish at h
  refine ⟨C,rep,?_⟩
  exact (show W.finish = C.start from (join_finish t).trans (head.trans s).symm) ▸ h

private theorem chooseMiddle [Fintype V] [DecidableEq V] {A : Finset V} {s a : ℕ} {δ : ℝ}
    (hd : 0 < δ) (le : δ ≤ 1) (hp : 2*(z:ℝ)/δ ≤ p)
    (F : CycleBlocks D A s (intersectionBound z K p δ) p a)
    (well : WellLinked D A) (rr : IntersectionRerouting D A z K) (i : Fin s) :
    ∃ (U : Linkage D p) (bad : Finset (Fin s)) (j : Fin (intersectionBound z K p δ+1)),
      U.starts = F.late i ∧ U.ends = F.early i ∧ bad.card < intersectionBound z K p δ ∧
      ((users U ((F.middle i).paths j)).card : ℝ) < δ*p ∧
      ∀ k, k ≠ i → k ∉ bad → ((users U (F.line.paths k)).card : ℝ) < δ*p := by
  classical
  let b := intersectionBound z K p δ
  let Y := {k : Fin s // k ≠ i} ⊕ Fin (b+1)
  let path : Y → DirPath D := Sum.elim (fun k ↦ F.line.paths k.val) (F.middle i).paths
  have dis : Pairwise fun j k ↦ (path j).verts.Disjoint (path k).verts := by
    intro j k ne
    cases j with
    | inl j =>
      cases k with
      | inl k => exact F.line.disjoint (fun h ↦ ne (congrArg _ (Subtype.ext h)))
      | inr k => exact fun {x} hx hy ↦ F.line.disjoint j.property hx (F.onLine i k hy)
    | inr j =>
      cases k with
      | inl k => exact fun {x} hx hy ↦ F.line.disjoint k.property hy (F.onLine i j hx)
      | inr k => exact (F.middle i).disjoint (fun h ↦ ne (congrArg _ h))
  have term (y : Y) : (path y).start ∈ A ∧ (path y).finish ∈ A := by
    cases y with
    | inl k => exact F.lineTerm _
    | inr k => exact F.midTerm _ _
  have h := endpointSubset (byIndex path dis) (fun j ↦ (term ((Fintype.equivFin Y).symm j)).1)
    (fun j ↦ (term ((Fintype.equivFin Y).symm j)).2)
  obtain ⟨P,hS,hT⟩ := exactLink well (F.ends i).2.1 (F.ends i).1 (F.ends i).2.2.2 (F.ends i).2.2.1
  obtain ⟨U,E,eS,eT,size,ok⟩ := around rr hd le hp path dis (anchoredTerminals _ h.1 h.2) P
  have fresh : ∃ j : Fin (b+1), Sum.inr j ∉ E := by
    by_contra! all
    have inc : (Finset.univ : Finset (Fin (b+1))).image (Sum.inr : Fin (b+1) → Y) ⊆ E :=
      Finset.image_subset_iff.mpr fun j _ ↦ all j
    have card := Finset.card_le_card inc
    rw [Finset.card_image_of_injective _ Sum.inr_injective,Finset.card_univ,Fintype.card_fin] at card
    change E.card < b at size
    omega
  obtain ⟨j,hj⟩ := fresh
  let label : Y → Fin s := Sum.elim Subtype.val (fun _ ↦ i)
  refine ⟨U,E.image label,j,eS.trans hS,eT.trans hT,Finset.card_image_le.trans_lt size,
    ok (.inr j) hj,fun k ne away ↦ ok (.inl ⟨k,ne⟩) (fun h ↦ away ?_)⟩
  exact Finset.mem_image.mpr ⟨.inl ⟨k,ne⟩,h,rfl⟩

theorem disjointTerminalCycles [Fintype V] [DecidableEq V] {A : Finset V} {L : ℕ → ℕ}
    (hz : 1 ≤ z) (well : WellLinked D A) (rr : IntersectionRerouting D A z K)
    (routes : DisjointRouteSelection D A L) : DisjointTerminalCycles D A z K L := by
  classical
  intro c a hc ha δ p s hp hn b room size path
  have hd : 0 < δ := by dsimp [δ]; positivity
  have le : δ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(c:ℝ))).mpr
    exact_mod_cast (show 1 ≤ 1*(2*c) by omega)
  have hpp : 0 < (p : ℝ) := lt_of_lt_of_le (by positivity) hp
  obtain ⟨P,onP⟩ := path
  obtain ⟨F⟩ := blocksExist (by exact_mod_cast hpp) ha P onP size
  choose U bad mark start finish few inner foreign using chooseMiddle hd le hp F well rr
  obtain ⟨pick,avoid⟩ := selectPairs (n := c) bad few (show c^2*b < s by omega)
  let line := subfamily F.line pick
  let M := Finset.univ.biUnion fun i ↦ (line.paths i).verts.toFinset
  have inM (i : Fin c) {x} (h : x ∈ (line.paths i).verts) : x ∈ M :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr h⟩
  let early (i : Fin c) := F.before (pick i) (mark (pick i))
  let late (i : Fin c) := F.after (pick i) (mark (pick i))
  have onLine (i : Fin c) {x} (h : x ∈ early i ∪ late i) : x ∈ (line.paths i).verts :=
    List.mem_toFinset.mp (F.inside _ _ h)
  have families (i : Fin c) : ∃ Q : Linkage D (L c), AnchoredAt Q A ∧ Q.starts ⊆ late i ∧
      Q.ends ⊆ early i ∧ ∀ j, onlyEnds (Q.paths j) M := by
    let u := U (pick i)
    let cut (k : Fin c) := if k = i then users u ((F.middle (pick i)).paths (mark (pick i)))
      else users u (line.paths k)
    have light (k) : ((cut k).card : ℝ) ≤ δ*p := by
      dsimp only [cut]; split
      · exact (inner _).le
      · rename_i ne
        exact (foreign _ _ (pick.injective.ne ne) (avoid i k (Ne.symm ne))).le
    obtain ⟨e,he⟩ := thinLight hc hn cut light
    let R := subfamily u e
    have rs : R.starts ⊆ F.late (pick i) := (subEndpoints u e).1.trans (start _).le
    have rt : R.ends ⊆ F.early (pick i) := (subEndpoints u e).2.trans (finish _).le
    have sides := F.sides (pick i) (mark (pick i))
    apply clipFamily R (rs.trans (F.ends _).2.1) (rt.trans (F.ends _).1)
      (rs.trans sides.2.1) (rt.trans sides.1) sides.2.2.symm
    intro j x hx hm
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hm
    have mem := List.mem_toFinset.mp hk
    by_cases eq : k = i
    · subst k
      rw [Finset.union_comm]
      apply F.split _ _ x mem
      intro h
      apply he i j
      simp only [cut,ite_true]
      exact userMem ⟨x,hx,h⟩
    · exfalso
      apply he k j
      rw [show cut k = users u (line.paths k) by simp [cut,eq]]
      exact userMem ⟨x,hx,mem⟩
  choose Q anc qs qt pure using families
  have sep (i j) : Disjoint (Q i).starts (Q j).ends := by
    apply Finset.disjoint_left.mpr
    intro x hs he
    by_cases eq : i = j
    · subst j; exact Finset.disjoint_left.mp (F.sides _ _).2.2 (qt _ he) (qs _ hs)
    · exact line.disjoint eq (onLine _ (Finset.mem_union_right _ (qs _ hs)))
        (onLine _ (Finset.mem_union_left _ (qt _ he)))
  obtain ⟨R,ends⟩ := routeOff routes hc Q anc pure sep
  have make (i : Fin c) : ∃ I : DirPath D, I.start = (R.paths i).finish ∧
      I.finish = (R.paths i).start ∧ I.verts ⊆ (line.paths i).verts ∧ a ≤ (A ∩ I.verts.toFinset).card :=
    F.span _ _ _ (qt _ (ends i).2.1) _ (qs _ (ends i).1)
  choose I src dst sub rich using make
  have clear (i : Fin c) {x} (h : x ∈ (R.paths i).verts.tail.dropLast) : x ∉ M := by
    obtain ⟨ns,nt⟩ := interiorNe (R.paths i) h
    exact fun hm ↦ ((ends i).2.2 x (List.mem_of_mem_tail (List.mem_of_mem_dropLast h)) hm).elim ns nt
  have ne (i : Fin c) : (R.paths i).start ≠ (R.paths i).finish :=
    fun eq ↦ Finset.disjoint_left.mp (sep i i) (ends i).1 (eq ▸ (ends i).2.1)
  choose C rep close using fun i ↦ closeAlong (I i) (R.paths i) (src i) (dst i) (ne i)
    (fun {x} hx hr ↦ clear _ hr (inM _ (sub _ hx)))
  have dis : Pairwise fun i j ↦ (C i).verts.Disjoint (C j).verts := by
    intro i j diff x hx hy
    rw [rep] at hx hy
    rcases List.mem_append.mp hx with h | h <;> rcases List.mem_append.mp hy with k | k
    · exact line.disjoint diff (sub _ h) (sub _ k)
    · exact clear _ k (inM _ (sub _ h))
    · exact clear _ h (inM _ (sub _ k))
    · exact R.disjoint diff (List.mem_of_mem_tail (List.mem_of_mem_dropLast h))
        (List.mem_of_mem_tail (List.mem_of_mem_dropLast k))
  refine ⟨⟨C,dis⟩,fun i ↦ ⟨close i,(rich i).trans (Finset.card_le_card ?_)⟩⟩
  apply Finset.inter_subset_inter_left
  intro x hx
  change x ∈ (C i).verts.toFinset
  rw [rep,List.mem_toFinset]
  exact List.mem_append_left _ (List.mem_toFinset.mp hx)

/-! ## Disjoint connections between carrier cycles -/

private theorem rotateStart (C : DirPath D) (close : D.Adj C.finish C.start) {x : V}
    (hx : x ∈ C.verts) : ∃ P : DirPath D, P.start = x ∧ P.verts <:+: C.verts ++ C.verts ∧
      ∀ y, y ∈ P.verts ↔ y ∈ C.verts := by
  change D.Adj (C.verts.getLast _) (C.verts.head _) at close
  have ch := C.chain.append C.chain (by
    simpa only [List.getLast?_eq_some_getLast C.nonempty,List.head?_eq_some_head C.nonempty,
      Option.mem_some_iff,forall_eq'] using close)
  obtain ⟨a,b,rep⟩ := List.append_of_mem hx
  let l := (x::b)++a
  have sub : l <:+: C.verts++C.verts := ⟨a,x::b,by simp [l,rep,List.append_assoc]⟩
  have nd : l.Nodup := List.nodup_append_comm.mp (rep ▸ C.nodup)
  let P : DirPath D := ⟨⟨l,by simp [l],ch.infix sub⟩,nd⟩
  refine ⟨P,rfl,sub,fun y ↦ ?_⟩
  change y ∈ l ↔ y ∈ C.verts
  rw [rep,List.mem_append,List.mem_append,or_comm]

private theorem onCycle [DecidableEq V] (C : DirPath D) (close : D.Adj C.finish C.start)
    {x y : V} (hx : x ∈ C.verts) (hy : y ∈ C.verts) :
    ∃ P : DirPath D, P.start = x ∧ P.finish = y ∧ P.verts ⊆ C.verts := by
  obtain ⟨I,hs,_,mem⟩ := rotateStart C close hx
  obtain ⟨P,sub,ps,pt,_⟩ := OuterReturns.slice I (start_mem _) ((mem y).mpr hy) (start_first I y)
  exact ⟨P,ps.trans hs,pt,fun v hv ↦ (mem v).mp (sub.sublist.subset hv)⟩

private theorem cycleAnchors [DecidableEq V] {c : ℕ} {A : Finset V} (C : Linkage D c)
    (rich : TerminalRichCycles C A p) (pos : 0 < p) : AnchoredAt C A := by
  choose v hv using fun i ↦ Finset.card_pos.mp (pos.trans_le (rich i).2)
  have term (i) := Finset.mem_inter.mp (hv i)
  choose H sh eh hsub using fun i ↦ onCycle (C.paths i) (rich i).1
    (List.mem_toFinset.mp (term i).2) (start_mem _)
  choose T st et tsub using fun i ↦ onCycle (C.paths i) (rich i).1
    (finish_mem _) (List.mem_toFinset.mp (term i).2)
  let head : Linkage D c := ⟨H,fun {i j} ne {x} a b ↦ C.disjoint ne (hsub i a) (hsub j b)⟩
  let tail : Linkage D c := ⟨T,fun {i j} ne {x} a b ↦ C.disjoint ne (tsub i a) (tsub j b)⟩
  refine ⟨⟨head,?_,congrArg (Finset.univ.image ·) (funext eh)⟩,
    tail,congrArg (Finset.univ.image ·) (funext st),?_⟩
  · intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact sh i ▸ (term i).1
  · intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact et i ▸ (term i).1

private def endpoints [DecidableEq V] (U : Linkage D p) := U.starts ∪ U.ends

/-- Select paths one family at a time. Each previously selected path forbids two endpoints. -/
private theorem separateFamilies [DecidableEq V] {m N : ℕ} (t : ℕ) (U : Fin t → Linkage D N)
    (room : (2*t+1)*m ≤ N) :
    ∃ f : Fin t → Fin m ↪ Fin N, Pairwise fun i j ↦
      Disjoint (endpoints (subfamily (U i) (f i))) (endpoints (subfamily (U j) (f j))) := by
  classical
  induction t with
  | zero => exact ⟨Fin.elim0,fun i ↦ i.elim0⟩
  | succ t ih =>
    have space : (2*t+1)*m ≤ N := (Nat.mul_le_mul_right m (by omega)).trans room
    obtain ⟨f,old⟩ := ih (fun i ↦ U i.succ) space
    let used (i : Fin t) := endpoints (subfamily (U i.succ) (f i))
    let X := Finset.univ.biUnion used
    have bound : X.card ≤ t*(2*m) := by
      apply le_trans (Finset.card_biUnion_le_card_mul _ _ (2*m) (fun i _ ↦
        (Finset.card_union_le ..).trans (by simp [Linkage.card_starts,Linkage.card_ends,two_mul])))
      simp
    let dirty := Finset.univ.filter fun j ↦ ¬ ((U 0).paths j).toDirWalk.Avoids X
    have loss : dirty.card ≤ X.card := bad_paths _ _
    obtain ⟨e,he⟩ := take_labels (Finset.univ \ dirty) (show m ≤ _ by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
      have poly : (2*(t+1)+1)*m = t*(2*m)+m+2*m := by ring
      omega)
    have fresh (i) : ((U 0).paths (e i)).toDirWalk.Avoids X :=
      Classical.byContradiction fun no ↦ (Finset.mem_sdiff.mp (he i)).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩)
    have clean : Disjoint (endpoints (subfamily (U 0) e.toEmbedding)) X := by
      apply Finset.disjoint_left.mpr
      intro x hx
      rcases Finset.mem_union.mp hx with h | h <;> obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      · exact fresh i _ (start_mem _)
      · exact fresh i _ (finish_mem _)
    have apart (j) : Disjoint (endpoints (subfamily (U 0) e.toEmbedding)) (used j) :=
      clean.mono_right (Finset.subset_biUnion_of_mem used (Finset.mem_univ j))
    refine ⟨Fin.cons e.toEmbedding f,?_⟩
    intro i j ne
    refine Fin.cases ?_ (fun a ↦ ?_) i j ne
    · intro j; exact Fin.cases (fun h ↦ (h rfl).elim) (fun b _ ↦ apart b) j
    · intro j; exact Fin.cases (fun _ ↦ (apart a).symm)
        (fun b diff ↦ old (fun eq ↦ diff (congrArg Fin.succ eq))) j

private structure Connections {c : ℕ} (q : ℕ) (C : Linkage D c) where
  pick : WallVert q ↪ Fin c
  route : WallArc q → DirPath D
  disjoint : Pairwise fun e f ↦ (route e).verts.Disjoint (route f).verts
  src : ∀ e, (route e).start ∈ (C.paths (pick e.val.1)).verts
  dst : ∀ e, (route e).finish ∈ (C.paths (pick e.val.2)).verts
  clear : ∀ e i, (route e).verts.tail.dropLast.Disjoint (C.paths (pick i)).verts

private theorem wallSizes {q : ℕ} (hq : 2 ≤ q) :
    0 < Fintype.card (WallVert q) ∧ 0 < Fintype.card (WallArc q) := by
  let u : Fin q × Fin (2*q) := (⟨0,by omega⟩,⟨0,by omega⟩)
  let v : Fin q × Fin (2*q) := (⟨0,by omega⟩,⟨1,by omega⟩)
  have edge : (CylindricalWall q).Adj (outNail u) (inNail v) :=
    Or.inr ⟨Or.inl ⟨rfl,(Nat.mod_eq_of_lt (by change 1 < 2*q; omega)).symm⟩,rfl,rfl⟩
  exact ⟨Fintype.card_pos_iff.mpr ⟨inNail u⟩,Fintype.card_pos_iff.mpr ⟨⟨(outNail u,inNail v),edge⟩⟩⟩

private theorem connectCycles [Fintype V] [DecidableEq V] {A : Finset V} {L : ℕ → ℕ}
    (hz : 1 ≤ z) (well : WellLinked D A) (rr : IntersectionRerouting D A z K)
    (routes : DisjointRouteSelection D A L) (q : ℕ) (hq : 2 ≤ q) :
    let v := Fintype.card (WallVert q)
    let e := Fintype.card (WallArc q)
    let δ := 1/(2*(v:ℝ))
    ∀ p c : ℕ, 2*(z:ℝ)/δ ≤ p → 2*(2*e+1)*L e ≤ p →
      v + v^3*intersectionBound z K p δ < c →
      ∀ C : Linkage D c, TerminalRichCycles C A p → Nonempty (Connections q C) := by
  classical
  intro v e δ p c hp size room C rich
  obtain ⟨vpos,epos⟩ := wallSizes hq
  change 0 < v at vpos
  change 0 < e at epos
  have hd : 0 < δ := by dsimp only [δ]; positivity
  have le : δ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(v:ℝ))).mpr
    exact_mod_cast (show 1 ≤ 1*(2*v) by omega)
  have pp : 0 < p := by exact_mod_cast (lt_of_lt_of_le (by positivity) hp : 0 < (p:ℝ))
  have anc := cycleAnchors C rich pp
  choose T sub card using fun i ↦ Finset.exists_subset_card_eq (rich i).2
  have inA (i) : T i ⊆ A := (sub i).trans Finset.inter_subset_left
  have onC (i) : T i ⊆ (C.paths i).verts.toFinset := (sub i).trans Finset.inter_subset_right
  have families (i j) : ∃ (P : Linkage D p) (B : Finset (Fin c)), P.starts = T i ∧ P.ends = T j ∧
      B.card < intersectionBound z K p δ ∧ ∀ k, k ∉ B → ((users P (C.paths k)).card : ℝ) < δ*p := by
    obtain ⟨U,hs,ht⟩ := exactLink well (inA i) (inA j) (card i) (card j)
    obtain ⟨P,a,b,_,bound⟩ := rr δ p c hd le hp D le_rfl C U (arcs_le C) anc
    exact ⟨P,heavy P C δ,a.trans hs,b.trans ht,bound,fun k hk ↦ lt_of_not_ge
      (fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))⟩
  choose P B starts ends few light using families
  have cp : 0 < c := by omega
  let i0 : Fin c := ⟨0,cp⟩
  obtain ⟨pick,ok⟩ := selectTriples (n := v) B ((Nat.zero_le _).trans_lt (few i0 i0))
    (fun i j ↦ (few i j).le) (by omega)
  let vIdx := Fintype.equivFin (WallVert q)
  let eIdx := Fintype.equivFin (WallArc q)
  let src (i : Fin e) := vIdx (eIdx.symm i).val.1
  let dst (i : Fin e) := vIdx (eIdx.symm i).val.2
  have diff (i) : src i ≠ dst i := vIdx.injective.ne (wall_ne (eIdx.symm i).property)
  let M := Finset.univ.biUnion fun k : Fin v ↦ (C.paths (pick k)).verts.toFinset
  let rail (k : Fin v) := (C.paths (pick k)).verts.toFinset
  let m := L e
  let N := (2*e+1)*m
  have clipped (i : Fin e) : ∃ U : Linkage D N, AnchoredAt U A ∧ U.starts ⊆ rail (src i) ∧
      U.ends ⊆ rail (dst i) ∧ ∀ j, onlyEnds (U.paths j) M := by
    let h := pick (src i)
    let t := pick (dst i)
    let cut (k : Fin v) : Finset (Fin p) :=
      if k = src i ∨ k = dst i then ∅ else users (P h t) (C.paths (pick k))
    have bd (k) : ((cut k).card : ℝ) ≤ δ*p := by
      dsimp only [cut]; split
      · simp only [Finset.card_empty,Nat.cast_zero]; positivity
      · rename_i ne
        exact (light _ _ _ (ok _ _ _ (fun eq ↦ ne (Or.inl eq.symm))
          (fun eq ↦ ne (Or.inr eq.symm)) (diff i))).le
    obtain ⟨f,hf⟩ := thinLight (n := N) vpos (by simpa [N,m,Nat.mul_assoc] using size) cut bd
    let U := subfamily (P h t) f
    have hs := (subEndpoints (P h t) f).1.trans (starts h t).le
    have ht := (subEndpoints (P h t) f).2.trans (ends h t).le
    have apart : Disjoint (rail (src i)) (rail (dst i)) := Finset.disjoint_left.mpr
      (fun x hx hy ↦ C.disjoint (pick.injective.ne (diff i)) (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy))
    apply clipFamily U (hs.trans (inA h)) (ht.trans (inA t)) (hs.trans (onC h))
      (ht.trans (onC t)) apart
    intro j x hx hm
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hm
    by_cases eq : k = src i ∨ k = dst i
    · rcases eq with eq|eq
      · subst k; exact Finset.mem_union_left _ hk
      · subst k; exact Finset.mem_union_right _ hk
    · exfalso
      apply hf k j
      rw [show cut k = users (P h t) (C.paths (pick k)) by simp [cut,eq]]
      exact userMem ⟨x,hx,List.mem_toFinset.mp hk⟩
  choose U ua us ut clean using clipped
  obtain ⟨keep,apart⟩ := separateFamilies (m := m) e U (le_refl N)
  let Q i := subfamily (U i) (keep i)
  have subset (i) := subEndpoints (U i) (keep i)
  have sep (i j : Fin e) : Disjoint (Q i).starts (Q j).ends := by
    by_cases eq : i = j
    · subst j
      apply Finset.disjoint_left.mpr
      intro x hs ht
      exact C.disjoint (pick.injective.ne (diff i)) (List.mem_toFinset.mp (us i ((subset i).1 hs)))
        (List.mem_toFinset.mp (ut i ((subset i).2 ht)))
    · exact (apart eq).mono Finset.subset_union_left Finset.subset_union_right
  obtain ⟨R,er⟩ := routeOff routes epos Q (fun i ↦ anchoredOfSubset (ua i) _ (subset i).1 (subset i).2)
    (fun i j ↦ clean i (keep i j)) sep
  refine ⟨⟨vIdx.toEmbedding.trans pick,fun a ↦ R.paths (eIdx a),
    fun _ _ ne ↦ R.disjoint (eIdx.injective.ne ne),?_,?_,?_⟩⟩
  · intro a
    have h := us _ ((subset _).1 (er (eIdx a)).1)
    change (R.paths (eIdx a)).start ∈ (C.paths (pick (vIdx a.val.1))).verts
    simpa only [rail,src,Equiv.symm_apply_apply,List.mem_toFinset] using h
  · intro a
    have h := ut _ ((subset _).2 (er (eIdx a)).2.1)
    change (R.paths (eIdx a)).finish ∈ (C.paths (pick (vIdx a.val.2))).verts
    simpa only [rail,dst,Equiv.symm_apply_apply,List.mem_toFinset] using h
  · intro a i x hx hi
    have hM : x ∈ M := Finset.mem_biUnion.mpr ⟨vIdx i,Finset.mem_univ _,List.mem_toFinset.mpr hi⟩
    have both := interiorNe _ hx
    exact ((er (eIdx a)).2.2 x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)) hM).elim both.1 both.2

/-! ## Branch vertices and arc paths on the carriers -/

private theorem rotateEnd (C : DirPath D) (close : D.Adj C.finish C.start) {x : V}
    (hx : x ∈ C.verts) : ∃ P : DirPath D, P.finish = x ∧ P.verts <:+: C.verts ++ C.verts ∧
      ∀ y, y ∈ P.verts ↔ y ∈ C.verts := by
  change D.Adj (C.verts.getLast _) (C.verts.head _) at close
  have ch := C.chain.append C.chain (by
    simpa only [List.getLast?_eq_some_getLast C.nonempty,List.head?_eq_some_head C.nonempty,
      Option.mem_some_iff,forall_eq'] using close)
  obtain ⟨a,b,rep⟩ := List.append_of_mem hx
  let u := a++[x]
  have old : C.verts = u++b := by simp [u,rep,List.append_assoc]
  let l := b++u
  have sub : l <:+: C.verts++C.verts := ⟨u,b,by simp [l,old,List.append_assoc]⟩
  have nd : l.Nodup := List.nodup_append_comm.mp (old ▸ C.nodup)
  let P : DirPath D := ⟨⟨l,by simp [l,u],ch.infix sub⟩,nd⟩
  refine ⟨P,by simp [P,l,u,DirWalk.finish],sub,fun y ↦ ?_⟩
  change y ∈ b++u ↔ y ∈ C.verts
  simp only [old,List.mem_append]; tauto

private structure Fan (C : DirPath D) (I O : Finset V) where
  root : V
  onCycle : root ∈ C.verts
  arm : V → DirPath D
  infixArm : ∀ x, (arm x).verts <:+: C.verts ++ C.verts
  incoming : ∀ x ∈ I, (arm x).start = x ∧ (arm x).finish = root
  outgoing : ∀ x ∈ O, (arm x).start = root ∧ (arm x).finish = x
  separate : ∀ {x y v}, x ≠ y → v ∈ (arm x).verts → v ∈ (arm y).verts → v = root

private def AtMostOneOther (S : Finset V) (root : V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ root → y ≠ root → x = y

private theorem oneOther [DecidableEq V] {S : Finset V} {r : V} (le : S.card ≤ 2) (hr : r ∈ S) :
    AtMostOneOther S r := by
  intro x hx y hy xr yr
  by_contra ne
  exact le.not_gt (Finset.two_lt_card_iff.mpr ⟨x,y,r,hx,hy,hr,ne,xr,yr⟩)

private theorem lineFan [DecidableEq V] {I O : Finset V} {C P : DirPath D} {r : V}
    (sub : P.verts <:+: C.verts++C.verts) (hr : r ∈ P.verts)
    (sep : Disjoint I O) (north : ∀ x ∈ I, x ∈ P.verts ∧ pos P x ≤ pos P r)
    (south : ∀ x ∈ O, x ∈ P.verts ∧ pos P r ≤ pos P x)
    (oneIn : AtMostOneOther I r) (oneOut : AtMostOneOther O r) : Nonempty (Fan C I O) := by
  classical
  let lo (x : V) := if x ∈ I then x else r
  let hi (x : V) := if x ∈ O then x else r
  have low (x) : lo x ∈ P.verts ∧ pos P (lo x) ≤ pos P r := by
    dsimp only [lo]; split <;> first | exact north _ ‹_› | exact ⟨hr,le_rfl⟩
  have high (x) : hi x ∈ P.verts ∧ pos P r ≤ pos P (hi x) := by
    dsimp only [hi]; split <;> first | exact south _ ‹_› | exact ⟨hr,le_rfl⟩
  choose arm onA src dst interval using fun x ↦ OuterReturns.slice P (low x).1 (high x).1
    ((low x).2.trans (high x).2)
  refine ⟨⟨r,(List.mem_append.mp (sub.sublist.subset hr)).elim id id,arm,
    fun x ↦ (onA x).trans sub,?_,?_,?_⟩⟩
  · intro x hx
    exact ⟨(src x).trans (by simp [lo,hx]),(dst x).trans (by simp [hi,Finset.disjoint_left.mp sep hx])⟩
  · intro x hx
    exact ⟨(src x).trans (by simp [lo,Finset.disjoint_right.mp sep hx]),(dst x).trans (by simp [hi,hx])⟩
  · intro x y v ne hx hy
    obtain ⟨pv,lx,hx'⟩ := (interval x v).mp hx
    obtain ⟨_,ly,hy'⟩ := (interval y v).mp hy
    rcases lt_trichotomy (pos P v) (pos P r) with lt | eq | gt
    · have member (w : V) (h : pos P (lo w) < pos P r) : w ∈ I ∧ w ≠ r := by
        by_cases inside : w ∈ I
        · exact ⟨inside,fun eq ↦ (by simp [lo,eq] at h)⟩
        · simp [lo,inside] at h
      have a := member x (lx.trans_lt lt)
      have b := member y (ly.trans_lt lt)
      exact (ne (oneIn _ a.1 _ b.1 a.2 b.2)).elim
    · exact (List.idxOf_inj pv).mp eq
    · have member (w : V) (h : pos P r < pos P (hi w)) : w ∈ O ∧ w ≠ r := by
        by_cases inside : w ∈ O
        · exact ⟨inside,fun eq ↦ (by simp [hi,eq] at h)⟩
        · simp [hi,inside] at h
      have a := member x (gt.trans_le hx')
      have b := member y (gt.trans_le hy')
      exact (ne (oneOut _ a.1 _ b.1 a.2 b.2)).elim

private theorem singleSite {C : DirPath D} {S : Finset V} (sub : ∀ x ∈ S, x ∈ C.verts)
    (small : S.card ≤ 1) : ∃ x ∈ C.verts, ∀ y ∈ S, y = x := by
  rcases S.eq_empty_or_nonempty with eq | ⟨x,hx⟩
  · exact ⟨C.start,start_mem _,by simp [eq]⟩
  · exact ⟨x,sub _ hx,fun _ hy ↦ Finset.card_le_one_iff.mp small hy hx⟩

private theorem fanExists [DecidableEq V] (C : DirPath D) (close : D.Adj C.finish C.start)
    (I O : Finset V) (ins : ∀ x ∈ I, x ∈ C.verts) (outs : ∀ x ∈ O, x ∈ C.verts)
    (sep : Disjoint I O) (boundI : I.card ≤ 2) (boundO : O.card ≤ 2)
    (fork : I.card ≤ 1 ∨ O.card ≤ 1) : Nonempty (Fan C I O) := by
  classical
  rcases fork with small | small
  · obtain ⟨x,hx,only⟩ := singleSite ins small
    obtain ⟨P,start,sub,mem⟩ := rotateStart C close hx
    have first (y) (hy : y ∈ I) : y = P.start := (only y hy).trans start.symm
    have one (r) : AtMostOneOther I r := fun _ a _ b _ _ ↦ Finset.card_le_one_iff.mp small a b
    rcases O.eq_empty_or_nonempty with empty | ⟨y,hy⟩
    · apply lineFan sub (start_mem P) sep (fun v hv ↦ by rw [first v hv]; exact ⟨start_mem _,le_rfl⟩)
        (by simp [empty]) (one _) (by simp [AtMostOneOther,empty])
    · obtain ⟨a,_,ha,_,minimum⟩ := extremePositions P (O : Set V)
        ⟨y,(mem y).mpr (outs y hy),hy⟩
      apply lineFan sub (List.get_mem P.verts a) sep
        (fun v hv ↦ first v hv ▸ ⟨start_mem _,start_first _ _⟩) _ (one _) (oneOther boundO ha)
      intro v hv
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((mem v).mpr (outs v hv))
      exact ⟨List.get_mem ..,by simpa only [pos_get] using! (minimum j hv).1⟩
  · obtain ⟨x,hx,only⟩ := singleSite outs small
    obtain ⟨P,last,sub,mem⟩ := rotateEnd C close hx
    have finalSite (y) (hy : y ∈ O) : y = P.finish := (only y hy).trans last.symm
    have one (r) : AtMostOneOther O r := fun _ a _ b _ _ ↦ Finset.card_le_one_iff.mp small a b
    rcases I.eq_empty_or_nonempty with empty | ⟨y,hy⟩
    · apply lineFan sub (finish_mem P) sep (by simp [empty])
        (fun v hv ↦ by rw [finalSite v hv]; exact ⟨finish_mem _,le_rfl⟩) (by simp [AtMostOneOther,empty]) (one _)
    · obtain ⟨_,a,_,ha,maximum⟩ := extremePositions P (I : Set V)
        ⟨y,(mem y).mpr (ins y hy),hy⟩
      apply lineFan sub (List.get_mem P.verts a) sep _
        (fun v hv ↦ finalSite v hv ▸ ⟨finish_mem _,end_last _ (List.get_mem ..)⟩)
        (oneOther boundI ha) (one _)
      intro v hv
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((mem v).mpr (ins v hv))
      exact ⟨List.get_mem ..,by simpa only [pos_get] using! (maximum j hv).2⟩

namespace Connections

variable {c q : ℕ} {C : Linkage D c} (R : Connections q C)

private theorem sameCarrier {i j : WallVert q} {x} (hi : x ∈ (C.paths (R.pick i)).verts)
    (hj : x ∈ (C.paths (R.pick j)).verts) : i = j :=
  R.pick.injective (FenceTraversals.unique_row C hi hj)

private theorem routeLen (e : WallArc q) : 2 ≤ (R.route e).verts.length :=
  length_of_ne fun eq ↦ wall_ne e.property (R.sameCarrier (R.src e) (eq ▸ R.dst e))

private theorem routeCases (e : WallArc q) {x} (hx : x ∈ (R.route e).verts) :
    x = (R.route e).start ∨ x ∈ (R.route e).verts.tail.dropLast ∨ x = (R.route e).finish := by
  have rep := path_frame _ (R.routeLen e)
  simpa only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] using
    (congrArg (fun l ↦ x ∈ l) rep).mp hx

private theorem meeting (e : WallArc q) {x i} (hr : x ∈ (R.route e).verts)
    (hc : x ∈ (C.paths (R.pick i)).verts) :
    (i = e.val.1 ∧ x = (R.route e).start) ∨ (i = e.val.2 ∧ x = (R.route e).finish) := by
  rcases R.routeCases e hr with eq | mid | eq
  · exact Or.inl ⟨R.sameCarrier hc (eq ▸ R.src e),eq⟩
  · exact (R.clear e i mid hc).elim
  · exact Or.inr ⟨R.sameCarrier hc (eq ▸ R.dst e),eq⟩

private structure Arms (i : WallVert q) where
  root : V
  onCycle : root ∈ (C.paths (R.pick i)).verts
  arm : V → DirPath D
  sub : ∀ x, (arm x).verts <:+: (C.paths (R.pick i)).verts ++ (C.paths (R.pick i)).verts
  inc : ∀ (e : WallArc q), e.val.2 = i →
    (arm (R.route e).finish).start = (R.route e).finish ∧ (arm (R.route e).finish).finish = root
  out : ∀ (e : WallArc q), e.val.1 = i →
    (arm (R.route e).start).start = root ∧ (arm (R.route e).start).finish = (R.route e).start
  separate : ∀ {x y v}, x ≠ y → v ∈ (arm x).verts → v ∈ (arm y).verts → v = root

private theorem Arms.on {R : Connections q C} {i} (F : R.Arms i) (x) : (F.arm x).verts ⊆ (C.paths (R.pick i)).verts :=
  fun _ h ↦ (List.mem_append.mp ((F.sub x).sublist.subset h)).elim id id

private theorem incomingBound {U : Type*} [Fintype U] (G : Digraph U) (b : Expansion.InputBound G)
    (i : U) : (Finset.univ.filter fun j ↦ G.Adj j i).card ≤ 2 := by
  classical
  by_contra! many
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp many
  exact (b.two (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 xy
    (Finset.mem_filter.mp hz).2).elim (Ne.symm xz) (Ne.symm yz)

private theorem armsExist [DecidableEq V] (close : ∀ k, D.Adj (C.paths k).finish (C.paths k).start)
    (i : WallVert q) : Nonempty (R.Arms i) := by
  classical
  let G := CylindricalWall q
  let pred := Finset.univ.filter fun j ↦ G.Adj j i
  let succ := Finset.univ.filter fun j ↦ G.Adj i j
  let inEdge (j : pred) : WallArc q := ⟨(j.val,i),(Finset.mem_filter.mp j.property).2⟩
  let outEdge (j : succ) : WallArc q := ⟨(i,j.val),(Finset.mem_filter.mp j.property).2⟩
  let I := pred.attach.image fun j ↦ (R.route (inEdge j)).finish
  let O := succ.attach.image fun j ↦ (R.route (outEdge j)).start
  have hi : I.card ≤ pred.card := Finset.card_image_le.trans Finset.card_attach.le
  have ho : O.card ≤ succ.card := Finset.card_image_le.trans Finset.card_attach.le
  have bound := wall_degree q
  have si (x) (hx : x ∈ I) : x ∈ (C.paths (R.pick i)).verts := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact R.dst (inEdge j)
  have so (x) (hx : x ∈ O) : x ∈ (C.paths (R.pick i)).verts := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact R.src (outEdge j)
  have sep : Disjoint I O := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp hy
    have diff : inEdge j ≠ outEdge k := by
      intro same
      exact wall_ne (inEdge j).property (congrArg (fun e : WallArc q ↦ e.val.1) same)
    exact R.disjoint diff (finish_mem _) (eq ▸ start_mem (R.route (outEdge k)))
  have fork : pred.card ≤ 1 ∨ succ.card ≤ 1 := by
    by_cases small : pred.card ≤ 1
    · exact Or.inl small
    · obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
      exact Or.inr (Finset.card_le_one_iff.mpr (fun hx hy ↦
        bound.1.fork (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 ne
          (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2))
  obtain ⟨F⟩ := fanExists _ (close (R.pick i)) I O si so sep
    (hi.trans (incomingBound G bound.1 i)) (ho.trans (incomingBound (opposite G) bound.2 i))
    (fork.imp (hi.trans ·) (ho.trans ·))
  refine ⟨⟨F.root,F.onCycle,F.arm,F.infixArm,?_,?_,@F.separate⟩⟩
  · rintro ⟨⟨a,b⟩,edge⟩ rfl
    apply F.incoming
    exact Finset.mem_image.mpr ⟨⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩⟩,Finset.mem_attach ..,rfl⟩
  · rintro ⟨⟨a,b⟩,edge⟩ rfl
    apply F.outgoing
    exact Finset.mem_image.mpr ⟨⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩⟩,Finset.mem_attach ..,rfl⟩

private def joinedPath (P Q : DirPath D) (adj : P.finish = Q.start)
    (cross : ∀ x ∈ P.verts, x ∈ Q.verts → x = Q.start) : DirPath D :=
  ⟨join P.toDirWalk Q.toDirWalk adj, List.nodup_append'.mpr ⟨P.nodup,Q.nodup.tail,
    fun {x} hp hq ↦ head_not_tail Q ((cross x hp (List.mem_of_mem_tail hq)) ▸ hq)⟩⟩

private theorem stitch (F : ∀ i, R.Arms i) (e : WallArc q) :
    let S := (F e.val.1).arm (R.route e).start
    let T := (F e.val.2).arm (R.route e).finish
    ∃ P : DirPath D, P.start = (F e.val.1).root ∧ P.finish = (F e.val.2).root ∧
      P.verts = S.verts.dropLast ++ (R.route e).verts ++ T.verts.tail := by
  intro S T
  have src := (F e.val.1).out e rfl
  have dst := (F e.val.2).inc e rfl
  have diff := wall_ne e.property
  have meet (x) (hs : x ∈ S.verts) (hr : x ∈ (R.route e).verts) : x = (R.route e).start := by
    rcases R.meeting e hr ((F _).on _ hs) with h|h
    · exact h.2
    · exact (diff h.1).elim
  let first := joinedPath S (R.route e) src.2 meet
  have mid : first.finish = T.start := (join_finish src.2).trans dst.1.symm
  have next (x) (hx : x ∈ first.verts) (ht : x ∈ T.verts) : x = T.start := by
    rcases List.mem_append.mp (show x ∈ S.verts ++ (R.route e).verts.tail from hx) with h|h
    · exact (diff (R.sameCarrier ((F _).on _ h) ((F _).on _ ht))).elim
    · rcases R.meeting e (List.mem_of_mem_tail h) ((F _).on _ ht) with h|h
      · exact (diff h.1.symm).elim
      · exact h.2.trans dst.1.symm
  let whole := joinedPath first T mid next
  refine ⟨whole,(join_start mid).trans ((join_start src.2).trans src.1),
    (join_finish mid).trans dst.2,?_⟩
  exact congrArg (· ++ T.verts.tail) (LinkedFence.join_alt src.2)

private def OnArm (F : ∀ i, R.Arms i) (e : WallArc q) (x : V) :=
  ∃ i, (i = e.val.1 ∨ i = e.val.2) ∧ ∃ y ∈ (R.route e).verts, x ∈ ((F i).arm y).verts

include R in
private theorem onWall (close : ∀ k, D.Adj (C.paths k).finish (C.paths k).start) :
    WallOnCarriers q C := by
  classical
  let F (i) := (R.armsExist close i).some
  choose P hs ht rep using R.stitch F
  let branch : WallVert q ↪ V := ⟨fun i ↦ (F i).root,fun i j eq ↦
    R.sameCarrier (F i).onCycle (by change (F i).root = (F j).root at eq; rw [eq]; exact (F j).onCycle)⟩
  have classify (e : WallArc q) {x} (hx : x ∈ (P e).verts) :
      x ∈ (R.route e).verts.tail.dropLast ∨ R.OnArm F e x := by
    have left {v} (h : v ∈ ((F e.val.1).arm (R.route e).start).verts) : R.OnArm F e v :=
      ⟨e.val.1,Or.inl rfl,(R.route e).start,start_mem _,h⟩
    have right {v} (h : v ∈ ((F e.val.2).arm (R.route e).finish).verts) : R.OnArm F e v :=
      ⟨e.val.2,Or.inr rfl,(R.route e).finish,finish_mem _,h⟩
    rw [rep] at hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inr (left (List.mem_of_mem_dropLast h))
      · rcases R.routeCases e h with h | h | h
        · apply Or.inr (left ?_)
          have mem := finish_mem ((F e.val.1).arm (R.route e).start)
          rw [((F e.val.1).out e rfl).2] at mem
          exact h ▸ mem
        · exact Or.inl h
        · apply Or.inr (right ?_)
          have mem := start_mem ((F e.val.2).arm (R.route e).finish)
          rw [((F e.val.2).inc e rfl).1] at mem
          exact h ▸ mem
    · exact Or.inr (right (List.mem_of_mem_tail h))
  have avoid (e : WallArc q) (i) : branch i ∉ (P e).verts.tail.dropLast := by
    intro h
    have ne := interiorNe _ h
    rcases classify e (List.mem_of_mem_tail (List.mem_of_mem_dropLast h)) with mid | ⟨j,hj,y,_,arm⟩
    · exact R.clear e i mid (F i).onCycle
    · have eq := R.sameCarrier (F i).onCycle ((F j).on _ arm)
      rcases hj with src | dst
      · exact ne.1 ((congrArg branch (eq.trans src)).trans (hs e).symm)
      · exact ne.2 ((congrArg branch (eq.trans dst)).trans (ht e).symm)
  have apart (e f : WallArc q) (diff : e ≠ f) :
      (P e).verts.tail.dropLast.Disjoint (P f).verts.tail.dropLast := by
    intro v hv hw
    have off (a b : WallArc q) (h : v ∈ (R.route a).verts.tail.dropLast) :
        ¬ R.OnArm F b v := by
      rintro ⟨i,_,y,_,hit⟩
      exact R.clear a i h ((F i).on _ hit)
    rcases classify e (List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)) with h|h <;>
      rcases classify f (List.mem_of_mem_tail (List.mem_of_mem_dropLast hw)) with k|k
    · exact R.disjoint diff (List.mem_of_mem_tail (List.mem_of_mem_dropLast h))
        (List.mem_of_mem_tail (List.mem_of_mem_dropLast k))
    · exact off e f h k
    · exact off f e k h
    · obtain ⟨i,_,x,hx,onX⟩ := h
      obtain ⟨j,_,y,hy,onY⟩ := k
      have eq := R.sameCarrier ((F i).on _ onX) ((F j).on _ onY)
      subst j
      have xy : x ≠ y := fun eq ↦ R.disjoint diff hx (eq ▸ hy)
      have root : v = branch i := (F i).separate xy onX onY
      exact avoid e i (root ▸ hv)
  let W : WallSubdivision D q := {
    branch := branch
    arcPath := fun {a b} h ↦ P ⟨(a,b),h⟩
    endpoints := fun {a b} h ↦ ⟨hs ⟨(a,b),h⟩,ht ⟨(a,b),h⟩⟩
    positiveLength := fun {a b} h ↦ length_of_ne (fun eq ↦ wall_ne h
      (branch.injective ((hs ⟨(a,b),h⟩).symm.trans (eq.trans (ht ⟨(a,b),h⟩)))))
    avoidsBranch := fun {a b} h ↦ avoid ⟨(a,b),h⟩
    disjointInteriors := fun {a b c d} h g ne ↦ apart ⟨(a,b),h⟩ ⟨(c,d),g⟩
      (fun eq ↦ ne (congrArg Subtype.val eq)) }
  refine ⟨R.pick,R.route,W,fun i ↦ (F i).onCycle,R.disjoint,fun e ↦
    ⟨R.src e,R.dst e,R.clear e,_,_,rep e,?_,?_⟩⟩
  · let S := (F e.val.1).arm (R.route e).start
    have eq : S.verts.dropLast ++ [S.finish] = S.verts := List.dropLast_append_getLast _
    rw [show S.finish = (R.route e).start from ((F e.val.1).out e rfl).2] at eq
    rw [eq]; exact (F _).sub _
  · let T := (F e.val.2).arm (R.route e).finish
    have eq : T.start :: T.verts.tail = T.verts := List.cons_head_tail _
    rw [show T.start = (R.route e).finish from ((F e.val.2).inc e rfl).1] at eq
    rw [eq]; exact (F _).sub _

end Connections

private theorem wallFromCycles [Fintype V] [DecidableEq V] {A : Finset V} {L : ℕ → ℕ}
    (hz : 1 ≤ z) (well : WellLinked D A) (rr : IntersectionRerouting D A z K)
    (routes : DisjointRouteSelection D A L) : WallFromCycles D A z K L := by
  intro q hq v e δ p c hp hn room C rich
  obtain ⟨R⟩ := connectCycles hz well rr routes q hq p c hp hn room C rich
  exact R.onWall (fun i ↦ (rich i).1)

end GroupOptimization.BrambleWall
