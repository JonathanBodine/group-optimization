import GeneralDeltaIP.FlowEquality.Contacts

/-! # Selecting one pair from each hub-linked terminal set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap DirectedPaths LinkageWall FenceClosure
open scoped Classical

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S T : Finset (State V)} {R X : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
  {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
  {d t : ℕ} {A : Finset V}

variable {v : State V}
open private reverse_inside from GeneralDeltaIP.SafeRequest.Exit
open private count_hits from GeneralDeltaIP.SafeRequest.Results

theorem hubExit (cen : Equality.Hub f (R \ X) T)
    (access : ∃ x ∈ T, WalkAvoiding (inside f R) x v (both X)) :
    ∃ y ∈ T, WalkAvoiding (inside f R) (mate v) y (both X) := by
  obtain ⟨x, hx, p, rfl, rfl, safe⟩ := access
  have chain : (p.verts.reverse.map mate).IsChain (inside f R).Adj := by
    rw [List.isChain_map, List.isChain_reverse]
    exact p.chain.imp fun _ _ h ↦ reverse_inside h
  let q : DirWalk (inside f R) := ⟨_, by simp [p.nonempty], chain⟩
  refine ⟨_, cen.stable _ hx, q, ?_, ?_, ?_⟩
  · change (p.verts.reverse.map mate).head _ = _
    rw [List.head_map, List.head_reverse]
    rfl
  · change (p.verts.reverse.map mate).getLast _ = _
    rw [List.getLast_map, List.getLast_reverse]
    rfl
  intro w hw
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  exact fun h ↦ safe _ (List.mem_reverse.mp hu) (in_both.mpr ((in_both (x := mate u)).mp h))

theorem safeHubEntries {f : I → Dart V} {R : Finset V} {b c : ℕ} {S : Finset (State V)}
    (sub : D ≤ inside f R) (entryHub : HubEntry f R b c S) (path : ∀ i, RegularPath D S (L i))
    (apart : Pairwise (fun i j ↦ Disjoint (used (L i)) (used (L j)))) :
    HubSafePaths f R b (c+1) L := by
  intro X small T center
  let bad := S.filter (fun v ↦ ¬ ∃ x ∈ T, WalkAvoiding (inside f R) x v (both X))
  have size : (sites bad ∪ X).card ≤ (c+1)*X.card := by
    rw [Nat.add_mul, one_mul]
    exact (card_union_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (entryHub X small T center)) _)
  refine (count_hits apart (sites bad ∪ X) _ ?_).trans size
  intro i hi
  obtain ⟨_, v, hv, out⟩ := mem_filter.mp hi
  obtain ⟨chain, nodup, ne, first, last⟩ := path i
  let p : DirPath (inside f R) :=
    ⟨⟨L i, ne, chain.imp fun _ _ h ↦ sub h⟩, nodup.of_map _⟩
  by_contra none
  have avoid (u : State V) (hu : u ∈ L i) : u.1 ∉ sites bad ∪ X :=
    fun h ↦ none ⟨_, h, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hu, rfl⟩)⟩
  have good (u : State V) (hu : u ∈ S) (free : u.1 ∉ sites bad ∪ X) :
      ∃ x ∈ T, WalkAvoiding (inside f R) x u (both X) := by
    by_contra miss
    exact free (mem_union_left _ (mem_image_of_mem Prod.fst (mem_filter.mpr ⟨hu, miss⟩)))
  have enter := good _ first (avoid _ (List.head_mem _))
  have leave := hubExit center (good _ last (avoid ((L i).getLast ne) (List.getLast_mem _)))
  rw [mate_twice] at leave
  have safe : p.toDirWalk.Avoids (both X) :=
    fun u hu mem ↦ avoid u hu (mem_union_right _ (in_both.mp mem))
  exact out (Access.throughHub le_rfl center p enter leave safe v hv)

theorem hubRequest : HubSafeRequest := by
  intro V I f R b c D sub S entryHub n L path apart X small T center
  exact (safeHubEntries sub entryHub path apart X small T center).trans
    (Nat.mul_le_mul_right _ (by omega))

theorem selectHubLight (light : HubPhysicalLight f R b c z B) (region : D ≤ inside f R)
    (disp : Displays f D) (paths : PhysicalPaths D L) (safe : HubSafePaths f R b c L)
    {A : Fin m → Finset (State V)}
    (req : ∀ i, Sheet (A i) ∧ Joins D (A i) ((A i).image mate) k)
    (size : m * B k < r) :
    ∃ j, ∀ i, ∃ P : Linkage D k, P.starts ⊆ A i ∧ P.ends ⊆ (A i).image mate ∧
      (univ.filter (fun a ↦ ¬ Disjoint (used (P.paths a).verts) (used (L j)))).card < z := by
  choose P hs ht cost using fun i ↦
    light D region disp L paths safe (A i) k (req i).1 (req i).2
  let bad i := crowded (P i) L z
  have count : (univ.biUnion bad).card < (univ : Finset (Fin r)).card := calc
    _ ≤ ∑ i, (bad i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin m, B k := sum_le_sum fun i _ ↦ cost i
    _ < _ := by simpa using size
  obtain ⟨j,_,good⟩ := exists_mem_notMem_of_card_lt_card count
  refine ⟨j,fun i ↦ ⟨P i,hs i,ht i,?_⟩⟩
  exact lt_of_not_ge fun h ↦ good (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
    ⟨mem_univ _,h⟩⟩)

theorem HubEntry.mono {T : Finset (State V)} (h : HubEntry f R b c S) (sub : T ⊆ S) :
    HubEntry f R b c T := by
  intro X size A center
  exact le_trans (card_le_card (filter_subset_filter _ sub)) (h X size A center)

theorem simultaneousHub : HubSimultaneous := by
  intro p z B r
  induction r with
  | zero =>
    exact ⟨1,by decide,fun _ _ _ _ _ _ _ _ _ _ _ ↦
      ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩⟩
  | succ r ih =>
    obtain ⟨k,_,prev⟩ := ih
    let q := k+z
    let n := q + p + 2*(r*B q + 1)
    refine ⟨n, by dsimp [n]; omega, ?_⟩
    intro V I inst f R b c pack light D reg disp A req
    obtain ⟨sh,entryHub,joins⟩ := req 0
    obtain ⟨T,sub,size,m,L,cnt,paths,dis⟩ := looseLinkage f D disp p pack _ n sh joins
    have physical : PhysicalPaths D L :=
      ⟨fun i ↦ ⟨(paths i).2.2.choose,(paths i).1,(paths i).2.1⟩,dis⟩
    have safe := hubRequest f R b c D reg T (entryHub.mono sub) m L paths dis
    have next (i : Fin r) : Sheet (A i.succ) ∧ Joins D (A i.succ) ((A i.succ).image mate) q :=
      ⟨(req _).1,(req _).2.2.thin (by dsimp [n]; omega)⟩
    obtain ⟨j,good⟩ := selectHubLight light reg disp physical safe next
      (by dsimp [n] at size; omega)
    apply Samples.cons (fun i ↦ (req i).1) ((paths j).mono sub)
    apply prev f R b c pack light (spanIn D {v | v.1 ∉ used (L j)})
      (fun _ _ a ↦ reg a.1) (disp.delete _) (fun i ↦ A i.succ)
    intro i
    obtain ⟨P,left,right,small⟩ := good i
    exact ⟨(req _).1,(req _).2.1,avoidSites P left right (used (L j)) (Nat.add_le_add_left small.le k)⟩

namespace Trim

private theorem trivialHubEntry (cen : Equality.Hub f (R \ X) T) {v : State V} (mem : v ∈ T) :
    ∃ x ∈ T, WalkAvoiding (inside f R) x v (both X) := by
  have free : v ∉ both X := fun h ↦
    (mem_sdiff.mp (in_both.mp (sites_sub.mp cen.sub mem))).2 (in_both.mp h)
  exact ⟨v, mem, ⟨[v], by simp, by simp⟩, rfl, rfl, by simpa [DirWalk.Avoids] using free⟩

theorem entryHub (P : Linkage (inside f R) n) (Q : Linkage D n)
    (anchor : HubAnchored f R b 4 P) (sub : ∀ i, (Q.paths i).verts ⊆ (P.paths i).verts) :
    HubEntry f R b 8 (Q.starts ∪ Q.ends.image mate) := by
  intro X small T cen
  let bad := univ.filter fun i ↦ ∃ x ∈ (P.paths i).verts, x ∉ T
  have count : bad.card ≤ 4 * X.card := anchor X small T cen
  let A := bad.image fun i ↦ (Q.paths i).start
  let B := bad.image fun i ↦ mate (Q.paths i).finish
  have size : (A ∪ B).card ≤ 8 * X.card := by
    have left : A.card ≤ bad.card := card_image_le
    have right : B.card ≤ bad.card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  refine (card_le_card ?_).trans size
  intro v hv
  obtain ⟨port, fail⟩ := mem_filter.mp hv
  have missing : v ∉ T := fun h ↦ fail (trivialHubEntry cen h)
  rcases mem_union.mp port with left | right
  · obtain ⟨i, _, rfl⟩ := mem_image.mp left
    have hit : i ∈ bad := mem_filter.mpr ⟨mem_univ _, _, sub i (List.head_mem _), missing⟩
    exact mem_union_left _ (mem_image_of_mem _ hit)
  obtain ⟨w, hw, rfl⟩ := mem_image.mp right
  obtain ⟨i, _, rfl⟩ := mem_image.mp hw
  have hit : i ∈ bad := mem_filter.mpr ⟨mem_univ _, _, sub i (List.getLast_mem _),
    fun h ↦ missing (cen.stable _ h)⟩
  exact mem_union_right _ (mem_image_of_mem _ hit)

end Trim

open private Trim.joins from GeneralDeltaIP.TrimRequest.Results

theorem trimHubRequest : HubTrimRequest := by
  intro I V f R b n W H sheet incl P starts ends anchor contact reverse
  have paths (i : Fin n) : ∃ q : DirPath (exterior (inside f R) W),
      q.verts ⊆ (P.paths i).verts ∧ q.start ∈ W ∧ mate q.finish ∈ W := by
    refine Trim.clip sheet _ (incl (starts (mem_image_of_mem _ (mem_univ i)))) ?_
    obtain ⟨x, hx, eq⟩ := mem_image.mp (ends (mem_image_of_mem _ (mem_univ i)))
    rw [← eq, mate_twice]
    exact incl hx
  choose q sub first last using paths
  let Q : Linkage (exterior (inside f R) W) n :=
    ⟨q, fun i j ne _ hi hj ↦ P.disjoint ne (sub i hi) (sub j hj)⟩
  refine ⟨Q.starts ∪ Q.ends.image mate, ?_, Trim.entryHub P Q anchor sub,
    Trim.joins Q mate mate_twice⟩
  · intro x hx
    rcases mem_union.mp hx with left | right
    · obtain ⟨i, _, rfl⟩ := mem_image.mp left
      exact contact i _ (sub i (List.head_mem _)) (first i)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp right
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact reverse i _ (sub i (List.getLast_mem _)) (last i)

end GroupOptimization.GeneralDeltaIP.Flow
