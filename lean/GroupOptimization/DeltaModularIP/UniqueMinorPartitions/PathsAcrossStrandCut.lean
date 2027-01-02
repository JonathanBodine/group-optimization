import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.CuttingInStages
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.CuttingOneItinerary
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.PathsAcrossStrandCutHelpers
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.UncrossedStrands

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

section

open Shared Shared.TrackNet

variable {R C S T K : Type} {N d m : ℕ} (B : ChartData R C S T)

private theorem pathsAcrossStrandCut_aux_omit (short : ShortJumps B (d+1) m) :
    ¬ Jump.contains (asChart B) d m := by
  rintro ⟨r,c,F,ir,ic,rep,path⟩
  let L : Blocks (d+1) d S T :=
    ⟨of F.middle.entry, of F.upper, of F.lower, of F.middle.out, (of F.middle.feed)ᵀ⟩
  have fam : Homogeneous B L r c := by
    refine ⟨ir,ic,?_,?_,?_⟩
    · exact congrArg (fun Z ↦ of Z.entry) rep
    · exact congrArg (fun Z ↦ of Z.out) rep
    · exact congrArg (fun Z ↦ (of Z.feed)ᵀ) rep
  have reach := Jump.reach (Jump.arc F) id id
    (fun i ↦ ⟨(path _ _).mpr (.inl rfl), (path _ _).mpr (.inr rfl)⟩)
  obtain ⟨l,lt,u,start,finish,step⟩ := short L r c le_rfl fam 0 (Fin.last d) reach
  have bound (i : Fin (l+1)) : (u i).val ≤ i.val := by
    induction i using Fin.induction with
    | zero => simp [start]
    | succ i ih =>
      obtain ⟨j,a,b⟩ := step i
      have ha := (path (u i.castSucc) j).mp a
      have hb := (path (u i.succ) j).mp b
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at ha hb ih ⊢
      omega
  have e := bound (Fin.last l)
  rw [finish, Fin.val_last, Fin.val_last] at e
  omega

variable (L : Strands B.A K N)

private theorem pathsAcrossStrandCut_aux_limited (f : ℕ → ℕ)
    (lim : limited (asPlan B L) f) : limited (pathsAcrossStrandCut_aux_plan B L) f := by
  intro l t p x simple fam inj
  apply lim p x simple _ inj
  have contact (a c) (h : Track.contacts (pathsAcrossStrandCut_aux_plan B L) a c) :
      L.Contact a c := by
    obtain ⟨⟨i,hi,left⟩,j,hj,right⟩ := h
    refine ⟨⟨i,hi,?_⟩,j,hj,?_⟩ <;>
      simp only [pathsAcrossStrandCut_aux_plan, Fin.lt_def, Fin.le_def] at left right ⊢ <;> omega
  refine ⟨fun i j ↦ ⟨contact _ _ (fam.visit i j).1, contact _ _ (fam.visit i j).2⟩,
    fam.separate, ?_, ?_, ?_, ?_⟩
  · intro i j e
    apply fam.first
    change L.gap _ _ = L.gap _ _ at e
    simp only [Packet.start, pathsAcrossStrandCut_aux_plan, e]
  · intro i j e
    apply fam.last
    change L.gap _ _ = L.gap _ _ at e
    simp only [Packet.finish, pathsAcrossStrandCut_aux_plan, e]
  · intro i j
    have cross := fam.cross i j
    simp only [↓reduceIte, Packet.start, Packet.finish, pathsAcrossStrandCut_aux_plan,
      asPlan, Fin.lt_def] at cross ⊢
    omega
  intro i a b ne
  have e := fam.spans i a b ne
  simp only [max_lt_iff, lt_min_iff, pathsAcrossStrandCut_aux_plan, asPlan, Fin.lt_def] at e ⊢
  omega

private def pathsAcrossStrandCut_aux_node :
    Vertex R C K N → Node K C (2*N+1)
  | .inl i => point (L.strand i) ⟨2*(L.pos i).val+1, by omega⟩
  | .inr (.inl (a,g)) => point a ⟨2*g.val, by omega⟩
  | .inr (.inr c) => .inr c

private theorem pathsAcrossStrandCut_aux_point {a : K} {x : Vertex R C K N} {i : ℕ}
    (h : OnStrand L a x i) :
    ∃ u : Fin (2*N+1+1), pathsAcrossStrandCut_aux_node B L x = point a u ∧ u.val = i := by
  rcases x with r | (⟨b,g⟩ | c)
  · obtain ⟨rfl,rfl⟩ := h
    exact ⟨_,rfl,rfl⟩
  · obtain ⟨rfl,_,rfl⟩ := h
    exact ⟨_,rfl,rfl⟩
  · contradiction

private theorem pathsAcrossStrandCut_aux_distinct {a : K} {x y : Vertex R C K N} {i : ℕ}
    (hx : OnStrand L a x i) (hy : OnStrand L a y i) : x = y := by
  rcases x with r | (⟨b,g⟩ | c) <;> rcases y with s | (⟨e,u⟩ | t) <;>
    simp only [OnStrand] at hx hy
  · exact congrArg Sum.inl (L.distinct _ _ (hx.1.trans hy.1.symm) (by omega))
  · omega
  · omega
  · have h : g = u := by omega
    rw [hx.1,hy.1,h]

/-- The subdivision points following a strand vertex are assigned to that
vertex up to, and excluding, the next vertex. -/
private def pathsAcrossStrandCut_aux_expand (D : Set (Vertex R C K N)) :
    Set (Node K C (2*N+1)) := {v | match v with
    | .inl (a,j) => ∃ x ∈ D, ∃ i, OnStrand L a x i ∧ i ≤ j.val ∧
        ∀ y k, OnStrand L a y k → i < k → j.val < k
    | .inr c => Sum.inr (Sum.inr c) ∈ D}

private theorem pathsAcrossStrandCut_aux_disjoint {D E : Set (Vertex R C K N)}
    (dis : Disjoint D E) :
    Disjoint (pathsAcrossStrandCut_aux_expand B L D) (pathsAcrossStrandCut_aux_expand B L E) := by
  apply Set.disjoint_left.mpr
  rintro (⟨a,u⟩|c) h k
  · obtain ⟨x,dx,i,xi,iu,hi⟩ := h
    obtain ⟨y,ey,j,yj,ju,hj⟩ := k
    have eq : i = j := le_antisymm (le_of_not_gt fun lt ↦ (hj _ _ xi lt).not_ge iu)
      (le_of_not_gt fun lt ↦ (hi _ _ yj lt).not_ge ju)
    subst j
    exact Set.disjoint_left.mp dis dx (pathsAcrossStrandCut_aux_distinct B L xi yj ▸ ey)
  · exact Set.disjoint_left.mp dis (show Sum.inr (Sum.inr c) ∈ D from h) k

private theorem pathsAcrossStrandCut_aux_mem {a : K} {x : Vertex R C K N} {i : ℕ}
    {D : Set (Vertex R C K N)} (hx : x ∈ D) (hon : OnStrand L a x i) :
    pathsAcrossStrandCut_aux_node B L x ∈ pathsAcrossStrandCut_aux_expand B L D := by
  obtain ⟨u,e,rfl⟩ := pathsAcrossStrandCut_aux_point B L hon
  rw [e]
  exact ⟨x,hx,_,hon,le_rfl,fun _ _ _ h ↦ h⟩

private theorem pathsAcrossStrandCut_aux_interval {a : K} {𝒯 : Set K} (ha : a ∈ 𝒯)
    {D : Set (Vertex R C K N)} {x y : Vertex R C K N} {i j : ℕ}
    (hx : x ∈ D) (hy : y ∈ D) (xi : OnStrand L a x i) (yj : OnStrand L a y j) (ij : i ≤ j)
    (adj : ∀ z k, OnStrand L a z k → ¬(i < k ∧ k < j)) :
    let G := link (net (pathsAcrossStrandCut_aux_plan B L) 𝒯)
      (pathsAcrossStrandCut_aux_expand B L D)
    let f := pathsAcrossStrandCut_aux_node B L
    Relation.ReflTransGen G (f x) (f y) ∧ Relation.ReflTransGen G (f y) (f x) := by
  intro G f
  obtain ⟨u,ux,rfl⟩ := pathsAcrossStrandCut_aux_point B L xi
  obtain ⟨v,vy,rfl⟩ := pathsAcrossStrandCut_aux_point B L yj
  let p := fun w : Fin (2*N+1+1) ↦ (point a w : Node K C (2*N+1))
  have mem (w) (lo : u.val ≤ (w : Fin (2*N+1+1)).val) (hi : w.val ≤ v.val) :
      p w ∈ pathsAcrossStrandCut_aux_expand B L D := by
    rcases hi.eq_or_lt with eq|lt
    · have e : w = v := Fin.ext eq
      rw [e]
      have memY := pathsAcrossStrandCut_aux_mem B L hy yj
      rw [vy] at memY
      exact memY
    exact ⟨x,hx,_,xi,lo,fun z k hon less ↦ lt_of_not_ge fun h ↦
      adj z k hon ⟨less,h.trans_lt lt⟩⟩
  have walk (k : ℕ) (lo : u.val ≤ k) (hi : k ≤ v.val) :
      let w : Fin (2*N+1+1) := ⟨k,hi.trans_lt v.isLt⟩
      Relation.ReflTransGen G (p u) (p w) ∧ Relation.ReflTransGen G (p w) (p u) := by
    induction k, lo using Nat.le_induction with
    | base => exact ⟨.refl,.refl⟩
    | succ k lo ih =>
      let w : Fin (2*N+1+1) := ⟨k, by omega⟩
      let w' : Fin (2*N+1+1) := ⟨k+1, by omega⟩
      have l := mem w lo (by change k ≤ _; omega)
      have r := mem w' (by change _ ≤ k+1; omega) hi
      exact ⟨(ih (by omega)).1.tail ⟨l,r,ha,rfl,.inl rfl⟩,
        .head ⟨r,l,ha,rfl,.inr rfl⟩ (ih (by omega)).2⟩
  dsimp only [f]
  rw [ux,vy]
  exact walk _ ij le_rfl

private theorem pathsAcrossStrandCut_aux_edge (unc : Uncrossed L)
    {𝒯 : Set K} {D : Set (Vertex R C K N)} {x y : Vertex R C K N}
    (h : x ∈ D ∧ y ∈ D ∧ Γ L 𝒯 x y) :
    Relation.ReflTransGen (link (net (pathsAcrossStrandCut_aux_plan B L) 𝒯)
      (pathsAcrossStrandCut_aux_expand B L D))
      (pathsAcrossStrandCut_aux_node B L x) (pathsAcrossStrandCut_aux_node B L y) := by
  obtain ⟨hx,hy,a,ha,⟨i,j,xi,yj,_,adj⟩ | ⟨c,hc,edge⟩⟩ := h
  · rcases le_total i j with ij | ji
    · rw [min_eq_left ij,max_eq_right ij] at adj
      exact (pathsAcrossStrandCut_aux_interval B L ha hx hy xi yj ij adj).1
    rw [min_eq_right ji,max_eq_left ji] at adj
    exact (pathsAcrossStrandCut_aux_interval B L ha hy hx yj xi ji adj).2
  have gap : L.IsGap a (L.gap a c) := ⟨unc.1 _ _ hc,hc.2⟩
  have con : Track.contacts (pathsAcrossStrandCut_aux_plan B L) a c := by
    obtain ⟨⟨i,hi,left⟩,j,hj,right⟩ := hc
    refine ⟨⟨i,hi,?_⟩,j,hj,?_⟩ <;>
      simp only [pathsAcrossStrandCut_aux_plan, Fin.lt_def, Fin.le_def] at left right ⊢ <;> omega
  have hon : OnStrand L a (.inr (.inl (a,L.gap a c))) (2*(L.gap a c).val) := ⟨rfl,gap,rfl⟩
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .single ⟨pathsAcrossStrandCut_aux_mem B L hx hon,hy,ha,con,rfl⟩
  · exact .single ⟨hx,pathsAcrossStrandCut_aux_mem B L hy hon,ha,con,rfl⟩

private theorem pathsAcrossStrandCut_aux_bound {b t k : ℕ} (unc : Uncrossed L)
    (cap : constrained (pathsAcrossStrandCut_aux_plan B L) b)
    {𝒯 : Set K} {a : K} (ha : a ∈ 𝒯) (D : Fin t → Set (Vertex R C K N))
    (dis : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (across : ∀ i, AcrossCut L 𝒯 a k (D i)) : t ≤ b := by
  apply cap 𝒯 a ha k (fun i ↦ pathsAcrossStrandCut_aux_expand B L (D i))
  refine ⟨fun _ _ ne ↦ pathsAcrossStrandCut_aux_disjoint B L (dis ne), ?_⟩
  intro i
  obtain ⟨x,hx,y,hy,⟨s,lo,xs⟩,⟨r,hi,yr⟩,walk⟩ := across i
  obtain ⟨u,e,rfl⟩ := pathsAcrossStrandCut_aux_point B L xs
  obtain ⟨v,g,rfl⟩ := pathsAcrossStrandCut_aux_point B L yr
  refine ⟨_,⟨u,e.symm,lo⟩,_,⟨v,g.symm,hi⟩,pathsAcrossStrandCut_aux_mem B L hx xs,
    pathsAcrossStrandCut_aux_mem B L hy yr,?_⟩
  exact Relation.ReflTransGen.lift' (p := link (net (pathsAcrossStrandCut_aux_plan B L) 𝒯)
    (pathsAcrossStrandCut_aux_expand B L (D i))) (pathsAcrossStrandCut_aux_node B L)
    (fun _ _ h ↦ pathsAcrossStrandCut_aux_edge B L unc h) _ _ walk

end

/-- Lemma D.34, Claim 3 (Paths across a strand cut). Assume the chart, (∗), the cuts
of Claim 2 and the final strand bound k₁ of the proof. For any set 𝒯 of strands and
any cut of one of them, at most b(|𝒯|) disjoint paths in Γ𝒯 cross the cut. -/
private theorem packingAcrossStrandCut (h n m k₁ : ℕ) (_hh : 1 ≤ h) (_hn : 3 ≤ n) (_hm : 1 ≤ m) :
    ∃ b : ℕ → ℕ, ∀ {R C S T : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
      (B : ChartData R C S T), BorderedChart h B → ShortJumps B n m →
      ∀ {K : ℕ → Type} [∀ j, Fintype (K j)] {N : ℕ} (L : ∀ j, Strands B.A (K j) N),
      CuttingStages n L → Fintype.card (K n) ≤ k₁ →
      ∀ 𝒯 : Set (K n), ∀ a ∈ 𝒯, ∀ k t : ℕ, ∀ D : Fin t → Set (Vertex R C (K n) N),
        Pairwise (fun i j ↦ Disjoint (D i) (D j)) →
        (∀ i, AcrossCut (L n) 𝒯 a k (D i)) → t ≤ b 𝒯.ncard := by
  obtain _ | d := n
  · omega
  choose f bound using Shared.Jump.boundedFamily h d m
  obtain ⟨b,cap⟩ := Shared.TrackNet.packing f k₁
  refine ⟨fun _ ↦ b, ?_⟩
  intro R C S T _ _ _ _ B good short K _ N L stages size 𝒯 a ha k t D dis across
  obtain ⟨preserved, returns⟩ := cuttingInStages h (d+1) m _hh _hn _hm B good short L stages
  have unc := preserved (d+1) (by omega) le_rfl
  have rest : Shared.Packet.restrained (asPlan B (L (d+1))) d := by
    intro l t lt p x flag loop fam
    by_cases le : 1 ≤ l
    · exact returns p x (by omega) ⟨le,loop⟩ (ofFamily B _ p x flag fam)
    exact firstStage B _ (by omega) p x flag loop fam
  refine pathsAcrossStrandCut_aux_bound B _ unc ?_ ha D dis across
  apply cap _ size
  apply pathsAcrossStrandCut_aux_limited
  intro l t p x loop fam inj
  exact bound l (asPlan B (L (d+1))) p x true (validChart B good.2.2) good.1 good.2.1 unc.1 loop fam inj rest
    (pathsAcrossStrandCut_aux_omit B short)

-- At each stage take the union of the cuts for the itineraries starting on each strand.
-- Keep the earlier partitions as witnesses, including their bounds.
private theorem boundedCuttingStages (h n m : ℕ) (hh : 1 ≤ h) (hn : 3 ≤ n) (hm : 1 ≤ m)
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ k : ℕ, ∀ {R C S T : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
      (B : ChartData R C S T), BorderedChart h B → ShortJumps B n m →
      ∃ (K : ℕ → Type) (_ : ∀ j, Fintype (K j)) (N : ℕ) (L : ∀ j, Strands B.A (K j) N),
        CuttingStages s L ∧ ∀ j, 1 ≤ j → j ≤ s → Fintype.card (K j) ≤ k := by
  induction s, hs using Nat.le_induction with
  | base =>
    obtain ⟨k, start⟩ := uncrossedStrands h hh
    refine ⟨k, ?_⟩
    intro R C S T _ _ _ _ B good _
    obtain ⟨K, inst, N, L, size, unc⟩ := start B good
    exact ⟨fun _ ↦ K, fun _ ↦ inst, N, fun _ ↦ L,
      ⟨unc, fun _ lo hi ↦ (hi.not_ge lo).elim⟩, fun _ _ _ ↦ size⟩
  | succ d hd ih =>
    obtain ⟨k, earlier⟩ := ih
    obtain ⟨r, cut⟩ := cuttingOneItinerary h n m d hh hn hm
    refine ⟨max k (k * 2 ^ (k ^ (d + 2) * r)), ?_⟩
    intro R C S T _ _ _ _ B good short
    obtain ⟨K, inst, N, L, stages, small⟩ := earlier B good short
    have unc := uncrossedAfterCuts B L stages d hd le_rfl
    choose! F size gap hit using fun (τ : Fin (d + 2) → K d) (hτ : Itinerary τ) ↦
      cut B (L d) τ good short unc hτ
    let paths (a : K d) := {τ : Fin (d + 2) → K d | Itinerary τ ∧ τ 0 = a}
    let H (a : K d) := ⋃ τ ∈ paths a, F τ
    have few (a : K d) : (H a).ncard ≤ k ^ (d + 2) * r := by
      have count : (paths a).ncard ≤ k ^ (d + 2) := by
        apply le_trans (Set.ncard_le_card _)
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
        exact Nat.pow_le_pow_left (small d hd le_rfl) _
      exact (Shared.Interpolation.unionBound (paths a) F r
        (fun τ hτ ↦ size τ hτ.1)).trans (Nat.mul_le_mul_right r count)
    obtain ⟨J, inst', M, g, bound, ref⟩ :=
      Shared.Track.refineLists (asPlan B (L d)) H _ few
    let L' : Strands B.A J N := ⟨M.place, M.pos, M.gap, M.base, M.distinct, M.read⟩
    have step : CutStage (L d) L' d := by
      refine ⟨H, g, ?_, ?_, ref.part, funext ref.row, ref.gap, ref.same⟩
      · intro a u hu
        obtain ⟨τ, hτ, hu⟩ := Set.mem_iUnion₂.mp hu
        rw [← hτ.2]
        exact gap τ hτ.1 u hu
      intro τ hτ t c par many
      obtain ⟨u, hu, ends⟩ := hit τ hτ c par many
      exact ⟨u, Set.mem_iUnion₂.mpr ⟨τ, ⟨hτ, rfl⟩, hu⟩, ends⟩
    let P (j : ℕ) : Σ I : Type, Fintype I × Strands B.A I N :=
      if j = d + 1 then ⟨J, inst', L'⟩ else ⟨K j, inst j, L j⟩
    have prev (j : ℕ) (hj : j ≤ d) : P j = ⟨K j, inst j, L j⟩ := ite_eq_right (by omega)
    have last : P (d + 1) = ⟨J, inst', L'⟩ := ite_eq_left rfl
    refine ⟨fun j ↦ (P j).1, fun j ↦ (P j).2.1, N, fun j ↦ (P j).2.2, ⟨?_, ?_⟩, ?_⟩
    · change Uncrossed (P 1).2.2
      rw [prev 1 hd]
      exact stages.1
    · intro j hj lt
      change CutStage (P j).2.2 (P (j + 1)).2.2 j
      rw [prev j (Nat.le_of_lt_succ lt)]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with hlt | rfl
      · rw [prev (j + 1) hlt]
        exact stages.2 j hj hlt
      · rw [last]
        exact step
    intro j hj le
    change @Fintype.card (P j).1 (P j).2.1 ≤ _
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · rw [prev j (Nat.le_of_lt_succ lt)]
      exact le_max_of_le_left (small j hj (Nat.le_of_lt_succ lt))
    · rw [last]
      exact le_max_of_le_right (bound.trans (Nat.mul_le_mul_right _ (small d hd le_rfl)))

/-- Lemma D.34, Claim 3 (Paths across a strand cut). Bounds k₁ and b depend only on h, n, m.
Every finite bordered chart satisfying (∗) admits the cuts of Claim 2 with at most k₁ strands
at each stage. For every sequence of cuts ending with at most k₁ strands, take any set 𝒯 of
final strands and cut one of them. At most b(|𝒯|) vertex-disjoint paths in Γ𝒯 cross the cut. -/
theorem pathsAcrossStrandCut (h n m : ℕ) (_hh : 1 ≤ h) (_hn : 3 ≤ n) (_hm : 1 ≤ m) :
    ∃ (k₁ : ℕ) (b : ℕ → ℕ), ∀ {R C S T : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
      (B : ChartData R C S T), BorderedChart h B → ShortJumps B n m →
      (∃ (K : ℕ → Type) (_ : ∀ j, Fintype (K j)) (N : ℕ) (L : ∀ j, Strands B.A (K j) N),
        CuttingStages n L ∧ ∀ j, 1 ≤ j → j ≤ n → Fintype.card (K j) ≤ k₁) ∧
      ∀ {K : ℕ → Type} [∀ j, Fintype (K j)] {N : ℕ} (L : ∀ j, Strands B.A (K j) N),
      CuttingStages n L → Fintype.card (K n) ≤ k₁ →
      ∀ 𝒯 : Set (K n), ∀ a ∈ 𝒯, ∀ k t : ℕ, ∀ D : Fin t → Set (Vertex R C (K n) N),
        Pairwise (fun i j ↦ Disjoint (D i) (D j)) →
        (∀ i, AcrossCut (L n) 𝒯 a k (D i)) → t ≤ b 𝒯.ncard := by
  obtain ⟨k₁, stages⟩ := boundedCuttingStages h n m _hh _hn _hm n (by omega)
  obtain ⟨b, pack⟩ := packingAcrossStrandCut h n m k₁ _hh _hn _hm
  refine ⟨k₁, b, ?_⟩
  intro R C S T _ _ _ _ B good short
  exact ⟨stages B good short, pack B good short⟩

end GroupOptimization.DeltaModularIP
end
