import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.OrderlyContactsHelpers
import GroupOptimization.DeltaModularIP.Shared.Piercing.Two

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

variable {C : (underlying H').ConnectedComponent}

variable {C : (underlying H').ConnectedComponent}

open private GainGraphs.duplicate_tails from GroupOptimization.EP.GainGraph

section

omit [Fintype V] [Fintype E] [DecidableEq V]

open scoped Classical

private def disjointPathsAcrossCut_aux_step (τ : EulerTour H' C)
    (𝓢 : Finset (Set (Fin τ.n))) (x y : Fin τ.n) : Prop :=
  τ.v x = τ.v y ∨ (∃ Q ∈ 𝓢, x ∈ Q ∧ y ∈ Q) ∧
    (x.val + 1 = y.val ∨ y.val + 1 = x.val)

/-- Reachability using only the indicated positions, suppressing component vertices. -/
private def disjointPathsAcrossCut_aux_reach (τ : EulerTour H' C)
    (𝓢 : Finset (Set (Fin τ.n))) (W : Set (Fin τ.n)) (x y : Fin τ.n) : Prop :=
  ∀ D : Set (Fin τ.n), x ∈ D →
    (∀ i ∈ W, ∀ j ∈ W, disjointPathsAcrossCut_aux_step τ 𝓢 i j → i ∈ D → j ∈ D) → y ∈ D

private theorem disjointPathsAcrossCut_aux_symm (τ : EulerTour H' C)
    {𝓢 W x y} (h : disjointPathsAcrossCut_aux_reach τ 𝓢 W x y) :
    disjointPathsAcrossCut_aux_reach τ 𝓢 W y x := by
  intro D hy step
  by_contra hx
  apply h Dᶜ hx _ hy
  intro i hi j hj e a b
  apply a
  apply step j hj i hi _ b
  rcases e with e|⟨⟨Q,hQ,u,v⟩,eq⟩
  · exact Or.inl e.symm
  exact Or.inr ⟨⟨Q,hQ,v,u⟩,eq.symm⟩

private def disjointPathsAcrossCut_aux_across (τ : EulerTour H' C)
    (𝓢 𝓣 : Finset (Set (Fin τ.n))) (L R W : Set (Fin τ.n)) : Prop :=
  W ⊆ positions 𝓣 ∧ ∃ x ∈ W, x ∈ L ∧ ∃ y ∈ W, y ∈ R ∧
    disjointPathsAcrossCut_aux_reach τ 𝓢 W x y

private def disjointPathsAcrossCut_aux_support (τ : EulerTour H' C)
    {𝓣 L R} (P : PathAcross τ 𝓣 L R) : Set (Fin τ.n) :=
  {x | ∃ i : ↥(positions 𝓣), i.val = x ∧ Sum.inl i ∈ P.path.val.support}

private theorem disjointPathsAcrossCut_aux_project (τ : EulerTour H' C)
    {𝓢 𝓣 : Finset (Set (Fin τ.n))} (sub : 𝓣 ⊆ 𝓢) {L R} (P : PathAcross τ 𝓣 L R) :
    disjointPathsAcrossCut_aux_across τ 𝓢 𝓣 L R (disjointPathsAcrossCut_aux_support τ P) := by
  let W := disjointPathsAcrossCut_aux_support τ P
  refine ⟨?_,_,⟨P.start,rfl,P.path.val.start_mem_support⟩,P.left,_,
    ⟨P.finish,rfl,P.path.val.end_mem_support⟩,P.right,?_⟩
  · rintro _ ⟨i,rfl,_⟩
    exact i.property
  intro D hx step
  let ok : ↥(positions 𝓣) ⊕ ↥C.supp → Prop
    | .inl i => i.val ∈ D
    | .inr v => ∃ i ∈ W, τ.v i = v.val ∧ i ∈ D
  have advance {u v} (e : (layoutGraph τ 𝓣).Adj u v)
      (hu : u ∈ P.path.val.support) (hv : v ∈ P.path.val.support) (h : ok u) : ok v := by
    cases u with
    | inl i =>
      have hi : i.val ∈ W := ⟨i,rfl,hu⟩
      cases v with
      | inl j =>
        apply step _ hi j.val ⟨j,rfl,hv⟩ _ h
        rcases e.2 with ⟨eq,Q,hQ,a,b⟩|⟨eq,Q,hQ,a,b⟩
        · exact Or.inr ⟨⟨Q,sub hQ,a,b⟩,Or.inl eq⟩
        exact Or.inr ⟨⟨Q,sub hQ,b,a⟩,Or.inr eq⟩
      | inr v => exact ⟨_,hi,e.2.resolve_right id,h⟩
    | inr u =>
      obtain ⟨i,hi,eq,h⟩ := h
      cases v with
      | inl j => exact step _ hi j.val ⟨j,rfl,hv⟩ (Or.inl
          (eq.trans (show τ.v j.val = u.val from e.2.resolve_left id).symm)) h
      | inr => exact (e.2.elim id id).elim
  have along {u v} (p : (layoutGraph τ 𝓣).Walk u v)
      (mem : ∀ x ∈ p.support, x ∈ P.path.val.support) (h : ok u) : ok v := by
    induction p with
    | nil => exact h
    | cons e p ih =>
      apply ih (fun x hx ↦ mem _ (List.mem_cons_of_mem _ hx))
      exact advance e (mem _ (by simp)) (mem _ (List.mem_cons_of_mem _ p.start_mem_support)) h
  exact along P.path.val (fun _ h ↦ h) hx

private theorem disjointPathsAcrossCut_aux_detour (τ : EulerTour H' C)
    {𝓢} (hs : Tracks τ 𝓢) {𝓣 : Finset (Set (Fin τ.n))} (sub : 𝓣 ⊆ 𝓢)
    {T} (hT : T ∈ 𝓣) {L R W} (hc : Cut T L R)
    (hw : disjointPathsAcrossCut_aux_across τ 𝓢 𝓣 L R W)
    (ind : ¬ ∃ x ∈ W, x ∈ L ∧ ∃ y ∈ W, y ∈ R ∧ x.val + 1 = y.val) :
    ∃ u ∈ W, u ∈ L ∧ ∃ x ∈ W \ T, τ.v u = τ.v x ∧
    ∃ v ∈ W, v ∈ R ∧ ∃ y ∈ W \ T, τ.v y = τ.v v ∧
      disjointPathsAcrossCut_aux_reach τ 𝓢 (W \ T) x y := by
  let M := W \ T
  let active (y : Fin τ.n) := ∃ u ∈ W, u ∈ L ∧ ∃ x ∈ M, τ.v u = τ.v x ∧
    disjointPathsAcrossCut_aux_reach τ 𝓢 M x y
  have left : L ⊆ T := hc.2.2.1.symm ▸ Set.subset_union_left
  have right : R ⊆ T := hc.2.2.1.symm ▸ Set.subset_union_right
  have out {i j} (hi : i ∈ T) (hj : j ∉ T)
      (h : disjointPathsAcrossCut_aux_step τ 𝓢 i j) : τ.v i = τ.v j := by
    rcases h with h|⟨⟨Q,hQ,a,b⟩,_⟩
    · exact h
    exact (hj ((orderlyContacts_aux_unique τ hs hQ (sub hT) a hi) ▸ b)).elim
  obtain ⟨_,u,hu,ul,v,hv,vr,path⟩ := hw
  by_contra bad
  let D := {i | i ∈ L ∨ (i ∉ T ∧ active i)}
  have done : v ∈ D := by
    apply path D (Or.inl ul)
    intro i hi j hj h mem
    by_cases hL : j ∈ L
    · exact Or.inl hL
    by_cases hJ : j ∈ T
    · have hR : j ∈ R := (show j ∈ L ∪ R from hc.2.2.1 ▸ hJ).resolve_left hL
      exfalso
      rcases mem with hI|⟨ni,a⟩
      · have lt := hc.2.2.2 _ hI _ hR
        rcases h with eq|⟨_,p⟩
        · exact lt.ne ((hs.1 _ (sub hT)).2.2 (left hI) hJ eq)
        exact ind ⟨i,hi,hI,j,hj,hR,by omega⟩
      obtain ⟨r,hr,rl,x,hx,e,g⟩ := a
      have eq : τ.v i = τ.v j := by
        rcases h with h|⟨⟨Q,hQ,a,b⟩,_⟩
        · exact h
        exact (ni ((orderlyContacts_aux_unique τ hs hQ (sub hT) b hJ) ▸ a)).elim
      exact bad ⟨r,hr,rl,x,hx,e,j,hj,hR,i,⟨hi,ni⟩,eq,g⟩
    refine Or.inr ⟨hJ,?_⟩
    rcases mem with hI|⟨ni,a⟩
    · exact ⟨i,hi,hI,j,⟨hj,hJ⟩,out (left hI) hJ h,fun _ a _ ↦ a⟩
    obtain ⟨r,hr,rl,x,hx,e,g⟩ := a
    exact ⟨r,hr,rl,x,hx,e,fun D d s ↦ s i ⟨hi,ni⟩ j ⟨hj,hJ⟩ h (g D d s)⟩
  rcases done with h|h
  · exact lt_irrefl _ (hc.2.2.2 v h v vr)
  exact h.1 (right vr)

private def disjointPathsAcrossCut_aux_owned (τ : EulerTour H' C)
    (𝓢 : Finset (Set (Fin τ.n))) (T L R W : Set (Fin τ.n))
    {j : ℕ} (p : Fin (j+1) → Set (Fin τ.n)) : Prop :=
  p 0 = T ∧ p (Fin.last _) = T ∧ Function.Injective (fun i : Fin j ↦ p i.castSucc) ∧
    2 ≤ j ∧ ∃ z : Chain τ p, z.departure 0 ∈ L ∧ z.arrival (Fin.last _) ∈ R ∧
      ∀ i, z.arrival i ∈ W ∩ p i ∧ z.departure i ∈ W ∩ p i ∧
        (p i = T → z.arrival i = z.departure i) ∧
        (p i ≠ T → disjointPathsAcrossCut_aux_reach τ 𝓢 (W \ T) (z.arrival i) (z.departure i))

private theorem disjointPathsAcrossCut_aux_route (τ : EulerTour H' C)
    {𝓢} (hs : Tracks τ 𝓢) {𝓣 : Finset (Set (Fin τ.n))} (sub : 𝓣 ⊆ 𝓢)
    {T} (hT : T ∈ 𝓣) {L R W} (hc : Cut T L R)
    (hw : disjointPathsAcrossCut_aux_across τ 𝓢 𝓣 L R W)
    (ind : ¬ ∃ x ∈ W, x ∈ L ∧ ∃ y ∈ W, y ∈ R ∧ x.val + 1 = y.val) :
    ∃ j ≤ 𝓣.card, ∃ p : Fin (j+1) → Set (Fin τ.n), (∀ i, p i ∈ 𝓣) ∧
      disjointPathsAcrossCut_aux_owned τ 𝓢 T L R W p := by
  obtain ⟨u,hu,hl,x,hx,hux,v,hv,hr,y,hy,hyv,path⟩ :=
    disjointPathsAcrossCut_aux_detour τ hs sub hT hc hw ind
  let M := W \ T
  let D := {i | i ∈ M ∧ disjointPathsAcrossCut_aux_reach τ 𝓢 M x i}
  let a : 𝓣 := ⟨T,hT⟩
  -- Split T into two vertices, one for each endpoint of the detour. A simple
  -- path through this graph of tracks visits each intermediate track only once.
  let U : Option ↥𝓣 → Set (Fin τ.n)
    | none => {v}
    | some Q => if Q = a then {u} else Q.val ∩ D
  let V' (i : Option ↥𝓣) := (i.getD a).val
  have umem : u ∈ T := hc.2.2.1.symm ▸ Or.inl hl
  have vmem : v ∈ T := hc.2.2.1.symm ▸ Or.inr hr
  have us (i) : U i ⊆ W ∩ V' i := by
    cases i with
    | none => exact Set.singleton_subset_iff.mpr ⟨hv,vmem⟩
    | some Q =>
      by_cases eq : Q = a
      · subst Q; simpa [U,V',a] using And.intro hu umem
      simp only [U,ite_eq_right eq]
      exact fun _ h ↦ ⟨h.2.1.1,h.1⟩
  let G := SimpleGraph.fromRel fun i j ↦ ∃ r s, Contact τ (U i) (U j) r s
  have adj {i j} (e : G.Adj i j) : ∃ r s, Contact τ (U i) (U j) r s := by
    rcases e.2 with h | ⟨r,s,hr,hs,ne,h⟩
    · exact h
    exact ⟨s,r,hs,hr,ne.symm,h.symm⟩
  have distinct {i j} (e : G.Adj i j) : V' i ≠ V' j := by
    obtain ⟨r,s,hr,hs',ne,h⟩ := adj e
    intro eq
    exact ne ((hs.1 _ (sub (i.getD a).property)).2.2 (us i hr).2
      (show s ∈ V' i by rw [eq]; exact (us j hs').2) h)
  have cover {i} (hi : i ∈ M) : ∃ Q : 𝓣, i ∈ Q.val ∧ Q ≠ a := by
    obtain ⟨Q,hQ,hiQ⟩ := Set.mem_iUnion₂.mp (hw.1 hi.1)
    exact ⟨⟨Q,hQ⟩,hiQ,fun he ↦ hi.2 ((show Q = T from congrArg Subtype.val he) ▸ hiQ)⟩
  let S := {i | i ∈ D ∧ ∃ Q : 𝓣, i ∈ Q.val ∧ Q ≠ a ∧ G.Reachable (some a) (some Q)}
  have start : x ∈ S := by
    obtain ⟨Q,hQ,ne⟩ := cover hx
    have xd : x ∈ D := ⟨hx,fun _ h _ ↦ h⟩
    refine ⟨xd,Q,hQ,ne,SimpleGraph.Adj.reachable ?_⟩
    exact ⟨fun h ↦ ne (Option.some.inj h.symm),Or.inl ⟨u,x,by simp [U],
      by simpa [U,ne] using And.intro hQ xd,fun h ↦ hx.2 (h ▸ umem),hux⟩⟩
  have stop : y ∈ S := by
    apply path S start
    intro i hi r hR e h
    obtain ⟨hiD,Q,hQ,ne,reach⟩ := h
    have rd : r ∈ D := ⟨hR,fun P hx step ↦ step i hi r hR e (hiD.2 P hx step)⟩
    obtain ⟨B,hB,bne⟩ := cover hR
    refine ⟨rd,B,hB,bne,?_⟩
    by_cases eq : Q = B
    · rwa [← eq]
    have ne' : Q.val ≠ B.val := fun h ↦ eq (Subtype.ext h)
    have ir : i ≠ r := fun he ↦ Set.disjoint_left.mp
      (hs.2.1 (sub Q.property) (sub B.property) ne') hQ (he.symm ▸ hB)
    have ev : τ.v i = τ.v r := by
      rcases e with h|⟨⟨A,hA,hiA,hrA⟩,_⟩
      · exact h
      exact (ne' ((orderlyContacts_aux_unique τ hs (sub Q.property) hA hQ hiA).trans
        (orderlyContacts_aux_unique τ hs hA (sub B.property) hrA hB))).elim
    exact reach.trans (SimpleGraph.Adj.reachable ⟨fun h ↦ eq (Option.some.inj h),
      .inl ⟨i,r,by simpa [U,ne] using And.intro hQ hiD,
        by simpa [U,bne] using And.intro hB rd,ir,ev⟩⟩)
  obtain ⟨hyD,B,hB,ne,reach⟩ := stop
  have final : G.Adj (some B) none :=
    ⟨by simp,.inl ⟨y,v,by simpa [U,ne] using And.intro hB hyD,rfl,
      fun h ↦ hy.2 (h.symm ▸ vmem),hyv⟩⟩
  obtain ⟨P,hP⟩ := (reach.trans final.reachable).exists_isPath
  let f (i : Fin (P.length+1)) := P.getVert i.val
  have fst : f 0 = some a := P.getVert_zero
  have lst : f (Fin.last _) = none := P.getVert_length
  have inj : Function.Injective f := fun i j h ↦ Fin.ext (hP.getVert_injOn
    (show i.val ≤ P.length by omega) (show j.val ≤ P.length by omega) h)
  let p := V' ∘ f
  have pf : p 0 = T := by simp [p,fst,V',a]
  have pl : p (Fin.last _) = T := by simp [p,lst,V',a]
  have pi : Function.Injective (fun i : Fin P.length ↦ p i.castSucc) := by
    intro i j eq
    have some (k : Fin P.length) : f k.castSucc = Option.some ((f k.castSucc).getD a) := by
      cases he : f k.castSucc with
      | some => rfl
      | none => exact ((Fin.castSucc_lt_last k).ne (inj (he.trans lst.symm))).elim
    have e := congrArg Option.some (show (f i.castSucc).getD a = (f j.castSucc).getD a
      from Subtype.ext eq)
    exact Fin.castSucc_injective _ (inj ((some i).trans (e.trans (some j).symm)))
  have edge (i : Fin P.length) : G.Adj (f i.castSucc) (f i.succ) := P.adj_getVert_succ i.isLt
  have big : 2 ≤ P.length := by
    by_contra! small
    have pos : P.length ≠ 0 := by
      intro e
      have he : (0 : Fin (P.length+1)) = Fin.last _ := Fin.ext (by simp [e])
      rw [he,lst] at fst
      contradiction
    let i : Fin P.length := ⟨0,by omega⟩
    apply distinct (edge i)
    change p i.castSucc = p i.succ
    rw [show i.castSucc = 0 from rfl,show i.succ = Fin.last _ from Fin.ext
      (show 1 = P.length by omega),pf,pl]
  refine ⟨P.length,by simpa using hP.length_lt,p,fun i ↦ ((f i).getD a).property,pf,pl,pi,big,?_⟩
  choose X Y link using fun i ↦ adj (edge i)
  let dep (i : Fin (P.length+1)) := if h : i.val < P.length then X ⟨i.val,h⟩ else v
  let arr (i : Fin (P.length+1)) := if h : 0 < i.val then Y ⟨i.val-1,by omega⟩ else u
  have dx (i : Fin P.length) : dep i.castSucc = X i := by simp [dep]
  have ay (i : Fin P.length) : arr i.succ = Y i := by simp [arr]
  have dm (i) : dep i ∈ U (f i) := by
    cases i using Fin.lastCases with
    | last => simp [dep,lst,U]
    | cast i => rw [dx]; exact (link i).1
  have am (i) : arr i ∈ U (f i) := by
    cases i using Fin.cases with
    | zero => simp [arr,fst,U]
    | succ i => rw [ay]; exact (link i).2.1
  have eq₀ : dep 0 = u := by simpa [fst,U] using dm 0
  have eq₁ : arr (Fin.last _) = v := by simpa [lst,U] using am (Fin.last _)
  let z : Chain τ p := {
    arrival := arr
    departure := dep
    first := by simp [arr,eq₀]
    last := by simp [dep,eq₁]
    distinct := fun i ↦ distinct (edge i)
    link := fun i ↦ ⟨(us _ (dm _)).2,(us _ (am _)).2,by rw [dx,ay]; exact (link i).2.2⟩ }
  refine ⟨z,show dep 0 ∈ L by rwa [eq₀],show arr (Fin.last _) ∈ R by rwa [eq₁],fun i ↦ ⟨us _ (am _),us _ (dm _),?_,?_⟩⟩
  · change V' (f i) = T → arr i = dep i
    have m := am i
    have n := dm i
    intro he
    have heq : (f i).getD a = a := Subtype.ext he
    cases h : f i with
    | none =>
      simp [h,U] at m n
      exact m.trans n.symm
    | some Q =>
      have e : Q = a := by simpa [h] using heq
      simp [h,e,U] at m n
      exact m.trans n.symm
  · change V' (f i) ≠ T → disjointPathsAcrossCut_aux_reach τ 𝓢 M (arr i) (dep i)
    have m := am i
    have n := dm i
    intro he
    cases h : f i with
    | none => simp [h,V',a] at he
    | some Q =>
      have neq : Q ≠ a := by intro eq; simp [h,V',eq,a] at he
      simp only [h,U,ite_eq_right neq] at m n
      exact fun P hy step ↦ n.2.2 P (disjointPathsAcrossCut_aux_symm τ m.2.2 P hy step) step

variable {I : Type} {k n j : ℕ}

private def disjointPathsAcrossCut_aux_limit (τ : EulerTour H' C)
    (𝓢 𝓣 : Finset (Set (Fin τ.n))) (k : ℕ) : Prop :=
  ∀ T ∈ 𝓣, ∀ L R, Cut T L R → ∀ (I : Type) (D : Finset I) (W : I → Set (Fin τ.n)),
    (∀ i ∈ D, disjointPathsAcrossCut_aux_across τ 𝓢 𝓣 L R (W i)) →
    (D : Set I).Pairwise (fun i j ↦ Disjoint (W i) (W j)) → D.card ≤ k

private theorem disjointPathsAcrossCut_aux_thin (D : Finset I)
    (x y : I → Fin j → Fin n)
    (crowd : ∀ l t, (D.filter fun i ↦ t ∈ Set.uIcc (x i l) (y i l)).card ≤ k)
    (S : Finset (Fin j)) :
    ∃ A ⊆ D, D.card ≤ k ^ S.card * A.card ∧
      ∀ l ∈ S, (A : Set I).Pairwise fun i r ↦
        Disjoint (Set.uIcc (x i l) (y i l)) (Set.uIcc (x r l) (y r l)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨D,Subset.rfl,by simp,by simp⟩
  | @insert l S hl ih =>
    obtain ⟨B,sub,bound,sep⟩ := ih
    let a i := min (x i l) (y i l)
    let b i := max (x i l) (y i l)
    obtain ⟨A,hA,dis,hit⟩ := Shared.Piercing.earliest a b B (fun i _ ↦ min_le_max)
    let F t := D.filter fun i ↦ t ∈ Set.uIcc (x i l) (y i l)
    have cover : B ⊆ A.biUnion (fun r ↦ F (b r)) := by
      intro i hi
      obtain ⟨r,hr,h⟩ := hit i hi
      exact mem_biUnion.mpr ⟨_,hr,mem_filter.mpr ⟨sub hi,h⟩⟩
    have le := (card_le_card cover).trans (card_biUnion_le_card_mul A _ k (fun r _ ↦ crowd l (b r)))
    refine ⟨A,hA.trans sub,bound.trans ?_,?_⟩
    · rw [card_insert_of_notMem hl,pow_succ,mul_assoc,mul_comm k]
      exact Nat.mul_le_mul_left _ le
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact dis
    exact (sep t ht).mono hA

/-- At most one support contains t. The other supports whose spans cover t
cross a cut on Q without visiting T along the crossing, so induction applies. -/
private theorem disjointPathsAcrossCut_aux_crowd (τ : EulerTour H' C)
    {𝓢 𝓣 : Finset (Set (Fin τ.n))} (hs : Tracks τ 𝓢) (sub : 𝓣 ⊆ 𝓢)
    {T : Set (Fin τ.n)} (hT : T ∈ 𝓣)
    (lim : disjointPathsAcrossCut_aux_limit τ 𝓢 (𝓣.erase T) k)
    {D : Finset I} (W : I → Set (Fin τ.n))
    (inside : ∀ i ∈ D, W i ⊆ positions 𝓣)
    (dj : (D : Set I).Pairwise fun i r ↦ Disjoint (W i) (W r))
    {Q} (hq : Q ∈ 𝓣) (x y : I → Fin τ.n)
    (mem : ∀ i ∈ D, x i ∈ W i ∩ Q ∧ y i ∈ W i ∩ Q ∧ (Q = T → x i = y i) ∧
      (Q ≠ T → disjointPathsAcrossCut_aux_reach τ 𝓢 (W i \ T) (x i) (y i))) (t) :
    (D.filter fun i ↦ t ∈ Set.uIcc (x i) (y i)).card ≤ 1+k := by
  let F := D.filter fun i ↦ t ∈ Set.uIcc (x i) (y i)
  let B := F.filter fun i ↦ t ∉ W i
  have size : (F.filter fun i ↦ t ∈ W i).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi r hr
    obtain ⟨fi,p⟩ := mem_filter.mp hi
    obtain ⟨fr,q⟩ := mem_filter.mp hr
    by_contra ne
    exact Set.disjoint_left.mp (dj (mem_filter.mp fi).1 (mem_filter.mp fr).1 ne) p q
  change F.card ≤ _
  rw [← card_filter_add_card_filter_not (s := F) (fun i ↦ t ∈ W i)]
  apply Nat.add_le_add size
  change B.card ≤ k
  by_cases empty : B = ∅
  · simp [empty]
  let L := {s ∈ Q | s < t}
  let R := {s ∈ Q | t ≤ s}
  have data (i) (hi : i ∈ B) : i ∈ D ∧
      ((x i ∈ L ∧ y i ∈ R) ∨ (y i ∈ L ∧ x i ∈ R)) := by
    obtain ⟨fi,miss⟩ := mem_filter.mp hi
    obtain ⟨di,ht⟩ := mem_filter.mp fi
    obtain ⟨a,b,_⟩ := mem i di
    have ex : x i ≠ t := fun h ↦ miss (h ▸ a.1)
    have ey : y i ≠ t := fun h ↦ miss (h ▸ b.1)
    refine ⟨di,?_⟩
    rcases Set.mem_uIcc.mp ht with h|h
    · exact .inl ⟨⟨a.2,h.1.lt_of_ne ex⟩,b.2,h.2⟩
    exact .inr ⟨⟨b.2,h.1.lt_of_ne ey⟩,a.2,h.2⟩
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨di,side⟩ := data i hi
  have neq : Q ≠ T := by
    intro eq
    have e := (mem i di).2.2.1 eq
    rcases side with ⟨p,q⟩|⟨p,q⟩ <;> have := p.2 <;> have := q.2 <;> omega
  have cut : Cut Q L R := by
    have ne : L.Nonempty ∧ R.Nonempty := by
      rcases side with ⟨p,q⟩|⟨p,q⟩ <;> exact ⟨⟨_,p⟩,_,q⟩
    exact ⟨ne.1,ne.2,by ext; simp [L,R]; grind,fun _ a _ b ↦ a.2.trans_le b.2⟩
  refine lim Q (mem_erase.mpr ⟨neq,hq⟩) L R cut I B (fun i ↦ W i \ T) ?_ ?_
  · intro r hr
    obtain ⟨dr,side⟩ := data r hr
    obtain ⟨a,b,_,path⟩ := mem r dr
    have inQ (w) (hw : w ∈ Q) : w ∉ T := by
      exact fun h' ↦ Set.disjoint_left.mp (hs.2.1 (sub hq) (sub hT) neq) hw h'
    refine ⟨?_,?_⟩
    · rintro w ⟨p,q⟩
      obtain ⟨S,hS,g⟩ := Set.mem_iUnion₂.mp (inside r dr p)
      exact Set.mem_iUnion₂.mpr ⟨_,mem_erase.mpr ⟨fun eq ↦ q (eq ▸ g),hS⟩,g⟩
    rcases side with ⟨p,q⟩|⟨p,q⟩
    · exact ⟨_,⟨a.1,inQ _ a.2⟩,p,_,⟨b.1,inQ _ b.2⟩,q,path neq⟩
    exact ⟨_,⟨b.1,inQ _ b.2⟩,p,_,⟨a.1,inQ _ a.2⟩,q,disjointPathsAcrossCut_aux_symm τ (path neq)⟩
  exact fun _ hi _ hj h ↦ (dj (data _ hi).1 (data _ hj).1 h).mono Set.sdiff_subset Set.sdiff_subset

/-- Fix the list of tracks before thinning the spans. Disjoint spans on this
list give parallel returns, with singleton spans at the last occurrence of T. -/
private theorem disjointPathsAcrossCut_aux_group (τ : EulerTour H' C)
    {𝓢 𝓣 : Finset (Set (Fin τ.n))} (hs : Tracks τ 𝓢) (sub : 𝓣 ⊆ 𝓢)
    (hr : FewParallelReturns τ 𝓢 a b) {T L R} (hT : T ∈ 𝓣) (hc : Cut T L R)
    (lim : disjointPathsAcrossCut_aux_limit τ 𝓢 (𝓣.erase T) k)
    {D : Finset I} (W : I → Set (Fin τ.n))
    (inside : ∀ i ∈ D, W i ⊆ positions 𝓣)
    (dj : (D : Set I).Pairwise fun i r ↦ Disjoint (W i) (W r))
    (p : Fin (j+1) → Set (Fin τ.n)) (hp : ∀ i, p i ∈ 𝓣)
    (owned : ∀ i ∈ D, disjointPathsAcrossCut_aux_owned τ 𝓢 T L R (W i) p) :
    D.card ≤ (1+k)^j * cRet a b := by
  by_cases empty : D = ∅
  · simp [empty]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨first,last,inj,big,_⟩ := owned i hi
  choose z left right mem using fun i : D ↦ (owned i i.property).2.2.2.2
  let U := (univ : Finset ↥D)
  have dis : (U : Set ↥D).Pairwise fun i r ↦ Disjoint (W i) (W r) :=
    fun i _ r _ ne ↦ dj i.property r.property (mt Subtype.ext ne)
  let x (i : D) (l : Fin j) := (z i).arrival l.castSucc
  let y (i : D) (l : Fin j) := (z i).departure l.castSucc
  have crowd (l : Fin j) (t) :
      (U.filter fun i ↦ t ∈ Set.uIcc (x i l) (y i l)).card ≤ 1+k :=
    disjointPathsAcrossCut_aux_crowd τ hs sub hT lim (fun i : D ↦ W i)
      (fun i _ ↦ inside _ i.property) dis (hp l.castSucc) _ _ (fun i _ ↦ mem i l.castSucc) t
  obtain ⟨A,_,size,sep⟩ := disjointPathsAcrossCut_aux_thin U x y crowd univ
  let f := A.equivFin.symm
  let F (i : Fin A.card) := (f i).val
  have fi : Function.Injective F := fun _ _ h ↦ f.injective (Subtype.ext h)
  have par : Parallel (z ∘ F) := by
    intro l u v ne
    cases l using Fin.lastCases with
    | cast l => exact sep l (mem_univ _) (f u).property (f v).property (fi.ne ne)
    | last =>
      have d := dis (mem_univ (F u)) (mem_univ (F v)) (fi.ne ne)
      have inW r : (z r).span (Fin.last j) ⊆ W r := by
        rw [Chain.span,(z r).last,Set.uIcc_self]
        exact Set.singleton_subset_iff.mpr (mem _ _).1.1
      exact d.mono (inW _) (inW _)
  have bound := hr j A.card p (fun i ↦ sub (hp i)) (z ∘ F)
    ⟨big,first.trans last.symm,inj,par,L,R,first.symm ▸ hc,
      Or.inl (fun u ↦ ⟨left _,right _⟩)⟩
  simp only [U,card_univ,Fintype.card_coe,Fintype.card_fin] at size
  exact size.trans (Nat.mul_le_mul_left _ bound.le)

private theorem disjointPathsAcrossCut_aux_count (τ : EulerTour H' C)
    {𝓢 𝓣 : Finset (Set (Fin τ.n))} (hs : Tracks τ 𝓢) (sub : 𝓣 ⊆ 𝓢)
    (hr : FewParallelReturns τ 𝓢 a b) {T L R} (hT : T ∈ 𝓣) (hc : Cut T L R)
    (lim : disjointPathsAcrossCut_aux_limit τ 𝓢 (𝓣.erase T) k)
    (D : Finset I) (W : I → Set (Fin τ.n))
    (ac : ∀ i ∈ D, disjointPathsAcrossCut_aux_across τ 𝓢 𝓣 L R (W i))
    (dj : (D : Set I).Pairwise fun i r ↦ Disjoint (W i) (W r)) :
    D.card ≤ 1 + (1+k)^𝓣.card * (𝓣.card+1)^(𝓣.card+1) * cRet a b := by
  let direct (i : I) := ∃ x ∈ W i, x ∈ L ∧ ∃ y ∈ W i, y ∈ R ∧ x.val + 1 = y.val
  rw [← card_filter_add_card_filter_not (s := D) direct]
  apply Nat.add_le_add
  · apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨a,x,hx,l,y,_,r,eq⟩ := mem_filter.mp hi
    obtain ⟨b,z,hz,l',w,_,r',eq'⟩ := mem_filter.mp hj
    have h₁ := hc.2.2.2 _ l _ r'
    have h₂ := hc.2.2.2 _ l' _ r
    have same : x = z := by omega
    by_contra ne
    exact Set.disjoint_left.mp (dj a b ne) hx (same.symm ▸ hz)
  let J := Σ l : Fin (𝓣.card+1), Fin l.val → ↥𝓣
  let p (s : J) := Fin.snoc (α := fun _ ↦ Set (Fin τ.n)) (fun i ↦ (s.2 i).val) T
  have mem (s : J) (i : Fin (s.1.val+1)) : p s i ∈ 𝓣 := by
    cases i using Fin.lastCases <;> simp [p,hT]
  let B (s : J) := D.filter fun i ↦ disjointPathsAcrossCut_aux_owned τ 𝓢 T L R (W i) (p s)
  have cover : (D.filter fun i ↦ ¬ direct i) ⊆ univ.biUnion B := by
    intro i hi
    obtain ⟨h,ind⟩ := mem_filter.mp hi
    obtain ⟨j,le,q,hq,own⟩ := disjointPathsAcrossCut_aux_route τ hs sub hT hc (ac i h) ind
    let s : J := ⟨⟨j,Nat.lt_succ_of_le le⟩,fun l ↦ ⟨_,hq l.castSucc⟩⟩
    have eq : p s = q := by
      funext l
      change Fin (j+1) at l
      cases l using Fin.lastCases with
      | last => simp [p,s,own.2.1]
      | cast l => simp [p,s]
    refine mem_biUnion.mpr ⟨s,mem_univ _,mem_filter.mpr ⟨h,?_⟩⟩
    change disjointPathsAcrossCut_aux_owned τ 𝓢 T L R (W i) (j := j) (p s)
    rwa [eq]
  have bound (s : J) (_ : s ∈ univ) : (B s).card ≤ (1+k)^𝓣.card * cRet a b := by
    apply le_trans (disjointPathsAcrossCut_aux_group τ hs sub hr hT hc lim (D := B s) W
      (fun i h ↦ (ac i (mem_filter.mp h).1).1) (dj.mono (filter_subset _ _)) (p s) (mem s)
      (fun i h ↦ (mem_filter.mp h).2))
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ s.1.isLt))
  have count : (univ : Finset J).card ≤ (𝓣.card+1)^(𝓣.card+1) := by
    rw [card_univ,Fintype.card_sigma]
    apply le_trans (sum_le_card_nsmul _ _ ((𝓣.card+1)^𝓣.card) ?_)
    · rw [card_univ,Fintype.card_fin,smul_eq_mul,pow_succ,mul_comm]
    intro i _
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ i.isLt))
  apply ((card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ bound)).trans
  exact (Nat.mul_le_mul_right _ count).trans (by rw [← mul_assoc,mul_comm _ ((1+k)^𝓣.card)])

private theorem disjointPathsAcrossCut_aux_induction (τ : EulerTour H' C)
    {𝓢 : Finset (Set (Fin τ.n))} (hs : Tracks τ 𝓢) (hr : FewParallelReturns τ 𝓢 a b)
    (𝓣 : Finset (Set (Fin τ.n))) (sub : 𝓣 ⊆ 𝓢) :
    disjointPathsAcrossCut_aux_limit τ 𝓢 𝓣 (h a b 𝓣.card) := by
  intro T hT L R cut I D W ac dj
  have size : 𝓣.card = (𝓣.erase T).card + 1 := (card_erase_add_one hT).symm
  have lim := disjointPathsAcrossCut_aux_induction τ hs hr (𝓣.erase T)
    ((erase_subset _ _).trans sub)
  have bound := disjointPathsAcrossCut_aux_count τ hs sub hr hT cut lim D W ac dj
  rw [size] at bound ⊢
  rw [h]
  apply bound.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact Nat.le_mul_of_pos_left _ (by positivity)
termination_by 𝓣.card
decreasing_by exact card_erase_lt_of_mem (by assumption)

end

/-- Lemma L.7 (Disjoint paths across a cut). Among the tracks of Lemma L.6,
choose any k tracks 𝓣 and cut one of them into a prefix L and a suffix R. At most
hₖ vertex-disjoint paths of Ĥ[𝓣] join L to R, counting endpoints in disjointness. -/
theorem disjointPathsAcrossCut (hH : BalancedEnds H' a q b) (τ : EulerTour H' C)
    (𝓢 : Finset (Set (Fin τ.n))) (h𝓢 : Tracks τ 𝓢) (ho : Orderly τ 𝓢)
    (hs : 𝓢.card ≤ cTr a q b) (hr : FewParallelReturns τ 𝓢 a b)
    (𝓣 : Finset (Set (Fin τ.n))) (h𝓣 : 𝓣 ⊆ 𝓢) (T : Set (Fin τ.n)) (hT : T ∈ 𝓣)
    (L R : Set (Fin τ.n)) (hc : Cut T L R) {r : ℕ} (P : Fin r → PathAcross τ 𝓣 L R)
    (hd : Pairwise fun i j ↦ List.Disjoint (P i).path.val.support (P j).path.val.support) :
    r ≤ h a b 𝓣.card := by
  classical
  have bound := disjointPathsAcrossCut_aux_induction τ h𝓢 hr 𝓣 h𝓣 T hT L R hc
    (Fin r) univ (fun i ↦ disjointPathsAcrossCut_aux_support τ (P i))
    (fun i _ ↦ disjointPathsAcrossCut_aux_project τ h𝓣 (P i))
  rw [card_univ,Fintype.card_fin] at bound
  apply bound
  intro i _ j _ ne
  apply Set.disjoint_left.mpr
  rintro x ⟨u,hu,hi⟩ ⟨v,hv,hj⟩
  obtain rfl : u = v := Subtype.ext (hu.trans hv.symm)
  exact hd ne hi hj

end GroupOptimization.DeltaModularIP
end
