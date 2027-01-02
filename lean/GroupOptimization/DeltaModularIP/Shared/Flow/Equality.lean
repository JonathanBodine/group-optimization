import GroupOptimization.DeltaModularIP.Shared.Flow.ForcedBoard
import GroupOptimization.DeltaModularIP.Shared.Flow.OrderedTracks
import GroupOptimization.DeltaModularIP.Shared.Flow.TimeChoiceReplace
import GroupOptimization.DeltaModularIP.Shared.Gain.ConeWidth

/-! # A timed routing with a secondary relative minimality requirement

Prices are fixed before the secondary graph is chosen. Restrict
minimal replacement to its union with the original routing. Every
new step is free or was present in the first permutation, hence the
permutation completing the new routing is tight for the same prices.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths

variable {I V U : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {n : ℕ}

open Prices

/-- We may choose a smaller secondary reference graph after seeing
the prices. The same times work for each such choice. -/
theorem timeChoice :
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D H : Digraph (State V)),
      Displays f D → Displays f H → H ≤ D → ∀ S n, Sheet S → Joins D S (S.image mate) n →
      ∃ T ⊆ S, n ≤ T.card ∧ T.card ≤ 2*n ∧ ∃ u : State V → ℤ,
        ∀ G : Digraph (State V), G ≤ H → ∃ L : Linkage D T.card,
          L.starts = T ∧ L.ends = T.image mate ∧ Timed H u L ∧ RelMinimal L G := by
  intro V I inst f D H disp refs sub S n sheet j
  obtain ⟨T,st,lo,hi,cov⟩ := loose_permutation disp j
  have small : Sheet T := fun x hx m ↦ sheet _ (st hx) (st m)
  obtain ⟨σ,u,bij,edge,ok,tight⟩ :=
    Prices.extend (fun _ _ a ↦ disp.symmetric a) (Prices.symmetric refs) (Prices.nonneg H) cov
  obtain ⟨P,start,finish,old⟩ := extractPorts small bij edge
  refine ⟨T,st,lo,hi,u,?_⟩
  intro G hg
  obtain ⟨L,l,r,allowed,minimal⟩ := subReplacement P (hg.trans sub)
  have left := l.trans start
  have right := r.trans finish
  obtain ⟨τ,perm,adj,next,has,unused⟩ := completePorts L left right
  have value : ∀ x ∈ available T, u x + u (τ x) = 2 * fare H x (τ x) := by
    apply Prices.transfer bij perm tight (fun x hx ↦ ok (adj x hx))
    intro x hx
    rcases next x hx with fixed | a
    · rw [fixed,base]
      exact Prices.nonneg _ _ _
    rcases allowed a with b | b
    · have h := free (hg b)
      rw [mate_twice] at h
      rw [h]
      exact Prices.nonneg _ _ _
    have e := (old b).2
    rw [mate_twice] at e
    rw [e]
  refine ⟨L,left,right,timetable sub ok ?_ ?_,minimal⟩
  · intro x y a
    obtain ⟨m,e,ne⟩ := has a
    exact ⟨ne,by rw [← e]; exact value _ m⟩
  intro x miss
  obtain ⟨m,e⟩ := unused _ miss
  have h := value x m
  rw [e,base,mul_zero] at h
  exact h

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Counting heavy reference paths for one chosen linkage -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Tracks

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}

def allowance (K m : ℕ) := 3*m + 2 * (2^m * (K*m))

theorem count_heavy [Fintype V] (sparse : SparseSheet f R b c z K) (hz : 0 < z)
    (region : D ≤ inside f R) (anc : Anchored f R b c Q)
    (timed : Timed Q.arcGraph u P) (min : RelMinimal P (selectQuiet Q u).arcGraph) :
    (heavy P Q (2*z)).card ≤ allowance K m := by
  let E := (quiet Q u).orderEmbOfFin rfl
  let F := selectQuiet Q u
  let A (d) := sideHits P F z (side u d)
  have bound (d) : (A d).card ≤ 2^m * (K*m) :=
    sideCount sparse hz region (anc.pick E.toEmbedding) (pick_arcs Q _)
      (clean_quiet Q u) timed min d
  have sub : heavy P Q (2*z) ⊆ exceptional P Q u ∪ (A true ∪ A false).image E := by
    intro j hj
    by_cases bad : j ∈ exceptional P Q u
    · exact mem_union_left _ bad
    have good : j ∈ quiet Q u := by
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,?_⟩
      intro yes
      obtain ⟨x,mx,lo,hi,lt⟩ := (mem_filter.mp yes).2
      exact bad (mem_filter.mpr ⟨mem_univ _,x,mx,lo,hi,Or.inl lt⟩)
    obtain ⟨i,rfl⟩ : j ∈ Set.range E := by unfold E; rw [range_orderEmbOfFin]; exact good
    have hit : i ∈ heavy P F (2*z) := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    have clear : i ∉ exceptional P F u := fun h ↦ bad
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
    exact mem_union_right _ (mem_image.mpr ⟨i,either_side hit clear,rfl⟩)
  have cost : (exceptional P Q u).card ≤ 3*m := timeExceptions timed
  have both := (card_union_le _ _).trans (add_le_add (bound true) (bound false))
  rw [allowance,two_mul (2^m * (K*m))]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add cost (card_image_le.trans both)))

theorem allowance_mono (K : ℕ) : Monotone (allowance K) := by
  intro a b h
  exact add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) (Nat.mul_le_mul_left _ h)))

end GroupOptimization.DeltaModularIP.Shared.Flow.Tracks

end

/-! # Rerouting in the absence of a robust sheet fence -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}

open Tracks

theorem contactReduction :
    ∀ z K, 0 < z → ∃ B, ∀ {V I : Type} [Fintype V]
      (f : I → Dart V) (R : Finset V) (b c : ℕ),
      SparseSheet f R b c z K → Light f R b c (2*z) B := by
  intro z K hz
  refine ⟨fun n ↦ allowance K (2*n), ?_⟩
  intro V I inst f R b c sparse D region disp r Q mirror anc S n sheet req
  obtain ⟨T,sub,lo,hi,u,choose⟩ :=
    timeChoice f D Q.arcGraph disp mirror (underlying Q) S n sheet req
  obtain ⟨P,start,finish,timed,min⟩ :=
    choose (selectQuiet Q u).arcGraph (pick_arcs Q _)
  let e := Fin.castLEEmb lo
  have limit := (count_heavy sparse hz region anc timed min).trans (allowance_mono K hi)
  obtain ⟨hs,ht⟩ := pick_ends P e
  exact ⟨pick P e, hs.trans (start.subset.trans sub),
    ht.trans (finish.subset.trans (image_mono _ sub)),
    (card_le_card (pick_heavy P Q (2*z) e)).trans limit⟩

theorem sheetReduction :
    ∀ s, 2 ≤ s → ∃ z K, 0 < z ∧ 0 < K ∧ ∀ {V I : Type} [Fintype V]
      (f : I → Dart V) (R : Finset V) (b c : ℕ),
      ¬ Board f R b (2*c + 10) s → SparseSheet f R b c z K := by
  intro s hs
  obtain ⟨z,K,hz,hK,make⟩ := fenceContacts s hs
  refine ⟨z,K,hz,hK,?_⟩
  intro V I inst f R b c missing D sub sheet m r P Q pos anc min contacts
  obtain ⟨F,e,d,top,bot⟩ := make P Q pos min contacts
  exact missing ⟨D,sub,sheet,F,transferCenter sub F.cols Q anc e d top bot⟩

theorem lightReduction :
    ∀ s, 2 ≤ s → ∃ z B, 0 < z ∧ ∀ {V I : Type} [Fintype V]
      (f : I → Dart V) (R : Finset V) (b c : ℕ),
      ¬ Board f R b (2*c + 10) s → Light f R b c z B := by
  intro s hs
  obtain ⟨z,K,hz,_,sheet⟩ := sheetReduction s hs
  obtain ⟨B,light⟩ := contactReduction z K hz
  exact ⟨2*z,B,by omega,fun f R b c bad ↦ light f R b c (sheet f R b c bad)⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Forcing a square fence using only forward readings of the marks

Each selected home segment uses one reading for all its departures.
A physical return therefore gives a negative walk on its own paired
support. Neither an intermediate block nor a second round is needed.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
variable {d t : ℕ} {A : Finset V}

theorem forcedBoard :
    ∀ p b s, 2 ≤ s → ∃ d, b < d ∧ ∀ {V I : Type} [Fintype V] (f : I → Dart V)
      (R : Finset V), (lift (Set.range f)).Pack univ p → ∀ L A, Trail f R L → A ⊆ used L →
        Linked f R A → Robust f R A d → Board f R b 78 s := by
  intro p b s hs
  obtain ⟨z,K,hz,light⟩ := lightReduction s hs
  let r := p+1
  obtain ⟨k,hk,offers⟩ := simultaneous p (2*z) K r
  let n := k + r*(2*z)
  obtain ⟨t,_,select⟩ := independentSet r (K n)
  let d := b+1+t*n
  have small : b < d := by dsimp [d]; omega
  refine ⟨d,small,?_⟩
  intro V I inst f R pack M A trail sub linked robust
  by_contra missing
  have first := bothReadings f R b 3 _ _ (light f R b 6
    (fun h ↦ missing (by
      obtain ⟨D,reg,sh,F,anc⟩ := h
      exact ⟨D,reg,sh,F,fun X sz T C ↦ (anc X sz T C).trans
        (Nat.mul_le_mul_right _ (by decide))⟩)))
  have second := bothReadings f R b 17 _ _ (light f R b 34 missing)
  obtain ⟨L,S,parts⟩ := markedSegments f R A b n d t (by dsimp [n]; omega)
    small (by dsimp [d]; omega) robust M trail sub
  choose P l h cost using Homes.reroute first parts linked
  obtain ⟨e,avoid⟩ := select (fun i ↦ crowded (P i) L (2*z)) cost
  choose T inHome entry req using fun i ↦ Homes.selected parts robust small e i
    (k := k) (z := 2*z) le_rfl (P (e i)) (l _) (h _) (avoid i)
  have paths : PhysicalPaths (inside f R) (L ∘ e) :=
    ⟨fun i ↦ parts.paths.1 (e i),fun _ _ ne ↦ parts.paths.2 (e.injective.ne ne)⟩
  have sh := parts.sheet.shrink (forward_select L e)
  have samples := offers f R b 8 pack second (exterior (inside f R) (forward (L ∘ e)))
    (fun _ _ a ↦ a.1) (exterior_display (inside_display _ _) _) T
    (fun i ↦ ⟨sh.shrink ((inHome i).trans (on_segment (L ∘ e) i)),entry i,req i⟩)
  exact (Nat.not_succ_le_self p) (plainReturn f R p r _ paths pack T inHome samples)

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Reducing the long-path obstruction to a single anchored fence -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

theorem boardReduction :
    NoBoard → LongPath := by
  intro bad p a
  obtain ⟨b,s,hs,ban⟩ := bad p a
  obtain ⟨d,large,get⟩ := forcedBoard p b s hs
  refine ⟨d,by omega,?_⟩
  intro V I _ _ f R pack lim L A path sub _ linked anc stable
  exact ban f R pack lim (stable.mono large.le) (get f R pack L A path sub linked anc)

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Lifting a track to the room of a panel

A track has just one vertex in the first row, so every step enters a
cell below that row. Keeping the top root alone therefore suffices.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.PanelInterior

open Relation FenceClosure

variable {I V : Type} {f : I → Dart V} {h w m n : ℕ}
  {A B : Set V} {x y : State V}

/-- A connection survives if each of its possible intermediate sites is retained. -/
theorem keep (path : Connect f A x y)
    (all : ∀ z, Connect f A x z → Connect f A z y → z.1 ∈ B) :
    Connect f B x y := by
  have walk (z) (front : Transit f A x z) (back : Connect f A z y) : Transit f B x z := by
    induction front with
    | refl => exact .refl
    | @tail v u pre edge ih =>
      have left : Connect f A x v := ⟨path.1, pre⟩
      have link : Connect f A v u := ⟨left.last, .single edge⟩
      exact (ih (link.trans back)).tail ⟨edge.1, all u (left.trans link) back⟩
  exact ⟨all x (Connect.refl f path.1) path, walk y path.2 (Connect.refl f path.last)⟩

variable (P : Panel h w m n) (M : Mesh f h w) {S : Set (Fin m × Fin n)}
    {i j : Fin m × Fin n}

theorem mapped (edge : (lattice m n).Adj i j) :
    (lattice h w).Adj (P.index i) (P.index j) := by
  rcases edge with ⟨col, down⟩ | ⟨row, _, dir⟩ | ⟨_, _, impossible⟩
  · exact Or.inl ⟨congrArg P.atCol col, by simp [Panel.index, Panel.atRow]; omega⟩
  · refine Or.inr (Or.inl ⟨congrArg P.atRow row, trivial, ?_⟩)
    have even := P.even
    simp only [Panel.index, Panel.atCol, Panel.atRow]
    rcases dir with ⟨parity, step⟩ | ⟨parity, step⟩
    · left; constructor <;> omega
    right; constructor <;> omega
  exact impossible.elim

private theorem enters {c : Fin n} (top : ∀ u ∈ S, u.1.val = 0 → u.2 = c)
    (hi : i ∈ S) (hj : j ∈ S) (edge : (lattice m n).Adj i j) : j.1.val ≠ 0 := by
  intro zero
  rcases edge with ⟨_, down⟩ | ⟨row, _, dir⟩ | ⟨_, _, impossible⟩
  · omega
  · rw [top i hi (row ▸ zero), top j hj zero] at dir
    omega
  exact impossible

theorem lift {c : Fin n} (top : ∀ u ∈ S, u.1.val = 0 → u.2 = c)
    (start : i ∈ S) (path : Route (lattice m n) S i j) :
    Connect f (P.region M S) (M.root (P.index i)) (M.root (P.index j)) := by
  suffices j ∈ S ∧ Connect f (P.region M S) (M.root (P.index i)) (M.root (P.index j)) from
    this.2
  induction path with
  | refl =>
    exact ⟨start, Connect.refl f ⟨i, start, M.mem _, fun _ ↦ rfl⟩⟩
  | @tail u v _ step ih =>
    have below := enters top ih.1 step.2 step.1
    have sub : M.cell (P.index v) ⊆ P.region M S :=
      fun _ h ↦ ⟨v, step.2, h, fun e ↦ (below e).elim⟩
    exact ⟨step.2, ih.2.1, ih.2.2.trans (move_mono (M.step (mapped P step.1)) sub)⟩

theorem protect (path : Connect f (P.region M S) (M.root (P.index i)) (M.root (P.index j))) :
    Connect f (P.region M S ∩ P.room M) (M.root (P.index i)) (M.root (P.index j)) := by
  have sub : P.region M S ⊆ P.zone M := by
    rintro _ ⟨u, _, mem, first⟩
    exact ⟨u, Set.mem_univ _, mem, first⟩
  exact keep path fun z left right ↦ ⟨left.last, i, j, z, rfl, left.mono sub, right.mono sub⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.PanelInterior

/-! # Ordered disjoint connections in a protected panel

The grid tracks have disjoint physical regions by uniqueness of mesh
cells. Intersecting each such region with the room keeps the lifted
connection and excludes every unprotected site.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

namespace PanelInterior

variable {I V : Type} {f : I → Dart V} {h w m n : ℕ}
    (P : Panel h w m n) (M : Mesh f h w) {S T : Set (Fin m × Fin n)}

theorem apart (dis : Disjoint S T) :
    Disjoint (P.region M S ∩ P.room M) (P.region M T ∩ P.room M) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨⟨i, hi, left, _⟩, _⟩ ⟨⟨j, hj, right, _⟩, _⟩
  have eq := P.index_inj (M.separate left right)
  exact Set.disjoint_left.mp dis hi (eq.symm ▸ hj)

theorem root_mem {i : Fin m × Fin n}
    (mem : (M.root (P.index i)).1 ∈ P.region M S) : i ∈ S := by
  obtain ⟨j, hj, cell, _⟩ := mem
  exact P.index_inj (M.separate cell (M.mem _)) ▸ hj

end PanelInterior

theorem panelInterior :
    open Finset Matrix in
    open scoped Classical in
    ∀ {I V : Type} (f : I → Dart V) {h w m n : ℕ} (M : Mesh f h w) (P : Panel h w m n)
      (k : ℕ), 4*(8*k)+2 ≤ m → m % 2 = 0 →
      Separated (P.ports M) ∧ Interior f (P.room M) (P.ports M) k := by
  intro I V f h w m n M P k tall even
  refine ⟨P.separated M, ?_⟩
  intro a ordered
  obtain ⟨A, dis, path⟩ := orderedTracks (a false) (a true) (ordered _) (ordered _) tall even
  refine ⟨fun i ↦ P.region M (A i) ∩ P.room M,
    fun _ _ ne ↦ PanelInterior.apart P M (dis ne), fun _ _ h ↦ h.2, ?_, ?_⟩
  · intro i
    obtain ⟨start, route, top, _⟩ := path i
    rw [Panel.ports, mate_twice, Panel.ports]
    exact PanelInterior.protect P M (PanelInterior.lift P M top start route)
  intro i d j mem
  obtain ⟨_, _, top, bottom⟩ := path i
  cases d with
  | false =>
    have hit := PanelInterior.root_mem P M (S := A i) (i := (P.upper, j)) mem.1
    exact (top _ hit rfl).symm
  | true =>
    have hit := PanelInterior.root_mem P M (S := A i) (i := (P.lower, j)) mem.1
    exact (bottom _ hit rfl).symm

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # A family of pairwise disjoint rectangles with exterior return walks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}
variable {P Q : Panel h w m n} {a t q : ℕ} {i j : Fin h} {u v : Fin w}

theorem arrangePanels {o l : ℕ} (M : Mesh f h w) (pos : 2 ≤ h)
    (wide : o + 79*(t*l) < w) (persist : Persistent f R (t*l))
    (fixed : FixedMesh M R (t*l) 78)
    (B : Fin t → Panel h w m n) (pad : ∀ i, (B i).Padded l)
    (aligned : ∀ i j, (B i).top = (B j).top)
    (apart : Pairwise fun i j ↦ Disjoint ((B i).strip M) ((B j).strip M))
    (before : ∀ i, (B i).left + n ≤ o) (deep : 4*(8*k)+2 ≤ m) (even : m % 2 = 0) :
    Arrangement f k l t := by
  refine ⟨n,fun i ↦ (B i).room M,fun i ↦ (B i).ports M,
    fun i j ne ↦ (apart ne).mono ((B i).within M) ((B j).within M),
    fun i ↦ panelInterior f M (B i) k deep even,?_⟩
  intro Y budget
  let Z := univ.biUnion Y
  have small : Z.card ≤ t*l := by
    calc
      Z.card ≤ ∑ i, (Y i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin t, l := Finset.sum_le_sum (fun i _ ↦ budget i)
      _ = t*l := by simp
  obtain ⟨v,late,clean,p,hp,hq,safe⟩ := M.spare pos wide persist fixed small
  have lateCol (i) := (B i).off_strip M ((before i).trans late)
  have part (i) : Y i ⊆ Z := fun _ hx ↦ mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have free (i) : Disjoint (M.line v) (Y i : Set V) :=
    clean.mono_right (Finset.coe_subset.mpr (part i))
  let bad (i) := univ.filter fun j ↦ ¬ Disjoint ((B j).strip M) (Y i : Set V)
  refine ⟨fun i ↦ insert i (bad i),M.foot pos v,p,fun i ↦ ?_,hp,hq,
    fun d i x hx h ↦ safe d x hx (part i h),
    fun d i ↦ (B i).entry M pos (pad i) (budget i) (free i) d,?_,?_⟩
  · have size : (bad i).card ≤ l :=
      (dirty_bound (fun j ↦ (B j).strip M) apart (Y i)).trans (budget i)
    exact (card_insert_le ..).trans (Nat.add_le_add_right size _)
  · intro d i
    apply M.getThrough pos (v := v) _ d
    exact fun _ hz ↦ ⟨fun hx ↦ Set.disjoint_left.mp (lateCol i) hz ((B i).within M hx),
      Set.disjoint_left.mp (free i) hz⟩
  intro i j ok x hx
  obtain ⟨ne,avoid⟩ := not_or.mp (mt mem_insert.mpr ok)
  have spare : Disjoint ((B j).strip M) (Y i : Set V) :=
    Classical.byContradiction fun hh ↦ avoid (mem_filter.mpr ⟨mem_univ _,hh⟩)
  refine ⟨?_,(B i).turn (B j) M pos (pad i) (budget i) (free i) (aligned j i)
    (apart ne) spare hx⟩
  rintro d rfl
  exact Set.disjoint_left.mp (lateCol j) (M.foot_mem pos v d) ((B j).within M hx)

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Producing all the candidate rectangles in one mesh -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}
variable {P Q : Panel h w m n} {a t q : ℕ} {i j : Fin h} {u v : Fin w}

private theorem fitPanels (M : Mesh f h w) (pos : 2 ≤ h) {l : ℕ}
    (wide : t*n + 79*(t*l) < w) (high : 2*(l+1) + m + 2*(l+1) ≤ h)
    (deep : 4*(8*k)+2 ≤ m) (even : m % 2 = 0) (many : l < n)
    (persist : Persistent f R (t*l)) (fixed : FixedMesh M R (t*l) 78) :
    Arrangement f k l t := by
  have ends (i : Fin t) : i.val*n+n ≤ t*n :=
    (Nat.succ_mul _ _).symm.le.trans (Nat.mul_le_mul_right _ i.isLt)
  let B (i : Fin t) : Panel h w m n :=
    ⟨2*(l+1),i.val*n,by omega,(ends i).trans (by omega),by omega,by omega⟩
  have gap {i j : Fin t} (ij : i < j) :
      Disjoint ((B i).strip M) ((B j).strip M) :=
    (B i).strip_gap (B j) M
      ((Nat.succ_mul _ _).symm.le.trans (Nat.mul_le_mul_right _ ij))
  apply arrangePanels M pos wide persist fixed B (fun _ ↦ ⟨le_rfl,high,many⟩)
    (fun _ _ ↦ rfl) _ ends deep even
  intro i j ne
  exact (lt_or_gt_of_ne ne).elim gap (fun ji ↦ (gap ji).symm)

theorem meshArrangement :
    ∀ k l t : ℕ, 0 < k → ∃ b s : ℕ, 2 ≤ s ∧ ∀ {I V : Type} [Fintype V]
      (f : I → Dart V) (R : Finset V), Persistent f R b →
      ∀ M : Mesh f (2*s) s, FixedMesh M R b 78 → Arrangement f k l t := by
  intro k l t _
  let m := 4*(8*k)+2
  let n := l+1
  let s := t*n + 79*(t*l) + (2*(l+1) + m + 2*(l+1)) + 2
  refine ⟨t*l,s,by unfold s; omega,?_⟩
  intro I V _ f R persist M fixed
  refine fitPanels (n := n) (m := m) M ?_ ?_ ?_ le_rfl ?_ (Nat.lt_succ_self _) persist fixed
  all_goals simp only [s,m]; omega

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Undoing column signs on circuits

Unit signs preserve real support and integer content. Applying them to
a competitor for support minimality returns a competitor in the signed
kernel.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Circuits Matrix Finset Gain

variable {N h : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {σ : Fin N → ℤ}

private theorem signed_support (hs : ∀ i, |σ i| = 1) (x : Fin N → ℝ) :
    Function.support (realVec σ * x) = Function.support x := by
  ext i
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (hs i) with eq | eq <;>
    simp [Function.mem_support, eq]

private theorem signed_ne (hs : ∀ i, |σ i| = 1) {x : Fin N → ℝ} (nx : x ≠ 0) :
    realVec σ * x ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_coord nx
  have mem : i ∈ Function.support (realVec σ * x) := (signed_support hs x).symm ▸
    (show i ∈ Function.support x from hi)
  exact fun eq ↦ mem (congrFun eq i)

private theorem signed_mem (hs : ∀ i, |σ i| = 1) {x : Fin N → ℝ} (hx : x ∈ null M) :
    realVec σ * x ∈ null (signedCols M σ) := by
  change realMat (signedCols M σ) *ᵥ (realVec σ * x) = 0
  change realMat M *ᵥ x = 0 at hx
  rw [← hx]
  ext i
  unfold mulVec dotProduct
  refine sum_congr rfl fun j _ ↦ ?_
  rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (hs j) with eq | eq <;>
    simp [realMat, signedCols, eq]

theorem unsign_circuit (hs : ∀ i, |σ i| = 1) {x : Fin N → ℤ}
    (hx : Circuit (null (signedCols M σ)) x) : Circuit (null M) (σ * x) := by
  have eq : realVec (σ * x) = realVec σ * realVec x := by ext; simp
  refine ⟨⟨eq.symm ▸ signed_ne hs hx.elementary.ne, ?_, ?_⟩, ?_⟩
  · exact mem_null.mpr ((SignedCopies.orient_mul M σ x).symm.trans
      (mem_null.mp hx.elementary.mem))
  · intro y hy ny sub
    rw [eq, signed_support hs] at sub ⊢
    have he := hx.elementary.minimal _ (signed_mem hs hy) (signed_ne hs ny)
      (by rwa [signed_support hs])
    rwa [signed_support hs] at he
  · have size (i) : ((σ * x) i).natAbs = (x i).natAbs := by
      rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (hs i) with e | e <;> simp [e]
    rw [funext size]
    exact hx.primitive

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Column signs and the trivial TU component for wings -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Circuits Matrix Finset Gain

variable {N h r : ℕ} {I : Type} {M : Matrix (Fin h) (Fin N) ℤ}
  {P : Matrix (Fin r) (Fin N) ℤ}

/-- Reorienting columns preserves the owner, sites, polarities and links. -/
theorem Wings.signed (D : Wings I M P) (σ : Fin N → ℤ) (hs : ∀ i, |σ i| = 1) :
    ∃ E : Wings I (signedCols M σ) (signedCols P σ), E.links = D.links := by
  refine ⟨⟨D.owner, D.sites, D.polarity, D.links, SignedCopies.orient_tu D.tu hs,
    ?_, D.arity, D.signs, ?_⟩, rfl⟩
  · intro x hx b
    have eq : σ * portion D.owner b x = portion D.owner b (σ * x) := by
      funext i
      simp [portion, mul_ite]
    refine (SignedCopies.orient_mul M σ _).trans ?_
    change M *ᵥ (σ * portion D.owner b x) = 0
    rw [eq]
    exact D.privateRows _ ((SignedCopies.orient_mul M σ x).symm.trans hx) b
  intro b z circ part
  have own : Part D.owner b (σ * z) := fun i hi ↦ by simp [part i hi]
  have eq : signedCols P σ *ᵥ z = P *ᵥ (σ * z) := SignedCopies.orient_mul P σ z
  rw [eq]
  exact D.exports b _ (unsign_circuit hs circ) own

/-- A single TU block needs no export coordinates or links. -/
theorem trivialWings {N h : ℕ} (M : Matrix (Fin h) (Fin N) ℤ)
    (tu : M.IsTotallyUnimodular) (s : ℕ) :
    ∃ D : Wings Unit M (0 : Matrix (Fin 0) (Fin N) ℤ), (lift D.links).Pack univ s := by
  refine ⟨⟨fun _ ↦ (), fun _ ↦ ∅, fun _ ↦ 0, ∅, tu, ?_, by simp, ?_, ?_⟩, ?_⟩
  · intro x hx b
    have eq : portion (fun _ ↦ ()) b x = x := by ext; simp [portion]
    rwa [eq]
  · exact fun _ v ↦ v.elim0
  · intro _ _ _ _
    refine ⟨fun v ↦ v.elim0, ?_, ?_⟩ <;> simp [Allowed, mass]
  intro A valid _
  have empty : A = ∅ := by
    apply eq_empty_of_forall_notMem
    intro X hX
    obtain ⟨_, v, _⟩ := (valid X hX).2.2
    exact v.1.elim0
  simp [empty]

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Closure and regular members of the wing family

The link set remains fixed under column operations, so the packing
parameter is unchanged. Regular spaces use no export coordinates.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Matrix Finset Cap Gain

theorem wingCopies :
    open scoped Classical in
    ∀ s, CopyClosed (WingFamily s) := by
  intro s N n h T fit σ hs π _
  obtain ⟨a, b, I, t, M, P, D, pack, eq⟩ := fit
  obtain ⟨E, links⟩ := D.signed σ hs
  obtain ⟨F, same⟩ := E.copies π
  exact ⟨a, b, I, t, _, _, F, by rwa [same, links], read_joint (sign_joint eq σ) π⟩

theorem wingRestriction :
    open scoped Classical in
    ∀ s, RestrictClosed (WingFamily s) := by
  intro s N h T fit B
  obtain ⟨a, b, I, t, M, P, D, pack, eq⟩ := fit
  obtain ⟨E, links⟩ := D.copies (B.orderEmbOfFin rfl)
  exact ⟨a, b, I, t, _, _, E, by rwa [links], read_joint eq _⟩

theorem wingRegular :
    open scoped Classical in
    ∀ s N X, TUFamily N X → WingFamily s N X := by
  intro s N X regular
  obtain ⟨h, M, _, pres, tu, _⟩ := Saturation.exists_tu_presentation_of_atMost_one
    (L := X) (rho_le_iff.mp regular)
  obtain ⟨D, pack⟩ := trivialWings M tu s
  refine ⟨h, 0, Unit, inferInstance, M, 0, D, pack, ?_⟩
  rw [pres.2]
  simp [rowSpace]

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Surviving switches in the exterior

Project a state separator to its physical sites. Follow the first
approach through the open connection, then take the mates of the
second approach in reverse. All steps respect the terminal rule
and avoid the separator, so set Menger gives the linkage.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths Finset Relation
open scoped Classical

theorem outside_display {I V : Type} (f : I → Dart V) (W : Set V) {w : ℕ}
    (τ : Terminals V w) : Displays f (outsideGraph f W τ) := by
  refine ⟨fun _ _ e ↦ e.1, ?_⟩
  rintro x y ⟨⟨i, edge⟩, src, dst⟩
  refine ⟨⟨i, ?_⟩, ?_, ?_⟩
  · rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    exact Or.inl ⟨mate_twice _, mate_twice _⟩
  · intro h
    obtain ⟨j, eq⟩ := dst h
    exact ⟨j, (congrArg mate eq).trans (mate_twice _)⟩
  intro h
  obtain ⟨j, eq⟩ := src h
  exact ⟨j, congrArg mate eq⟩

namespace SwitchTest

variable {I V : Type} {f : I → Dart V} {W : Set V} {w : ℕ} {τ : Terminals V w}
    {X : Finset V} {d : Bool} {s x y : State V}

/-- Retain the safety of both endpoints so the same relation
applies to the return part of the walk. -/
private abbrev Reach (f : I → Dart V) (W : Set V) (τ : Terminals V w) (X : Finset V) :=
  ReflTransGen fun x y ↦ (outsideGraph f W τ).Adj x y ∧ x.1 ∉ X ∧ y.1 ∉ X

private theorem enter (hs : s ∈ terminals τ d) (safe : s.1 ∉ X)
    (path : Transit f (openSites W X) s x) : Reach f W τ X s x := by
  suffices Reach f W τ X s x ∧ x.1 ∉ X ∧ (x.1 ∈ W → ∃ i, x = τ i) from this.1
  induction path with
  | refl =>
    obtain ⟨j, _, rfl⟩ := mem_image.mp hs
    exact ⟨.refl, safe, fun _ ↦ ⟨(d, j), rfl⟩⟩
  | tail _ edge ih =>
    obtain ⟨arc, out, ok⟩ := edge
    exact ⟨ih.1.tail ⟨⟨arc, ih.2.2, fun hit ↦ (out hit).elim⟩, ih.2.1, ok⟩,
      ok, fun hit ↦ (out hit).elim⟩

private theorem reverse_path (path : Reach f W τ X x y) :
    Reach f W τ X (mate y) (mate x) := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    exact ih.head ⟨(outside_display f W τ).2 edge.1, edge.2.2, edge.2.1⟩

private theorem avoid {Z : Finset (State V)} (safe : x.1 ∉ sites Z)
    (path : Reach f W τ (sites Z) x y) : WalkAvoiding (outsideGraph f W τ) x y Z := by
  induction path with
  | refl =>
    have miss : x ∉ Z := fun hit ↦ safe (mem_image_of_mem _ hit)
    exact ⟨⟨[x], by simp, by simp⟩, rfl, rfl, by simpa [DirWalk.Avoids]⟩
  | @tail u v _ edge ih =>
    obtain ⟨p, start, rfl, ok⟩ := ih
    have chain : (p.verts ++ [v]).IsChain (outsideGraph f W τ).Adj := by
      apply p.chain.append (by simp)
      simpa [List.getLast?_eq_some_getLast p.nonempty, DirWalk.finish] using edge.1
    let q : DirWalk (outsideGraph f W τ) := ⟨_, by simp, chain⟩
    refine ⟨q, (List.head_append_of_ne_nil p.nonempty).trans start,
      List.getLast_append_singleton _, ?_⟩
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact ok z hz
    rw [List.mem_singleton.mp hz]
    exact fun hit ↦ edge.2.2 (mem_image_of_mem _ hit)

theorem linkage {U : Type} [Fintype U] {D : Digraph U} {S T : Finset U} {n : ℕ}
    (paths : ∀ Z : Finset U, Z.card < n → ∃ s ∈ S, ∃ t ∈ T, WalkAvoiding D s t Z) :
    Joins D S T n := (setMenger D S T n).mpr paths

theorem join [Fintype V] {q : ℕ}
    (test : ∀ X : Finset V, X.card < q →
      ∃ x y, approach f W (terminals τ d) X x ∧ approach f W (terminals τ d) X y ∧
        Connect f (openSites W X) x (mate y)) :
    Joins (outsideGraph f W τ) (terminals τ d) ((terminals τ d).image mate) q := by
  apply linkage
  intro Z small
  obtain ⟨x, y, ⟨s, hs, safe, first⟩, ⟨t, ht, live, last⟩, middle⟩ :=
    test (sites Z) (card_image_le.trans_lt small)
  have left := enter hs safe (first.trans middle.2)
  have right := reverse_path (enter ht live last)
  exact ⟨s, hs, mate t, mem_image_of_mem _ ht, avoid safe (left.trans right)⟩

end SwitchTest

theorem switchTest :
    open Matrix in
    ∀ {I V : Type} [Fintype V] (f : I → Dart V) (W : Set V)
      {w : ℕ} (τ : Terminals V w) (d : Bool) (q : ℕ),
      (∀ X : Finset V, X.card < q →
        ∃ x y, approach f W (terminals τ d) X x ∧ approach f W (terminals τ d) X y ∧
          Connect f (openSites W X) x (mate y)) →
      Joins (outsideGraph f W τ) (terminals τ d) ((terminals τ d).image mate) q := by
  intro I V _ f W w τ d q test
  exact SwitchTest.join test

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Parallel families under signed copies and restrictions

The partition pulls back along the column map. On each block a
surjection induces a surjection, while an increasing embedding
selects a subset in exactly its original order.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Gain

variable {N n h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {B : Finset (Fin N)} {P : Family}

private theorem preimage_compl (π : Fin n → Fin N) (B : Finset (Fin N)) :
    univ \ (univ.filter fun i ↦ π i ∈ B) = univ.filter fun i ↦ π i ∈ univ \ B := by
  ext i
  simp

private theorem copy_block (closed : CopyClosed P) (fit : Fits P (restrictCols B T))
    (s : Fin N → ℤ) (hs : ∀ i, |s i| = 1) (π : Fin n → Fin N) (onto : Function.Surjective π) :
    Fits P (restrictCols (univ.filter fun i ↦ π i ∈ B) ((signedCols T s).submatrix id π)) := by
  let C := univ.filter fun i ↦ π i ∈ B
  let b := B.orderEmbOfFin rfl
  let c := C.orderEmbOfFin rfl
  have mem (i) : π (c i) ∈ Set.range b := by
    rw [show Set.range b = (B : Set (Fin N)) from range_orderEmbOfFin _ _]
    exact (mem_filter.mp (C.orderEmbOfFin_mem rfl i)).2
  choose f eq using mem
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨x, hx⟩ := onto (b j)
    have inC : x ∈ Set.range c := by
      rw [show Set.range c = (C : Set (Fin n)) from range_orderEmbOfFin _ _]
      exact mem_filter.mpr ⟨mem_univ _, hx.symm ▸ B.orderEmbOfFin_mem rfl j⟩
    obtain ⟨i, rfl⟩ := inC
    exact ⟨i, b.injective ((eq i).trans hx)⟩
  have same : restrictCols C ((signedCols T s).submatrix id π) =
      (signedCols (restrictCols B T) (s ∘ b)).submatrix id f := by
    ext i j
    exact congrArg (signedCols T s i) (eq j).symm
  rw [same]
  exact closed _ fit (s ∘ b) (fun i ↦ hs _) f surj

theorem parallelCopies :
    open scoped Classical in
    ∀ P Q : Family,
     CopyClosed P → CopyClosed Q → CopyClosed (Parallel P Q) := by
  intro P Q cp cq N h n T fit s hs π onto
  obtain ⟨B, sep, left, right⟩ := parallel_of_fit fit
  refine ⟨_, _, rfl, _, (sep.sign s).read π, copy_block cp left s hs π onto, ?_⟩
  rw [preimage_compl]
  exact copy_block cq right s hs π onto

private theorem restrict_block (closed : RestrictClosed P) (fit : Fits P (restrictCols B T))
    (F : Finset (Fin N)) : Fits P (restrictCols (Wiring.keep F B) (restrictCols F T)) := by
  rw [fits_nested, Wiring.image_keep, inter_comm, ← Wiring.image_keep B F, ← fits_nested]
  exact closed _ fit _

theorem parallelRestriction :
    open scoped Classical in
    ∀ P Q : Family,
     RestrictClosed P → RestrictClosed Q → RestrictClosed (Parallel P Q) := by
  intro P Q cp cq N h T fit F
  obtain ⟨B, sep, left, right⟩ := parallel_of_fit fit
  refine ⟨_, _, rfl, _, sep.read (F.orderEmbOfFin rfl), restrict_block cp left F, ?_⟩
  rw [preimage_compl]
  exact restrict_block cq right F

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Reassembling a regularized block with the untouched potential coordinates -/


/-! # Pinning a private display in an arbitrary rational presentation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Gain

theorem joint_limit {N h r t c : ℕ} {T : Matrix (Fin t) (Fin N) ℤ}
    {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
    (eq : rowSpace T = rowSpace M ⊔ rowSpace P)
    (lim : PackLimit T univ c) : JointLimit M P c := by
  intro J inst x word load
  let e := (Fintype.equivFin J).symm
  apply lim _ (x ∘ e)
  · intro j
    obtain ⟨⟨box,ker⟩,bot,nz⟩ := word (e j)
    exact ⟨fun _ h ↦ (h (mem_univ _)).elim,box,int_combined_kernel_mono eq.le ker bot,nz⟩
  intro i
  exact (Equiv.sum_comp e (fun j ↦ x j i)).trans_le (load i)

theorem pin_display (pin : WingPin) (s c : ℕ) :
    ∃ k : ℕ, ∀ {N t : ℕ} (T : Matrix (Fin t) (Fin N) ℤ), Fits (WingFamily s) T →
      T *ᵥ (1 : Fin N → ℤ) = 0 → PackLimit T univ c →
        ∃ Z : Finset (Fin N), Z.card ≤ k ∧ Fits TUFamily (restrictCols (univ \ Z) T) := by
  obtain ⟨k,hk⟩ := pin s c
  refine ⟨k,?_⟩
  rintro N t T ⟨h,r,I,inst,M,P,D,pack,eq⟩ one lim
  have top : rowSpace M ≤ rowSpace T ⊔ rowSpace T := le_sup_left.trans (eq.ge.trans le_sup_left)
  have bot : rowSpace P ≤ rowSpace T ⊔ rowSpace T := le_sup_right.trans (eq.ge.trans le_sup_left)
  obtain ⟨Z,small,reg⟩ := hk M P D pack (int_combined_kernel_mono top one one)
    (int_combined_kernel_mono bot one one) (joint_limit eq lim)
  refine ⟨Z,small,?_⟩
  unfold Fits TUFamily restrictCols
  rw [read_joint eq]
  exact reg

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Packing on the two sides of a parallel decomposition

A restricted packing extends by zero without changing its size.
Separability splits the all-ones kernel vector into the indicators
of the two sides, which each restrict to the corresponding ones.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Gain Gain.RaiseSheet

variable {N h c : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {B : Finset (Fin N)}

theorem Separable.compl (sep : Separable T B) : Separable T (univ \ B) := by
  intro x hx
  have eq : (fun i ↦ if i ∈ univ \ B then x i else 0) =
      x - (fun i ↦ if i ∈ B then x i else 0) := by
    funext i
    by_cases hi : i ∈ B <;> simp [hi]
  rw [eq, mulVec_sub, hx, sep x hx, sub_zero]

private theorem real_ones (T : Matrix (Fin h) (Fin N) ℤ) :
    realMatrix T *ᵥ (1 : Fin N → ℝ) = 0 ↔ T *ᵥ (1 : Fin N → ℤ) = 0 := by
  have cast : realMatrix T *ᵥ realGain 1 = realGain (T *ᵥ 1) :=
    funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec T 1 i).symm
  rw [show (1 : Fin N → ℝ) = realGain 1 by ext; simp [realGain], cast]
  simp [realGain, funext_iff]

theorem Separable.ones (sep : Separable T B) (one : T *ᵥ (1 : Fin N → ℤ) = 0) :
    restrictCols B T *ᵥ (1 : Fin B.card → ℤ) = 0 := by
  let x : Fin N → ℝ := fun i ↦ if i ∈ B then 1 else 0
  have supp : On B x := fun i hi ↦ ite_eq_right hi
  have read : x ∘ B.orderEmbOfFin rfl = 1 := funext fun i ↦ ite_eq_left (B.orderEmbOfFin_mem rfl i)
  rw [← real_ones, ← read, restrict_real T supp]
  exact sep 1 ((real_ones T).mpr one)

private theorem restrict_limit (lim : PackLimit T univ c) (F : Finset (Fin N)) :
    PackLimit (restrictCols F T) univ c := by
  intro k g words load
  refine lim k (fun i ↦ pad F (g i)) ?_ ?_
  · intro i
    obtain ⟨_, box, ker, nz⟩ := words i
    obtain ⟨_, bin, eq⟩ := word box ker
    refine ⟨fun j hj ↦ (hj (mem_univ _)).elim, bin, eq, fun zero ↦ nz ?_⟩
    funext j
    rw [← at_col (g i) j, zero]
    rfl
  intro j
  by_cases hj : j ∈ F
  · obtain ⟨b, rfl⟩ : j ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hj
    simp_rw [at_col]
    exact load b
  rw [sum_eq_zero fun i _ ↦ off (g i) j hj]
  exact zero_le_one

theorem Separable.sides (sep : Separable T B) (one : T *ᵥ (1 : Fin N → ℤ) = 0)
    (lim : PackLimit T univ c) :
    (restrictCols B T *ᵥ (1 : Fin B.card → ℤ) = 0 ∧ PackLimit (restrictCols B T) univ c) ∧
    (restrictCols (univ \ B) T *ᵥ (1 : Fin (univ \ B).card → ℤ) = 0 ∧
      PackLimit (restrictCols (univ \ B) T) univ c) :=
  ⟨⟨sep.ones one, restrict_limit lim B⟩, ⟨sep.compl.ones one, restrict_limit lim _⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Finding a region admitting an advance from each start

A walk missing the region can be completed by its return connection.
Otherwise truncate the walk at an earlier unspoiled region and use
the turn supplied there.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.OneNetwork

open Finset DirectedPaths

variable {V I : Type} {f : I → Dart V}

private theorem initial (p : DirWalk (directed f)) {F G : List (State V)} {x : State V}
    (eq : p.verts = F ++ x :: G) {A : Set V} (safe : ∀ z ∈ F ++ [x], z.1 ∈ A) :
    Connect f A p.start x := by
  have sub : F ++ [x] <+: p.verts := ⟨G, by simp [eq]⟩
  let q : DirWalk (directed f) := ⟨F ++ [x], by simp, p.chain.prefix sub⟩
  have head : q.start = p.start := by
    change (F ++ [x]).head _ = p.verts.head _
    apply Option.some.inj
    rw [← List.head?_eq_some_head, ← List.head?_eq_some_head, eq]
    cases F <;> simp
  have last : q.finish = x := List.getLast_append_singleton _
  exact head ▸ last ▸ connect_of_walk q safe

theorem advances {t w m : ℕ} {W : Fin t → Set V} {τ : Fin t → Terminals V w}
    {Y : Fin t → Finset V} {E : Fin t → Finset (Fin t)}
    {u : Bool → State V} {P : Bool → DirWalk (directed f)}
    (trip : Trips f W τ Y E u P) (apart : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (cost : ∀ i, (E i).card ≤ m) (large : 2*(m+1) < t) :
    ∃ i, ∀ d, Advance f (openSites (W i) (Y i)) (u d) (u (!d)) := by
  let R (i) : Set (State V) := {x | x.1 ∈ W i}
  have dis : Pairwise fun i j ↦ Disjoint (R i) (R j) :=
    fun _ _ ne ↦ Set.disjoint_left.mpr fun _ a b ↦ Set.disjoint_left.mp (apart ne) a b
  obtain ⟨i, good⟩ := earlyVisits R dis E cost large (fun d ↦ (P d).verts)
  refine ⟨i, fun d ↦ ?_⟩
  rcases good d with miss | ⟨j, clean, F, x, G, eq, hit, before⟩
  · obtain ⟨ne, back⟩ := trip.through d i
    refine ⟨_, ne, ?_, Or.inl back⟩
    rw [← trip.start d, ← trip.finish d]
    exact connect_of_walk _ fun z hz ↦ ⟨miss z hz, trip.safe d i z hz⟩
  obtain ⟨ne, e, turn⟩ := trip.turn i j clean x hit
  refine ⟨x, ne d, ?_, ?_⟩
  · rw [← trip.start d]
    apply initial _ eq
    have sub : F ++ [x] <+: (P d).verts := ⟨G, by simp [eq]⟩
    exact fun z hz ↦ ⟨before z hz, trip.safe d i z (sub.subset hz)⟩
  cases d <;> cases e <;> first | exact Or.inl turn | exact Or.inr turn

end GroupOptimization.DeltaModularIP.Shared.Flow.OneNetwork

/-! # One protected region supports both switches

A missing switch exposes a side on which small deletions prevent
opposite advances. The arrangement supplies two common starts
after all those deletions have been chosen. In one region both
advances are still possible, contradicting the obstruction.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset
open scoped Classical

namespace OneNetwork

variable {V I : Type} [Fintype V] {f : I → Dart V} {c q w : ℕ}

theorem obstruction (W : Set V) (τ : Terminals V w)
    (clear : ∀ (A : Set V) (T : Finset (State V)),
      (∀ x ∈ T, ∀ y ∈ T, ¬ Connect f A x (mate y)) →
        ∃ Y : Finset V, Y.card ≤ c ∧ ∀ x ∈ T, ∀ y,
          ¬ (Advance f (A \ (Y : Set V)) x y ∧ Advance f (A \ (Y : Set V)) y x))
    (fail : ¬ Switches (outsideGraph f W τ) τ q) :
    ∃ d, ∃ Z : Finset V, Z.card ≤ q+c ∧
      ∀ x, approach f W (terminals τ d) Z x → ∀ y,
        ¬ (Advance f (openSites W Z) x y ∧ Advance f (openSites W Z) y x) := by
  obtain ⟨d, miss⟩ := not_forall.mp fail
  have negative := mt (switchTest f W τ d q) miss
  obtain ⟨X, no⟩ := not_forall.mp negative
  obtain ⟨small, none⟩ := not_imp.mp no
  let T := univ.filter (approach f W (terminals τ d) X)
  have avoid : ∀ x ∈ T, ∀ y ∈ T, ¬ Connect f (openSites W X) x (mate y) := by
    intro x hx y hy path
    exact none ⟨x, y, (mem_filter.mp hx).2, (mem_filter.mp hy).2, path⟩
  obtain ⟨Y, size, stop⟩ := clear _ _ avoid
  refine ⟨d, X ∪ Y, (card_union_le _ _).trans (Nat.add_le_add small.le size), ?_⟩
  rintro x ⟨t, mem, live, move⟩
  have reach : x ∈ T := mem_filter.mpr ⟨mem_univ _, t, mem,
    fun h ↦ live (mem_union_left _ h),
    move_mono move (fun _ h ↦ ⟨h.1, fun hx ↦ h.2 (mem_union_left _ hx)⟩)⟩
  have eq : openSites W (X ∪ Y) = openSites W X \ (Y : Set V) := by
    ext v
    simp [openSites, and_assoc]
  rw [eq]
  exact stop x reach

end OneNetwork

theorem oneNetwork :
    open Matrix in
    open DirectedPaths in
    ∀ a q : ℕ, ∃ l t : ℕ, ∀ {I V : Type} [Fintype I] [Fintype V]
      (f : I → Dart V) (k : ℕ), Limited (Values f) a → Arrangement f k l t → Network f k q := by
  intro a q
  obtain ⟨c, clear⟩ := clearApproach a
  refine ⟨q+c, 2*(q+c+2)+1, ?_⟩
  intro I V _ _ f k limited arrangement
  obtain ⟨w, W, τ, apart, setup, trips⟩ := arrangement
  by_contra no
  have fail (i) : ¬ Switches (outsideGraph f (W i) (τ i)) (τ i) q :=
    fun switches ↦ no ⟨w, W i, τ i, _, (setup i).1, (setup i).2,
      outside_display f _ _, fun _ _ h ↦ h.2, switches⟩
  choose d Y size stop using fun i ↦ OneNetwork.obstruction (W i) (τ i)
    (clear f limited) (fail i)
  obtain ⟨E, u, P, cost, trip⟩ := trips Y size
  obtain ⟨i, both⟩ := OneNetwork.advances trip apart cost (by omega)
  exact stop i _ (trip.entry (d i) i) _ ⟨both _, by simpa using both (!(d i))⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Closure of pure wirings

Pulling back the empty regular core leaves it empty. Duplicating an
arbitrary coordinate therefore always takes the subdivision case.
-/


/-! # On a bounded partition only the flow side needs extra pins -/


/-!
# Conformal splitting for signed potentials and private signed flows

The geometric step can use any proof of the zero-pinning theorem.
The last implication specializes to the physical feedback route.
-/


/-! # Selecting lanes from a large number of ports on each line

Every port on a line belongs to a mixed pair or a pure pair on that
line. Each pair contributes at most two ports.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset

private theorem side_bound {m w : ℕ} (M : Ports m w) (d : Bool) :
    (sideEnds M d).card ≤ ((mixedEnds M).card + (pureEnds M d).card) * 2 := by
  have sub : sideEnds M d ⊆ (mixedEnds M ∪ pureEnds M d) ×ˢ univ := by
    rintro ⟨j, s⟩ h
    refine mem_product.mpr ⟨mem_union.mpr ?_, mem_univ _⟩
    by_cases same : (M (j, false)).1 = (M (j, true)).1
    · right
      have eq := (mem_filter.mp h).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      cases s
      · exact ⟨eq, same.symm.trans eq⟩
      exact ⟨same.trans eq, eq⟩
    exact Or.inl (mem_filter.mpr ⟨mem_univ _, same⟩)
  refine (card_le_card sub).trans ?_
  rw [card_product, card_univ, Fintype.card_bool]
  exact Nat.mul_le_mul_right _ (card_union_le _ _)

theorem laneSelection :
    open Matrix in
    open scoped Classical in
    ∀ k : ℕ, 0 < k → ∃ u : ℕ, ∀ {m w : ℕ} (M : Ports m w),
      (∀ d, u ≤ (sideEnds M d).card) →
      ∃ a : Bool → Fin (8*k) → Fin w, Selection M a := by
  intro k hk
  obtain ⟨u, mixed⟩ := mixedOrder k hk
  obtain ⟨v, same⟩ := pureOrder k hk
  refine ⟨(u+v)*2, ?_⟩
  intro m w M many
  by_cases large : u ≤ (mixedEnds M).card
  · exact mixed M large
  apply same M
  intro d
  have := (many d).trans (side_bound M d)
  omega

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Many balanced terminals force many physically disjoint cyclic sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap
open scoped Classical

open Wiring

theorem networkBound :
    open DirectedPaths in
    ∀ p a, ∃ q, ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V),
      (lift (Set.range f)).Pack univ p → Limited (Values f) a → ¬ Network f (p+a+1) q := by
  intro p a
  let k := p+a+1
  obtain ⟨u,select⟩ := laneSelection k (by dsimp [k]; omega)
  obtain ⟨q,pairs⟩ := matchExterior p u
  refine ⟨q,?_⟩
  rintro V I _ _ f pack limited ⟨w,W,τ,D,sep,inner,disp,outer,switches⟩
  obtain ⟨m,M,size,X,out⟩ := pairs f pack W τ sep D disp outer switches
  obtain ⟨a',selected⟩ := select M size
  obtain ⟨Y,dis,sub,steps,only⟩ := inner a' selected.ordered
  choose S incl live using closed_group selected out sep steps
  apply Nat.not_succ_le_self (p+a)
  apply sitePacking f p a pack limited k S live
  intro i j ne
  have ds := separate selected out dis sub only (Fin.val_ne_of_ne ne)
  exact Finset.disjoint_coe.mp (Disjoint.mono (incl i) (incl j) ds)

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Confining lift gains after a bounded number of physical deletions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset GainGraphs
open scoped Classical

variable {V I G : Type}

def gainLift (f : I → Dart V) (γ : I → G) : GainMultidigraph (State V) (I × Bool) G where
  tail e := if e.2 then (f e.1).tail else mate (f e.1).head
  head e := if e.2 then (f e.1).head else mate (f e.1).tail
  gain e := γ e.1

def FlowEquality : Prop :=
  ∀ p h : ℕ, ∃ d : ℕ, ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G), Fintype.card G ≤ h → (lift (Set.range f)).Pack univ p →
    (∃ a, ∀ S : Finset I, (∑ i ∈ S, Values f i) = 0 → ∑ i ∈ S, γ i ≠ a) →
    ∃ (X : Finset V) (H : AddSubgroup G), X.card ≤ d ∧ H ≠ ⊤ ∧
      ∀ C : SimpleCycle (gainLift f γ), Disjoint C.verts (both X) → C.gain ∈ H

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Passing from cycle confinement to closed walks under deletions -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open GainGraphs PackingTransversals WallAccess Finset
open scoped Classical

theorem trappedWalk {V E G : Type} [Fintype E] [AddCommGroup G]
    {D : GainMultidigraph V E G} {U : Finset V} {H : AddSubgroup G}
    (h : Trapped D U H) (W : Walk D) (cl : W.finish = W.start)
    (sub : ∀ x ∈ W.verts, x ∈ U) : W.gain ∈ H := by
  let R := onArcs D (PackingTransversals.inside D U)
  have hR : Trapped R U H := by
    rw [trapped_iff, restrict_spectrum, inter_self]
    exact trapped_iff.mp h
  have all (C : SimpleCycle R) : C.gain ∈ H := by
    apply hR
    intro v hv
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact (mem_filter.mp e.property).2.1
  have useEdge (e) (he : e ∈ W.arcs) : e ∈ PackingTransversals.inside D U :=
    mem_filter.mpr ⟨mem_univ _,sub _ (tail_mem_verts _ he),sub _ (head_mem_verts _ he)⟩
  obtain ⟨P,hs,ht,he,_⟩ := restrictWalk (PackingTransversals.inside D U) W useEdge
  have closed : Follows R P.start P.arcs P.start := by
    have hf := P.follows
    rw [ht, cl, ← hs] at hf
    exact hf
  have gain := closed_gain_mem H all _ closed
  unfold Walk.gain
  rw [← he,List.map_map]
  exact gain

theorem walkOfCycles : FlowEquality → (
    ∀ p h : ℕ, ∃ d : ℕ, ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
      (f : I → Dart V) (γ : I → G), Fintype.card G ≤ h → (lift (Set.range f)).Pack univ p →
      (∃ a, ∀ S : Finset I, (∑ i ∈ S, Values f i) = 0 → ∑ i ∈ S, γ i ≠ a) →
      ∃ (X : Finset V) (H : AddSubgroup G), X.card ≤ d ∧ H ≠ ⊤ ∧
        ∀ W : Walk (gainLift f γ), W.finish = W.start → W.Avoids (both X) → W.gain ∈ H) := by
  intro solve p h
  obtain ⟨d,bound⟩ := solve p h
  refine ⟨d,?_⟩
  intro V I G _ _ _ _ f γ size pack missing
  obtain ⟨X,H,small,proper,cut⟩ := bound f γ size pack missing
  refine ⟨X,H,small,proper,fun W cl free ↦ ?_⟩
  apply trappedWalk (U := univ \ both X) _ W cl
  · exact fun x hx ↦ mem_sdiff.mpr ⟨mem_univ _,free x hx⟩
  exact fun C sub ↦ cut C (disjoint_left.mpr fun _ h ↦ (mem_sdiff.mp (sub h)).2)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # The obstruction concentrated in a self-mate strong component -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Finset GainGraphs BrambleWall
open scoped Classical

variable {V I G : Type} [AddCommGroup G] (f : I → Dart V) (γ : I → G)

def Realized (R : Finset V) (g : G) : Prop :=
  ∃ E : Finset I, ∑ i ∈ E, Values f i = 0 ∧ ∑ i ∈ E, γ i = g ∧
    ∀ i ∈ E, (f i).tail.1 ∈ R ∧ (f i).head.1 ∈ R

def gains (R : Finset V) : AddSubgroup G :=
  AddSubgroup.closure {g | ∃ C : SimpleCycle (gainLift f γ), sites C.verts ⊆ R ∧ C.gain = g}

structure Hub (R : Finset V) (S : Finset (State V)) : Prop where
  sub : sites S ⊆ R
  strong : SimpleIsStronglyConnectedSet (directed f) S
  stable : ∀ x ∈ S, mate x ∈ S
  cover : ∀ T, sites T ⊆ R → SimpleIsStronglyConnectedSet (directed f) T →
    (∀ x ∈ T, mate x ∈ T) → T ⊆ S

def HubEquality : Prop :=
  ∀ p h : ℕ, ∃ t : ℕ, ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (γ : I → G) (R : Finset V) (H : AddSubgroup G),
    Fintype.card G ≤ h → (lift (Set.range f)).Pack univ p → gains f γ R ≤ H →
    (∀ X : Finset V, X.card ≤ t → ∃ S, Hub f (R \ X) S ∧ H ≤ gains f γ (sites S)) →
    ∀ g ∈ H, Realized f γ R g

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Anchored fences allowing paired strong components outside the hub

Here the hub covers the self-mate components. Cycles on other sheets
are allowed. All losses are charged to physical site deletions.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset DirectedPaths LinkageWall FenceClosure
open scoped Classical

variable {I V : Type} {D : Digraph (State V)} {r t : ℕ}

def HubPersistent (f : I → Dart V) (R : Finset V) (d : ℕ) : Prop :=
  ∀ X : Finset V, X.card ≤ d → ∃ S, Equality.Hub f (R \ X) S

def HubRobust (f : I → Dart V) (R A : Finset V) (d : ℕ) : Prop :=
  A.card = d ∧ ∀ X : Finset V, X.card < d → ∀ S, Equality.Hub f (R \ X) S →
    (A \ sites S).card ≤ X.card

def HubMarks (f : I → Dart V) (R : Finset V) (d : ℕ) : Prop :=
  ∃ L A, Trail f R L ∧ A ⊆ used L ∧ HubRobust f R A d

def HubAnchored (f : I → Dart V) (R : Finset V) (b c : ℕ) (Q : Linkage D r) : Prop :=
  ∀ X : Finset V, X.card ≤ b → ∀ T, Equality.Hub f (R \ X) T →
    (univ.filter (fun i ↦ ∃ x ∈ (Q.paths i).verts, x ∉ T)).card ≤ c * X.card

def HubBoard (f : I → Dart V) (R : Finset V) (b c s : ℕ) : Prop :=
  ∃ D ≤ inside f R, OneSheet D ∧
    ∃ F : AlternatingFence D (2*s) s, HubAnchored f R b c F.cols

def HubSparseSheet (f : I → Dart V) (R : Finset V) (b c z K : ℕ) : Prop :=
  ∀ D ≤ inside f R, OneSheet D → ∀ {m r : ℕ} (P : Linkage D m) (Q : Linkage D r),
    1 ≤ m → HubAnchored f R b c Q → RelMinimal P Q.arcGraph → ¬ CommonContacts P Q z (K*m)

def HubLight (f : I → Dart V) (R : Finset V) (b c z : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ D ≤ inside f R, Displays f D → ∀ {r : ℕ} (Q : Linkage D r), Displays f Q.arcGraph →
    HubAnchored f R b c Q → ∀ S n, Sheet S → Joins D S (S.image mate) n →
    ∃ P : Linkage D n, P.starts ⊆ S ∧ P.ends ⊆ S.image mate ∧ (heavy P Q z).card ≤ B n

def HubSafePaths (f : I → Dart V) (R : Finset V) (b c : ℕ) (L : Fin r → List (State V)) : Prop :=
  ∀ X : Finset V, X.card ≤ b → ∀ T, Equality.Hub f (R \ X) T →
    (univ.filter (fun i ↦ ∃ x ∈ L i, x ∉ T)).card ≤ c * X.card

def HubPhysicalLight (f : I → Dart V) (R : Finset V) (b c z : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ D ≤ inside f R, Displays f D → ∀ {r : ℕ} (L : Fin r → List (State V)),
    PhysicalPaths D L → HubSafePaths f R b c L → ∀ S n, Sheet S → Joins D S (S.image mate) n →
    ∃ P : Linkage D n, P.starts ⊆ S ∧ P.ends ⊆ S.image mate ∧ (crowded P L z).card ≤ B n

def HubEntry (f : I → Dart V) (R : Finset V) (b c : ℕ) (S : Finset (State V)) : Prop :=
  ∀ X : Finset V, X.card ≤ b → ∀ T, Equality.Hub f (R \ X) T →
    (S.filter (fun v ↦ ¬ ∃ x ∈ T, WalkAvoiding (inside f R) x v (both X))).card ≤ c * X.card

def HubOffers (f : I → Dart V) (R : Finset V) (b c r n : ℕ) : Prop :=
  ∀ D ≤ inside f R, Displays f D → ∀ S : Fin r → Finset (State V),
    (∀ i, Sheet (S i) ∧ HubEntry f R b c (S i) ∧ Joins D (S i) ((S i).image mate) n) →
      Samples D S

structure HubSegments (f : I → Dart V) (R A : Finset V) (b n : ℕ)
    (L : Fin t → List (State V)) (S : Fin t → Finset (State V)) : Prop where
  paths : PhysicalPaths (inside f R) L
  safe : HubSafePaths f R b 3 L
  sheet : Sheet (forward L)
  onPath : ∀ i, S i ⊆ (L i).toFinset
  marks : ∀ i, sites (S i) ⊆ A
  size : ∀ i, n ≤ (S i).card

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # A cycle packing confined to one sheet projects to a binary word -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open GainGraphs PackingTransversals WallAccess Finset
open scoped Classical
open private unique_start ends from GroupOptimization.DeltaModularIP.Shared.Flow.ClipMinimal

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R T U : Finset V} {S : Finset (State V)} {a b : G}

theorem Realized.zero : Realized f γ R 0 := ⟨∅,by simp⟩

theorem Realized.mono (h : Realized f γ R a) (sub : R ⊆ U) : Realized f γ U a := by
  obtain ⟨E,bal,eq,ends⟩ := h
  exact ⟨E,bal,eq,fun i hi ↦ ⟨sub (ends i hi).1,sub (ends i hi).2⟩⟩

theorem Realized.add (h : Realized f γ R a) (k : Realized f γ T b)
    (dis : Disjoint R T) (r : R ⊆ U) (t : T ⊆ U) : Realized f γ U (a+b) := by
  obtain ⟨E,bal,rfl,e⟩ := h
  obtain ⟨F,bal',rfl,f'⟩ := k
  have sep : Disjoint E F := disjoint_left.mpr fun i hi hj ↦
    disjoint_left.mp dis (e i hi).1 (f' i hj).1
  refine ⟨E ∪ F, by rw [sum_union sep,bal,bal',add_zero], sum_union sep, ?_⟩
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact ⟨r (e i h).1,r (e i h).2⟩
  exact ⟨t (f' i h).1,t (f' i h).2⟩

omit [AddCommGroup G] in
theorem reading (f : I → Dart V) (γ : I → G) (e : I × Bool) :
    (f e.1).Goes ((gainLift f γ).tail e) ((gainLift f γ).head e) := by
  rcases e with ⟨i,_|_⟩
  · exact Or.inr ⟨rfl,rfl⟩
  exact Or.inl ⟨rfl,rfl⟩

omit [AddCommGroup G] in
private theorem telescope {x y : State V} {L : List (I × Bool)}
    (h : Follows (gainLift f γ) x L y) :
    ((L.map Prod.fst).map (Values f)).sum = atom x - atom y := by
  induction L generalizing x with
  | nil =>
    obtain rfl : x = y := h
    simp
  | cons e L ih =>
    obtain ⟨rfl,h⟩ := h
    simp only [List.map_cons,List.sum_cons,ih h,Values,(reading f γ e).value]
    abel

theorem cycle_word (C : SimpleCycle (gainLift f γ)) (sheet : Sheet C.verts) :
    Realized f γ (sites C.verts) C.gain := by
  let L := C.arcs.map Prod.fst
  have tail (e) (he : e ∈ C.arcs) := (cycle_visit C).mp (tail_mem_verts _ he)
  have head (e) (he : e ∈ C.arcs) := (cycle_visit C).mp (head_mem_verts _ he)
  have nd : L.Nodup := by
    apply List.Nodup.map_on _ (C.nodupVerts.of_map _)
    intro e he d hd same
    apply List.inj_on_of_nodup_map C.nodupVerts he hd
    exact unique_start sheet (tail e he) (head e he) (tail d hd) (head d hd)
      (reading f γ e) (same.symm ▸ reading f γ d)
  refine ⟨L.toFinset, ?_, ?_, ?_⟩
  · rw [List.sum_toFinset _ nd, telescope C.follows, C.closed, sub_self]
  · rw [List.sum_toFinset _ nd]
    simp only [L,List.map_map]
    rfl
  intro i hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  exact ends (tail e he) (head e he) (reading f γ e)

private theorem pack_word (P : CyclePacking (gainLift f γ)) (sheet : Sheet S)
    (sub : ∀ C ∈ P.cycles, C.verts ⊆ S) : Realized f γ (sites S) P.totalGain := by
  rcases P with ⟨L,pw⟩
  induction L generalizing S with
  | nil => exact Realized.zero
  | cons C L ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp pw
    have inside := sub C (by simp)
    have next : ∀ Z ∈ L, Z.verts ⊆ S \ C.verts := by
      intro Z hz x hx
      exact mem_sdiff.mpr ⟨sub Z (List.mem_cons_of_mem _ hz) hx,
        fun bad ↦ disjoint_left.mp (sep Z hz) bad hx⟩
    have dis : Disjoint (sites C.verts) (sites (S \ C.verts)) := by
      apply disjoint_left.mpr
      intro v h k
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨y,hy,eq⟩ := mem_image.mp k
      obtain ⟨hy,ny⟩ := mem_sdiff.mp hy
      exact ny ((sheet.inj hy (inside hx) eq).symm ▸ hx)
    rw [CyclePacking.totalGain,List.map_cons,List.sum_cons]
    exact (cycle_word C (fun x hx k ↦ sheet x (inside hx) (inside k))).add
      (ih (S := S \ C.verts) (fun x hx k ↦ sheet x (sdiff_subset hx) (sdiff_subset k)) tail next)
      dis (sites_mono inside) (sites_mono sdiff_subset)

theorem sheet_realized (sheet : Sheet S) (g : G) (hg : g ∈ spectrumOn (gainLift f γ) S) :
    Realized f γ (sites S) g := by
  obtain ⟨P,hP,rfl⟩ := hg
  exact pack_word P sheet hP

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

/-! # Deletion and assembly on physical regions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open GainGraphs PackingTransversals Finset BrambleWall Packing Critical
open scoped Classical
open private Packing.Joins Joins.step Joins.refl from GroupOptimization.DeltaModularIP.Shared.Packing.MarkedTypes

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R T U X : Finset V} {S : Finset (State V)} {d k : ℕ} {H : AddSubgroup G}

theorem gains_le : gains f γ R ≤ H ↔ Trapped (gainLift f γ) (both R) H := by
  rw [gains,AddSubgroup.closure_le]
  constructor
  · exact fun h C sub ↦ h ⟨C,sites_sub.mpr sub,rfl⟩
  rintro h _ ⟨C,sub,rfl⟩
  exact h C (sites_sub.mp sub)

theorem gains_mono (sub : R ⊆ T) : gains f γ R ≤ gains f γ T :=
  AddSubgroup.closure_mono fun _ ⟨C,h,eq⟩ ↦ ⟨C,h.trans sub,eq⟩

theorem cycle_mem (C : SimpleCycle (gainLift f γ)) (sub : sites C.verts ⊆ R) :
    C.gain ∈ gains f γ R := AddSubgroup.subset_closure ⟨C,sub,rfl⟩

def Solved (f : I → Dart V) (γ : I → G) (R : Finset V) (d : ℕ) : Prop :=
  ∃ X : Finset V, X.card ≤ d ∧ ∀ g ∈ gains f γ (R \ X), Realized f γ R g

theorem Solved.prepend (h : Solved f γ (R \ X) d) (le : X.card + d ≤ k) :
    Solved f γ R k := by
  obtain ⟨Y,small,ok⟩ := h
  refine ⟨X ∪ Y,(card_union_le ..).trans ((Nat.add_le_add_left small _).trans le),?_⟩
  rw [← sdiff_sdiff_left]
  exact fun g hg ↦ (ok g hg).mono sdiff_subset

theorem cycle_live (C : SimpleCycle (gainLift f γ)) : Live (directed f) C.verts := by
  refine ⟨⟨_,cycle_start_mem C⟩,fun v hv ↦ ?_⟩
  simp only [SimpleCycle.verts,List.mem_toFinset] at hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  exact ⟨_,(cycle_visit C).mp (head_mem_verts _ he),_,reading f γ e⟩

theorem cycle_strong [Fintype V] (C : SimpleCycle (gainLift f γ)) :
    SimpleIsStronglyConnectedSet (directed f) C.verts := by
  refine ⟨(cycle_live C).1,fun x hx y hy ↦ ?_⟩
  have free : C.toWalk.Avoids (univ \ C.verts) :=
    fun _ h k ↦ (mem_sdiff.mp k).2 ((cycle_visit C).mp h)
  obtain ⟨Q,hs,ht,hv⟩ := reach_iff_avoiding.mp (cycle_reaches C free hx hy)
  have ch : Q.verts.IsChain (fun u v ↦ (directed f).Adj u v ∧ v ∈ C.verts) := by
    refine Q.chain.imp_of_mem_imp fun _ v _ h edge ↦ ?_
    obtain ⟨e,rfl,rfl⟩ := edge
    exact ⟨⟨_,reading f γ e⟩,by simpa using hv _ h⟩
  have base : Packing.Joins (directed f) C.verts x Q.start := hs.symm ▸ Joins.refl _ hx
  exact ht ▸ ch.induction (Packing.Joins (directed f) C.verts x) Q.verts
    (fun _ _ e prev ↦ Joins.step prev e.1 e.2) (fun _ ↦ base) Q.finish (List.getLast_mem _)

theorem Solved.split [Fintype V] (block : Block f R S)
    (h : Solved f γ (sites S) d) (k' : Solved f γ (R \ sites S) k) :
    Solved f γ R (d+k) := by
  obtain ⟨X,small,a⟩ := h
  obtain ⟨Y,tiny,b⟩ := k'
  refine ⟨X ∪ Y,(card_union_le ..).trans (Nat.add_le_add small tiny),?_⟩
  have le : gains f γ (R \ (X ∪ Y)) ≤ gains f γ (sites S \ X) ⊔
      gains f γ ((R \ sites S) \ Y) := by
    apply gains_le.mpr
    intro C sub
    have within := sites_sub.mpr sub
    have inside := within.trans sdiff_subset
    by_cases dis : Disjoint (sites S) (sites C.verts)
    · apply le_sup_right (α := AddSubgroup G)
      apply cycle_mem
      intro v hv
      obtain ⟨hr,hxy⟩ := mem_sdiff.mp (within hv)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hr,disjoint_right.mp dis hv⟩,
        fun hy ↦ hxy (mem_union_right _ hy)⟩
    apply le_sup_left (α := AddSubgroup G)
    apply cycle_mem
    have hs : sites C.verts ⊆ sites S := by
      rcases block.orient inside (cycle_strong C) (cycle_live C) dis with e | e
      · exact sites_mono e
      simpa only [sites_reverse] using sites_mono e
    exact fun _ hv ↦ mem_sdiff.mpr ⟨hs hv,fun hx ↦
      (mem_sdiff.mp (within hv)).2 (mem_union_left _ hx)⟩
  intro g hg
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp (le hg)
  exact (a x hx).add (b y hy) disjoint_sdiff_self_right block.sub sdiff_subset

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # Simultaneous deletion on all paired strong components -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Finset GainGraphs PackingTransversals WallAccess Critical BrambleWall Packing
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R : Finset V} {S : Finset (State V)} {H : AddSubgroup G}

def Clean (f : I → Dart V) (R : Finset V) : Prop :=
  ∀ S, sites S ⊆ R → SimpleIsStronglyConnectedSet (directed f) S → Live (directed f) S →
    (∀ x ∈ S, mate x ∈ S) → False

omit [AddCommGroup G] in
theorem orient [Fintype V] {R : Finset V} (clean : Clean f R) :
    ∃ S, Sheet S ∧ sites S ⊆ R ∧ ∀ T, sites T ⊆ R →
      SimpleIsStronglyConnectedSet (directed f) T → Live (directed f) T →
      T ⊆ S ∨ T.image mate ⊆ S := by
  by_cases has : ∃ T, sites T ⊆ R ∧ Live (directed f) T
  · obtain ⟨T,sub,live⟩ := has
    obtain ⟨S,b⟩ := maximal sub live
    have sheet : Sheet S := by
      by_contra bad
      exact clean S b.sub b.strong b.live (b.stable bad)
    have lt : (R \ sites S).card < R.card := by
      obtain ⟨x,hx⟩ := b.live.1
      have mem := mem_image_of_mem Prod.fst hx
      exact card_lt_card ⟨sdiff_subset,fun h ↦ (mem_sdiff.mp (h (b.sub mem))).2 mem⟩
    obtain ⟨U,su,iu,all⟩ := orient (R := R \ sites S)
      (fun A ha ↦ clean A (ha.trans sdiff_subset))
    have dis : ∀ x ∈ S, mate x ∉ U := fun x hx hm ↦
      (mem_sdiff.mp (iu (mem_image_of_mem Prod.fst hm))).2
        (show x.1 ∈ sites S from mem_image_of_mem Prod.fst hx)
    refine ⟨S ∪ U,?_,?_,?_⟩
    · intro x hx hy
      rcases mem_union.mp hx with a | a <;> rcases mem_union.mp hy with c | c
      · exact sheet x a c
      · exact dis x a c
      · exact dis _ c (by rwa [mate_twice])
      exact su x a c
    · exact sites_sub.mpr (union_subset (sites_sub.mp b.sub) (sites_sub.mp (iu.trans sdiff_subset)))
    intro Z hz sz lz
    by_cases sep : Disjoint (sites S) (sites Z)
    · have h : sites Z ⊆ R \ sites S := fun x hx ↦ mem_sdiff.mpr ⟨hz hx,disjoint_right.mp sep hx⟩
      exact (all Z h sz lz).imp (fun e ↦ e.trans subset_union_right) (fun e ↦ e.trans subset_union_right)
    exact (b.orient hz sz lz sep).imp (fun e ↦ e.trans subset_union_left) (fun e ↦ e.trans subset_union_left)
  exact ⟨∅,by simp [Sheet],by simp [sites],fun T h _ l ↦ (has ⟨T,h,l⟩).elim⟩
termination_by R.card

private def flip (e : I × Bool) : I × Bool := (e.1,!e.2)

omit [AddCommGroup G] in
private theorem reverse_follows {x y : State V} {L : List (I × Bool)}
    (h : Follows (gainLift f γ) x L y) :
    Follows (gainLift f γ) (mate y) (L.reverse.map flip) (mate x) := by
  induction L generalizing x with
  | nil =>
    obtain rfl : x = y := h
    rfl
  | cons e L ih =>
    obtain ⟨rfl,h⟩ := h
    rw [List.reverse_cons,List.map_append]
    refine (follows_append _ _).mpr ⟨_,ih h,?_⟩
    rcases e with ⟨i,_|_⟩ <;> simp [Follows,gainLift,flip,mate]

private theorem reverse_gain [Fintype I] (h : Trapped (gainLift f γ) S H)
    (C : SimpleCycle (gainLift f γ)) (sub : C.verts.image mate ⊆ S) : C.gain ∈ H := by
  let W : Walk (gainLift f γ) :=
    ⟨_,_,_,reverse_follows C.follows⟩
  have gain : W.gain = C.gain := by
    simp only [W,Walk.gain,SimpleCycle.gain,List.map_map,List.map_reverse,List.sum_reverse]
    rfl
  rw [← gain]
  refine trappedWalk h W (congrArg mate C.closed.symm) ?_
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact sub (mem_image_of_mem _ ((cycle_visit C).mp (finish_mem_verts _)))
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  change e ∈ C.arcs.reverse.map flip at he
  obtain ⟨e,hre,rfl⟩ := List.mem_map.mp he
  have eq : (gainLift f γ).head (flip e) = mate ((gainLift f γ).tail e) := by
    rcases e with ⟨i,_|_⟩ <;> simp [gainLift,flip,mate]
  rw [eq]
  exact sub (mem_image_of_mem _ ((cycle_visit C).mp (tail_mem_verts _ (List.mem_reverse.mp hre))))

private theorem directedCut (h : ℕ) :
    ∃ d : ℕ, ∀ {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]
      (D : GainMultidigraph V E G) (U : Finset V), Fintype.card G ≤ h →
      ∃ (X : Finset V) (H : AddSubgroup G), X.card ≤ d ∧ Trapped D (U \ X) H ∧
        (H : Set G) ⊆ spectrumOn D U := by
  obtain ⟨κ,_,_,bound⟩ := GroupConstrainedIP.confiningPackingGains.{0,0,0}
  refine ⟨κ (h+2),?_⟩
  intro V E G _ _ _ _ D U size
  let D' := onArcs D (PackingTransversals.inside D U)
  have eq : packingGains D' = spectrumOn D U := by
    change gainSpectrum D' = _
    rw [← spectrumOn_univ,restrict_spectrum,inter_univ]
  by_cases full : packingGains D' = Set.univ
  · exact ⟨∅,⊤,by simp,fun _ _ ↦ AddSubgroup.mem_top _,
      fun _ _ ↦ by rw [← eq,full]; trivial⟩
  have big : 2 ≤ Fintype.card G := by
    by_contra! small
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    apply full
    rw [eq,Set.eq_univ_iff_forall]
    exact fun g ↦ (Subsingleton.elim (0:G) g) ▸ zero_mem_on _
  obtain ⟨X,H,small,_,res⟩ := bound (h+2) (by omega) G big (by omega) _ _ D' full
  refine ⟨X,H,small,?_,?_⟩
  · intro C sub
    have inU := sub.trans sdiff_subset
    obtain ⟨Z,verts,gain⟩ := restrict_cycle (PackingTransversals.inside D U) C
      (fun e he ↦ mem_filter.mpr ⟨mem_univ _,inU ((cycle_visit C).mp (tail_mem_verts _ he)),
        inU ((cycle_visit C).mp (head_mem_verts _ he))⟩)
    change C.gain ∈ (H : Set G)
    rw [← res,← gain]
    exact avoiding_cycle_gain X Z (by rw [verts]; exact disjoint_left.mpr fun _ hv ↦
      (mem_sdiff.mp (sub hv)).2)
  rw [← res,← eq]
  exact (deletion_spectrum X).trans ((spectrumOn_mono (subset_univ _)).trans (spectrumOn_univ.le))

theorem cleanCut (h : ℕ) :
    ∃ d : ℕ, ∀ {V I G : Type} [Fintype V] [Fintype I] [AddCommGroup G] [Fintype G]
      (f : I → Dart V) (γ : I → G) (R : Finset V), Fintype.card G ≤ h →
      Clean f R → Solved f γ R d := by
  obtain ⟨d,bound⟩ := directedCut h
  refine ⟨d,?_⟩
  intro V I G _ _ _ _ f γ R size clean
  obtain ⟨S,sheet,inside,all⟩ := orient clean
  obtain ⟨X,H,small,cut,hit⟩ := bound (gainLift f γ) S size
  have cut' : Trapped (gainLift f γ) (S \ X) H := by
    convert cut using 3
  have le : gains f γ (R \ sites X) ≤ H := by
    apply gains_le.mpr
    intro C sub
    have inc := sites_sub.mpr sub
    have dis {T} (h : sites T ⊆ R \ sites X) (k : T ⊆ S) : T ⊆ S \ X :=
      fun x hx ↦ mem_sdiff.mpr ⟨k hx,fun hx' ↦ (mem_sdiff.mp
        (h (mem_image_of_mem Prod.fst hx))).2 (mem_image_of_mem Prod.fst hx')⟩
    rcases all _ (inc.trans sdiff_subset) (cycle_strong C) (cycle_live C) with k | k
    · exact cut' C (dis inc k)
    exact reverse_gain cut' C (dis (by rwa [sites_reverse]) k)
  exact ⟨sites X, card_image_le.trans small,
    fun g hg ↦ (sheet_realized sheet g (hit (le hg))).mono inside⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

end

/-! # The unique persistent self-mate component -/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Equality

open Finset BrambleWall Packing Critical
open scoped Classical
open private first_edge from GroupOptimization.DeltaModularIP.Shared.Flow.ClipMinimal

variable {V I : Type} {f : I → Dart V}
    {R T : Finset V} {S : Finset (State V)}

theorem stable_live (strong : SimpleIsStronglyConnectedSet (directed f) S)
    (stable : ∀ x ∈ S, mate x ∈ S) : Live (directed f) S := by
  refine ⟨strong.1,fun x hx ↦ ?_⟩
  obtain ⟨p,hp,ht,inside⟩ := strong.2 x hx _ (stable x hx)
  obtain ⟨y,hy,edge⟩ := first_edge p (by rw [hp,ht]; exact (mate_distinct _).symm)
  exact ⟨y,inside y hy,hp ▸ edge⟩

theorem dirty [Fintype V] (bad : ¬ Clean f R) : ∃ S, Block f R S ∧ ¬ Sheet S := by
  unfold Clean at bad
  push Not at bad
  obtain ⟨T,inside,strong,live,stable,_⟩ := bad
  let C := univ.filter fun S ↦ sites S ⊆ R ∧ Live (directed f) S ∧
    SimpleIsStronglyConnectedSet (directed f) S ∧ ¬ Sheet S
  have mem : T ∈ C := by
    obtain ⟨x,hx⟩ := live.1
    exact mem_filter.mpr ⟨mem_univ _,inside,live,strong,fun h ↦ h _ hx (stable _ hx)⟩
  obtain ⟨S,hs,best⟩ := C.exists_max_image card ⟨T,mem⟩
  obtain ⟨sub,ls,ss,conflict⟩ := (mem_filter.mp hs).2
  refine ⟨S,⟨sub,ls,ss,?_⟩,conflict⟩
  intro U hu su lu meet
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp meet
  have joined := strong_union ss su ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
  have within := sites_sub.mpr (union_subset (sites_sub.mp sub) (sites_sub.mp hu))
  have all : Live (directed f) (S ∪ U) := by
    refine ⟨joined.1,fun v hv ↦ ?_⟩
    rcases mem_union.mp hv with h | h
    · obtain ⟨w,hw,e⟩ := ls.2 v h
      exact ⟨w,mem_union_left _ hw,e⟩
    obtain ⟨w,hw,e⟩ := lu.2 v h
    exact ⟨w,mem_union_right _ hw,e⟩
  have inC : S ∪ U ∈ C := mem_filter.mpr ⟨mem_univ _,within,all,joined,fun good ↦
    conflict fun x h k ↦ good x (mem_union_left _ h) (mem_union_left _ k)⟩
  exact subset_union_right.trans (eq_of_subset_of_card_le subset_union_left (best _ inC)).ge

theorem hub (b : Block f R S) (bad : ¬ Sheet S) (clean : Clean f (R \ sites S)) :
    Hub f R S := by
  have stable := b.stable bad
  refine ⟨b.sub,b.strong,stable,?_⟩
  intro T sub st rev
  have live := stable_live st rev
  have meet : ¬ Disjoint (sites S) (sites T) :=
    fun d ↦ clean T (subset_sdiff.mpr ⟨sub,d.symm⟩) st live rev
  rcases b.orient sub st live meet with h | h
  · exact h
  exact fun x hx ↦ h (mem_image.mpr ⟨_,rev x hx,mate_twice _⟩)

def LocalLimit (f : I → Dart V) (R : Finset V) (k : ℕ) :=
  Limit (fun A ↦ A ⊆ R ∧ Negative f A) k

theorem LocalLimit.mono {k : ℕ} (h : LocalLimit f R k) (sub : T ⊆ R) :
    LocalLimit f T k := fun n g hg ↦ h n g fun i ↦ ⟨(hg i).1.trans sub,(hg i).2⟩

theorem LocalLimit.beside {k : ℕ} (h : LocalLimit f R k) (sub : T ⊆ R)
    {A : Finset V} (inc : A ⊆ R) (neg : Negative f A) (sep : Disjoint A T) :
    ∃ j < k, LocalLimit f T j := by
  cases k with
  | zero =>
    have le := h 1 (fun _ ↦ A) (fun _ ↦ ⟨inc,neg⟩) (fun i j ne ↦ (ne (Subsingleton.elim i j)).elim)
    omega
  | succ k =>
    refine ⟨k,Nat.lt_succ_self _,?_⟩
    intro n g hg
    exact Limit.beside h ⟨inc,neg⟩ n g fun i ↦
      ⟨⟨(hg i).1.trans sub,(hg i).2⟩,sep.mono_right (hg i).1⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Equality

/-! # Path closure for the persistent hub -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap DirectedPaths LinkageWall FenceClosure
open scoped Classical

namespace Equality.Hub

open private reverse_edge from GroupOptimization.DeltaModularIP.Shared.Flow.ClipMinimal

variable {V I : Type} {f : I → Dart V} {S T : Finset (State V)} {R H : Finset V}

theorem contains (C : Hub f R S) (B : Hub f H T) (avoid : sites T ⊆ R) : T ⊆ S :=
  C.cover T avoid B.strong B.stable

theorem between (C : Hub f R S) (L : List (State V)) (chain : L.IsChain (directed f).Adj)
    (ne : L ≠ []) (live : ∀ x ∈ L, x.1 ∈ R) (first : L.head ne ∈ S) (last : L.getLast ne ∈ S) :
    ∀ x ∈ L, x ∈ S := by
  let A := S ∪ L.toFinset
  obtain ⟨strong,active⟩ := Center.add_chain C.strong (stable_live C.strong C.stable)
    chain ne first last
  have sub : sites A ⊆ R := sites_sub.mpr (union_subset (sites_sub.mp C.sub)
    (fun x hx ↦ in_both.mpr (live x (List.mem_toFinset.mp hx))))
  have chain' : (L.reverse.map mate).IsChain (directed f).Adj := by
    rw [List.isChain_map,List.isChain_reverse]
    exact chain.imp_of_mem_imp fun _ _ _ _ e ↦ reverse_edge e
  have joined := (Center.add_chain strong active chain' (by simp [ne])
    (by rw [List.head_map,List.head_reverse]; exact mem_union_left _ (C.stable _ last))
    (by rw [List.getLast_map,List.getLast_reverse]; exact mem_union_left _ (C.stable _ first))).1
  have eq : A ∪ A.image mate = A ∪ (L.reverse.map mate).toFinset := by
    simp only [A, image_union]
    rw [← union_assoc,union_eq_left.mpr (show S.image mate ⊆ S ∪ L.toFinset from
      image_subset_iff.mpr fun x hx ↦ mem_union_left _ (C.stable x hx))]
    ext
    simp
  have bound : A ∪ A.image mate ⊆ S := by
    refine C.cover _ (sites_sub.mpr (union_subset (sites_sub.mp sub)
      (sites_sub.mp (by rwa [Critical.sites_reverse]))))
      (eq.symm ▸ joined) ?_
    intro x h
    rcases mem_union.mp h with hx | hx
    · exact mem_union_right _ (mem_image_of_mem mate hx)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [mate_twice]
    exact mem_union_left _ hy
  exact fun x hx ↦ bound (mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr hx)))

end Equality.Hub

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Robust marks and links using only self-mate sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap DirectedPaths LinkageWall FenceClosure
open scoped Classical

variable {V I : Type} {f : I → Dart V} {R X A : Finset V}
  {B : Finset (Finset (State V))} {S U' : Finset (State V)} {d : ℕ}
  {L U W : List (State V)}

namespace MarkIntervals

open private divide charge from GroupOptimization.DeltaModularIP.Shared.Flow.ForcedBoard

private theorem throughHub {m : State V} (C : Equality.Hub f R S)
    (walk : Trail f R (U ++ m :: W)) (left : Meets U S) (right : Meets (m :: W) S) :
    m ∈ S := by
  obtain ⟨u, hu, start⟩ := left
  obtain ⟨w, hw, stop⟩ := right
  rcases List.mem_cons.mp hw with rfl | hw
  · exact stop
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hu
  obtain ⟨c, e, rfl⟩ := List.append_of_mem hw
  let K := (u :: b ++ m :: c) ++ [w]
  have sub : K <:+: ((a ++ u :: b) ++ m :: (c ++ w :: e)) :=
    ⟨a, e, by simp [K]⟩
  exact C.between K (walk.1.infix sub) (by simp [K])
    (fun x hx ↦ walk.2.2 x (sub.subset hx)) (by simpa [K] using start)
    (by simpa [K] using stop) m (by simp [K])

private theorem meetingHub (family : ∀ T ∈ B, ∃ H ⊆ R, Equality.Hub f H T)
    (rich : Eludes (touched B L) d) (size : X.card ≤ d) (C : Equality.Hub f (R \ X) S) :
    Meets L S := by
  obtain ⟨T, mem, avoid⟩ := rich X size
  obtain ⟨ht, x, hx, xt⟩ := mem_filter.mp mem
  obtain ⟨H, sub, center⟩ := family T ht
  have inside := subset_sdiff.mpr ⟨center.sub.trans sub, avoid⟩
  exact ⟨x, hx, C.contains center inside xt⟩

theorem chooseHubMark (family : ∀ T ∈ B, ∃ H ⊆ R, Equality.Hub f H T)
    (walk : Trail f R (U ++ W)) (left : Eludes (touched B U) d)
    (right : Eludes (touched B W) d) :
    ∃ m ∈ used (U ++ W), ∀ X : Finset V, X.card ≤ d → ∀ S, Equality.Hub f (R \ X) S →
      Disjoint (used (U ++ W)) X → m ∈ sites S := by
  cases W with
  | nil =>
    obtain ⟨T, mem, _⟩ := right ∅ (by simp)
    obtain ⟨x, hx, _⟩ := (mem_filter.mp mem).2
    simp at hx
  | cons m W =>
    refine ⟨m.1, used_mem (by simp), ?_⟩
    intro X size S C avoid
    have clean : Trail f (R \ X) (U ++ m :: W) := by
      refine ⟨walk.1, walk.2.1, fun x hx ↦ mem_sdiff.mpr ⟨walk.2.2 x hx, ?_⟩⟩
      exact disjoint_left.mp avoid (used_mem hx)
    have inside := throughHub C clean (meetingHub family left size C) (meetingHub family right size C)
    exact mem_image_of_mem _ inside

theorem selectHubMarks (family : ∀ T ∈ B, ∃ H ⊆ R, Equality.Hub f H T)
    (n : ℕ) (walk : Trail f R L) (rich : Eludes (touched B L) (2*n*(d+1))) :
    ∃ A ⊆ used L, A.card = n ∧ ∀ X : Finset V, X.card ≤ d → ∀ S, Equality.Hub f (R \ X) S →
      (A \ sites S).card ≤ (used L ∩ X).card := by
  induction n generalizing L with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ n ih =>
    rw [show 2*(n+1)*(d+1) = d+1+(d+1+2*n*(d+1)) by ring] at rich
    obtain ⟨U, Z, rfl, left, rest⟩ := cut_eludes rich
    obtain ⟨V', W, rfl, right, tail⟩ := cut_eludes rest
    rw [← List.append_assoc] at walk ⊢
    obtain ⟨pair, suffix, dis⟩ := divide walk
    obtain ⟨m, mem, keep⟩ := chooseHubMark family pair left right
    obtain ⟨A, sub, card, bound⟩ := ih suffix tail
    have fresh : m ∉ A := fun hm ↦ disjoint_left.mp dis mem (sub hm)
    have union : used ((U ++ V') ++ W) = used (U ++ V') ∪ used W := by simp [used]
    rw [union]
    refine ⟨insert m A, insert_subset (mem_union_left _ mem) (sub.trans subset_union_right),
      by rw [card_insert_of_notMem fresh, card], ?_⟩
    intro X size S C
    exact charge dis (bound X size S C) (keep X size S C)

end MarkIntervals

theorem hubIntervals :
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V)
      (B : Finset (Finset (State V))) (L : List (State V)) (d : ℕ),
      (∀ T ∈ B, ∃ H ⊆ R, Equality.Hub f H T) → Trail f R L →
      Eludes (touched B L) (2*d*(d+1)) → HubMarks f R d := by
  intro V I _ f R B L d family walk rich
  obtain ⟨A, sub, card, bound⟩ := MarkIntervals.selectHubMarks family d walk rich
  exact ⟨L, A, walk, sub, card, fun X size S C ↦
    (bound X size.le S C).trans (card_le_card inter_subset_right)⟩

theorem hubMarks :
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V) (p d : ℕ), 0 < d →
      (lift (Set.range f)).Pack univ p → HubPersistent f R ((p+1)*(2*d*(d+1))) →
        HubMarks f R d := by
  intro V I _ f R p d _ pack family
  let B := univ.filter fun S ↦ ∃ H ⊆ R, Equality.Hub f H S
  have centers (S) : S ∈ B ↔ ∃ H ⊆ R, Equality.Hub f H S := by simp [B]
  have cluster : Cluster f R B := by
    constructor
    · intro S mem
      obtain ⟨_,_,c⟩ := (centers S).mp mem
      exact c.strong
    · intro S mem
      obtain ⟨_,le,c⟩ := (centers S).mp mem
      exact c.sub.trans le
    intro S mem
    obtain ⟨_,_,c⟩ := (centers S).mp mem
    exact c.stable
  have eludes : Eludes B ((p+1)*(2*d*(d+1))) := by
    intro X small
    obtain ⟨S,c⟩ := family X small
    exact ⟨S,(centers S).mpr ⟨_,sdiff_subset,c⟩,disjoint_left.mpr fun _ h ↦
      (mem_sdiff.mp (c.sub h)).2⟩
  obtain ⟨L,trail,rich⟩ := denseTrail f R B p _ cluster (pack.mono (subset_univ _)) eludes
  exact hubIntervals f R B L d (fun S ↦ (centers S).mp) trail rich

section

open private joins_of_avoiding from GroupOptimization.DeltaModularIP.Shared.Flow.ClipMinimal
variable {U X : Finset (State V)}

private theorem hubEndpoint (sheet : Sheet S) (sub : sites S ⊆ A) (C : Equality.Hub f R U)
    (small : (A \ sites U).card < S.card) : ∃ x ∈ S, x ∈ U := by
  by_contra! miss
  have incl : sites S ⊆ A \ sites U := by
    intro v hv
    refine mem_sdiff.mpr ⟨sub hv, ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact fun mem ↦ miss x hx (stable_full C.stable mem)
  exact small.not_ge (sheet.card_sites.symm.trans_le (card_le_card incl))

private theorem hubPath (C : Equality.Hub f (R \ sites X) U)
    {s t} (hs : s ∈ U) (ht : t ∈ U) : WalkAvoiding (inside f R) s t X := by
  obtain ⟨p, start, stop, mem⟩ := C.strong.2 s hs t ht
  have safe (x) (hx : x ∈ p.verts) : x.1 ∈ R ∧ x.1 ∉ sites X :=
    mem_sdiff.mp (C.sub (mem_image_of_mem _ (mem x hx)))
  have chain : p.verts.IsChain (inside f R).Adj :=
    p.chain.imp_of_mem_imp fun a b ha hb edge ↦ ⟨(safe a ha).1, (safe b hb).1, edge⟩
  refine ⟨⟨p.verts, p.nonempty, chain⟩, start, stop, ?_⟩
  exact fun x hx hit ↦ (safe x hx).2 (mem_image_of_mem _ hit)

theorem hubLinks :
    ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R A : Finset V) (d : ℕ),
      HubPersistent f R d → HubRobust f R A d → Linked f R A := by
  intro V I _ f R A d persist robust S T hs ht sa ta n ns nt
  apply joins_of_avoiding
  intro X small
  have size : (sites X).card < n := card_image_le.trans_lt small
  have lt : (sites X).card < d :=
    size.trans_le (ns.trans (hs.card_sites.symm.trans_le ((card_le_card sa).trans_eq robust.1)))
  obtain ⟨U, C⟩ := persist (sites X) lt.le
  have bound := (robust.2 (sites X) lt U C).trans_lt size
  obtain ⟨s, sm, su⟩ := hubEndpoint hs sa C (bound.trans_le ns)
  obtain ⟨t, tm, tu⟩ := hubEndpoint ht ta C (bound.trans_le nt)
  exact ⟨s, sm, t, tm, hubPath C su tu⟩

end

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Transferring hub access through sparse contacts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap DirectedPaths LinkageWall FenceClosure
open scoped Classical

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S T : Finset (State V)} {R X : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
  {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
  {d t : ℕ} {A : Finset V}

namespace Access
open private join from GroupOptimization.DeltaModularIP.Shared.Flow.TimeChoice

theorem throughHub (sub : G ≤ inside f R) (center : Equality.Hub f (R \ X) T)
    (p : DirPath G) (inward : ∃ x ∈ T, WalkAvoiding G x p.start (both X))
    (outward : ∃ y ∈ T, WalkAvoiding G p.finish y (both X))
    (safe : p.toDirWalk.Avoids (both X)) : ∀ v ∈ p.verts, v ∈ T := by
  obtain ⟨x, hx, a, first, ha, avoidA⟩ := inward
  obtain ⟨y, hy, b, hb, last, avoidB⟩ := outward
  obtain ⟨w, left, right, mem⟩ := join a p.toDirWalk ha
  obtain ⟨L, source, sink, vertices⟩ := join w b (right.trans hb.symm)
  have initial : L.start ∈ T := by rwa [source, left, first]
  have final : L.finish ∈ T := by rwa [sink, last]
  have insideR : ∀ v ∈ L.verts, v.1 ∈ R := by
    apply L.chain.induction (fun v ↦ v.1 ∈ R) L.verts (fun _ _ e _ ↦ (sub e).2.1)
    exact fun _ ↦ (mem_sdiff.mp (sites_sub.mp center.sub initial |> in_both.mp)).1
  have live (v) (hv : v ∈ L.verts) : v.1 ∈ R \ X := by
    refine mem_sdiff.mpr ⟨insideR _ hv, fun hit ↦ ?_⟩
    have lost : v ∈ both X := in_both.mpr hit
    rw [vertices, mem] at hv
    exact hv.elim (fun h ↦ h.elim (fun h ↦ avoidA v h lost) (fun h ↦ safe v h lost))
      (fun h ↦ avoidB v h lost)
  intro v hv
  exact center.between L.verts (L.chain.imp fun _ _ h ↦ (sub h).2.2)
    L.nonempty live initial final _ ((vertices v).mpr (Or.inl ((mem v).mpr (Or.inr hv))))

end Access

open private start_inj endpoint_bound from GroupOptimization.DeltaModularIP.Shared.Flow.ForcedBoard

theorem transferHub {I V : Type} [Fintype V] {f : I → Dart V} {R : Finset V}
    {D : Digraph (State V)} {s r b c : ℕ} (sub : D ≤ inside f R)
    (P : Linkage D s) (Q : Linkage D r) (anchor : HubAnchored f R b c Q)
    (e d : Fin s ↪ Fin r)
    (top : TransferTwo D (univ.image (fun i ↦ (Q.paths (d i)).start)) P.starts)
    (bot : TransferTwo D P.ends (univ.image (fun i ↦ (Q.paths (e i)).finish))) :
    HubAnchored f R b (2*c+10) P := by
  intro X small T center
  have budget := anchor X small T center
  let F := univ.filter fun i ↦ ¬ ∃ x ∈ T, WalkAvoiding D x (P.paths i).start (both X)
  let B := univ.filter fun i ↦ ¬ ∃ y ∈ T, WalkAvoiding D (P.paths i).finish y (both X)
  let H := univ.filter fun i ↦ ¬ (P.paths i).toDirWalk.Avoids (both X)
  have front : F.card ≤ c*X.card + 2*(both X).card := by
    refine (Access.forward (D := D) (both X) T
      (a := fun i ↦ (Q.paths (d i)).start) (b := fun i ↦ (P.paths i).start)
      ((start_inj Q).comp d.injective) (top _)).trans ?_
    exact Nat.add_le_add_right ((endpoint_bound Q T d _ (fun i ↦
      List.head_mem (Q.paths (d i)).nonempty)).trans budget) _
  have back : B.card ≤ c*X.card + 2*(both X).card := by
    have inj : Function.Injective (fun i ↦ (P.paths i).finish) := by
      intro i j eq
      by_contra ne
      have mem : (P.paths i).finish ∈ (P.paths j).verts := by
        rw [show (P.paths i).finish = (P.paths j).finish from eq]
        exact List.getLast_mem _
      exact P.disjoint ne (List.getLast_mem _) mem
    refine (Access.backward (D := D) (both X) T (b := fun i ↦ (Q.paths (e i)).finish)
      inj (bot _)).trans ?_
    exact Nat.add_le_add_right ((endpoint_bound Q T e _ (fun i ↦
      List.getLast_mem (Q.paths (e i)).nonempty)).trans budget) _
  have hit : H.card ≤ (both X).card := Access.hits P _
  have cover : (univ.filter (fun i ↦ ∃ x ∈ (P.paths i).verts, x ∉ T)) ⊆ F ∪ B ∪ H := by
    intro i hi
    obtain ⟨_, v, hv, out⟩ := mem_filter.mp hi
    by_contra missing
    simp only [F, B, H, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at missing
    exact out (Access.throughHub sub center (P.paths i) missing.1.1 missing.1.2 missing.2 v hv)
  have size : (both X).card = X.card*2 := by simp [both]
  refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
  have := card_union_le F B
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

open Tracks

theorem HubAnchored.shrink (h : HubAnchored f R b c Q) (P : Linkage G m) (e : Fin m ↪ Fin r)
    (sub : ∀ i, (P.paths i).verts ⊆ (Q.paths (e i)).verts) : HubAnchored f R b c P := by
  intro X size T center
  refine le_trans ?_ (h X size T center)
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro i hi
  obtain ⟨x,mx,bad⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,x,sub i mx,bad⟩

theorem HubAnchored.pick (h : HubAnchored f R b c Q) (e : Fin m ↪ Fin r) :
    HubAnchored f R b c (Tracks.pick Q e) := h.shrink _ e (fun _ _ hx ↦ hx)

theorem HubAnchored.cut {A : Set (State V)} (h : HubAnchored f R b c Q)
    (cut : OnSide Q A P) : HubAnchored f R b c P := by
  obtain ⟨e,mem,_⟩ := cut
  exact h.shrink _ e fun i x hx ↦ ((mem i x).mp hx).1

theorem HubSparseSheet.inside_arms (h : HubSparseSheet f R b c z K) (region : D ≤ inside f R)
    {A : Set (State V)} (sheet : ∀ x ∈ A, mate x ∉ A) (hp : P.arcGraph ≤ spanIn D A)
    (hq : Q.arcGraph ≤ spanIn D A) (pos : 1 ≤ m) (anc : HubAnchored f R b c Q)
    (min : RelMinimal P Q.arcGraph) : ¬ CommonContacts P Q z (K*m) := by
  have sub : spanIn D A ≤ inside f R := fun _ _ h ↦ region h.1
  have one : OneSheet (spanIn D A) := ⟨A,sheet,fun _ _ e ↦ e.2⟩
  exact h _ sub one (regard P hp) (regard Q hq) pos anc min

theorem hubSideCount (sparse : HubSparseSheet f R b c z K) (hz : 0 < z)
    (region : D ≤ inside f R) (anc : HubAnchored f R b c Q) (sub : Q.arcGraph ≤ H)
    (clean : Tracks.Clean Q u) (timed : Timed H u P) (min : RelMinimal P Q.arcGraph) (d : Bool) :
    (sideHits P Q z (side u d)).card ≤ 2^m * (K*m) := by
  obtain ⟨sheet,k,C,_,cut,small⟩ := sideMinimal P timed min d
  obtain ⟨l,E,cut',same⟩ := Tracks.cut_clean clean timed sub d
  rw [← same] at small
  by_contra! large
  obtain ⟨pos,contacts⟩ := commonSide (K := K) cut cut' hz large
  exact sparse.inside_arms region sheet (Tracks.clipped cut) (Tracks.clipped cut') pos
    (anc.cut cut') small contacts

theorem countHubHeavy [Fintype V] (sparse : HubSparseSheet f R b c z K) (hz : 0 < z)
    (region : D ≤ inside f R) (anc : HubAnchored f R b c Q)
    (timed : Timed Q.arcGraph u P) (min : RelMinimal P (selectQuiet Q u).arcGraph) :
    (heavy P Q (2*z)).card ≤ allowance K m := by
  let E := (quiet Q u).orderEmbOfFin rfl
  let F := selectQuiet Q u
  let A (d) := sideHits P F z (side u d)
  have bound (d) : (A d).card ≤ 2^m * (K*m) :=
    hubSideCount sparse hz region (anc.pick E.toEmbedding) (pick_arcs Q _)
      (clean_quiet Q u) timed min d
  have sub : heavy P Q (2*z) ⊆ exceptional P Q u ∪ (A true ∪ A false).image E := by
    intro j hj
    by_cases bad : j ∈ exceptional P Q u
    · exact mem_union_left _ bad
    have good : j ∈ quiet Q u := by
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,?_⟩
      intro yes
      obtain ⟨x,mx,lo,hi,lt⟩ := (mem_filter.mp yes).2
      exact bad (mem_filter.mpr ⟨mem_univ _,x,mx,lo,hi,Or.inl lt⟩)
    obtain ⟨i,rfl⟩ : j ∈ Set.range E := by unfold E; rw [range_orderEmbOfFin]; exact good
    have hit : i ∈ heavy P F (2*z) := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    have clear : i ∉ exceptional P F u := fun h ↦ bad
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
    exact mem_union_right _ (mem_image.mpr ⟨i,either_side hit clear,rfl⟩)
  have cost : (exceptional P Q u).card ≤ 3*m := timeExceptions timed
  have both := (card_union_le _ _).trans (add_le_add (bound true) (bound false))
  rw [allowance,two_mul (2^m * (K*m))]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add cost (card_image_le.trans both)))

theorem hubContact :
    ∀ z K, 0 < z → ∃ B, ∀ {V I : Type} [Fintype V]
      (f : I → Dart V) (R : Finset V) (b c : ℕ),
      HubSparseSheet f R b c z K → HubLight f R b c (2*z) B := by
  intro z K hz
  refine ⟨fun n ↦ allowance K (2*n), ?_⟩
  intro V I inst f R b c sparse D region disp r Q mirror anc S n sheet req
  obtain ⟨T,sub,lo,hi,u,choose⟩ :=
    timeChoice f D Q.arcGraph disp mirror (underlying Q) S n sheet req
  obtain ⟨P,start,finish,timed,min⟩ :=
    choose (selectQuiet Q u).arcGraph (pick_arcs Q _)
  let e := Fin.castLEEmb lo
  have limit := (countHubHeavy sparse hz region anc timed min).trans (allowance_mono K hi)
  obtain ⟨hs,ht⟩ := pick_ends P e
  exact ⟨pick P e, hs.trans (start.subset.trans sub),
    ht.trans (finish.subset.trans (image_mono _ sub)),
    (card_le_card (pick_heavy P Q (2*z) e)).trans limit⟩

theorem hubSheet :
    ∀ s, 2 ≤ s → ∃ z K, 0 < z ∧ 0 < K ∧ ∀ {V I : Type} [Fintype V]
      (f : I → Dart V) (R : Finset V) (b c : ℕ),
      ¬ HubBoard f R b (2*c + 10) s → HubSparseSheet f R b c z K := by
  intro s hs
  obtain ⟨z,K,hz,hK,make⟩ := fenceContacts s hs
  refine ⟨z,K,hz,hK,?_⟩
  intro V I inst f R b c missing D sub sheet m r P Q pos anc min contacts
  obtain ⟨F,e,d,top,bot⟩ := make P Q pos min contacts
  exact missing ⟨D,sub,sheet,F,transferHub sub F.cols Q anc e d top bot⟩

theorem hubLight :
    ∀ s, 2 ≤ s → ∃ z B, 0 < z ∧ ∀ {V I : Type} [Fintype V]
      (f : I → Dart V) (R : Finset V) (b c : ℕ),
      ¬ HubBoard f R b (2*c + 10) s → HubLight f R b c z B := by
  intro s hs
  obtain ⟨z,K,hz,_,sheet⟩ := hubSheet s hs
  obtain ⟨B,light⟩ := hubContact z K hz
  exact ⟨2*z,B,by omega,fun f R b c bad ↦ light f R b c (sheet f R b c bad)⟩

namespace Readings
variable {Q : Linkage D m} {e : (Fin r × Bool) ≃ Fin m}

theorem hubAnchored (safe : HubSafePaths f R b c L)
    (eq : ∀ i d, (Q.paths (e (i, d))).verts = readPath (L i) d) :
    HubAnchored f R b (2*c) Q := by
  intro X small T center
  let bad := univ.filter fun i ↦ ∃ x ∈ L i, x ∉ T
  have bound : bad.card ≤ c * X.card := safe X small T center
  have size : ((bad ×ˢ (univ : Finset Bool)).image e).card ≤ 2*c * X.card := by
    apply card_image_le.trans
    rw [card_product, card_univ, Fintype.card_bool, Nat.mul_comm bad.card, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ bound
  apply le_trans _ size
  apply card_le_card
  intro i hi
  obtain ⟨⟨j, d⟩, rfl⟩ := e.surjective i
  obtain ⟨_, x, hx, outside⟩ := mem_filter.mp hi
  rw [eq] at hx
  refine mem_image.mpr ⟨(j, d), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
    mem_univ _⟩, rfl⟩
  cases d with
  | false => exact ⟨x, hx, outside⟩
  | true =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨y, List.mem_reverse.mp hy, fun hit ↦ outside (center.stable y hit)⟩

end Readings

theorem hubReadings :
    ∀ {V I : Type} (f : I → Dart V) (R : Finset V) (b c z : ℕ) (B : ℕ → ℕ),
      HubLight f R b (2*c) z B → HubPhysicalLight f R b c (2*z) B := by
  intro V I f R b c z B light D sub display r L paths safe S n sheet joins
  obtain ⟨m, Q, e, eq⟩ := Readings.linkage display paths
  obtain ⟨P, left, right, bound⟩ := light D sub display Q (Readings.symmetric display eq)
    (Readings.hubAnchored safe eq) S n sheet joins
  exact ⟨P, left, right, (Readings.count P z eq).trans bound⟩

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Selecting one pair from each hub-linked terminal set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Module Cap DirectedPaths LinkageWall FenceClosure
open scoped Classical

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S T : Finset (State V)} {R X : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
  {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
  {d t : ℕ} {A : Finset V}

variable {v : State V}
open private reverse_inside from GroupOptimization.DeltaModularIP.Shared.Flow.TimeChoice
open private count_hits from GroupOptimization.DeltaModularIP.Shared.Flow.TimeChoice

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

theorem hubRequest :
    ∀ {V I : Type} (f : I → Dart V) (R : Finset V) (b c : ℕ)
      (D : Digraph (State V)), D ≤ inside f R → ∀ S, HubEntry f R b c S →
      ∀ (n : ℕ) (L : Fin n → List (State V)), (∀ i, RegularPath D S (L i)) →
        Pairwise (fun i j ↦ Disjoint (used (L i)) (used (L j))) →
        HubSafePaths f R b (2*c+1) L := by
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

theorem simultaneousHub :
    ∀ (p z : ℕ) (B : ℕ → ℕ) (r : ℕ), ∃ n : ℕ, 0 < n ∧
      ∀ {V I : Type} [Fintype V] (f : I → Dart V) (R : Finset V) (b c : ℕ),
        (lift (Set.range f)).Pack univ p → HubPhysicalLight f R b (2*c+1) z B →
          HubOffers f R b c r n := by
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

open private Trim.joins from GroupOptimization.DeltaModularIP.Shared.Flow.PureOrder

theorem trimHubRequest :
    ∀ {I V : Type} (f : I → Dart V) (R : Finset V) (b n : ℕ)
      (W H : Finset (State V)), Sheet W → H ⊆ W →
      ∀ P : Linkage (inside f R) n, P.starts ⊆ H → P.ends ⊆ H.image mate →
      HubAnchored f R b 4 P →
      (∀ i, ∀ x ∈ (P.paths i).verts, x ∈ W → x ∈ H) →
      (∀ i, ∀ x ∈ (P.paths i).verts, mate x ∈ W → mate x ∈ H) →
        ∃ T ⊆ H, HubEntry f R b 8 T ∧ Joins (exterior (inside f R) W) T (T.image mate) n := by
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

end GroupOptimization.DeltaModularIP.Shared.Flow

end
