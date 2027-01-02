import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.TreeWithTUBranchesHelpers
import GroupOptimization.DeltaModularIP.TreesSigningAndSignedLifts

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

section Comparison

open Shared

variable {b l n r : ℕ} (T : Assembly.Rooted b l)

open GroupSFM GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Program

theorem treeWithTUBranches_aux_shore (S : SignedSumTree n b l)
    (j : Fin l) (s : Bool) :
    (treeWithTUBranches_aux_tree S).side (endpoint S.tree j s) (endpoint S.tree j (!s)) =
      S.shore j s := by
  ext x
  change ((treeWithTUBranches_aux_graph S.tree).deleteEdges
    {s(endpoint S.tree j s,endpoint S.tree j (!s))}).Reachable (endpoint S.tree j s)
      (S.real x).1 ↔ _
  cases s
  · simp only [endpoint,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
    rw [treeWithTUBranches_aux_cut]
    simp [S.tree.outside,SumTree.shore,SumTree.subtree]
  simp only [endpoint,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
  rw [Sym2.eq_swap,treeWithTUBranches_aux_cut]
  simp [S.tree.inside,SumTree.shore,SumTree.subtree]

theorem treeWithTUBranches_aux_row (A : Matrix (Fin r) (Fin n) ℤ) :
    row₂ A = dual (binaryCycles A) := by
  have h : binaryCycles A = Binary.dual (row₂ A) :=
    Submodule.ext fun y ↦ (BinaryCode.mem_dual_space (A.map (Int.castRingHom (ZMod 2))) y).symm
  rw [dual_eq,h,Binary.dual_dual]

section SideSpaces

variable (S : SignedSumTree n b l) (j : Fin l) (s : Bool)

/-- Keep just the real coordinates of the chosen shore and the exposed copy. -/
def treeWithTUBranches_aux_kernel :
    BinarySpace (↥(S.shore j s) ⊕ Fin (S.size j)) where
  carrier := {w | ∃ x, S.SideCycle j s x (w ∘ Sum.inr) ∧
    ∀ e : S.shore j s, x e = w (.inl e)}
  zero_mem' := ⟨0, ⟨0, ⟨fun _ _ ↦ Submodule.zero_mem _, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
    rfl⟩, fun _ ↦ rfl⟩
  add_mem' := by
    rintro a b ⟨x, ⟨y, hy, ey⟩, ex⟩ ⟨x', ⟨z, hz, ez⟩, ex'⟩
    refine ⟨x+x', ⟨y+z, ⟨fun u hu ↦ (S.cycles u).add_mem (hy.1 u hu) (hz.1 u hu),
      fun e he ↦ congrArg₂ (· + ·) (hy.2.1 e he) (hz.2.1 e he), ?_⟩, congrArg₂ (· + ·) ey ez⟩,
      fun e ↦ congrArg₂ (· + ·) (ex e) (ex' e)⟩
    exact fun k hp hc ↦ congrArg₂ (· + ·) (hy.2.2 k hp hc) (hz.2.2 k hp hc)
  smul_mem' := by
    rintro c a ⟨x, ⟨y, hy, ey⟩, ex⟩
    exact ⟨c • x, ⟨c • y, ⟨fun u hu ↦ (S.cycles u).smul_mem c (hy.1 u hu),
      fun e he ↦ congrArg (c • ·) (hy.2.1 e he),
      fun k hp hc ↦ congrArg (c • ·) (hy.2.2 k hp hc)⟩, congrArg (c • ·) ey⟩,
      fun e ↦ congrArg (c • ·) (ex e)⟩

theorem treeWithTUBranches_aux_mem (x : Fin n → ZMod 2) (d : Fin (S.size j) → ZMod 2) :
    Sum.elim (fun e : S.shore j s ↦ x e) d ∈ treeWithTUBranches_aux_kernel S j s ↔
      S.SideCycle j s x d := by
  constructor
  · rintro ⟨_, ⟨y, ⟨good, real, ag⟩, eq⟩, same⟩
    exact ⟨y, ⟨good, fun e he ↦ (real e he).trans (same ⟨e,he⟩), ag⟩, eq⟩
  exact fun h ↦ ⟨x, h, fun _ ↦ rfl⟩

private theorem treeWithTUBranches_aux_line :
    S.separatorLine j = dual (ApproxApp.allowed (Fin (S.size j))) := by
  suffices h : Binary.dual (S.separatorLine j) = ApproxApp.allowed (Fin (S.size j)) by
    rw [← h, dual_eq, Binary.dual_dual]
  ext w
  rw [Binary.mem_dual, SumTree.separatorLine, ApproxApp.allowed, Fintype.card_fin]
  split
  · rw [LinearMap.mem_ker, LinearMap.sum_apply]
    change _ ↔ ∑ i, w i = 0
    constructor
    · intro h
      simpa [dotProduct] using h 1 (Submodule.mem_span_singleton_self _)
    intro h v hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp [dotProduct, ← Finset.mul_sum, h]
  simp

private theorem treeWithTUBranches_aux_sep : ApproxApp.Separator (Fin (S.size j)) := by
  simpa only [ApproxApp.Separator, Fintype.card_fin] using S.arity j

private theorem treeWithTUBranches_aux_sideRows :
    S.sideRows j s = dual (treeWithTUBranches_aux_kernel S j s) := by
  unfold SumTree.sideRows
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,d,h,rfl⟩
    exact (treeWithTUBranches_aux_mem S j s x d).mpr h
  rintro w ⟨x,hx,h⟩
  refine Submodule.subset_span ⟨x,w ∘ Sum.inr,hx,?_⟩
  funext a
  cases a with
  | inl i => exact (h i).symm
  | inr => rfl

private theorem treeWithTUBranches_aux_side {A : Matrix (Fin r) (Fin n) ℤ} (hs : S.Valid A) :
    ApproxApp.SideProperties (dual (treeWithTUBranches_aux_kernel S j s)) := by
  rw [← treeWithTUBranches_aux_sideRows]
  exact sidePropertiesOfSumTree S.toSumTree _ hs.2.1 hs.1.1 j s

open private joiningRowSpaces_aux_mem from GroupOptimization.DeltaModularIP.TreesSigningAndSignedLifts

private theorem treeWithTUBranches_aux_join {A : Matrix (Fin r) (Fin n) ℤ} (hs : S.Valid A)
    (x : Fin n → ZMod 2) :
    x ∈ row₂ A ↔ ∃ d, (Sum.elim (fun e : S.shore j true ↦ x e) d ∈
        dual (treeWithTUBranches_aux_kernel S j true)) ∧
      Sum.elim (fun e : S.shore j false ↦ x e) d ∈
        dual (treeWithTUBranches_aux_kernel S j false) := by
  let e : ↥(S.shore j true) ⊕ ↥(S.shore j false) ≃ Fin n := Equiv.Set.sumCompl (S.shore j true)
  have read_mem (U : BinarySpace (Fin n)) (z : Fin n → ZMod 2) :
      z ∘ e ∈ U.map (read (ZMod 2) e) ↔ z ∈ U := by
    constructor
    · rintro ⟨y,hy,eq⟩
      exact Replication.read_injective e.surjective eq ▸ hy
    exact fun h ↦ ⟨_,h,rfl⟩
  have eq := (joiningRowSpacesOfSumTree S.toSumTree _ hs.2.1 hs.1.1 j).1
  rw [treeWithTUBranches_aux_sideRows,treeWithTUBranches_aux_sideRows] at eq
  have joined : (dual (binaryCycles A)).map (read (ZMod 2) e) =
      ApproxApp.join (dual (treeWithTUBranches_aux_kernel S j true)) (dual (treeWithTUBranches_aux_kernel S j false)) := eq
  rw [treeWithTUBranches_aux_row, ← read_mem _ x, joined, joiningRowSpaces_aux_mem]
  rfl

end SideSpaces

section Incident

variable {k : ℕ} {S : SignedSumTree n b l} {c : Fin b}

variable (F : treeWithTUBranches_aux_fan S c k)

def treeWithTUBranches_aux_ports (F : treeWithTUBranches_aux_fan S c k) : Ports n k :=
  ⟨{e | (S.real e).1 = c}, fun i ↦ S.shore (F.j i) (F.s i), fun i ↦ S.size (F.j i)⟩

theorem treeWithTUBranches_aux_parts (i : Fin k) :
    (treeWithTUBranches_aux_ports F).X i =
      (treeWithTUBranches_aux_tree S).side (F.u i).val c := by
  have h := treeWithTUBranches_aux_shore S (F.j i) (F.s i)
  rw [F.far,F.near] at h
  exact h.symm

private theorem treeWithTUBranches_aux_across (S : SignedSumTree n b l) (j : Fin l) (s t : Bool) :
    endpoint S.tree j t ∈ S.subtree j s ↔ t = s := by
  cases s <;> cases t <;> simp [SumTree.subtree,endpoint,S.tree.inside,S.tree.outside]

private theorem treeWithTUBranches_aux_cross (S : SignedSumTree n b l) (j : Fin l) (s : Bool)
    {a : Fin l} (ne : j ≠ a) (t w : Bool) :
    endpoint S.tree a t ∈ S.subtree j s ↔ endpoint S.tree a w ∈ S.subtree j s := by
  cases t <;> cases w <;> cases s <;> simp [SumTree.subtree,endpoint,S.tree.cut j a ne]

private theorem treeWithTUBranches_aux_off (i : Fin k) :
    c ∉ S.subtree (F.j i) (F.s i) := by
  have h := treeWithTUBranches_aux_across S (F.j i) (F.s i) (!(F.s i))
  rw [F.near] at h
  simp [h]

private theorem treeWithTUBranches_aux_incident (j : Fin l) (s : Bool)
    (h : endpoint S.tree j s = c) : ∃ i, F.j i = j ∧ F.s i = !s := by
  have adj : (treeWithTUBranches_aux_tree S).graph.Adj c (endpoint S.tree j (!s)) := by
    cases s
    · exact ⟨j,.inl ⟨h,rfl⟩⟩
    exact ⟨j,.inr ⟨h,rfl⟩⟩
  obtain ⟨i,eq⟩ := F.u.surjective ⟨_,adj⟩
  have far : endpoint S.tree (F.j i) (F.s i) = endpoint S.tree j (!s) :=
    (F.far i).trans (congrArg Subtype.val eq)
  have same : F.j i = j := by
    by_contra hn
    have hx := treeWithTUBranches_aux_cross S (F.j i) (F.s i) hn s (!s)
    rw [h, ← far, treeWithTUBranches_aux_across] at hx
    exact treeWithTUBranches_aux_off F i (hx.mpr rfl)
  refine ⟨i,same,?_⟩
  have m := (treeWithTUBranches_aux_across S (F.j i) (F.s i) (F.s i)).mpr rfl
  rw [far,same,treeWithTUBranches_aux_across] at m
  exact m.symm

private theorem treeWithTUBranches_aux_inj : Function.Injective F.j := by
  intro i a h
  have eq : F.s i = F.s a := by
    have q := treeWithTUBranches_aux_off F i
    have z := F.near a
    rw [← h] at z
    have g := treeWithTUBranches_aux_across S (F.j i) (F.s i) (!(F.s a))
    rw [z] at g
    rw [g] at q
    revert q
    cases F.s i <;> cases F.s a <;> simp
  apply F.u.injective
  apply Subtype.ext
  rw [← F.far,← F.far,h,eq]

private theorem treeWithTUBranches_aux_unique {i j : Fin k} {w : Fin b}
    (hi : w ∈ S.subtree (F.j i) (F.s i)) (hj : w ∈ S.subtree (F.j j) (F.s j)) : i = j := by
  by_contra hn
  have ne := (treeWithTUBranches_aux_inj F).ne hn
  let P := fun x ↦ ¬ (x ∈ S.subtree (F.j i) (F.s i) ∧ x ∈ S.subtree (F.j j) (F.s j))
  have step (a : Fin l) : P (S.tree.parent a) ↔ P (S.tree.child a) := by
    change P (endpoint S.tree a false) ↔ P (endpoint S.tree a true)
    by_cases h : F.j i = a
    · subst a
      have out (s : Bool) : endpoint S.tree (F.j i) s ∉ S.subtree (F.j j) (F.s j) := by
        rw [treeWithTUBranches_aux_cross S _ _ ne.symm s (!(F.s i)),F.near]
        exact treeWithTUBranches_aux_off F j
      exact iff_of_true (fun e ↦ out _ e.2) (fun e ↦ out _ e.2)
    by_cases g : F.j j = a
    · subst a
      have out (s : Bool) : endpoint S.tree (F.j j) s ∉ S.subtree (F.j i) (F.s i) := by
        rw [treeWithTUBranches_aux_cross S _ _ ne s (!(F.s j)),F.near]
        exact treeWithTUBranches_aux_off F i
      exact iff_of_true (fun e ↦ out _ e.1) (fun e ↦ out _ e.1)
    unfold P
    rw [treeWithTUBranches_aux_cross S _ _ h false true,
      treeWithTUBranches_aux_cross S _ _ g false true]
  exact treeWithTUBranches_aux_propagate S.tree P step (x := c)
    (fun h ↦ treeWithTUBranches_aux_off F i h.1) w ⟨hi,hj⟩

private theorem treeWithTUBranches_aux_cover (w : Fin b) :
    w = c ∨ ∃ i, w ∈ S.subtree (F.j i) (F.s i) := by
  let P := fun v ↦ v = c ∨ ∃ i, v ∈ S.subtree (F.j i) (F.s i)
  have push (a : Fin l) (t : Bool) : P (endpoint S.tree a t) → P (endpoint S.tree a (!t)) := by
    rintro (h | ⟨i,h⟩)
    · obtain ⟨i,hi,eq⟩ := treeWithTUBranches_aux_incident F a t h
      exact .inr ⟨i,by rw [hi,eq,treeWithTUBranches_aux_across]⟩
    by_cases e : F.j i = a
    · subst a
      rw [treeWithTUBranches_aux_across] at h
      exact .inl (h.symm ▸ F.near i)
    exact .inr ⟨i,(treeWithTUBranches_aux_cross S _ _ e _ _).mp h⟩
  exact treeWithTUBranches_aux_propagate S.tree P (fun a ↦ ⟨push a false,push a true⟩)
    (x := c) (.inl rfl) w

theorem treeWithTUBranches_aux_partition : (treeWithTUBranches_aux_ports F).Partition := by
  constructor
  · exact fun _ _ ne ↦ Set.disjoint_left.mpr fun _ h g ↦ ne (treeWithTUBranches_aux_unique F h g)
  ext e
  change (S.real e).1 = c ↔ ¬ e ∈ ⋃ i, S.shore (F.j i) (F.s i)
  rw [Set.mem_iUnion]
  constructor
  · rintro h ⟨i,hi⟩
    change (S.real e).1 ∈ S.subtree (F.j i) (F.s i) at hi
    rw [h] at hi
    exact treeWithTUBranches_aux_off F i hi
  exact fun h ↦ (treeWithTUBranches_aux_cover F _).resolve_right h

def treeWithTUBranches_aux_col : (treeWithTUBranches_aux_ports F).Center → Fin (S.cols c)
  | .inl e => Fin.cast (congrArg S.cols (show (S.real e.val).1 = c from e.property))
      (S.real e.val).2
  | .inr ⟨i,a⟩ => Fin.cast (congrArg S.cols (F.near i)) (S.copy (F.j i) (!(F.s i)) a)

private theorem treeWithTUBranches_aux_cast {u v : Fin b} (h : u = v) (a : Fin (S.cols u)) :
    (⟨v, Fin.cast (congrArg S.cols h) a⟩ : Σ w, Fin (S.cols w)) = ⟨u,a⟩ := by
  subst v
  rfl

private theorem treeWithTUBranches_aux_real (e : (treeWithTUBranches_aux_ports F).E₀) :
    (⟨c,treeWithTUBranches_aux_col F (.inl e)⟩ : Σ w, Fin (S.cols w)) = S.real e :=
  treeWithTUBranches_aux_cast (S := S) e.property _

private theorem treeWithTUBranches_aux_port (i) (a : Fin (S.size (F.j i))) :
    (⟨c,treeWithTUBranches_aux_col F (.inr ⟨i,a⟩)⟩ : Σ w, Fin (S.cols w)) =
      ⟨endpoint S.tree (F.j i) (!(F.s i)), S.copy (F.j i) (!(F.s i)) a⟩ :=
  treeWithTUBranches_aux_cast (S := S) (F.near i) _

theorem treeWithTUBranches_aux_bijective : Function.Bijective (treeWithTUBranches_aux_col F) := by
  let D := treeWithTUBranches_aux_ports F
  let tag : D.Center → Fin n ⊕ (Σ j, Bool × Fin (S.size j)) :=
    Sum.elim (fun e ↦ .inl e.val) (fun p ↦ .inr ⟨F.j p.1, !(F.s p.1), p.2⟩)
  let place : Fin n ⊕ (Σ j, Bool × Fin (S.size j)) → Σ w, Fin (S.cols w) :=
    Sum.elim S.real (fun z ↦ ⟨endpoint S.tree z.1 z.2.1, S.copy z.1 z.2.1 z.2.2⟩)
  have loc (e) : place (tag e) = ⟨c,treeWithTUBranches_aux_col F e⟩ := by
    rcases e with e|⟨i,a⟩
    · exact (treeWithTUBranches_aux_real F e).symm
    exact (treeWithTUBranches_aux_port F i a).symm
  constructor
  · intro e e' h
    have ht : tag e = tag e' := S.placement.1 (show place (tag e) = place (tag e') by
      rw [loc,loc,h])
    rcases e with e|⟨i,a⟩ <;> rcases e' with e'|⟨i',a'⟩
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj ht))
    · cases ht
    · cases ht
    have eq : F.j i = F.j i' := congrArg Sigma.fst (Sum.inr.inj ht)
    obtain rfl := treeWithTUBranches_aux_inj F eq
    have same : a = a' := congrArg Prod.snd (eq_of_heq (Sigma.mk.inj (Sum.inr.inj ht)).2)
    subst a'
    rfl
  intro a
  obtain ⟨e,he⟩ := S.placement.2 ⟨c,a⟩
  have get : ∃ v, tag v = e := by
    rcases e with e|⟨j,s,i⟩
    · exact ⟨.inl ⟨e,congrArg Sigma.fst he⟩,rfl⟩
    obtain ⟨v,hv,eq⟩ := treeWithTUBranches_aux_incident F j s (congrArg Sigma.fst he)
    subst j
    exact ⟨.inr ⟨v,i⟩, by simp [tag,eq]⟩
  obtain ⟨v,rfl⟩ := get
  have hv : (⟨c,treeWithTUBranches_aux_col F v⟩ : Σ w, Fin (S.cols w)) = ⟨c,a⟩ :=
    (loc v).symm.trans he
  exact ⟨v, eq_of_heq (Sigma.mk.inj hv).2⟩

def treeWithTUBranches_aux_center : BinarySpace (treeWithTUBranches_aux_ports F).Center :=
  (S.cycles c).map (read _ (treeWithTUBranches_aux_col F))

def treeWithTUBranches_aux_branch (i : Fin k) :
    BinarySpace ((treeWithTUBranches_aux_ports F).Side i) :=
  treeWithTUBranches_aux_kernel S (F.j i) (F.s i)

private theorem treeWithTUBranches_aux_readReal (y : ∀ v, Fin (S.cols v) → ZMod 2)
    (e : (treeWithTUBranches_aux_ports F).E₀) :
    y c (treeWithTUBranches_aux_col F (.inl e)) = y (S.real e).1 (S.real e).2 :=
  congrArg (fun z : Σ w, Fin (S.cols w) ↦ y z.1 z.2) (treeWithTUBranches_aux_real F e)

theorem treeWithTUBranches_aux_readPort (y : ∀ v, Fin (S.cols v) → ZMod 2)
    (i : Fin k) (a : Fin (S.size (F.j i))) :
    y c (treeWithTUBranches_aux_col F (.inr ⟨i,a⟩)) = S.trace y (F.j i) (!(F.s i)) a :=
  congrArg (fun z : Σ w, Fin (S.cols w) ↦ y z.1 z.2) (treeWithTUBranches_aux_port F i a)

/-- On cycle words each branch is independent once its exposed copy is fixed. -/
theorem treeWithTUBranches_aux_kernels {A : Matrix (Fin r) (Fin n) ℤ} (hs : S.Valid A) :
    (treeWithTUBranches_aux_ports F).Join (binaryCycles A)
      (treeWithTUBranches_aux_center F) (treeWithTUBranches_aux_branch F) := by
  let D := treeWithTUBranches_aux_ports F
  intro x
  rw [hs.2.1]
  constructor
  · rintro ⟨y,good,real,ag⟩
    let z := read (ZMod 2) (treeWithTUBranches_aux_col F) (y c)
    let w : ∀ i, D.Side i → ZMod 2 := fun i ↦
      Sum.elim (fun e ↦ x e.val) (S.trace y (F.j i) (F.s i))
    refine ⟨z,w,⟨⟨_,good c trivial,rfl⟩,fun i ↦ ⟨?_,?_⟩⟩,?_,fun _ _ ↦ rfl⟩
    · apply (treeWithTUBranches_aux_mem S _ _ x _).mpr
      exact ⟨y,⟨fun v _ ↦ good v trivial,fun e _ ↦ real e trivial,
        fun a _ _ ↦ ag a trivial trivial⟩,rfl⟩
    · intro a
      apply Eq.trans _ (treeWithTUBranches_aux_readPort F y i a).symm
      change S.trace y (F.j i) (F.s i) a = _
      cases F.s i
      · exact congrFun (ag _ trivial trivial) a
      exact congrFun (ag _ trivial trivial).symm a
    exact fun e ↦ (real e trivial).symm.trans (treeWithTUBranches_aux_readReal F y e).symm
  rintro ⟨_,w,⟨⟨z,hz,rfl⟩,hw⟩,hx,hx'⟩
  have get (i : Fin k) : S.SideCycle (F.j i) (F.s i) x (w i ∘ Sum.inr) := by
    apply (treeWithTUBranches_aux_mem S _ _ x _).mp
    have eq : Sum.elim (fun e : S.shore (F.j i) (F.s i) ↦ x e) (w i ∘ Sum.inr) = w i := by
      funext e
      cases e with
      | inl e => exact hx' i e
      | inr => rfl
    exact (congrArg (fun t ↦ t ∈ treeWithTUBranches_aux_branch F i) eq).mpr (hw i).1
  choose y hy he using get
  let z' : ∀ v, Fin (S.cols v) → ZMod 2 := Function.update 0 c z
  have zc : z' c = z := Function.update_self ..
  have pieces (v : Fin b) : ∃ t : Fin (S.cols v) → ZMod 2, (v = c → t = z' v) ∧
      ∀ i, v ∈ S.subtree (F.j i) (F.s i) → t = y i v := by
    rcases treeWithTUBranches_aux_cover F v with rfl|⟨i,hi⟩
    · exact ⟨_,fun _ ↦ rfl,fun j hj ↦ (treeWithTUBranches_aux_off F j hj).elim⟩
    refine ⟨y i v,fun eq ↦ ?_,fun j hj ↦ ?_⟩
    · rw [eq] at hi
      exact (treeWithTUBranches_aux_off F i hi).elim
    rw [treeWithTUBranches_aux_unique F hi hj]
  choose t tc ti using pieces
  have ec : t c = z := (tc c rfl).trans zc
  have cross (i : Fin k) : S.trace t (F.j i) (F.s i) = S.trace t (F.j i) (!(F.s i)) := by
    funext a
    have same : S.trace t (F.j i) (F.s i) = S.trace (y i) (F.j i) (F.s i) := by
      unfold SumTree.trace
      rw [ti _ i ((treeWithTUBranches_aux_across S _ _ _).mpr rfl)]
    rw [same,he,← treeWithTUBranches_aux_readPort F,ec]
    exact (hw i).2 a
  refine ⟨t,fun v _ ↦ ?_,fun e _ ↦ ?_,fun a _ _ ↦ ?_⟩
  · rcases treeWithTUBranches_aux_cover F v with h|⟨i,hi⟩
    · subst v; rw [ec]; exact hz
    rw [ti _ i hi]
    exact (hy i).1 v hi
  · rcases treeWithTUBranches_aux_cover F (S.real e).1 with h|⟨i,hi⟩
    · have h' := treeWithTUBranches_aux_readReal F t ⟨e,h⟩
      rw [ec] at h'
      exact h'.symm.trans (hx ⟨e,h⟩).symm
    rw [ti _ i hi]
    exact (hy i).2.1 e hi
  by_cases inc : ∃ i, F.j i = a
  · obtain ⟨i,rfl⟩ := inc
    have h := cross i
    generalize F.s i = s at h
    cases s
    · exact h
    exact h.symm
  rcases treeWithTUBranches_aux_cover F (S.tree.parent a) with h|⟨i,hi⟩
  · obtain ⟨i,hj,_⟩ := treeWithTUBranches_aux_incident F a false h
    exact (inc ⟨_,hj⟩).elim
  have hc := (treeWithTUBranches_aux_cross S (F.j i) (F.s i) (a := a)
    (fun e ↦ inc ⟨_,e⟩) false true).mp hi
  have eq : ∀ s, S.trace t a s = S.trace (y i) a s := by
    intro s
    unfold SumTree.trace
    rw [ti _ i (by cases s; exact hi; exact hc)]
  rw [eq,eq]
  exact (hy i).2.2 a hi hc

private theorem treeWithTUBranches_aux_dualTrace {A : Matrix (Fin r) (Fin n) ℤ}
    (hs : S.Valid A) (j : Fin l) (s : Bool) :
    Replication.copies (dual (S.cycles (endpoint S.tree j s))) (S.copy j s) =
      Approx.allowed (S.size j) := by
  let K := S.cycles (endpoint S.tree j s)
  let f := S.copy j s
  have inj : Function.Injective f := by
    intro i i' h
    have eq : (Sum.inr ⟨j,s,i⟩ : Fin n ⊕ (Σ a, Bool × Fin (S.size a))) =
        .inr ⟨j,s,i'⟩ := S.placement.1 (congrArg (Sigma.mk (endpoint S.tree j s)) h)
    exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj (Sum.inr.inj eq)).2)
  have h : Binary.dual (Replication.copies (dual K) f) = S.separatorLine j := by
    ext d
    let w : Fin (S.cols (endpoint S.tree j s)) → ZMod 2 := ∑ a, Pi.single (f a) (d a)
    have onCopy (a) : w (f a) = d a := by simp [w,Pi.single_apply,inj.eq_iff]
    have away (i) (hi : i ∉ Set.range f) : w i = 0 := by
      have ne (a) : i ≠ f a := fun eq ↦ hi ⟨a,eq.symm⟩
      simp [w,ne]
    have test (y) : y ⬝ᵥ w = Replication.read (ZMod 2) f y ⬝ᵥ d := by
      simp only [w,dotProduct,Finset.sum_apply,Finset.mul_sum,Replication.read_apply]
      rw [Finset.sum_comm]
      simp [Pi.single_apply]
    rw [(hs.1.1 j s).2]
    constructor
    · intro hd
      refine ⟨w,?_,fun i hi ↦ by_contra fun hn ↦ hi (away _ hn),funext onCopy⟩
      change w ∈ K
      rw [← Binary.dual_dual K]
      exact Binary.mem_dual.mpr fun y hy ↦ (test y).trans (Binary.mem_dual.mp hd _ ⟨y,hy,rfl⟩)
    rintro ⟨v,hv,hv',he⟩
    have eq : w = v := by
      ext i
      by_cases hi : i ∈ Set.range f
      · obtain ⟨a,rfl⟩ := hi
        exact (onCopy a).trans (congrFun he.symm a)
      rw [away _ hi]
      exact Eq.symm (by_contra fun hn ↦ hi (hv' hn))
    apply Binary.mem_dual.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [← test,eq,dotProduct_comm]
    exact Binary.mem_dual.mp hy v hv
  rw [treeWithTUBranches_aux_line S j] at h
  have eq := congrArg Binary.dual h
  simp only [dual_eq,Binary.dual_dual] at eq
  simpa only [K, f, dual_eq, ApproxApp.allowed, Approx.allowed, Fintype.card_fin] using eq

theorem treeWithTUBranches_aux_readings {A : Matrix (Fin r) (Fin n) ℤ} (hs : S.Valid A) :
    (treeWithTUBranches_aux_ports F).Readings (dual (treeWithTUBranches_aux_center F))
      (fun i ↦ dual (treeWithTUBranches_aux_branch F i)) := by
  intro i
  have h := treeWithTUBranches_aux_side S (F.j i) (F.s i) hs
  refine ⟨S.arity _,?_,fun w hw he a ↦ congrFun (h.2 w hw (funext he)) a,?_⟩
  · change ApproxApp.portReadings (dual (treeWithTUBranches_aux_kernel S (F.j i) (F.s i))) = Approx.allowed (S.size (F.j i))
    simpa only [ApproxApp.allowed, Approx.allowed, Fintype.card_fin] using h.1
  let e := Equiv.ofBijective _ (treeWithTUBranches_aux_bijective F)
  change Replication.copies (Binary.dual (Replication.copies (S.cycles c) e))
    ((treeWithTUBranches_aux_ports F).port i) = Approx.allowed (S.size (F.j i))
  rw [PartialDevice.dual_copies_equiv,Replication.copies_comp]
  change Replication.copies (dual (S.cycles c)) (fun a ↦ Fin.cast (congrArg S.cols (F.near i))
      (S.copy (F.j i) (!(F.s i)) a)) = _
  suffices copy : ∀ v (h : endpoint S.tree (F.j i) (!(F.s i)) = v),
      Replication.copies (dual (S.cycles v))
        (fun a ↦ Fin.cast (congrArg S.cols h) (S.copy (F.j i) (!(F.s i)) a)) =
      Approx.allowed (S.size (F.j i)) from copy c (F.near i)
  rintro _ rfl
  exact treeWithTUBranches_aux_dualTrace hs _ _

private theorem treeWithTUBranches_aux_dot {D : Ports n k} (part : D.Partition)
    {x y : Fin n → ZMod 2} {z z' : D.Center → ZMod 2} {w w' : ∀ i, D.Side i → ZMod 2}
    (z₁ : ∀ e : D.E₀, x e = z (.inl e)) (w₁ : ∀ i (e : D.X i), x e = w i (.inl e))
    (e₁ : ∀ i a, w i (.inr a) = z (D.port i a))
    (z₂ : ∀ e : D.E₀, y e = z' (.inl e)) (w₂ : ∀ i (e : D.X i), y e = w' i (.inl e))
    (e₂ : ∀ i a, w' i (.inr a) = z' (D.port i a)) :
    x ⬝ᵥ y = z ⬝ᵥ z' + ∑ i, w i ⬝ᵥ w' i := by
  let f : ↥D.E₀ ⊕ (Σ i, ↥(D.X i)) → Fin n := Sum.elim Subtype.val (fun p ↦ p.2.val)
  have off (i) (a : D.E₀) (b : D.X i) : a.val ≠ b.val := by
    intro eq
    have ha := part.2.le a.property
    rw [eq] at ha
    exact ha (Set.mem_iUnion.mpr ⟨i,b.property⟩)
  have bij : Function.Bijective f := by
    constructor
    · rintro (a|⟨i,a⟩) (b|⟨j,b⟩) eq
      · exact congrArg Sum.inl (Subtype.ext eq)
      · exact (off _ a b eq).elim
      · exact (off _ b a eq.symm).elim
      have same : i = j := by
        by_contra hn
        have he : a.val = b.val := eq
        exact Set.disjoint_left.mp (part.1 hn) a.property (he.symm ▸ b.property)
      subst j
      obtain rfl := Subtype.ext (show a.val = b.val from eq)
      rfl
    intro a
    by_cases h : a ∈ D.E₀
    · exact ⟨.inl ⟨_,h⟩,rfl⟩
    rw [part.2,Set.notMem_compl_iff] at h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact ⟨.inr ⟨i,a,hi⟩,rfl⟩
  have twice (t : ZMod 2) : t + t = 0 := by revert t; decide
  rw [dotProduct, ← Equiv.sum_comp (Equiv.ofBijective f bij)]
  simp only [dotProduct,Fintype.sum_sum_type,Fintype.sum_sigma,Equiv.ofBijective_apply,
    f,Sum.elim_inl,Sum.elim_inr,z₁,z₂,w₁,w₂,e₁,e₂,Ports.port,Finset.sum_add_distrib]
  rw [add_add_add_comm,twice,add_zero]

theorem treeWithTUBranches_aux_rows {A : Matrix (Fin r) (Fin n) ℤ} (hs : S.Valid A) :
    (treeWithTUBranches_aux_ports F).Join (row₂ A) (dual (treeWithTUBranches_aux_center F))
      (fun i ↦ dual (treeWithTUBranches_aux_branch F i)) := by
  let D := treeWithTUBranches_aux_ports F
  let B := treeWithTUBranches_aux_branch F
  have part := treeWithTUBranches_aux_partition F
  intro x
  constructor
  · intro hx
    have get (i) : ∃ d, Sum.elim (fun e : D.X i ↦ x e) d ∈ dual (B i) := by
      obtain ⟨d,ht,hf⟩ := (treeWithTUBranches_aux_join S (F.j i) hs x).mp hx
      refine ⟨d,?_⟩
      change Sum.elim (fun e : S.shore (F.j i) (F.s i) ↦ x e) d ∈
        dual (treeWithTUBranches_aux_kernel S (F.j i) (F.s i))
      cases F.s i
      · exact hf
      exact ht
    choose d hd using get
    let w : ∀ i, D.Side i → ZMod 2 := fun i ↦ Sum.elim (fun e ↦ x e.val) (d i)
    let z : D.Center → ZMod 2 := Sum.elim (fun e ↦ x e.val) (fun p ↦ d p.1 p.2)
    refine ⟨z,w,⟨?_,fun i ↦ ⟨hd i,fun _ ↦ rfl⟩⟩,fun _ ↦ rfl,fun _ _ ↦ rfl⟩
    apply Binary.mem_dual.mpr
    intro z' hz'
    have complete (i) : ∃ t ∈ B i, ∀ a, t (.inr a) = z' (D.port i a) := by
      obtain ⟨y,hy⟩ := ((sidesOfSumTree S.toSumTree _ hs.2.1 hs.1.1
        (F.j i)).2.1 (F.s i)).1 (z' ∘ D.port i)
      exact ⟨_,(treeWithTUBranches_aux_mem S _ _ y _).mpr hy,fun _ ↦ rfl⟩
    choose w' hw' he using complete
    obtain ⟨y,hy,hy'⟩ := absorbingCenterPorts_aux_glue part z' w'
    have cycle := (treeWithTUBranches_aux_kernels F hs y).mpr
      ⟨z',w',⟨hz',fun i ↦ ⟨hw' i,he i⟩⟩,hy,hy'⟩
    rw [treeWithTUBranches_aux_row] at hx
    have zero := Binary.mem_dual.mp hx _ cycle
    rw [treeWithTUBranches_aux_dot (y := x) (z' := z) (w' := w) part hy hy' he (fun _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),Finset.sum_eq_zero
      (fun i _ ↦ Binary.mem_dual.mp (hd i) _ (hw' i)),add_zero] at zero
    exact zero
  rintro ⟨z,w,⟨hz,hw⟩,hx,hx'⟩
  rw [treeWithTUBranches_aux_row]
  apply Binary.mem_dual.mpr
  intro y hy
  obtain ⟨z',w',⟨hz',hw'⟩,hy,hy'⟩ := (treeWithTUBranches_aux_kernels F hs y).mp hy
  rw [treeWithTUBranches_aux_dot part hy hy' (fun i ↦ (hw' i).2) hx hx' (fun i ↦ (hw i).2),
    Binary.mem_dual.mp hz _ hz',zero_add]
  exact Finset.sum_eq_zero fun i _ ↦ Binary.mem_dual.mp (hw i).1 _ (hw' i).1

end Incident

section Recode

variable {p k : ℕ} {X : Type} [Fintype X]

def treeWithTUBranches_aux_zeta (p : ℕ) :
    (Fin p → ZMod 2) →ₗ[ZMod 2] (Fin p → ZMod 2) where
  toFun := Ports.recode
  map_add' u v := by
    by_cases h : p = 3
    · subst p
      funext i
      fin_cases i <;> simp [Ports.recode] <;> abel
    funext i
    simp [Ports.recode,h]
  map_smul' a u := by
    by_cases h : p = 3
    · subst p
      funext i
      fin_cases i <;> simp [Ports.recode,mul_add]
    funext i
    simp [Ports.recode,h]

theorem treeWithTUBranches_aux_image :
    LinearMap.range (treeWithTUBranches_aux_zeta p) = allowed p := by
  by_cases h : p = 3
  · subst p
    ext x
    rw [allowed, ite_eq_left rfl,LinearMap.mem_ker,LinearMap.sum_apply,Fin.sum_univ_three]
    change (∃ y, Ports.recode y = x) ↔ x 0 + x 1 + x 2 = 0
    constructor
    · rintro ⟨y,rfl⟩
      exact (by decide : ∀ a b c : ZMod 2, (a+c)+(b+c)+(a+b) = 0) (y 0) (y 1) (y 2)
    intro hx
    refine ⟨![x 0,x 1,0],?_⟩
    have h₂ := (by decide : ∀ a b c : ZMod 2, a+b+c = 0 → a+b = c) _ _ _ hx
    funext i
    fin_cases i <;> simp [Ports.recode,h₂]
  rw [allowed,ite_eq_right h]
  exact top_unique fun x _ ↦ ⟨x,funext fun i ↦ by
    change Ports.recode x i = _
    simp [Ports.recode,h]⟩

private theorem treeWithTUBranches_aux_null (d : Fin p → ZMod 2) :
    d ∈ dual (allowed p) ↔ Ports.recode d = 0 := by
  rw [dual_eq,Binary.mem_dual,← treeWithTUBranches_aux_image]
  by_cases h : p = 3
  · subst p
    have rule (y : Fin 3 → ZMod 2) :
        treeWithTUBranches_aux_zeta 3 y ⬝ᵥ d = y ⬝ᵥ Ports.recode d := by
      change Ports.recode y ⬝ᵥ d = _
      simp [Ports.recode,dotProduct,Fin.sum_univ_three]
      ring
    constructor
    · intro hd
      exact dotProduct_eq_zero _ fun y ↦ (dotProduct_comm _ _).trans
        ((rule y).symm.trans (hd _ ⟨y,rfl⟩))
    rintro hd _ ⟨y,rfl⟩
    rw [rule,hd,dotProduct_zero]
  have eq (y : Fin p → ZMod 2) : Ports.recode y = y := by ext; simp [Ports.recode,h]
  rw [eq]
  constructor
  · exact fun hd ↦ dotProduct_eq_zero _ fun y ↦
      (dotProduct_comm _ _).trans (hd y ⟨y,eq y⟩)
  rintro rfl _ _
  exact dotProduct_zero _

def treeWithTUBranches_aux_switch (X : Type) (p : ℕ) :
    (X ⊕ Fin p → ZMod 2) →ₗ[ZMod 2] (X ⊕ Fin p → ZMod 2) where
  toFun y := Sum.elim (y ∘ Sum.inl) (Ports.recode (y ∘ Sum.inr))
  map_add' u v := by
    funext i
    cases i with
    | inl => rfl
    | inr a => exact congrFun (map_add (treeWithTUBranches_aux_zeta p)
        (u ∘ Sum.inr) (v ∘ Sum.inr)) a
  map_smul' a u := by
    funext i
    cases i with
    | inl => rfl
    | inr b => exact congrFun (map_smul (treeWithTUBranches_aux_zeta p) a (u ∘ Sum.inr)) b

private theorem treeWithTUBranches_aux_pure (U : BinarySpace (X ⊕ Fin p))
    (h : U.map (read _ Sum.inr) = allowed p) (d : Fin p → ZMod 2) :
    Sum.elim (0 : X → ZMod 2) d ∈ dual U ↔ Ports.recode d = 0 := by
  rw [← treeWithTUBranches_aux_null,← h,dual_eq,dual_eq,Binary.mem_dual,Binary.mem_dual]
  simp [Submodule.mem_map,read,dotProduct,Fintype.sum_sum_type]

private theorem treeWithTUBranches_aux_regular (U : BinarySpace (X ⊕ Fin p))
    (reg : Regular U) (h : U.map (read _ Sum.inr) = allowed p) :
    Regular ((dual U).map (treeWithTUBranches_aux_switch X p)) := by
  have hd : Binary.Regular (dual U) := ((regular_iff U).mp reg).dual
  by_cases hp : p = 3
  · subst p
    have one : Sum.elim (0 : X → ZMod 2) (1 : Fin 3 → ZMod 2) ∈ dual U := by
      rw [treeWithTUBranches_aux_pure U h]
      funext i
      fin_cases i <;> decide
    let f : X ⊕ Fin 3 → X ⊕ Fin 3 := Sum.map id ![1,2,0]
    have eq : (dual U).map (treeWithTUBranches_aux_switch X 3) =
        Replication.copies ((dual U).map (Mark.deltaMap X)) f := by
      unfold Replication.copies
      rw [← Submodule.map_comp]
      congr 1
      apply LinearMap.ext
      intro y
      funext i
      cases i with
      | inl => rfl
      | inr i => fin_cases i <;> rfl
    rw [eq]
    exact Replication.regular _ (Mark.starToTriangle _ hd one)
  have eq : treeWithTUBranches_aux_switch X p = LinearMap.id := by
    apply LinearMap.ext
    intro y
    funext i
    cases i with
    | inl => rfl
    | inr a =>
      change Ports.recode (y ∘ Sum.inr) a = y (.inr a)
      simp [Ports.recode,hp]
  rw [eq,Submodule.map_id]
  exact hd

variable {D : Ports n k} {V : BinarySpace (Fin n)} {U₀ V₀ : BinarySpace D.Center}
  {U : ∀ i, BinarySpace (D.Side i)}

def treeWithTUBranches_aux_switched (D : Ports n k) (U : ∀ i, BinarySpace (D.Side i))
    (i : Fin k) := (dual (U i)).map (treeWithTUBranches_aux_switch (D.X i) (D.p i))

theorem treeWithTUBranches_aux_recoded
    (base : D.Readings U₀ U) (jr : D.Join V U₀ U)
    (jk : D.Join (dual V) (dual U₀) (fun i ↦ dual (U i))) (reg : ∀ i, Regular (U i))
    (left : ∀ i d, ∃ z ∈ dual U₀, z ∘ D.port i = d)
    (right : ∀ i (d : Fin (D.p i) → ZMod 2), ∃ y ∈ dual (U i), y ∘ Sum.inr = d)
    (center : ∀ z, z ∈ V₀ ↔ ∃ y ∈ dual U₀, (∀ e, z (.inl e) = y (.inl e)) ∧
      ∀ i a, z (D.port i a) = Ports.recode (y ∘ D.port i) a) :
    let W := treeWithTUBranches_aux_switched D U
    (∀ i, Regular (W i)) ∧ D.Readings V₀ W ∧ D.Join (dual V) V₀ W ∧
    D.RecodedKernels V V₀ W := by
  let recenter (z : D.Center → ZMod 2) : D.Center → ZMod 2 :=
    Sum.elim (z ∘ Sum.inl) (fun a ↦ Ports.recode (z ∘ D.port a.1) a.2)
  have hchange (z) (hz : z ∈ dual U₀) : recenter z ∈ V₀ :=
    (center _).mpr ⟨z,hz,fun _ ↦ rfl,fun _ _ ↦ rfl⟩
  intro W
  have mem (i) (w : D.Side i → ZMod 2) : w ∈ W i ↔ ∃ y ∈ dual (U i),
      (∀ e, w (.inl e) = y (.inl e)) ∧ ∀ a, w (.inr a) = Ports.recode (y ∘ Sum.inr) a := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,hy,fun _ ↦ rfl,fun _ ↦ rfl⟩
    rintro ⟨y,hy,hg,hf⟩
    exact ⟨y,hy,funext fun e ↦ by cases e with
      | inl a => exact (hg a).symm
      | inr a => exact (hf a).symm⟩
  refine ⟨fun i ↦ treeWithTUBranches_aux_regular (U i) (reg i) (base i).2.1,?_,?_,
    U₀,U,reg,base,jr,jk,center,mem⟩
  · intro i
    refine ⟨(base i).1,?_,?_,?_⟩
    · rw [← treeWithTUBranches_aux_image]
      ext d
      constructor
      · rintro ⟨w,hw,rfl⟩
        obtain ⟨y,_,_,e⟩ := (mem i w).mp hw
        exact ⟨y ∘ Sum.inr,funext fun a ↦ (e a).symm⟩
      rintro ⟨d,rfl⟩
      obtain ⟨y,hy,rfl⟩ := right i d
      exact ⟨_,⟨y,hy,rfl⟩,rfl⟩
    · intro w hw zero a
      obtain ⟨y,hy,hg,hf⟩ := (mem i w).mp hw
      have eq : Sum.elim (0 : D.X i → ZMod 2) (y ∘ Sum.inr) = y := by
        funext e
        cases e with
        | inl e => exact (zero e).symm.trans (hg e)
        | inr => rfl
      rw [hf, (treeWithTUBranches_aux_pure _ (base i).2.1 (y ∘ Sum.inr)).mp (by rw [eq]; exact hy)]
      rfl
    rw [← treeWithTUBranches_aux_image]
    ext d
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨y,_,_,e⟩ := (center z).mp hz
      exact ⟨y ∘ D.port i,funext fun a ↦ (e i a).symm⟩
    rintro ⟨d,rfl⟩
    obtain ⟨y,hy,rfl⟩ := left i d
    exact ⟨_,hchange y hy,rfl⟩
  intro x
  rw [jk]
  constructor
  · rintro ⟨z,w,⟨hz,hw⟩,hx,hx'⟩
    refine ⟨recenter z,fun i ↦ treeWithTUBranches_aux_switch (D.X i) (D.p i) (w i),
      ⟨hchange _ hz,fun i ↦ ⟨⟨_,(hw i).1,rfl⟩,?_⟩⟩,hx,hx'⟩
    have eq : w i ∘ Sum.inr = z ∘ D.port i := funext (hw i).2
    exact fun a ↦ congrFun (congrArg Ports.recode eq) a
  rintro ⟨z,w,⟨hz,hw⟩,hx,hx'⟩
  obtain ⟨z',hz',he,ht⟩ := (center _).mp hz
  choose u hu hg hf using fun i ↦ (mem i _).mp (hw i).1
  let d := fun i ↦ z' ∘ D.port i - u i ∘ Sum.inr
  have pure (i) : Sum.elim (0 : D.X i → ZMod 2) (d i) ∈ dual (U i) := by
    rw [treeWithTUBranches_aux_pure _ (base i).2.1]
    change treeWithTUBranches_aux_zeta _ (z' ∘ D.port i - u i ∘ Sum.inr) = 0
    rw [map_sub,sub_eq_zero]
    exact funext fun a ↦ (ht i a).symm.trans (((hw i).2 a).symm.trans (hf i a))
  refine ⟨z',fun i ↦ u i + Sum.elim (0 : D.X i → ZMod 2) (d i),⟨hz',fun i ↦
    ⟨(dual (U i)).add_mem (hu i) (pure i),?_⟩⟩,fun e ↦ (hx e).trans (he e),?_⟩
  · intro a
    change u i (.inr a) + (z' (D.port i a) - u i (.inr a)) = _
    abel
  intro i e
  exact ((hx' i e).trans (hg i e)).trans (add_zero _).symm

end Recode

section BranchMatrices

open Finset

variable (S : SignedSumTree n b l)

/- Keep one coordinate for every column occurrence, including both copies
of each separator. For a set J of processed edges the row space consists
of independent bag rows with the two readings equal along J. Across a fresh
edge the two sides are still independent. Claim E.B can thus be applied to
two copies of this whole matrix, each exposing one end of that edge.
Selecting the columns on the corresponding sides restores the original
column set and adds precisely the new matching constraint. -/

abbrev treeWithTUBranches_aux_site := Σ u, Fin (S.cols u)

abbrev treeWithTUBranches_aux_words := treeWithTUBranches_aux_site S → ZMod 2

private def treeWithTUBranches_aux_place :
    Fin n ⊕ (Σ j, Bool × Fin (S.size j)) ≃ treeWithTUBranches_aux_site S :=
  Equiv.ofBijective _ S.placement

def treeWithTUBranches_aux_copy (j : Fin l) (s : Bool) (i : Fin (S.size j)) :
    treeWithTUBranches_aux_site S := ⟨endpoint S.tree j s,S.copy j s i⟩

def treeWithTUBranches_aux_at (v : Fin b) :=
  Replication.read (ZMod 2) (fun i : Fin (S.cols v) ↦ (⟨v,i⟩ : treeWithTUBranches_aux_site S))

def treeWithTUBranches_aux_independent : BinarySpace (treeWithTUBranches_aux_site S) :=
  ⨅ v, (dual (S.cycles v)).comap (treeWithTUBranches_aux_at S v)

private def treeWithTUBranches_aux_ties (J : Finset (Fin l)) :
    BinarySpace (treeWithTUBranches_aux_site S) :=
  ⨅ j ∈ J, LinearMap.ker (Replication.read (ZMod 2) (treeWithTUBranches_aux_copy S j false) -
    Replication.read (ZMod 2) (treeWithTUBranches_aux_copy S j true))

def treeWithTUBranches_aux_partial (J : Finset (Fin l)) :=
  treeWithTUBranches_aux_independent S ⊓ treeWithTUBranches_aux_ties S J

private theorem treeWithTUBranches_aux_tied (J : Finset (Fin l)) (x : treeWithTUBranches_aux_words S) :
    x ∈ treeWithTUBranches_aux_ties S J ↔ ∀ j ∈ J,
      x ∘ treeWithTUBranches_aux_copy S j false = x ∘ treeWithTUBranches_aux_copy S j true := by
  simp only [treeWithTUBranches_aux_ties, Submodule.mem_iInf,LinearMap.mem_ker,
    LinearMap.sub_apply,sub_eq_zero]
  rfl

theorem treeWithTUBranches_aux_partialMem (J : Finset (Fin l))
    (x : treeWithTUBranches_aux_words S) :
    x ∈ treeWithTUBranches_aux_partial S J ↔
      (∀ v, treeWithTUBranches_aux_at S v x ∈ dual (S.cycles v)) ∧
      ∀ j ∈ J, x ∘ treeWithTUBranches_aux_copy S j false = x ∘ treeWithTUBranches_aux_copy S j true := by
  simp only [treeWithTUBranches_aux_partial,treeWithTUBranches_aux_independent,Submodule.mem_inf,
    Submodule.mem_iInf,Submodule.mem_comap,treeWithTUBranches_aux_tied]

theorem treeWithTUBranches_aux_local {x : treeWithTUBranches_aux_words S}
    (hx : x ∈ dual (treeWithTUBranches_aux_independent S)) (u : Fin b) :
    treeWithTUBranches_aux_at S u x ∈ S.cycles u := by
  rw [← Binary.dual_dual (S.cycles u)]
  apply Binary.mem_dual.mpr
  intro z hz
  let f := (fun i : Fin (S.cols u) ↦ (⟨u,i⟩ : treeWithTUBranches_aux_site S))
  have inj : Function.Injective f := by intro i j e; simpa [f] using e
  have good : Grid.Faces.scatter f z ∈ treeWithTUBranches_aux_independent S := by
    simp only [treeWithTUBranches_aux_independent,Submodule.mem_iInf,Submodule.mem_comap]
    intro v
    by_cases eq : u = v
    · subst v
      have h : treeWithTUBranches_aux_at S u (Grid.Faces.scatter f z) = z :=
        funext fun i ↦ Grid.Faces.at_image inj z i
      exact h.symm ▸ hz
    have h : treeWithTUBranches_aux_at S v (Grid.Faces.scatter f z) = 0 := by
      funext i
      exact Grid.Faces.off_image (f := f) (j := (⟨v,i⟩ : treeWithTUBranches_aux_site S))
        (fun _ he ↦ eq (congrArg Sigma.fst he)) z
    rw [h]
    exact Submodule.zero_mem _
  have eq := Binary.mem_dual.mp hx _ good
  rw [dotProduct_comm,Grid.Faces.dot] at eq
  exact eq

private theorem treeWithTUBranches_aux_pairing (x y : treeWithTUBranches_aux_words S) :
    x ⬝ᵥ y = (x ∘ S.real) ⬝ᵥ (y ∘ S.real) +
      ∑ j, ∑ s : Bool, (x ∘ treeWithTUBranches_aux_copy S j s) ⬝ᵥ
        (y ∘ treeWithTUBranches_aux_copy S j s) := by
  rw [dotProduct, ← Equiv.sum_comp (treeWithTUBranches_aux_place S), Fintype.sum_sum_type,
    Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem treeWithTUBranches_aux_free {J : Finset (Fin l)}
    {x : treeWithTUBranches_aux_words S} (hx : x ∈ dual (treeWithTUBranches_aux_ties S J)) :
    (∀ e, x (S.real e) = 0) ∧ (∀ j ∉ J, ∀ s a, x (treeWithTUBranches_aux_copy S j s a) = 0) ∧
    ∀ j ∈ J, x ∘ treeWithTUBranches_aux_copy S j false = x ∘ treeWithTUBranches_aux_copy S j true := by
  let f := treeWithTUBranches_aux_place S
  have test (w : (Fin n ⊕ (Σ j, Bool × Fin (S.size j))) → ZMod 2)
      (hw : ∀ j ∈ J, ∀ i, w (.inr ⟨j,false,i⟩) = w (.inr ⟨j,true,i⟩)) : w ⬝ᵥ (x ∘ f) = 0 := by
    have mem : w ∘ f.symm ∈ treeWithTUBranches_aux_ties S J := by
      rw [treeWithTUBranches_aux_tied]
      intro j hj
      funext i
      change w (f.symm (f (.inr ⟨j,false,i⟩))) = w (f.symm (f (.inr ⟨j,true,i⟩)))
      simpa only [Equiv.symm_apply_apply] using hw j hj i
    have e := Binary.mem_dual.mp hx _ mem
    rw [dotProduct,← f.sum_comp] at e
    simpa only [dotProduct, Function.comp_apply, Equiv.symm_apply_apply] using e
  refine ⟨fun e ↦ ?_,fun j hj s a ↦ ?_,fun j _ ↦ funext fun i ↦ ?_⟩
  · have h := test (Pi.single (.inl e) 1) (by intros; simp)
    rw [single_dotProduct,one_mul] at h
    exact h
  · have h := test (Pi.single (.inr ⟨j,s,a⟩) 1) (by
      intro k hk i
      have ne : k ≠ j := fun h ↦ hj (h ▸ hk)
      simp [ne])
    rw [single_dotProduct,one_mul] at h
    exact h
  have h := test (Pi.single (.inr ⟨j,false,i⟩) 1 + Pi.single (.inr ⟨j,true,i⟩) 1) (by
    intro k _ a
    by_cases eq : k = j
    · subst k
      simp [Pi.single_apply]
    simp [eq])
  rw [add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul] at h
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ h

variable (j : Fin l) (s : Bool)

def treeWithTUBranches_aux_keep : ↥(S.shore j s) ⊕ Fin (S.size j) → treeWithTUBranches_aux_site S :=
  Sum.elim (fun e ↦ S.real e.val) (treeWithTUBranches_aux_copy S j s)

private theorem treeWithTUBranches_aux_kept :
    Function.Injective (treeWithTUBranches_aux_keep S j s) := by
  let a : ↥(S.shore j s) ⊕ Fin (S.size j) → Fin n ⊕ (Σ k, Bool × Fin (S.size k)) :=
    Sum.map Subtype.val (fun i ↦ ⟨j,s,i⟩)
  have ha : Function.Injective a := by
    apply Function.Injective.sumMap Subtype.val_injective
    intro i i' eq
    exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj eq).2)
  have eq : treeWithTUBranches_aux_keep S j s = (treeWithTUBranches_aux_place S) ∘ a := by
    funext e; cases e <;> rfl
  rw [eq]
  exact (treeWithTUBranches_aux_place S).injective.comp ha

private theorem treeWithTUBranches_aux_fromOrthogonal :
    dual (Replication.copies (treeWithTUBranches_aux_partial S (univ.erase j))
      (treeWithTUBranches_aux_keep S j s)) ≤ treeWithTUBranches_aux_kernel S j s := by
  let f := treeWithTUBranches_aux_keep S j s
  intro z hz
  have mem : Grid.Faces.scatter f z ∈ Binary.dual (treeWithTUBranches_aux_partial S (univ.erase j)) := by
    apply Binary.mem_dual.mpr
    intro y hy
    rw [Grid.Faces.dot]
    exact (dotProduct_comm z (y ∘ f)).trans (Binary.mem_dual.mp hz _ ⟨y,hy,rfl⟩)
  rw [treeWithTUBranches_aux_partial,Binary.dual_inf] at mem
  obtain ⟨x,hx,w,hw,eq⟩ := Submodule.mem_sup.mp mem
  obtain ⟨real,boundary,ag⟩ := treeWithTUBranches_aux_free S hw
  have readback (e) : x (f e) = z e := by
    have h := congrFun eq (f e)
    have zero : w (f e) = 0 := by
      cases e with
      | inl e => exact real _
      | inr a => exact boundary j (by simp) s a
    rw [Pi.add_apply,zero,add_zero,Grid.Faces.at_image (treeWithTUBranches_aux_kept S j s)] at h
    exact h
  refine ⟨x ∘ S.real, ⟨fun v ↦ treeWithTUBranches_aux_at S v x, ⟨fun v _ ↦
    treeWithTUBranches_aux_local S hx v,fun _ _ ↦ rfl,?_⟩,funext fun a ↦ readback (.inr a)⟩,
    fun e ↦ readback (.inl e)⟩
  intro k hp hc
  have ne : k ≠ j := by
    rintro rfl
    have a := (treeWithTUBranches_aux_across S k s false).mp hp
    have b := (treeWithTUBranches_aux_across S k s true).mp hc
    exact Bool.false_ne_true (a.trans b.symm)
  have other (t : Bool) (i : Fin (S.size k)) :
      x (treeWithTUBranches_aux_copy S k t i) + w (treeWithTUBranches_aux_copy S k t i) = 0 := by
    apply (congrFun eq _).trans
    apply Grid.Faces.off_image
    rintro (e|a) h
    · have hh := (treeWithTUBranches_aux_place S).injective
        (show (treeWithTUBranches_aux_place S) (.inl e.val) =
          (treeWithTUBranches_aux_place S) (.inr ⟨k,t,i⟩) from h)
      cases hh
    have hh := (treeWithTUBranches_aux_place S).injective
      (show (treeWithTUBranches_aux_place S) (.inr ⟨j,s,a⟩) =
        (treeWithTUBranches_aux_place S) (.inr ⟨k,t,i⟩) from h)
    exact ne (congrArg Sigma.fst (Sum.inr.inj hh)).symm
  funext i
  have wa : w (treeWithTUBranches_aux_copy S k false i) = w (treeWithTUBranches_aux_copy S k true i) :=
    congrFun (ag k (mem_erase.mpr ⟨ne,mem_univ _⟩)) i
  exact add_right_cancel <| (other false i).trans ((congrArg (x (treeWithTUBranches_aux_copy S k true i) + ·) wa).trans
    (other true i)).symm

theorem treeWithTUBranches_aux_projection :
    Replication.copies (treeWithTUBranches_aux_partial S (univ.erase j))
      (treeWithTUBranches_aux_keep S j s) = dual (treeWithTUBranches_aux_kernel S j s) := by
  apply le_antisymm _ ((Binary.dual_le_dual_iff _ _).mp (by
    rw [dual_eq,Binary.dual_dual]
    exact treeWithTUBranches_aux_fromOrthogonal S j s))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨bags,ties⟩ := (treeWithTUBranches_aux_partialMem S _ _).mp hx
  apply Binary.mem_dual.mpr
  rintro w ⟨y,⟨z,⟨good,real,ag⟩,trace⟩,phys⟩
  let t : treeWithTUBranches_aux_words S := fun i ↦ if i.1 ∈ S.subtree j s then z i.1 i.2 else 0
  have zero : t ⬝ᵥ x = 0 := by
    rw [dotProduct,Fintype.sum_sigma]
    apply Finset.sum_eq_zero
    intro v _
    by_cases h : v ∈ S.subtree j s
    · simpa only [t,h,ite_true] using (show ∑ a, z v a * x ⟨v,a⟩ = 0 from
        Binary.mem_dual.mp (bags v) _ (good v h))
    simp [t,h]
  have orig : (t ∘ S.real) ⬝ᵥ (x ∘ S.real) =
      ∑ e : S.shore j s, w (.inl e) * x (S.real e) := by
    rw [dotProduct,← Fintype.sum_subtype_add_sum_subtype (· ∈ S.shore j s)]
    have h (e : S.shore j s) : t (S.real e) = w (.inl e) :=
      (ite_eq_left e.property).trans ((real e e.property).trans (phys e))
    have g (e : {e // e ∉ S.shore j s}) : t (S.real e) = 0 := ite_eq_right e.property
    simp only [Function.comp_apply,h,g,zero_mul,sum_const_zero,add_zero]
  have value (k) (a : Bool) :
      t ∘ treeWithTUBranches_aux_copy S k a =
        if endpoint S.tree k a ∈ S.subtree j s then S.trace z k a else 0 := by
    funext i
    split <;> simp [t,treeWithTUBranches_aux_copy,SumTree.trace, *]
  rw [treeWithTUBranches_aux_pairing,orig,Finset.sum_eq_single_of_mem j (mem_univ _)] at zero
  · have eval : ∑ a : Bool, (t ∘ treeWithTUBranches_aux_copy S j a) ⬝ᵥ
        (x ∘ treeWithTUBranches_aux_copy S j a) =
        (w ∘ Sum.inr) ⬝ᵥ (x ∘ treeWithTUBranches_aux_copy S j s) := by
      rw [Finset.sum_eq_single_of_mem s (mem_univ _)]
      · rw [value,ite_eq_left ((treeWithTUBranches_aux_across S j s s).mpr rfl),trace]
      intro a _ ne
      rw [value,ite_eq_right (mt (treeWithTUBranches_aux_across S j s a).mp ne),zero_dotProduct]
    rw [eval] at zero
    rw [dotProduct,Fintype.sum_sum_type]
    exact zero
  intro k _ ne
  have agree : t ∘ treeWithTUBranches_aux_copy S k false = t ∘ treeWithTUBranches_aux_copy S k true := by
    rw [value,value]
    have e := treeWithTUBranches_aux_cross S j s ne.symm false true
    by_cases h : endpoint S.tree k false ∈ S.subtree j s
    · rw [ite_eq_left h,ite_eq_left (e.mp h),ag k h (e.mp h)]
    rw [ite_eq_right h,ite_eq_right (mt e.mpr h)]
  rw [Fintype.sum_bool,agree,ties k (mem_erase.mpr ⟨ne,mem_univ _⟩)]
  exact (by decide : ∀ a : ZMod 2, a+a = 0) _

private def treeWithTUBranches_aux_active (S : SignedSumTree n b l) (A : Finset (Fin b)) :=
  ⨅ v, (if v ∈ A then (dual (S.cycles v)) else ⊥).comap (treeWithTUBranches_aux_at S v)

private theorem treeWithTUBranches_aux_memActive {S : SignedSumTree n b l} {A : Finset (Fin b)} {x : treeWithTUBranches_aux_words S} :
    x ∈ treeWithTUBranches_aux_active S A ↔ ∀ v, treeWithTUBranches_aux_at S v x ∈ (if v ∈ A then (dual (S.cycles v)) else ⊥) := by
  simp only [treeWithTUBranches_aux_active, Submodule.mem_iInf, Submodule.mem_comap]

private theorem treeWithTUBranches_aux_addNode {S : SignedSumTree n b l} (A : Finset (Fin b)) (u : Fin b)
    (old : Binary.Regular (treeWithTUBranches_aux_active S A)) (node : Binary.Regular ((dual (S.cycles u)))) :
    Binary.Regular (treeWithTUBranches_aux_active S (insert u A)) := by
  let pick : treeWithTUBranches_aux_site S → treeWithTUBranches_aux_site S ⊕ Fin (S.cols u) :=
    fun s ↦ if h : s.1 = u then .inr (h ▸ s.2) else .inl s
  have here (w : treeWithTUBranches_aux_site S ⊕ Fin (S.cols u) → ZMod 2) :
      treeWithTUBranches_aux_at S u (Replication.read (ZMod 2) pick w) = w ∘ Sum.inr := by
    funext i
    simp [treeWithTUBranches_aux_at,pick]
  have away (w : treeWithTUBranches_aux_site S ⊕ Fin (S.cols u) → ZMod 2) (v : Fin b) (ne : v ≠ u) :
      treeWithTUBranches_aux_at S v (Replication.read (ZMod 2) pick w) = treeWithTUBranches_aux_at S v (w ∘ Sum.inl) := by
    funext i
    simp [treeWithTUBranches_aux_at,pick,ne]
  suffices treeWithTUBranches_aux_active S (insert u A) =
      Replication.copies (Binary.directSum (treeWithTUBranches_aux_active S A) ((dual (S.cycles u)))) pick by
    rw [this]
    exact Replication.regular pick (old.directSum node)
  ext x
  rw [treeWithTUBranches_aux_memActive, Replication.mem_copies]
  constructor
  · intro hx
    let y : treeWithTUBranches_aux_words S := fun s ↦ if s.1 = u then 0 else x s
    have hy : y ∈ treeWithTUBranches_aux_active S A := by
      apply treeWithTUBranches_aux_memActive.mpr
      intro v
      by_cases ne : v = u
      · have zero : treeWithTUBranches_aux_at S v y = 0 := by funext i; simp [treeWithTUBranches_aux_at,y,ne]
        rw [zero]
        exact Submodule.zero_mem _
      have same : treeWithTUBranches_aux_at S v y = treeWithTUBranches_aux_at S v x := by funext i; simp [treeWithTUBranches_aux_at,y,ne]
      rw [same]
      simpa [ne] using hx v
    have hu : treeWithTUBranches_aux_at S u x ∈ (dual (S.cycles u)) := by simpa using hx u
    let w := Sum.elim y (treeWithTUBranches_aux_at S u x)
    refine ⟨w, Binary.mem_directSum.mpr ⟨hy,hu⟩, ?_⟩
    funext ⟨v,i⟩
    by_cases ne : v = u
    · subst v
      exact congrFun (here w) i
    exact (congrFun (away w v ne) i).trans (by simp [treeWithTUBranches_aux_at,w,y,ne])
  rintro ⟨w,hw,rfl⟩ v
  obtain ⟨left,right⟩ := Binary.mem_directSum.mp hw
  by_cases ne : v = u
  · subst v
    simpa only [here, mem_insert_self, ↓reduceIte] using right
  rw [away w v ne]
  simpa [ne] using treeWithTUBranches_aux_memActive.mp left v

theorem treeWithTUBranches_aux_initial {A : Matrix (Fin r) (Fin n) ℤ}
    (hs : S.Valid A) : Binary.Regular (treeWithTUBranches_aux_independent S) := by
  have reg (u) : Binary.Regular (dual (S.cycles u)) := by
    obtain ⟨tu,h,_⟩ := hs.2.2.2.2.2.2 u
    rw [← h,← treeWithTUBranches_aux_row]
    exact ⟨_,_,tu,rfl⟩
  have step (A : Finset (Fin b)) : Binary.Regular (treeWithTUBranches_aux_active S A) := by
    induction A using Finset.induction_on with
    | empty =>
      have zero : treeWithTUBranches_aux_active S ∅ = ⊥ := by
        apply le_bot_iff.mp
        intro x hx
        rw [Submodule.mem_bot]
        funext ⟨v,i⟩
        have hv : treeWithTUBranches_aux_at S v x = 0 := by simpa using treeWithTUBranches_aux_memActive.mp hx v
        exact congrFun hv i
      rw [zero]
      exact Binary.regular_bot
    | @insert u A _ ih => exact treeWithTUBranches_aux_addNode A u ih (reg u)
  have full : treeWithTUBranches_aux_active S univ = treeWithTUBranches_aux_independent S := by
    ext x
    simp only [treeWithTUBranches_aux_memActive,mem_univ,ite_true,treeWithTUBranches_aux_independent,Submodule.mem_iInf,Submodule.mem_comap]
  exact full ▸ step univ

variable {N : ℕ} (e : Fin N ≃ treeWithTUBranches_aux_site S) (J : Finset (Fin l))

/-- Expose an extra copy of a separator, retaining every old column. -/
private def treeWithTUBranches_aux_expose :=
  Replication.copies (treeWithTUBranches_aux_partial S J)
    (Sum.elim e (treeWithTUBranches_aux_copy S j s))

private theorem treeWithTUBranches_aux_exposed {A : Matrix (Fin r) (Fin n) ℤ} (hs : S.Valid A)
    (fresh : j ∉ J) : ApproxApp.SideProperties (treeWithTUBranches_aux_expose S j s e J) := by
  constructor
  · have eq : ApproxApp.portReadings (treeWithTUBranches_aux_expose S j s e J) =
        Replication.copies (treeWithTUBranches_aux_partial S J) (treeWithTUBranches_aux_copy S j s) :=
      Replication.copies_comp _ _ Sum.inr
    rw [eq]
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      have good := ((treeWithTUBranches_aux_partialMem S _ _).mp hx).1 (endpoint S.tree j s)
      have mem : x ∘ treeWithTUBranches_aux_copy S j s ∈ Approx.allowed (S.size j) := by
        rw [← treeWithTUBranches_aux_dualTrace hs j s]
        exact ⟨_,good,rfl⟩
      change x ∘ treeWithTUBranches_aux_copy S j s ∈ ApproxApp.allowed (Fin (S.size j))
      simpa only [ApproxApp.allowed,Fintype.card_fin,Approx.allowed] using mem
    intro d hd
    rw [← (treeWithTUBranches_aux_side S j s hs).1,← treeWithTUBranches_aux_projection] at hd
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hd
    obtain ⟨bags,ties⟩ := (treeWithTUBranches_aux_partialMem S _ _).mp hx
    exact ⟨x,(treeWithTUBranches_aux_partialMem S _ _).mpr
      ⟨bags,fun k hk ↦ ties k (mem_erase.mpr ⟨fun eq ↦ fresh (eq ▸ hk),mem_univ _⟩)⟩,rfl⟩
  rintro _ ⟨x,_,rfl⟩ h
  have zero : x = 0 := by
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    exact congrFun h i
  rw [zero,map_zero]
  rfl

def treeWithTUBranches_aux_choose (i : treeWithTUBranches_aux_site S) : Fin N ⊕ Fin N :=
  if i.1 ∈ S.tree.branch j then .inr (e.symm i) else .inl (e.symm i)

open private joiningRowSpaces_aux_mem from GroupOptimization.DeltaModularIP.TreesSigningAndSignedLifts

private theorem treeWithTUBranches_aux_merge (fresh : j ∉ J) :
    Replication.copies (ApproxApp.join (treeWithTUBranches_aux_expose S j false e J)
      (treeWithTUBranches_aux_expose S j true e J)) (treeWithTUBranches_aux_choose S j e) =
    treeWithTUBranches_aux_partial S (insert j J) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨d, ⟨p,hp,ep⟩, ⟨q,hq,eq⟩⟩ := (joiningRowSpaces_aux_mem _).mp hz
    obtain ⟨gp,tp⟩ := (treeWithTUBranches_aux_partialMem S _ _).mp hp
    obtain ⟨gq,tq⟩ := (treeWithTUBranches_aux_partialMem S _ _).mp hq
    have left (i) : p (e i) = z (.inl i) := congrFun ep (.inl i)
    have right (i) : q (e i) = z (.inr i) := congrFun eq (.inl i)
    let y := Replication.read (ZMod 2) (treeWithTUBranches_aux_choose S j e) z
    have atBag (v) : treeWithTUBranches_aux_at S v y =
        if v ∈ S.tree.branch j then treeWithTUBranches_aux_at S v q else treeWithTUBranches_aux_at S v p := by
      funext i
      by_cases h : v ∈ S.tree.branch j <;>
        simp [treeWithTUBranches_aux_at,y,treeWithTUBranches_aux_choose,h,← left,← right]
    apply (treeWithTUBranches_aux_partialMem S _ y).mpr
    constructor
    · intro v
      rw [atBag]
      split
      · exact gq _
      exact gp _
    intro k hk
    have tr (t) : y ∘ treeWithTUBranches_aux_copy S k t =
        if endpoint S.tree k t ∈ S.tree.branch j then q ∘ treeWithTUBranches_aux_copy S k t
        else p ∘ treeWithTUBranches_aux_copy S k t := by
      funext i
      by_cases h : endpoint S.tree k t ∈ S.tree.branch j <;>
        simp [treeWithTUBranches_aux_copy,y,treeWithTUBranches_aux_choose,h,← left,← right]
    rw [tr,tr]
    rcases mem_insert.mp hk with rfl|hk
    · simp only [endpoint,Bool.false_eq_true,ite_false,ite_true,S.tree.outside,S.tree.inside]
      funext i
      exact (show p (treeWithTUBranches_aux_copy S _ false i) = d i from congrFun ep (.inr i)).trans
        (show q (treeWithTUBranches_aux_copy S _ true i) = d i from congrFun eq (.inr i)).symm
    have ne : j ≠ k := fun h ↦ fresh (h.symm ▸ hk)
    simp only [endpoint,Bool.false_eq_true,ite_false,ite_true,S.tree.cut j k ne,tp k hk,tq k hk]
  intro hx
  obtain ⟨good,ties⟩ := (treeWithTUBranches_aux_partialMem S _ _).mp hx
  have old := (treeWithTUBranches_aux_partialMem S J x).mpr
    ⟨good,fun k hk ↦ ties k (mem_insert_of_mem hk)⟩
  refine ⟨Sum.elim (x ∘ e) (x ∘ e), (joiningRowSpaces_aux_mem _).mpr
    ⟨x ∘ treeWithTUBranches_aux_copy S j false,⟨x,old,?_⟩,⟨x,old,?_⟩⟩,?_⟩
  · funext i; cases i <;> rfl
  · funext i
    cases i with
    | inl => rfl
    | inr a => exact congrFun (ties j (mem_insert_self _ _)).symm a
  funext i
  simp [treeWithTUBranches_aux_choose,apply_ite]

def treeWithTUBranches_aux_aug (m : ℕ)
    (B : Matrix (Fin m) (treeWithTUBranches_aux_site S) ℤ) :=
  B.submatrix id (Sum.elim e (treeWithTUBranches_aux_copy S j s))

theorem treeWithTUBranches_aux_pass :
    ∃ (q : Program) (d f : ℕ), ∀ {n b l N r m : ℕ}
      (S : SignedSumTree n b l) (A : Matrix (Fin r) (Fin n) ℤ)
      (e : Fin N ≃ treeWithTUBranches_aux_site S) (J : Finset (Fin l)) (j : Fin l)
      (B : Matrix (Fin m) (treeWithTUBranches_aux_site S) ℤ),
      S.Valid A → j ∉ J → TU B → row₂ B = treeWithTUBranches_aux_partial S J →
      BitRun q d f (m + m + N + N + S.size j)
        (ApproxApp.joinInput (treeWithTUBranches_aux_aug S j false e m B)
          (treeWithTUBranches_aux_aug S j true e m B)) fun out ↦
        ∃ (a : ℕ) (C : Matrix (Fin a) (Fin N ⊕ Fin N) ℤ), out = ApproxApp.columnArray C ∧
          a ≤ N + N ∧ TU C ∧ row₂ (C.submatrix id (treeWithTUBranches_aux_choose S j e)) =
            treeWithTUBranches_aux_partial S (insert j J) := by
  obtain ⟨q,d,f,run⟩ := joiningTUMatrices
  refine ⟨q,d,f,?_⟩
  intro n b l N r m S A e J j B hs fresh tu rows
  let R := fun s ↦ treeWithTUBranches_aux_aug S j s e m B
  have rep (s) : row₂ (R s) = treeWithTUBranches_aux_expose S j s e J := by
    rw [treeWithTUBranches_aux_expose,← rows]
    exact Replication.span_read B _
  have ok (s) : ApproxApp.SideProperties (row₂ (R s)) :=
    (rep s).symm ▸ treeWithTUBranches_aux_exposed S j s e J hs fresh
  obtain ⟨t,out,exec,hc,ht,hb,a,C,tc,li,rc,eq⟩ :=
    run (R false) (R true) (treeWithTUBranches_aux_sep S j)
      (tu.submatrix _ _) (tu.submatrix _ _) (ok false) (ok true).1.le
  refine ⟨t,out,exec,hc,ht,hb,a,C,eq,?_,tc,?_⟩
  · simpa using li.fintype_card_le_finrank
  rw [rep,rep] at rc
  refine (Replication.span_read C _).trans ?_
  change Replication.copies (row₂ C) _ = _
  rw [rc,treeWithTUBranches_aux_merge S j e J fresh]

theorem treeWithTUBranches_aux_branchRegular {A : Matrix (Fin r) (Fin n) ℤ}
    (hs : S.Valid A) : Regular (dual (treeWithTUBranches_aux_kernel S j s)) := by
  have step (J : Finset (Fin l)) : Binary.Regular (treeWithTUBranches_aux_partial S J) := by
    induction J using Finset.induction_on with
    | empty =>
      have eq : treeWithTUBranches_aux_partial S ∅ = treeWithTUBranches_aux_independent S := by
        ext x
        simp [treeWithTUBranches_aux_partialMem,treeWithTUBranches_aux_independent]
      rw [eq]
      exact treeWithTUBranches_aux_initial S hs
    | @insert a J fresh ih =>
      obtain ⟨m,B,tu,rows⟩ := (regular_iff _).mpr ih
      let e := (Fintype.equivFin (treeWithTUBranches_aux_site S)).symm
      obtain ⟨_,_,_,pass⟩ := treeWithTUBranches_aux_pass
      obtain ⟨_,_,_,_,_,_,r,C,_,_,tc,rc⟩ := pass S A e J a B hs fresh tu rows
      exact ⟨r,_,tc.submatrix _ _,rc⟩
  rw [← treeWithTUBranches_aux_projection]
  exact Replication.regular _ (step _)

end BranchMatrices
end Comparison
end GroupOptimization.DeltaModularIP
end
