import GeneralDeltaIP.AstraRegular.GPigeon

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open scoped Classical

variable {Γ V E I : Type} [AddCommGroup Γ] {G : Graph Γ V E} {p : V → Γ}
  {C : I → Set V} {L : AddSubgroup Γ} {R : Set E}

variable {n : ℕ} {σ : Γ}

namespace Runs

variable (U : Runs G p C n σ)

def cluster (i : Fin n) := ⋃ a, U.cell (i,a)

theorem inc (i a) : U.cell (i,a) ⊆ U.cluster i := Set.subset_iUnion (fun t ↦ U.cell (i,t)) a

theorem different (active : ∀ i, (C i).Nonempty) {u v : Positions n σ} (ne : u ≠ v)
    {i j : I} (si : C i ⊆ U.cell u) (sj : C j ⊆ U.cell v) : i ≠ j := by
  rintro rfl
  obtain ⟨x,hx⟩ := active i
  exact Set.disjoint_left.mp (U.sep ne) (si hx) (sj hx)

theorem apart : Pairwise (fun i j ↦ Disjoint (U.cluster i) (U.cluster j)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hy
  exact Set.disjoint_left.mp (U.sep (show (i,a) ≠ (j,b) from
    fun e ↦ ne (congrArg Prod.fst e))) ha hb

def gen (σ : Γ) : AddSubgroup.zmultiples σ :=
  ⟨σ,AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_zsmul _⟩⟩

theorem step (m : Model (G.net p) C) (i : Fin n) (a : AddSubgroup.zmultiples σ)
    {x y} (hx : x ∈ U.cell (i,a)) (hy : y ∈ U.cell (i,a+gen σ)) :
    Joined (G.net U.q).zeros (U.cluster i) x y := by
  by_cases e : a = a + gen σ
  · rw [← e] at hy
    exact (U.conn _ _ hx _ hy).mono (U.inc i a)
  have ne := U.different m.active (show (i,a) ≠ (i,a+gen σ) from fun he ↦ e (congrArg Prod.snd he))
    (U.finish _) (U.start _)
  obtain ⟨u,hu,v,hv,link⟩ := m.link _ _ ne
  have fixed := Graph.fix (q := U.q) link (U.right _ _ hu)
    (by rw [add_zero]; exact U.left _ _ hv)
  exact (((U.conn _ _ hx _ (U.finish _ hu)).mono (U.inc _ _)).extend fixed
    (U.inc _ _ (U.start _ hv))).trans ((U.conn _ _ (U.start _ hv) _ hy).mono (U.inc _ _))

theorem components (m : Model (G.net p) C) : Branches (G.net U.q).zeros U.cluster := by
  have active (u) : (U.cell u).Nonempty := (m.active _).mono (U.start u)
  refine ⟨fun i ↦ (active (i,0)).mono (U.inc _ _),U.apart,?_⟩
  intro i
  obtain ⟨x,hx⟩ := active (i,0)
  let P (a : AddSubgroup.zmultiples σ) :=
    ∀ y ∈ U.cell (i,a), Joined (G.net U.q).zeros (U.cluster i) x y
  have next (a) (h : P a) : P (a+gen σ) := by
    intro y hy
    obtain ⟨u,hu⟩ := active (i,a)
    exact (h u hu).trans (U.step m i a hu hy)
  have prev (a) (h : P (a+gen σ)) : P a := by
    intro y hy
    obtain ⟨u,hu⟩ := active (i,a+gen σ)
    exact (h u hu).trans (U.step m i a hy hu).symm
  have zall (k : ℤ) : P (k • gen σ) := by
    induction k using Int.induction_on with
    | zero =>
      rw [zero_smul]
      exact fun y hy ↦ (U.conn _ x hx y hy).mono (U.inc _ _)
    | succ n ih =>
      rw [add_smul,one_smul]
      exact next _ ih
    | pred n ih =>
      apply prev
      rwa [sub_smul,one_smul,sub_add_cancel]
  have all (y) (hy : y ∈ U.cluster i) : Joined (G.net U.q).zeros (U.cluster i) x y := by
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hy
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp a.property
    have eq : k • gen σ = a := Subtype.ext (by simpa [gen] using hk)
    rw [← eq] at ha
    exact zall k y ha
  exact fun y hy z hz ↦ (all _ hy).symm.trans (all _ hz)

theorem links (h : Links G p C R L) (m : Model (G.net p) C) :
    Links G U.q U.cluster R (L ⊔ AddSubgroup.zmultiples σ) := by
  intro i j ne b hb
  obtain ⟨l,hl,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hb
  let a : AddSubgroup.zmultiples σ := ⟨z,hz⟩
  have diff := U.different m.active (show (i,a) ≠ (j,0) from
    fun e ↦ ne (congrArg Prod.fst e)) (U.start _) (U.start _)
  obtain ⟨e,mem,ht,hh,val⟩ := h _ _ diff l hl
  exact ⟨e,mem,U.inc _ _ (U.start _ ht),U.inc _ _ (U.start _ hh),
    by rw [Graph.read e (U.left _ _ ht) (U.left _ _ hh),val]; exact sub_zero _⟩

end Runs

theorem larger [Fintype Γ] {r : I → V} (hn : 1 ≤ n)
    (root : Rooted (G.net p) C r) (links : Links G p C R L)
    (extra : Extra ((G.net p).map (QuotientAddGroup.mk' L)) C r (n*(Fintype.card Γ)^2)) :
    ∃ M : AddSubgroup Γ, L < M ∧ ∃ S ⊆ R, Clique G M n S := by
  obtain ⟨a,ne,⟨U⟩⟩ := pigeon hn root extra
  refine ⟨L ⊔ AddSubgroup.zmultiples a,lt_of_le_not_ge le_sup_left ?_,
    (U.links links root.toModel).minor (U.components root.toModel)⟩
  have sub : AddSubgroup.zmultiples a ≤ L ⊔ AddSubgroup.zmultiples a := le_sup_right
  exact fun le ↦ ne (le (sub (Runs.gen a).property))

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
