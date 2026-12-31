import GeneralDeltaChallenges.RingsStrip
import GeneralDeltaIP.TerraceInduced.Results
import GeneralDeltaIP.SurfaceLanding.Results

/-! # Preservation of the protected rings under a strip move -/

namespace GroupOptimization.GeneralDeltaIP.Rings

open WallGraph Scenery

theorem keepRow : KeepRow := by
  intro E V G H Z f n c pre i tied
  have eq : slice f (Set.range c) i = c '' ring f i := by
    ext x
    constructor
    · rintro ⟨hx,y,rfl⟩
      exact ⟨y,(pre.move.level y).symm.trans hx,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨(pre.move.level y).trans hy,Set.mem_range_self _⟩
  rw [eq]
  have row := Terrace.lift G.a G.b H (ring f i) _ Set.Subset.rfl tied
  refine Terrace.push _ _ _ _ _ c row ?_
  intro e he
  by_cases drop : e ∈ Z
  · have a : f (G.a e) = 2*i := he.2.1
    have b : f (G.b e) = 2*i := he.2.2
    exact .inr (pre.move.same e he.1 (a.trans b.symm) drop)
  exact .inl ⟨he.1, drop⟩

private theorem keepBand {E V : Type} [Fintype E] {d m n : ℕ} {G : Scene E V}
    {H Z L : Set E} {f : V → ℕ} {c : V → V} {C : Set (Set E)}
    {u : Fin (d+1) → V} {y : Fin (m+1) → V}
    (pre : First G H f n c Z) (bnd : Surface.Band G.a G.b L u y C)
    (sub : ∀ e ∈ H, e ∈ Z → e ∈ L) (low : ∀ i, f (u i) = 0)
    (high : ∀ i, 2*n ≤ f (y i)) (off : ∀ S ∈ C, ∀ e ∈ S, e ∉ Z) :
    Surface.Band (c ∘ G.a) (c ∘ G.b) (L \ Z) u y C := by
  obtain ⟨P,ph,pz,coll⟩ := pre.pin
  have idn : Surface.Identify G.a G.b P c := ⟨coll.constant,coll.preserve⟩
  have fixed (v) (hv : v ∈ Set.range u ∪ Set.range y) : c v = v := by
    rcases hv with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact pre.start _ (low i)
    exact pre.move.high _ (high i)
  have sep : Surface.separate c u y :=
    fun _ hv _ hw eq ↦ (fixed _ hv).symm.trans (eq.trans (fixed _ hw))
  have pl : P ⊆ L := fun e he ↦ sub e (ph he) (pz he)
  have dis : Disjoint (L \ Z) P := Set.disjoint_left.mpr fun _ h h' ↦ h.2 (pz h')
  have band := Surface.minor bnd (show L \ Z ⊆ L from fun _ h ↦ h.1) pl dis idn sep
    (Set.empty_subset _) (fun _ ↦ ⟨0,fun _ h ↦ h.elim⟩)
    (fun S hs e he ↦ .inl ⟨he.2,off S hs e he.1⟩)
  rw [show c ∘ u = u from funext fun i ↦ pre.start _ (low i),
      show c ∘ y = y from funext fun i ↦ pre.move.high _ (high i)] at band
  exact band

theorem stay : Stay := by
  intro E V _ d m n l G H Z f c u p deep nl pre
  refine ⟨?_,deep.inj,deep.rim,deep.bottom,?_,?_,?_⟩
  · intro e he
    simpa only [step,Function.comp_apply,pre.move.level] using deep.graded e he.1
  · exact keepBand pre deep.annular (fun _ h _ ↦ h) deep.rim
      (fun i ↦ by have := deep.bottom i; omega) (fun _ h ↦ h.elim)
  · intro i ni il
    have sub : ring f i ⊆ Set.range c := fun v hv ↦
      ⟨v,pre.move.high v (by change f v = 2*i at hv; omega)⟩
    have row := keepRow pre i (deep.rings i ni il)
    rwa [slice,Set.inter_eq_left.mpr sub] at row
  · intro j nj jl
    obtain ⟨k,y,eq,cap⟩ := deep.caps j nj jl
    refine ⟨k,y,eq,?_⟩
    have out : outerEdges (c ∘ G.a) (c ∘ G.b) (H \ Z) f j =
        outerEdges G.a G.b H f j \ Z := by
      ext e
      simp only [outerEdges, Set.mem_sdiff, Set.mem_ofPred_eq,Function.comp_apply,pre.move.level]
      tauto
    have safe (i) (ni : n ≤ i) (e) (he : e ∈ belt G.a G.b H f i) : e ∉ Z := by
      have a : f (G.a e) = 2*i := he.2.1
      have b : f (G.b e) = 2*i := he.2.2
      intro hz
      have := pre.move.dropped e hz
      omega
    have same (i) (ni : n ≤ i) : belt (c ∘ G.a) (c ∘ G.b) (H \ Z) f i =
        belt G.a G.b H f i := by
      ext e
      simp only [belt,Terrace.induced,ring, Set.mem_sdiff,Set.mem_ofPred_eq,
        Function.comp_apply,pre.move.level]
      exact ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun h ↦ ⟨⟨h.1,safe i ni e h⟩,h.2⟩⟩
    have seam : seams (c ∘ G.a) (c ∘ G.b) (H \ Z) f n j =
        seams G.a G.b H f n j := by
      ext S
      constructor <;> rintro ⟨i,ni,ij,rfl⟩
      · exact ⟨i,ni,ij,same i ni⟩
      exact ⟨i,ni,ij,(same i ni).symm⟩
    rw [out,seam]
    refine keepBand pre cap ?_ deep.rim ?_ ?_
    · intro e he hz
      refine ⟨he,?_⟩
      have := pre.move.dropped e hz
      omega
    · intro i
      have hi : f (y i) = 2*j := (show y i ∈ ring f j from eq ▸ Set.mem_range_self i)
      omega
    rintro _ ⟨i,ni,_,rfl⟩
    exact safe i ni

end GroupOptimization.GeneralDeltaIP.Rings
