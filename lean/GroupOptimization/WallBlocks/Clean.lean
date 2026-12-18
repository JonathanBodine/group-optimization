module

public import GroupOptimization.WallBlocks.Cut

/-!
# Forced inequalities on runs avoiding the exceptional sets

A clean cluster with one input below a cutoff has every output below
it. By the direct links, all inputs of the next clean cluster are
then below the same cutoff. The live-vertex property extends the
inequality to arbitrary cluster vertices.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Blocks

open DirectedPaths RootedWall Finset Relation

variable {V : Type*} [DecidableEq V] {D : Digraph V}
    {W p r : ℕ} {P : Chain D W p} {R : Linkage D r}

theorem connected (C : VertexCluster D W) {x y : V} (hx : x ∈ C.inputs) (hy : y ∈ C.outputs) :
    ReflTransGen C.graph.Adj x y := by
  obtain ⟨L,hl,hr⟩ := C.linked {x} {y} (singleton_subset_iff.mpr hx)
    (singleton_subset_iff.mpr hy) (by simp)
  let i : Fin ({x} : Finset V).card := ⟨0,by simp⟩
  let Q := L.paths i
  have a : Q.start = x := mem_singleton.mp (hl ▸
    (show Q.start ∈ L.starts from mem_image_of_mem _ (mem_univ i)))
  have b : Q.finish = y := mem_singleton.mp (hr ▸
    (show Q.finish ∈ L.ends from mem_image_of_mem _ (mem_univ i)))
  rw [← a,← b]
  exact Q.chain.induction (ReflTransGen C.graph.Adj Q.start) _
    (fun _ _ e h ↦ h.tail e) (fun _ ↦ .refl) _ (List.getLast_mem _)

namespace Timing

variable (T : Timing P R) {b : ℤ} {i j : Fin p}

def Clean (i : Fin p) (b : ℤ) := ∀ x ∈ (P.cluster i).nodes, x ∉ T.X b

theorem follow (hc : T.Clean i b) {x y : V}
    (h : ReflTransGen (P.cluster i).graph.Adj x y) (hx : T.d x ≤ b) :
    T.d y ≤ b := by
  induction h with
  | refl => exact hx
  | tail _ e ih =>
    obtain ⟨ha,hb,_⟩ := (P.cluster i).sub e
    exact T.edge (.inl ⟨i,e⟩) (hc _ ha) (hc _ hb) ih

theorem along (N : Normal P) (hc : T.Clean i b) (ht : T.Clean j b)
    (h : i.val+1 = j.val) {x y : V} (hx : x ∈ (P.cluster i).inputs)
    (hy : y ∈ (P.cluster j).nodes) (low : T.d x ≤ b) : T.d y ≤ b := by
  have g : i.val+1 < p := h.trans_lt j.isLt
  have he : after i = j := Fin.ext ((next g).trans h)
  obtain rfl := he
  obtain ⟨v,hv,hy'⟩ := N.enters _ _ hy
  rw [← P.to_in i (.inr g)] at hv
  obtain ⟨a,_,rfl⟩ := mem_image.mp hv
  have hs := output (P := P) i (.inr g) a
  have hf := input (P := P) i (.inr g) a
  exact T.follow ht hy' (T.edge (N.cross ..) (hc _ ((P.cluster _).outgoing _ hs))
    (ht _ ((P.cluster _).incoming _ hf)) (T.follow hc (connected _ hx hs) low))

theorem propagate (N : Normal P) (hc : T.Clean i b) (ht : T.Clean j b)
    (h : i.val+1 = j.val) {x : V} (hx : x ∈ (P.cluster i).nodes)
    (low : T.d x ≤ b) : ∃ y ∈ (P.cluster j).inputs, T.d y ≤ b := by
  have g : i.val+1 < p := h.trans_lt j.isLt
  have he : after i = j := Fin.ext ((next g).trans h)
  obtain rfl := he
  obtain ⟨v,hv,hx'⟩ := N.exits _ _ hx
  rw [← P.from_out i (.inr g)] at hv
  obtain ⟨a,_,rfl⟩ := mem_image.mp hv
  have hs := output (P := P) i (.inr g) a
  have hf := input (P := P) i (.inr g) a
  exact ⟨_,hf,T.edge (N.cross ..) (hc _ ((P.cluster _).outgoing _ hs))
    (ht _ ((P.cluster _).incoming _ hf)) (T.follow hc hx' low)⟩

theorem upper [Fintype V] (N : Normal P) (hw : 3*r < W)
    (hc : T.Clean i b) (ht : T.Clean j b) (h : i.val+1 = j.val)
    {k : Fin p} (hk : k ≤ i) (hm : T.many k b) :
    ∀ y ∈ (P.cluster j).nodes, T.d y ≤ b := by
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt (T.later hw hk hm))
  obtain ⟨hi,hb⟩ := mem_filter.mp hx
  exact fun _ hy ↦ T.along N hc ht h hi hy hb

theorem lower [Fintype V] (N : Normal P) (hw : 3*r < W)
    (hc : T.Clean i b) (ht : T.Clean j b) (h : i.val+1 = j.val)
    {u k : Fin p} (hu : T.Clean u b) (he : j.val+1 = u.val)
    (hk : u ≤ k) (hm : ¬ T.many k b) :
    ∀ x ∈ (P.cluster i).nodes, b < T.d x := by
  intro x hx
  by_contra! low
  obtain ⟨y,hy,le⟩ := T.propagate N hc ht h hx low
  apply hm (T.later hw hk ?_)
  unfold many
  rw [filter_true_of_mem (fun _ hg ↦ T.along N ht hu he hy ((P.cluster u).incoming _ hg) le),
    (P.cluster u).left]
  omega

end Timing
end GroupOptimization.WallBridge.Blocks
