-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.HP25.Split
import GraphMinor.HP25.Prop23

/-!
# Web compositions, and splitting a web along an induced path

Humeau and Pous, arXiv:2505.16431v2, Section 3.3 (page 8): "Let $G$ and $H$ be two webs and let $P$
and $P'$ be subpaths of their respective frames of the same length. If $P$ and $P'$ are induced
paths in $G$ and $H$, respectively, we call *web composition* of $G$ and $H$ along $P$ and $P'$ the
path composition of $G$ and $H$ along $P$ and $P'$."

We work with graphs on a vertex set inside a fixed type `V`, so the two webs are the subgraphs of
`G` induced by two vertex sets `S₁` and `S₂` that meet exactly in the vertices of the path `P`
(`IsWebComposition`). Edge composition (Section 3.1) is the case where `P` is one edge.

The main result is `WebData.split`: a web splits into two webs along an induced path of its rib
between non-consecutive frame vertices with no inner vertex on the frame. The ribs come from
`PlaneEmbedding.IsRibEmbedding.split`; each clique vertex goes with the side that holds its
triangle. This is the last step of the proof of Proposition 3.6 (page 12): "Adding back the clique
vertices of $G$ on their respective triangles, the resulting pair of webs generate $G$ by taking
their web composition along $P$."
-/

public section

namespace GraphMinor.HP25

open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V}

/-! ### Ribs only see their own edges -/

namespace PlaneEmbedding

variable {H : SimpleGraph V} {R : Set V}

/-- A plane embedding of `G` on `R` is one of every graph with the same edges inside `R`. -/
def congr (φ : PlaneEmbedding G R) (h : ∀ u ∈ R, ∀ v ∈ R, G.Adj u v ↔ H.Adj u v) :
    PlaneEmbedding H R where
  pt := φ.pt
  line := φ.line
  finite := φ.finite
  injOn := φ.injOn
  line_comm := φ.line_comm
  isLine := fun u hu v hv huv => φ.isLine u hu v hv ((h u hu v hv).mpr huv)
  inter := fun u hu v hv u' hu' v' hv' h1 h2 hne =>
    φ.inter u hu v hv u' hu' v' hv' ((h u hu v hv).mpr h1) ((h u' hu' v' hv').mpr h2) hne
  avoid := fun u hu v hv huv w hw => φ.avoid u hu v hv ((h u hu v hv).mpr huv) w hw

theorem congr_U (φ : PlaneEmbedding G R) (h : ∀ u ∈ R, ∀ v ∈ R, G.Adj u v ↔ H.Adj u v) :
    (φ.congr h).U = φ.U := by
  ext z
  simp only [U, mem_union, mem_iUnion]
  refine or_congr Iff.rfl ⟨fun ⟨u, hu, v, hv, huv, hz⟩ => ⟨u, hu, v, hv, (h u hu v hv).mpr huv, hz⟩,
    fun ⟨u, hu, v, hv, huv, hz⟩ => ⟨u, hu, v, hv, (h u hu v hv).mp huv, hz⟩⟩

end PlaneEmbedding

/-- A rib only depends on the edges inside its vertex set. -/
theorem IsRibOn.congr {H : SimpleGraph V} {R : Set V} {C : List V} (hG : IsRibOn G R C)
    (h : ∀ u ∈ R, ∀ v ∈ R, G.Adj u v ↔ H.Adj u v) : IsRibOn H R C := by
  obtain ⟨hC, hCR, φ, hφ⟩ := hG
  have hT : ∀ a b c, IsTriangleOn G R a b c ↔ IsTriangleOn H R a b c := by
    intro a b c
    constructor
    · rintro ⟨ha, hb, hc, hab, hbc, hac⟩
      exact ⟨ha, hb, hc, (h a ha b hb).mp hab, (h b hb c hc).mp hbc, (h a ha c hc).mp hac⟩
    · rintro ⟨ha, hb, hc, hab, hbc, hac⟩
      exact ⟨ha, hb, hc, (h a ha b hb).mpr hab, (h b hb c hc).mpr hbc, (h a ha c hc).mpr hac⟩
  refine ⟨⟨hC.1, hC.2.1, fun p hp => ?_⟩, hCR, φ.congr h, ?_⟩
  · exact (h _ (hCR _ (List.of_mem_zip hp).1) _
      (hCR _ (List.mem_rotate.mp (List.of_mem_zip hp).2))).mp (hC.2.2 p hp)
  have hF : (φ.congr h).faces = φ.faces := by
    simp only [PlaneEmbedding.faces, PlaneEmbedding.congr_U]
  refine ⟨fun r hr hb => ?_, fun r hr hb => ?_, fun a b c habc => ?_⟩
  · rw [hF] at hr
    exact hφ.1 r hr hb
  · rw [hF] at hr
    obtain ⟨a, b, c, habc, hfr⟩ := hφ.2.1 r hr hb
    exact ⟨a, b, c, (hT a b c).mp habc, hfr⟩
  · obtain ⟨r, hr, hb, hfr⟩ := hφ.2.2 a b c ((hT a b c).mpr habc)
    exact ⟨r, hF ▸ hr, hb, hfr⟩

/-! ### An induced path holds no triangle -/

theorem IsListEdge.idxOf [DecidableEq V] {l : List V} {u v : V} (hnd : l.Nodup)
    (h : IsListEdge l u v) : l.idxOf u + 1 = l.idxOf v ∨ l.idxOf v + 1 = l.idxOf u := by
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail_iff.mp (show (p.1, p.2) ∈ l.zip l.tail from hp)
  have e1 : l.idxOf p.1 = i := by rw [← h1]; exact hnd.idxOf_getElem _ _
  have e2 : l.idxOf p.2 = i + 1 := by rw [← h2]; exact hnd.idxOf_getElem _ _
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (by rw [e1, e2])
  · exact Or.inr (by rw [e1, e2])

/-- Three pairwise adjacent vertices are never all on an induced path. -/
theorem not_triangle_of_induced {l : List V} (hnd : l.Nodup)
    (hind : ∀ u ∈ l, ∀ v ∈ l, G.Adj u v → IsListEdge l u v) {a b c : V} (ha : a ∈ l)
    (hb : b ∈ l) (hc : c ∈ l) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  classical
  have h1 := (hind a ha b hb hab).idxOf hnd
  have h2 := (hind b hb c hc hbc).idxOf hnd
  have h3 := (hind a ha c hc hac).idxOf hnd
  omega

/-! ### Web compositions -/

/-- **Web composition** (Section 3.3, page 8): "Let $G$ and $H$ be two webs and let $P$ and $P'$ be
subpaths of their respective frames of the same length. If $P$ and $P'$ are induced paths in $G$
and $H$, respectively, we call *web composition* of $G$ and $H$ along $P$ and $P'$ the path
composition of $G$ and $H$ along $P$ and $P'$." Proposition 3.1 (page 8) gives the frame of the
result: "The web composition along $P$ and $P'$ of two webs $G$ and $H$ with respective frames
$P_GP$ and $P_HP'$, is a web with frame $P_G\overline{P_H}$."

Here `G` on the vertex set `S`, with frame `C`, is the web composition along the path `l = a m b`
of the webs induced on `S₁` and `S₂`: the two sets cover `S` and meet exactly in the vertices of `l`,
every edge of `G` lies inside `S₁` or inside `S₂`, `l` is an induced path of `G`, `C` is (up to
rotation) `a A b B`, and the two webs have frames `a A b m⁻¹` and `b B a m`. Edge composition
(Section 3.1, page 7) is the case `l = [a, b]`. -/
@[expose] def IsWebComposition (G : SimpleGraph V) (S : Set V) (C l : List V) : Prop :=
  ∃ (a b : V) (m A B : List V) (k : ℕ) (S₁ S₂ : Set V),
    l = a :: m ++ [b] ∧ C.rotate k = a :: A ++ b :: B ∧ IsSupportedOn G S ∧
    S₁ ∪ S₂ = S ∧ S₁ ∩ S₂ = {v | v ∈ l} ∧
    (∀ u ∈ S₁, ∀ v ∈ S₂, G.Adj u v → u ∈ S₂ ∨ v ∈ S₁) ∧
    (∀ u ∈ l, ∀ v ∈ l, G.Adj u v → IsListEdge l u v) ∧
    IsWebOn (restrict G S₁) S₁ (a :: A ++ b :: m.reverse) ∧
    IsWebOn (restrict G S₂) S₂ (b :: B ++ a :: m)

/-! ### Splitting a web -/


end GraphMinor.HP25
