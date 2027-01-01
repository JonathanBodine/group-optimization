import GeneralDeltaIP.Paper3.SubwallLinear

/-!
# Composing branch sets using only unions and crossing-edge lookups
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall

open Binary Relations Function Saturation Cap Replication
open Module (finrank)
open scoped Classical

variable {E V I J : Type} {U W : Space E} {L : Submodule ℚ (E → ℚ)}
    {S T : Set E} {a b : E → V} {m n r : ℕ}

open Grid WallGraph Interior

open Wall Subdivision

variable {R : I → Set V} {l h : J → I}

def merged (R : I → Set V) (P : Set I) : Set V := {x | ∃ i ∈ P, x ∈ R i}

theorem combine {I' J' : Type} {P : I' → Set I} {s t : J' → I'} {D : Set J}
    (G : Model a b Set.univ l h R) (H : Model l h D s t P)
    (inner : ∀ i, Tied a b S (R i))
    (outer : ∀ e ∈ D, ∃ x ∈ R (l e), ∃ y ∈ R (h e), Adj a b S x y) :
    Model a b S s t (merged R ∘ P) := by
  constructor
  · intro i
    obtain ⟨j,hj⟩ := H.live i
    obtain ⟨x,hx⟩ := G.live j
    exact ⟨x,j,hj,hx⟩
  · rintro i j x ⟨u,hu,hx⟩ ⟨v,hv,hy⟩
    have uv := G.apart _ _ x hx hy
    subst v
    exact H.apart _ _ _ hu hv
  · intro i q agree
    choose z hz using G.live
    have same {u x} (hi : u ∈ P i) (hx : x ∈ R u) : q x = q (z u) := by
      exact inner u q (fun x a y b ↦ agree x ⟨u,hi,a⟩ y ⟨u,hi,b⟩) x hx _ (hz _)
    have across (e) (he : e ∈ D) (hl : l e ∈ P i) (hr : h e ∈ P i) :
        q (z (l e)) = q (z (h e)) := by
      obtain ⟨x,hx,y,hy,adj⟩ := outer e he
      exact (same hl hx).symm.trans ((agree _ ⟨_,hl,hx⟩ _ ⟨_,hr,hy⟩ adj).trans (same hr hy))
    rintro x ⟨u,hu,hx⟩ y ⟨v,hv,hy⟩
    rw [same hu hx,same hv hy]
    refine H.tied i (q ∘ z) ?_ u hu v hv
    rintro _ hl _ hr ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact across _ he hl hr
    exact (across _ he hr hl).symm
  · intro j
    obtain ⟨u,hu,v,hv,e,he,adj⟩ := H.crosses j
    obtain ⟨x,hx,y,hy,cross⟩ := outer e he
    rcases adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨x,⟨_,hu,hx⟩,y,⟨_,hv,hy⟩,cross⟩
    exact ⟨y,⟨_,hu,hy⟩,x,⟨_,hv,hx⟩,cross.flip⟩

theorem subgraph (G : Model a b S l h R) :
    Model (a ∘ (Subtype.val : S → E)) (b ∘ Subtype.val) Set.univ l h R := by
  have link {x y} (adj : Adj a b S x y) :
      Adj (a ∘ (Subtype.val : S → E)) (b ∘ Subtype.val) Set.univ x y := by
    obtain ⟨e,he,m⟩ := adj
    exact ⟨⟨e,he⟩,Set.mem_univ _,m⟩
  refine ⟨G.live,G.apart,fun i q agree ↦ G.tied i q (fun x hx y hy h ↦ agree _ hx _ hy (link h)),?_⟩
  intro j
  obtain ⟨x,hx,y,hy,adj⟩ := G.crosses j
  exact ⟨x,hx,y,hy,link adj⟩

end Subwall

end GroupOptimization.GeneralDeltaIP.Paper.S3
