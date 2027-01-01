import GeneralDeltaIP.AstraDisk.Projection
import GeneralDeltaIP.AstraDisk.Quadrants

/-! # Node witnesses and spanning trees in the wall rooms -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set WallGraph Tracks Wall Subdivision
open scoped Classical

variable {E V : Type} {a b : E → V} {H : Set E} {C : Set V} {t : E → Set V}
    {r l u v w m : ℕ} {W : Drawing a b H r}

lemma Fits.roomNode [Finite V] {x y : ℕ} (fit : Fits r x y) (d : Divides a b H C t)
    (small : ∀ A ∈ t '' H, A.ncard ≤ 3) (W : Drawing a b H r)
    (corners : ∀ i, ∃ p ∈ C, endPoint W i p) :
    (owned W (tiles r x y) ∩ nodes H t).Nonempty := by
  by_contra no
  let X := owned W (tiles r x y)
  obtain ⟨z,hz,_⟩ := fit.meet W 0
  have sub : X ⊆ vertices a b H :=
    (image_subset_range _ _).trans (endsInside a b H r W (by have := fit.low; have := fit.high; omega))
  obtain ⟨e,he,hi⟩ := Paper.S3.Flap.touch.mp (sub hz)
  have ha := tag_mem t he
  have inside : X ⊆ vertices a b (piece H t (t e)) := by
    apply (fit.connected W).closed (vertices a b (piece H t (t e))) hz (Paper.S3.Flap.touch.mpr ⟨e,⟨he,rfl⟩,hi⟩)
    rintro u hu hv _ _ ⟨f,hf,hj⟩
    exact (joined hj).2.vertex ⟨hf,d.unique ha hv (fun hm ↦ no ⟨u,hu,hm⟩) hf (joined hj).1⟩
  have hit (i : Fin 4) : (owned W (quarter r x y i) ∩ t e).Nonempty := by
    obtain ⟨p,hp,hq⟩ := fit.meet W i
    obtain ⟨c,hc,hc'⟩ := corners i
    exact d.meets ha (inside hp) (fit.quarterTied W i) hq
      ⟨c,fit.cornerIn W i hc',d.corners_nodes hc⟩
  choose f left right using fun i ↦ show ∃ z ∈ owned W (quarter r x y i), z ∈ t e from hit i
  let g : Fin 4 → t e := fun i ↦ ⟨f i,right i⟩
  have inj : Function.Injective g := fun i j eq ↦ by_contra fun ne ↦
    disjoint_iff_forall_ne.mp (quarter_disjoint W x y ne) (left i) (left j) (congrArg Subtype.val eq)
  have h := Nat.card_le_card_of_injective g inj
  rw [Nat.card_coe_set_eq,Nat.card_fin] at h
  have := small _ ha
  omega

def nodeGraph (H : Set E) (t : E → Set V) (S : Set V) : SimpleGraph S where
  Adj x y := neighboring H t x.val y.val
  symm := by
    constructor
    rintro x y ⟨A,ha,hx,hy,ne⟩
    exact ⟨A,ha,hy,hx,ne.symm⟩
  loopless := by
    constructor
    rintro x ⟨_,_,_,_,ne⟩
    exact ne rfl

lemma nodeTree {S : Set V} (non : S.Nonempty) (con : nodeConnected H t S) :
    ∃ T : SimpleGraph S, T.IsTree ∧ ∀ u v, T.Adj u v → neighboring H t u.val v.val := by
  let G := nodeGraph H t S
  have connected : G.Connected := by
    have : Nonempty S := non.to_subtype
    constructor
    intro x y
    let U := {u | ∃ h : u ∈ S, G.Reachable x ⟨u,h⟩}
    have hx : x.val ∈ U := ⟨x.2,SimpleGraph.Reachable.rfl⟩
    have eq := con (fun u ↦ if u ∈ U then 1 else 0) (by
      intro u hu v hv e
      have adj : G.Adj ⟨u,hu⟩ ⟨v,hv⟩ := e
      have h : u ∈ U ↔ v ∈ U := by
        constructor
        · rintro ⟨_,h⟩
          exact ⟨hv,h.trans adj.reachable⟩
        · rintro ⟨_,h⟩
          exact ⟨hu,h.trans adj.symm.reachable⟩
      simp [h]) _ x.2 _ y.2
    by_contra no
    have hy : y.val ∉ U := fun ⟨_,h⟩ ↦ no h
    simp [hx,hy] at eq
  obtain ⟨T,hT,tree⟩ := connected.exists_isTree_le
  exact ⟨T,tree,fun _ _ h ↦ hT h⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
