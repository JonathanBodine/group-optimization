import GeneralDeltaChallenges.AstraDiskWidth
import GeneralDeltaIP.TraversalWidth.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # Monochromatic and mixed traversals of a prefix cut -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations WallGraph Traversal Linkage Set
open scoped Classical

variable {E V : Type} {a b : E → V} {X : Set E} {A B S D : Set V}
  {P L : Set (Set V)} {w : ℕ}


def SingleColor (a b : E → V) (X : Set E) (A B S : Set V) :=
  ∃ Q ⊆ S, Tied a b X Q ∧ meets A Q ∧ meets B Q

def Still (a b : E → V) (X : Set E) (S : Set V) (f : Bits V) :=
  ∀ u ∈ S, ∀ v ∈ S, Adj a b X u v → f u = f v

lemma colorObstruction (h : ¬ SingleColor a b X A B S) :
    ∃ f : Bits V, Still a b X S f ∧ (∀ u ∈ A ∩ S, f u = 0) ∧ ∀ u ∈ B ∩ S, f u = 1 := by
  let K := {u | ∃ Q ⊆ S, Tied a b X Q ∧ meets B Q ∧ u ∈ Q}
  have step (i j : V) (hj : j ∈ S) (he : Adj a b X i j) (hi : i ∈ K) : j ∈ K := by
    obtain ⟨Q,hs,ht,⟨t,hb,hq⟩,hi⟩ := hi
    exact ⟨insert j Q,insert_subset hj hs,ht.adjoin hi he,⟨t,hb,Or.inr hq⟩,Or.inl rfl⟩
  refine ⟨fun u ↦ if u ∈ K then 1 else 0,?_,?_,?_⟩
  · intro u hu v hv e
    have he : u ∈ K ↔ v ∈ K := ⟨step _ _ hv e,step _ _ hu e.flip⟩
    simp [he]
  · intro u hu
    apply ite_eq_right
    rintro ⟨Q,hs,ht,hm,hu'⟩
    exact h ⟨Q,hs,ht,⟨u,hu.1,hu'⟩,hm⟩
  · intro u hu
    apply ite_eq_left
    refine ⟨{u},singleton_subset_iff.mpr hu.2,?_,⟨u,hu.1,rfl⟩,rfl⟩
    intro _ _ i hi j hj
    rw [show i = u from hi,show j = u from hj]

lemma carrierOfColor (hit : ∀ S, crosses a b A B S → ∀ Y ∈ L, meets Y S)
    (h : SingleColor a b X A B S) : carrier a b X L D := by
  obtain ⟨Q,_,ht,ha,hb⟩ := h
  obtain ⟨u,_,hu⟩ := ha
  refine ⟨u,fun Y hy _ ↦ ?_⟩
  obtain ⟨v,hv,hv'⟩ := hit Q ⟨ht.more (subset_univ _),⟨u,by assumption,hu⟩,hb⟩ Y hy
  refine ⟨v,hv,fun f hf ↦ ht f ?_ _ hu _ hv'⟩
  rintro _ _ _ _ ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact hf _ he
  · exact (hf _ he).symm

lemma firstColor [Fintype E] (hd : Disjoint A B) (hp : paths a b A B P) (hn : P.Nonempty)
    (h : linearWidth (graph a b) ≤ w) :
    ∃ X S, orderCut a b X ≤ w ∧ S ∈ P ∧ SingleColor a b X A B S ∧
      ∀ T ∈ P, T ≠ S → ¬ SingleColor a b X A B T := by
  obtain ⟨ord,low⟩ := (linearWidthProperties (graph a b)).1
  let R := fun n : ℕ ↦ {e | (ord e).val < n}
  have hex : ∃ n, ∃ S ∈ P, SingleColor a b (R n) A B S := by
    obtain ⟨S,hS⟩ := hn
    have hs := hp.2 S hS
    exact ⟨Fintype.card E,S,hS,S,Subset.rfl,
      (show Tied a b univ S from hs.1).more (fun e _ ↦ (ord e).isLt),hs.2⟩
  obtain ⟨S,hs,hS⟩ := Nat.find_spec hex
  have start (T) (ht : T ∈ P) (hc : SingleColor a b (R (Nat.find hex)) A B T) :
      ∃ e, (ord e).val + 1 = Nat.find hex ∧ a e ∈ T := by
    obtain ⟨Q,sub,tied,⟨u,hu,uq⟩,⟨v,hv,vq⟩⟩ := hc
    have ne : u ≠ v := disjoint_iff_forall_ne.mp hd hu hv
    by_contra! no
    have positive : 0 < Nat.find hex := by
      by_contra! hz
      have eq := tied (fun t ↦ if t = u then 1 else 0) (by
        rintro i _ j _ ⟨e,he,_⟩
        change (ord e).val < _ at he
        omega) u uq v vq
      simp [ne.symm] at eq
    apply Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    refine ⟨T,ht,Q,sub,?_,⟨u,hu,uq⟩,⟨v,hv,vq⟩⟩
    intro f hf
    apply tied f
    rintro i hi j hj ⟨e,he,hij⟩
    have mem : a e ∈ T := by
      rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact sub (by assumption)
    exact hf i hi j hj ⟨e,by
      change (ord e).val < _ at he ⊢
      have := mt (no e) (not_not.mpr mem)
      omega,hij⟩
  obtain ⟨e,he,he'⟩ := start _ hs hS
  refine ⟨_,S,(low _).trans h,hs,hS,fun T ht ne hc ↦ ?_⟩
  obtain ⟨f,hf,hf'⟩ := start _ ht hc
  have eq : f = e := ord.injective (Fin.ext (Nat.succ.inj (hf.trans he.symm)))
  exact disjoint_left.mp (hp.1 ht hs ne) hf' (eq.symm ▸ he')

end GroupOptimization.GeneralDeltaIP.Astra.Disk
