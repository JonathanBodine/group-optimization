import GeneralDeltaChallenges.AstraWalksWidth
import GeneralDeltaIP.AstraWalks.Linkage
import GeneralDeltaIP.Paper3.Layout

/-! # Realizing the auxiliary track layout on the finite position graph -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


theorem upTo_bound (w : ℕ → ℕ) {i j} (le : i ≤ j) : w i ≤ upTo w j := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero le; exact le_rfl
  | succ j ih =>
    rw [upTo]
    rcases le.eq_or_lt with e|t
    · rw [e]; exact le_max_left ..
    exact le_max_of_le_right (ih (Nat.le_of_lt_succ t))

namespace Tour

open TrackNet Paper.S3

variable {S : Finset I} {T : Tour f S} {L : Tracks} {n : ℕ}

def embed : Fin n ⊕ V → ℕ ⊕ V := Sum.map Fin.val id

theorem embed_inj : Function.Injective (embed (n := n) (V := V)) := by
  rintro (i|i) (j|j) <;> simp [embed,Fin.val_inj]

def auxGraph (T : Tour f S) (L : Tracks) (u v : Fin S.card ⊕ V) := T.Net L (embed u) (embed v)

namespace OnTracks

variable (l : Layout n L)

def span (X : ↥L) := high X - low X

def pos (l : Layout n L) (X : ↥L) (j : Fin (span X+1)) : Fin n :=
  ⟨low X + j.val,by
    have endp := (first_last (l.ok _ X.2).1).2
    have h := (sandwich endp).1
    have lt := mem_range.mp ((l.ok _ X.2).2.1 endp)
    have := j.isLt
    unfold span at this
    omega⟩

def path (V : Type) (l : Layout n L) (X : ↥L) (j : Fin (span X+1)) : Fin n ⊕ V :=
  .inl (pos l X j)

theorem inside (X : ↥L) (j : Fin (span X+1)) : (pos l X j).val ∈ X.val := by
  obtain ⟨ne,_,a⟩ := l.ok _ X.2
  obtain ⟨x,y⟩ := first_last ne
  have h := (sandwich y).1
  have := j.isLt
  unfold span at this
  exact a _ x _ y _ (Nat.le_add_right _ _) (by dsimp [pos]; omega)

theorem covers (X : ↥L) {i : Fin n} (m : i.val ∈ X.val) :
    Sum.inl (β := V) i ∈ Set.range (path V l X) := by
  obtain ⟨a,b⟩ := sandwich m
  exact ⟨⟨i.val-low X,by unfold span; omega⟩,congrArg Sum.inl (Fin.ext (Nat.add_sub_of_le a))⟩

def subfamily (U : Set ↥L) := L.filter fun X ↦ ∃ m : X ∈ L, (⟨X,m⟩ : ↥L) ∈ U

theorem keep {U : Set ↥L} {i : Fin n} (e : retained (path V l) U (.inl i))
    {X : Finset ℕ} (m : X ∈ L) (u : i.val ∈ X) : X ∈ subfamily U :=
  mem_filter.mpr ⟨m,m,e _ (covers l ⟨X,m⟩ u)⟩

theorem maps (T : Tour f S) (l : Layout S.card L) {U : Set ↥L} {u v}
    (h : restrictedGraph (T.auxGraph L) (path V l) U u v) :
    T.Net (subfamily U) (embed u) (embed v) := by
  obtain ⟨a,b,c⟩ := h
  cases u <;> cases v <;> simp only [auxGraph,embed,Sum.map_inl,Sum.map_inr,Net] at a ⊢
  · obtain ⟨q,X,x,u,v⟩ := a
    exact ⟨q,X,keep _ b x u,u,v⟩
  · obtain ⟨⟨X,x,u⟩,t⟩ := a
    exact ⟨⟨X,keep _ b x u,u⟩,t⟩
  · obtain ⟨⟨X,x,u⟩,t⟩ := a
    exact ⟨⟨X,keep _ c x u,u⟩,t⟩

theorem liftPack (T : Tour f S) (l : Layout S.card L) (U : Set ↥L) (X : ↥L)
    (z : ℕ) {k : ℕ} {D : Fin k → Set (Fin S.card ⊕ V)}
    (p : TrackNet.pack (restrictedGraph (T.auxGraph L) (path V l) U) (early (path V l X) z)
      (late (path V l X) z) D) :
    TrackNet.pack (T.Net (subfamily U)) (before V X.val (low X+z)) (after V X.val (low X+z))
      (fun j ↦ embed '' D j) := by
  constructor
  · intro i j n
    refine Set.disjoint_left.mpr fun _ x y ↦ ?_
    obtain ⟨u,a,rfl⟩ := x
    obtain ⟨v,b,e⟩ := y
    exact Set.disjoint_left.mp (p.1 n) a ((embed_inj e) ▸ b)
  intro j
  obtain ⟨_,⟨a,rfl,u⟩,_,⟨b,rfl,v⟩,x,y,h⟩ := p.2 j
  refine ⟨_,⟨_,inside l X a,Nat.add_lt_add_left u _,rfl⟩,_,⟨_,inside l X b,Nat.add_le_add_left v _,rfl⟩,
    Set.mem_image_of_mem _ x,Set.mem_image_of_mem _ y,?_⟩
  exact Relation.ReflTransGen.lift embed (fun _ _ e ↦
    ⟨Set.mem_image_of_mem _ e.1,Set.mem_image_of_mem _ e.2.1,maps T l e.2.2⟩) _ _ h

end OnTracks

open OnTracks

theorem netLayout [Fintype V] (o : T.Orderly L) {c : ℕ} (h : T.FewReturns L c) :
    ∃ g, TrackNet.layout (T.auxGraph L) (L.card*(2*upTo (pathBound c) L.card+1)) g := by
  have l := o.layout
  rw [← Fintype.card_coe L]
  apply Paper.S3.trackLayout _ (span (L := L)) (path V l)
  · rintro (i|i) (j|j) e <;> simp only [auxGraph,embed,Sum.map_inl,Sum.map_inr,Net] at e
    · obtain ⟨_,X,x,u,_⟩ := e
      exact ⟨⟨X,x⟩,.inl (OnTracks.covers _ _ u)⟩
    · obtain ⟨⟨X,x,u⟩,_⟩ := e
      exact ⟨⟨X,x⟩,.inl (OnTracks.covers _ _ u)⟩
    · obtain ⟨⟨X,x,u⟩,_⟩ := e
      exact ⟨⟨X,x⟩,.inr (OnTracks.covers _ _ u)⟩
  intro U X x z k D p
  have sub : subfamily U ⊆ L := filter_subset ..
  have mem : X.val ∈ subfamily U := mem_filter.mpr ⟨X.2,X.2,x⟩
  exact (linkageBound T L c o h _ sub _ mem _ _ (liftPack T l U X z p)).trans
    (upTo_bound _ (by simpa using card_le_card sub))

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
