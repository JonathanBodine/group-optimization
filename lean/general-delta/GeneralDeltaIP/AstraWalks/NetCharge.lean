import GeneralDeltaIP.AstraWalks.NetLayout
import GeneralDeltaIP.AstraWalks.Orderly
import GeneralDeltaIP.AstraWalks.Visits

/-! # Charging every crossing edge of a tour to a connector or a covering vertex -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Tour

variable {S : Finset I} {T : Tour f S} {C : Series} {m i j k : ℕ} {R : ℕ → Bool}
  {L : Tracks} {X Y : Finset ℕ}


def charge (T : Tour f S) : Fin S.card ⊕ V → Finset I
  | .inl i => {T.edge i, T.edge (i.val-1)}
  | .inr v => S.filter (fun e ↦ (f e).tail.1 = v ∨ (f e).head.1 = v)

variable {g : Fin S.card ⊕ V → ℕ} {H : Set (Fin S.card ⊕ V)}

private theorem check (h : TrackNet.covers (T.auxGraph L) {x | g x < k} H)
    {x y} (p : T.auxGraph L x y) (q : T.auxGraph L y x) (u : x ∉ H) (v : y ∉ H) :
    g x < k ↔ g y < k := by
  constructor
  · exact fun a ↦ by_contra fun b ↦ (h _ a _ b p).elim u v
  exact fun a ↦ by_contra fun b ↦ (h _ a _ b q).elim v u

private theorem detects [Fintype V] (l : Layout S.card L)
    (h : TrackNet.covers (T.auxGraph L) {x | g x < k} H) (lt : i < S.card)
    (m : T.edge i ∈ S) (x : crosses (g ∘ Sum.inr) k (f (T.edge i))) :
    T.edge i ∈ L.image (fun A ↦ T.edge (high A)) ∪ H.toFinset.biUnion T.charge := by
  obtain ⟨A,mA,a⟩ := l.cover i lt
  rcases (sandwich a).2.eq_or_lt with eq|before
  · exact mem_union_left _ (mem_image.mpr ⟨A,mA,congrArg T.edge eq.symm⟩)
  refine mem_union_right _ (by_contra fun no ↦ ?_)
  have n (v) (t : T.edge i ∈ T.charge v) : v ∉ H :=
    fun hit ↦ no (mem_biUnion.mpr ⟨v,Set.mem_toFinset.mpr hit,t⟩)
  obtain ⟨ne,sub,int⟩ := l.ok A mA
  have b := int _ a _ (first_last ne).2 (i+1) (Nat.le_succ _) before
  let r : Fin S.card := ⟨i,lt⟩
  let s : Fin S.card := ⟨i+1,mem_range.mp (sub b)⟩
  have nr := n (.inl r) (mem_insert_self ..)
  have ns := n (.inl s) (by simp [charge,s])
  have nx : Sum.inr (T.x i).1 ∉ H := n _ (mem_filter.mpr ⟨m,by
    rcases tips (T.arc i lt) with ⟨u,_⟩|⟨u,_⟩ <;> simp [u]⟩)
  have ny : Sum.inr (T.x (i+1)).1 ∉ H := n _ (mem_filter.mpr ⟨m,by
    rcases tips (T.arc i lt) with ⟨_,u⟩|⟨_,u⟩ <;> simp [u]⟩)
  have left := check (x := .inr (T.x i).1) (y := .inl r) h ⟨⟨A,mA,a⟩,rfl⟩ ⟨⟨A,mA,a⟩,rfl⟩ nx nr
  have mid := check (x := .inl r) (y := .inl s) h ⟨.inl rfl,A,mA,a,b⟩ ⟨.inr rfl,A,mA,b,a⟩ nr ns
  have right := check (x := .inl s) (y := .inr (T.x (i+1)).1) h ⟨⟨A,mA,b⟩,rfl⟩ ⟨⟨A,mA,b⟩,rfl⟩ ns ny
  have e := (left.trans mid).trans right
  apply x
  rcases tips (T.arc i lt) with ⟨u,v⟩|⟨u,v⟩
  · rw [u,v] at e
    exact e
  rw [u,v] at e
  exact e.symm

theorem width_of_layout [Fintype V] (l : Layout S.card L)
    (size : ∀ v, (T.charge v).card ≤ 4*a) {c : ℕ} (layout : TrackNet.layout (T.auxGraph L) c g) :
    Width f S (g ∘ Sum.inr) (L.card+4*a*c) := by
  refine ⟨layout.1.comp Sum.inr_injective,fun k ↦ ?_⟩
  obtain ⟨H,small,cov⟩ := layout.2 k
  let A := L.image (fun X ↦ T.edge (high X))
  let B := H.toFinset.biUnion T.charge
  have count : B.card ≤ 4*a*c := by
    rw [mul_comm]
    exact (card_biUnion_le_card_mul _ _ _ (fun v _ ↦ size v)).trans
      (Nat.mul_le_mul_right _ (by simpa only [Set.toFinset_card,Set.fintypeCard_eq_ncard] using small))
  refine (card_le_card ?_).trans ((card_union_le A B).trans (Nat.add_le_add card_image_le count))
  intro e m
  obtain ⟨u,x⟩ := mem_filter.mp m
  obtain ⟨i,t,rfl⟩ := mem_image.mp (T.covers.symm.subset u)
  exact detects l cov (mem_range.mp t) u x

theorem upTo_mono (b : ℕ → ℕ) : Monotone (upTo b) := by
  intro i j le
  induction le with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_right ..)

theorem component_order [Fintype V] (T : Tour f S) (pos : 1 ≤ a) (w : FewWords f a)
    (h : FewCycles f q) (zero : Word f S) : ∃ r, Width f S r (componentWidth a q) := by
  obtain ⟨L,o,small⟩ := (orderlyContacts.2 T a q w h).1
  obtain ⟨M,_,m,n,r⟩ := parallelReturns T a L w o
  have limit : M.card ≤ tracksBound a q := n.trans (upTo_bound (fun k ↦ bound a k (listSize a-2)) small)
  obtain ⟨g,layout⟩ := netLayout m r
  have size (v) : (T.charge v).card ≤ 4*a := by
    cases v with
    | inl i =>
      exact (card_insert_le ..).trans (by rw [card_singleton]; omega)
    | inr v => exact (T.loads w zero v).2
  have good := width_of_layout m.layout size layout
  refine ⟨_,good.1,fun t ↦ (good.2 t).trans ?_⟩
  apply Nat.add_le_add limit
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul limit
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  exact upTo_mono _ limit

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
