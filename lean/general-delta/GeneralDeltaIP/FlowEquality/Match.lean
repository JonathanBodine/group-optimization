import GeneralDeltaChallenges.FlowEqualityMatch

/-! # A matching gives a binary open word -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Wick Finset
open scoped Classical

variable {K V I G : Type} [AddCommGroup G] {w : ℕ} {f : I → Dart V}
  {γ : I → G} {τ : Terminals V w}

private abbrev Load (V : Type) := (V → ℤ) × (Bool → ℕ)
private def unitSide (d b : Bool) := if d = b then 1 else 0
private def weight : Label w K V → Load V
  | .inl (d,_) => (0,unitSide d)
  | .inr x => (atom x,0)

private def phys (f : I → Dart V) (i : I) : Load V := (Values f i,0)
private def port (τ : Terminals V w) (z : Port w) : Load V := (-atom (τ z),unitSide z.1)

private lemma opposite (x : State V) : atom (mate x) = -atom x := by
  obtain ⟨u,b⟩ := x
  ext v
  cases b <;> by_cases h : v = u <;> simp [mate,atom,sgn,h]

private lemma classify {x y : Label w K V} {g : G} (b : Bond f γ τ x y g) :
    (weight x + weight y = 0 ∧ g = 0) ∨
    (∃ i, weight x + weight y = phys f i ∧ g = γ i ∧
      (.inr (f i).tail = x ∨ .inr (f i).tail = y)) ∨
    (∃ z, weight x + weight y = port τ z ∧ g = 0 ∧
      (.inr (mate (τ z)) = x ∨ .inr (mate (τ z)) = y)) := by
  induction b with
  | stay x => exact Or.inl ⟨by simp [weight,opposite],rfl⟩
  | step i =>
    exact Or.inr (Or.inl ⟨i,by simp [weight,phys,Values,Dart.val,opposite,sub_eq_add_neg],
      rfl,Or.inl rfl⟩)
  | hole d v i => exact Or.inr (Or.inr ⟨(d,i),by simp [weight,port,opposite],rfl,Or.inr rfl⟩)
  | flip _ ih =>
    rw [add_comm]
    exact ih.imp_right (fun h ↦ h.imp (fun ⟨i,a,b,c⟩ ↦ ⟨i,a,b,c.symm⟩)
      (fun ⟨i,a,b,c⟩ ↦ ⟨i,a,b,c.symm⟩))

private lemma paired {L : List (Label w K V)} {g : G} (r : Paired (Bond f γ τ) L g)
    (single : ∀ x : State V, L.count (.inr x) ≤ 1) :
    ∃ (E : Finset I) (P : Finset (Port w)),
      (∀ i ∈ E, .inr (f i).tail ∈ L) ∧ (∀ z ∈ P, .inr (mate (τ z)) ∈ L) ∧
      (L.map weight).sum = (∑ i ∈ E, phys f i) + (∑ z ∈ P, port τ z) ∧
      (∑ i ∈ E, γ i) = g := by
  induction r with
  | nil => exact ⟨∅,∅,by simp⟩
  | @pair x y L M a b edge _ ih =>
    have h (v : State V) := single v
    simp only [List.count_cons,List.count_append,beq_iff_eq] at h
    have safe (v : State V) : (L ++ M).count (Sum.inr v) ≤ 1 := by
      rw [List.count_append]
      have := h v
      omega
    have fresh (v : State V) (e : .inr v = x ∨ .inr v = y) : Sum.inr v ∉ L ++ M := by
      intro t
      have pos := List.count_pos_iff.mpr t
      rw [List.count_append] at pos
      rcases e with rfl|rfl <;> have := h v <;> simp at this <;> omega
    have old {z} (hz : z ∈ L ++ M) : z ∈ x :: (L ++ y :: M) := by
      simp at hz ⊢
      tauto
    have inL {z} (hz : z = x ∨ z = y) : z ∈ x :: (L ++ y :: M) := by
      simp
      tauto
    obtain ⟨E,P,u,v,wt,gn⟩ := ih safe
    have eq : ((x :: (L ++ y :: M)).map weight).sum =
        weight x + weight y + ((∑ i ∈ E, phys f i) + (∑ z ∈ P, port τ z)) := by
      rw [← wt]
      simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append]
      abel
    rcases classify edge with ⟨c,rfl⟩ | ⟨i,c,rfl,t⟩ | ⟨z,c,rfl,t⟩
    · exact ⟨E,P,fun j hj ↦ old (u j hj),fun j hj ↦ old (v j hj),
        by rw [eq,c,zero_add],by rw [gn,zero_add]⟩
    · have hi : i ∉ E := fun m ↦ fresh _ t (u i m)
      refine ⟨insert i E,P,?_,fun j hj ↦ old (v j hj),?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|m
        · exact inL t
        · exact old (u j m)
      · rw [eq,c,sum_insert hi,add_assoc]
      · rw [sum_insert hi,gn]
    · have hz : z ∉ P := fun m ↦ fresh _ t (v z m)
      refine ⟨E,insert z P,fun j hj ↦ old (u j hj),?_,?_,by rw [gn,zero_add]⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|m
        · exact inL t
        · exact old (v j m)
      · rw [eq,c,sum_insert hz]
        abel

@[simp] lemma states_mem (L : List V) (x : State V) : x ∈ states L ↔ x.1 ∈ L := by
  obtain ⟨v,b⟩ := x
  cases b <;> simp [states]

lemma states_nodup {L : List V} (nd : L.Nodup) : (states L).Nodup := by
  induction L with
  | nil => simp [states]
  | cons v L ih =>
    have ⟨no,tail⟩ := List.nodup_cons.mp nd
    change ((v,true) :: (v,false) :: states L).Nodup
    simp [no,ih tail]

private lemma once (M : List (Probe w K)) {L : List V} (nd : L.Nodup) (x : State V) :
    (M.map Sum.inl ++ (states L).map Sum.inr).count (Sum.inr x) ≤ 1 := by
  have no : (M.map Sum.inl).count (Sum.inr x) = 0 := List.count_eq_zero_of_not_mem (by simp)
  rw [List.count_append,no,zero_add]
  exact List.nodup_iff_count_le_one.mp ((states_nodup nd).map Sum.inr_injective) _

private lemma load (L : List V) (M : List (Probe w K)) :
    ((M.map Sum.inl ++ (states L).map Sum.inr).map weight).sum =
      ((0 : V → ℤ),fun d ↦ (M.filter (fun z ↦ z.1 == d)).length) := by
  induction L with
  | nil =>
    induction M with
    | nil => rfl
    | cons z M ih =>
      rw [List.map_cons,List.cons_append,List.map_cons,List.sum_cons,ih]
      obtain ⟨b,v⟩ := z
      ext d
      · simp [weight]
      · cases b <;> cases d <;> simp [weight,unitSide,add_comm]
  | cons v L ih =>
    change ((M.map Sum.inl ++ (Sum.inr (v,true) :: Sum.inr (v,false) ::
      (states L).map Sum.inr)).map weight).sum = _
    rw [← ih]
    have op : atom (v,false) = -atom (v,true) := opposite (v,true)
    simp [weight,op]
    ext <;> simp

theorem matchPort : MatchPort := by
  intro K V I G _ w h f γ τ L M g nd test len pair
  obtain ⟨E,P,_,_,wt,gn⟩ := paired pair (once M nd)
  rw [load] at wt
  have value := congrArg Prod.fst wt
  simp [phys,port,Prod.fst_sum] at value
  have count (d : Bool) := congrArg (fun z ↦ z.2 d) wt
  have trueCount := count true
  have falseCount := count false
  simp [phys,port,unitSide,Prod.snd_sum,Finset.sum_apply] at trueCount falseCount
  have size := card_filter_add_card_filter_not (s := P) (fun z ↦ z.1)
  have bound (N : List (Probe w K)) : (N.filter Prod.fst).length + (N.filter (fun x ↦ !x.1)).length = N.length := by
    induction N with
    | nil => rfl
    | cons z N ih => obtain ⟨b,v⟩ := z; cases b <;> simp <;> omega
  have sm := bound M
  unfold Test at test
  simp at size
  have equality := trueCount.symm.trans (test.trans falseCount)
  have size' := (congrArg₂ (· + ·) trueCount falseCount).symm.trans sm
  exact ⟨E,P,by simp; exact equality,by rw [← size]; exact size'.le.trans len,by exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using value.symm),gn⟩

end GroupOptimization.GeneralDeltaIP.Flow.Equality
