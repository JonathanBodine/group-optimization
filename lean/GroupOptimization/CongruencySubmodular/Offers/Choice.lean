import GroupOptimization.CongruencySubmodular.Data.TableOracle
import GroupOptimization.IP.ShortSum

namespace GroupOptimization.CongruencySubmodular.Offers

abbrev Bid (α : Type) := Option (α × ℚ)

variable {α : Type}

def merge : Bid α → Bid α → Bid α
  | none,b => b
  | some a,none => some a
  | some a,some b => if a.2 ≤ b.2 then some a else some b

def best (xs : List (Bid α)) := xs.foldr merge none

theorem source (a b : Bid α) : merge a b = a ∨ merge a b = b := by
  cases a <;> cases b <;> simp only [merge] <;> grind

theorem best_mem {xs : List (Bid α)} {a} (h : best xs = some a) : some a ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    change merge x (best xs) = some a at h
    rcases source x (best xs) with he|he
    · exact List.mem_cons.mpr (Or.inl (h.symm.trans he))
    · exact List.mem_cons.mpr (Or.inr (ih (he.symm.trans h)))

theorem best_le {xs : List (Bid α)} {a} (h : some a ∈ xs) :
    ∃ b, best xs = some b ∧ b.2 ≤ a.2 := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    change ∃ b, merge x (best xs) = some b ∧ _
    rcases List.mem_cons.mp h with e|h
    · subst x
      cases best xs with
      | none => exact ⟨_,rfl,le_rfl⟩
      | some b =>
        rw [merge]
        split
        · exact ⟨_,rfl,le_rfl⟩
        · exact ⟨_,rfl,le_of_not_ge ‹_›⟩
    · obtain ⟨b,hb,hle⟩ := ih h
      rw [hb]
      cases x with
      | none => exact ⟨_,rfl,hle⟩
      | some x =>
        rw [merge]
        split
        · exact ⟨_,rfl,le_trans ‹_› hle⟩
        · exact ⟨_,rfl,hle⟩

variable {G : Type} {n k d : ℕ}

abbrev Plan (G : Type) (k : ℕ) := Fin k → Option G

def set (g : G) (j : Fin k) (P : Plan G k) : Plan G k :=
  fun i ↦ if i = j then some g else P i

def plans (g : List G) (k : ℕ) : ℕ → List (Plan G k)
  | 0 => [fun _ ↦ none]
  | m+1 =>
    let prev := plans g k m
    prev ++ ((g ×ˢ List.finRange k) ×ˢ prev).map fun a ↦ set a.1.1 a.1.2 a.2

theorem plan_mem (g : List G) (all : ∀ a, a ∈ g) (v : Fin k → G) {I : Finset (Fin k)}
    {m : ℕ} (h : I.card ≤ m) :
    (fun j ↦ if j ∈ I then some (v j) else none) ∈ plans g k m := by
  induction m generalizing I with
  | zero =>
    have := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simp [this,plans]
  | succ m ih =>
    rw [plans,List.mem_append]
    rcases I.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · exact Or.inl (ih (by simp))
    · refine Or.inr (List.mem_map.mpr ⟨((v j,j),_),List.mem_product.mpr
        ⟨List.mem_product.mpr ⟨all _,by simp⟩,ih (I := I.erase j) ?_⟩,?_⟩)
      · rw [Finset.card_erase_of_mem hj]; omega
      · funext i
        by_cases he : i = j
        · subst i
          simp [set,hj]
        · simp [set,he]

open Tables

variable [DecidableEq G]

def permit (a : Option G) (g : G) := a = none ∨ a = some g

instance (a : Option G) (g : G) : Decidable (permit a g) := by unfold permit; infer_instance

def filterOne (a : Option G) (b : G × ℚ) : Bid G := if permit a b.1 then some b else none

def atRow (a : Option G) (pat : Fin d → ℕ) (s : Row G ℚ d) : Bid G :=
  if s.lengths = pat then best (((s.defaultLabel,0)::s.others).map (filterOne a)) else none

def offer (X : Finset (Fin n)) (T : Table (Fin n) G ℚ d) (a : Option G) : Bid G :=
  best (T.rows.map (atRow a (T.pattern X)))

variable {X : Finset (Fin n)} {T : Table (Fin n) G ℚ d} {a : Option G} {b : G × ℚ}

theorem offer_sound (h : offer X T a = some b) : T.Offers X b ∧ permit a b.1 := by
  obtain ⟨s,hs,he⟩ := List.mem_map.mp (best_mem h)
  unfold atRow at he
  split at he
  next eq =>
    obtain ⟨u,hu,hh⟩ := List.mem_map.mp (best_mem he)
    unfold filterOne at hh
    split at hh
    next hp =>
      obtain rfl := Option.some.inj hh
      exact ⟨⟨s,hs,eq,hu⟩,hp⟩
    next => contradiction
  next => contradiction

theorem offer_le (h : T.Offers X b) (hp : permit a b.1) :
    ∃ u, offer X T a = some u ∧ u.2 ≤ b.2 := by
  obtain ⟨s,hs,eq,mem⟩ := h
  obtain ⟨u,hu,hle⟩ := best_le (xs := ((s.defaultLabel,0)::s.others).map (filterOne a))
    (a := b) (List.mem_map.mpr ⟨b,mem,ite_eq_left hp⟩)
  obtain ⟨v,hv,hc⟩ := best_le (xs := T.rows.map (atRow a (T.pattern X))) (a := u)
    (List.mem_map.mpr ⟨s,hs,by rw [atRow,ite_eq_left eq,hu]⟩)
  exact ⟨v,hv,hc.trans hle⟩

variable [AddCommGroup G] [Fintype G]

def chosen (X : Finset (Fin n)) (T : Fin k → Table (Fin n) G ℚ d) (P : Plan G k) :=
  fun i ↦ (offer X (T i) (P i)).getD (0,0)

/-- It is sufficient to prescribe labels at fewer than the group order many tables.
At every remaining table the cheapest unrestricted offer can be used. -/
theorem compress (g : List G) (all : ∀ a, a ∈ g)
    {T : Fin k → Table (Fin n) G ℚ d} (w : Choices G ℚ k) (hw : ∀ i, (T i).Offers X (w i)) :
    ∃ P ∈ plans g k (Fintype.card G),
      (∀ i, (offer X (T i) (P i)).isSome = true) ∧
      (∑ i, (chosen X T P i).1) = (∑ i, (w i).1) ∧ penalties (chosen X T P) ≤ penalties w := by
  choose u hu hle using fun i ↦ offer_le (hw i) (a := none) (Or.inl rfl)
  obtain ⟨I,_,he,hc⟩ := IP.short_subsum (fun i ↦ (w i).1 - (u i).1) Finset.univ
  let P : Plan G k := fun j ↦ if j ∈ I then some (w j).1 else none
  refine ⟨P,plan_mem g all (fun j ↦ (w j).1) hc.le,?_⟩
  have hp (i) : permit (P i) (w i).1 := by unfold P permit; split <;> simp
  choose b hb hcost using fun i ↦ offer_le (hw i) (hp i)
  have eq (i) : chosen X T P i = b i := by simp [chosen,hb]
  have hd (i) : (chosen X T P i).1 - (u i).1 = if i ∈ I then (w i).1 - (u i).1 else 0 := by
    by_cases h : i ∈ I
    · have p := (offer_sound (hb i)).2
      simp only [permit,P,ite_eq_left h,reduceCtorEq,false_or,Option.some.injEq] at p
      rw [eq,p,ite_eq_left h]
    · simp [chosen,P,h,hu]
  refine ⟨fun i ↦ by simp [hb],?_,Finset.sum_le_sum fun i _ ↦ (eq i) ▸ hcost i⟩
  suffices (∑ i, (chosen X T P i).1) - (∑ i, (u i).1) =
      (∑ i, (w i).1) - (∑ i, (u i).1) by exact sub_left_injective this
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  simp_rw [hd]
  simpa using he

end GroupOptimization.CongruencySubmodular.Offers
