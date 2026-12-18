import GroupOptimization.CongruencySubmodular.RequestLists
import GroupOptimization.Minimization.Enumeration

/-!
# Enumerating bounded subsets

Insert the next vertex only in sets with spare capacity. Every nonempty
subset is first generated when its largest element is inserted.
-/

namespace GroupOptimization.CongruencySubmodular.Requests
open GroupSFM.Machine GroupSFM
variable {c : Calls} {p q : Code} {x : Value} {k m n h : ℕ}

def empty (p : Code) : Code := .tab p (op .lt right right)
def includeAt (p q : Code) : Code :=
  .tab (len p) (op .or (op .eq right (.comp left q)) (op .get (.comp left p) right))
def count (p : Code) : Code :=
  .loop (len p) (zero (len p)) (op .add (.comp right right)
    (.branch (op .get (.comp left p) (.comp right left))
      (.comp left (one (len p))) (.comp left (zero (len p)))))

def bounded (n h : ℕ) : ℕ → List (Finset (Fin n))
  | 0 => [∅]
  | i+1 =>
    let xs := bounded n h i
    if hi : i < n then xs ++ (xs.filter (fun s ↦ decide (s.card < h))).map (insert ⟨i,hi⟩)
    else xs

theorem members {s : Finset (Fin n)} (hk : k ≤ n) :
    s ∈ bounded n h k ↔ s.card ≤ h ∧ ∀ i ∈ s, i.val < k := by
  induction k generalizing s with
  | zero =>
    simp only [bounded,List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨_,e⟩
      exact Finset.eq_empty_of_forall_notMem fun i hi ↦ Nat.not_lt_zero _ (e i hi)
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    rw [bounded,dite_eq_left (show k < n from hk),List.mem_append,List.mem_map]
    constructor
    · rintro (hs | ⟨t,ht,rfl⟩)
      · obtain ⟨a,b⟩ := (ih (by omega)).mp hs
        exact ⟨a,fun j hj ↦ Nat.lt_succ_of_lt (b j hj)⟩
      · obtain ⟨ha,hb⟩ := List.mem_filter.mp ht
        refine ⟨(Finset.card_insert_le _ _).trans (of_decide_eq_true hb),?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with h|h
        · subst j; exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (((ih (by omega)).mp ha).2 _ h)
    · rintro ⟨hc,hs⟩
      have small (j) (hj : j ∈ s) (hne : j ≠ i) : j.val < k := by
        have := hs _ hj
        have : j.val ≠ k := fun e ↦ hne (Fin.ext e)
        omega
      by_cases hi : i ∈ s
      · have hlt : (s.erase i).card < h := (Finset.card_erase_lt_of_mem hi).trans_le hc
        refine Or.inr ⟨s.erase i,List.mem_filter.mpr ⟨(ih (by omega)).mpr
          ⟨hlt.le,?_⟩,decide_eq_true hlt⟩,Finset.insert_erase hi⟩
        exact fun j hj ↦ small j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
      · exact Or.inl ((ih (by omega)).mpr ⟨hc,fun j hj ↦ small j hj (by rintro rfl; contradiction)⟩)

theorem unique (hk : k ≤ n) : (bounded n h k).Nodup := by
  induction k with
  | zero => simp [bounded]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have small : k ≤ n := by omega
    have fresh (s) (hs : s ∈ bounded n h k) : i ∉ s :=
      fun hi ↦ Nat.lt_irrefl k (((members small).mp hs).2 i hi)
    rw [bounded,dite_eq_left (show k < n from hk),List.nodup_append]
    refine ⟨ih small,List.Nodup.map_on ?_ ((ih small).filter _),?_⟩
    · intro s hs t ht he
      have h' := congrArg (fun u : Finset (Fin n) ↦ u.erase i) he
      change (insert i s).erase i = (insert i t).erase i at h'
      simpa only [Finset.erase_insert (fresh s (List.mem_filter.mp hs).1),
        Finset.erase_insert (fresh t (List.mem_filter.mp ht).1)] using h'
    · rintro s hs _ ht rfl
      obtain ⟨t,_,e⟩ := List.mem_map.mp ht
      exact fresh _ hs (e ▸ Finset.mem_insert_self _ _)

def extend (h i xs : Code) : Code :=
  cat xs (collect xs
    (.branch (op .lt (count right) (.comp left h))
      (single (one (len right)) (includeAt right (.comp left i)))
      (nil (len right))))

def generate : Code :=
  .loop left (single (one left) (empty left))
    (extend (.comp left right) (.comp right left) (.comp right right))

end GroupOptimization.CongruencySubmodular.Requests
