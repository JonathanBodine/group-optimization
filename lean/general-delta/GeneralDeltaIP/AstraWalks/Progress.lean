import GroupOptimization.Minimization.Selection
import GeneralDeltaIP.AstraWalks.Prefixes

/-! # A reachability oracle for extending prefixes of optimal width -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}



namespace Search

open Relation
variable {n m w : ℕ} {F : Fin m → Dart (Fin n)}


variable {S T : Finset (Fin n)}

def arc (F : Fin m → Dart (Fin n)) (w : ℕ)
    (i j : Fin (options F w).length) : Prop :=
  let s := (options F w).get i
  let t := (options F w).get j
  s ⊆ t ∧ t.card = s.card+1 ∧ (boundary F t).card ≤ w

def live (F : Fin m → Dart (Fin n)) (w : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ i j, (options F w).get i = S ∧ (options F w).get j = univ ∧
    ReflTransGen (arc F w) i j

theorem step_live (m : S ∈ options F w) (s : S ⊆ T) (c : T.card = S.card+1)
    (b : (boundary F T).card ≤ w) (h : live F w T) : live F w S := by
  obtain ⟨i,e⟩ := List.mem_iff_get.mp m
  obtain ⟨j,k,d,u,r⟩ := h
  exact ⟨i,k,e,u,r.head (by simpa only [arc,e,d] using And.intro s (And.intro c b))⟩

theorem begin_live {r : Fin n → ℕ} (h : Width F univ r w) : live F w ∅ := by
  suffices ∀ S ∈ options F w, (∀ x ∈ S, ∀ y, score F r y ≤ score F r x → y ∈ S) →
      live F w S by
    exact this _ (by simp [options]) (by simp)
  intro S
  · intro m downwards
    suffices ∀ k, n - S.card = k → live F w S from this _ rfl
    intro k
    induction k generalizing S with
    | zero =>
      intro size
      have e := eq_univ_of_card S (show S.card = Fintype.card (Fin n) by
        rw [Fintype.card_fin]
        have l := card_le_univ S
        rw [Fintype.card_fin] at l
        omega)
      obtain ⟨i,g⟩ := List.mem_iff_get.mp m
      exact ⟨i,i,g,g.trans e,.refl⟩
    | succ k ih =>
      intro size
      have ne : (univ \ S).Nonempty := by
        apply card_pos.mp
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
        omega
      obtain ⟨v,mv,mn⟩ := exists_min_image _ (score F r) ne
      have miss := (mem_sdiff.mp mv).2
      have sub : S ⊆ down F r v := by
        intro x mx
        exact mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun p ↦ miss (downwards x mx v p.le)⟩
      have eq : down F r v = insert v S := by
        ext x
        constructor
        · intro mx
          by_cases e : x ∈ S
          · exact mem_insert_of_mem e
          have d := le_antisymm (mem_filter.mp mx).2 (mn x (mem_sdiff.mpr ⟨mem_univ _,e⟩))
          have e : x = v := h.1 (congrArg (fun z ↦ (ofLex z).2) d)
          exact mem_insert.mpr (Or.inl e)
        exact fun p ↦ insert_subset (show v ∈ down F r v by simp [down]) sub p
      have count : (down F r v).card = S.card+1 := by rw [eq,card_insert_of_notMem miss]
      refine step_live m sub count (down_width h v) (ih _ (down_option h v) ?_ (by omega))
      intro x mx y yx
      exact mem_filter.mpr ⟨mem_univ _,yx.trans (mem_filter.mp mx).2⟩

def available (F : Fin m → Dart (Fin n)) (w : ℕ) (S : Finset (Fin n)) (v : Fin n) : Prop :=
  v ∉ S ∧ (boundary F (insert v S)).card ≤ w ∧ live F w (insert v S)

theorem has_next (h : live F w S) (ne : S ≠ univ) : ∃ v, available F w S v := by
  obtain ⟨i,j,rfl,e,t⟩ := h
  rcases ReflTransGen.cases_head t with d|⟨k,d,l⟩
  · exact (ne (by rw [d,e])).elim
  obtain ⟨s,c,b⟩ := d
  obtain ⟨v,mv,m⟩ := Set.not_subset.mp (show ¬ (↑((options F w).get k) : Set (Fin n)) ⊆
      ↑((options F w).get i) from fun p ↦ by
    have r := card_le_card (show (options F w).get k ⊆ (options F w).get i from p)
    omega)
  have eq := eq_of_subset_of_card_le (insert_subset mv s)
    (by rw [card_insert_of_notMem m,c])
  exact ⟨v,m,eq.symm ▸ b,k,j,eq.symm,e,l⟩

def advance (F : Fin m → Dart (Fin n)) (w : ℕ) (S : Finset (Fin n)) :=
  univ.filter fun x ↦ x ∈ S ∨ available F w S x ∧ ∀ y, available F w S y → y ≤ x

open GroupSFM.Machine in
theorem next_eq (h : live F w S) (ne : S ≠ univ) :
    ∃ v, available F w S v ∧ advance F w S = insert v S := by
  let p := has_next h ne
  refine ⟨pick p,pick_spec p,?_⟩
  ext x
  simp only [advance,mem_filter,mem_univ,true_and,mem_insert]
  exact ⟨fun t ↦ t.elim Or.inr (fun u ↦ Or.inl (le_antisymm (le_pick p u.1) (u.2 _ (pick_spec p)))),
    fun t ↦ t.elim (fun e ↦ e.symm ▸ Or.inr ⟨pick_spec p,fun _ ↦ le_pick p⟩) Or.inl⟩

def chain (F : Fin m → Dart (Fin n)) (w : ℕ) : ℕ → Finset (Fin n)
  | 0 => ∅
  | k+1 => advance F w (chain F w k)

theorem monotone (F : Fin m → Dart (Fin n)) (w : ℕ) : Monotone (chain F w) := by
  apply monotone_nat_of_le_succ
  exact fun _ _ m ↦ mem_filter.mpr ⟨mem_univ _,Or.inl m⟩

theorem progress (h : live F w ∅) (k : ℕ) (l : k ≤ n) :
    live F w (chain F w k) ∧ (chain F w k).card = k ∧
    (boundary F (chain F w k)).card ≤ w := by
  induction k with
  | zero => simpa [chain,boundary] using h
  | succ k ih =>
    obtain ⟨a,c,_⟩ := ih (by omega)
    obtain ⟨v,⟨p,b,g⟩,e⟩ := next_eq a (fun d ↦ by simp [d] at c; omega)
    rw [chain,e]
    exact ⟨g,by rw [card_insert_of_notMem p,c],b⟩

end Search
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails

