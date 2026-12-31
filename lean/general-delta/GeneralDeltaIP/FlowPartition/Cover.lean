import GeneralDeltaIP.FlowPartition.Join

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin GroupConstrainedIP Certificates

namespace Partition

variable {G : Type} [AddCommGroup G] {n s g r : ℕ} {J : Instance G}


def side (J : Instance G) (S : Finset (Fin J.n)) (w : J.Word) : Side J :=
  ⟨S,w,univ.filter fun i ↦ 2 ≤ (slots (J.A i) S).card⟩

variable {z : J.Word} {S : Finset (Fin J.n)} {i : Fin J.s}

omit [AddCommGroup G] in
theorem little (p q : Triple) (hp : p ∈ W) (hq : q ∈ W)
    (ne : p ≠ q) : 2 ≤ (univ.filter fun k ↦ p k ≠ q k).card := by
  by_contra! h
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  have same (l) (hl : l ≠ k) : p l = q l := by
    by_contra bad
    have sub : ({l,k} : Finset _) ⊆ univ.filter fun j ↦ p j ≠ q j := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _,bad⟩
      exact mem_filter.mpr ⟨mem_univ _,hk⟩
    have lt := lt_of_le_of_lt (card_le_card sub) h
    simp [hl] at lt
  change p 0 + p 1 + p 2 = 0 at hp
  change q 0 + q 1 + q 2 = 0 at hq
  fin_cases k
  · exact hk (by linarith! [same 1 (by decide), same 2 (by decide)])
  · exact hk (by linarith! [same 0 (by decide), same 2 (by decide)])
  exact hk (by linarith! [same 0 (by decide), same 1 (by decide)])

theorem confined (ok : Valid J.A J.T r) (no : ¬ touches J.A J.T J.x z Sᶜ i) :
    (univ.filter fun k ↦ (J.T i).q (z i) k ≠ (J.T i).q (J.x i) k) ⊆ slots (J.A i) S := by
  intro k hk
  have ne := (mem_filter.mp hk).2
  cases eq : J.A i k with
  | none => exact False.elim (ne ((ok.missing i k eq _).trans (ok.missing i k eq _).symm))
  | some l =>
    apply (slot eq).mpr
    exact by_contra fun hv ↦ no ⟨k,l.1,l.2,eq,mem_compl.mpr hv,ne⟩

omit [AddCommGroup G] in
theorem few (P : Path n) (S : Finset (Fin n)) (many : 2 ≤ (slots P S).card) :
    (slots P Sᶜ).card < 2 := by
  have dis : Disjoint (slots P S) (slots P Sᶜ) := by
    apply disjoint_left.mpr
    intro k hk hl
    cases eq : P k with
    | none => rw [slots,mem_filter,eq] at hk; simp [Terminals.pin] at hk
    | some l => exact (mem_compl.mp ((slot eq).mp hl)) ((slot eq).mp hk)
  have b := card_le_univ (slots P S ∪ slots P Sᶜ)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at b
  omega

def patch (J : Instance G) (S : Finset (Fin J.n)) (z : J.Word) : J.Word :=
  fun i ↦ if i ∈ splitTables J.A J.T J.x z S then z i else J.x i

omit [AddCommGroup G] in
theorem size (small : (splitTables J.A J.T J.x z S).card ≤ 2) :
    (Few.diff J (patch J S z)).card ≤ 2 := by
  refine (card_le_card ?_).trans small
  intro j hj
  by_contra h
  exact (mem_filter.mp hj).2 (ite_eq_right h)

namespace Side

def includes (D : Side J) (z : J.Word) :=
  ∀ i ∈ D.own, ∀ k ∉ slots (J.A i) D.S, (J.T i).q (z i) k = (J.T i).q (D.w i) k

theorem pull {D : Side J} (h : D.includes z) :
    ∃ x : Pick D.menu, ∀ i ∈ D.own, D.read i (x i) = z i := by
  have each (i : Fin J.s) : ∃ a : Fin (D.menu i).size, i ∈ D.own → D.read i a = z i := by
    by_cases hi : i ∈ D.own
    · obtain ⟨a,e⟩ := D.choose (i := i) (j := z i)
        (mem_filter.mpr ⟨mem_univ _,fun n ↦ (n hi).elim,h i hi⟩)
      exact ⟨a,fun _ ↦ e⟩
    obtain ⟨a,_⟩ := D.choose (i := i) (j := D.w i)
      (mem_filter.mpr ⟨mem_univ _,fun _ ↦ rfl,fun _ _ ↦ rfl⟩)
    exact ⟨a,fun h ↦ (hi h).elim⟩
  exact Classical.axiomOfChoice each

end Side

theorem cover (ok : Valid J.A J.T r) (S : Finset (Fin J.n)) (z : J.Word) :
    let D := side J S (patch J S z)
    ∃ x y, D.join x y = z := by
  let D := side J S (patch J S z)
  have choose (i : Fin J.s) (ne : (J.T i).q (z i) ≠ (J.T i).q (J.x i))
      (free : i ∉ splitTables J.A J.T J.x z S) :
      (i ∈ D.own → ¬ touches J.A J.T J.x z Sᶜ i) ∧
      (i ∉ D.own → ¬ touches J.A J.T J.x z S i) := by
    have m := little _ _ ((J.T i).valid _) ((J.T i).valid _) ne
    simp only [splitTables,mem_filter,mem_univ,true_and,not_and] at free
    constructor
    · intro own hs
      have e := confined (S := Sᶜ) (z := z) (i := i) ok
        (by rw [compl_compl]; exact fun h ↦ free h hs)
      exact (few _ S (mem_filter.mp own).2).not_ge (m.trans (card_le_card e))
    exact fun out h ↦ out (mem_filter.mpr ⟨mem_univ _,m.trans (card_le_card (confined ok (free h)))⟩)
  have left : D.includes z := by
    intro i hi k hk
    change _ = (J.T i).q (patch J S z i) k
    unfold patch
    split
    · rfl
    next free =>
      by_contra bad
      have ne := fun h ↦ bad (congrFun h k)
      exact hk (confined ok ((choose i ne free).1 hi) (mem_filter.mpr ⟨mem_univ _,bad⟩))
  have right : D.other.includes z := by
    intro i hi k hk
    change _ = (J.T i).q (patch J S z i) k
    unfold patch
    split
    · rfl
    next free =>
      by_contra bad
      have ne := fun h ↦ bad (congrFun h k)
      have a := (choose i ne free).2 (mem_compl.mp hi)
      exact hk (confined (S := Sᶜ) (i := i) (z := z) ok (by simpa using a)
        (mem_filter.mpr ⟨mem_univ _,bad⟩))
  obtain ⟨x,hx⟩ := Side.pull left
  obtain ⟨y,hy⟩ := Side.pull right
  refine ⟨x,y,?_⟩
  change D.join x y = z
  funext i
  unfold Side.join
  split
  · next h => exact hx i h
  next h => exact hy i (mem_compl.mpr h)

end Partition

end GroupOptimization.GeneralDeltaIP.Flow.Tables
