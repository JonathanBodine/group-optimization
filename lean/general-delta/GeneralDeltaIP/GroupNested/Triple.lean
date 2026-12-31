import GeneralDeltaChallenges.RelationLiteral
import GeneralDeltaIP.GroupReps.Basic

/-! # Three retained marks in a group with crossing parity tests

Choose the representative in the intersection of the tests and one
additional mark on either side. Pinning both tests forces all three
retained marks to equal the group bit.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations.Nesting

open Function Block Finset
open scoped Classical

variable {M I : Type} {g : M → I} {i : I} {F G : Set M}

structure Triple (g : M → I) (i : I) (F G : Set M) where
  a : M
  b : M
  f : I → M
  left : LeftInverse g f
  both : f i ∈ F ∩ G
  first : a ∈ F ∧ a ∉ G
  second : b ∈ G ∧ b ∉ F
  subF : F ⊆ fiber g i
  subG : G ⊆ fiber g i

namespace Triple

variable (p : Triple g i F G)

def kept := insert p.a (insert p.b (Set.range p.f))

theorem ga : g p.a = i := p.subF p.first.1
theorem gb : g p.b = i := p.subG p.second.1
theorem ab : p.a ≠ p.b := fun eq ↦ p.first.2 (eq.symm ▸ p.second.1)

theorem outA : p.a ∉ Set.range p.f := by
  rintro ⟨j,eq⟩
  have h : j = i := (p.left j).symm.trans ((congrArg g eq).trans p.ga)
  subst j
  exact p.first.2 (eq ▸ p.both.2)

theorem outB : p.b ∉ Set.range p.f := by
  rintro ⟨j,eq⟩
  have h : j = i := (p.left j).symm.trans ((congrArg g eq).trans p.gb)
  subst j
  exact p.second.2 (eq ▸ p.both.1)

variable [Fintype M]

theorem size [Fintype I] : Fintype.card I < p.kept.ncard := by
  have sub : insert p.b (Set.range p.f) ⊆ p.kept := Set.subset_insert _ _
  refine lt_of_lt_of_le ?_ (Set.ncard_le_ncard sub)
  rw [Set.ncard_insert_of_notMem p.outB,Set.ncard_range_of_injective p.left.injective,
    Nat.card_eq_fintype_card]
  exact Nat.lt_succ_self _

theorem test {a c : M} {S : Set M} {z : Bits M} (ha : a ∈ S) (hc : c ∈ S)
    (ne : a ≠ c) (sub : ∀ j ∈ support z, j ∈ S → j = a ∨ j = c) :
    parity S z = z a + z c := by
  have inside : ({a,c} : Finset M) ⊆ S.toFinset := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact Set.mem_toFinset.mpr ha
    exact Set.mem_toFinset.mpr hc
  change (∑ j ∈ S.toFinset, z j) = _
  rw [← sum_subset inside]
  · simp [ne]
  intro j hj out
  exact by_contra fun nz ↦ out (by simpa using sub j nz (Set.mem_toFinset.mp hj))

theorem pin {z : Bits M} (sub : support z ⊆ p.kept) :
    parity F z = 0 ∧ parity G z = 0 ↔ z p.a = z (p.f i) ∧ z p.b = z (p.f i) := by
  have eqF : parity F z = z p.a + z (p.f i) := by
    refine test p.first.1 p.both.1 (fun h ↦ p.outA ⟨i,h.symm⟩) ?_
    intro j hj h
    rcases sub hj with rfl|rfl|⟨k,rfl⟩
    · exact .inl rfl
    · exact (p.second.2 h).elim
    exact .inr (congrArg p.f ((p.left k).symm.trans (p.subF h)))
  have eqG : parity G z = z p.b + z (p.f i) := by
    refine test p.second.1 p.both.2 (fun h ↦ p.outB ⟨i,h.symm⟩) ?_
    intro j hj h
    rcases sub hj with rfl|rfl|⟨k,rfl⟩
    · exact (p.first.2 h).elim
    · exact .inl rfl
    exact .inr (congrArg p.f ((p.left k).symm.trans (p.subG h)))
  simp only [eqF,eqG,show ∀ x y : ZMod 2, x+y = 0 ↔ x = y by decide]

theorem at_rep {z : Bits M} (sub : support z ⊆ p.kept) (eq : z p.a = z p.b)
    (j : I) : collapse g z j = z (p.f j) := by
  let w : Bits M := Pi.single p.a (z p.a) + Pi.single p.b (z p.b)
  have zero : collapse g w = 0 := by
    unfold w
    rw [map_add,collapse_single,collapse_single,p.ga,p.gb,eq]
    exact funext fun _ ↦ CharTwo.add_self_eq_zero _
  have supp : support (z-w) ⊆ Set.range p.f := by
    intro a ha
    by_cases h : a ∈ p.kept
    · rcases h with rfl|rfl|h
      · exact (ha (by simp [w,p.ab])).elim
      · exact (ha (by simp [w,p.ab.symm])).elim
      exact h
    have hz : z a = 0 := by_contra fun nz ↦ h (sub nz)
    have na : a ≠ p.a := fun e ↦ h (.inl e)
    have nb : a ≠ p.b := fun e ↦ h (.inr (.inl e))
    exact (ha (by simp [hz,w,na,nb])).elim
  have h := collapse_apply g (z-w) j
  rw [sum_eq_single_of_mem (p.f j) (Set.mem_toFinset.mpr (p.left j))] at h
  · have na : p.f j ≠ p.a := fun e ↦ p.outA ⟨j,e⟩
    have nb : p.f j ≠ p.b := fun e ↦ p.outB ⟨j,e⟩
    rw [map_sub,zero,sub_zero] at h
    simpa [w,na,nb] using h
  intro a ha ne
  by_contra nz
  obtain ⟨k,rfl⟩ := supp nz
  exact ne (congrArg p.f ((p.left k).symm.trans (Set.mem_toFinset.mp ha)))

end Triple

end GroupOptimization.GeneralDeltaIP.Relations.Nesting
