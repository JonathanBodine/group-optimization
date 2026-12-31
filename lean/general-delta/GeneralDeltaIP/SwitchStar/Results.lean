import GeneralDeltaChallenges.SwitchStar
import GeneralDeltaIP.GridRead.Results

/-! # Contracting a grounded star in a system of vertex readings -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Grid Function Relations Matrix BoxGrid Subdivision
open scoped Classical

namespace Ground

variable {E V I J : Type} {a z : E → V} {t : V → Option J}

def contact (a z : E → V) (t : V → Option J) (j : J) (e : E) :=
  (t (a e) = some j ∧ t (z e) = none) ∨ (t (a e) = none ∧ t (z e) = some j)

theorem labels (star : Star a z t) :
    ∃ l : J → E, Injective l ∧ (∀ j, contact a z t j (l j)) ∧
      ∀ j, t (a (l j)) ≠ t (z (l j)) := by
  have get (j : J) : ∃ e, contact a z t j e := star.2.2 j
  choose l ends using get
  refine ⟨l,?_,ends,?_⟩
  · intro i j eq
    have h := ends i
    rw [eq] at h
    rcases h with ⟨b,c⟩|⟨b,c⟩ <;> rcases ends j with ⟨d,e⟩|⟨d,e⟩
    · exact Option.some.inj (b.symm.trans d)
    · exact (Option.some_ne_none _ (b.symm.trans d)).elim
    · exact (Option.some_ne_none _ (c.symm.trans e)).elim
    exact Option.some.inj (c.symm.trans e)
  intro j
  rcases ends j with ⟨h,k⟩|⟨h,k⟩ <;> simp [h,k]

def prices (p : Bits (Option J)) : Bits J := fun j ↦ p (some j) - p none

variable [Fintype V] [Fintype J] {A : I → Bits V}

/-- Grounding the potential does not change any even row. -/
theorem row (even : Even A) (t : V → Option J) (p : Bits (Option J)) (i : I) :
    A i ⬝ᵥ (p ∘ t) = grouped A t i ⬝ᵥ prices p := by
  symm
  rw [dotProduct]
  simp only [grouped,sum_mul]
  rw [sum_comm]
  have eq (v : V) : (∑ j, (if t v = some j then A i v else 0) * prices p j) =
      A i v * (p (t v) - p none) := by
    cases h : t v with
    | none => simp
    | some j => simp [prices,ite_mul]
  simp_rw [eq,mul_sub]
  rw [sum_sub_distrib,← sum_mul,even i,zero_mul,sub_zero]
  rfl

theorem evaluate (even : Even A) (l : J → E) (ends : ∀ j, contact a z t j (l j))
    (p : Bits (Option J)) :
    Sum.elim (Subdivision.diff (ZMod 2) a z (p ∘ t)) (applyRows A (p ∘ t)) ∘ Sum.map l id =
      Sum.elim (prices p) (applyRows (grouped A t) (prices p)) := by
  funext k
  cases k with
  | inl j =>
    change p (t (z (l j))) - p (t (a (l j))) = p (some j) - p none
    rcases ends j with ⟨h,k⟩|⟨h,k⟩
    · rw [h,k]
      exact (by decide : ∀ x y : ZMod 2, x-y = y-x) _ _
    rw [h,k]
  | inr i => exact row even t p i

end Ground

theorem starMinor : StarMinor := by
  intro E V I J _ _ a z A t even star
  obtain ⟨l,inj,ends,off⟩ := Ground.labels star
  let P : Set (E ⊕ I) := Sum.inl '' {e | t (a e) = t (z e)}
  let f : J ⊕ I → E ⊕ I := Sum.map l id
  have avoid (k) : f k ∉ P := by
    rcases k with j|i
    · rintro ⟨e,he,eq⟩
      obtain rfl := Sum.inl.inj eq
      exact off j he
    rintro ⟨e,_,eq⟩
    exact Sum.inl_ne_inr eq
  refine (readMinor _ _).mpr ⟨P,f,inj.sumMap injective_id,avoid,?_⟩
  ext w
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,pin,rfl⟩
    choose v back using star.1
    let p := u ∘ v
    have eq : u = p ∘ t := by
      funext b
      refine star.2.1 (t b) u ?_ b rfl _ (back _)
      intro e ha hz
      have same : t (a e) = t (z e) := (show t (a e) = t b from ha).trans
        (show t (z e) = t b from hz).symm
      exact (sub_eq_zero.mp (show u (z e) - u (a e) = 0 from pin _ ⟨e,same,rfl⟩)).symm
    refine ⟨Ground.prices p,?_⟩
    rw [eq]
    exact (Ground.evaluate even l ends p).symm
  rintro ⟨y,rfl⟩
  let p : Bits (Option J) := fun j ↦ j.elim 0 y
  have eq : Ground.prices p = y := funext fun j ↦ sub_zero (y j)
  refine ⟨_,⟨p ∘ t,rfl⟩,?_,?_⟩
  · rintro _ ⟨e,he,rfl⟩
    change p (t (z e)) - p (t (a e)) = 0
    exact sub_eq_zero.mpr (congrArg p (Eq.symm he))
  have h := Ground.evaluate even l ends p
  rw [eq] at h
  exact h

theorem rowMinor : RowMinor := by
  intro E V I R _ a z A f inj
  refine (readMinor _ _).mpr ⟨∅,Sum.map id f,injective_id.sumMap inj,
    fun _ ↦ Set.notMem_empty _,?_⟩
  ext w
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,_,rfl⟩
    exact ⟨u,by funext k; cases k <;> rfl⟩
  rintro ⟨u,rfl⟩
  exact ⟨_,⟨u,rfl⟩,fun _ h ↦ h.elim,by funext k; cases k <;> rfl⟩

end GroupOptimization.GeneralDeltaIP.Switch
