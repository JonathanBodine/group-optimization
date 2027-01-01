import GeneralDeltaIP.Paper6.CompactSteps

/-! # Equal charges on occurrences of one step type

Average over all permutations preserving the key and gain changes.
We store sums and a common multiplier, avoiding rational denominators. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Compact

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open scoped Classical

variable {G D : Type} [AddCommGroup G] [Fintype D] {T : Menu G}
  {i j : Fin T.size} {n g : ℕ}

namespace Schedule
variable (P : Schedule T i j D)

theorem coded [Fintype G] (small : Fintype.card G ≤ g) :
    ∃ f : D → Fin (27*g), ∀ l k, f l = f k → P.q l = P.q k ∧ P.h l = P.h k := by
  let U := (Fin 3 → Fin 3) × G
  have card : Fintype.card U ≤ 27*g := by
    simp only [U,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ small
  let code (l : D) : U := (fun k ↦ ⟨(P.q l k + 1).toNat,by
    have h := abs_le.mp ((P.good l).1.2 k)
    omega⟩,P.h l)
  refine ⟨fun l ↦ ((Fintype.equivFin U) (code l)).castLE card,fun a b h ↦ ?_⟩
  have he := congrArg Fin.val h
  have eq : code a = code b := (Fintype.equivFin U).injective (Fin.ext he)
  refine ⟨?_,congrArg Prod.snd eq⟩
  funext k
  have e : (P.q a k + 1).toNat = (P.q b k + 1).toNat :=
    congrArg Fin.val (congrFun (congrArg Prod.fst eq) k)
  have x := abs_le.mp ((P.good a).1.2 k)
  have y := abs_le.mp ((P.good b).1.2 k)
  omega

variable (f : D → Fin n)

abbrev Sym := {e : Equiv.Perm D // ∀ a, f (e a) = f a}

def switch (a b : D) (same : f a = f b) (e : Sym f) : Sym f :=
  ⟨(Equiv.swap a b).trans e.val,fun x ↦ by
    rw [Equiv.trans_apply,e.property,Equiv.swap_apply_def]
    split_ifs <;> grind⟩

def flip (a b : D) (same : f a = f b) : Sym f ≃ Sym f where
  toFun := switch f a b same
  invFun := switch f a b same
  left_inv := by
    intro e
    apply Subtype.ext
    ext l
    simp [switch]
  right_inv := by
    intro e
    apply Subtype.ext
    ext l
    simp [switch]

theorem average (ok : ∀ l k, f l = f k → P.q l = P.q k ∧ P.h l = P.h k) :
    ∃ (x : Fin n → ℤ) (z : ℤ), 0 < z ∧
      ∑ a, x (f a) = z * (T.c j - T.c i) ∧
      ∀ S : Finset D, ∃ k, T.q k = T.q i + ∑ a ∈ S, P.q a ∧
        T.h k = T.h i + ∑ a ∈ S, P.h a ∧
        z * (T.c k - T.c i) ≤ ∑ a ∈ S, x (f a) := by
  let pay a := ∑ e : Sym f, P.c (e.val a)
  let x k := if h : ∃ a, f a = k then pay h.choose else 0
  have eq (a) : x (f a) = pay a := by
    have ex : ∃ b, f b = f a := ⟨a,rfl⟩
    rw [show x (f a) = pay ex.choose from dite_eq_left ex]
    have sw := Equiv.sum_comp (flip f a ex.choose ex.choose_spec.symm) (fun e ↦ P.c (e.val a))
    simpa [pay,flip,switch] using sw
  let z := Fintype.card (Sym f)
  have live : Nonempty (Sym f) := ⟨⟨Equiv.refl D,fun _ ↦ rfl⟩⟩
  have pos : 0 < z := Fintype.card_pos
  refine ⟨x,z,by exact_mod_cast pos,?_,?_⟩
  · simp_rw [eq,pay]
    rw [sum_comm]
    simp_rw [fun e : Sym f ↦ Equiv.sum_comp e.val P.c,P.cost]
    rw [sum_const,card_univ,nsmul_eq_mul]
  intro S
  obtain ⟨k,q,h,_⟩ := P.sub S
  refine ⟨k,q,h,?_⟩
  simp_rw [eq,pay]
  rw [sum_comm,show (z : ℤ) * (T.c k - T.c i) = ∑ _ : Sym f, (T.c k - T.c i)
    by rw [sum_const,card_univ,nsmul_eq_mul]]
  apply sum_le_sum
  intro e _
  obtain ⟨l,u,v,c⟩ := P.sub (S.image e.val)
  rw [sum_image e.val.injective.injOn] at u v c
  simp_rw [fun a ↦ (ok _ _ (e.property a)).1] at u
  simp_rw [fun a ↦ (ok _ _ (e.property a)).2] at v
  have hl : l = k := T.distinct (Prod.ext (u.trans q.symm) (v.trans h.symm))
  subst l
  omega

end Schedule
end GroupOptimization.GeneralDeltaIP.Paper.S6.Compact
