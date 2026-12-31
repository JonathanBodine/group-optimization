import GeneralDeltaIP.Localization.Seal
import GeneralDeltaIP.ProductPacking.Union

/-!
# Charging a gate to its two private sides and its nonzero traces

The trace of an atom is ternary and balanced. This gives a single
finite list of nonzero traces independent of the arena and the gate.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Localize

open Finset Matrix Gain

variable {N n e : ℕ} {D : Arena N n e} {R B : Finset (Fin n)}

variable {b c : ℕ}

theorem weaken {P : (Fin N → ℤ) → Prop} (hp : Packed P b) (le : b ≤ c) :
    Packed P c := by
  intro I _ f w good nn cap
  exact (hp f w good nn cap).trans (Nat.cast_le.mpr le)

private theorem many_classes {T : Type} (S : Finset T) (P : T → (Fin N → ℤ) → Prop)
    (bound : ∀ i ∈ S, Packed (P i) b) :
    Packed (fun x ↦ (∃ i ∈ S, P i x) ∧ ∀ a, 0 ≤ x a) (S.card * b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro I _ f w good _ _
    have : IsEmpty I := ⟨fun i ↦ by simpa using (good i).1⟩
    simp
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    let Q := fun x ↦ (∃ l ∈ S, P l x) ∧ ∀ a, 0 ≤ x a
    have rest : Packed Q (S.card * b) :=
      ih (fun j hj ↦ bound j (mem_insert_of_mem hj))
    have first : Packed (P i) b := bound i (mem_insert_self _ _)
    intro I _ f w good
    apply packed_union_nonneg (P := P i) (Q := Q) first rest f w
    intro j
    refine ⟨?_, (good j).2⟩
    obtain ⟨l, hl, ok⟩ := (good j).1
    rcases mem_insert.mp hl with rfl | hl
    · exact Or.inl ok
    · exact Or.inr ⟨⟨l, hl, ok⟩, (good j).2⟩

private theorem finite_roots : {t : Transfer | Root t}.Finite := by
  have box := Set.Finite.pi (fun _ : Fin 3 ↦ Set.finite_Icc (-1 : ℤ) 1)
  exact box.subset (fun t ht i _ ↦ abs_le.mp (ht.1 i))

def roots : Finset Transfer := finite_roots.toFinset

theorem mem_roots {t : Transfer} : t ∈ roots ↔ Root t := Set.Finite.mem_toFinset _

theorem packed_split (g : D.Gate) (left : Packed (D.Item (R ∩ g.L)) b)
    (right : Packed (D.Item (R ∩ g.R)) b)
    (cross : ∀ t, Root t → Packed (D.Through R g.σ t) c) :
    Packed (D.Item R) (b + b + roots.card * c) := by
  let P := fun x ↦ (D.Item (R ∩ g.L) x ∨ D.Item (R ∩ g.R) x) ∧ ∀ a, 0 ≤ x a
  let Q := fun x ↦ (∃ t ∈ roots, D.Through R g.σ t x) ∧ ∀ a, 0 ≤ x a
  have priv : Packed P (b + b) := packed_union_nonneg left right
  have lanes : Packed Q (roots.card * c) :=
    many_classes roots (D.Through R g.σ) (fun t ht ↦ cross t (mem_roots.mp ht))
  intro I _ f w good
  apply packed_union_nonneg (P := P) (Q := Q) priv lanes f w
  intro i
  obtain ⟨u, work, atom, marked, eq⟩ := good i
  have nn : ∀ a, 0 ≤ f i a := by rw [← eq]; exact work.pos
  refine ⟨?_, nn⟩
  by_cases zero : u ∘ g.σ = 0
  · refine Or.inl ⟨?_, nn⟩
    rcases atom_side g atom zero with hl | hr
    · exact Or.inl ⟨u, ⟨work.ker, on_both work.on hl, work.pos⟩, atom, marked, eq⟩
    · exact Or.inr ⟨u, ⟨work.ker, on_both work.on hr, work.pos⟩, atom, marked, eq⟩
  · have root : Root (u ∘ g.σ) := ⟨fun _ ↦ atom.unit _, g.balance u work.ker, zero⟩
    exact Or.inr ⟨⟨_, mem_roots.mpr root, u, work, atom, marked, eq, rfl⟩, nn⟩

end GroupOptimization.GeneralDeltaIP.Packing.Localize
