import GeneralDeltaIP.AstraDisk.PinStars
import GeneralDeltaIP.AstraDisk.CompactData

/-! # An integer site for each vertex, edge, and unassigned group pair -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric
open scoped Classical

namespace Clusters

variable {c v e : ℕ} {M : Marking c v e}
    {a b : Fin e → Fin v} {p : Fin v → Plane} {J A B : Fin e → Set Plane}
    {m d : Fin e → Plane} {o : Directions e}

abbrev Index (M : Marking c v e) := (Fin v ⊕ Fin e) ⊕ {i : GroupPair c // ∀ x, M x ≠ some i}

def unfin (i : GroupPair c) : ℕ × ℕ := (i.1,i.2)

lemma unfin_inj : Injective (unfin (c:=c)) := by
  rintro ⟨u,v⟩ ⟨s,t⟩ eq
  exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))

def spare (c : ℕ) : Fin v ⊕ Fin e → ℕ × ℕ :=
  Sum.elim (fun u ↦ (c+u.val,0)) (fun j ↦ (c+v+j.val,0))

lemma spare_inj : Injective (spare (v:=v) (e:=e) c) := by
  rintro (u|u) (j|j) eq <;> simp [spare] at eq ⊢ <;> omega

lemma spare_ne (x : Fin v ⊕ Fin e) (i : GroupPair c) : spare c x ≠ unfin i := by
  cases x <;> simp [spare,unfin] <;> omega

def loc (M : Marking c v e) (x : Fin v ⊕ Fin e) :=
  match M x with
  | some i => unfin i
  | none => spare c x

lemma loc_eq (x : Fin v ⊕ Fin e) (i : GroupPair c) : loc M x = unfin i ↔ M x = some i := by
  unfold loc
  cases M x <;> simp [spare_ne,unfin_inj.eq_iff]

lemma loc_inj (h : Unique M) : Injective (loc M) := by
  intro x y eq
  cases m : M y with
  | some i => exact h _ _ _ ((loc_eq _ _).mp (eq.trans ((loc_eq _ _).mpr m))) m
  | none =>
    cases n : M x with
    | some i => exact (nomatch m.symm.trans ((loc_eq _ _).mp
        (eq.symm.trans ((loc_eq _ _).mpr n))))
    | none =>
      simp [loc,m,n] at eq
      exact spare_inj eq

def tag (M : Marking c v e) : Index M → ℕ × ℕ := Sum.elim (loc M) (unfin ∘ Subtype.val)

lemma tag_inj (h : Unique M) : Injective (tag M) := by
  rintro (x|i) (y|j) eq
  · exact congrArg Sum.inl (loc_inj h eq)
  · exact (j.prop x ((loc_eq _ _).mp eq)).elim
  · exact (i.prop y ((loc_eq _ _).mp eq.symm)).elim
  exact congrArg Sum.inr (Subtype.ext (unfin_inj eq))

def lattice (u : ℕ × ℕ) : XY := (u.1,u.2)

lemma lattice_inj : Injective lattice := by
  rintro ⟨x,y⟩ ⟨z,w⟩ eq
  simpa [lattice] using eq

def delta (i : Bool × Bool) : XY :=
  (if i.2 then (-1 : ℝ) else 1) • (if i.1 then (0,1) else (1,0) : XY)

lemma delta_nz (i) : delta i ≠ 0 := by
  rcases i with ⟨_|_,_|_⟩ <;> simp [delta,Prod.mk_zero_zero.symm]

lemma delta_turn (i) : delta (turn i) = -delta i := by
  rcases i with ⟨_|_,_|_⟩ <;> simp [turn,delta]

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
