import GeneralDeltaIP.Paper3.WallProgramLinear
import GeneralDeltaIP.Binary.Metric

/-! # A mask of negative coordinates and a final exact acceptance test -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n : ℕ}

def sign (S : Finset (Fin n)) : Fin n → Bool := fun i ↦ decide (i ∈ S)

variable (P Q : Submodule ℚ (Fin n → ℚ))

def advance (m : ℕ) (S : Finset (Fin n)) :=
  if trial P Q (sign S) (pins n m) then S else
    Finset.univ.filter fun i : Fin n ↦ (i.val = m ∧ i ∉ S) ∨ (i.val ≠ m ∧ i ∈ S)

def sweep : ℕ → Finset (Fin n)
  | 0 => ∅
  | m+1 => advance P Q m (sweep m)

theorem extend (possible : ∃ b, Q = P.map (RationalWall.turn b)) (m : ℕ) :
    ∃ b, Q = P.map (RationalWall.turn b) ∧ ∀ i : Fin n, i.val < m → b i = sign (sweep P Q m) i := by
  induction m with
  | zero =>
    obtain ⟨b,e⟩ := possible
    exact ⟨b,e,fun i h ↦ False.elim (by omega)⟩
  | succ m ih =>
    rw [sweep,advance]
    split
    · rename_i yes
      obtain ⟨b,eq,h⟩ := trial_complete possible yes
      exact ⟨b,eq,fun i hi ↦ h i (by simp [pins]; omega)⟩
    rename_i no
    obtain ⟨b,eq,h⟩ := ih
    refine ⟨b,eq,?_⟩
    intro i hi
    by_cases t : i.val = m
    · have neq : b i ≠ sign (sweep P Q m) i := by
        intro bad
        apply no
        refine ⟨scalar b,signed_sends eq,?_⟩
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        have same : b j = sign (sweep P Q m) j := by
          by_cases ij : j = i
          · exact ij ▸ bad
          exact h j (by have := Fin.ext_iff.not.mp ij; omega)
        simp [scalar,same]
      by_cases f : i ∈ sweep P Q m <;> cases a : b i <;> simp_all [sign]
    simpa [sign,t] using h i (by omega)

theorem complete (possible : ∃ b, Q = P.map (RationalWall.turn b)) :
    Q = P.map (RationalWall.turn (sign (sweep P Q n))) := by
  obtain ⟨b,eq,h⟩ := extend P Q possible n
  rw [← show b = sign (sweep P Q n) from funext fun i ↦ h i i.isLt,eq]

theorem accept (s : Fin n → Bool) :
    (Module.finrank ℚ P = Module.finrank ℚ Q ∧ trial P Q s (pins n n)) ↔
      Q = P.map (RationalWall.turn s) := by
  have dim : Module.finrank ℚ (P.map (RationalWall.turn s)) = Module.finrank ℚ P := by
    have inv : Function.LeftInverse (RationalWall.turn s) (RationalWall.turn s) :=
      fun y ↦ by rw [scale,scale,cancel]
    have ker : LinearMap.ker (RationalWall.turn s) = ⊥ := LinearMap.ker_eq_bot.mpr inv.injective
    have d := Binary.finrank_map_add_finrank_inf_ker P (RationalWall.turn s)
    rw [ker,inf_bot_eq,finrank_bot,Nat.add_zero] at d
    exact d
  constructor
  · rintro ⟨d,x,h,g⟩
    have xe : x = scalar s := funext fun i ↦ g i (by simp [pins])
    subst x
    symm
    refine Submodule.eq_of_le_of_finrank_eq ?_ (dim.trans d)
    rintro _ ⟨y,hy,rfl⟩
    rw [scale]
    exact h y hy
  intro e
  exact ⟨by rw [e]; exact dim.symm,scalar s,signed_sends e,fun _ _ ↦ rfl⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
