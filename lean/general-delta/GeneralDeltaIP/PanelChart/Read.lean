import GeneralDeltaIP.PanelChart.TU
import GeneralDeltaIP.PortPanel.Results
import GeneralDeltaIP.PortReadBlock.Results
import GeneralDeltaIP.PortSaturated.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals.PanelProof

open Matrix PortMap Shore Replication
open scoped Classical

variable {n f t : ℕ} {F : PortMap.Panel n (n*3) f}
    {A : Matrix (Fin (n*3)) (Fin t) ℤ}

open private readDot from GeneralDeltaIP.PortSaturated.Results
open private private_space row_mul from GeneralDeltaIP.PortPanel.Results

private theorem cancel {U V : Type} (e : U ≃ V) (z : V → ℚ) :
    read ℚ e.symm (read ℚ e z) = z := by ext i; simp

theorem killed (h : OrientedPanel F A) : F.M * F.X = 0 := by
  obtain ⟨S,p,D,e,ok,matchF,_⟩ := h.1
  obtain ⟨ρ,hρ⟩ := matchF.1
  ext i j
  have mem : (overQ F.M).row i ∈ copies (core ℚ D) e := by
    rw [← private_space D e ρ, ← hρ]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨z,hz,eq⟩ := mem_copies.mp mem
  have vanish : pull ℚ D z = 0 := by
    ext (⟨l,s⟩ | y)
    · obtain ⟨x,y⟩ := private_zero (ok l) (hz.2 l)
      fin_cases s <;> simp [pull,x,y]
    exact y.elim
  apply Int.cast_injective (α := ℚ)
  change ((F.M * F.X).map (Int.castRingHom ℚ)).row i j = ((0 : ℤ) : ℚ)
  rw [row_mul, matchF.2.1, ← show read ℚ e z = ((F.M.map (Int.castRingHom ℚ)).row i) from eq,
    cancel, vanish, map_zero, Pi.zero_apply,Int.cast_zero]

theorem public_read (h : OrientedPanel F A) : F.back A * F.X = Aᵀ := by
  obtain ⟨S,p,D,e,ok,matchF,allowed⟩ := h.1
  ext i j
  let z := (Aᵀ.map (Int.castRingHom ℚ)).row i
  have mem : z ∈ Actual.readings ℚ A := Submodule.subset_span ⟨i,rfl⟩
  have adm := allowed _ (mem_copies.mpr ⟨z,mem,rfl⟩)
  apply Int.cast_injective (α := ℚ)
  change ((F.back A * F.X).map (Int.castRingHom ℚ)).row i j = z j
  rw [PortMap.Panel.back,row_mul,matchF.2.1,row_mul,matchF.2.2,cancel]
  rw [restore ok adm]
  simp [z]

private theorem bounded {S : Shore.Family n} {p : Fin n → ℕ}
    {D : Boards (Domain S) p} (ok : ∀ l, (D l).Valid)
    (w : Ports (Fin n) Empty → ℚ) (b : ∀ j, |w j| ≤ 1) (j : Ports (Fin n) Empty) :
    |pull ℚ D (install ℚ D w) j| ≤ 2 := by
  rcases j with ⟨l,s⟩ | j
  · have x : |blockWord ℚ (install ℚ D w) l ⬝ᵥ (fun k ↦ ((D l).x k : ℚ))| ≤ 1 := by
      rw [readDot,(ok l).apart.1]
      rcases (ok l).left with ⟨zero,_⟩ | one
      · simp [zero]
      simpa [one] using b (.inl (l,0))
    have y : |blockWord ℚ (install ℚ D w) l ⬝ᵥ (fun k ↦ ((D l).y k : ℚ))| ≤ 1 := by
      rw [readDot,(ok l).apart.2]
      rcases (ok l).right with ⟨zero,_⟩ | one
      · simp [zero]
      simpa [one] using b (.inl (l,1))
    fin_cases s <;> simp [pull]
    · exact x.trans (by norm_num)
    · exact y.trans (by norm_num)
    exact (abs_add_le _ _).trans ((add_le_add x y).trans (by norm_num))
  exact j.elim

private theorem pairSmall (h : OrientedPanel F A) (i j : Fin (n*3)) :
    |(F.Y * F.X) i j| ≤ 2 := by
  obtain ⟨S,p,D,e,ok,matchF,_⟩ := h.1
  let z : Fin (n*3) → ℚ := Pi.single i (1 : ℚ)
  have eq : z ᵥ* overQ (F.Y * F.X) =
      read ℚ (ports n) (pull ℚ D (install ℚ D (read ℚ (ports n).symm z))) := by
    rw [show overQ (F.Y * F.X) = overQ F.Y * overQ F.X from Matrix.map_mul,
      ← vecMul_vecMul,matchF.2.2,matchF.2.1,cancel]
  have b : ∀ l, |read ℚ (ports n).symm z l| ≤ 1 := by
    intro l
    simp [z,Pi.single_apply]
    split <;> simp
  have bound : |(z ᵥ* overQ (F.Y * F.X)) j| ≤ 2 := by
    rw [eq]
    exact bounded ok _ b (ports n j)
  have : |((F.Y * F.X) i j : ℚ)| ≤ 2 := by
    simpa [z,overQ,vecMul,dotProduct,Pi.single_apply] using bound
  exact_mod_cast this

theorem stackSmall (h : OrientedPanel F A) (i : Fin (n*3+f)) (j : Fin (n*3)) :
    |(Gain.stack F.Y F.M * F.X) i j| ≤ 2 := by
  cases i using Fin.addCases with
  | left i =>
    rw [Matrix.mul_apply,stack_left]
    exact pairSmall h i j
  | right i =>
    rw [Matrix.mul_apply,stack_right]
    change |(F.M * F.X) i j| ≤ 2
    simp [killed h]

end GroupOptimization.GeneralDeltaIP.Terminals.PanelProof
