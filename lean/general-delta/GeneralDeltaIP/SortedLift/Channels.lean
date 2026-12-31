import GeneralDeltaChallenges.SortedLift
import GeneralDeltaIP.PortExport.Atom
import TrimodularIP.Sites.Matrix

/-! # Integral readings of the three private channels -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Circuits Binary PortMinor PortSign

variable {n k t : ℕ} {T : Matrix (Fin k) (Fin n) ℤ} {a b z : Fin n → ℤ}
  {u v : Fin t → ℚ}

theorem private_data (g : Given T a b u v) :
    T.IsTotallyUnimodular ∧ LinearIndependent ℚ (rat T).row ∧
      triangle (dual (Cap.rowSpace T)) (observe a) (observe b) := by
  have zero : observe (0 : Fin n → ℤ) = 0 := by ext; simp [observe,dotProduct]
  have silent : channel (dual (Cap.rowSpace T)) 0 := fun _ _ _ _ ↦ .inl rfl
  cases g with
  | none tu full =>
    rw [zero,triangle,sub_zero]
    exact ⟨tu,full,silent,silent,silent⟩
  | edge a u tu full =>
    rw [zero,triangle,sub_zero]
    have ch := channelTU T a tu
    exact ⟨tu.submatrix Fin.succ id, full.comp Fin.succ (Fin.succ_injective _),ch,silent,ch⟩
  | pair a b u v tu full =>
    exact ⟨tu.submatrix (fun i : Fin k ↦ i.succ.succ) Sum.inl,
      (full.comp Fin.succ (Fin.succ_injective _)).comp Fin.succ (Fin.succ_injective _),
      readTriangle T a b tu⟩

private theorem readings (g : Given T a b u v) (hz : Circuit (null T) z) :
    |a ⬝ᵥ z| ≤ 1 ∧ |b ⬝ᵥ z| ≤ 1 ∧ |a ⬝ᵥ z - b ⬝ᵥ z| ≤ 1 := by
  obtain ⟨tu,_,ca,cb,cab⟩ := private_data g
  let x := fun i ↦ (z i : ℚ)
  have h : atom (dual (Cap.rowSpace T)) x := by
    rw [Cap.dual_rowSpace]
    exact circuitAtom T z hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h.2.1
  have le : |x j| ≤ 1 := by
    unfold x
    exact_mod_cast (TrimodularIP.Sites.UnitSpace.of_null tu).unit z hz j
  have unit (f : Form (Fin n)) (hf : channel (dual (Cap.rowSpace T)) f) : |f x| ≤ 1 := by
    rcases hf x h j hj with e | e
    · simp [e]
    exact e.trans_le le
  have obs (w : Fin n → ℤ) : observe w x = ((w ⬝ᵥ z : ℤ) : ℚ) := by
    simp [observe,x,dotProduct]
  have ha := unit _ ca
  have hb := unit _ cb
  have hd := unit _ cab
  simp only [LinearMap.sub_apply,obs] at ha hb hd
  exact_mod_cast And.intro ha (And.intro hb hd)

theorem endpoints (g : Given T a b u v) (hz : Circuit (null T) z) :
    ∃ i j : Fin 3, ∀ (c : Fin n → ℤ) (N : ℕ) (h : Fin 3 → ℤ),
      shift a b c N h ⬝ᵥ z = N * (c ⬝ᵥ z) + (h i - h j) := by
  obtain ⟨ha,hb,hd⟩ := readings g hz
  simp only [abs_le] at ha hb hd
  have opts :
      (a ⬝ᵥ z = 0 ∧ b ⬝ᵥ z = 0) ∨ (a ⬝ᵥ z = 1 ∧ b ⬝ᵥ z = 0) ∨
      (a ⬝ᵥ z = -1 ∧ b ⬝ᵥ z = 0) ∨ (a ⬝ᵥ z = 0 ∧ b ⬝ᵥ z = 1) ∨
      (a ⬝ᵥ z = 0 ∧ b ⬝ᵥ z = -1) ∨ (a ⬝ᵥ z = 1 ∧ b ⬝ᵥ z = 1) ∨
      (a ⬝ᵥ z = -1 ∧ b ⬝ᵥ z = -1) := by omega
  simp only [shift,add_dotProduct,smul_dotProduct,smul_eq_mul]
  rcases opts with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ <;> simp only [p,q]
  · exact ⟨0,0,fun _ _ _ ↦ by ring⟩
  · exact ⟨0,1,fun _ _ _ ↦ by ring⟩
  · exact ⟨1,0,fun _ _ _ ↦ by ring⟩
  · exact ⟨1,2,fun _ _ _ ↦ by ring⟩
  · exact ⟨2,1,fun _ _ _ ↦ by ring⟩
  · exact ⟨0,2,fun _ _ _ ↦ by ring⟩
  · exact ⟨2,0,fun _ _ _ ↦ by ring⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
