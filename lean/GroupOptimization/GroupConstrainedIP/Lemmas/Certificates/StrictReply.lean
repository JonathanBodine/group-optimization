import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictVal

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits
open scoped Classical
variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

def decode (n : ℕ) (y : Value) : Fractions n :=
  letI : Nonempty (Fractions n) := ⟨whole 0⟩
  Function.invFun Value.fractions y

@[simp] theorem decode_exact (D : Fractions n) : decode n (.fractions D) = D := by
  have h : Function.Injective (@Value.fractions n) := by
    have aux {x y : Vec ℚ n} (e : Value.rats x = .rats y) : x = y := by
      unfold Value.rats at e
      injection e with _ h
      exact funext fun i ↦ Value.rat.inj (congrFun h i)
    rintro ⟨u,f,_⟩ ⟨v,g,_⟩ e
    obtain ⟨h,g⟩ := Value.pair.inj e
    congr 1
    · exact funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun (aux h) i)
    exact funext fun i ↦ Nat.cast_injective (R := ℚ) (congrFun (aux g) i)
  let _ : Nonempty (Fractions n) := ⟨whole 0⟩
  unfold decode
  exact Function.leftInverse_invFun h D

def submit (m n : ℕ) : Value → Value
  | .pair (.pair (.bit a) (.bit t)) (.pair x y) =>
    if a then
      if t then .pair (.pair (.idx 1) x) x
      else .pair (.pair (.idx 2) (.pair x (.pair y (.integerVector (step m (decode n y)))))) x
    else .pair (.pair (.idx 0) (.bit false)) (.bit false)
  | _ => .pair (.pair (.idx 0) (.bit false)) (.bit false)

def solved (A : Mat ℤ p n) (b : Vec ℤ p) (w : Fractions n) (L : Labelling.{0} n)
    (out : Value) : Prop :=
  ∃ a : LinearReply n, a.Correct (region A b) w.val L.γ ∧
    ((out = .pair a.encode (.bit false) ∧ a = .infeasible) ∨
    ∃ v : Fractions n, out = .pair a.encode (.fractions v) ∧
      ((overQ A).rank = n → Vertex A (intVec ℚ b) v.val) ∧
      region A b (toReal v.val) ∧
      ∀ y, region A b y →
        toReal (a.workingCost w.val) ⬝ᵥ toReal v.val ≤ toReal (a.workingCost w.val) ⬝ᵥ y)

def reply (s : LPSolver) (A : Mat ℤ p n) (b : Vec ℤ p) (w : Fractions n) (m : ℕ) :=
  submit m n (result s A (whole b) (opposite w))

theorem solveMin (ok : LPCorrect s) (A : Mat ℤ p n) (b : Vec ℤ p) (w : Fractions n)
    (L : Labelling.{0} n) : solved A b w L (reply s A b w L.m) := by
  have h := correct ok A (whole b) (opposite w)
  rw [whole_val,opposite_val] at h
  unfold reply
  rcases h with ⟨v,e,hy,he,lt⟩|⟨x,d,e,hx,hd,hc⟩|⟨x,y,e,hx,hy,he,hc,ver⟩
  · rw [e]
    refine ⟨.infeasible,?_,.inl ⟨rfl,rfl⟩⟩
    intro z hz
    apply farkas (A := A) hy he lt (z := z)
    rw [cast_int]
    exact hz
  · rw [e]
    have a := unbounded (b := b) (w := w) L hx hd hc
    refine ⟨.unbounded x d (step L.m d),a,.inr ⟨x,?_,?_,a.1,?_⟩⟩
    · simp only [submit,ite_true,Bool.false_eq_true,ite_false,decode_exact,LinearReply.encode]
    · intro rank
      simpa only [whole_val] using rayVertex ok e rank
    intro y _
    simp [LinearReply.workingCost]
  rw [e]
  have hf := real_feasible (A := A) hx
  rw [cast_int] at hf
  have best (z) (hz : region A b z) : toReal w.val ⬝ᵥ toReal x.val ≤ toReal w.val ⬝ᵥ z := by
    have h := LP.optimal (A := A) hy he hc rfl (z := z) (by rw [cast_int];exact hz)
    have eq : toReal (-w.val) = -toReal w.val := by ext;simp [toReal,ratVec]
    rwa [eq,neg_dotProduct,neg_dotProduct,neg_le_neg_iff] at h
  exact ⟨.optimal x,⟨hf,best⟩,.inr ⟨x,rfl,ver,hf,best⟩⟩

end GroupOptimization.GroupConstrainedIP.Certificates
