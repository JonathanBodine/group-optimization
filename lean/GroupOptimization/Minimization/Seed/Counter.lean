import GroupOptimization.Minimization.Seed.Short

namespace GroupOptimization.GroupSFM.Machine.Seed

variable {N B m : ℕ} {o : Oracle} {x y z : Value} {p : Code}

/-- The last index visited in a positive length vector is its length minus one.
Subtracting recovers the discrete unit without inspecting any label values. -/
def countUnit (p : Code) :=
  (p.pair (.loop p p (right.comp left))).comp (.prim .sub)

theorem countUnit_short (h : Short o N B x p (.idx m) 5) (hp : 0 < m) (hm : m ≤ N)
    (hw : x.words ≤ N) (hx : x.width ≤ B) :
    Short o N B x (countUnit p) (.idx 1) (3*N+22) := by
  let s : ℕ → Value := fun j ↦ .idx (if j = 0 then m else j-1)
  have loop : Short o N B x (.loop p p (right.comp left)) (.idx (m-1)) (3*N+13) := by
    have step (i : Fin m) : Short o N B (.pair x (.pair (.idx i.val) (s i.val)))
        (right.comp left) (s (i.val+1)) 3 := by
      have hv : (if i.val = 0 then m else i.val-1) ≤ N := by split <;> omega
      have h1 : Short o N B (.pair x (.pair (.idx i.val) (s i.val))) right
          (.pair (.idx i.val) (s i.val)) 1 := by
        apply Short.prim rfl <;> simp [Value.words,Value.width,s] <;> omega
      have h2 : Short o N B (.pair (.idx i.val) (s i.val)) left (.idx i.val) 1 := by
        apply Short.prim rfl <;> simp [Value.words,Value.width,s]; omega
      have t := h1.comp h2
      simpa [s] using t
    choose c he ht hb hs using step
    obtain ⟨a,ha,at',ab,as'⟩ := h
    have e : Exec o p x a (s 0) := ha
    have run := Exec.loop (y := s) ha e he
    have last : s m = .idx (m-1) := by simp [s,hp.ne']
    rw [last] at run
    have bound : (Cost.many c).time ≤ (3*N+1) * unitCost N := by
      have ht' : ∑ i, (c i).time ≤ m * (3 * unitCost N) := by
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ ht i)
      have hv := Nat.mul_le_mul_right (3 * unitCost N) hm
      rw [← Nat.mul_assoc N 3, Nat.mul_comm N 3] at hv
      have hg : (m+1)^2 ≤ unitCost N := Nat.pow_le_pow_left (by omega) _
      simp only [Cost.many, Nat.add_mul, one_mul]
      omega
    have bits : (Cost.many c).bits ≤ B := Finset.sup_le (s := Finset.univ) fun i _ ↦ hb i
    refine ⟨_,run,?_,max_le ab (max_le ab bits),by simp [Cost.join,Cost.many,as',hs]⟩
    have := positiveCost N
    rw [Nat.add_mul] at bound
    rw [Nat.add_mul]
    simp only [Cost.join]
    omega
  have sub : Short o N B (.pair (.idx m) (.idx (m-1))) (.prim .sub) (.idx 1) 1 := by
    apply Short.prim (by simp [Prim.eval,show m - (m-1) = 1 by omega]) <;>
      simp [Value.words,Value.width]
    omega
  have ans := (h.pair loop (by simp only [Value.words]; omega)
    (Nat.zero_le _) (Nat.zero_le _)).comp sub
  exact ans.mono (by omega)

def prepare : Code :=
  let len := (right.comp left).comp (.prim .len)
  let unit := countUnit len
  .pair (.pair unit unit) (.pair left right)

set_option maxHeartbeats 900000 in
theorem prepare_short {v : Fin m → Value} (hp : 0 < m)
    (hw : (x.pair ((Value.vec m v).pair z)).words ≤ N)
    (hx : (x.pair ((Value.vec m v).pair z)).width ≤ B) :
    let src := x.pair ((Value.vec m v).pair z)
    Short o N B src prepare (.pair (seed false) src) (6*N+52) := by
  intro src
  have hm : m ≤ N := by simp only [Value.words] at hw; omega
  have hs := hw
  have hb := hx
  simp only [Value.words,Value.width] at hw hx
  have a : Short o N B src left x 1 := by
    apply Short.prim rfl <;> (try simp only [src,Value.words,Value.width]) <;> omega
  have b : Short o N B src right ((Value.vec m v).pair z) 1 := by
    apply Short.prim rfl <;> simp only [src,Value.words,Value.width] <;> omega
  have d : Short o N B ((Value.vec m v).pair z) left (.vec m v) 1 := by
    apply Short.prim rfl <;> simp only [Value.words,Value.width] <;> omega
  have k : Short o N B (.vec m v) (.prim .len) (.idx m) 1 := by
    apply Short.prim rfl <;> simp only [Value.words,Value.width] <;> omega
  have len := (b.comp d).comp k
  have one := countUnit_short len hp hm hs hb
  have units := one.pair one (by simp [Value.words]) (Nat.zero_le _) (Nat.zero_le _)
  have body := a.pair b (by simp only [Value.words]; omega) (by omega) (by simp only [Value.width]; omega)
  have result := units.pair body (by simp only [Value.words]; omega) (by simp [Value.width]) hb
  have hle : (3*N+22)+(3*N+22)+2+(1+1+2)+2 ≤ 6*N+52 := by omega
  have ans := result.mono hle
  exact ans

end GroupOptimization.GroupSFM.Machine.Seed
