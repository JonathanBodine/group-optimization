import GeneralDeltaIP.GridGood.Grade

/-! # A repeated minor survives a bounded change on at least one block -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Replication GroupOptimization.GeneralDeltaIP.Flag

theorem goodBlock : GoodBlock := by
  intro K E _ _ U r V small
  let F := fun n : ℕ ↦ {x : Fin r × E | x.1.val < n}
  have mono : Monotone F := fun _ _ le _ hx ↦ Nat.lt_of_lt_of_le hx le
  have start : F 0 = ∅ := by ext; simp [F]
  have stop : F r = Set.univ := Set.eq_univ_of_forall fun x ↦ x.1.isLt
  obtain ⟨i,hi,same⟩ := good_grade mono start stop small
  let j : Fin r := ⟨i,hi⟩
  let e : E ≃ ↥(F (i+1) \ F i) :=
    { toFun := fun x ↦ ⟨(j,x),Nat.lt_succ_self i,lt_irrefl i⟩
      invFun := fun y ↦ y.val.2
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨k,y⟩,h1,h2⟩
        change k.val < i+1 at h1
        change ¬ k.val < i at h2
        have eq : k = j := Fin.ext (show k.val = i by omega)
        subst k
        rfl }
  have minor := minor_of_grade (U := V) (mono (Nat.le_succ i)) e
  rw [← same] at minor
  suffices eq : copies (grade (repeated U r) (F i) (F (i+1))) e = U by rwa [eq] at minor
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_copies.mp hx
    obtain ⟨z,hz,_,val⟩ := mem_grade.mp hy
    rw [repeated,Submodule.mem_iInf] at hz
    have mem : read K (Prod.mk j) z ∈ U := hz j
    have eq : read K (Prod.mk j) z = read K e y := funext fun a ↦ val (e a)
    rwa [← eq]
  intro hx
  let z : Fin r × E → K := fun a ↦ if a.1 = j then x a.2 else 0
  have mem : z ∈ repeated U r := by
    rw [repeated,Submodule.mem_iInf]
    intro k
    change read K (Prod.mk k) z ∈ U
    by_cases eq : k = j
    · rwa [show read K (Prod.mk k) z = x by ext; simp [z,eq]]
    rw [show read K (Prod.mk k) z = 0 by ext; simp [z,eq]]
    exact U.zero_mem
  have pin (a) (ha : a ∈ F i) : z a = 0 := by
    have ne : a.1 ≠ j := by
      intro h
      change a.1.val < i at ha
      rw [h] at ha
      exact lt_irrefl i ha
    exact ite_eq_right ne
  refine mem_copies.mpr ⟨restrictCoords K _ z, mem_grade.mpr
    ⟨z,mem,pin,fun _ ↦ rfl⟩,funext fun a ↦ ?_⟩
  exact ite_eq_left rfl

end GroupOptimization.GeneralDeltaIP.Grid
