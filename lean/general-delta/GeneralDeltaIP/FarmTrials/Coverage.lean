import GeneralDeltaIP.FarmTrials.Movement

/-! # A successful trial for every finite-group label fibre -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm.Trials

open Stable

variable {n s B t g : ℕ} {F : Farm n s} {H : Type} [AddCommGroup H] {x : Fin n → ℤ}

def Solved (F : Farm n s) (k t : ℕ) (y : Fin (count n k t) → Fin n → ℤ) :=
  ∀ j, let d := limitsAt n k t j
    (∃ u, F.inBox (low k d) (high k d) u) →
      F.Opt (low k d) (high k d) (digits n k) (scale n k) (y j)

private theorem bestEven (lim : F.Limits B)
    (l : Fin s → (Fin 3 → ℤ) → H) (hx : F.Legal x) (ev : ∀ i, x i % 2 = 0) :
    ∃ y, F.Legal y ∧ (∀ i, y i % 2 = 0) ∧ mark F.path l y = mark F.path l x ∧
      F.score x ≤ F.score y ∧ ∀ u, (∀ i, u i % 2 = 0) → F.Legal u →
      mark F.path l u = mark F.path l y →
      F.tilted (digits n (B+1)) (scale n (B+1)) u ≤
        F.tilted (digits n (B+1)) (scale n (B+1)) y := by
  let S := {u | F.Legal u ∧ (∀ i, u i % 2 = 0) ∧ mark F.path l u = mark F.path l x}
  have fin : S.Finite :=
    (Set.Finite.pi (fun _ : Fin n ↦ Set.finite_Icc (-(2 * (B:ℤ))) (2 * (B:ℤ)))).subset
      (fun _ h i _ ↦ abs_le.mp (even_bound lim h.1 h.2.1 i))
  have mem : x ∈ S := ⟨hx,ev,rfl⟩
  obtain ⟨y,⟨hy,ey,e⟩,top⟩ := Set.exists_max_image S
    (F.tilted (digits n (B+1)) (scale n (B+1))) fin ⟨x,mem⟩
  have bounded (u) (h : u ∈ S) : Box.restricts (B+1) u := fun i ↦ by
    have := even_bound lim h.1 h.2.1 i
    omega
  refine ⟨y,hy,ey,e,?_,fun _ he hu hm ↦ top _ ⟨hu,he,hm.trans e⟩⟩
  exact le_of_not_gt fun gt ↦ (top x mem).not_gt
    (improve (bounded y ⟨hy,ey,e⟩) (bounded x mem) gt)

private theorem temporary (hx : F.Legal x) (w : Fin n → ℤ) (m : ℤ) :
    ∃ z, F.Legal z ∧ (∀ i, |z i - x i| ≤ 1) ∧
      ∀ u, F.Legal u → (∀ i, |u i - x i| ≤ 1) → F.tilted w m u ≤ F.tilted w m z := by
  let S := {u | F.Legal u ∧ ∀ i, |u i - x i| ≤ 1}
  have fin : S.Finite := by
    refine (Set.Finite.pi (fun i ↦ Set.finite_Icc (x i - 1) (x i + 1))).subset ?_
    intro u hu i _
    have a := abs_le.mp (hu.2 i)
    exact ⟨by omega,by omega⟩
  obtain ⟨z,⟨hz,near⟩,top⟩ := Set.exists_max_image S (F.tilted w m) fin
    ⟨x,hx,by simp⟩
  exact ⟨z,hz,near,fun u hu h ↦ top u ⟨hu,h⟩⟩

theorem coverage (hit : ∀ (H : Type) [AddCommGroup H] [Fintype H],
      Fintype.card H ≤ g → PolyHit.HitAt H 3 t)
    (ok : F.Valid) (lim : F.Limits B) {y : Fin (count n (B+1) t) → Fin n → ℤ}
    (solved : Solved F (B+1) t y) :
    F.Covers g y := by
  intro G _ _ card l u hu eu
  let k := B + 1
  obtain ⟨x,hx,ev,tag,price,best⟩ := bestEven lim l hu eu
  obtain ⟨z,hz,near,temp⟩ := temporary hx (digits n k) (scale n k)
  obtain ⟨T,small,optimal⟩ := pinned (hit G card) ok l (digits n k) (scale_pos n k)
    ev hx best hz near temp
  have bound (i) : |x i| ≤ 2 * (k:ℤ) - 1 := by
    have := even_bound lim hx ev i
    unfold k
    omega
  obtain ⟨j,hj,correct⟩ := pin bound ev near T small
  have win := solved j ⟨z,hz,hj⟩
  have eq : y j = z := separates F k (limitsAt n k t j) (y j) z win.1.1 hz win.1.2 hj
    ((optimal _ win.1.1 (correct _ win.1.2)).antisymm (win.2 _ ⟨hz,hj⟩))
  let b := fun i ↦ decide (z i < x i)
  have round : (fun i ↦ 2 * roundAt (y j) b i) = x := by
    funext i
    have h := abs_le.mp (near i)
    have e := ev i
    simp only [roundAt,b,eq,decide_eq_true_eq]
    split <;> omega
  refine ⟨j,win.1.1,b,?_⟩
  dsimp only
  rw [round]
  exact ⟨hx,tag,price⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm.Trials
