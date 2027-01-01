import GeneralDeltaIP.Paper6.PotentialLift

/-! # Three-terminal selection labels have bounded degree and short readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Component

variable (J : Component) (D : J.Plans) {d : ℕ} {H : Type} [AddCommGroup H]

def reading (u : Fin J.s × Fin 3) : Reading (J.N D) :=
  (J.terminal D u.1 (u.2+1), J.terminal D u.1 u.2)

def budget := ∑ i, 3 * (J.T i).m

theorem atTerminal (z : Fin (J.N D) → ℤ) (j : Fin J.s) (a : Fin 3) :
    value z (J.terminal D j a) = value (J.project z) (J.p j a) := by
  rw [terminal]
  cases J.p j a <;> rfl

theorem read_eq (z : Fin (J.N D) → ℤ) (u : Fin J.s × Fin 3) :
    diff (J.reading D u) z = J.key u.1 (J.project z) u.2 := by
  simp only [reading,diff,atTerminal,key]

theorem short (B : J.PlansFor) : Short (J.expanded (J.networks B))
    (J.reading (J.networks B)) J.budget := by
  intro x y hx hy
  simp only [read_eq,Fintype.sum_prod_type,budget,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  apply sum_le_sum
  intro i _
  refine le_trans (sum_le_sum fun k _ ↦
    (B i).distance (readKey B hx i).1 (readKey B hy i).1 k) ?_
  simp

def Labels (d : ℕ) (f : J.Point → H) :=
  ∃ (a : (Fin J.n → ℤ) →+ H) (c : H) (b : ℕ) (t : Fin b → J.Point → H),
    (∀ i, ∃ S : Finset (Fin J.s), S.card ≤ d ∧ ∀ x y,
      (∀ j ∈ S, x.2 j = y.2 j) → t i x = t i y) ∧
    ∀ x, f x = a x.1 + c + ∑ i, t i x

def coordinates (j : Fin J.s) : Finset (Fin (J.N D)) :=
  univ.biUnion fun k ↦ (J.terminal D j k).toFinset.image Prod.fst

theorem coordinates_size (j : Fin J.s) : (J.coordinates D j).card ≤ 3 := by
  refine card_biUnion_le.trans (le_trans
    (b := ∑ _ : Fin 3, (1:ℕ)) (sum_le_sum fun a _ ↦ ?_) (by simp))
  refine card_image_le.trans ?_
  cases J.terminal D j a <;> simp

theorem selected (h : J.Live) (x y : Fin (J.N D) → ℤ) (S T : Finset (Fin (J.N D)))
    (j : Fin J.s) (agree : ∀ i ∈ J.coordinates D j, i ∈ S ↔ i ∈ T) :
    (J.answer D h (patch x y S)).2 j = (J.answer D h (patch x y T)).2 j := by
  have e (k) : value (patch x y S) (J.terminal D j k) = value (patch x y T) (J.terminal D j k) := by
    cases a : J.terminal D j k with
    | none => rfl
    | some v =>
      have m := agree v.1 (mem_biUnion.mpr ⟨k,mem_univ _,by simp [a]⟩)
      simp only [value,atLit,patch,m]
  apply congrArg ((J.T j).best (h j))
  funext i
  simpa only [key,← atTerminal] using congrArg₂ (· - ·) (e (i+1)) (e i)

theorem spike_degree (h : J.Live) (x y : Fin (J.N D) → ℤ)
    (a : (Fin J.n → ℤ) →+ H) :
    PolyHit.Degree (3*d+1) (fun S ↦ a (J.answer D h (patch x y S)).1) := by
  let g := fun (i : Fin J.n) (S : Finset (Fin (J.N D))) (u : Fin J.n) ↦
    if i = u then patch x y S (i.castAdd (J.extra D)) else 0
  have eq : (fun S ↦ a (J.answer D h (patch x y S)).1) = fun S ↦ ∑ i, a (g i S) := by
    funext S
    rw [← map_sum]
    congr 1
    ext u
    simp [answer,standard,project,g]
  rw [eq]
  refine PolyHit.Degree.sum (f := fun i S ↦ a (g i S)) fun i _ ↦
    PolyHit.localDegree {i.castAdd (J.extra D)} _ (by simp) ?_
  intro X Y p
  simp only [g,patch,p _ (mem_singleton_self _)]

theorem localTags (h : J.Live) {f : J.Point → H} (hf : J.Labels d f) :
    Local (3*d+1) (f ∘ J.answer D h) := by
  obtain ⟨a,c,b,t,dep,e⟩ := hf
  intro x y
  simp only [Function.comp_apply,e]
  refine ((J.spike_degree D h x y a).add (PolyHit.localDegree ∅ (fun _ ↦ c)
    (by simp) (fun _ _ _ ↦ rfl))).add ?_
  refine PolyHit.Degree.sum (f := fun i S ↦ t i (J.answer D h (patch x y S))) ?_
  intro i _
  obtain ⟨R,k,p⟩ := dep i
  refine PolyHit.localDegree (R.biUnion (J.coordinates D)) _ ?_ ?_
  · refine card_biUnion_le.trans ((sum_le_sum fun j _ ↦ J.coordinates_size D j).trans ?_)
    simp
    omega
  intro S T agree
  exact p _ _ fun j m ↦ J.selected D h x y S T j fun v hv ↦
    agree _ (mem_biUnion.mpr ⟨j,m,hv⟩)

theorem compatibleTags (h : J.Live) {f : J.Point → H} (hf : J.Labels d f) :
    Compatible (J.reading D) (f ∘ J.answer D h) := by
  obtain ⟨a,c,b,t,dep,e⟩ := hf
  let A : (Fin (J.N D) → ℤ) →+ H :=
    { toFun := fun x ↦ a (J.project x)
      map_zero' := map_zero a
      map_add' := fun x y ↦ map_add a (J.project x) (J.project y) }
  refine ⟨A,fun x y eq ↦ ?_⟩
  have same (i) : t i (J.answer D h x) = t i (J.answer D h y) := by
    obtain ⟨_,_,p⟩ := dep i
    refine p _ _ fun j _ ↦ congrArg ((J.T j).best (h j)) ?_
    funext k
    simpa only [read_eq] using eq (j,k)
  simp only [Function.comp_apply,e,same,add_sub_add_right_eq_sub,map_sub]
  rfl

end Component

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
