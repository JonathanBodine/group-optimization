import GroupOptimization.GroupConstrainedIP.Lemmas.Deleted.Directions

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Deleted
open Polyhedra Matrix IP IP.Near GroupSFM GroupSFM.Machine Circuits
open scoped Classical

variable {d p n ω : ℕ}

variable {A : Mat ℤ p n} {J : Finset (Fin n)} {R : Finset (Fin p)} {h k : ℕ}

variable {r : ℕ} {basis : Fin r → R} {τ : Vec ℤ r} {B : Box p n} {z : J → ℤ}
variable {e y : Y (p := p) J} {x : ↥(Jᶜ) → ℤ}

theorem imageQ {I L : Type} [Fintype L] (D : Matrix I L ℤ) (x : L → ℤ) :
    overQ D *ᵥ (fun i ↦ (x i : ℚ)) = fun i ↦ ((D *ᵥ x) i : ℚ) := by
  ext i
  simp [overQ,mulVec,dotProduct]

theorem exactError (hx : E' A J R basis *ᵥ x = τ) :
    ImpliedError A J R basis τ ((M A J - T₀ A J R) *ᵥ x) :=
  ⟨_,by rw [imageQ,hx]; rfl,imageQ _ x⟩

theorem error_eq (hb : ErrorBasis A J R basis) (he : ImpliedError A J R basis τ e)
    (hx : E' A J R basis *ᵥ x = τ) : (M A J - T₀ A J R) *ᵥ x = e := by
  obtain ⟨v,hv,ev⟩ := he
  let D := E' A J R basis
  let L := M A J - T₀ A J R
  let u := fun i ↦ (x i : ℚ)
  have eq : overQ D *ᵥ (u-v) = 0 := by
    rw [mulVec_sub,hv]
    dsimp [D,u]
    rw [imageQ,hx]
    exact sub_self _
  have l : overQ L *ᵥ (u-v) = 0 := by
    ext i
    apply span_zero _ (hb.2 i)
    rintro _ ⟨j,rfl⟩
    exact congrFun eq j
  rw [mulVec_sub,sub_eq_zero] at l
  have h := l.trans ev
  unfold u at h
  rw [imageQ] at h
  exact funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun h i)

theorem top_part (A : Mat ℤ p n) (R : Finset (Fin p)) (x : ↥(Jᶜ) → ℤ) :
    decode J (T₀ A J R *ᵥ x) = x := by
  rw [T₀,fromRows_mulVec,one_mulVec]
  rfl

theorem coordinates : initial A J R *ᵥ y = 0 ↔ T₀ A J R *ᵥ decode J y = y := by
  rw [initial,fromCols_mulVec,neg_mulVec,one_mulVec,neg_add_eq_zero,T₀,fromRows_mulVec,one_mulVec]
  constructor
  · intro h
    ext (i|i)
    · rfl
    exact congrFun h i
  intro h
  exact funext (fun i ↦ congrFun h (.inr i))

/-- The error determined by the row basis converts the trial box back to the
shifted inequalities, with the identity coordinates giving the original variables. -/
theorem trial_iff (hb : ErrorBasis A J R basis) (he : ImpliedError A J R basis τ e) :
    TrialPoint A J R basis B z τ e y ↔
      (T₀ A J R *ᵥ decode J y = y ∧ E' A J R basis *ᵥ decode J y = τ) ∧
        Shifted A J B z (decode J y) := by
  let x := decode J y
  let shift := A.submatrix id (Subtype.val : J → Fin n) *ᵥ z
  let lo := Sum.elim (fun i : ↥(Jᶜ) ↦ B.l i) (B.a - shift)
  let hi := Sum.elim (fun i : ↥(Jᶜ) ↦ B.u i) (B.b - shift)
  have aux (hy : T₀ A J R *ᵥ x = y) (hx : E' A J R basis *ᵥ x = τ) :
      y + e = M A J *ᵥ x := by
    rw [← error_eq hb he hx,sub_mulVec,hy,add_sub_cancel]
  constructor
  · rintro ⟨hl,hu,hy,hx,hg⟩
    have eq := coordinates.mp hy
    have l : lo ≤ M A J *ᵥ x := (sub_le_iff_le_add.mp hl).trans_eq (aux eq hx)
    have u : M A J *ᵥ x ≤ hi := (aux eq hx).symm.trans_le (le_sub_iff_add_le.mp hu)
    rw [M,fromRows_mulVec,one_mulVec] at l u
    exact ⟨⟨eq,hx⟩,fun i ↦ ⟨l (.inl i),u (.inl i)⟩,fun i ↦ l (.inr i),fun i ↦ u (.inr i),hg⟩
  rintro ⟨⟨hy,hx⟩,hw,l,u,hg⟩
  refine ⟨sub_le_iff_le_add.mpr ?_,le_sub_iff_add_le.mpr ?_,coordinates.mpr hy,hx,hg⟩
  · rw [aux hy hx,M,fromRows_mulVec,one_mulVec]
    rintro (i|i)
    · exact (hw i).1
    exact l i
  rw [aux hy hx,M,fromRows_mulVec,one_mulVec]
  rintro (i|i)
  · exact (hw i).2
  exact u i

variable {K : ℕ} {trial : Vec ℤ r → Option (Y (p := p) J)}

theorem safe (hb : ErrorBasis A J R basis) (ht : Trials A J R basis K B z trial) :
    SafeAnswers A J R basis B z trial := by
  rintro _ ⟨τ,y,hen,hy,rfl⟩
  obtain ⟨miss,ok⟩ := ht _ hen
  obtain ⟨e,he⟩ : ∃ e, ImpliedError A J R basis τ e := by
    by_contra hn
    have := miss hn
    rw [hy] at this
    contradiction
  specialize ok e he
  rw [hy] at ok
  exact ((trial_iff hb he).mp ok.1).2

theorem candidate (hb : ErrorBasis A J R basis) (ht : Trials A J R basis K B z trial)
    (hp : TrialBounds A J R basis K) (hx : Shifted A J B z x) :
    ∃ v, Returned A J R basis B trial v ∧ cost J B v ≤ cost J B x := by
  let τ := E' A J R basis *ᵥ x
  let e := (M A J - T₀ A J R) *ᵥ x
  let y := T₀ A J R *ᵥ x
  have hen : Enumerated A J R basis B τ :=
    fun _ ↦ ⟨⟨x,hx.1,le_rfl⟩,⟨x,hx.1,le_rfl⟩⟩
  have he : ImpliedError A J R basis τ e := exactError rfl
  have good : TrialPoint A J R basis B z τ e y := by
    apply (trial_iff hb he).mpr
    rw [show decode J y = x from top_part A R x]
    exact ⟨⟨rfl,rfl⟩,hx⟩
  have ok := (ht τ hen).2 _ he
  cases h : trial τ with
  | none =>
    rw [h] at ok
    exact (ok hp ⟨y,good⟩).elim
  | some u =>
    rw [h] at ok
    have le := ok.2 hp y good
    refine ⟨decode J u,⟨τ,u,hen,h,rfl⟩,?_⟩
    simpa only [Function.comp_apply,y,top_part] using le

theorem optimal (hb : ErrorBasis A J R basis) (ht : Trials A J R basis K B z trial)
    (hp : TrialBounds A J R basis K) : OptimalAnswer A J R basis B z trial := by
  have hs := safe hb ht
  constructor
  · rintro ⟨x,hx⟩
    let S := {v | Returned A J R basis B trial v}
    have sf : S.Finite := by
      apply (Set.finite_Icc (fun i : ↥(Jᶜ) ↦ B.l i) (fun i : ↥(Jᶜ) ↦ B.u i)).subset
      intro v hv
      exact ⟨fun i ↦ ((hs _ hv).1 i).1,fun i ↦ ((hs _ hv).1 i).2⟩
    obtain ⟨v,hv,_⟩ := candidate hb ht hp hx
    obtain ⟨y,hy,hm⟩ := Set.exists_min_image S (cost J B) sf ⟨v,hv⟩
    refine ⟨y,hy,fun u hu ↦ ?_⟩
    obtain ⟨w,hw,le⟩ := candidate hb ht hp hu
    exact (hm w hw).trans le
  intro hn τ hen
  cases e : trial τ with
  | none => rfl
  | some u => exact (hn ⟨_,hs _ ⟨τ,u,hen,e,rfl⟩⟩).elim
end GroupOptimization.GroupConstrainedIP.Deleted
