import GeneralDeltaChallenges.AstraPlanarPricing
import GeneralDeltaIP.AstraPlanar.Partition
import GeneralDeltaIP.FlowScalar.Mesh

/-! # Real arc costs by paired rounding and binary exchange -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar
open scoped Classical
namespace Mesh
variable {p m : ℕ} {x : Arc p m → ℤ}

open private merge rim_pair from GeneralDeltaIP.FlowScalar.Interlace
open private demanded from GeneralDeltaIP.FlowScalar.Mesh

variable {a b c d : ℕ} {X S T : Finset ℕ} {γ : Arc p m → ℝ} {W : Finset ℕ → ℝ}

theorem finiteLeast (γ : Arc p m → ℝ) : ∃ W, Least γ W := by
  have ex (S) : ∃ w, Slots p m S →
      (∃ x, Binary x ∧ selected x = S ∧ total γ x = w) ∧
      ∀ y, Binary y → selected y = S → w ≤ total γ y := by
    by_cases h : Slots p m S
    · let L := {x : Arc p m → ℤ | Binary x ∧ selected x = S}
      have fin : L.Finite :=
        (Set.Finite.pi fun _ : Arc p m ↦ Set.finite_Icc (0:ℤ) 1).subset
          fun _ hx i _ ↦ hx.1.1 i
      obtain ⟨x,hx,best⟩ := Set.exists_min_image L (total γ) fin ((flowSets p m).2 S h)
      exact ⟨_,fun _ ↦ ⟨⟨x,hx.1,hx.2,rfl⟩,fun y hy sy ↦ best y ⟨hy,sy⟩⟩⟩
    exact ⟨0,fun g ↦ False.elim (h g)⟩
  choose W h using ex
  exact ⟨W,h⟩

theorem Least.attains (hw : Least γ W) (s : Slots p m S) :
    ∃ H, Admissible p m S H ∧ total γ (wire H) = W S := by
  obtain ⟨x,hx,rfl,e⟩ := (hw S s).1
  obtain ⟨H,g,rfl⟩ := (gridFlows x s).mp ⟨hx.1,(boundary hx).2⟩
  exact ⟨H,g,e⟩

theorem Least.below (hw : Least γ W) {H} (s : Slots p m S) (h : Admissible p m S H) :
    W S ≤ total γ (wire H) :=
  (hw S s).2 _ (wire_binary s h).1 (wire_binary s h).2

theorem pair_total (γ : Arc p m → ℝ) {x y a b : Arc p m → ℤ}
    (eq : ∀ e, x e + y e = a e + b e) : total γ x + total γ y = total γ a + total γ b := by
  simp only [total,← sum_add_distrib,← mul_add,← Int.cast_add,eq]

theorem wire_total {H K A B : Height} (γ : Arc p m → ℝ) (eq : ∀ r a, H r a + K r a = A r a + B r a) :
    total γ (wire H) + total γ (wire K) = total γ (wire A) + total γ (wire B) := by
  apply pair_total
  rintro ⟨r,a,i⟩
  fin_cases i <;> simp [wire] <;>
    linarith only [eq r a,eq (r.val+1) a,eq r (a.val+1),eq (r.val+1) (a.val+1)]

private theorem interlace (hw : Least γ W) (q : Quad p m X a b c d)
    (s : Slots p m S) (t : Slots p m T)
    (eq : ∀ k, rim p S k + rim p T k = rim p (addPair X a c) k + rim p (addPair X b d) k) :
    W (addPair X a c) + W (addPair X b d) ≤ W S + W T := by
  have gap (k) : rim p (addPair X a c) k ≤ rim p (addPair X b d) k ∧
      rim p (addPair X b d) k ≤ rim p (addPair X a c) k + 1 := by
    have ab := q.ab
    have bc := q.bc
    have cd := q.cd
    rw [rim_pair _ _ (ab.trans bc) q.na q.nc,rim_pair _ _ (bc.trans cd) q.nb q.nd]
    split_ifs <;> omega
  obtain ⟨H,h,eh⟩ := hw.attains s
  obtain ⟨K,g,eg⟩ := hw.attains t
  have low := hw.below q.ac (merge (Or.inl rfl) h g fun k ↦ by rw [eq]; have := gap k; omega)
  have high := hw.below q.bd (merge (Or.inr rfl) h g fun k ↦ by rw [eq]; have := gap k; omega)
  rw [← eh,← eg]
  exact (add_le_add low high).trans_eq (wire_total _ fun r a ↦ by omega)

theorem interlaced (hw : Least γ W) (q : Quad p m X a b c d) :
    W (addPair X a c) + W (addPair X b d) ≤
      min (W (addPair X a b) + W (addPair X c d)) (W (addPair X a d) + W (addPair X b c)) := by
  refine le_min (interlace hw q q.left q.right ?_) (interlace hw q q.ad q.mid ?_)
  · intro k
    rw [rim_pair _ _ q.ab q.na q.nb,rim_pair _ _ q.cd q.nc q.nd,
      rim_pair _ _ (q.ab.trans q.bc) q.na q.nc,rim_pair _ _ (q.bc.trans q.cd) q.nb q.nd]
    ring
  intro k
  rw [rim_pair _ _ (q.ab.trans (q.bc.trans q.cd)) q.na q.nd,rim_pair _ _ q.bc q.nb q.nc,
    rim_pair _ _ (q.ab.trans q.bc) q.na q.nc,rim_pair _ _ (q.bc.trans q.cd) q.nb q.nd]
  ring


theorem Least.lower (hw : Least γ W) (h : Slots p m S)
    {x : Arc p m → ℤ} (hx : ∀ e, Bit (x e)) (netx : net tail head x = demand p S) :
    W S ≤ total γ x := by
  obtain ⟨H,g,rfl⟩ := (gridFlows x h).mp ⟨hx,netx⟩
  exact hw.below h g

theorem Least.four (hw : Least γ W) : Four p m W := by
  intro X a b c d q
  refine (interlaced hw q).antisymm ?_
  obtain ⟨H,g,hH⟩ := hw.attains q.ac
  obtain ⟨K,f,hK⟩ := hw.attains q.bd
  obtain ⟨hx,nx⟩ := (gridFlows _ q.ac).mpr ⟨H,g,rfl⟩
  obtain ⟨hy,ny⟩ := (gridFlows _ q.bd).mpr ⟨K,f,rfl⟩
  have ac := demanded p (q.ab.trans q.bc) q.na q.nc
  have bd := demanded p (q.bc.trans q.cd) q.nb q.nd
  have surplus : net tail head (wire K : Arc p m → ℤ) (.inl a) <
      net tail head (wire H : Arc p m → ℤ) (.inl a) := by
    rw [nx,ny,ac,bd]
    simp [unit,q.ab.ne',(q.ab.trans (q.bc.trans q.cd)).ne',(q.ab.trans q.bc).ne']
  obtain ⟨v,x,y,lt,bx,by',eq,mx,my⟩ :=
    binaryExchange tail head _ _ _ hx hy surplus
  rw [nx,ny,ac,bd] at lt
  have dest : v = .inl b ∨ v = .inl d := by
    unfold unit at lt
    by_contra! no
    rw [ite_eq_right (Ne.symm no.1),ite_eq_right (Ne.symm no.2)] at lt
    split_ifs at lt <;> omega
  rw [← hH,← hK,← pair_total γ eq]
  rw [add_comm (total γ x)]
  rcases dest with rfl | rfl
  · refine min_le_of_right_le (add_le_add (hw.lower q.ad by' ?_) (hw.lower q.mid bx ?_))
    · funext w
      rw [my,ny,bd,demanded p (q.ab.trans (q.bc.trans q.cd)) q.na q.nd]
      ring
    funext w
    rw [mx,nx,ac,demanded p q.bc q.nb q.nc]
    ring
  refine min_le_of_left_le (add_le_add (hw.lower q.left by' ?_) (hw.lower q.right bx ?_))
  · funext w
    rw [my,ny,bd,demanded p q.ab q.na q.nb]
    ring
  funext w
  rw [mx,nx,ac,demanded p q.cd q.nc q.nd]
  ring


theorem leastCosts : LeastCosts :=
  fun γ ↦ ⟨finiteLeast γ,fun _ h ↦ h.four⟩

end Mesh

end GroupOptimization.GeneralDeltaIP.Astra.Planar
