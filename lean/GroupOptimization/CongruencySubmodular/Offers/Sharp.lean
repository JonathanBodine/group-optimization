import GroupOptimization.CongruencySubmodular.Offers.Blocks

noncomputable section
namespace GroupOptimization.CongruencySubmodular.Offers.Blocks

open GroupOptimization.Positive Local.Prime GroupSFM Tables Finset TableDepth
open scoped Classical

variable {G : Type} [AddCommGroup G] {n d k : ℕ}
variable (v : Fin k × Fin d ≃ Fin n) (g : Fin k → G)

theorem uncross {R : Type} [AddCommGroup R] [Preorder R]
    {F : Finset (Fin n) → R} (h : ∀ X Y, slack F X Y = 0) :
    Uncross univ (block v g) F := by
  intro j X _ Y _ a b ha hb
  have first : ∀ W, (block v g j).Offers W (g j,(0 : R)) :=
    fun W ↦ (available v g j W _).mpr (.inl rfl)
  have second (W) (hw : quiet v j W) : (block v g j).Offers W (0,(0 : R)) :=
    (available v g j W _).mpr (.inr ⟨hw,rfl⟩)
  rw [available] at ha hb
  rcases ha with rfl|⟨hx,rfl⟩ <;> rcases hb with rfl|⟨hy,rfl⟩
  · exact ⟨_,_,first _,first _,rfl,by simp [h]⟩
  · exact ⟨_,_,second _ (fun i hi ↦ hy i (mem_inter.mp hi).2),first _,by simp,by simp [h]⟩
  · exact ⟨_,_,second _ (fun i hi ↦ hx i (mem_inter.mp hi).1),first _,rfl,by simp [h]⟩
  · exact ⟨_,_,second _ (fun i hi ↦ hx i (mem_inter.mp hi).1),
      second _ (fun i hi ↦ (mem_union.mp hi).elim (hx i) (hy i)),rfl,by simp [h]⟩

private theorem closed : RingFamily (univ : Finset (Finset (Fin n))) :=
  ⟨fun _ _ _ _ ↦ mem_univ _,fun _ _ _ _ ↦ mem_univ _⟩

private theorem castCard (R : Type) [AddCommMonoidWithOne R] (X Y : Finset (Fin n)) :
    ((X ∪ Y).card : R) + ((X ∩ Y).card : R) = (X.card : R) + Y.card := by
  rw [← Nat.cast_add,← Nat.cast_add,card_union_add_card_inter]

theorem sharp (hf : ZeroFree univ g) (d : ℕ) :
    SharpTransversal G d (d*k) ∧ SharpEnumeration G d (d*k) := by
  let n := d*k
  let v : Fin k × Fin d ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp only [n,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm k d])
  constructor
  · refine ⟨Fin n,inferInstance,inferInstance,univ,0,0,k,block v g,gain,
      closed,mem_univ _,wellFormed v g,loss_submodular,by simp [gain],
      uncross v g ?_,defaults v g,?_,?_⟩
    · intro X Y
      unfold slack gain
      linarith [castCard ℝ X Y]
    · intro X _ w hw hp hz
      obtain ⟨rfl,he⟩ := forced v g hf X w hw (mem_singleton.mp hz)
      simp [gain,penalties,he] at hp
    · intro P hit
      simpa only [Fintype.card_fin] using hits_all P hit
  · let f := fun X : Finset (Fin n) ↦ -(X.card : ℚ)
    have only (X w) (hx : Feasible univ 0 0 0 (block v g) X w) :
        X = ∅ ∧ w = 0 := by
      obtain ⟨he,hw⟩ := forced v g hf X w hx.2.1 hx.2.2
      exact ⟨he,funext hw⟩
    refine ⟨n,univ,0,0,0,k,block v g,f,closed,wellFormed v g,?_,uncross v g ?_,?_,?_⟩
    · intro X Y _ _
      unfold f
      linarith [castCard ℚ X Y]
    · intro X Y
      simp only [slack,Pi.neg_apply,f,neg_neg]
      linarith [castCard ℚ X Y]
    · refine ⟨∅,0,⟨mem_univ _,?_,by simp [total]⟩,?_⟩
      · intro j
        exact (available v g j ∅ _).mpr (.inr ⟨by simp [quiet],rfl⟩)
      · intro X w hw
        obtain ⟨rfl,rfl⟩ := only X w hw
        exact le_rfl
    · rintro h' lt S w hm ⟨P,Q,_,_,cq,hl⟩
      obtain ⟨rfl,_⟩ := only S w hm.1
      have ha : AttainsMinimum (pin univ P Q) (-gain) ∅ := by
        refine ⟨hl.1.1,fun X hx ↦ ?_⟩
        have le : f ∅ ≤ f X := hl.1.2 hx
        simp [f] at le
        simpa [gain] using le
      have hc : n ≤ Q.card := by simpa using excludes_all P Q ha
      exact lt.not_ge (hc.trans cq)

end GroupOptimization.CongruencySubmodular.Offers.Blocks
