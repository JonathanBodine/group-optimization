import GroupOptimization.FirstAppendices.Classification
import GroupOptimization.Minimization.Seed.Bits

namespace GroupOptimization.GroupSFM.Machine.Seed

open Finset Monomial

structure Panel where
  d : ℕ
  r : ℕ
  m : ℕ
  coord : Fin m → Finset (Fin d)
  inj : Function.Injective coord
  selected : Finset (Fin m)
  b : ℕ
  Y : Finset (Fin b)
  hr : AdmittedDegrees d r

namespace Panel

def coordinates (I : Panel) := univ.image I.coord
def choice (I : Panel) := I.selected.image I.coord

/-- Display any finite coordinate system in any order. -/
def display {d m : ℕ} {E : Finset (Finset (Fin d))} (r : ℕ) (hr : AdmittedDegrees d r)
    (b : Fin m ≃ ↥E) (A : Finset (Finset (Fin d))) {l : ℕ} (Y : Finset (Fin l)) : Panel :=
  ⟨d,r,m,fun i ↦ (b i).val,Subtype.val_injective.comp b.injective,
    univ.filter fun i ↦ (b i).val ∈ A,l,Y,hr⟩

theorem display_correct {d m : ℕ} {E : Finset (Finset (Fin d))} (r : ℕ) (hr : AdmittedDegrees d r)
    (b : Fin m ≃ ↥E) {A : Finset (Finset (Fin d))} (ha : A ⊆ E) {l : ℕ} (Y : Finset (Fin l)) :
    (display r hr b A Y).coordinates = E ∧ (display r hr b A Y).choice = A := by
  constructor
  · change (univ.image fun i ↦ (b i).val) = E
    ext S
    simp only [mem_image,mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ ↦ hi ▸ (b i).property,fun hs ↦
      ⟨b.symm ⟨S,hs⟩,by simp⟩⟩
  · change ((univ.filter fun i ↦ (b i).val ∈ A).image fun i ↦ (b i).val) = A
    ext S
    simp only [mem_image,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨i,h,hi⟩ ↦ hi ▸ h,fun hs ↦
      ⟨b.symm ⟨S,ha hs⟩,by simp [hs]⟩⟩

def size (I : Panel) := I.d + I.r + I.m + I.b

def input (I : Panel) : Value :=
  .pair (.pair (.idx I.d) (.idx I.r))
    (.pair (.vec I.m fun i ↦ .mask (I.coord i)) (.pair (.mask I.selected) (.mask I.Y)))

theorem words : Time size (fun I ↦ I.input.words) := by
  have hd : Time size d := Small.base.mono fun I ↦ by unfold size; omega
  have hr : Time size r := Small.base.mono fun I ↦ by unfold size; omega
  have hm : Time size m := Small.base.mono fun I ↦ by unfold size; omega
  have hb : Time size b := Small.base.mono fun I ↦ Nat.le_add_left ..
  have h := ((hd.add (.const 1)).add (hr.add (.const 1))).add (.const 1)
  have hv := ((hm.mul ((hd.add hd).add (.const 1))).add hm).add (.const 1)
  have hy := ((hm.add hm).add (.const 1)).add ((hb.add hb).add (.const 1))
  simp [input,Value.words]
  exact (h.add ((hv.add (hy.add (.const 1))).add (.const 1))).add (.const 1)

@[simp] theorem width (I : Panel) : I.input.width = 0 := by simp [input,Value.width]

def env : Env Panel :=
  ⟨fun _ ↦ silent,size,input,fun _ _ ↦ True,words, (Small.const 0).mono fun I ↦ (width I).le⟩

variable {E : Env Panel}

private theorem singles_program (h : SP E input) :
    SP E (fun I ↦ .mask (support I.choice)) := by
  refine h.fst.fst.mask fun D l hj ↦ ?_
  have s := ((h.fst.fst.pull l).empty.insert hj)
  have k := (h.snd.fst.pull l).len.any (R := fun j i ↦ i ∈ j.1.selected ∧
      j.1.coord i = insert j.2 ∅) fun F a hi ↦ by
    have v := ((h.snd.fst.pull l).pull a).get hi
    exact (((h.snd.snd.fst.pull l).pull a).mem hi).conj
      (((v.subset (s.pull a)).conj ((s.pull a).subset v)).iff fun _ ↦ ⟨fun p ↦ Finset.Subset.antisymm p.1 p.2,
        fun p ↦ ⟨p.le,p.ge⟩⟩)
  exact k.iff fun _ ↦ by simp [choice]

private theorem miss_program (h : SP E input) :
    SP E (fun I ↦ .idx (miss I.coordinates I.choice)) := by
  have a := h.snd.fst.len.any (R := fun I i ↦ I.coord i = ∅) fun D l hi ↦
    (((h.snd.fst.pull l).get hi).card.eq (.zero D)).iff fun _ ↦ card_eq_zero
  have b := h.snd.fst.len.any (R := fun I i ↦ i ∈ I.selected ∧ I.coord i = ∅)
    fun D l hi ↦ ((h.snd.snd.fst.pull l).mem hi).conj
      ((((h.snd.fst.pull l).get hi).card.eq (.zero D)).iff fun _ ↦ card_eq_zero)
  exact ((a.conj b.neg).iff (B := fun I ↦ ∅ ∈ I.coordinates ∧ ∅ ∉ I.choice)
    fun _ ↦ by simp [coordinates,choice]).iteIdx (.one E) (.zero E)

private def higher (I : Panel) := I.selected.filter fun i ↦ 2 ≤ (I.coord i).card

private theorem higher_program (h : SP E input) : SP E (fun I ↦ .mask I.higher) := by
  refine h.snd.fst.len.mask fun D l hi ↦ ?_
  have t := (Run.const D 2).le ((h.snd.fst.pull l).get hi).card
  exact (((h.snd.snd.fst.pull l).mem hi).conj t).iff fun _ ↦ by simp [higher]

private theorem higher_image (I : Panel) : I.higher.image I.coord = large I.choice := by
  simp only [higher,large,choice,filter_image]

private theorem large_program (h : SP E input) :
    SP E (fun I ↦ .idx (large I.choice).card) := by
  refine (higher_program h).card.congr fun I ↦ ?_
  rw [← higher_image,card_image_of_injective _ I.inj]

private theorem valid_program (h : SP E input) :
    SP E (fun I ↦ .idx (valid I.choice).card) := by
  have k := h.snd.fst.len.mask (X := fun I ↦
      I.higher.filter fun i ↦ I.coord i ⊆ support I.choice) fun D l hi ↦
    ((((higher_program h).pull l).mem hi).conj
      (((h.snd.fst.pull l).get hi).subset ((singles_program h).pull l))).iff
      fun _ ↦ by simp only [mem_filter]
  refine k.card.congr fun I ↦ ?_
  unfold valid
  rw [← higher_image,filter_image,card_image_of_injective _ I.inj]

def pos (I : Panel) :=
  if I.r ≤ 1 then miss I.coordinates I.choice else
    5 * (support I.choice).card + 10 * (large I.choice).card + 12 * miss I.coordinates I.choice

def neg (I : Panel) :=
  if I.r ≤ 1 then 1 else (if I.r = 2 then 10 else 9) + 12 * (valid I.choice).card

def score (I : Panel) := penalty I.coordinates I.r I.choice

theorem bounds (I : Panel) : I.pos ≤ 250 ∧ I.neg ≤ 250 := by
  have hm : miss I.coordinates I.choice ≤ 1 := by unfold miss; split <;> omega
  unfold pos neg
  split
  · omega
  next hn =>
    have hd : I.d ≤ 4 := by have := I.hr; unfold AdmittedDegrees at *; omega
    have hs := card_le_univ (support I.choice)
    have hl := card_le_univ (large I.choice)
    have hv := card_le_univ (valid I.choice)
    simp only [Fintype.card_fin,Fintype.card_finset] at hs hl hv
    have ht : 2 ^ I.d ≤ 16 := Nat.pow_le_pow_right (by omega) hd
    split <;> omega

theorem program : SP env (fun I ↦ .signedBinary I.score) := by
  have h : SP env input := Run.arg env
  have hm := miss_program h
  have hc := (h.fst.snd.eq (.const env 2)).iteIdx (Run.const env 10) (Run.const env 9)
  have hk := (Run.const env 5).mul (singles_program h).card
  have hb := (Run.const env 10).mul (large_program h)
  have ha := (Run.const env 12).mul (valid_program h)
  have test := h.fst.snd.le (Run.one env)
  have hp : SP env (fun I ↦ .idx I.pos) :=
    test.iteIdx hm ((hk.add hb).add ((Run.const env 12).mul hm))
  have hn : SP env (fun I ↦ .idx I.neg) := test.iteIdx (.one env) (hc.add ha)
  refine (hp.binaryDiff hn 250 (fun I ↦ I.bounds.1) (fun I ↦ I.bounds.2)).congr fun I ↦ ?_
  congr 1
  unfold score pos neg penalty
  split_ifs <;> push_cast <;> ring

theorem empty_score (I : Panel) (h : I.m = 0) (hr : I.r ≤ 1) : I.score = -1 := by
  have e : I.coordinates = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨i,_,_⟩ := mem_image.mp ha
    have := i.isLt
    omega
  simp [score,penalty,e,hr,miss]

end Panel
end GroupOptimization.GroupSFM.Machine.Seed
