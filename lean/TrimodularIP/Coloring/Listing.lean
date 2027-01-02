import TrimodularIP.Program

/-!
# The indicator tests in the standing setup for internal coloring

Pairs occupy the slots (a,b,b), triples the slots (a,b,c), in increasing
order. The test adds two or three entries in each matrix row. Subtraction
provides the rational zero even on an entirely zero input.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Coloring.Listing

open Matrix Finset Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ}

def accepted (T : Mat ℤ m n) (I : Finset (Fin n)) (p : ℕ) (a b c : Fin n) : Prop :=
  a < b ∧ a ∈ I ∧ b ∈ I ∧ c ∈ I ∧
  ((p = 2 ∧ b = c ∧ ∀ i, T i a + T i b = 0) ∨
   (p = 3 ∧ b < c ∧ ∀ i, T i a + T i b + T i c = 0))

def table (T : Mat ℤ m n) (I : Finset (Fin n)) (p : ℕ) : Value :=
  .vec n fun a ↦ .vec n fun b ↦ .vec n fun c ↦ .bit (decide (accepted T I p a b c))

def input (T : Mat ℤ m n) (I : Finset (Fin n)) (p : ℕ) : Value :=
  .pair (.idx p) (.pair (.integerMatrix T) (.mask I))

section
variable {Ω : Type*} {E : Env Ω} {m n p : Ω → ℕ}
  {T : ∀ u, Mat ℤ (m u) (n u)} {I : ∀ u, Finset (Fin (n u))}
  {a b c : ∀ u, Fin (n u)}

theorem cellCode (ht : Seed.SP E (fun u ↦ .integerMatrix (T u)))
    (hi : Seed.SP E (fun u ↦ .mask (I u))) (hp : Seed.SP E (fun u ↦ .idx (p u)))
    (ha : Seed.SP E (fun u ↦ .idx (a u).val)) (hb : Seed.SP E (fun u ↦ .idx (b u).val))
    (hc : Seed.SP E (fun u ↦ .idx (c u).val)) :
    Seed.SP E (fun u ↦ .bit (decide (accepted (T u) (I u) (p u) (a u) (b u) (c u)))) := by
  have h2 := ht.len.all (R := fun u i ↦ T u i (a u) + T u i (b u) = 0) (by
    intro D l hj
    have row := (ht.pull l).get (i := fun i ↦ i.2) hj
    have x := row.get (i := fun i ↦ a i.1) (ha.pull l)
    have y := row.get (i := fun i ↦ b i.1) (hb.pull l)
    exact ((x.addQ y).eqQ (x.subQ x)).iff fun i ↦ by
      simp only [sub_self,← Int.cast_add,Int.cast_eq_zero])
  have h3 := ht.len.all (R := fun u i ↦ T u i (a u) + T u i (b u) + T u i (c u) = 0) (by
    intro D l hj
    have row := (ht.pull l).get (i := fun i ↦ i.2) hj
    have x := row.get (i := fun i ↦ a i.1) (ha.pull l)
    have y := row.get (i := fun i ↦ b i.1) (hb.pull l)
    have z := row.get (i := fun i ↦ c i.1) (hc.pull l)
    exact (((x.addQ y).addQ z).eqQ (x.subQ x)).iff fun i ↦ by
      simp only [sub_self,← Int.cast_add,Int.cast_eq_zero])
  have pairs := (hp.eq (Seed.Run.const E 2)).conj ((hb.eqFin hc).conj h2)
  have triples := (hp.eq (Seed.Run.const E 3)).conj ((hb.lt hc).conj h3)
  exact ((ha.lt hb).conj ((hi.mem ha).conj ((hi.mem hb).conj
    ((hi.mem hc).conj (pairs.disj triples))))).iff fun _ ↦ Iff.rfl

theorem tableCode (h : Seed.SP E (fun u ↦ input (T u) (I u) (p u))) :
    Seed.SP E (fun u ↦ table (T u) (I u) (p u)) := by
  have hn := h.snd.snd.len
  refine hn.vec fun _ l ha ↦ ?_
  refine (hn.pull l).vec fun _ k hb ↦ ?_
  refine ((hn.pull l).pull k).vec fun _ j hc ↦ ?_
  have src := ((h.pull l).pull k).pull j
  exact cellCode (a := fun i ↦ i.1.1.2) (b := fun i ↦ i.1.2) (c := fun i ↦ i.2)
    src.snd.fst src.snd.snd src.fst ((ha.pull k).pull j) (hb.pull j) hc

end

structure Task where
  m : ℕ
  n : ℕ
  T : Mat ℤ m n
  I : Finset (Fin n)
  p : ℕ
  prime : p = 2 ∨ p = 3

/-- One integer-machine program for all integer matrices and all masks,
including empty rows or columns. Only the discrete unit is needed. -/
theorem timedListing :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n : ℕ} (T : Mat ℤ m n) (I : Finset (Fin n)) (p : ℕ),
      (p = 2 ∨ p = 3) → Runs q d e (m+n) (input T I p) (fun out ↦ out = table T I p) := by
  let N := fun i : Task ↦ i.m + i.n
  let src := fun i : Task ↦ input i.T i.I i.p
  have h : Time N (fun i ↦ (src i).words) := by
    have hm : Time N Task.m := Small.base.mono fun _ ↦ Nat.le_add_right ..
    have hn : Time N Task.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
    have hp : Time N Task.p := (Small.const 3).mono fun i ↦ by have := i.prime; omega
    have row := (hn.add hn).add (.const 1)
    have mat := ((hm.mul row).add hm).add (.const 1)
    simp only [src,input,Value.integerMatrix,Value.words,Value.integerVector,
      Value.rats_words,Value.mask_words,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact ((hp.add (.const 1)).add ((mat.add row).add (.const 1))).add (.const 1)
  let D := make N src h
  have arg : Act D src := Act.arg _ rfl
  have unit : Act D (fun _ ↦ .idx 1) := by
    obtain ⟨_,a⟩ := arg.fst.pair arg.fst
    let x := fun i : Task ↦ Value.pair (.idx i.p) (.idx i.p)
    have step (i) : Seed.Short silent (x i).words (x i).width (x i) Seed.left (.idx i.p) 5 := by
      apply Seed.Short.mono (i := 1) _ (by decide)
      apply Seed.Short.prim rfl <;> simp [x,Value.words,Value.width]
      omega
    choose t he hw hb _ using fun i ↦ Seed.countUnit_short (step i)
      (by have := i.prime; omega) (by simp [x,Value.words]; omega) le_rfl le_rfl
    refine ⟨_,a.comp (q := .rational (Seed.countUnit Seed.left))
      ⟨t,fun i ↦ .rational (he i),?_,a.out.2.mono hb⟩⟩
    exact ((((Small.const 3).mul a.out.1).add (.const 22)).mul
      ((((Small.const 8).mul a.out.1).add (.const 80)).pow 2)).mono hw
  have out : Act D (fun i ↦ table i.T i.I i.p) := by
    obtain ⟨_,run⟩ := Seed.Integral.discrete (E := D) (fun _ ↦ rfl)
      (tableCode (T := Task.T) (I := Task.I) (p := Task.p) (Seed.Run.arg D))
    obtain ⟨_,init⟩ := (unit.pair unit).pair arg
    exact ⟨_,init.comp run⟩
  obtain ⟨q,d,e,hr⟩ := Act.finish (N := N) (src := src) (h := h)
    (accept := fun i y ↦ y = table i.T i.I i.p) out (fun _ ↦ rfl)
  exact ⟨q,d,e,fun {m n} T I p hp ↦ hr ⟨m,n,T,I,p,hp⟩⟩


variable {T : Mat ℤ m n} {I J : Finset (Fin n)} {p : ℕ} {a b c : Fin n}

theorem accepted_iff :
    accepted T I p a b c ↔ a < b ∧ (b = c ∨ b < c) ∧
      ({a,b,c} : Finset _) ⊆ I ∧ ({a,b,c} : Finset _).card = p ∧
      ∀ i, ∑ j ∈ ({a,b,c} : Finset _), T i j = 0 := by
  constructor
  · rintro ⟨hab,ha,hb,hc,⟨rfl,rfl,h⟩|⟨rfl,hbc,h⟩⟩
    · refine ⟨hab,Or.inl rfl,by simp [insert_subset_iff,ha,hb],by simp [hab.ne],fun i ↦ ?_⟩
      simpa [hab.ne] using h i
    refine ⟨hab,Or.inr hbc,by simp [insert_subset_iff,ha,hb,hc],
      by simp [hab.ne,(hab.trans hbc).ne,hbc.ne],
      fun i ↦ ?_⟩
    simpa [hab.ne,(hab.trans hbc).ne,hbc.ne,add_assoc] using h i
  rintro ⟨hab,hs,hi,rfl,h⟩
  refine ⟨hab,hi (by simp),hi (by simp),hi (by simp),?_⟩
  rcases hs with rfl|hbc
  · exact Or.inl ⟨by simp [hab.ne],rfl,fun i ↦ by simpa [hab.ne] using h i⟩
  exact Or.inr ⟨by simp [hab.ne,(hab.trans hbc).ne,hbc.ne],hbc,
    fun i ↦ by simpa [hab.ne,(hab.trans hbc).ne,hbc.ne,add_assoc] using h i⟩

/-- Each size-p subset has an increasing tuple with the prescribed padding. -/
theorem sorted_slot (hp : p = 2 ∨ p = 3) (hj : J.card = p) :
    ∃ a b c : Fin n, a < b ∧ (b = c ∨ b < c) ∧ ({a,b,c} : Finset _) = J := by
  rcases hp with rfl|rfl
  · let f := J.orderEmbOfFin hj
    have h := f.strictMono (show (0 : Fin 2) < 1 by decide)
    refine ⟨f 0,f 1,f 1,h,Or.inl rfl,eq_of_subset_of_card_le ?_ ?_⟩
    · simp [insert_subset_iff,f,J.orderEmbOfFin_mem]
    · simp [hj,h.ne]
  let f := J.orderEmbOfFin hj
  have h := f.strictMono (show (0 : Fin 3) < 1 by decide)
  have k := f.strictMono (show (1 : Fin 3) < 2 by decide)
  refine ⟨f 0,f 1,f 2,h,Or.inr k,eq_of_subset_of_card_le ?_ ?_⟩
  · simp [insert_subset_iff,f,J.orderEmbOfFin_mem]
  · simp [hj,h.ne,k.ne,(h.trans k).ne]

theorem unique_slot {d e f : Fin n} (h : accepted T I p a b c)
    (k : accepted T I p d e f) (he : ({a,b,c} : Finset _) = {d,e,f}) :
    a = d ∧ b = e ∧ c = f := by
  obtain ⟨hab,hbc,_⟩ := accepted_iff.mp h
  obtain ⟨hde,hef,_⟩ := accepted_iff.mp k
  have hs (i) : i = a ∨ i = b ∨ i = c ↔ i = d ∨ i = e ∨ i = f := by
    simpa only [mem_insert,mem_singleton] using Finset.ext_iff.mp he i
  have ha := (hs a).mp (Or.inl rfl)
  have hd := (hs d).mpr (Or.inl rfl)
  have hc := (hs c).mp (Or.inr (Or.inr rfl))
  have hf := (hs f).mpr (Or.inr (Or.inr rfl))
  have hb := (hs b).mp (Or.inr (Or.inl rfl))
  have he' := (hs e).mpr (Or.inr (Or.inl rfl))
  have : a = d := by omega
  have : c = f := by omega
  omega

/-- The true bits enumerate exactly the internal p-subsets passing every
integer row test. There is one slot per such subset. -/
theorem listed_iff (hp : p = 2 ∨ p = 3) :
    J ⊆ I ∧ J.card = p ∧ (∀ i, ∑ j ∈ J, T i j = 0) ↔
    ∃! u : Fin n × Fin n × Fin n, accepted T I p u.1 u.2.1 u.2.2 ∧
      ({u.1,u.2.1,u.2.2} : Finset _) = J := by
  constructor
  · intro h
    obtain ⟨a,b,c,hab,hbc,rfl⟩ := sorted_slot hp h.2.1
    have ha : accepted T I p a b c := accepted_iff.mpr ⟨hab,hbc,h⟩
    refine ⟨(a,b,c),⟨ha,rfl⟩,?_⟩
    rintro ⟨d,e,f⟩ ⟨hk,he⟩
    obtain ⟨h1,h2,h3⟩ := unique_slot hk ha he
    exact Prod.ext h1 (Prod.ext h2 h3)
  rintro ⟨u,⟨h,rfl⟩,_⟩
  exact (accepted_iff.mp h).2.2

end GroupOptimization.TrimodularIP.Coloring.Listing
