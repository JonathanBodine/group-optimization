module

public import GroupOptimization.Wall.Stabilizer
public import GroupOptimization.Wall.Kneser

/-!
# Splitting exact spectra along strong components

Auxiliary wall reduction for Theorem 1.3. Kneser's inequality saves one unit of the
square-sum budget whenever both sides support nonzero gains.
-/

@[expose] public section

namespace GroupOptimization.Wall

open GainGraphs WallAccess PackingTransversals Finset
open scoped Classical Pointwise

universe u v z

variable {V : Type u} {E : Type v} {G : Type z} [AddCommGroup G]
  {D : GainMultidigraph V E G} {A B U : Finset V} {a b j k S : ℕ}

theorem filter_sum (l : List (SimpleCycle D)) (p : SimpleCycle D → Bool) :
    ((l.filter p).map SimpleCycle.gain).sum +
      ((l.filter fun c ↦ !p c).map SimpleCycle.gain).sum = (l.map SimpleCycle.gain).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : p x
    · simp only [List.filter_cons,h,↓reduceIte,Bool.not_true,Bool.false_eq_true,
        List.map_cons,List.sum_cons,add_assoc,ih]
    · simp [h]
      rw [add_left_comm,ih]

theorem sum_spectra (hd : Disjoint A B) (ha : A ⊆ U) (hb : B ⊆ U)
    (sep : ∀ C : SimpleCycle D, C.verts ⊆ U → C.verts ⊆ A ∨ C.verts ⊆ B) :
    spectrumOn D U = spectrumOn D A + spectrumOn D B := by
  ext g
  rw [Set.mem_add]
  constructor
  · rintro ⟨P,hP,rfl⟩
    let p (C : SimpleCycle D) := decide (C.verts ⊆ A)
    let L : CyclePacking D := ⟨P.cycles.filter p,P.disjoint.filter p⟩
    let R : CyclePacking D := ⟨P.cycles.filter fun C ↦ !p C,P.disjoint.filter _⟩
    refine ⟨L.totalGain,⟨L,?_,rfl⟩,R.totalGain,⟨R,?_,rfl⟩,filter_sum P.cycles p⟩
    · intro C hc
      exact of_decide_eq_true (List.mem_filter.mp hc).2
    · intro C hc
      obtain ⟨hc,hp⟩ := List.mem_filter.mp hc
      exact (sep C (hP C hc)).resolve_left (by simpa [p] using hp)
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact add_mem_on hd ha hb hx hy

theorem SolvedAt.join (hd : Disjoint A B) (ha : A ⊆ U) (hb : B ⊆ U)
    (sep : ∀ C : SimpleCycle D, C.verts ⊆ U → C.verts ⊆ A ∨ C.verts ⊆ B)
    (hs : SolvedAt D A a) (ht : SolvedAt D B b) : SolvedAt D U (a+b) := by
  obtain ⟨X,H,hX,hH⟩ := hs
  obtain ⟨Y,L,hY,hL⟩ := ht
  let Z := (X ∩ A) ∪ (Y ∩ B)
  have hcard : Z.card ≤ a + b := (card_union_le ..).trans (Nat.add_le_add
    ((card_le_card inter_subset_left).trans hX) ((card_le_card inter_subset_left).trans hY))
  refine ⟨Z,H ⊔ L,hcard,?_⟩
  have ha' : A \ X ⊆ U \ Z := by
    intro i hi
    obtain ⟨hi,hx⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨ha hi,by simp [Z,hx,disjoint_left.mp hd hi]⟩
  have hb' : B \ Y ⊆ U \ Z := by
    intro i hi
    obtain ⟨hi,hy⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hb hi,by simp [Z,hy,disjoint_left.mp hd.symm hi]⟩
  have sep' (C : SimpleCycle D) (hc : C.verts ⊆ U \ Z) : C.verts ⊆ A \ X ∨ C.verts ⊆ B \ Y := by
    have avoid {i} (hi : i ∈ C.verts) : i ∉ Z := (mem_sdiff.mp (hc hi)).2
    rcases sep C (hc.trans sdiff_subset) with l | r
    · exact Or.inl fun i hi ↦ mem_sdiff.mpr ⟨l hi,fun h ↦
        avoid hi (mem_union_left _ (mem_inter.mpr ⟨h,l hi⟩))⟩
    · exact Or.inr fun i hi ↦ mem_sdiff.mpr ⟨r hi,fun h ↦
        avoid hi (mem_union_right _ (mem_inter.mpr ⟨h,r hi⟩))⟩
  rw [sum_spectra (hd.mono sdiff_subset sdiff_subset) ha' hb' sep',hH,hL]
  ext g
  exact Set.mem_add.trans AddSubgroup.mem_sup.symm

theorem square_sum (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : a+b ≤ k+1) :
    a^2 + b^2 + 1 ≤ k^2 := by
  have h : a+b-1 ≤ k := by omega
  have he : a+b-1+1 = a+b := by omega
  nlinarith [Nat.pow_le_pow_left h 2,congrArg (· ^ 2) he]

theorem budget_sum (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : a+b ≤ k+1) (hj : 1 ≤ j) :
    S + (budget j a S + budget j b S) ≤ budget j k S := by
  have h : 1 + (j^2 * a^2 + j^2 * b^2) ≤ j^2 * k^2 := by
    have := Nat.mul_le_mul_left (j^2) (square_sum ha hb hk)
    nlinarith
  unfold budget
  simpa only [add_mul,one_mul,mul_assoc] using Nat.mul_le_mul_right S h

theorem aperiodic [Fintype G] {A B : Set G} (hn : (A + B).Nonempty)
    (hp : period (A+B) = ⊥) :
    A.ncard + B.ncard ≤ (A+B).ncard + 1 := by
  have ht : (A+B).toFinset.addStab = (0 : Finset G) := by
    ext g
    have hv : (A+B).toFinset.Nonempty := by simpa using hn
    rw [mem_addStab' hv]
    have hg := mem_period_iff (F := A+B) (g := g)
    rw [hp,AddSubgroup.mem_bot] at hg
    change _ ↔ g ∈ ({0} : Finset G)
    rw [mem_singleton,hg]
    exact ⟨fun h b hb ↦ Set.mem_toFinset.mp (h (Set.mem_toFinset.mpr hb)),
      fun h b hb ↦ Set.mem_toFinset.mpr (h _ (Set.mem_toFinset.mp hb))⟩
  rw [Set.toFinset_add] at ht
  have h := add_kneser A.toFinset B.toFinset
  rw [ht,add_zero,add_zero,← Set.toFinset_add] at h
  rw [Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card']
  exact h.trans_eq (by rw [show (0 : Finset G) = {0} from rfl,card_singleton])

variable [Fintype V] [Fintype E] [Fintype G]

theorem Earlier.split (ih : Earlier.{u,v,z} (Fintype.card G) k S)
    (hd : Disjoint A B) (ha : A ⊆ U) (hb : B ⊆ U)
    (sep : ∀ C : SimpleCycle D, C.verts ⊆ U → C.verts ⊆ A ∨ C.verts ⊆ B)
    (hla : 2 ≤ (spectrumOn D A).ncard) (hlb : 2 ≤ (spectrumOn D B).ncard)
    (hk : (spectrumOn D U).ncard ≤ k) (hp : period (spectrumOn D U) = ⊥) :
    ∃ t, SolvedAt D U t ∧ S + t ≤ budget (Fintype.card G) k S := by
  have he := sum_spectra hd ha hb sep
  have hn : (spectrumOn D U).Nonempty := ⟨_,zero_mem_on _⟩
  rw [he] at hk hp hn
  have hs := (aperiodic hn hp).trans (Nat.add_le_add_right hk _)
  have ha' : (spectrumOn D A).ncard < k := by omega
  have hb' : (spectrumOn D B).ncard < k := by omega
  refine ⟨_,SolvedAt.join hd ha hb sep
    ((ih _ _ (.inr ⟨rfl,ha'⟩)).region rfl rfl)
    ((ih _ _ (.inr ⟨rfl,hb'⟩)).region rfl rfl),?_⟩
  exact budget_sum hla hlb hs Fintype.card_pos

end GroupOptimization.Wall
