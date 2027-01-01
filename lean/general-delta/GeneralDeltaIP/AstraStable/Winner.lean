import GeneralDeltaIP.AstraStable.Target

/-! # Testing the list against explicit labels and selecting an optimum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.StableSets

open scoped Classical

open Finset PolyHit

open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable Paper.S6

namespace Target

open GroupConstrainedIP.Certificates TrimodularIP.Program

variable {n b : ℕ} (T : Target n b) (w : Fin n → ℤ) (Z : List (Finset (Fin n)))

def top (j : Fin Z.length) := T.hit (Z.get j) ∧
  ∀ l, T.hit (Z.get l) → grade w (Z.get l) ≤ grade w (Z.get j)

def answer : Value :=
  if h : ∃ j, T.top w Z j then withResult ((Numbering.fin n).bits (Z.get (pick h))) else noResult

theorem answer_good {G : Stable.Graph (Fin n)} {g d : ℕ} (l : T.L.m ≤ g)
    (arity : ∀ i, (T.R i).card ≤ d) (list : StableList g d G univ w Z) :
    T.good G w (T.answer w Z) := by
  have sz : Fintype.card T.L.G ≤ g := by
    rw [← Fintype.card_congr T.L.e,Fintype.card_fin]
    exact l
  have covers (Y) (h : Independent G Y) (v : T.hit Y) :
      ∃ j, T.hit (Z.get j) ∧ grade w Y ≤ grade w (Z.get j) := by
    obtain ⟨X,hx,e,g⟩ := list.2 sz T.R T.term arity T.uses T.L.r Y (subset_univ _) h v
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨j,e,g⟩
  unfold answer
  split
  · rename_i ex
    have a := pick_spec ex
    refine .inr ⟨_,rfl,(list.1 _ (List.get_mem Z _)).2,a.1,?_⟩
    intro Y h v
    obtain ⟨j,t,u⟩ := covers Y h v
    exact u.trans (a.2 j t)
  rename_i ex
  refine .inl ⟨rfl,?_⟩
  rintro ⟨Y,h,v⟩
  obtain ⟨j,t,_⟩ := covers Y h v
  obtain ⟨p,hp,e⟩ := (univ.filter fun i ↦ T.hit (Z.get i)).exists_max_image
    (fun i ↦ grade w (Z.get i)) ⟨j,mem_filter.mpr ⟨mem_univ j,t⟩⟩
  exact ex ⟨p,(mem_filter.mp hp).2,fun i hi ↦ e i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩

def matchesList : Value := .vec Z.length fun j ↦ .bit (decide (T.hit (Z.get j)))
def choices : Value := .vec Z.length fun j ↦ .bit (decide (T.top w Z j))

variable {Ω : Type} {E : Env Ω} {N B : Ω → ℕ} {D : ∀ i, Target (N i) (B i)}
    {X : ∀ i, Finset (Fin (N i))} {W : ∀ i, Fin (N i) → ℤ}
    {L : ∀ i, List (Finset (Fin (N i)))}

theorem choicesCode (x : SP E (fun i ↦ listBits (L i)))
    (f : SP E (fun i ↦ (D i).matchesList (L i)))
    (w : SP E (fun i ↦ .integerVector (W i))) :
    SP E (fun i ↦ (D i).choices (W i) (L i)) := by
  refine x.len.vec fun F l a ↦ ?_
  have left := (f.pull l).get (i := fun i ↦ i.2) a
  have grade1 := gradeCode (E := F) (X := fun i ↦ (L i.1).get i.2) (w.pull l)
    ((x.pull l).get (i := fun i ↦ i.2) a)
  have t : SP F (fun i ↦ .bit (decide (∀ j, (D i.1).hit ((L i.1).get j) →
      grade (W i.1) ((L i.1).get j) ≤ grade (W i.1) ((L i.1).get i.2)))) := by
    refine (x.len.pull l).all (R := fun (i : Steps (fun i ↦ (L i).length)) j ↦ (D i.1).hit ((L i.1).get j) →
      grade (W i.1) ((L i.1).get j) ≤ grade (W i.1) ((L i.1).get i.2)) fun G r j ↦ ?_
    have b := (f.pull (r.trans l)).get (i := fun i ↦ i.2) j
    have v := gradeCode (E := G) (X := fun i ↦ (L i.1.1).get i.2) (w.pull (r.trans l))
      ((x.pull (r.trans l)).get (i := fun i ↦ i.2) j)
    exact (b.imp (v.leQ (grade1.pull r))).iff fun _ ↦ by norm_cast
  exact (left.conj t).iff fun _ ↦ Iff.rfl

theorem answerCode (x : SP E (fun i ↦ listBits (L i)))
    (f : SP E (fun i ↦ (D i).choices (W i) (L i))) :
    SP E (fun i ↦ (D i).answer (W i) (L i)) := by
  let R := fun i ↦ (D i).top (W i) (L i)
  let C := fun i ↦ ∃ j, R i j
  have e := x.len.any (R := R) fun _ l j ↦ (f.pull l).get (i := fun i ↦ i.2) j
  refine e.branch (C := C) ?_ ?_
  · let l := E.on_lift C
    have a := (x.len.pull l).selectIndex (R := fun i ↦ R i.1) (fun i ↦ i.2)
      fun _ r j ↦ (f.pull (r.trans l)).get (i := fun i ↦ i.2) j
    refine ((Run.yes _).both ((x.pull l).get a)).congr fun i ↦ ?_
    rw [answer,dite_eq_left i.2]
    rfl
  refine ((Run.no _).both (.no _)).congr fun i ↦ ?_
  rw [answer,dite_eq_right i.2]
  rfl

end Target

end GroupOptimization.GeneralDeltaIP.Astra.StableSets
