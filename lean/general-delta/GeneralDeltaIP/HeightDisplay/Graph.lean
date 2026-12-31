import GeneralDeltaChallenges.HeightTests

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.HeightsFrame

open Gain Terminals Finset
open scoped Classical

variable {n q : ℕ} (F : Frame n)

abbrev Vertex := Option (Fin F.t × Bool)

def rev : Vertex F → Vertex F
  | none => none
  | some (v,b) => some (v,!b)

def tag (i : Fin n) (v : Fin F.t) := decide (v ∈ F.neg i)

def adj : Vertex F → Vertex F → Prop
  | some (v,b), some (w,c) => ∃ i, v ∈ F.sites i ∧ w ∈ F.sites i ∧
      (b = tag F i v ↔ c = tag F i w)
  | _, _ => False

def mirror : Mirror (Vertex F) where
  rev := rev F
  inv := by rintro (_ | ⟨v,b⟩) <;> simp [rev]
  adj := adj F
  symm := by
    rintro (_ | ⟨v,b⟩) (_ | ⟨w,c⟩) h <;> try exact False.elim h
    obtain ⟨i,hv,hw,h⟩ := h
    exact ⟨i,hw,hv,h.symm⟩
  flip := by
    rintro (_ | ⟨v,b⟩) (_ | ⟨w,c⟩) h <;> try exact False.elim h
    obtain ⟨i,hv,hw,h⟩ := h
    refine ⟨i,hv,hw,?_⟩
    simpa [Bool.not_eq_eq_eq_not, Bool.eq_not_iff] using not_congr h
  free := by
    rintro (_ | ⟨v,b⟩) w h
    · exact False.elim h
    simp [rev]

def sites (i : Fin n) : Vertex F → Prop
  | none => True
  | some (v,_) => v ∈ F.sites i

theorem clique (i : Fin n) (v w : Vertex F) (hv : sites F i v) (hw : sites F i w)
    (a : (mirror F).rev v ≠ v) (b : (mirror F).rev w ≠ w) :
    v = w ∨ v = (mirror F).rev w ∨ (mirror F).adj v w ∨ (mirror F).adj v ((mirror F).rev w) := by
  rcases v with _ | ⟨v,s⟩
  · exact False.elim (a rfl)
  rcases w with _ | ⟨w,t⟩
  · exact False.elim (b rfl)
  refine .inr (.inr ?_)
  by_cases h : s = tag F i v ↔ t = tag F i w
  · exact .inl ⟨i,hv,hw,h⟩
  refine .inr ⟨i,hv,hw,?_⟩
  cases t <;> cases ht : tag F i w <;> simp [ht] at h ⊢ <;> tauto

def project (X : Finset (Vertex F)) := univ.filter fun v ↦ some (v,false) ∈ X

private theorem color {X : Finset (Vertex F)} (st : (mirror F).Stable X)
    {η : Fin F.t → ℤ}
    (law : ∀ i, ∀ v ∈ project F X, ∀ w ∈ project F X, v ∈ F.sites i → w ∈ F.sites i →
      η v * F.signs i v = η w * F.signs i w)
    {k : ℕ} {v w : Vertex F} (p : (mirror F).Walk X k v w) :
    v ∈ X ∧ (v.map (fun a ↦ if a.2 then -η a.1 else η a.1)) =
      (w.map (fun a ↦ if a.2 then -η a.1 else η a.1)) := by
  have mem {v : Fin F.t} {s : Bool} (h : some (v,s) ∈ X) : v ∈ project F X := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases s
    · exact h
    exact st _ h
  induction p with
  | here h => exact ⟨h,rfl⟩
  | @step k u v w hu edge _ ih =>
    refine ⟨hu, Eq.trans ?_ ih.2⟩
    rcases u with _ | ⟨u,s⟩
    · exact False.elim edge
    rcases v with _ | ⟨v,t⟩
    · exact False.elim edge
    obtain ⟨i,a,b,h⟩ := edge
    have eq := law i u (mem hu) v (mem ih.1) a b
    cases s <;> cases t <;> by_cases l : u ∈ F.neg i <;> by_cases r : v ∈ F.neg i <;>
      simp [tag,Frame.signs,l,r] at h eq ⊢ <;> omega

private theorem unbalanced {X : Finset (Vertex F)} (st : (mirror F).Stable X)
    (bad : (mirror F).Bad X) : ¬ F.balanced (project F X) := by
  rintro ⟨η,sgn,law⟩
  obtain ⟨_,v,ne,k,_,p⟩ := bad
  obtain ⟨_,eq⟩ := color F st law p
  rcases v with _ | ⟨v,b⟩
  · exact ne rfl
  have h := sgn v
  have nz : η v ≠ 0 := abs_pos.mp (by rw [h]; decide)
  cases b <;> simp [mirror,rev] at eq <;> apply nz <;> linarith

theorem pack (h : F.Valid q) : (mirror F).Pack univ q := by
  intro A good apart
  let e := A.equivFin.symm
  apply h.bound (fun j ↦ project F (e j))
  · intro i j ne
    have dis := apart _ (e i).property _ (e j).property (fun eq ↦ ne
      (e.injective (Subtype.ext eq)))
    exact disjoint_left.mpr fun v hi hj ↦ disjoint_left.mp dis
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  intro i
  exact unbalanced F (good _ (e i).property).2.1 (good _ (e i).property).2.2

end GroupOptimization.GeneralDeltaIP.Terrain.HeightsFrame
