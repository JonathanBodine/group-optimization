import GroupOptimization.CongruencySubmodular.Offers.Score

namespace GroupOptimization.CongruencySubmodular.Offers

open Tables GroupSFM GroupSFM.Machine Seed.Bids GroupOptimization.Positive

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k d h : ℕ}
variable (e : Fin (Fintype.card G) ≃ G)
variable (g : Fin n → G) (a r : G) (T : Fin k → Tables.Table (Fin n) G ℚ d)
variable (L : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℚ)

abbrev Slot (n : ℕ) := Reply (Fin n) ℚ

def evaluate : Slot n → Bid (Payload G n k)
  | none => none
  | some (X,z) => best ((plans (groupList e) k (Fintype.card G)).map (score g a r T X z))

def race (xs : List (Slot n)) := best (xs.map (evaluate e g a r T))

def output (o : Bid (Payload G n k)) : Value :=
  match o with
  | none => .bit false
  | some y => payload e y.1

def Sound (xs : List (Slot n)) :=
  ∀ X z, some (X,z) ∈ xs → X ∈ L ∧ z = f X

variable {g a r T L f} {xs : List (Slot n)} {y : Payload G n k × ℚ}

theorem sound (hs : Sound L f xs) (he : race e g a r T xs = some y) :
    Feasible L g a r T y.1.1 y.1.2 ∧ y.2 = f y.1.1 + penalties y.1.2 := by
  obtain ⟨b,hb,h⟩ := List.mem_map.mp (best_mem he)
  rcases b with _ | ⟨X,z⟩
  · cases h
  obtain ⟨hx,rfl⟩ := hs X z hb
  rw [evaluate] at h
  obtain ⟨p,_,hp⟩ := List.mem_map.mp (best_mem h)
  dsimp only [score] at hp
  split at hp
  next ok =>
    obtain rfl := Option.some.inj hp
    refine ⟨⟨hx,fun i ↦ ?_,ok.2⟩,rfl⟩
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (ok.1 i)
    change (T i).Offers X (chosen X T p i)
    simp only [chosen,hv,Option.getD_some]
    exact (offer_sound hv).1
  next => contradiction

theorem complete {X : Finset (Fin n)} {w : Choices G ℚ k}
    (hx : some (X,f X) ∈ xs) (hw : Feasible L g a r T X w) :
    ∃ y, race e g a r T xs = some y ∧ y.2 ≤ f X + penalties w := by
  have cover (t) : t ∈ groupList e := List.mem_map.mpr ⟨e.symm t,by simp,by simp⟩
  obtain ⟨p,hp,ok,eq,hc⟩ := compress (groupList e) cover w hw.2.1
  have ht : total g a X (chosen X T p) = r := by
    unfold total
    rw [eq]
    exact hw.2.2
  obtain ⟨u,hu,hle⟩ := best_le (xs := (plans (groupList e) k (Fintype.card G)).map
    (score g a r T X (f X))) (a := ((X,chosen X T p),f X + penalties (chosen X T p)))
    (List.mem_map.mpr ⟨p,hp,by dsimp only [score]; exact ite_eq_left ⟨ok,ht⟩⟩)
  obtain ⟨v,hv,hv'⟩ := best_le (xs := xs.map (evaluate e g a r T)) (a := u)
    (List.mem_map.mpr ⟨some (X,f X),hx,hu⟩)
  exact ⟨v,hv,hv'.trans (hle.trans (add_le_add_right hc _))⟩

def Covered (L : Finset (Finset (Fin n))) (g : Fin n → G) (a r : G)
    (T : Fin k → Tables.Table (Fin n) G ℚ d) (f : Finset (Fin n) → ℚ) (h : ℕ) :=
  (∃ X w, Feasible L g a r T X w) → ∃ S w, Minimum L g a r T f S w ∧ Listed h L f S

theorem correct (hs : Sound L f xs)
    (hm : ∀ X, Listed h L f X → some (X,f X) ∈ xs)
    (cover : Covered L g a r T f h) :
    Result e L g a r T f (output e (race e g a r T xs)) := by
  have aux (X w) (hw : Feasible L g a r T X w) :
      ∃ y, race e g a r T xs = some y ∧ y.2 ≤ f X + penalties w := by
    obtain ⟨S,v,hv,hl⟩ := cover ⟨X,w,hw⟩
    obtain ⟨y,hy,hc⟩ := complete e (hm S hl) hv.1
    exact ⟨y,hy,hc.trans (hv.2 X w hw)⟩
  cases he : race e g a r T xs with
  | none =>
    refine Or.inl ⟨rfl,fun X w hw ↦ ?_⟩
    obtain ⟨y,hy,_⟩ := aux X w hw
    rw [he] at hy
    contradiction
  | some y =>
    obtain ⟨hf,hc⟩ := sound e hs he
    refine Or.inr ⟨_,_,⟨hf,fun X w hw ↦ ?_⟩,rfl⟩
    obtain ⟨b,hb,hle⟩ := aux X w hw
    obtain rfl := Option.some.inj (hb.symm.trans he)
    exact hc.ge.trans hle

include e in
theorem minimum_exists (feas : ∃ X w, Feasible L g a r T X w) :
    ∃ S, Minimal (fun X ↦ ∃ w, Minimum L g a r T f X w) S := by
  classical
  let ys := L.toList.map fun X ↦ some (X,f X)
  have hs : Sound L f ys := by
    intro X z hz
    obtain ⟨Y,hy,he⟩ := List.mem_map.mp hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact ⟨Finset.mem_toList.mp hy,rfl⟩
  have hm (X) (hx : X ∈ L) : some (X,f X) ∈ ys :=
    List.mem_map_of_mem (Finset.mem_toList.mpr hx)
  obtain ⟨X,w,hw⟩ := feas
  obtain ⟨y,he,_⟩ := complete e (hm X hw.1) hw
  obtain ⟨hf,hc⟩ := sound e hs he
  have hmin : Minimum L g a r T f y.1.1 y.1.2 := by
    refine ⟨hf,fun U v hv ↦ ?_⟩
    obtain ⟨b,hb,hle⟩ := complete e (hm U hv.1) hv
    obtain rfl := Option.some.inj (hb.symm.trans he)
    exact hc.ge.trans hle
  let sets := L.filter fun S ↦ ∃ v, Minimum L g a r T f S v
  obtain ⟨S,hS,lt⟩ := sets.exists_min_image Finset.card
    ⟨_,Finset.mem_filter.mpr ⟨hf.1,_,hmin⟩⟩
  refine ⟨S,(Finset.mem_filter.mp hS).2,?_⟩
  rintro Z ⟨v,hv⟩ hsub
  exact (Finset.eq_of_subset_of_card_le hsub
    (lt Z (Finset.mem_filter.mpr ⟨hv.1.1,_,hv⟩))).ge

end GroupOptimization.CongruencySubmodular.Offers
