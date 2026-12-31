import GeneralDeltaChallenges.RailPlan

/-! # Eliminating a bit on the separate track -/

namespace GroupOptimization.GeneralDeltaIP.RailPlan

open Relations Function Finset Laminar

namespace TwoTracks

abbrev Roles := Bool → Bits (Fin 3)

def marks (i : Bool) : Finset (Spot Bool) := {(0,i),(0,!i),(1,i)}

def live (i : Bool) (x : Bits (Spot Bool)) := ∀ t ∉ marks i, x t = 0

variable {i : Bool} {x : Bits (Spot Bool)}

theorem read (L : Roles) (hx : live i x) (s : Spot (Fin 3)) :
    signal triple L x s = x (0,i) * entry triple L (0,i) s +
      (x (0,!i) * entry triple L (0,!i) s + x (1,i) * entry triple L (1,i) s) := by
  unfold signal
  rw [← sum_subset (subset_univ (marks i)) (fun t _ out ↦ by rw [hx t out, zero_mul])]
  have ne : i ≠ !i := by cases i <;> decide
  simp [marks,ne]

theorem atZero (L : Roles) (hx : live i x) (a : Fin 3) :
    signal triple L x (0,a) = x (0,i)*triple i a +
      (x (0,!i)*triple (!i) a + x (1,i)*L i a) := by
  rw [read L hx]
  rfl

theorem atOne (L : Roles) (hx : live i x) (a : Fin 3) :
    signal triple L x (1,a) = x (1,i)*triple i a := by
  simp [read L hx,entry]

theorem stop (L : Roles) (i : Bool) (a : Fin 3) (ha : triple i a = 1) (t : ZMod 2) :
    ∃ h : Fin 4, 0 ≠ h ∧ ∀ x, live i x → signal triple L x (h,a) = x (1,i)*t := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) t with rfl | rfl
  · refine ⟨2,by decide,fun x hx ↦ ?_⟩
    simp [read L hx, entry, show (1 : Fin 4) < 2 by decide]
  · refine ⟨1,by decide,fun x hx ↦ ?_⟩
    rw [atOne L hx,ha]

def keep (i : Bool) (b : Bool) : Spot Bool := if b then (1,i) else (0,!i)

def encode (i : Bool) (u d : ZMod 2) (z : Bits Bool) : Bits (Spot Bool) := fun t ↦
  if t = (0,i) then z false*u + z true*d else
  if t = (0,!i) then z false else if t = (1,i) then z true else 0

theorem supported (i : Bool) (u d : ZMod 2) (z : Bits Bool) : live i (encode i u d z) := by
  intro t out
  simp [marks] at out
  simp [encode,out]

theorem recover (i : Bool) (u d : ZMod 2) (z : Bits Bool) :
    encode i u d z ∘ keep i = z := by
  funext b
  cases b <;> cases i <;> simp [encode,keep]

theorem determined (u d : ZMod 2) (hx : live i x)
    (pivot : x (0,i) = x (0,!i)*u + x (1,i)*d) :
    encode i u d (x ∘ keep i) = x := by
  funext t
  by_cases mem : t ∈ marks i
  · simp only [marks,mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact (show encode i u d (x ∘ keep i) (0,i) = _ from ite_eq_left rfl).trans pivot.symm
    · exact congrFun (recover i u d (x ∘ keep i)) false
    · exact congrFun (recover i u d (x ∘ keep i)) true
  exact (supported i u d _ t mem).trans (hx t mem).symm

theorem constraint (L : Roles) (a : Fin 3) (h : Fin 4) (d : ZMod 2)
    (ha : triple i a = 1) (hx : live i x)
    (endEq : signal triple L x (h,a) = x (1,i)*(L i a + d)) :
    signal triple L x (0,a) = signal triple L x (h,a) ↔
      x (0,i) = x (0,!i)*triple (!i) a + x (1,i)*d := by
  rw [atZero L hx, ha, mul_one, endEq, mul_add, add_comm (x (1,i)*L i a) (x (1,i)*d),
    ← add_assoc, add_left_inj]
  exact (by decide : ∀ s t u : ZMod 2, s + t = u ↔ s = t + u) _ _ _

def oriented (i : Bool) (a v w : Fin 3) :=
  triple i a = 1 ∧ triple i v = 0 ∧ triple (!i) v = 1 ∧
  triple i w = 1 ∧ triple (!i) a + triple (!i) w = 1

theorem targets (L : Roles) {a v w : Fin 3} (good : oriented i a v w) :
    let d := L i v + L i w + 1
    let enc := encode i (triple (!i) a) d
    ∃ r s, ((r = v ∧ s = w) ∨ (r = w ∧ s = v)) ∧ ∀ z,
      signal triple L (enc z) (0,r) = z false ∧
      signal triple L (enc z) (0,s) = z false + z true := by
  intro d enc
  obtain ⟨_,iv,tv,iw,tw⟩ := good
  have value (z : Bits Bool) (c : Fin 3) :
      signal triple L (enc z) (0,c) =
        (z false*triple (!i) a + z true*d)*triple i c +
        (z false*triple (!i) c + z true*L i c) := by
    have kept := recover i (triple (!i) a) d z
    have first : enc z (0,!i) = z false := congrFun kept false
    have second : enc z (1,i) = z true := congrFun kept true
    have pivot : enc z (0,i) = z false*triple (!i) a + z true*d := ite_eq_left rfl
    rw [atZero L (show live i (enc z) from supported _ _ _ _),first,second,pivot]
  have left (z : Bits Bool) : signal triple L (enc z) (0,v) = z false + z true*L i v := by
    simp [value,iv,tv]
  have right (z : Bits Bool) : signal triple L (enc z) (0,w) = z false + z true*(L i v + 1) := by
    rw [value,iw,mul_one,add_add_add_comm,← mul_add,← mul_add,tw,mul_one]
    rw [show d + L i w = L i v + 1 from
      (by decide : ∀ x y : ZMod 2, x+y+1+y = x+1) _ _]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (L i v) with eq | eq
  · refine ⟨v,w,.inl ⟨rfl,rfl⟩,fun z ↦ ?_⟩
    simp [left,right,eq]
  · refine ⟨w,v,.inr ⟨rfl,rfl⟩,fun z ↦ ?_⟩
    simp [left,right,eq, CharTwo.add_self_eq_zero]

theorem orderedCase {T : Fin 3 → Fin 3 → Prop} (L : Roles) (eq : Equivalence T)
    {a v w : Fin 3} (ne : v ≠ w) (tied : T v w) (away : ¬T a v)
    (good : oriented i a v w) : upperPlan T L 1 := by
  let d := L i v + L i w + 1
  let enc := encode i (triple (!i) a) d
  obtain ⟨h,nh,last⟩ := stop L i a good.1 (L i a + d)
  obtain ⟨r,s,order,readings⟩ := targets L good
  have info : T r v ∧ T s v ∧ r ≠ s := by
    rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨eq.refl _,eq.symm tied,ne⟩
    · exact ⟨eq.symm tied,eq.refl _,ne.symm⟩
  let plan : Upper 1 := ⟨keep i,↑(marks i),fun _ ↦ (0,a),fun _ ↦ (h,a),
    ![(0,r),(1,w),(0,s)],enc⟩
  refine ⟨v,plan,?_,?_,?_⟩
  · refine ⟨?_,fun _ ↦ eq.refl a,fun _ ↦ away,
      fun u t notEq ↦ (notEq (Subsingleton.elim _ _)).elim,fun _ ↦ nh⟩
    intro b
    fin_cases b
    · exact info.1
    · exact eq.symm tied
    · exact info.2.1
  · intro b c same
    fin_cases b <;> fin_cases c <;> simp [plan,info.2.2,info.2.2.symm] at same ⊢
  refine ⟨fun _ _ ↦ rfl, ?_, ?_, recover i _ _, ?_, ?_⟩
  · change enc 0 = 0
    funext b
    simp [enc,encode]
  · intro z
    have hx : live i (enc z) := supported _ _ _ _
    refine ⟨hx,fun _ ↦ (constraint L a h d good.1 hx (last _ hx)).mpr ?_⟩
    have first : enc z (0,!i) = z false := congrFun (recover i _ _ z) false
    have second : enc z (1,i) = z true := congrFun (recover i _ _ z) true
    rw [first,second]
    exact ite_eq_left rfl
  · rintro x ⟨hx,matchAt⟩
    exact determined _ _ hx ((constraint L a h d good.1 hx (last _ hx)).mp (matchAt 0))
  · intro z b
    fin_cases b
    · exact (readings z).1
    · change signal triple L (enc z) (1,w) = z true
      rw [atOne L (show live i (enc z) from supported _ _ _ _),good.2.2.2.1,mul_one]
      exact congrFun (recover i _ _ z) true
    · exact (readings z).2

end TwoTracks

open TwoTracks

theorem two : Two := by
  intro T L eq v w a ne tied away
  have av : a ≠ v := fun h ↦ away (h ▸ eq.refl _)
  have aw : ¬ T a w := fun h ↦ away (eq.trans h (eq.symm tied))
  have diff : a ≠ w := fun h ↦ aw (h ▸ eq.refl _)
  have choose : ∀ x y z : Fin 3, x ≠ y → z ≠ x → z ≠ y →
      ∃ i, oriented i z x y ∨ oriented i z y x := by
    intro x y z
    unfold oriented
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  obtain ⟨i,good|good⟩ := choose v w a ne av diff
  · exact orderedCase L eq ne tied away good
  · exact orderedCase L eq ne.symm (eq.symm tied) aw good

end GroupOptimization.GeneralDeltaIP.RailPlan
