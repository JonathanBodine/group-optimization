import GroupOptimization.DeltaModularIP.Shared.Tracks.TrackMesh

/-! # Horizontal intervals and vertical contacts in a banded wall -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Wall BoxGrid

private theorem middle {r x y : ℕ} (left : 2 ≤ x) (right : x < 2*r)
    (bot : 1 ≤ y) (top : y ≤ r) : Point r x y := by
  unfold Point
  split <;> omega

/-- Between two interior witnesses for consecutive values there is an adjacent pair. -/
private theorem transition {g : ℕ → ℕ} (mono : Monotone g) {a b i : ℕ}
    (ha : g a = i) (hb : g b = i+1) :
    ∃ x, a ≤ x ∧ x+1 ≤ b ∧ g x = i ∧ g (x+1) = i+1 := by
  have hit : ∃ x, i+1 ≤ g x := ⟨b,hb.ge⟩
  let y := Nat.find hit
  have up : i+1 ≤ g y := Nat.find_spec hit
  have large : a < y := by
    by_contra! le
    have := mono le
    omega
  have small : y ≤ b := Nat.find_min' hit hb.ge
  have prev : ¬ i+1 ≤ g (y-1) := Nat.find_min hit (show y-1 < y by omega)
  have lo := mono (show a ≤ y-1 by omega)
  have hi := mono small
  refine ⟨y-1,by omega,by omega,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  omega

theorem wallMesh_of_parts (points : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Subdivision Switch in
    ∀ (r : ℕ),
      (∀ P : Site r, Point r (col P) (row P)) ∧
      (∀ x y, Point r x y → ∃ P : Site r, col P = x ∧ row P = y) ∧
      ∀ P Q : Site r, col P = col Q → row P = row Q → P = Q)) (steps : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Subdivision Switch in
    ∀ (r : ℕ) (P Q : Site r), (∃ e, lo r e = P ∧ hi r e = Q) ↔
      (col P + 1 = col Q ∧ row P = row Q) ∨
      (col P = col Q ∧ row P + 1 = row Q ∧ (col P + row P)%2 = 1))) (line : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Subdivision Switch in
    ∀ r (P Q : Site r) (S : Set (Site r)) (w : Bits (Site r)), row P = row Q →
      (∀ T : Site r, row T = row P → min (col P) (col Q) ≤ col T →
        col T ≤ max (col P) (col Q) → T ∈ S) →
      (∀ e, lo r e ∈ S → hi r e ∈ S → w (lo r e) = w (hi r e)) → w P = w Q)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Subdivision Switch in
    ∀ (r m b : ℕ) (f : ℕ → ℕ → ℕ), 2 ≤ r → 8*(m+b)+4 ≤ 2*r → slope b f →
      Mesh (lo r) (hi r) m (r-1)
        (fun P ↦ band m b f (col P) (row P)) (fun P ↦ row P - 1) := by
  intro r m b f tall wide slope
  obtain ⟨valid,site,_⟩ := points r
  obtain ⟨mono,square⟩ := bandShape b m f slope
  let X : Site r → ℕ := fun P ↦ band m b f (col P) (row P)
  let Y : Site r → ℕ := fun P ↦ row P - 1
  have member {i j x : ℕ} {P : Site r} (hx : col P = x) (hy : row P = j+1)
      (value : band m b f x (j+1) = i) : P ∈ cell X Y i j := by
    exact ⟨by simp only [X,hx,hy,value],by simp [Y,hy]⟩
  change Mesh (lo r) (hi r) m (r-1) X Y
  constructor
  · intro P
    exact ⟨min_le_left _ _,Nat.sub_le_sub_right (valid P).2.2.2.1 1⟩
  · intro i hi j hj
    obtain ⟨x,l,h,ok⟩ := square i hi (j+1)
    obtain ⟨P,hx,hy⟩ := site x (j+1) (middle l (by omega) (by omega) (by omega))
    exact ⟨P,member hx hy (ok x _ le_rfl (by omega) le_rfl (by omega))⟩
  · intro i _ j _ w flat P hP Q hQ
    have side (T : Site r) (mem : T ∈ cell X Y i j) : row T = j+1 := by
      have := (valid T).2.2.1
      have eq : row T - 1 = j := mem.2
      omega
    have eq := (side P hP).trans (side Q hQ).symm
    refine line r P Q _ w eq ?_ flat
    intro T rowT low high
    refine ⟨?_,by simp only [Y,rowT,side P hP,Nat.add_sub_cancel]⟩
    have left : band m b f (col P) (row P) = i := hP.1
    have right : band m b f (col Q) (row P) = i := by rw [eq]; exact hQ.1
    unfold X
    rw [rowT]
    rcases le_total (col P) (col Q) with le|le
    · rw [min_eq_left le] at low
      rw [max_eq_right le] at high
      exact le_antisymm ((mono _ high).trans_eq right) (left.symm.trans_le (mono _ low))
    rw [min_eq_right le] at low
    rw [max_eq_left le] at high
    exact le_antisymm ((mono _ high).trans_eq left) (right.symm.trans_le (mono _ low))
  · intro i hi j hj
    obtain ⟨a,ha,_,left⟩ := square i hi.le (j+1)
    obtain ⟨b',_,hb,right⟩ := square (i+1) hi (j+1)
    obtain ⟨x,hx,hy,h,k⟩ := transition (mono (j+1))
      (left a _ le_rfl (by omega) le_rfl (by omega))
      (right b' _ le_rfl (by omega) le_rfl (by omega))
    obtain ⟨P,px,py⟩ := site x (j+1) (middle (by omega) (by omega) (by omega) (by omega))
    obtain ⟨Q,qx,qy⟩ := site (x+1) (j+1) (middle (by omega) (by omega) (by omega) (by omega))
    obtain ⟨e,rfl,rfl⟩ := (steps r P Q).mpr (.inl ⟨by rw [px,qx],py.trans qy.symm⟩)
    exact ⟨e,.inl ⟨member px py h,member qx qy k⟩⟩
  intro i hi j hj
  obtain ⟨x,l,h,ok⟩ := square i hi (j+1)
  have pick : ∃ a, x ≤ a ∧ a ≤ x+1 ∧ (a+(j+1))%2 = 1 := by
    by_cases odd : (x+(j+1))%2 = 1
    · exact ⟨x,le_rfl,by omega,odd⟩
    exact ⟨x+1,by omega,le_rfl,by omega⟩
  obtain ⟨a,low,high,odd⟩ := pick
  obtain ⟨P,px,py⟩ := site a (j+1) (middle (by omega) (by omega) (by omega) (by omega))
  obtain ⟨Q,qx,qy⟩ := site a (j+1+1) (middle (by omega) (by omega) (by omega) (by omega))
  obtain ⟨e,rfl,rfl⟩ := (steps r P Q).mpr
    (.inr ⟨px.trans qx.symm,by rw [py,qy],by rw [px,py,odd]⟩)
  exact ⟨e,.inl ⟨member px py (ok a _ low high le_rfl (by omega)),
    member qx qy (ok a _ low high (by omega) le_rfl)⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # A rectangular mesh on the trimmed wall -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

theorem wallMesh :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    open Wall in
    ∀ (r m b : ℕ) (f : ℕ → ℕ → ℕ), 2 ≤ r → 8*(m+b)+4 ≤ 2*r → slope b f →
      Mesh (lo r) (hi r) m (r-1)
        (fun P ↦ band m b f (col P) (row P)) (fun P ↦ row P - 1) := wallMesh_of_parts wallPoints wallSteps wallLine

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Independent choices of adjacent wall columns -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Wall

private def slotOffset (x : ℕ) := 8 * (x/8 + 2) - x

/-- An internal mark keeps both endpoints fixed. Its upper endpoint
occupies the left slot on vertical links and the right slot on horizontal links. -/
private def raised {r : ℕ} (D : Link r → ℕ) (x : Mark D) (c : Bool) : Bool :=
  Sum.elim (fun _ ↦ !c) (fun e ↦ decide (col (lo r e.1) = col (hi r e.1))) x

theorem measuredSlots :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    ∀ {R : Type} [Fintype R] (r : ℕ) (D : Link r → ℕ) (x : R → Mark D),
      2 ≤ r → 8*(width r + 16)+4 ≤ 2*r → Clear D x 160 →
      (∀ i, leftSlot (owner D (x i)) + 1 ≤ width r) →
      ∃ X : (R → Bool) → Site r → ℕ,
        (∀ b, Mesh (lo r) (hi r) (width r) (r-1) (X b) height) ∧
        (∀ b, ∃ g, slope 16 g ∧ X b = fun P ↦ band (width r) 16 g (col P) (row P)) ∧
        MatchEnds (lo r) (hi r) D x X (fun i b ↦ leftSlot (owner D (x i)) + if b then 0 else 1) := by
  intro R _ r D x tall wide clear room
  let P (i) := owner D (x i)
  let u (i) := col (P i)
  let v (i) := row (P i)
  have spread : Spread u v (16+2) := by
    intro i j near
    apply clear.2
    change within 160 (u i) (v i) (u j) (v j)
    unfold within close at *
    omega
  have size (i) : 0 < slotOffset (u i) ∧ slotOffset (u i) ≤ 16 := by unfold slotOffset; omega
  obtain ⟨f,slopes,peak,near,stable⟩ := tents 16 u v (slotOffset ∘ u) spread size
  let c (b : R → Bool) (i) := raised D (x i) (b i)
  let X (b : R → Bool) (Q : Site r) :=
    band (width r) 16 (f (c b)) (col Q) (row Q)
  have fit (i) : 160 ≤ u i ∧ u i/8 + 1 - 16 + 1 ≤ width r := ⟨(clear.1 i).1,room i⟩
  have center (b i) : X b (P i) = leftSlot (P i) + if c b i then 1 else 0 := by
    change min (width r) ((u i + f (c b) (u i) (v i))/8 - 16) =
      u i/8 + 1 - 16 + _
    rw [peak,Function.comp_apply]
    have := fit i
    unfold slotOffset
    split <;> omega
  have next (b i) (Q : Site r) (step : (u i + 1 = col Q ∧ v i = row Q) ∨
      (u i = col Q ∧ v i + 1 = row Q)) :
      X b Q = leftSlot (P i) + if u i = col Q then 0 else 1 := by
    have closeQ : within 1 (col Q) (row Q) (u i) (v i) := by unfold within close; omega
    change min (width r) ((col Q + f (c b) (col Q) (row Q))/8 - 16) =
      u i/8 + 1 - 16 + _
    rw [near _ i _ _ closeQ (by omega),Function.comp_apply]
    have := fit i
    unfold slotOffset
    split <;> omega
  refine ⟨X,fun b ↦ wallMesh r _ _ _ tall wide (slopes (c b)),
    fun b ↦ ⟨_,slopes (c b),rfl⟩,?_,?_,?_⟩
  · intro b Q off
    have same (i) (hx : col Q = u i) (hy : row Q = v i) :
        c b i = c (fun _ ↦ false) i := by
      have eq := (wallPoints r).2.2 Q (P i) hx hy
      cases h : x i with
      | inl T =>
        have et : Q = T := by simpa [P,h,owner] using eq
        exact (off ⟨i,et.symm ▸ h⟩).elim
      | inr e => simp [c,h,raised]
    unfold X band
    rw [stable _ _ _ _ same]
  · intro b i Q h
    have eq : P i = Q := by simp [P,h,owner]
    change X b Q = leftSlot (P i) + _
    rw [← eq,center]
    cases bit : b i <;> simp [c,h,raised,bit]
  intro b i e j h
  have eq : P i = lo r e := by simp [P,h,owner]
  have step := (wallSteps r (lo r e) (hi r e)).mp ⟨e,rfl,rfl⟩
  have step' : (u i + 1 = col (hi r e) ∧ v i = row (hi r e)) ∨
      (u i = col (hi r e) ∧ v i + 1 = row (hi r e)) := by
    unfold u v
    rw [eq]
    exact step.imp_right (fun h ↦ ⟨h.1,h.2.1⟩)
  have first := center b i
  have last := next b i (hi r e) step'
  have bit : c b i = decide (u i = col (hi r e)) := by
    simp [c,h,raised,u,eq]
  rw [bit,eq] at first
  rw [eq] at last
  simp only [show owner D (x i) = lo r e from eq,first,last]
  by_cases vert : u i = col (hi r e) <;> simp [vert]

/-- Each marked site switches between two consecutive columns. A marked
internal vertex has the two columns at its endpoints in either order. -/
theorem wallSlots :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    ∀ {R : Type} [Fintype R] (r : ℕ) (D : Link r → ℕ) (x : R → Mark D),
      2 ≤ r → 8*(width r + 16)+4 ≤ 2*r → Clear D x 160 →
      (∀ i, leftSlot (owner D (x i)) + 1 ≤ width r) →
      ∃ X : (R → Bool) → Site r → ℕ,
        (∀ b, Mesh (lo r) (hi r) (width r) (r-1) (X b) height) ∧
        MatchEnds (lo r) (hi r) D x X (fun i b ↦ leftSlot (owner D (x i)) + if b then 0 else 1) := by
  intro R _ r D x tall wide clear room
  obtain ⟨X,mesh,_,ends⟩ := measuredSlots r D x tall wide clear room
  exact ⟨X,mesh,ends⟩

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Grounding the top row of a comb -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open BoxGrid Switch Relations

variable {V E J : Type} [Fintype J] {a z : E → V} {X Y : V → ℕ} {n : ℕ}

private theorem part {i j : ℕ} {c : Option J} (eq : safeLabel n i j = c) :
    cell X Y i j ⊆ (fun v ↦ safeLabel n (X v) (Y v)) ⁻¹' {c} := by
  rintro v ⟨hx,hy⟩
  change safeLabel n (X v) (Y v) = c
  rwa [hx,hy]

private theorem location {i j : ℕ} {l : J} (eq : safeLabel n i j = some l) :
    i = lane l ∧ 0 < j ∧ j < n := by
  unfold safeLabel at eq
  split at eq
  · unfold bridgeTo at eq
    split at eq
    · obtain rfl := Option.some.inj eq
      rw [lane,Equiv.apply_symm_apply]
      simp only
      omega
    contradiction
  contradiction

/-- All cells on the last row belong to the ground. The leftmost one was
already grounded in the original comb. -/
private theorem ground (mesh : Mesh a z (2 * Fintype.card J) n X Y)
    (old : Tied a z ((fun v ↦ bridgeTo (J := J) (X v) (Y v)) ⁻¹' {none})) :
    Tied a z ((fun v ↦ safeLabel (J := J) n (X v) (Y v)) ⁻¹' {none}) := by
  intro w flat
  have sub : (fun v ↦ bridgeTo (J := J) (X v) (Y v)) ⁻¹' {none} ⊆
      (fun v ↦ safeLabel (J := J) n (X v) (Y v)) ⁻¹' {none} := by
    intro v hv
    change bridgeTo (J := J) (X v) (Y v) = none at hv
    change safeLabel (J := J) n (X v) (Y v) = none
    simp [safeLabel,hv]
  have left (v : V) (hv : v ∈ cell X Y 0 n) : bridgeTo (J := J) (X v) (Y v) = none := by
    simp [hv.1,bridgeTo]
  obtain ⟨u,hu⟩ := mesh.full 0 (Nat.zero_le _) n le_rfl
  have orig := old w (fun e h k ↦ flat e (sub h) (sub k)) u (left u hu)
  have top (i : ℕ) : cell X Y i n ⊆
      (fun v ↦ safeLabel (J := J) n (X v) (Y v)) ⁻¹' {none} :=
    part (by simp [safeLabel])
  have across (i : ℕ) (hi : i ≤ 2 * Fintype.card J) :
      ∀ v ∈ cell X Y i n, w u = w v := by
    induction i with
    | zero => exact fun v hv ↦ orig v (left v hv)
    | succ i ih =>
      have tied := mesh.tied _ hi n le_rfl w (fun e h k ↦ flat e (top _ h) (top _ k))
      intro v hv
      obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := mesh.across i hi n le_rfl
      · exact (ih (by omega) _ h).trans ((flat e (top _ h) (top _ k)).trans (tied _ k v hv))
      exact (ih (by omega) _ k).trans ((flat e (top _ h) (top _ k)).symm.trans (tied _ h v hv))
  have same (v : V) (hv : safeLabel (J := J) n (X v) (Y v) = none) : w u = w v := by
    obtain ⟨hi,hj⟩ := mesh.bound v
    rcases hj.eq_or_lt with eq|lt
    · exact across _ hi v ⟨rfl,eq⟩
    rw [safeLabel,ite_eq_left lt] at hv
    exact orig v hv
  exact fun v hv t ht ↦ (same v hv).symm.trans (same t ht)

theorem safeTeeth :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Subdivision in
    open Wall in
    ∀ {V E J : Type} [Fintype J] (a z : E → V) (n : ℕ) (X Y : V → ℕ),
      Mesh a z (2 * Fintype.card J) n X Y → 2 ≤ n →
      Star a z (fun v ↦ safeLabel (J := J) n (X v) (Y v)) ∧
      ∀ (l : J) (j : ℕ), 0 < j → j < n → safeLabel n (lane l) j = some l ∧
        safeLabel (J := J) n (lane l + 1) j = none := by
  intro V E J _ a z n X Y mesh size
  obtain ⟨star,labels⟩ := teeth a z n X Y mesh (by omega)
  have small (l : J) : lane l ≤ 2 * Fintype.card J := by
    have := ((Fintype.equivFin J) l).isLt
    unfold lane
    omega
  have tooth (l : J) (j : ℕ) (pos : 0 < j) (lt : j < n) :
      safeLabel n (lane l) j = some l ∧ safeLabel (J := J) n (lane l + 1) j = none := by
    simpa only [safeLabel,ite_eq_left lt] using labels l j pos
  have bottom (i : ℕ) : safeLabel (J := J) n i 0 = none := by simp [safeLabel,bridgeTo]
  refine ⟨⟨?_,?_,?_⟩,tooth⟩
  · rintro (_|l)
    · obtain ⟨v,hv⟩ := mesh.full 0 (by omega) 0 (by omega)
      exact ⟨v,part (bottom 0) hv⟩
    obtain ⟨v,hv⟩ := mesh.full _ (small l) 1 (by omega)
    exact ⟨v,part (tooth l 1 Nat.one_pos size).1 hv⟩
  · rintro (_|l)
    · exact ground mesh (star.2.1 none)
    intro w flat
    obtain ⟨u,hu⟩ := mesh.full _ (small l) 1 (by omega)
    have sub (j : ℕ) (pos : 1 ≤ j) (lt : j < n) :=
      part (X := X) (Y := Y) (tooth l j pos lt).1
    have local_tie (j : ℕ) (pos : 1 ≤ j) (lt : j < n) :=
      mesh.tied _ (small l) _ lt.le w (fun e h k ↦ flat e (sub j pos lt h) (sub j pos lt k))
    have column (j : ℕ) (pos : 1 ≤ j) (lt : j < n) :
        ∀ v ∈ cell X Y (lane l) j, w u = w v := by
      induction j, pos using Nat.le_induction with
      | base => exact local_tie 1 le_rfl lt u hu
      | succ j pos ih =>
        have prev := sub j pos (by omega)
        have next := sub (j+1) (by omega) lt
        have tied := local_tie (j+1) (by omega) lt
        have earlier := ih (by omega)
        intro v hv
        obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := mesh.along _ (small l) j (by omega)
        · exact (earlier _ h).trans ((flat e (prev h) (next k)).trans (tied _ k v hv))
        exact (earlier _ k).trans ((flat e (next h) (prev k)).symm.trans (tied _ h v hv))
    have same (v : V) (hv : safeLabel n (X v) (Y v) = some l) : w u = w v := by
      obtain ⟨eq,pos,lt⟩ := location hv
      exact column _ pos lt v ⟨eq,rfl⟩
    exact fun v hv t ht ↦ (same v hv).symm.trans (same t ht)
  intro l
  obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := mesh.along _ (small l) 0 (by omega)
  · exact ⟨e,.inr ⟨part (bottom _) h,part (tooth l 1 Nat.one_pos size).1 k⟩⟩
  exact ⟨e,.inl ⟨part (tooth l 1 Nat.one_pos size).1 h,part (bottom _) k⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Grounded steering for a rectangular mesh -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

theorem groundLanes :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Subdivision Switch in
    open Wall in
    ∀ {E V R J : Type} [Fintype R] [Fintype J] (a z : E → V) (m n : ℕ)
      (S : Set V) (x : R → V) (g : R → J) (u v : R → ℕ), 2 ≤ n → 2*Fintype.card J ≤ m →
      (∀ i, 2*Fintype.card J ≤ u i ∧ u i + 2*Fintype.card J ≤ m ∧ 0 < v i ∧ v i < n) →
      Spaced v (4*Fintype.card J + 2) → SafePlaced a z m n 0 S x u v → Grounded a z S x g := groundLanes_of_safe safeTeeth

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Grounding the fringe of a subdivided wall -/

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Wall Subdivision

theorem wallGuard_of_arrangement (arr : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Switch in
    ∀ {R : Type} [Fintype R] (r h d : ℕ) (D : Link r → ℕ) (x : R → Mark D),
      d ≤ h → Fintype.card R ≤ h → 2*margin h ≤ r → Clear D x (margin h) →
      ∃ w : R → ℕ, Spaced w (4*h+2) ∧ (∀ i, d < w i ∧ w i+d < count r h) ∧
        SafePlaced (source (lo r) D) (target (hi r) D) (width r) (count r h)
          d (fringe D d) x (leftSlot ∘ owner D ∘ x) w)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations BoxGrid Switch in
    ∀ (r h d : ℕ) (D : Link r → ℕ) (T : Set (Mark D)),
      2*guarding h d ≤ r → (∀ v ∈ T, inside (owner D v) (guarding h d)) →
      Apart (owner D) (far (guarding h d)) T →
        Guard (source (lo r) D) (target (hi r) D) T (fringe D d) h := by
  intro r h d D T size inner apart R J _ _ cards x g inj sub
  let t := h + d + 1
  change 2 * margin t ≤ r at size
  have mem (i : R) := sub (Set.mem_range_self i)
  have clear : Clear D x (margin t) :=
    ⟨fun i ↦ inner _ (mem i), fun i j near ↦ inj (apart _ (mem i) _ (mem j) near)⟩
  have budget : h + d + 1 = t := rfl
  obtain ⟨w, spaced, heights, placed⟩ :=
    arr r t d D x (by omega) (by omega) size clear
  obtain ⟨_, _, _, wide, _, _, _, slots⟩ := enough r t D x size clear
  have tall : 2*d + 2 ≤ count r t := by
    unfold margin at size
    unfold count
    omega
  let u := leftSlot ∘ owner D ∘ x
  have pos (i : R) : 2*t ≤ u i ∧ u i + 2*t + 1 ≤ width r :=
    ⟨(slots i).1, (slots i).2.1⟩
  have trimmed := trim (source (lo r) D) (target (hi r) D) (width r) (count r t) d
    (fringe D d) x u w (by omega) (by omega) (by
      intro i
      have := pos i
      have := heights i
      omega) placed
  refine groundLanes _ _ _ _ _ x g _ _ (by omega) (by omega) ?_ ?_ trimmed
  · intro i
    have := pos i
    have := heights i
    omega
  intro i j ne
  have gap := spaced i j ne
  simp only [Gap] at gap ⊢
  omega

end GroupOptimization.DeltaModularIP.Shared.Tracks

/-! # Routing through the subdivided elementary wall -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {x : R → Mark D} {T : Set (Mark D)}

theorem Clear.mono {s t : ℕ} (sep : Clear D x t) (le : s ≤ t) : Clear D x s := by
  refine ⟨?_,?_⟩
  · intro i
    have pos := sep.1 i
    unfold inside at *
    omega
  intro i j near
  apply sep.2 i j
  unfold within close at *
  omega

private theorem interior_level {g : ℕ → ℕ → ℕ} (slow : slope (peak h (4*h+2)) g)
    (hd : d ≤ h) (pos : inside P (margin h)) (j : ℕ) :
    d < band (count r h) (peak h (4*h+2)) g (height P) j ∧
    band (count r h) (peak h (4*h+2)) g (height P) j + d < count r h := by
  have bound := slow.1 (height P) j
  dsimp only [inside,margin,band,count,height] at *
  omega

private theorem margin_place (y : Mark D) (out : y ∈ fringe D d)
    (c : (e : Link r) → Fin (D e + 1)) {f g : ℕ → ℕ → ℕ}
    (slowX : slope 16 f) (slowY : slope (peak h (4*h+2)) g) :
    let Q := pull (lo r) (hi r) D c y
    let X := band (width r) 16 f (col Q) (row Q)
    Periphery (width r) (count r h) d
      (X,band (count r h) (peak h (4*h+2)) g (height Q) X) := by
  let Q := pull (lo r) (hi r) D c y
  let X := band (width r) 16 f (col Q) (row Q)
  have near : far 1 Q (owner D y) := by
    unfold Q
    rcases y with P|⟨e,j⟩
    · change far 1 P P
      unfold far within close
      omega
    have edge := (wallSteps r _ _).mp ⟨e,rfl,rfl⟩
    simp only [pull,owner,Sum.elim_inr]
    split <;> unfold far within close <;> omega
  by_contra bad
  have fx := slowX.1 (col Q) (row Q)
  have gy := slowY.1 (height Q) X
  apply out
  dsimp only [Q,X,inside,Periphery,far,within,close,band,width,count,height] at *
  omega

theorem safeArrange :
    ∀ {R : Type} [Fintype R] (r h d : ℕ) (D : Link r → ℕ) (x : R → Mark D),
      d ≤ h → Fintype.card R ≤ h → 2*margin h ≤ r → Clear D x (margin h) →
      ∃ w : R → ℕ, Spaced w (4*h+2) ∧ (∀ i, d < w i ∧ w i+d < count r h) ∧
        SafePlaced (source (lo r) D) (target (hi r) D) (width r) (count r h)
          d (fringe D d) x (leftSlot ∘ owner D ∘ x) w := by
  intro R _ r h d D x hd size room sep
  obtain ⟨iso,large,wide,_,_,tall,spread,pos⟩ := enough r h D x room sep
  obtain ⟨X,parts,small,gaps⟩ := measuredSlots r D x large wide
    (sep.mono (by unfold margin; omega)) (fun i ↦ by
      have h := (pos i).2.1
      omega)
  let u := leftSlot ∘ owner D ∘ x
  let v := height ∘ owner D ∘ x
  obtain ⟨f,w,good,⟨g,slow,form⟩,far,yes⟩ :=
    measuredHeights h (width r) (r-1) (count r h) (4*h+2) u v size tall (fun i ↦ (pos i).2.2) spread
  let q (b) (P : Site r) := (X b P, f (height P) (X b P))
  obtain ⟨c,hold,hits⟩ := pathChoices (lo r) (hi r) D x q
    (fun i b ↦ (u i + if b then 0 else 1,w i)) iso
    (raise r D x X f w gaps (fun i ↦ (yes i).2.2))
  refine ⟨w,far,?_,fun b ↦ q b ∘ pull (lo r) (hi r) D (c b),?_,hold,hits,?_⟩
  · intro i
    rw [← (yes i).2.2 (u i) (v i) (by unfold within close; omega),form]
    exact interior_level slow hd (sep.1 i) _
  case refine_3 =>
    intro b y out
    obtain ⟨t,sl,eq⟩ := small b
    dsimp only [Function.comp_apply,q]
    rw [form,eq]
    exact margin_place y out (c b) sl slow
  intro b
  have swap := reverse _ _ _ _ _ _ (parts b)
  have mesh := reverse _ _ _ _ _ _ (coarsen _ _ _ _ _ _ _ _ swap good)
  exact liftMesh _ _ _ _ _ _ _ (X b) (fun P ↦ f (height P) (X b P))
    (pullCollapse (lo r) (hi r) D (c b)) mesh

theorem wallGuard :
    ∀ (r h d : ℕ) (D : Link r → ℕ) (T : Set (Mark D)),
      2*guarding h d ≤ r → (∀ v ∈ T, inside (owner D v) (guarding h d)) →
      Apart (owner D) (far (guarding h d)) T →
        Guard (source (lo r) D) (target (hi r) D) T (fringe D d) h := wallGuard_of_arrangement safeArrange

theorem arrange :
    ∀ {R : Type} [Fintype R] (r h : ℕ) (D : Link r → ℕ) (x : R → Mark D),
      Fintype.card R ≤ h → 2*margin h ≤ r → Clear D x (margin h) →
      ∃ w : R → ℕ, Spaced w (4*h+2) ∧ (∀ i, 0 < w i ∧ w i ≤ count r h) ∧
        Placed (source (lo r) D) (target (hi r) D) (width r) (count r h)
          x (leftSlot ∘ owner D ∘ x) w := by
  intro R _ r h D x size room sep
  obtain ⟨w,far,yes,F,mesh,hold,hits,_⟩ := safeArrange r h 0 D x (Nat.zero_le _) size room sep
  refine ⟨w,far,fun i ↦ ⟨(yes i).1,?_⟩,F,mesh,hold,hits⟩
  have := (yes i).2
  omega

theorem wallMobile :
    ∀ (r h : ℕ) (D : Link r → ℕ) (T : Set (Mark D)),
      2*margin h ≤ r → (∀ v ∈ T, inside (owner D v) (margin h)) →
      Apart (owner D) (far (margin h)) T →
        Mobile (source (lo r) D) (target (hi r) D) T h := by
  intro r h D T room deep apart R J _ _ small x g inj sub
  have sep : Clear D x (margin h) :=
    ⟨fun i ↦ deep _ (sub ⟨i,rfl⟩),fun i j e ↦
      inj (apart _ (sub ⟨i,rfl⟩) _ (sub ⟨j,rfl⟩) e)⟩
  obtain ⟨_,_,_,wide,pos,_,_,fit⟩ := enough r h D x room sep
  obtain ⟨w,sp,good,placed⟩ := arrange r h D x (by omega) room sep
  apply joinLanes _ _ _ _ x g _ w pos (by omega) _ _ placed
  · intro i
    have hx := (fit i).1
    have hx' := (fit i).2.1
    dsimp only [Function.comp_apply]
    exact ⟨by omega,by omega,good i⟩
  intro i j ne
  have gap := sp i j ne
  unfold Gap at *
  omega

end GroupOptimization.DeltaModularIP.Shared.Tracks

end
