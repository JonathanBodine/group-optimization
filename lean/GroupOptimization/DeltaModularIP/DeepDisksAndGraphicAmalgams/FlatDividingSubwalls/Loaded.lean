import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.Definitions
import GroupOptimization.DeltaModularIP.DeepDisksAndGraphicAmalgams.SparseReadingsAtSeparatedVerticesHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.Tables

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

variable {G : Graph U E}

open PlaneWall (Sphere)

section

open Interface (Operations)

variable {Ω : Type} {N : Ω → ℕ} {x y z : Ω → Value}

-- Bounded instruction counts for fixed-size parts of the answer.
def flatDividingSubwalls_aux_run (N : Ω → ℕ) (x y : Ω → Value) :=
  Time N (fun i ↦ (y i).words) ∧ ∃ (q : Program) (c : ℕ) (a : Ω → Cost),
    Time N (fun i ↦ (a i).time) ∧ ∀ i, q.Exec (x i) (a i) (y i) ∧ (a i).calls = 0 ∧
      ∃ t ≤ c, Operations q (x i) t (y i)

private theorem flatDividingSubwalls_aux_prim (p : Prim)
    (hx : Time N (fun i ↦ (x i).words)) (hy : Time N (fun i ↦ (y i).words))
    (e : ∀ i, p.eval (x i) = some (y i)) : flatDividingSubwalls_aux_run N x y :=
  ⟨hy,.code (.rational (.prim p)),1,fun i ↦ .step (x i) (y i),
    ((hx.add hy).add (.const 1)).pow 2,
    fun i ↦ ⟨.code (.rational (.prim (e i))),rfl,1,le_rfl,.prim (e i)⟩⟩

private theorem flatDividingSubwalls_aux_comp (a : flatDividingSubwalls_aux_run N x y) (b : flatDividingSubwalls_aux_run N y z) : flatDividingSubwalls_aux_run N x z := by
  obtain ⟨_,p,c,s,t,f⟩ := a
  obtain ⟨w,q,d,r,u,g⟩ := b
  refine ⟨w,.comp p q,c+d,fun i ↦ .join (s i) (r i),(t.add u).add (.const 1),?_⟩
  intro i
  obtain ⟨hp,hp',k,hk,h⟩ := f i
  obtain ⟨hq,hq',l,hl,e⟩ := g i
  exact ⟨.comp hp hq,by simp [Cost.join,hp',hq'],_,Nat.add_le_add hk hl,.comp h e⟩

theorem flatDividingSubwalls_aux_apply (p : Prim) (a : flatDividingSubwalls_aux_run N x y)
    (e : ∀ i, p.eval (y i) = some (z i)) (h : ∀ i, (z i).words ≤ (y i).words) :
    flatDividingSubwalls_aux_run N x z :=
  flatDividingSubwalls_aux_comp a (flatDividingSubwalls_aux_prim p a.1 (a.1.mono h) e)

theorem flatDividingSubwalls_aux_pair (a : flatDividingSubwalls_aux_run N x y) (b : flatDividingSubwalls_aux_run N x z) :
    flatDividingSubwalls_aux_run N x (fun i ↦ .pair (y i) (z i)) := by
  obtain ⟨w,p,c,s,t,f⟩ := a
  obtain ⟨v,q,d,r,u,g⟩ := b
  have o : Time N (fun i ↦ (Value.pair (y i) (z i)).words) := (w.add v).add (.const 1)
  refine ⟨o,.pair p q,c+d+1,fun i ↦ .pair (s i) (r i) (y i) (z i),
    ((t.add u).add (.const 1)).add ((((Small.const 1).add w).add v).add o |>.pow 2),?_⟩
  intro i
  obtain ⟨hp,hp',k,hk,h⟩ := f i
  obtain ⟨hq,hq',l,hl,e⟩ := g i
  exact ⟨.pair hp hq,by simp [Cost.pair,Cost.join,hp',hq'],_,
    Nat.add_le_add_right (Nat.add_le_add hk hl) 1,.pair h e⟩

theorem flatDividingSubwalls_aux_takeLeft (a : flatDividingSubwalls_aux_run N x (fun i ↦ .pair (y i) (z i))) :
    flatDividingSubwalls_aux_run N x y :=
  flatDividingSubwalls_aux_apply .fst a (fun _ ↦ rfl) (by intro i; simp only [Value.words]; omega)

theorem flatDividingSubwalls_aux_takeRight (a : flatDividingSubwalls_aux_run N x (fun i ↦ .pair (y i) (z i))) :
    flatDividingSubwalls_aux_run N x z :=
  flatDividingSubwalls_aux_apply .snd a (fun _ ↦ rfl) (by intro i; simp only [Value.words]; omega)

private theorem flatDividingSubwalls_aux_tab {f : Ω → Fin n → Value}
    (a : flatDividingSubwalls_aux_run N x (fun _ ↦ .idx n))
    (b : flatDividingSubwalls_aux_run (fun j : Steps (fun _ : Ω ↦ n) ↦ N j.1)
      (fun j ↦ .pair (x j.1) (.idx j.2.val)) (fun j ↦ f j.1 j.2)) :
    flatDividingSubwalls_aux_run N x (fun i ↦ .vec n (f i)) := by
  obtain ⟨_,p,c,s,t,h⟩ := a
  obtain ⟨v,q,d,r,u,g⟩ := b
  have vs : Time N (fun i ↦ ∑ j, (f i j).words) :=
    Small.sum (f := fun i j ↦ (f i j).words) v (.const n)
  have us : Time N (fun i ↦ ∑ j : Fin n, (r ⟨i,j⟩).time) :=
    Small.sum (f := fun i (j : Fin n) ↦ (r ⟨i,j⟩).time) u (.const n)
  refine ⟨(vs.add (.const n)).add (.const 1),.tab p q,c+n*d,
    fun i ↦ .join (s i) (.many fun j : Fin n ↦ r ⟨i,j⟩),
    (t.add (us.add (.const ((n+1)^2)))).add (.const 1),?_⟩
  intro i
  obtain ⟨hp,hp',k,hk,h⟩ := h i
  choose l hl hq using fun j : Fin n ↦ (g ⟨i,j⟩).2.2
  refine ⟨.tab hp (fun j ↦ (g ⟨i,j⟩).1),?_,_,Nat.add_le_add hk ?_,.tab h hq⟩
  · simp only [Cost.join,Cost.many,hp',zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ (g ⟨i,j⟩).2.1
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hl j)

private theorem flatDividingSubwalls_aux_select {f : Ω → Bool} (a : flatDividingSubwalls_aux_run N x (fun i ↦ .bit (f i)))
    (b : flatDividingSubwalls_aux_run N x y) (c : flatDividingSubwalls_aux_run N x z) :
    flatDividingSubwalls_aux_run N x (fun i ↦ if f i then y i else z i) := by
  obtain ⟨_,q,d,s,u,h⟩ := a
  obtain ⟨v,p,e,t,w,g⟩ := b
  obtain ⟨k,r,l,o,j,m⟩ := c
  refine ⟨(v.max k).mono (fun i ↦ by dsimp only; split; exact le_max_left ..; exact le_max_right ..),
    .branch q p r,d+max e l,fun i ↦ .join (s i) (if f i then t i else o i),
    (u.add ((w.max j).mono ?_)).add (.const 1),?_⟩
  · intro i
    split
    · exact le_max_left ..
    exact le_max_right ..
  intro i
  obtain ⟨hq,hs,a,ha,h⟩ := h i
  dsimp only at hq h ⊢
  cases flag : f i <;> rw [flag] at hq h
  · obtain ⟨hr,ho,b,hb,g⟩ := m i
    simp only [Bool.false_eq_true,↓reduceIte]
    exact ⟨.branchF hq hr,by simp [Cost.join,hs,ho],a+b,
      Nat.add_le_add ha (hb.trans (le_max_right ..)),.branch h g⟩
  obtain ⟨hp,ht,b,hb,g⟩ := g i
  simp only [↓reduceIte]
  exact ⟨.branchT hq hp,by simp [Cost.join,hs,ht],a+b,
    Nat.add_le_add ha (hb.trans (le_max_left ..)),.branch h g⟩

end

section

variable {Ω : Type} {N : Ω → ℕ} {x y z : Ω → Value}

private abbrev flatDividingSubwalls_aux_steps (Ω : Type) (n : ℕ) := Steps (fun _ : Ω ↦ n)

private def flatDividingSubwalls_aux_arg (x : Ω → Value) (n : ℕ) (j : flatDividingSubwalls_aux_steps Ω n) :=
  Value.pair (x j.1) (.idx j.2.val)

private theorem flatDividingSubwalls_aux_argWords (hx : Time N (fun i ↦ (x i).words)) (n : ℕ) :
    Time (fun j : flatDividingSubwalls_aux_steps Ω n ↦ N j.1) (fun j ↦ (flatDividingSubwalls_aux_arg x n j).words) := by
  refine ((hx.pull Sigma.fst).add (.const (n+1))).mono ?_
  rintro ⟨i,j⟩
  change (x i).words + (j.val+1) + 1 ≤ (x i).words + (n+1)
  have h : j.val < n := j.isLt
  omega

private theorem flatDividingSubwalls_aux_body (hx : Time N (fun i ↦ (x i).words)) (a : flatDividingSubwalls_aux_run N x y)
    (n : ℕ) : flatDividingSubwalls_aux_run (fun j : flatDividingSubwalls_aux_steps Ω n ↦ N j.1) (flatDividingSubwalls_aux_arg x n) (fun j ↦ y j.1) := by
  obtain ⟨w,p,c,r,t,f⟩ := a
  exact flatDividingSubwalls_aux_comp (flatDividingSubwalls_aux_prim .fst (flatDividingSubwalls_aux_argWords hx n) (hx.pull Sigma.fst) (fun _ ↦ rfl))
    ⟨w.pull Sigma.fst,p,c,fun j ↦ r j.1,t.pull Sigma.fst,fun j ↦ f j.1⟩

theorem flatDividingSubwalls_aux_repeat (hx : Time N (fun i ↦ (x i).words))
    (a : flatDividingSubwalls_aux_run N x (fun _ ↦ .idx n)) (b : flatDividingSubwalls_aux_run N x y) :
    flatDividingSubwalls_aux_run N x (fun i ↦ .vec n fun _ ↦ y i) :=
  flatDividingSubwalls_aux_tab a (flatDividingSubwalls_aux_body hx b n)

theorem flatDividingSubwalls_aux_first {k : Ω → ℕ} {v : ∀ i, Fin (k i) → Value}
    (a : flatDividingSubwalls_aux_run N x (fun i ↦ .vec (k i) (v i)))
    (b : flatDividingSubwalls_aux_run N x (fun _ ↦ .idx 0)) (positive : ∀ i, 0 < k i) :
    flatDividingSubwalls_aux_run N x (fun i ↦ v i ⟨0,positive i⟩) := by
  refine flatDividingSubwalls_aux_apply .get (flatDividingSubwalls_aux_pair a b) (fun i ↦ by simp [Prim.eval,positive i]) ?_
  intro i
  have h := Finset.single_le_sum (f := fun j ↦ (v i j).words) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ (⟨0,positive i⟩ : Fin (k i)))
  simp only [Value.words]
  omega

theorem flatDividingSubwalls_aux_get {k : Ω → ℕ} {v : ∀ i, Fin (k i) → Value} {j : ∀ i, Fin (k i)}
    (a : flatDividingSubwalls_aux_run N x (fun i ↦ .vec (k i) (v i)))
    (b : flatDividingSubwalls_aux_run N x (fun i ↦ .idx (j i).val)) : flatDividingSubwalls_aux_run N x (fun i ↦ v i (j i)) := by
  refine flatDividingSubwalls_aux_apply .get (flatDividingSubwalls_aux_pair a b) (fun i ↦ by simp [Prim.eval]) ?_
  intro i
  have h := Finset.single_le_sum (f := fun j ↦ (v i j).words) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ (j i))
  simp only [Value.words]
  omega

theorem flatDividingSubwalls_aux_two (hx : Time N (fun i ↦ (x i).words))
    (one : flatDividingSubwalls_aux_run N x (fun _ ↦ .idx 1)) (a : flatDividingSubwalls_aux_run N x y) (b : flatDividingSubwalls_aux_run N x z) :
    flatDividingSubwalls_aux_run N x (fun i ↦ .vec 2 fun j ↦ if j.val = 0 then y i else z i) := by
  have two : flatDividingSubwalls_aux_run N x (fun _ ↦ .idx 2) := flatDividingSubwalls_aux_apply .add (flatDividingSubwalls_aux_pair one one)
    (fun _ ↦ rfl) (fun _ ↦ by decide)
  have idx : flatDividingSubwalls_aux_run (fun j : flatDividingSubwalls_aux_steps Ω 2 ↦ N j.1) (flatDividingSubwalls_aux_arg x 2) (fun j ↦ .idx j.2.val) :=
    flatDividingSubwalls_aux_prim .snd (flatDividingSubwalls_aux_argWords hx 2) ((Small.const 2).mono fun j ↦ j.2.isLt) (fun _ ↦ rfl)
  have lt := flatDividingSubwalls_aux_apply .lt (flatDividingSubwalls_aux_pair idx (flatDividingSubwalls_aux_body hx one 2))
    (z := fun j ↦ .bit (decide (j.2.val < 1))) (fun _ ↦ rfl)
    (fun _ ↦ by simp only [Value.words]; omega)
  apply flatDividingSubwalls_aux_tab two
  have sel := flatDividingSubwalls_aux_select lt (flatDividingSubwalls_aux_body hx a 2) (flatDividingSubwalls_aux_body hx b 2)
  simp only [decide_eq_true_eq,Nat.lt_one_iff] at sel
  exact sel

end

section

structure flatDividingSubwalls_aux_inp (r : ℕ) where
  u : ℕ
  m : ℕ
  G : Graph (Fin u) (Fin m)
  H : Wall G (r+1)
  full : fullWall H

def flatDividingSubwalls_aux_N (a : flatDividingSubwalls_aux_inp r) := a.u + a.m

def flatDividingSubwalls_aux_src (a : flatDividingSubwalls_aux_inp r) := Value.pair (graphCode a.G) (wallCode a.H)

def flatDividingSubwalls_aux_x (a : flatDividingSubwalls_aux_inp r) := start (flatDividingSubwalls_aux_src a)

private theorem flatDividingSubwalls_aux_vecBound {n k : ℕ} (f : Fin n → Value) (h : ∀ i, (f i).words ≤ k) :
    (Value.vec n f).words ≤ n*k + n + 1 := by
  have g := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at g
  exact Nat.add_le_add_right (Nat.add_le_add_right g n) 1

theorem flatDividingSubwalls_aux_inputWords :
    Time (flatDividingSubwalls_aux_N (r := r)) (fun a ↦ (flatDividingSubwalls_aux_x a).words) := by
  have u : Time (flatDividingSubwalls_aux_N (r := r)) (fun a ↦ a.u) := Small.base.mono fun a ↦ Nat.le_add_right ..
  have m : Time (flatDividingSubwalls_aux_N (r := r)) (fun a ↦ a.m) := Small.base.mono fun a ↦ Nat.le_add_left ..
  refine (((m.mul ((u.add u).add (.const 3))).add (m.mul m)).add
    ((u.mul (.const (3*(r+1)+5))).add ((m.mul (.const 2)).add (.const 20)))).mono ?_
  intro a
  let l := a.H.steps.toFinset.sort (· ≤ ·)
  have len : l.length ≤ a.m := by
    rw [show l.length = a.H.steps.toFinset.card by simp [l]]
    simpa using Finset.card_le_univ a.H.steps.toFinset
  have edges : (Value.vec a.m (fun e ↦ Value.pair (.idx (a.G.tail e).val)
      (.idx (a.G.head e).val))).words ≤ a.m*(a.u+a.u+3) + a.m + 1 := by
    apply flatDividingSubwalls_aux_vecBound
    intro i
    simp only [Value.words]
    omega
  have steps : (setCode a.H.steps).words ≤ a.m*a.m+a.m+1 := by
    refine le_trans (flatDividingSubwalls_aux_vecBound (fun i : Fin l.length ↦ .idx (l.get i).val)
      (k := a.m) (fun i ↦ (l.get i).isLt)) ?_
    gcongr
  have coords : (wallCode a.H).words ≤ (setCode a.H.steps).words +
      (a.u*(3*(r+1)+3)+a.u+1)+1 := by
    unfold wallCode
    rw [Value.words]
    refine Nat.add_le_add_right (Nat.add_le_add_left (flatDividingSubwalls_aux_vecBound _ ?_) _) _
    intro i
    split
    · rename_i h
      have := h.choose.property.2.1
      have := h.choose.property.2.2.2.1
      simp only [Value.words]
      omega
    simp only [Value.words]
    omega
  change 4 + (a.u + 1 + (Value.vec a.m (fun e ↦ Value.pair (.idx (a.G.tail e).val)
    (.idx (a.G.head e).val))).words + 1 + (wallCode a.H).words + 1) + 1 ≤ _
  nlinarith

abbrev flatDividingSubwalls_aux_can (y : flatDividingSubwalls_aux_inp r → Value) := flatDividingSubwalls_aux_run flatDividingSubwalls_aux_N flatDividingSubwalls_aux_x y

theorem flatDividingSubwalls_aux_one : flatDividingSubwalls_aux_can (r := r) (fun _ ↦ .idx 1) := by
  have seed : flatDividingSubwalls_aux_can (r := r) (fun _ ↦ .pair (.idx 1) (.rat 1)) :=
    flatDividingSubwalls_aux_prim .fst flatDividingSubwalls_aux_inputWords (.const 4) (fun _ ↦ rfl)
  exact flatDividingSubwalls_aux_takeLeft seed

theorem flatDividingSubwalls_aux_zero : flatDividingSubwalls_aux_can (r := r) (fun _ ↦ .idx 0) :=
  flatDividingSubwalls_aux_apply .sub (flatDividingSubwalls_aux_pair flatDividingSubwalls_aux_one flatDividingSubwalls_aux_one) (fun _ ↦ rfl) (fun _ ↦ by decide)

theorem flatDividingSubwalls_aux_true : flatDividingSubwalls_aux_can (r := r) (fun _ ↦ .bit true) :=
  flatDividingSubwalls_aux_apply .eq (flatDividingSubwalls_aux_pair flatDividingSubwalls_aux_one flatDividingSubwalls_aux_one) (fun _ ↦ rfl) (fun _ ↦ by decide)

theorem flatDividingSubwalls_aux_payload : flatDividingSubwalls_aux_can (r := r) flatDividingSubwalls_aux_src :=
  flatDividingSubwalls_aux_prim .snd flatDividingSubwalls_aux_inputWords (flatDividingSubwalls_aux_inputWords.mono (fun i ↦ by
    change (flatDividingSubwalls_aux_src i).words ≤ 4 + (flatDividingSubwalls_aux_src i).words + 1
    omega)) (fun _ ↦ rfl)

/-- Theorem 8.9. Both fixed programs return the specified answer on each wall.
The vector program has separate bounds on work and register width. -/
def flatDividingSubwalls_aux_graphRun (r : ℕ)
    (y : flatDividingSubwalls_aux_inp r → Value) :=
  ∃ (q : Program) (code : List GraphRAM.Instruction) (c d e : ℕ), ∀ i : flatDividingSubwalls_aux_inp r,
    graphRun q code c d e i.u i.m (flatDividingSubwalls_aux_src i) (fun out ↦ out = y i)

-- For a labelled wall all leaves in the graph and the wall codes are
-- indices. In particular both alternatives for a coordinate have two fields.
theorem flatDividingSubwalls_aux_coordinates {u m : ℕ} {Γ : Graph (Fin u) (Fin m)}
    (H : Wall Γ r) :
    ∃ v : Fin u → ℕ × ℕ, wallCode H = .pair (setCode H.steps)
      (.vec u (fun i ↦ .pair (.idx (v i).1) (.idx (v i).2))) := by
  refine ⟨fun i ↦ if h : ∃ j, H.vertex j = i then h.choose.val else (0,0),?_⟩
  unfold wallCode
  congr 2
  funext i
  dsimp only
  split <;> rfl

private def flatDividingSubwalls_aux_indexList := ruralDivisions_aux_isVector ruralDivisions_aux_isIndex

private def flatDividingSubwalls_aux_coordinateList := ruralDivisions_aux_isVector (ruralDivisions_aux_isPair ruralDivisions_aux_isIndex ruralDivisions_aux_isIndex)

private def flatDividingSubwalls_aux_wallList := ruralDivisions_aux_isVector (ruralDivisions_aux_isPair flatDividingSubwalls_aux_indexList flatDividingSubwalls_aux_coordinateList)

private def flatDividingSubwalls_aux_shape (v : Value) :=
  ∃ b w, v = .pair (.bit b) w ∧
    (b = true → ruralDivisions_aux_isVector flatDividingSubwalls_aux_indexList w) ∧
    (b = false → ruralDivisions_aux_isPair flatDividingSubwalls_aux_indexList flatDividingSubwalls_aux_wallList w)

private theorem flatDividingSubwalls_aux_setShape {u : ℕ} (S : Set (Fin u)) : flatDividingSubwalls_aux_indexList (setCode S) :=
  ⟨_,_,rfl,fun _ ↦ ⟨_,rfl⟩⟩

theorem flatDividingSubwalls_aux_outShape {p t h : ℕ} {i : flatDividingSubwalls_aux_inp r} {y : Value}
    (valid : flatAnswer i.H p t h y) : flatDividingSubwalls_aux_shape y := by
  rcases valid with ⟨B,_,rfl⟩|⟨X,W,_,rfl⟩
  · exact ⟨true,_,rfl,fun _ ↦ ⟨_,_,rfl,fun j ↦ flatDividingSubwalls_aux_setShape (B j)⟩,by simp⟩
  refine ⟨false,_,rfl,by simp,fun _ ↦ ⟨_,_,rfl,flatDividingSubwalls_aux_setShape X,_,_,rfl,?_⟩⟩
  intro j
  obtain ⟨v,e⟩ := flatDividingSubwalls_aux_coordinates (W j)
  exact ⟨_,_,e,flatDividingSubwalls_aux_setShape _,_,_,rfl,fun _ ↦ ⟨_,_,rfl,⟨_,rfl⟩,⟨_,rfl⟩⟩⟩

section

variable {Ω : Type} {W : ruralDivisions_aux_env Ω} {n : Ω → ℕ}

private theorem flatDividingSubwalls_aux_encodeIndices (one : ruralDivisions_aux_P W (fun _ ↦ .idx 1))
    {v : ∀ i, Fin (n i) → ℕ}
    (a : ruralDivisions_aux_P W (fun i ↦ .vec (n i) fun j ↦ .idx (v i j))) :
    ruralDivisions_aux_encoded W (fun i ↦ .vec (n i) fun j ↦ .idx (v i j)) := by
  apply ruralDivisions_aux_P.encodeVector one (ruralDivisions_aux_P.len a)
  intro T l j
  exact ruralDivisions_aux_P.encodeIndex (ruralDivisions_aux_P.pull (π := Sigma.fst) one l) (ruralDivisions_aux_P.get (j := fun i : Σ i, Fin (n i) ↦ i.2) (ruralDivisions_aux_P.pull a l) j)

private theorem flatDividingSubwalls_aux_encodePairs (one : ruralDivisions_aux_P W (fun _ ↦ .idx 1))
    {v w : ∀ i, Fin (n i) → ℕ}
    (a : ruralDivisions_aux_P W (fun i ↦ .vec (n i) fun j ↦ .pair (.idx (v i j)) (.idx (w i j)))) :
    ruralDivisions_aux_encoded W (fun i ↦ .vec (n i) fun j ↦ .pair (.idx (v i j)) (.idx (w i j))) := by
  apply ruralDivisions_aux_P.encodeVector one (ruralDivisions_aux_P.len a)
  intro T l j
  have h := ruralDivisions_aux_P.get (j := fun i : Σ i, Fin (n i) ↦ i.2) (ruralDivisions_aux_P.pull a l) j
  have e := ruralDivisions_aux_P.pull (π := Sigma.fst) one l
  exact ruralDivisions_aux_encoded.pair (ruralDivisions_aux_P.encodeIndex e (ruralDivisions_aux_P.fst h)) (ruralDivisions_aux_P.encodeIndex e (ruralDivisions_aux_P.snd h)) e

private theorem flatDividingSubwalls_aux_decodeTape {R : Value → Prop} (read : ruralDivisions_aux_parse R)
    {l : Ω → List ℕ} {x : Ω → Value} (one : ruralDivisions_aux_P W (fun _ ↦ .idx 1))
    (shape : ∀ i, R (x i)) (layout : ∀ i, GraphRAM.Layout (x i) (l i))
    (a : ruralDivisions_aux_P W (fun i ↦ ruralDivisions_aux_tape (l i))) : ruralDivisions_aux_P W x := by
  exact (read (r := fun _ ↦ []) one shape layout (by simpa using a)).1

private theorem flatDividingSubwalls_aux_output {x : Ω → Value} (one : ruralDivisions_aux_P W (fun _ ↦ .idx 1))
    (shape : ∀ i, flatDividingSubwalls_aux_shape (x i)) (enc : ruralDivisions_aux_encoded W x) : ruralDivisions_aux_P W x := by
  choose b w eq yes no using shape
  obtain ⟨l,layout,data⟩ := enc
  have cut (i) : ∃ a, GraphRAM.Layout (w i) a ∧ l i = 3 :: (b i).toNat :: a := by
    have h := layout i
    rw [eq i] at h
    generalize l i = z at h ⊢
    cases h with | pair left right => cases left; exact ⟨_,right,rfl⟩
  choose a ha he using cut
  have tag := ruralDivisions_aux_P.readFirst one (l := fun i ↦ (b i).toNat :: a i)
    (n := fun _ ↦ 3) (ruralDivisions_aux_P.congr data fun i ↦ congrArg ruralDivisions_aux_tape (he i))
  obtain ⟨test,rest⟩ := ruralDivisions_aux_P.readFirst one (n := fun i ↦ (b i).toNat) (l := a) tag.2
  have flag : ruralDivisions_aux_P W (fun i ↦ .bit (decide (b i = true))) := by
    apply ruralDivisions_aux_P.congr (ruralDivisions_aux_P.eqIdx test one)
    intro i
    cases b i <;> rfl
  have list : ruralDivisions_aux_parse flatDividingSubwalls_aux_indexList := ruralDivisions_aux_parse.vec ruralDivisions_aux_parse.index
  have coords : ruralDivisions_aux_parse flatDividingSubwalls_aux_coordinateList := ruralDivisions_aux_parse.vec (ruralDivisions_aux_parse.pair ruralDivisions_aux_parse.index ruralDivisions_aux_parse.index)
  have walls : ruralDivisions_aux_parse flatDividingSubwalls_aux_wallList := ruralDivisions_aux_parse.vec (ruralDivisions_aux_parse.pair list coords)
  have tail : ruralDivisions_aux_P W w := by
    apply ruralDivisions_aux_P.branch (P := fun i ↦ b i = true) flag
    · intro T k
      exact flatDividingSubwalls_aux_decodeTape (W := T) (x := fun i ↦ w i.1) (l := fun i ↦ a i.1) (ruralDivisions_aux_parse.vec list) (ruralDivisions_aux_P.pull (π := Subtype.val) one k) (fun i ↦ yes _ i.2)
        (fun i ↦ ha i.1) (ruralDivisions_aux_P.pull (π := Subtype.val) rest k)
    intro T k
    exact flatDividingSubwalls_aux_decodeTape (W := T) (x := fun i ↦ w i.1) (l := fun i ↦ a i.1) (ruralDivisions_aux_parse.pair list walls) (ruralDivisions_aux_P.pull (π := Subtype.val) one k) (fun i ↦ no _ (Bool.eq_false_iff.mpr i.2))
      (fun i ↦ ha i.1) (ruralDivisions_aux_P.pull (π := Subtype.val) rest k)
  exact ruralDivisions_aux_P.congr (ruralDivisions_aux_P.pair flag tail) fun i ↦ by simp [eq i]

end

private theorem flatDividingSubwalls_aux_fromRAM {out : flatDividingSubwalls_aux_inp r → Value}
    {code : List GraphRAM.Instruction} {c b : ℕ}
    (ram : ∀ i : flatDividingSubwalls_aux_inp r, GraphRAM.Exec code
      (c * (i.u+1) * (i.m+i.u+1)) ((i.u+i.m+2)^b) (flatDividingSubwalls_aux_src i) (out i))
    (shape : ∀ i, flatDividingSubwalls_aux_shape (out i)) : flatDividingSubwalls_aux_graphRun r out := by
  have words : Time (flatDividingSubwalls_aux_N (r := r)) (fun i ↦ (flatDividingSubwalls_aux_src i).words) :=
    flatDividingSubwalls_aux_inputWords.mono fun i ↦ by simp only [flatDividingSubwalls_aux_x,start,Value.words]; omega
  suffices compile : ∀ W : ruralDivisions_aux_env (flatDividingSubwalls_aux_inp r), ruralDivisions_aux_P W (fun _ ↦ .idx 1) →
      ruralDivisions_aux_P W flatDividingSubwalls_aux_src → ruralDivisions_aux_P W out by
    obtain ⟨q,d,e,run⟩ := ruralDivisions_aux_launchRAM (u := fun i ↦ i.u) (m := fun i ↦ i.m) words ram compile
    exact ⟨q,code,c,d,e,run⟩
  intro W one data
  choose v eq using fun i : flatDividingSubwalls_aux_inp r ↦ flatDividingSubwalls_aux_coordinates i.H
  have enc : ruralDivisions_aux_encoded W flatDividingSubwalls_aux_src := by
    unfold flatDividingSubwalls_aux_src graphCode at data ⊢
    simp only [eq] at data ⊢
    refine ruralDivisions_aux_encoded.pair (ruralDivisions_aux_encoded.pair (ruralDivisions_aux_P.encodeIndex one (ruralDivisions_aux_P.fst (ruralDivisions_aux_P.fst data))) (flatDividingSubwalls_aux_encodePairs one (ruralDivisions_aux_P.snd (ruralDivisions_aux_P.fst data))) one)
      (ruralDivisions_aux_encoded.pair ?_ (flatDividingSubwalls_aux_encodePairs one (ruralDivisions_aux_P.snd (ruralDivisions_aux_P.snd data))) one) one
    unfold setCode at data ⊢
    exact flatDividingSubwalls_aux_encodeIndices one (ruralDivisions_aux_P.fst (ruralDivisions_aux_P.snd data))
  unfold flatDividingSubwalls_aux_src graphCode at data
  have u := (ruralDivisions_aux_P.fst (ruralDivisions_aux_P.fst data))
  have m := ruralDivisions_aux_P.len (ruralDivisions_aux_P.snd (ruralDivisions_aux_P.fst data))
  have clock := ruralDivisions_aux_P.mul (ruralDivisions_aux_P.mul (ruralDivisions_aux_P.nat one c) (ruralDivisions_aux_P.add u one))
    (ruralDivisions_aux_P.add (ruralDivisions_aux_P.add m u) one)
  have space := ruralDivisions_aux_P.power one (ruralDivisions_aux_P.add (ruralDivisions_aux_P.add u m) (ruralDivisions_aux_P.nat one 2)) b
  exact flatDividingSubwalls_aux_output one shape (ruralDivisions_aux_P.simulate one clock space (fun _ ↦ ruralDivisions_aux_encoded.spec enc) code ram)

/-!
A fixed number of operations can inspect the three input arrays at
computed indices, and can also return an entire array. Unroll the
operations into comparisons of index expressions. Rational values
depend only on the comparison branch, since their sole input is one.
-/
inductive flatDividingSubwalls_aux_port where
  | edges | steps | vertices

def flatDividingSubwalls_aux_coords (i : flatDividingSubwalls_aux_inp r) := (flatDividingSubwalls_aux_coordinates i.H).choose

def flatDividingSubwalls_aux_stepList (i : flatDividingSubwalls_aux_inp r) := i.H.steps.toFinset.sort (· ≤ ·)

def flatDividingSubwalls_aux_port.len (i : flatDividingSubwalls_aux_inp r) : flatDividingSubwalls_aux_port → ℕ
  | .edges => i.m
  | .steps => (flatDividingSubwalls_aux_stepList i).length
  | .vertices => i.u

def flatDividingSubwalls_aux_port.row (i : flatDividingSubwalls_aux_inp r) (t : flatDividingSubwalls_aux_port) (j : ℕ) : ℕ × ℕ :=
  match t with
  | .edges => if h : j < i.m then ((i.G.tail ⟨j,h⟩).val,(i.G.head ⟨j,h⟩).val) else (0,0)
  | .steps => if h : j < (flatDividingSubwalls_aux_stepList i).length then ((flatDividingSubwalls_aux_stepList i).get ⟨j,h⟩ |>.val,0)
    else (0,0)
  | .vertices => if h : j < i.u then flatDividingSubwalls_aux_coords i ⟨j,h⟩ else (0,0)

private def flatDividingSubwalls_aux_port.cell (t : flatDividingSubwalls_aux_port) (x : ℕ × ℕ) : Value :=
  match t with
  | .steps => .idx x.1
  | _ => .pair (.idx x.1) (.idx x.2)

private def flatDividingSubwalls_aux_port.val (i : flatDividingSubwalls_aux_inp r) (t : flatDividingSubwalls_aux_port) :=
  Value.vec (t.len i) fun j ↦ t.cell (t.row i j.val)

private inductive flatDividingSubwalls_aux_expr where
  | num (a : ℕ)
  | len (t : flatDividingSubwalls_aux_port)
  | read (t : flatDividingSubwalls_aux_port) (b : Bool) (j : flatDividingSubwalls_aux_expr)
  | add (x y : flatDividingSubwalls_aux_expr)
  | sub (x y : flatDividingSubwalls_aux_expr)
  | mul (x y : flatDividingSubwalls_aux_expr)

private def flatDividingSubwalls_aux_expr.atInput (i : flatDividingSubwalls_aux_inp r) : flatDividingSubwalls_aux_expr → ℕ
  | .num a => a
  | .len t => t.len i
  | .read t b j => if b then (t.row i (j.atInput i)).2 else (t.row i (j.atInput i)).1
  | .add a b => a.atInput i + b.atInput i
  | .sub a b => a.atInput i - b.atInput i
  | .mul a b => a.atInput i * b.atInput i

inductive flatDividingSubwalls_aux_symbol where
  | bit (b : Bool)
  | idx (v : flatDividingSubwalls_aux_expr)
  | rat (q : ℚ)
  | pair (x y : flatDividingSubwalls_aux_symbol)
  | vec (n : ℕ) (f : Fin n → flatDividingSubwalls_aux_symbol)
  | array (t : flatDividingSubwalls_aux_port)

def flatDividingSubwalls_aux_symbol.val (i : flatDividingSubwalls_aux_inp r) : flatDividingSubwalls_aux_symbol → Value
  | .bit b => .bit b
  | .idx v => .idx (v.atInput i)
  | .rat q => .rat q
  | .pair x y => .pair (x.val i) (y.val i)
  | .vec n f => .vec n (fun j ↦ (f j).val i)
  | .array t => t.val i

def flatDividingSubwalls_aux_initial : flatDividingSubwalls_aux_symbol :=
  .pair (.pair (.idx (.num 1)) (.rat 1))
    (.pair (.pair (.idx (.len .vertices)) (.array .edges))
      (.pair (.array .steps) (.array .vertices)))

theorem flatDividingSubwalls_aux_initialVal (i : flatDividingSubwalls_aux_inp r) : flatDividingSubwalls_aux_initial.val i = flatDividingSubwalls_aux_x i := by
  have edges : flatDividingSubwalls_aux_port.val i .edges =
      Value.vec i.m fun e ↦ .pair (.idx (i.G.tail e).val) (.idx (i.G.head e).val) := by
    unfold flatDividingSubwalls_aux_port.val
    simp only [flatDividingSubwalls_aux_port.len,flatDividingSubwalls_aux_port.cell,flatDividingSubwalls_aux_port.row,Fin.isLt,↓reduceDIte]
  have steps : flatDividingSubwalls_aux_port.val i .steps = setCode i.H.steps := by
    let l := flatDividingSubwalls_aux_stepList i
    change Value.vec l.length _ = Value.vec l.length (fun j ↦ .idx (l.get j).val)
    congr 1
    funext j
    simp [flatDividingSubwalls_aux_port.cell,flatDividingSubwalls_aux_port.row,show j.val < (flatDividingSubwalls_aux_stepList i).length from j.isLt,l]
    rfl
  have vertices : flatDividingSubwalls_aux_port.val i .vertices = Value.vec i.u
      (fun v ↦ .pair (.idx (flatDividingSubwalls_aux_coords i v).1) (.idx (flatDividingSubwalls_aux_coords i v).2)) := by
    unfold flatDividingSubwalls_aux_port.val
    simp only [flatDividingSubwalls_aux_port.len,flatDividingSubwalls_aux_port.cell,flatDividingSubwalls_aux_port.row,Fin.isLt,↓reduceDIte]
  simp only [flatDividingSubwalls_aux_initial,flatDividingSubwalls_aux_symbol.val,flatDividingSubwalls_aux_expr.atInput,flatDividingSubwalls_aux_port.len,edges,steps,vertices,flatDividingSubwalls_aux_x,
    start,flatDividingSubwalls_aux_src,graphCode,(flatDividingSubwalls_aux_coordinates i.H).choose_spec,flatDividingSubwalls_aux_coords]

private inductive flatDividingSubwalls_aux_tree (α : Type) where
  | leaf (v : α)
  | branch (a b : flatDividingSubwalls_aux_expr) (l r : flatDividingSubwalls_aux_tree α)

section

variable {α β : Type} (i : flatDividingSubwalls_aux_inp r)

def flatDividingSubwalls_aux_tree.eval : flatDividingSubwalls_aux_tree α → α
  | .leaf v => v
  | .branch x y l r => if x.atInput i < y.atInput i then l.eval else r.eval

private def flatDividingSubwalls_aux_tree.bind (t : flatDividingSubwalls_aux_tree α) (k : α → flatDividingSubwalls_aux_tree β) : flatDividingSubwalls_aux_tree β :=
  match t with
  | .leaf v => k v
  | .branch x y l r => .branch x y (l.bind k) (r.bind k)

private theorem flatDividingSubwalls_aux_tree.bind_eval (t : flatDividingSubwalls_aux_tree α) (k : α → flatDividingSubwalls_aux_tree β) :
    (t.bind k).eval i = (k (t.eval i)).eval i := by
  induction t with
  | leaf => rfl
  | branch x y l r a b => simp only [bind,eval,a,b]; split <;> rfl

-- Resolve an index known to be below a fixed bound.
private def flatDividingSubwalls_aux_tree.select (e : flatDividingSubwalls_aux_expr) (z : α) :
    (n : ℕ) → (Fin n → flatDividingSubwalls_aux_tree α) → flatDividingSubwalls_aux_tree α
  | 0,_ => .leaf z
  | n+1,f => .branch e (.num n) (select e z n fun j ↦ f j.castSucc) (f (Fin.last n))

private theorem flatDividingSubwalls_aux_tree.select_eval (e : flatDividingSubwalls_aux_expr) (z : α) {n : ℕ}
    (f : Fin n → flatDividingSubwalls_aux_tree α) (h : e.atInput i < n) :
    (flatDividingSubwalls_aux_tree.select e z n f).eval i = (f ⟨_,h⟩).eval i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [select,eval,flatDividingSubwalls_aux_expr.atInput]
    split
    · rename_i lt
      exact ih _ lt
    rw [show (⟨_,h⟩ : Fin (n+1)) = Fin.last n by ext; simp; omega]

private def flatDividingSubwalls_aux_tree.tuple : (n : ℕ) → (Fin n → flatDividingSubwalls_aux_tree α) → flatDividingSubwalls_aux_tree (Fin n → α)
  | 0,_ => .leaf Fin.elim0
  | n+1,f => (f 0).bind fun a ↦ (tuple n (fun j ↦ f j.succ)).bind
      fun b ↦ .leaf (Fin.cons a b)

private theorem flatDividingSubwalls_aux_tree.tuple_eval (n : ℕ) (f : Fin n → flatDividingSubwalls_aux_tree α) :
    (flatDividingSubwalls_aux_tree.tuple n f).eval i = fun j ↦ (f j).eval i := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [tuple,bind_eval,bind_eval,ih,eval]
    funext j
    cases j using Fin.cases <;> simp

end

private def flatDividingSubwalls_aux_symbol.atPort (t : flatDividingSubwalls_aux_port) (j : flatDividingSubwalls_aux_expr) : flatDividingSubwalls_aux_symbol :=
  match t with
  | .steps => .idx (.read t false j)
  | _ => .pair (.idx (.read t false j)) (.idx (.read t true j))

private def flatDividingSubwalls_aux_symbol.length : flatDividingSubwalls_aux_symbol → flatDividingSubwalls_aux_expr
  | .array t => .len t
  | .vec n _ => .num n
  | _ => .num 0

private def flatDividingSubwalls_aux_symbol.index : flatDividingSubwalls_aux_symbol → flatDividingSubwalls_aux_expr
  | .idx e => e
  | _ => .num 0

private def flatDividingSubwalls_aux_symbol.flag : flatDividingSubwalls_aux_symbol → Bool
  | .bit b => b
  | _ => false

private def flatDividingSubwalls_aux_symbol.get (j : flatDividingSubwalls_aux_expr) : flatDividingSubwalls_aux_symbol → flatDividingSubwalls_aux_tree flatDividingSubwalls_aux_symbol
  | .array t => .leaf (atPort t j)
  | .vec n f => .select j (.bit false) n (fun i ↦ .leaf (f i))
  | _ => .leaf (.bit false)

private def flatDividingSubwalls_aux_symbol.prim : Prim → flatDividingSubwalls_aux_symbol → flatDividingSubwalls_aux_tree flatDividingSubwalls_aux_symbol
  | .fst, .pair x _ => .leaf x
  | .snd, .pair _ y => .leaf y
  | .len, x => .leaf (.idx x.length)
  | .get, .pair x (.idx j) => x.get j
  | .not, .bit b => .leaf (.bit (!b))
  | .and, .pair (.bit a) (.bit b) => .leaf (.bit (a && b))
  | .or, .pair (.bit a) (.bit b) => .leaf (.bit (a || b))
  | .add, .pair (.idx x) (.idx y) => .leaf (.idx (.add x y))
  | .sub, .pair (.idx x) (.idx y) => .leaf (.idx (.sub x y))
  | .mul, .pair (.idx x) (.idx y) => .leaf (.idx (.mul x y))
  | .lt, .pair (.idx x) (.idx y) => .branch x y (.leaf (.bit true)) (.leaf (.bit false))
  | .eq, .pair (.idx x) (.idx y) => .branch x y (.leaf (.bit false))
      (.branch y x (.leaf (.bit false)) (.leaf (.bit true)))
  | .addQ, .pair (.rat x) (.rat y) => .leaf (.rat (x + y))
  | .subQ, .pair (.rat x) (.rat y) => .leaf (.rat (x - y))
  | .mulQ, .pair (.rat x) (.rat y) => .leaf (.rat (x * y))
  | .divQ, .pair (.rat x) (.rat y) => .leaf (.rat (x / y))
  | .leQ, .pair (.rat x) (.rat y) => .leaf (.bit (decide (x ≤ y)))
  | _,_ => .leaf (.bit false)

private def flatDividingSubwalls_aux_symbol.div : flatDividingSubwalls_aux_symbol → flatDividingSubwalls_aux_symbol
  | .pair (.rat x) (.rat y) => .pair (.rat ↑(x.num / y.num)) (.rat ↑(x.num % y.num))
  | _ => .bit false

section

open Interface (Operations)

variable {i : flatDividingSubwalls_aux_inp r} {x : flatDividingSubwalls_aux_symbol} {y : Value}

private theorem flatDividingSubwalls_aux_symbol.idx_val {n : ℕ} (h : x.val i = .idx n) : x.index.atInput i = n := by
  cases x <;> simp_all [val,index,flatDividingSubwalls_aux_port.val]

private theorem flatDividingSubwalls_aux_symbol.bit_val {b : Bool} (h : x.val i = .bit b) : x.flag = b := by
  cases x <;> simp_all [val,flag,flatDividingSubwalls_aux_port.val]

private theorem flatDividingSubwalls_aux_symbol.get_val {e : flatDividingSubwalls_aux_expr}
    (h : Prim.get.eval (.pair (x.val i) (.idx (e.atInput i))) = some y) :
    ((x.get e).eval i).val i = y := by
  cases x <;> simp only [val,flatDividingSubwalls_aux_port.val,Prim.eval,reduceCtorEq] at h
  · rename_i n f
    split at h
    · rename_i lt
      rw [get,flatDividingSubwalls_aux_tree.select_eval _ _ _ _ lt]
      exact Option.some.inj h
    contradiction
  rename_i t
  split at h
  · rw [← Option.some.inj h]
    cases t <;> rfl
  contradiction

set_option maxHeartbeats 800000 in
private theorem flatDividingSubwalls_aux_symbol.prim_val {p : Prim} (h : p.eval (x.val i) = some y) :
    ((x.prim p).eval i).val i = y := by
  cases p with
  | get =>
    cases x <;> simp only [val,flatDividingSubwalls_aux_port.val,Prim.eval,reduceCtorEq] at h
    rename_i x z
    cases z with
    | idx e => exact get_val (x := x) (e := e) (i := i) h
    | _ => cases x <;> simp [val,flatDividingSubwalls_aux_port.val] at h
  | len =>
    cases x <;> simp only [val,flatDividingSubwalls_aux_port.val,Prim.eval,reduceCtorEq] at h <;> exact Option.some.inj h
  | fst | snd | not =>
    cases x <;> simp only [val,flatDividingSubwalls_aux_port.val,Prim.eval,reduceCtorEq] at h
    exact Option.some.inj h
  | _ =>
    cases x <;> simp only [val,flatDividingSubwalls_aux_port.val,Prim.eval,reduceCtorEq] at h
    rename_i a b
    cases a <;> cases b <;>
      simp only [val,flatDividingSubwalls_aux_port.val,reduceCtorEq] at h
    try split at h
    all_goals
      first | contradiction | exact Option.some.inj h |
        (rw [← Option.some.inj h]; simp only [prim,flatDividingSubwalls_aux_tree.eval]; split_ifs <;>
          simp [val] <;> omega)

private theorem flatDividingSubwalls_aux_symbol.div_val {a : Cost} (h : IExec .divide (x.val i) a y) :
    x.div.val i = y := by
  cases h with
  | divide _ ha hb =>
    cases x <;> simp only [val,flatDividingSubwalls_aux_port.val,Value.integerPair,Value.pair.injEq,reduceCtorEq] at ha
    rename_i a b
    cases a <;> cases b <;>
      simp only [val,flatDividingSubwalls_aux_port.val,Value.rat.injEq,reduceCtorEq,false_and,and_false] at ha
    simp [div,val,ha.1,ha.2,hb,Value.integerPair]

private theorem flatDividingSubwalls_aux_positive {p : Program} {v : Value} {n : ℕ} (h : Operations p v n y) :
    0 < n := by
  change OperationCount none p v n y at h
  generalize eq : (none : Option (Value → Cost → Value → Prop)) = mode at h
  induction h with
  | prim | divide | pair => omega
  | instruction | ask | control => cases eq
  | comp _ _ ih _ | branch _ _ ih _ | tab _ _ ih _ =>
    have := ih eq
    omega
  | loop _ _ _ ih _ _ | step _ _ _ ih _ _ =>
    have := ih eq
    omega
  | stop _ ih => exact ih eq

end

section

open Interface (Operations)

private abbrev flatDividingSubwalls_aux_proc := flatDividingSubwalls_aux_symbol → flatDividingSubwalls_aux_tree flatDividingSubwalls_aux_symbol

private def iterationTime (x : flatDividingSubwalls_aux_symbol) (body : flatDividingSubwalls_aux_proc) :
    ℕ → flatDividingSubwalls_aux_symbol → flatDividingSubwalls_aux_tree flatDividingSubwalls_aux_symbol
  | 0,z => .leaf z
  | n+1,z => (iterationTime x body n z).bind fun a ↦
      body (.pair x (.pair (.idx (.num n)) a))

private def flatDividingSubwalls_aux_while (test body : flatDividingSubwalls_aux_proc) : ℕ → flatDividingSubwalls_aux_proc
  | 0,x => .leaf x
  | n+1,x => (test x).bind fun b ↦ if b.flag then
      (body x).bind (flatDividingSubwalls_aux_while test body n) else .leaf x

def flatDividingSubwalls_aux_unroll (k : ℕ) : Program → flatDividingSubwalls_aux_proc
  | .code (.rational (.prim p)),x => x.prim p
  | .code .divide,x => .leaf x.div
  | .code _,x => .leaf x
  | .pair p q,x => (flatDividingSubwalls_aux_unroll k p x).bind fun a ↦
      (flatDividingSubwalls_aux_unroll k q x).bind fun b ↦ .leaf (.pair a b)
  | .comp p q,x => (flatDividingSubwalls_aux_unroll k p x).bind (flatDividingSubwalls_aux_unroll k q)
  | .branch p q w,x => (flatDividingSubwalls_aux_unroll k p x).bind fun b ↦
      if b.flag then flatDividingSubwalls_aux_unroll k q x else flatDividingSubwalls_aux_unroll k w x
  | .tab p q,x => (flatDividingSubwalls_aux_unroll k p x).bind fun a ↦
      .select a.index x (k+1) fun n ↦
        (flatDividingSubwalls_aux_tree.tuple n.val (fun j ↦ flatDividingSubwalls_aux_unroll k q (.pair x (.idx (.num j.val))))).bind
          fun f ↦ .leaf (.vec n.val f)
  | .loop p q w,x => (flatDividingSubwalls_aux_unroll k p x).bind fun a ↦
      .select a.index x (k+1) fun n ↦
        (flatDividingSubwalls_aux_unroll k q x).bind (iterationTime x (flatDividingSubwalls_aux_unroll k w) n.val)
  | .whileLoop p q,x => flatDividingSubwalls_aux_while (flatDividingSubwalls_aux_unroll k p) (flatDividingSubwalls_aux_unroll k q) k x

private def flatDividingSubwalls_aux_sound (i : flatDividingSubwalls_aux_inp r) (k : ℕ) (p : Program) :=
  ∀ (x : flatDividingSubwalls_aux_symbol) {n : ℕ} {y : Value}, Operations p (x.val i) n y → n ≤ k →
    ((flatDividingSubwalls_aux_unroll k p x).eval i).val i = y

variable {i : flatDividingSubwalls_aux_inp r} {k : ℕ} {p q : Program}

private theorem flatDividingSubwalls_aux_loopSound (hyp : flatDividingSubwalls_aux_sound i k p)
    (x z : flatDividingSubwalls_aux_symbol) {n : ℕ} {y : ℕ → Value} {c : Fin n → ℕ}
    (start : z.val i = y 0) (steps : ∀ j : Fin n,
      Operations p (.pair (x.val i) (.pair (.idx j.val) (y j.val))) (c j) (y (j.val+1)))
    (small : ∑ j, c j ≤ k) :
    ((iterationTime x (flatDividingSubwalls_aux_unroll k p) n z).eval i).val i = y n := by
  suffices go : ∀ m ≤ n, ((iterationTime x (flatDividingSubwalls_aux_unroll k p) m z).eval i).val i = y m from go n le_rfl
  intro m
  induction m with
  | zero => exact fun _ ↦ start
  | succ m ih =>
    intro le
    rw [iterationTime,flatDividingSubwalls_aux_tree.bind_eval]
    let j : Fin n := ⟨m,le⟩
    apply hyp
    · simp only [flatDividingSubwalls_aux_symbol.val,flatDividingSubwalls_aux_expr.atInput,ih (by omega)]
      exact steps j
    exact (Finset.single_le_sum (f := c) (s := Finset.univ)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans small

private theorem flatDividingSubwalls_aux_whileSound (test : flatDividingSubwalls_aux_sound i k p) (body : flatDividingSubwalls_aux_sound i k q)
    (fuel : ℕ) (x : flatDividingSubwalls_aux_symbol) {n : ℕ} {y : Value}
    (run : Operations (.whileLoop p q) (x.val i) n y) (bound : n ≤ k) (enough : n ≤ fuel) :
    ((flatDividingSubwalls_aux_while (flatDividingSubwalls_aux_unroll k p) (flatDividingSubwalls_aux_unroll k q) fuel x).eval i).val i = y := by
  induction fuel generalizing n x with
  | zero => have := flatDividingSubwalls_aux_positive run; omega
  | succ m ih =>
    rw [flatDividingSubwalls_aux_while,flatDividingSubwalls_aux_tree.bind_eval]
    cases run with
    | stop h =>
      rw [flatDividingSubwalls_aux_symbol.bit_val (test _ h bound)]
      rfl
    | @step _ _ _ _ _ _ _ _ l h a rest =>
      rw [flatDividingSubwalls_aux_symbol.bit_val (test _ h (by omega)),ite_eq_left rfl,flatDividingSubwalls_aux_tree.bind_eval]
      apply ih (n := l) _ _ (by omega) (by have := flatDividingSubwalls_aux_positive h; omega)
      rwa [body _ a (by omega)]

theorem flatDividingSubwalls_aux_soundness (i : flatDividingSubwalls_aux_inp r) (k : ℕ) (p : Program) : flatDividingSubwalls_aux_sound i k p := by
  induction p with
  | code p =>
    intro x n y h _
    cases h with
    | prim h => exact flatDividingSubwalls_aux_symbol.prim_val h
    | divide h => exact flatDividingSubwalls_aux_symbol.div_val h
  | pair p q a b =>
    intro x n y h le
    cases h with
    | pair h g =>
      rw [flatDividingSubwalls_aux_unroll,flatDividingSubwalls_aux_tree.bind_eval,flatDividingSubwalls_aux_tree.bind_eval,flatDividingSubwalls_aux_tree.eval,flatDividingSubwalls_aux_symbol.val,
        a x h (by omega),b x g (by omega)]
  | comp p q a b =>
    intro x n y h le
    cases h with
    | @comp _ _ _ _ _ _ _ l h g =>
      rw [flatDividingSubwalls_aux_unroll,flatDividingSubwalls_aux_tree.bind_eval]
      apply b (n := l) _ _ (by omega)
      rwa [a x h (by omega)]
  | branch p q w a b c =>
    intro x n y h le
    cases h with
    | @branch _ _ _ _ _ _ _ _ d h g =>
      rw [flatDividingSubwalls_aux_unroll,flatDividingSubwalls_aux_tree.bind_eval,flatDividingSubwalls_aux_symbol.bit_val (a x h (by omega))]
      cases d
      · exact c x g (by omega)
      exact b x g (by omega)
  | tab p q a b =>
    intro x n y h le
    cases h with
    | @tab _ _ _ _ m _ cost z h f =>
      have size : m ≤ ∑ j, cost j := by
        simpa using Finset.sum_le_sum (s := Finset.univ)
          (f := fun _ ↦ 1) (g := cost) fun j _ ↦ flatDividingSubwalls_aux_positive (f j)
      have eq := flatDividingSubwalls_aux_symbol.idx_val (a x h (by omega))
      rw [flatDividingSubwalls_aux_unroll,flatDividingSubwalls_aux_tree.bind_eval,flatDividingSubwalls_aux_tree.select_eval _ _ _ _ (by omega)]
      simp only [flatDividingSubwalls_aux_tree.bind_eval,flatDividingSubwalls_aux_tree.tuple_eval,flatDividingSubwalls_aux_tree.eval,flatDividingSubwalls_aux_symbol.val]
      subst m
      apply congrArg (Value.vec _)
      funext j
      exact b (.pair x (.idx (.num j.val))) (f j) ((Finset.single_le_sum (f := cost) (s := Finset.univ)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans (by omega))
  | loop p q w a b c =>
    intro x n y h le
    cases h with
    | @loop _ _ _ _ _ m _ _ z cost h g f =>
      have size : m ≤ ∑ j, cost j := by
        simpa using Finset.sum_le_sum (s := Finset.univ)
          (f := fun _ ↦ 1) (g := cost) fun j _ ↦ flatDividingSubwalls_aux_positive (f j)
      have eq := flatDividingSubwalls_aux_symbol.idx_val (a x h (by omega))
      rw [flatDividingSubwalls_aux_unroll,flatDividingSubwalls_aux_tree.bind_eval,flatDividingSubwalls_aux_tree.select_eval _ _ _ _ (by omega)]
      simp only [eq,flatDividingSubwalls_aux_tree.bind_eval]
      exact flatDividingSubwalls_aux_loopSound c x _ (b x g (by omega)) f (by omega)
  | whileLoop p q a b =>
    intro x n y h le
    exact flatDividingSubwalls_aux_whileSound a b k x h le le

end

abbrev flatDividingSubwalls_aux_blockCode := ruralDivisions_aux_fragment

abbrev flatDividingSubwalls_aux_seq := ruralDivisions_aux_fragment.seq

abbrev flatDividingSubwalls_aux_op := ruralDivisions_aux_fragment.atom

abbrev flatDividingSubwalls_aux_runs := ruralDivisions_aux_runs

abbrev flatDividingSubwalls_aux_skip := ruralDivisions_aux_fragment.unlessLT

abbrev flatDividingSubwalls_aux_repeatLT := ruralDivisions_aux_fragment.againLT

abbrev flatDividingSubwalls_aux_mem := ℕ → ℕ

def flatDividingSubwalls_aux_bound (n : ℕ) (m : flatDividingSubwalls_aux_mem) := ∀ j, m j ≤ n

-- Every fixed straight-line computation on indices has a common polynomial
-- bound on its intermediate words, relative to the incoming memory bound.
def flatDividingSubwalls_aux_fast (f : flatDividingSubwalls_aux_mem → flatDividingSubwalls_aux_mem) :=
  ∃ (a : flatDividingSubwalls_aux_blockCode) (t d : ℕ), ∀ {n B : ℕ} {m}, 2 ≤ n → flatDividingSubwalls_aux_bound n m →
    n^d ≤ B → flatDividingSubwalls_aux_runs a B m t (f m) ∧ flatDividingSubwalls_aux_bound (n^d) (f m)

section

open GraphRAM

variable {f g : flatDividingSubwalls_aux_mem → flatDividingSubwalls_aux_mem} {n B : ℕ} {m : flatDividingSubwalls_aux_mem}

theorem flatDividingSubwalls_aux_bound.up (h : flatDividingSubwalls_aux_bound n m) (le : n ≤ B) :
    flatDividingSubwalls_aux_bound B m := fun j ↦ (h j).trans le

theorem flatDividingSubwalls_aux_fast.idle : flatDividingSubwalls_aux_fast id :=
  ⟨ruralDivisions_aux_fragment.empty,0,1,fun _ h _ ↦ ⟨ruralDivisions_aux_runs.empty,by simpa⟩⟩

theorem flatDividingSubwalls_aux_fast.comp (a : flatDividingSubwalls_aux_fast f) (b : flatDividingSubwalls_aux_fast g) :
    flatDividingSubwalls_aux_fast (fun m ↦ g (f m)) := by
  obtain ⟨A,t,d,ha⟩ := a
  obtain ⟨C,s,e,hb⟩ := b
  refine ⟨flatDividingSubwalls_aux_seq A C,t+s,(d+1)*(e+1),?_⟩
  intro n B m pos bound room
  rw [pow_mul] at room ⊢
  have h : n ≤ n^(d+1) := Nat.le_self_pow (by omega) _
  have l : n^(d+1) ≤ (n^(d+1))^(e+1) := Nat.le_self_pow (by omega) _
  have p := Nat.pow_le_pow_right (show 0 < n by omega) (Nat.le_succ d)
  have q := Nat.pow_le_pow_right (show 0 < n^(d+1) by omega) (Nat.le_succ e)
  obtain ⟨r,b₁⟩ := ha pos bound (p.trans (l.trans room))
  obtain ⟨s,b₂⟩ := hb (pos.trans h) (b₁.up p) (q.trans room)
  exact ⟨ruralDivisions_aux_runs.seq r s,b₂.up q⟩

private theorem flatDividingSubwalls_aux_fast.basic (op : Instruction) (h : ∀ m j, step j m op = (j+1,f m))
    (size : ∀ n, 2 ≤ n → ∀ m, flatDividingSubwalls_aux_bound n m → flatDividingSubwalls_aux_bound (n^2) (f m)) :
    flatDividingSubwalls_aux_fast f := by
  refine ⟨flatDividingSubwalls_aux_op op,1,2,?_⟩
  intro n B m pos bound room
  have b := size n pos m bound
  exact ⟨ruralDivisions_aux_runs.atom (h m) (b.up room),b⟩

private theorem flatDividingSubwalls_aux_fast.write (op : Instruction) (j v : flatDividingSubwalls_aux_mem → ℕ)
    (h : ∀ m k, step k m op = (k+1,update m (j m) (v m)))
    (size : ∀ n, 2 ≤ n → ∀ m, flatDividingSubwalls_aux_bound n m → v m ≤ n^2) :
    flatDividingSubwalls_aux_fast (fun m ↦ update m (j m) (v m)) := by
  apply flatDividingSubwalls_aux_fast.basic op h
  exact fun n hn m b ↦ ruralDivisions_aux_boundedWrite (b.up (Nat.le_self_pow (by decide) _)) (size n hn m b)

theorem flatDividingSubwalls_aux_fast.plus (a b c : ℕ) :
    flatDividingSubwalls_aux_fast (fun m ↦ update m a (m b + m c)) := by
  apply flatDividingSubwalls_aux_fast.write (.add a b c) (fun _ ↦ a) (fun m ↦ m b + m c) (by intros; rfl)
  intro n h m bnd
  nlinarith [bnd b,bnd c]

theorem flatDividingSubwalls_aux_fast.minus (a b c : ℕ) :
    flatDividingSubwalls_aux_fast (fun m ↦ update m a (m b - m c)) :=
  flatDividingSubwalls_aux_fast.write (.sub a b c) (fun _ ↦ a) (fun m ↦ m b - m c) (by intros; rfl)
    (fun _ _ _ h ↦ (Nat.sub_le ..).trans ((h b).trans (Nat.le_self_pow (by decide) _)))

theorem flatDividingSubwalls_aux_fast.times (a b c : ℕ) :
    flatDividingSubwalls_aux_fast (fun m ↦ update m a (m b * m c)) :=
  flatDividingSubwalls_aux_fast.write (.mul a b c) (fun _ ↦ a) (fun m ↦ m b * m c) (by intros; rfl)
    (fun _ _ _ h ↦ (Nat.mul_le_mul (h b) (h c)).trans (sq _).symm.le)

theorem flatDividingSubwalls_aux_fast.load (a b : ℕ) :
    flatDividingSubwalls_aux_fast (fun m ↦ update m a (m (m b))) :=
  flatDividingSubwalls_aux_fast.write (.load a b) (fun _ ↦ a) (fun m ↦ m (m b)) (by intros; rfl)
    (fun _ _ m h ↦ (h (m b)).trans (Nat.le_self_pow (by decide) _))

theorem flatDividingSubwalls_aux_fast.store (a b : ℕ) :
    flatDividingSubwalls_aux_fast (fun m ↦ update m (m a) (m b)) :=
  flatDividingSubwalls_aux_fast.write (.store a b) (fun m ↦ m a) (fun m ↦ m b) (by intros; rfl)
    (fun _ _ _ h ↦ (h b).trans (Nat.le_self_pow (by decide) _))

theorem flatDividingSubwalls_aux_fast.unless (x y : ℕ) (a : flatDividingSubwalls_aux_fast f) :
    flatDividingSubwalls_aux_fast (fun m ↦ if m x < m y then m else f m) := by
  obtain ⟨A,t,d,ha⟩ := a
  refine ⟨flatDividingSubwalls_aux_skip x y A,t+1,d+1,?_⟩
  intro n B m pos bound room
  have p := Nat.pow_le_pow_right (show 0 < n by omega) (Nat.le_succ d)
  have b := bound.up (Nat.le_self_pow (by omega : d+1 ≠ 0) n)
  dsimp only
  split
  · rename_i h
    exact ⟨ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.skip (b.up room) h) (by omega),b⟩
  rename_i h
  obtain ⟨r,v⟩ := ha pos bound (p.trans room)
  exact ⟨ruralDivisions_aux_runs.enter (b.up room) (le_of_not_gt h) r,v.up p⟩

theorem flatDividingSubwalls_aux_fast.literal (x a : ℕ) (hx : x ≠ 2) :
    flatDividingSubwalls_aux_fast (fun m ↦ update m x (a * m 2)) := by
  induction a with
  | zero => simpa using flatDividingSubwalls_aux_fast.minus x 2 2
  | succ a ih =>
    simpa [Ne.symm hx,Nat.succ_mul] using ih.comp (flatDividingSubwalls_aux_fast.plus x x 2)

end

private def flatDividingSubwalls_aux_port.words (t : flatDividingSubwalls_aux_port) (x : ℕ × ℕ) :=
  match t with
  | .steps => [2,x.1]
  | _ => [3,2,x.1,2,x.2]

private def flatDividingSubwalls_aux_port.rows (i : flatDividingSubwalls_aux_inp r) (t : flatDividingSubwalls_aux_port) (j : Fin (t.len i)) :=
  t.words (t.row i j.val)

def flatDividingSubwalls_aux_port.data (i : flatDividingSubwalls_aux_inp r) (t : flatDividingSubwalls_aux_port) :=
  (List.ofFn (t.rows i)).flatten

def flatDividingSubwalls_aux_port.stride : flatDividingSubwalls_aux_port → ℕ
  | .steps => 2
  | _ => 5

def flatDividingSubwalls_aux_port.addr (i : flatDividingSubwalls_aux_inp r) : flatDividingSubwalls_aux_port → ℕ
  | .edges => 39
  | .steps => 42+5*i.m
  | .vertices => 44+5*i.m+2*(flatDividingSubwalls_aux_stepList i).length

def flatDividingSubwalls_aux_port.sizeReg : flatDividingSubwalls_aux_port → ℕ
  | .edges => 6
  | .steps => 8
  | .vertices => 4

def flatDividingSubwalls_aux_port.baseReg : flatDividingSubwalls_aux_port → ℕ
  | .edges => 9
  | .steps => 10
  | .vertices => 11

def flatDividingSubwalls_aux_port.strideReg : flatDividingSubwalls_aux_port → ℕ
  | .steps => 13
  | _ => 12

def flatDividingSubwalls_aux_origin (i : flatDividingSubwalls_aux_inp r) := 50+10*(i.u+i.m)

def flatDividingSubwalls_aux_inputList (i : flatDividingSubwalls_aux_inp r) : List ℕ :=
  3 :: 3 :: 2 :: i.u :: 4 :: i.m :: (flatDividingSubwalls_aux_port.data i .edges ++ 3 :: 4 ::
    (flatDividingSubwalls_aux_stepList i).length :: (flatDividingSubwalls_aux_port.data i .steps ++ 4 :: i.u :: flatDividingSubwalls_aux_port.data i .vertices))

def flatDividingSubwalls_aux_inputMemory (i : flatDividingSubwalls_aux_inp r) (j : ℕ) :=
  (((flatDividingSubwalls_aux_inputList i).length :: flatDividingSubwalls_aux_inputList i)[j]?).getD 0

section

variable (i : flatDividingSubwalls_aux_inp r)

private theorem flatDividingSubwalls_aux_port.width (t : flatDividingSubwalls_aux_port) (j : Fin (t.len i)) :
    (t.rows i j).length = t.stride := by cases t <;> rfl

theorem flatDividingSubwalls_aux_port.size (t : flatDividingSubwalls_aux_port) :
    (t.data i).length = t.stride * t.len i := ruralDivisions_aux_rowLength _ (t.width i)

private theorem flatDividingSubwalls_aux_port.layout (t : flatDividingSubwalls_aux_port) :
    GraphRAM.Layout (t.val i) (4 :: t.len i :: t.data i) := by
  apply GraphRAM.Layout.vec (a := t.rows i)
  intro j
  cases t
  · exact .pair (.idx _) (.idx _)
  · exact .idx _
  exact .pair (.idx _) (.idx _)

private theorem flatDividingSubwalls_aux_inputLayout : GraphRAM.Layout (flatDividingSubwalls_aux_src i) (flatDividingSubwalls_aux_inputList i) := by
  have eq := flatDividingSubwalls_aux_initialVal i
  change Value.pair _ _ = Value.pair _ (flatDividingSubwalls_aux_src i) at eq
  rw [← (Value.pair.inj eq).2]
  exact .pair (.pair (.idx _) (flatDividingSubwalls_aux_port.layout i .edges))
    (.pair (flatDividingSubwalls_aux_port.layout i .steps) (flatDividingSubwalls_aux_port.layout i .vertices))

theorem flatDividingSubwalls_aux_numSteps : (flatDividingSubwalls_aux_stepList i).length ≤ i.m := by
  rw [flatDividingSubwalls_aux_stepList,Finset.length_sort]
  simpa using i.H.steps.toFinset.card_le_univ

theorem flatDividingSubwalls_aux_memSize :
    (flatDividingSubwalls_aux_inputList i).length = 11+5*i.m+2*(flatDividingSubwalls_aux_stepList i).length+5*i.u := by
  simp only [flatDividingSubwalls_aux_inputList,List.length_cons,List.length_append,flatDividingSubwalls_aux_port.size,
    flatDividingSubwalls_aux_port.stride,flatDividingSubwalls_aux_port.len]
  omega

theorem flatDividingSubwalls_aux_port.scope (t : flatDividingSubwalls_aux_port) : 38 < t.addr i ∧
    t.addr i + (t.data i).length ≤ (flatDividingSubwalls_aux_inputList i).length+33 := by
  rw [t.size i,flatDividingSubwalls_aux_memSize]
  cases t <;> simp only [addr,stride,len] <;> omega

private theorem flatDividingSubwalls_aux_port.mem (t : flatDividingSubwalls_aux_port) (j : Fin (t.data i).length) :
    flatDividingSubwalls_aux_inputMemory i (t.addr i - 32 + j.val) = (t.data i).get j := by
  have suffix (k : ℕ) : flatDividingSubwalls_aux_inputMemory i (7+k) =
      ((flatDividingSubwalls_aux_port.data i .edges ++ 3 :: 4 :: (flatDividingSubwalls_aux_stepList i).length ::
        (flatDividingSubwalls_aux_port.data i .steps ++ 4 :: i.u :: flatDividingSubwalls_aux_port.data i .vertices))[k]?).getD 0 := by
    rw [add_comm]
    simp only [flatDividingSubwalls_aux_inputMemory,flatDividingSubwalls_aux_inputList,List.getElem?_cons_succ]
  have a : (flatDividingSubwalls_aux_port.data i .edges).length = 5*i.m := flatDividingSubwalls_aux_port.size i _
  have b : (flatDividingSubwalls_aux_port.data i .steps).length = 2*(flatDividingSubwalls_aux_stepList i).length := flatDividingSubwalls_aux_port.size i _
  cases t with
  | edges =>
    rw [show addr i .edges - 32 = 7 by rfl,suffix,List.getElem?_append_left j.isLt,
      List.getElem?_eq_getElem j.isLt]
    rfl
  | steps =>
    rw [show addr i .steps - 32 + j.val = 7+(5*i.m+(j.val+3)) by simp [addr]; omega,
      suffix,List.getElem?_append_right (by omega),a,Nat.add_sub_cancel_left,
      List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_cons_succ,
      List.getElem?_append_left j.isLt,List.getElem?_eq_getElem j.isLt]
    rfl
  | vertices =>
    rw [show addr i .vertices - 32 + j.val =
        7+(5*i.m+(2*(flatDividingSubwalls_aux_stepList i).length+(j.val+2)+3)) by simp [addr]; omega,
      suffix,List.getElem?_append_right (by omega),a,Nat.add_sub_cancel_left,
      List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_cons_succ,
      List.getElem?_append_right (by omega),b,Nat.add_sub_cancel_left,
      List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_eq_getElem j.isLt]
    rfl

private theorem flatDividingSubwalls_aux_stepMem : flatDividingSubwalls_aux_inputMemory i (9+5*i.m) = (flatDividingSubwalls_aux_stepList i).length := by
  have len : (flatDividingSubwalls_aux_port.data i .edges).length = 5*i.m := flatDividingSubwalls_aux_port.size i _
  rw [show 9+5*i.m = 5*i.m+2+7 by omega]
  simp only [flatDividingSubwalls_aux_inputMemory,flatDividingSubwalls_aux_inputList,List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]
  rfl

private theorem flatDividingSubwalls_aux_coordBound (v : Fin i.u) :
    (flatDividingSubwalls_aux_coords i v).1 ≤ 2*(r+1) ∧ (flatDividingSubwalls_aux_coords i v).2 ≤ r+1 := by
  have q := (flatDividingSubwalls_aux_coordinates i.H).choose_spec
  unfold wallCode at q
  have e := congrFun (eq_of_heq (Value.vec.inj (Value.pair.inj q).2).2) v
  unfold flatDividingSubwalls_aux_coords
  split at e
  · rename_i h
    have hp := h.choose.property
    simp only [Value.pair.injEq,Value.idx.injEq] at e
    exact ⟨(le_of_eq e.1.symm).trans hp.2.1, (le_of_eq e.2.symm).trans hp.2.2.2.1⟩
  simp only [Value.pair.injEq,Value.idx.injEq] at e
  exact ⟨(le_of_eq e.1.symm).trans (Nat.zero_le _), (le_of_eq e.2.symm).trans (Nat.zero_le _)⟩

theorem flatDividingSubwalls_aux_inputBound {n : ℕ} (lo : flatDividingSubwalls_aux_origin i ≤ n) (high : 2*(r+1) ≤ n) :
    flatDividingSubwalls_aux_bound n (flatDividingSubwalls_aux_inputMemory i) := by
  have num := flatDividingSubwalls_aux_numSteps i
  unfold flatDividingSubwalls_aux_origin at lo
  intro j
  unfold flatDividingSubwalls_aux_inputMemory
  cases h : ((flatDividingSubwalls_aux_inputList i).length :: flatDividingSubwalls_aux_inputList i)[j]? with
  | none => exact Nat.zero_le _
  | some v =>
    have hv := List.mem_of_getElem? h
    change v ≤ n
    rw [flatDividingSubwalls_aux_memSize] at hv
    simp only [flatDividingSubwalls_aux_inputList,flatDividingSubwalls_aux_port.data,List.mem_cons,List.mem_append,List.mem_flatten,
      List.mem_ofFn] at hv
    rcases hv with a|a|a|a|a|a|a|⟨_,⟨e,rfl⟩,he⟩|a|a|a|⟨_,⟨k,rfl⟩,hk⟩|a|a|⟨_,⟨w,rfl⟩,hw⟩
    all_goals try omega
    · simp [flatDividingSubwalls_aux_port.rows,flatDividingSubwalls_aux_port.words,flatDividingSubwalls_aux_port.row,flatDividingSubwalls_aux_port.len,
        show e.val < i.m from e.isLt] at he
      omega
    · simp [flatDividingSubwalls_aux_port.rows,flatDividingSubwalls_aux_port.words,flatDividingSubwalls_aux_port.row,flatDividingSubwalls_aux_port.len,
        show k.val < (flatDividingSubwalls_aux_stepList i).length from k.isLt] at hk
      omega
    obtain ⟨w, hwlt⟩ := w
    have := flatDividingSubwalls_aux_coordBound i ⟨w,hwlt⟩
    simp [flatDividingSubwalls_aux_port.rows,flatDividingSubwalls_aux_port.words,flatDividingSubwalls_aux_port.row,flatDividingSubwalls_aux_port.len,
        show w < i.u from hwlt] at hw
    omega

end

-- The suffix beginning at address 39 consists of the endpoint rows,
-- the wall steps and the coordinates. The output is written above it.
structure flatDividingSubwalls_aux_loaded (i : flatDividingSubwalls_aux_inp r) (m : flatDividingSubwalls_aux_mem) : Prop where
  unit : m 2 = 1
  zero : m 14 = 0
  base : m 15 = flatDividingSubwalls_aux_origin i
  cursor : flatDividingSubwalls_aux_origin i ≤ m 1
  size : ∀ t : flatDividingSubwalls_aux_port, m t.sizeReg = t.len i
  addr : ∀ t : flatDividingSubwalls_aux_port, m t.baseReg = t.addr i
  stride : ∀ t : flatDividingSubwalls_aux_port, m t.strideReg = t.stride
  cells : ∀ t : flatDividingSubwalls_aux_port, ∀ j : Fin (t.data i).length,
    m (t.addr i + j.val) = (t.data i).get j

private def flatDividingSubwalls_aux_setPointer (m : flatDividingSubwalls_aux_mem) :=
  let m := update m 9 (39 * m 2)
  let m := update m 12 (5 * m 2)
  let m := update m 13 (2 * m 2)
  let m := update m 14 (0 * m 2)
  let m := update m 10 (m 6 * m 12)
  let m := update m 10 (m 10 + m 9)
  let m := update m 10 (m 10 + m 13)
  let m := update m 8 (m (m 10))
  let m := update m 10 (m 10 + m 2)
  let m := update m 11 (m 8 * m 13)
  let m := update m 11 (m 11 + m 10)
  let m := update m 11 (m 11 + m 13)
  let m := update m 15 (10 * m 2)
  let m := update m 1 (m 4 + m 6)
  let m := update m 1 (m 1 * m 15)
  let m := update m 15 (50 * m 2)
  let m := update m 15 (m 15 + m 1)
  update m 1 (m 15 + m 14)

private theorem flatDividingSubwalls_aux_pointerFast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_setPointer := by
  open flatDividingSubwalls_aux_fast in
    exact (((((((((((((((((literal 9 39 (by decide)).comp (literal 12 5 (by decide))).comp
      (literal 13 2 (by decide))).comp (literal 14 0 (by decide))).comp (times 10 6 12)).comp
      (plus 10 10 9)).comp (plus 10 10 13)).comp (load 8 10)).comp (plus 10 10 2)).comp
      (times 11 8 13)).comp (plus 11 11 10)).comp (plus 11 11 13)).comp
      (literal 15 10 (by decide))).comp (plus 1 4 6)).comp (times 1 1 15)).comp
      (literal 15 50 (by decide))).comp (plus 15 15 1)).comp (plus 1 15 14)

private theorem flatDividingSubwalls_aux_loadedInit {B : ℕ} {i : flatDividingSubwalls_aux_inp r} {m : flatDividingSubwalls_aux_mem}
    (h : ruralDivisions_aux_shifting B (flatDividingSubwalls_aux_inputMemory i) (flatDividingSubwalls_aux_inputMemory i 0 - 6) m) :
    flatDividingSubwalls_aux_loaded i (flatDividingSubwalls_aux_setPointer m) := by
  have u : m 4 = i.u := ruralDivisions_aux_shifting.vertices h
  have e : m 6 = i.m := ruralDivisions_aux_shifting.edges h
  have one := ruralDivisions_aux_shifting.unit h
  have len : flatDividingSubwalls_aux_inputMemory i 0 = 11+5*i.m+2*(flatDividingSubwalls_aux_stepList i).length+5*i.u := flatDividingSubwalls_aux_memSize i
  have count : m (i.m*5+39+2) = (flatDividingSubwalls_aux_stepList i).length := by
    rw [show i.m*5+39+2 = 9+5*i.m+32 by omega,ruralDivisions_aux_shifting.moved h _ (by omega) (by omega)]
    exact flatDividingSubwalls_aux_stepMem i
  have keep (j : ℕ) (hj : 38 < j) : flatDividingSubwalls_aux_setPointer m j = m j := by
    simp only [flatDividingSubwalls_aux_setPointer]
    repeat' rw [Function.update_of_ne (by omega)]
  constructor
  · simp [flatDividingSubwalls_aux_setPointer,one]
  · simp [flatDividingSubwalls_aux_setPointer]
  · simp [flatDividingSubwalls_aux_setPointer,one,u,e,flatDividingSubwalls_aux_origin,mul_comm]
  · simp [flatDividingSubwalls_aux_setPointer,one,u,e,flatDividingSubwalls_aux_origin,mul_comm]
  · intro t
    cases t <;> simp [flatDividingSubwalls_aux_setPointer,flatDividingSubwalls_aux_port.sizeReg,flatDividingSubwalls_aux_port.len,one,u,e,count]
  · intro t
    cases t <;> simp [flatDividingSubwalls_aux_setPointer,flatDividingSubwalls_aux_port.baseReg,flatDividingSubwalls_aux_port.addr,one,u,e,count] <;> omega
  · intro t
    cases t <;> simp [flatDividingSubwalls_aux_setPointer,flatDividingSubwalls_aux_port.strideReg,flatDividingSubwalls_aux_port.stride,one]
  intro t j
  obtain ⟨lo,hi⟩ := t.scope i
  rw [flatDividingSubwalls_aux_memSize] at hi
  rw [keep _ (by omega),show t.addr i + j.val = (t.addr i-32 + j.val)+32 by omega,
    ruralDivisions_aux_shifting.moved h _ (by omega) (by omega),t.mem i]

private def flatDividingSubwalls_aux_protect (s : ℕ) (m n : flatDividingSubwalls_aux_mem) :=
  ∀ j, j < s → j ≠ 1 → j ≠ 3 → j ≠ 5 → j ≠ 7 → j ≠ 16 → j ≠ 17 → j ≠ 18 → m j = n j

section

variable {s : ℕ} {i : flatDividingSubwalls_aux_inp r} {m n w : flatDividingSubwalls_aux_mem}

private theorem flatDividingSubwalls_aux_protect.trans (h : flatDividingSubwalls_aux_protect s m n) (k : flatDividingSubwalls_aux_protect s n w) :
    flatDividingSubwalls_aux_protect s m w := fun j a z b c d e f g ↦ (h j a z b c d e f g).trans (k j a z b c d e f g)

private theorem flatDividingSubwalls_aux_protect.refl : flatDividingSubwalls_aux_protect s m m := fun _ _ _ _ _ _ _ _ _ ↦ rfl

private theorem flatDividingSubwalls_aux_protect.shrink {t : ℕ} (h : flatDividingSubwalls_aux_protect s m n) (lt : t ≤ s) :
    flatDividingSubwalls_aux_protect t m n := fun j a ↦ h j (a.trans_le lt)

private theorem flatDividingSubwalls_aux_loaded.big (h : flatDividingSubwalls_aux_loaded i m) : 50 ≤ m 1 :=
  (Nat.le_add_right 50 _).trans h.cursor

private theorem flatDividingSubwalls_aux_loaded.move (h : flatDividingSubwalls_aux_loaded i m) (k : flatDividingSubwalls_aux_protect (m 1) m n) (le : m 1 ≤ n 1) :
    flatDividingSubwalls_aux_loaded i n := by
  have low := h.big
  refine ⟨?_,?_,?_,h.cursor.trans le,?_,?_,?_,?_⟩
  all_goals try
    rw [← k _ (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    first | exact h.unit | exact h.zero | exact h.base | exact h.cursor
  · intro t
    rw [← h.size t]
    symm
    cases t <;> apply k <;> simp [flatDividingSubwalls_aux_port.sizeReg] <;> omega
  · intro t
    rw [← h.addr t]
    symm
    cases t <;> apply k <;> simp [flatDividingSubwalls_aux_port.baseReg] <;> omega
  · intro t
    rw [← h.stride t]
    symm
    cases t <;> apply k <;> simp [flatDividingSubwalls_aux_port.strideReg] <;> omega
  intro t j
  have p := h.cursor
  unfold flatDividingSubwalls_aux_origin at p
  obtain ⟨a,b⟩ := t.scope i
  rw [flatDividingSubwalls_aux_memSize] at b
  have := flatDividingSubwalls_aux_numSteps i
  rw [← h.cells t j]
  symm
  apply k <;> omega

end

private def flatDividingSubwalls_aux_push (m : flatDividingSubwalls_aux_mem) :=
  let v := update m (m 1) (m 5)
  update v 1 (v 1 + v 2)

private theorem flatDividingSubwalls_aux_pushFast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_push :=
  (flatDividingSubwalls_aux_fast.store 1 5).comp (flatDividingSubwalls_aux_fast.plus 1 1 2)

private theorem flatDividingSubwalls_aux_pushSpec {i : flatDividingSubwalls_aux_inp r} {m : flatDividingSubwalls_aux_mem} (h : flatDividingSubwalls_aux_loaded i m) :
    flatDividingSubwalls_aux_protect (m 1) m (flatDividingSubwalls_aux_push m) ∧ flatDividingSubwalls_aux_push m 1 = m 1 + 1 ∧ flatDividingSubwalls_aux_push m (m 1) = m 5 := by
  have := h.big
  refine ⟨?_,?_,?_⟩
  · intro j lt ne _ _ _ _ _ _
    simp [flatDividingSubwalls_aux_push,ne,lt.ne]
  · simp [flatDividingSubwalls_aux_push,show 1 ≠ m 1 by omega,show 2 ≠ m 1 by omega,h.unit]
  simp [flatDividingSubwalls_aux_push,show m 1 ≠ 1 by omega]

private def flatDividingSubwalls_aux_evalReg (r : ℕ) (v : flatDividingSubwalls_aux_inp r → ℕ) :=
  ∃ f, flatDividingSubwalls_aux_fast f ∧ ∀ (i : flatDividingSubwalls_aux_inp r) m, flatDividingSubwalls_aux_loaded i m →
    flatDividingSubwalls_aux_protect (m 1) m (f m) ∧ f m 1 = m 1 ∧ f m 5 = v i

private theorem flatDividingSubwalls_aux_evalBoth {x y : flatDividingSubwalls_aux_inp r → ℕ} (a : flatDividingSubwalls_aux_evalReg r x) (b : flatDividingSubwalls_aux_evalReg r y) :
    ∃ f, flatDividingSubwalls_aux_fast f ∧ ∀ (i : flatDividingSubwalls_aux_inp r) m, flatDividingSubwalls_aux_loaded i m →
      flatDividingSubwalls_aux_protect (m 1) m (f m) ∧ f m 1 = m 1 ∧ f m 7 = x i ∧ f m 5 = y i := by
  obtain ⟨f,hf,sf⟩ := a
  obtain ⟨g,hg,sg⟩ := b
  refine ⟨_,((((hf.comp flatDividingSubwalls_aux_pushFast).comp hg).comp (flatDividingSubwalls_aux_fast.minus 1 1 2)).comp
    (flatDividingSubwalls_aux_fast.load 7 1)),?_⟩
  intro i m h
  obtain ⟨p,l,u⟩ := sf i m h
  have h' := h.move p l.ge
  obtain ⟨q,k,w⟩ := flatDividingSubwalls_aux_pushSpec h'
  have h'' := h'.move q (by omega)
  obtain ⟨z,j,v⟩ := sg i _ h''
  have unit := (h''.move z j.ge).unit
  have big := h.big
  have read := z (m 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [l] at q k w
  refine ⟨(p.trans (q.trans (z.shrink (by omega)))).trans ?_,?_,?_,?_⟩
  · intro a _ one _ _ seven _ _ _
    simp [one,seven]
  all_goals simp [unit,j,k,l,v,show m 1 ≠ 1 by omega,← read,w,u]

private theorem flatDividingSubwalls_aux_bin {x y : flatDividingSubwalls_aux_inp r → ℕ} (a : flatDividingSubwalls_aux_evalReg r x) (b : flatDividingSubwalls_aux_evalReg r y)
    (op : ℕ → ℕ → ℕ) (fast : flatDividingSubwalls_aux_fast (fun m ↦ update m 5 (op (m 7) (m 5)))) :
    flatDividingSubwalls_aux_evalReg r (fun i ↦ op (x i) (y i)) := by
  obtain ⟨f,hf,sf⟩ := flatDividingSubwalls_aux_evalBoth a b
  refine ⟨_,hf.comp fast,?_⟩
  intro i m h
  obtain ⟨p,l,u,v⟩ := sf i m h
  exact ⟨p.trans (by intro j _ _ _ c _ _ _ _; simp [c]),by simp [l],by simp [u,v]⟩

def flatDividingSubwalls_aux_offset (t : flatDividingSubwalls_aux_port) (b : Bool) :=
  match t with
  | .steps => 1
  | _ => if b then 4 else 2

theorem flatDividingSubwalls_aux_field {i : flatDividingSubwalls_aux_inp r} {m : flatDividingSubwalls_aux_mem} (h : flatDividingSubwalls_aux_loaded i m)
    (t : flatDividingSubwalls_aux_port) (b : Bool) (j : ℕ) (real : t ≠ .steps ∨ b = false) :
    (if j < t.len i then m (t.addr i + (t.stride*j + flatDividingSubwalls_aux_offset t b)) else 0) =
      if b then (t.row i j).2 else (t.row i j).1 := by
  split
  · rename_i hj
    have lo : flatDividingSubwalls_aux_offset t b < t.stride := by cases t <;> cases b <;> decide
    have hi : t.stride*j+flatDividingSubwalls_aux_offset t b < (t.data i).length := by
      rw [t.size i]
      have h₀ := Nat.mul_le_mul_left t.stride hj
      rw [Nat.mul_succ] at h₀
      omega
    rw [h.cells t ⟨_,hi⟩]
    have eq := ruralDivisions_aux_rowEntry (t.rows i) (t.width i) ⟨j,hj⟩ lo
    change (t.data i)[t.stride*j+flatDividingSubwalls_aux_offset t b]? = _ at eq
    rw [List.getElem?_eq_getElem hi] at eq
    apply Option.some.inj
    rw [List.get_eq_getElem]
    refine eq.trans ?_
    cases t <;> cases b <;> first | rfl | simp at real
  rename_i hj
  cases t <;> simp only [flatDividingSubwalls_aux_port.len] at hj <;> simp [flatDividingSubwalls_aux_port.row,hj]

private def flatDividingSubwalls_aux_deref (t : flatDividingSubwalls_aux_port) (b : Bool) (m : flatDividingSubwalls_aux_mem) :=
  let m := update m 3 (m 5 * m t.strideReg)
  let m := update m 3 (m 3 + m t.baseReg)
  let m := update m 7 (flatDividingSubwalls_aux_offset t b * m 2)
  let m := update m 3 (m 3 + m 7)
  let m := update m 3 (m (m 3))
  let m := if m 5 < m t.sizeReg then m else update m 3 (m 2 - m 2)
  update m 5 (m 3 + m 14)

private theorem flatDividingSubwalls_aux_derefFast (t : flatDividingSubwalls_aux_port) (b : Bool) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_deref t b) := by
  open flatDividingSubwalls_aux_fast in
    exact ((((((times 3 5 t.strideReg).comp (plus 3 3 t.baseReg)).comp
      (literal 7 (flatDividingSubwalls_aux_offset t b) (by decide))).comp (plus 3 3 7)).comp (load 3 3)).comp
        (flatDividingSubwalls_aux_fast.unless 5 t.sizeReg (minus 3 2 2))).comp (plus 5 3 14)

private theorem flatDividingSubwalls_aux_derefSpec {i : flatDividingSubwalls_aux_inp r} {m : flatDividingSubwalls_aux_mem} (h : flatDividingSubwalls_aux_loaded i m)
    (t : flatDividingSubwalls_aux_port) (b : Bool) (real : t ≠ .steps ∨ b = false) :
    flatDividingSubwalls_aux_protect (m 1) m (flatDividingSubwalls_aux_deref t b m) ∧ flatDividingSubwalls_aux_deref t b m 1 = m 1 ∧
      flatDividingSubwalls_aux_deref t b m 5 = if b then (t.row i (m 5)).2 else (t.row i (m 5)).1 := by
  have a : t.sizeReg ≠ 3 := by cases t <;> decide
  have c : t.sizeReg ≠ 7 := by cases t <;> decide
  have d : t.baseReg ≠ 3 := by cases t <;> decide
  refine ⟨?_,?_,?_⟩
  · intro j _ _ x y z _ _ _
    unfold flatDividingSubwalls_aux_deref
    split <;> simp [x,y,z]
  · unfold flatDividingSubwalls_aux_deref
    split <;> simp
  rw [← flatDividingSubwalls_aux_field h t b _ real]
  have hi := (t.scope i).1
  have eq : m 5 * t.stride + t.addr i + flatDividingSubwalls_aux_offset t b =
      t.addr i + (t.stride * m 5 + flatDividingSubwalls_aux_offset t b) := by
    rw [mul_comm,add_comm _ (t.addr i),add_assoc]
  have n₃ : t.addr i + (t.stride * m 5 + flatDividingSubwalls_aux_offset t b) ≠ 3 := by omega
  have n₇ : t.addr i + (t.stride * m 5 + flatDividingSubwalls_aux_offset t b) ≠ 7 := by omega
  by_cases lt : m 5 < t.len i <;>
    simp [flatDividingSubwalls_aux_deref,a,c,d,h.size,h.addr,h.stride,h.unit,h.zero,eq,n₃,n₇,lt]

private theorem flatDividingSubwalls_aux_evalExpr (e : flatDividingSubwalls_aux_expr) : flatDividingSubwalls_aux_evalReg r (fun i ↦ e.atInput i) := by
  induction e with
  | num a =>
    refine ⟨_,flatDividingSubwalls_aux_fast.literal 5 a (by decide),?_⟩
    intro i m h
    exact ⟨by intro j _ _ _ c _ _ _ _; simp [c],by simp,by simp [h.unit,flatDividingSubwalls_aux_expr.atInput]⟩
  | len t =>
    refine ⟨_,flatDividingSubwalls_aux_fast.plus 5 t.sizeReg 14,?_⟩
    intro i m h
    exact ⟨by intro j _ _ _ c _ _ _ _; simp [c],by simp,by simp [h.size,h.zero,flatDividingSubwalls_aux_expr.atInput]⟩
  | add x y a b => exact flatDividingSubwalls_aux_bin a b Nat.add (flatDividingSubwalls_aux_fast.plus 5 7 5)
  | sub x y a b => exact flatDividingSubwalls_aux_bin a b Nat.sub (flatDividingSubwalls_aux_fast.minus 5 7 5)
  | mul x y a b => exact flatDividingSubwalls_aux_bin a b Nat.mul (flatDividingSubwalls_aux_fast.times 5 7 5)
  | read t b j a =>
    by_cases real : t ≠ .steps ∨ b = false
    · obtain ⟨f,hf,sf⟩ := a
      refine ⟨_,hf.comp (flatDividingSubwalls_aux_derefFast t b),?_⟩
      intro i m h
      obtain ⟨p,l,v⟩ := sf i m h
      obtain ⟨q,k,w⟩ := flatDividingSubwalls_aux_derefSpec (h.move p l.ge) t b real
      rw [l] at q k
      exact ⟨p.trans q,k,by rw [w,v]; rfl⟩
    push Not at real
    obtain ⟨rfl,ne⟩ := real
    refine ⟨_,flatDividingSubwalls_aux_fast.minus 5 2 2,?_⟩
    intro i m h
    refine ⟨by intro j _ _ _ c _ _ _ _; simp [c],by simp,?_⟩
    simp [flatDividingSubwalls_aux_expr.atInput,Bool.eq_true_of_not_eq_false ne,flatDividingSubwalls_aux_port.row]
    split <;> rfl

private def flatDividingSubwalls_aux_copyOne :=
  flatDividingSubwalls_aux_seq (flatDividingSubwalls_aux_op (.load 5 3)) (flatDividingSubwalls_aux_seq (flatDividingSubwalls_aux_op (.store 1 5))
    (flatDividingSubwalls_aux_seq (flatDividingSubwalls_aux_op (.add 3 3 2)) (flatDividingSubwalls_aux_op (.add 1 1 2))))

def flatDividingSubwalls_aux_copyBlock :=
  flatDividingSubwalls_aux_seq (flatDividingSubwalls_aux_op (.sub 5 7 3)) (flatDividingSubwalls_aux_skip 5 2 (flatDividingSubwalls_aux_repeatLT 3 7 flatDividingSubwalls_aux_copyOne))

structure flatDividingSubwalls_aux_copyInv (B : ℕ) (m : flatDividingSubwalls_aux_mem) (k : ℕ) (w : flatDividingSubwalls_aux_mem) : Prop where
  bound : flatDividingSubwalls_aux_bound B w
  keep : ∀ j, j ≠ 1 → j ≠ 3 → j ≠ 5 → (j < m 1 ∨ m 1+k ≤ j) → w j = m j
  src : w 3 = m 3+k
  dst : w 1 = m 1+k
  words : ∀ j < k, w (m 1+j) = m (m 3+j)

section

variable {m v : flatDividingSubwalls_aux_mem} {B k l : ℕ}

private theorem flatDividingSubwalls_aux_copyStep (h : flatDividingSubwalls_aux_copyInv B m k v) (one : m 2 = 1)
    (dst : 7 < m 1) (src : 7 < m 3) (apart : m 1 ≤ m 3 ∨ m 3+l ≤ m 1)
    (h₁ : m 1+l ≤ B) (h₃ : m 3+l ≤ B) (lt : k < l) :
    ∃ w, flatDividingSubwalls_aux_runs flatDividingSubwalls_aux_copyOne B v 4 w ∧ flatDividingSubwalls_aux_copyInv B m (k+1) w := by
  let x := m (m 3+k)
  have read : v (v 3) = x := by
    rw [h.src]
    unfold x
    exact h.keep _ (by omega) (by omega) (by omega) (by omega)
  have bx := h.bound (v 3)
  rw [read] at bx
  have p := ruralDivisions_aux_runs.write (op := .load 5 3) (j := 5) h.bound bx
    (fun _ ↦ by simp [GraphRAM.step,read])
  have b := ruralDivisions_aux_boundedWrite (j := 5) h.bound bx
  have q := ruralDivisions_aux_runs.write (op := .store 1 5) (j := m 1+k) b bx
    (fun _ ↦ by simp [GraphRAM.step,h.dst])
  have c := ruralDivisions_aux_boundedWrite (j := m 1+k) b bx
  have unit := (h.keep 2 (by decide) (by decide) (by decide) (by omega)).trans one
  have l3 : m 3 + (k+1) ≤ B := by omega
  have l1 : m 1 + (k+1) ≤ B := by omega
  have r := ruralDivisions_aux_runs.write (op := .add 3 3 2) (j := 3) c l3
    (fun _ ↦ by simp [GraphRAM.step,show 3 ≠ m 1+k by omega,show 2 ≠ m 1+k by omega,
      unit,h.src,add_assoc])
  have d := ruralDivisions_aux_boundedWrite (j := 3) c l3
  have s := ruralDivisions_aux_runs.write (op := .add 1 1 2) (j := 1) d l1
    (fun _ ↦ by simp [GraphRAM.step,show 1 ≠ m 1+k by omega,show 2 ≠ m 1+k by omega,
      unit,h.dst,add_assoc])
  refine ⟨_,ruralDivisions_aux_runs.seq p (ruralDivisions_aux_runs.seq q (ruralDivisions_aux_runs.seq r s)),
    ruralDivisions_aux_boundedWrite d l1,?_,by simp,by simp,?_⟩
  · intro j a e f g
    simp [a,e,f,show j ≠ m 1+k by omega,h.keep j a e f (by omega)]
  intro j hj
  by_cases eq : j = k
  · subst j
    simp [show m 1+k ≠ 1 by omega,show m 1+k ≠ 3 by omega,x]
  simp [show m 1+j ≠ 1 by omega,show m 1+j ≠ 3 by omega,show m 1+j ≠ 5 by omega,
    eq,h.words j (by omega)]

theorem flatDividingSubwalls_aux_copyRun (h : flatDividingSubwalls_aux_bound B m) (one : m 2 = 1)
    (dst : 7 < m 1) (src : 7 < m 3) (apart : m 1 ≤ m 3 ∨ m 3+l ≤ m 1)
    (space : m 1+l ≤ B) (stop : m 7 = m 3+l) :
    ∃ w, flatDividingSubwalls_aux_runs flatDividingSubwalls_aux_copyBlock B m (2+l*5) w ∧ flatDividingSubwalls_aux_copyInv B m l w := by
  have endLe : m 3+l ≤ B := stop ▸ h 7
  have le : l ≤ B := by omega
  have a := ruralDivisions_aux_runs.write (op := .sub 5 7 3) (j := 5) h le
    (fun _ ↦ by simp [GraphRAM.step,stop])
  have start : flatDividingSubwalls_aux_copyInv B m 0 (update m 5 l) := by
    refine ⟨ruralDivisions_aux_boundedWrite h le,?_,by simp,by simp,by simp⟩
    intro j _ _ ne _
    simp [ne]
  have last (i w) (a : flatDividingSubwalls_aux_copyInv B m i w) : w 7 = m 3+l :=
    (a.keep 7 (by decide) (by decide) (by decide) (by omega)).trans stop
  cases l with
  | zero =>
    exact ⟨_,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq a (ruralDivisions_aux_runs.skip (x := 5) (y := 2) (a := flatDividingSubwalls_aux_repeatLT 3 7 flatDividingSubwalls_aux_copyOne) start.bound (by simp [one]))) (by omega),start⟩
  | succ k =>
    obtain ⟨w,f,g⟩ := ruralDivisions_aux_runs.loop (a := flatDividingSubwalls_aux_copyOne) (d := 4) (x := 3) (y := 7)
      (I := flatDividingSubwalls_aux_copyInv B m) k start
      (fun j lt _ s ↦ flatDividingSubwalls_aux_copyStep s one dst src apart space endLe (by omega))
      (fun _ _ _ s ↦ s.bound)
      (fun j lt w s ↦ by rw [s.src,last _ _ s]; omega)
      (fun w s ↦ by rw [s.src,last _ _ s])
    exact ⟨_,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq a (ruralDivisions_aux_runs.enter (x := 5) (y := 2) start.bound (by simp [one]) f))
      (by omega),g⟩

end

theorem flatDividingSubwalls_aux_more {A : flatDividingSubwalls_aux_blockCode} {B C t : ℕ} {m n : flatDividingSubwalls_aux_mem}
    (h : flatDividingSubwalls_aux_runs A B m t n) (le : B ≤ C) : flatDividingSubwalls_aux_runs A C m t n := by
  intro code p fit
  obtain ⟨k,b,s⟩ := h code p fit
  refine ⟨k,b,?_⟩
  generalize p + ruralDivisions_aux_fragment.length A = q at s ⊢
  clear h fit b
  induction s with
  | done => exact ruralDivisions_aux_cpuHistory.done
  | next read act bound _ ih => exact ruralDivisions_aux_cpuHistory.next read act (fun j ↦ (bound j).trans le) ih

private structure flatDividingSubwalls_aux_wrote (m w : flatDividingSubwalls_aux_mem) (l : List ℕ) : Prop where
  save : flatDividingSubwalls_aux_protect (m 1) m w
  endPos : w 1 = m 1 + l.length
  read : ∀ j : Fin l.length, w (m 1 + j.val) = l.get j

private theorem flatDividingSubwalls_aux_wrote.append {m v w : flatDividingSubwalls_aux_mem} {l k : List ℕ}
    (a : flatDividingSubwalls_aux_wrote m v l) (b : flatDividingSubwalls_aux_wrote v w k) (big : 50 ≤ m 1) :
    flatDividingSubwalls_aux_wrote m w (l ++ k) := by
  have pos := a.endPos
  refine ⟨a.save.trans (b.save.shrink (by omega)),by rw [b.endPos,pos,List.length_append,add_assoc],?_⟩
  intro j
  rw [List.get_eq_getElem]
  by_cases lt : j.val < l.length
  · rw [List.getElem_append_left lt,← b.save _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)]
    exact a.read ⟨_,lt⟩
  have hj : j.val < l.length + k.length := j.isLt.trans_eq (List.length_append ..)
  rw [List.getElem_append_right (by omega),show m 1+j.val = v 1 + (j.val-l.length) by omega]
  exact b.read ⟨j.val-l.length,by omega⟩

private def flatDividingSubwalls_aux_emit (r : ℕ) (l : flatDividingSubwalls_aux_inp r → List ℕ) :=
  ∃ (a : flatDividingSubwalls_aux_blockCode) (c d : ℕ), ∀ (i : flatDividingSubwalls_aux_inp r) {n m}, flatDividingSubwalls_aux_origin i ≤ n →
    flatDividingSubwalls_aux_bound n m → flatDividingSubwalls_aux_loaded i m → ∃ w, flatDividingSubwalls_aux_runs a (n^d) m (c*(i.u+i.m+1)) w ∧
      flatDividingSubwalls_aux_bound (n^d) w ∧ flatDividingSubwalls_aux_wrote m w (l i)

private theorem flatDividingSubwalls_aux_emit.nil : flatDividingSubwalls_aux_emit r (fun _ ↦ []) :=
  ⟨ruralDivisions_aux_fragment.empty,0,1,fun _ {_ _} _ h _ ↦ ⟨_,by rw [zero_mul]; exact ruralDivisions_aux_runs.empty,
    by simpa using h,⟨.refl,rfl,fun j ↦ Fin.elim0 j⟩⟩⟩

private theorem flatDividingSubwalls_aux_emit.cons (e : flatDividingSubwalls_aux_expr) : flatDividingSubwalls_aux_emit r (fun i ↦ [e.atInput i]) := by
  obtain ⟨f,hf,sf⟩ := flatDividingSubwalls_aux_evalExpr (r := r) e
  obtain ⟨A,t,d,run⟩ := hf.comp flatDividingSubwalls_aux_pushFast
  refine ⟨A,t,d,?_⟩
  intro i n m lo b h
  obtain ⟨p,l,x⟩ := sf i m h
  obtain ⟨q,k,y⟩ := flatDividingSubwalls_aux_pushSpec (h.move p l.ge)
  rw [l] at q k y
  obtain ⟨a,c⟩ := run (by unfold flatDividingSubwalls_aux_origin at lo; omega) b le_rfl
  refine ⟨_,ruralDivisions_aux_runs.mono a (by rw [Nat.mul_succ]; omega),c,⟨p.trans q,k,?_⟩⟩
  intro j
  have j0 : j = ⟨0,by simp⟩ := Fin.eq_zero (show Fin 1 from j)
  subst j
  exact y.trans x

private theorem flatDividingSubwalls_aux_emit.append {l k : flatDividingSubwalls_aux_inp r → List ℕ} (a : flatDividingSubwalls_aux_emit r l) (b : flatDividingSubwalls_aux_emit r k) :
    flatDividingSubwalls_aux_emit r (fun i ↦ l i ++ k i) := by
  obtain ⟨A,t,d,ha⟩ := a
  obtain ⟨C,s,e,hb⟩ := b
  refine ⟨flatDividingSubwalls_aux_seq A C,t+s,(d+1)*(e+1),?_⟩
  intro i n m lo bound h
  have pos : 2 ≤ n := by unfold flatDividingSubwalls_aux_origin at lo; omega
  have v : n ≤ n^(d+1) := Nat.le_self_pow (by omega) _
  have w : n^(d+1) ≤ (n^(d+1))^(e+1) := Nat.le_self_pow (by omega) _
  have p := Nat.pow_le_pow_right (show 0 < n by omega) (Nat.le_succ d)
  have q := Nat.pow_le_pow_right (show 0 < n^(d+1) by omega) (Nat.le_succ e)
  obtain ⟨u,a₁,b₁,z⟩ := ha i lo bound h
  obtain ⟨x,a₂,b₂,y⟩ := hb i (lo.trans v) (b₁.up p) (h.move z.save (by rw [z.endPos]; omega))
  rw [pow_mul,add_mul]
  exact ⟨x,ruralDivisions_aux_runs.seq (flatDividingSubwalls_aux_more a₁ (p.trans w)) (flatDividingSubwalls_aux_more a₂ q),b₂.up q,z.append y h.big⟩

private def flatDividingSubwalls_aux_slice (t : flatDividingSubwalls_aux_port) (m : flatDividingSubwalls_aux_mem) :=
  let m := update m 7 (m t.strideReg * m t.sizeReg)
  let m := update m 3 (m t.baseReg + m 14)
  update m 7 (m 3 + m 7)

private theorem flatDividingSubwalls_aux_sliceFast (t : flatDividingSubwalls_aux_port) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_slice t) :=
  ((flatDividingSubwalls_aux_fast.times 7 t.strideReg t.sizeReg).comp (flatDividingSubwalls_aux_fast.plus 3 t.baseReg 14)).comp
    (flatDividingSubwalls_aux_fast.plus 7 3 7)

private theorem flatDividingSubwalls_aux_port.short (i : flatDividingSubwalls_aux_inp r) (t : flatDividingSubwalls_aux_port) :
    (t.data i).length ≤ 5 * (i.u+i.m) := by
  rw [t.size i]
  have := flatDividingSubwalls_aux_numSteps i
  cases t <;> simp only [stride,len] <;> omega

private theorem flatDividingSubwalls_aux_emit.data (t : flatDividingSubwalls_aux_port) : flatDividingSubwalls_aux_emit r (fun i ↦ t.data i) := by
  obtain ⟨A,s,d,run⟩ := flatDividingSubwalls_aux_sliceFast t
  refine ⟨flatDividingSubwalls_aux_seq A flatDividingSubwalls_aux_copyBlock,s+27,d+2,?_⟩
  intro i n m lo b h
  let v := flatDividingSubwalls_aux_slice t m
  have bn : t.baseReg ≠ 7 := by cases t <;> decide
  have eq : v 3 = t.addr i := by simp [v,flatDividingSubwalls_aux_slice,bn,h.zero,h.addr]
  have stop : v 7 = v 3 + (t.data i).length := by
    rw [eq,t.size i]
    simp [v,flatDividingSubwalls_aux_slice,bn,h.zero,h.addr,h.stride,h.size]
  have keep (j : ℕ) (x : j ≠ 3) (y : j ≠ 7) : v j = m j := by simp [v,flatDividingSubwalls_aux_slice,x,y]
  have unit : v 2 = 1 := (keep _ (by decide) (by decide)).trans h.unit
  have start : v 1 = m 1 := keep _ (by decide) (by decide)
  have big := h.big
  obtain ⟨low,hi⟩ := t.scope i
  rw [flatDividingSubwalls_aux_memSize] at hi
  have := flatDividingSubwalls_aux_numSteps i
  have cur := h.cursor
  unfold flatDividingSubwalls_aux_origin at lo cur
  have cap : n^d ≤ n^(d+2) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨a,c⟩ := run (by omega) b cap
  have short := t.short i
  have room : v 1 + (t.data i).length ≤ n^(d+2) := by
    have bigCap : n^2 ≤ n^(d+2) := Nat.pow_le_pow_right (by omega) (by omega)
    apply le_trans _ bigCap
    have := b 1
    nlinarith
  obtain ⟨w,p,q⟩ := flatDividingSubwalls_aux_copyRun (m := v) (l := (t.data i).length) (c.up cap) unit (by omega) (by omega)
    (Or.inr (by omega)) room stop
  refine ⟨w,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq a p) ?_,q.bound,?_,q.dst.trans (by rw [start]),?_⟩
  · rw [add_mul,Nat.mul_succ s]
    omega
  · intro j lt x y z g _ _ _
    exact ((q.keep j x y z (Or.inl (by omega))).trans (keep j y g)).symm
  intro j
  have word := q.words j.val j.isLt
  rw [start,eq,keep _ (by omega) (by omega),h.cells t j] at word
  exact word

private theorem flatDividingSubwalls_aux_wrote.before {m v w : flatDividingSubwalls_aux_mem} {l : List ℕ}
    (a : flatDividingSubwalls_aux_wrote v w l) (p : flatDividingSubwalls_aux_protect (m 1) m v) (eq : v 1 = m 1) :
    flatDividingSubwalls_aux_wrote m w l := by
  obtain ⟨k,y,z⟩ := a
  rw [eq] at k y z
  exact ⟨p.trans k,y,z⟩

private theorem flatDividingSubwalls_aux_wrote.clear {m w : flatDividingSubwalls_aux_mem} {l : List ℕ}
    (a : flatDividingSubwalls_aux_wrote m w l) (big : 50 ≤ m 1) : flatDividingSubwalls_aux_wrote m (update w 16 0) l := by
  refine ⟨a.save.trans ?_,by simp [a.endPos],?_⟩
  · intro j _ _ _ _ _ x _ _
    simp [x]
  intro j
  rw [Function.update_of_ne (by omega),a.read]

-- The first conditional skips the right subtree on a strict comparison.
-- After the right subtree finishes, it resets the flag for the second jump.
private theorem flatDividingSubwalls_aux_emit.branch {l k : flatDividingSubwalls_aux_inp r → List ℕ}
    (x y : flatDividingSubwalls_aux_expr) (a : flatDividingSubwalls_aux_emit r l) (b : flatDividingSubwalls_aux_emit r k) :
    flatDividingSubwalls_aux_emit r (fun i ↦ if x.atInput i < y.atInput i then l i else k i) := by
  obtain ⟨f,hf,sf⟩ := flatDividingSubwalls_aux_evalBoth (flatDividingSubwalls_aux_evalExpr (r := r) x) (flatDividingSubwalls_aux_evalExpr y)
  obtain ⟨A,t,d,ha⟩ := a
  obtain ⟨C,s,e,hb⟩ := b
  obtain ⟨F,u,g,hg⟩ := hf.comp (flatDividingSubwalls_aux_fast.plus 16 2 14)
  refine ⟨flatDividingSubwalls_aux_seq F (flatDividingSubwalls_aux_seq (flatDividingSubwalls_aux_skip 7 5 (flatDividingSubwalls_aux_seq C (flatDividingSubwalls_aux_op (.sub 16 2 2))))
    (flatDividingSubwalls_aux_skip 16 2 A)),u+s+t+3,(g+1)*(d+e+1),?_⟩
  intro i n m lo bound h
  rw [pow_mul]
  have pos : 2 ≤ n := by unfold flatDividingSubwalls_aux_origin at lo; omega
  let N := n^(g+1)
  let B := N^(d+e+1)
  have inc : n ≤ N := Nat.le_self_pow (by omega) _
  have room : N ≤ B := Nat.le_self_pow (by omega) _
  have p : n^g ≤ N := Nat.pow_le_pow_right (by omega) (by omega)
  have q : N^d ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
  have z : N^e ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
  let v := update (f m) 16 (f m 2 + f m 14)
  obtain ⟨run,bd⟩ := hg pos bound (p.trans room)
  obtain ⟨save,cur,one,two⟩ := sf i m h
  have ini := h.move save cur.ge
  have keep : flatDividingSubwalls_aux_protect (m 1) m v := save.trans (by
    intro j _ _ _ _ _ ne _ _
    simp [v,ne])
  have same : v 1 = m 1 := by simp [v,cur]
  have ready := h.move keep same.ge
  have cmp : v 7 < v 5 ↔ x.atInput i < y.atInput i := by simp [v,one,two]
  have bv : flatDividingSubwalls_aux_bound N v := bd.up p
  have cost : u+s*(i.u+i.m+1)+t*(i.u+i.m+1)+3 ≤ (u+s+t+3)*(i.u+i.m+1) := by
    simp only [add_mul,Nat.mul_succ]
    omega
  dsimp only
  split
  · rename_i lt
    obtain ⟨w,rw',bw,ok⟩ := ha i (lo.trans inc) bv ready
    have yes : v 2 ≤ v 16 := by simp [v,ini.unit,ini.zero]
    have right := ruralDivisions_aux_runs.skip (a := flatDividingSubwalls_aux_seq C (flatDividingSubwalls_aux_op (.sub 16 2 2))) (bv.up room) (cmp.mpr lt)
    have left := ruralDivisions_aux_runs.enter (bv.up room) yes (flatDividingSubwalls_aux_more rw' q)
    exact ⟨w,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq run (ruralDivisions_aux_runs.seq right left)) (by omega),bw.up q,
      ok.before keep same⟩
  rename_i ge
  obtain ⟨w,rw',bw,ok⟩ := hb i (lo.trans inc) bv ready
  have good := ready.move ok.save (by rw [ok.endPos]; omega)
  have zero := ruralDivisions_aux_runs.write (op := .sub 16 2 2) (j := 16) (bw.up z) (Nat.zero_le B)
    (fun _ ↦ by simp [GraphRAM.step])
  have done : flatDividingSubwalls_aux_bound B (update w 16 0) := ruralDivisions_aux_boundedWrite (bw.up z) (Nat.zero_le B)
  have right := ruralDivisions_aux_runs.enter (bv.up room) (le_of_not_gt (mt cmp.mp ge))
    (ruralDivisions_aux_runs.seq (flatDividingSubwalls_aux_more rw' z) zero)
  have left := ruralDivisions_aux_runs.skip (a := A) (x := 16) (y := 2) done (by simp [good.unit])
  exact ⟨_,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq run (ruralDivisions_aux_runs.seq right left)) (by omega),done,
    (ok.before keep same).clear h.big⟩

private def flatDividingSubwalls_aux_serial (i : flatDividingSubwalls_aux_inp r) : flatDividingSubwalls_aux_symbol → List ℕ
  | .bit b => [b.toNat]
  | .idx x => [2,x.atInput i]
  | .rat _ => []
  | .pair a b => 3 :: (flatDividingSubwalls_aux_serial i a ++ flatDividingSubwalls_aux_serial i b)
  | .vec n f => 4 :: n :: (List.ofFn fun j ↦ flatDividingSubwalls_aux_serial i (f j)).flatten
  | .array t => 4 :: t.len i :: t.data i

private def flatDividingSubwalls_aux_print (r : ℕ) (l : flatDividingSubwalls_aux_inp r → List ℕ) :=
  flatDividingSubwalls_aux_emit r l ∧ ∃ c : ℕ, ∀ i, (l i).length ≤ c*(i.u+i.m+1)

private theorem flatDividingSubwalls_aux_print.nil : flatDividingSubwalls_aux_print r (fun _ ↦ []) :=
  ⟨flatDividingSubwalls_aux_emit.nil,0,by simp⟩

private theorem flatDividingSubwalls_aux_print.append {l k : flatDividingSubwalls_aux_inp r → List ℕ} (a : flatDividingSubwalls_aux_print r l)
    (b : flatDividingSubwalls_aux_print r k) : flatDividingSubwalls_aux_print r (fun i ↦ l i ++ k i) := by
  obtain ⟨p,u,hu⟩ := a
  obtain ⟨q,v,hv⟩ := b
  exact ⟨p.append q,u+v,fun i ↦ by rw [List.length_append,add_mul]; exact Nat.add_le_add (hu i) (hv i)⟩

private theorem flatDividingSubwalls_aux_print.cons {l : flatDividingSubwalls_aux_inp r → List ℕ} (e : flatDividingSubwalls_aux_expr) (a : flatDividingSubwalls_aux_print r l) :
    flatDividingSubwalls_aux_print r (fun i ↦ e.atInput i :: l i) := by
  have b : flatDividingSubwalls_aux_print r (fun i ↦ [e.atInput i]) := ⟨flatDividingSubwalls_aux_emit.cons e,1,by simp⟩
  exact b.append a

private theorem flatDividingSubwalls_aux_print.vector {n : ℕ} (f : Fin n → flatDividingSubwalls_aux_inp r → List ℕ)
    (h : ∀ j, flatDividingSubwalls_aux_print r (f j)) :
    flatDividingSubwalls_aux_print r (fun i ↦ (List.ofFn fun j ↦ f j i).flatten) := by
  induction n with
  | zero => simpa using (flatDividingSubwalls_aux_print.nil (r := r))
  | succ n ih =>
    simp only [List.ofFn_succ,List.flatten_cons]
    exact (h 0).append (ih (fun j ↦ f j.succ) (fun j ↦ h j.succ))

private theorem flatDividingSubwalls_aux_print.symbol (s : flatDividingSubwalls_aux_symbol) : flatDividingSubwalls_aux_print r (fun i ↦ flatDividingSubwalls_aux_serial i s) := by
  induction s with
  | bit b => exact flatDividingSubwalls_aux_print.cons (.num b.toNat) .nil
  | rat _ => exact .nil
  | idx e => exact flatDividingSubwalls_aux_print.cons (.num 2) (flatDividingSubwalls_aux_print.cons e .nil)
  | pair _ _ x y => exact flatDividingSubwalls_aux_print.cons (.num 3) (x.append y)
  | vec n f h =>
    exact flatDividingSubwalls_aux_print.cons (.num 4) (flatDividingSubwalls_aux_print.cons (.num n)
      (flatDividingSubwalls_aux_print.vector (fun j i ↦ flatDividingSubwalls_aux_serial i (f j)) h))
  | array t =>
    have a : flatDividingSubwalls_aux_print r (fun i ↦ t.data i) := ⟨flatDividingSubwalls_aux_emit.data t,5,fun i ↦ by
      exact (t.short i).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
    exact flatDividingSubwalls_aux_print.cons (.num 4) (flatDividingSubwalls_aux_print.cons (.len t) a)

private theorem flatDividingSubwalls_aux_print.tree (T : flatDividingSubwalls_aux_tree flatDividingSubwalls_aux_symbol) :
    flatDividingSubwalls_aux_print r (fun i ↦ flatDividingSubwalls_aux_serial i (T.eval i)) := by
  induction T with
  | leaf s => exact flatDividingSubwalls_aux_print.symbol s
  | branch x y _ _ h k =>
    simp only [flatDividingSubwalls_aux_tree.eval,apply_ite (flatDividingSubwalls_aux_serial _)]
    obtain ⟨p,u,hu⟩ := h
    obtain ⟨q,v,hv⟩ := k
    refine ⟨flatDividingSubwalls_aux_emit.branch x y p q,u+v,fun i ↦ ?_⟩
    rw [add_mul]
    dsimp only
    split <;> [exact (hu i).trans (Nat.le_add_right _ _); exact (hv i).trans (Nat.le_add_left _ _)]

private theorem flatDividingSubwalls_aux_serialEq (i : flatDividingSubwalls_aux_inp r) (s : flatDividingSubwalls_aux_symbol) {l : List ℕ}
    (h : GraphRAM.Layout (s.val i) l) : flatDividingSubwalls_aux_serial i s = l := by
  induction s generalizing l with
  | bit b => cases h; rfl
  | idx e => cases h; rfl
  | rat _ => cases h
  | pair _ _ a b =>
    cases h with
    | pair x y => rw [flatDividingSubwalls_aux_serial,a x,b y]
  | vec n f ih =>
    cases h with
    | vec u => rw [flatDividingSubwalls_aux_serial,funext fun j ↦ ih j (u j)]
  | array t => exact ruralDivisions_aux_uniqueLayout (t.layout i) h

private def flatDividingSubwalls_aux_packable (S : Value → Prop) := ∀ {v}, S v → ∃ l, GraphRAM.Layout v l

private theorem flatDividingSubwalls_aux_packable.pair {S R : Value → Prop} (a : flatDividingSubwalls_aux_packable S) (b : flatDividingSubwalls_aux_packable R) :
    flatDividingSubwalls_aux_packable (ruralDivisions_aux_isPair S R) := by
  rintro _ ⟨x,y,rfl,h,k⟩
  obtain ⟨_,l⟩ := a h
  obtain ⟨_,r⟩ := b k
  exact ⟨_,.pair l r⟩

private theorem flatDividingSubwalls_aux_packable.vec {S : Value → Prop} (a : flatDividingSubwalls_aux_packable S) :
    flatDividingSubwalls_aux_packable (ruralDivisions_aux_isVector S) := by
  rintro _ ⟨n,f,rfl,h⟩
  choose g good using fun j ↦ a (h j)
  exact ⟨_,.vec good⟩

private theorem flatDividingSubwalls_aux_layout : flatDividingSubwalls_aux_packable flatDividingSubwalls_aux_shape := by
  have idx : flatDividingSubwalls_aux_packable ruralDivisions_aux_isIndex := by rintro _ ⟨_,rfl⟩; exact ⟨_,.idx _⟩
  have sets : flatDividingSubwalls_aux_packable flatDividingSubwalls_aux_indexList := flatDividingSubwalls_aux_packable.vec idx
  have coords : flatDividingSubwalls_aux_packable flatDividingSubwalls_aux_coordinateList :=
    flatDividingSubwalls_aux_packable.vec (flatDividingSubwalls_aux_packable.pair idx idx)
  have walls : flatDividingSubwalls_aux_packable flatDividingSubwalls_aux_wallList :=
    flatDividingSubwalls_aux_packable.vec (flatDividingSubwalls_aux_packable.pair sets coords)
  rintro _ ⟨b,w,rfl,h,k⟩
  cases b
  · have enc : flatDividingSubwalls_aux_packable (ruralDivisions_aux_isPair flatDividingSubwalls_aux_indexList flatDividingSubwalls_aux_wallList) :=
      flatDividingSubwalls_aux_packable.pair sets walls
    obtain ⟨_,c⟩ := enc (k rfl)
    exact ⟨_,.pair (.bit false) c⟩
  have enc : flatDividingSubwalls_aux_packable (ruralDivisions_aux_isVector flatDividingSubwalls_aux_indexList) := flatDividingSubwalls_aux_packable.vec sets
  obtain ⟨_,c⟩ := enc (h rfl)
  exact ⟨_,.pair (.bit true) c⟩

-- Leave sufficient space below the output tape to move it without
-- overwriting its beginning. Register 15 still holds the original base.
def flatDividingSubwalls_aux_reserve (c : ℕ) (m : flatDividingSubwalls_aux_mem) :=
  let m := update m 1 ((c+1)*m 2)
  update m 1 (m 1 * m 15)

theorem flatDividingSubwalls_aux_reserveFast (c : ℕ) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_reserve c) :=
  (flatDividingSubwalls_aux_fast.literal 1 (c+1) (by decide)).comp (flatDividingSubwalls_aux_fast.times 1 1 15)

private theorem flatDividingSubwalls_aux_reserved (c : ℕ) {i : flatDividingSubwalls_aux_inp r} {m : flatDividingSubwalls_aux_mem}
    (h : flatDividingSubwalls_aux_loaded i m) (start : m 1 = flatDividingSubwalls_aux_origin i) :
    flatDividingSubwalls_aux_loaded i (flatDividingSubwalls_aux_reserve c m) ∧ flatDividingSubwalls_aux_reserve c m 1 = (c+1)*flatDividingSubwalls_aux_origin i ∧
      c*(i.u+i.m+1)+8 ≤ flatDividingSubwalls_aux_reserve c m 1 := by
  have eq : flatDividingSubwalls_aux_reserve c m 1 = (c+1)*flatDividingSubwalls_aux_origin i := by simp [flatDividingSubwalls_aux_reserve,h.unit,h.base]
  have save : flatDividingSubwalls_aux_protect (m 1) m (flatDividingSubwalls_aux_reserve c m) := by
    intro j _ ne _ _ _ _ _ _
    simp [flatDividingSubwalls_aux_reserve,ne]
  rw [eq,Nat.succ_mul]
  refine ⟨h.move save (by rw [eq,Nat.succ_mul,start]; omega),rfl,?_⟩
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by unfold flatDividingSubwalls_aux_origin; omega))
    (by unfold flatDividingSubwalls_aux_origin; omega)

private def flatDividingSubwalls_aux_moveOut (c : ℕ) (m : flatDividingSubwalls_aux_mem) :=
  let m := update m 4 ((c+1)*m 2)
  let m := update m 4 (m 4 * m 15)
  let m := update m 0 (m 1 - m 4)
  let m := update m 7 (7 * m 2)
  let m := update m 3 (m 4 + m 7)
  let m := update m 1 (m 7 + m 2)
  let m := update m 7 (m 0 - m 7)
  update m 7 (m 3 + m 7)

private theorem flatDividingSubwalls_aux_moveFast (c : ℕ) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_moveOut c) := by
  open flatDividingSubwalls_aux_fast in
    exact (((((((literal 4 (c+1) (by decide)).comp (times 4 4 15)).comp
      (minus 0 1 4)).comp (literal 7 7 (by decide))).comp (plus 3 4 7)).comp
      (plus 1 7 2)).comp (minus 7 0 7)).comp (plus 7 3 7)

-- Only the first seven data cells overlap the loop counters. Fill them
-- in descending order, keeping the last two addresses in registers 1 and 2.
private def flatDividingSubwalls_aux_dropWord (j : ℕ) (m : flatDividingSubwalls_aux_mem) :=
  let n := update m j (m (m 1))
  update n 1 (n 1 - n 3)

private def flatDividingSubwalls_aux_frontLast (m : flatDividingSubwalls_aux_mem) :=
  let m := update m 2 (m 1 - m 3)
  let m := update m 3 (m (m 1))
  let m := update m 1 (m 1 - m 2)
  let m := update m 1 (m 2 - m 1)
  let m := update m 2 (m (m 2))
  update m 1 (m (m 1))

private def flatDividingSubwalls_aux_front (m : flatDividingSubwalls_aux_mem) :=
  let m := update m 1 (6 * m 2)
  let m := update m 1 (m 4 + m 1)
  let m := update m 3 (m 2 * m 2)
  flatDividingSubwalls_aux_frontLast (flatDividingSubwalls_aux_dropWord 4 (flatDividingSubwalls_aux_dropWord 5 (flatDividingSubwalls_aux_dropWord 6 (flatDividingSubwalls_aux_dropWord 7 m))))

private theorem flatDividingSubwalls_aux_frontFast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_front := by
  open flatDividingSubwalls_aux_fast in
    have step (j) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_dropWord j) :=
      (load j 1).comp (minus 1 1 3)
    have last : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_frontLast :=
      (((((minus 2 1 3).comp (load 3 1)).comp (minus 1 1 2)).comp (minus 1 2 1)).comp
        (load 2 2)).comp (load 1 1)
    exact (((((((literal 1 6 (by decide)).comp (plus 1 4 1)).comp (times 3 2 2)).comp
      (step 7)).comp (step 6)).comp (step 5)).comp (step 4)).comp last

private theorem flatDividingSubwalls_aux_frontKeep (m : flatDividingSubwalls_aux_mem) (j : ℕ) (hj : j = 0 ∨ 7 < j) :
    flatDividingSubwalls_aux_front m j = m j := by
  simp only [flatDividingSubwalls_aux_front,flatDividingSubwalls_aux_dropWord,flatDividingSubwalls_aux_frontLast]
  repeat' rw [Function.update_of_ne (by omega)]

private structure flatDividingSubwalls_aux_frontInv (m : flatDividingSubwalls_aux_mem) (k : ℕ) (w : flatDividingSubwalls_aux_mem) : Prop where
  count : w 3 = 1
  cursor : w 1 = m 4 + k
  keep : ∀ j, 8 ≤ j → w j = m j
  done : ∀ j, k < j → j < 7 → w (j+1) = m (m 4+j)

private theorem flatDividingSubwalls_aux_frontInv.drop {m w : flatDividingSubwalls_aux_mem} {k : ℕ}
    (h : flatDividingSubwalls_aux_frontInv m (k+1) w) (base : 8 ≤ m 4) (lo : 2 ≤ k) (hi : k ≤ 5) :
    flatDividingSubwalls_aux_frontInv m k (flatDividingSubwalls_aux_dropWord (k+2) w) := by
  have b : 3 ≠ k+2 := by omega
  refine ⟨by simp [flatDividingSubwalls_aux_dropWord,b,h.count],
    by simp [flatDividingSubwalls_aux_dropWord,b,h.count,h.cursor,← add_assoc],?_,?_⟩
  · intro j hj
    simp [flatDividingSubwalls_aux_dropWord,show j ≠ 1 by omega,show j ≠ k+2 by omega,h.keep j hj]
  intro j left right
  rcases (show k+1 ≤ j by omega).eq_or_lt with e|e
  · subst j
    simp [flatDividingSubwalls_aux_dropWord,h.cursor,h.keep _ (show 8 ≤ m 4 + (k+1) by omega)]
  unfold flatDividingSubwalls_aux_dropWord
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h.done j e right]

private theorem flatDividingSubwalls_aux_frontInv.last {m w : flatDividingSubwalls_aux_mem}
    (h : flatDividingSubwalls_aux_frontInv m 2 w) (base : 8 ≤ m 4) (j : ℕ) (hj : j < 7) :
    flatDividingSubwalls_aux_frontLast w (j+1) = m (m 4+j) := by
  by_cases high : 2 < j
  · unfold flatDividingSubwalls_aux_frontLast
    repeat' rw [Function.update_of_ne (by omega)]
    exact h.done j high hj
  have diff : m 4 + 2 - (m 4 + 1) = 1 := by omega
  have le : j ≤ 2 := by omega
  interval_cases j <;> simp [flatDividingSubwalls_aux_frontLast,h.cursor,h.count,diff,
    show m 4 ≠ 1 by omega,show m 4 ≠ 2 by omega,show m 4 ≠ 3 by omega,
    h.keep _ base]
  all_goals
    repeat' rw [Function.update_of_ne (by omega)]
    exact h.keep _ (by omega)

private theorem flatDividingSubwalls_aux_frontRead (m : flatDividingSubwalls_aux_mem) (unit : m 2 = 1) (base : 8 ≤ m 4)
    (j : ℕ) (hj : j < 7) : flatDividingSubwalls_aux_front m (j+1) = m (m 4+j) := by
  let w := update m 1 (6*m 2)
  let u := update w 1 (w 4 + w 1)
  have a : flatDividingSubwalls_aux_frontInv m 6 (update u 3 (u 2 * u 2)) := by
    refine ⟨by simp [u,w,unit],by simp [u,w,unit],?_,by intros; omega⟩
    intro i hi
    simp [u,w,show i ≠ 1 by omega,show i ≠ 3 by omega]
  have b := a.drop base (by decide) (by decide)
  have c := b.drop base (by decide) (by decide)
  have d := c.drop base (by decide) (by decide)
  have e := d.drop base (by decide) (by decide)
  have ans := e.last base j hj
  dsimp only [Nat.reduceAdd,u,w] at ans
  dsimp only [flatDividingSubwalls_aux_front]
  exact ans

-- Compose linear passes. The incoming bound for the next pass is a
-- fixed power of the current bound, independent of the number of rows.
def flatDividingSubwalls_aux_pass (r : ℕ) (P Q : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) :=
  ∃ (A : flatDividingSubwalls_aux_blockCode) (c d : ℕ), ∀ i {n m}, flatDividingSubwalls_aux_origin i ≤ n → flatDividingSubwalls_aux_bound n m →
    P i m → ∃ w, flatDividingSubwalls_aux_runs A (n^d) m (c*(i.u+i.m+1)) w ∧ flatDividingSubwalls_aux_bound (n^d) w ∧ Q i w

section

variable {P Q R : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

theorem flatDividingSubwalls_aux_pass.seq (a : flatDividingSubwalls_aux_pass r P Q) (b : flatDividingSubwalls_aux_pass r Q R) :
    flatDividingSubwalls_aux_pass r P R := by
  obtain ⟨A,t,d,ha⟩ := a
  obtain ⟨C,s,e,hb⟩ := b
  refine ⟨flatDividingSubwalls_aux_seq A C,t+s,(d+1)*(e+1),?_⟩
  intro i n m lo bound h
  have pos : 2 ≤ n := by unfold flatDividingSubwalls_aux_origin at lo; omega
  have v : n ≤ n^(d+1) := Nat.le_self_pow (by omega) _
  have w : n^(d+1) ≤ (n^(d+1))^(e+1) := Nat.le_self_pow (by omega) _
  have p := Nat.pow_le_pow_right (show 0 < n by omega) (Nat.le_succ d)
  have q := Nat.pow_le_pow_right (show 0 < n^(d+1) by omega) (Nat.le_succ e)
  obtain ⟨u,a₁,b₁,z⟩ := ha i lo bound h
  obtain ⟨x,a₂,b₂,y⟩ := hb i (lo.trans v) (b₁.up p) z
  rw [pow_mul,add_mul]
  exact ⟨x,ruralDivisions_aux_runs.seq (flatDividingSubwalls_aux_more a₁ (p.trans w)) (flatDividingSubwalls_aux_more a₂ q),b₂.up q,y⟩

theorem flatDividingSubwalls_aux_pass.fixed {f : flatDividingSubwalls_aux_mem → flatDividingSubwalls_aux_mem} (h : flatDividingSubwalls_aux_fast f)
    (spec : ∀ i m, P i m → Q i (f m)) : flatDividingSubwalls_aux_pass r P Q := by
  obtain ⟨A,t,d,ha⟩ := h
  refine ⟨A,t,d,?_⟩
  intro i n m lo b pre
  have pos : 2 ≤ n := by unfold flatDividingSubwalls_aux_origin at lo; omega
  obtain ⟨a,hb⟩ := ha pos b le_rfl
  exact ⟨_,ruralDivisions_aux_runs.mono a (by rw [Nat.mul_succ]; omega),hb,spec i m pre⟩

end

def flatDividingSubwalls_aux_begin (i : flatDividingSubwalls_aux_inp r) (m : flatDividingSubwalls_aux_mem) := m = flatDividingSubwalls_aux_inputMemory i

def flatDividingSubwalls_aux_ready (c : ℕ) (i : flatDividingSubwalls_aux_inp r) (m : flatDividingSubwalls_aux_mem) :=
  flatDividingSubwalls_aux_loaded i m ∧ m 1 = (c+1)*flatDividingSubwalls_aux_origin i ∧ c*(i.u+i.m+1)+8 ≤ m 1

def flatDividingSubwalls_aux_clean (c : ℕ) (i : flatDividingSubwalls_aux_inp r) (m : flatDividingSubwalls_aux_mem) :=
  flatDividingSubwalls_aux_ready c i m ∧ ∀ j, flatDividingSubwalls_aux_origin i ≤ j → m j = 0

theorem flatDividingSubwalls_aux_cleanPass (c : ℕ) : flatDividingSubwalls_aux_pass r flatDividingSubwalls_aux_begin (flatDividingSubwalls_aux_clean c) := by
  obtain ⟨A,t,d,ha⟩ := flatDividingSubwalls_aux_pointerFast.comp (flatDividingSubwalls_aux_reserveFast c)
  refine ⟨flatDividingSubwalls_aux_seq ruralDivisions_aux_room A,70+t,d+1,?_⟩
  intro i n m lo b pre
  change m = flatDividingSubwalls_aux_inputMemory i at pre
  subst m
  have len : flatDividingSubwalls_aux_inputMemory i 0 = 11+5*i.m+2*(flatDividingSubwalls_aux_stepList i).length+5*i.u := flatDividingSubwalls_aux_memSize i
  have num := flatDividingSubwalls_aux_numSteps i
  unfold flatDividingSubwalls_aux_origin at lo
  have le : n ≤ n^(d+1) := Nat.le_self_pow (by omega) _
  have up : n^d ≤ n^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨v,h,z⟩ := ruralDivisions_aux_roomRun b (by omega) rfl rfl rfl (by omega)
  obtain ⟨s,e⟩ := ha (by omega) (ruralDivisions_aux_shifting.bound z) up
  have eq : flatDividingSubwalls_aux_setPointer v 1 = flatDividingSubwalls_aux_origin i := by
    have hv := flatDividingSubwalls_aux_loadedInit z
    rw [← hv.base]
    simp [flatDividingSubwalls_aux_setPointer]
  refine ⟨_,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq (flatDividingSubwalls_aux_more h le) s) ?_,e.up up,
    flatDividingSubwalls_aux_reserved c (flatDividingSubwalls_aux_loadedInit z) eq,?_⟩
  · rw [add_mul,Nat.mul_succ t]
    omega
  intro j hj
  unfold flatDividingSubwalls_aux_origin at hj
  have keep : flatDividingSubwalls_aux_reserve c (flatDividingSubwalls_aux_setPointer v) j = v j := by
    simp only [flatDividingSubwalls_aux_reserve,flatDividingSubwalls_aux_setPointer]
    repeat' rw [Function.update_of_ne (by omega)]
  change flatDividingSubwalls_aux_reserve c (flatDividingSubwalls_aux_setPointer v) j = 0
  rw [keep,ruralDivisions_aux_shifting.free z j (by omega),flatDividingSubwalls_aux_inputMemory,
    List.getElem?_eq_none (by rw [List.length_cons,flatDividingSubwalls_aux_memSize]; omega)]
  rfl

theorem flatDividingSubwalls_aux_startPass (c : ℕ) : flatDividingSubwalls_aux_pass r flatDividingSubwalls_aux_begin (flatDividingSubwalls_aux_ready c) := by
  obtain ⟨A,a,d,run⟩ := flatDividingSubwalls_aux_cleanPass (r := r) c
  refine ⟨A,a,d,?_⟩
  intro i n m lo b pre
  obtain ⟨w,s,bw,h,_⟩ := run i lo b pre
  exact ⟨w,s,bw,h⟩

structure flatDividingSubwalls_aux_staged (l : List ℕ) (c : ℕ) (i : flatDividingSubwalls_aux_inp r) (m : flatDividingSubwalls_aux_mem) : Prop where
  unit : m 2 = 1
  base : m 15 = flatDividingSubwalls_aux_origin i
  pos : m 1 = (c+1)*flatDividingSubwalls_aux_origin i + l.length
  apart : l.length+8 ≤ (c+1)*flatDividingSubwalls_aux_origin i
  words : ∀ j : Fin l.length, m ((c+1)*flatDividingSubwalls_aux_origin i + j.val) = l.get j

private theorem flatDividingSubwalls_aux_stagePass {l : flatDividingSubwalls_aux_inp r → List ℕ} {c : ℕ}
    (emit : flatDividingSubwalls_aux_emit r l) (cost : ∀ i, (l i).length ≤ c*(i.u+i.m+1)) :
    flatDividingSubwalls_aux_pass r (flatDividingSubwalls_aux_ready c) (fun i ↦ flatDividingSubwalls_aux_staged (l i) c i) := by
  obtain ⟨A,t,d,ha⟩ := emit
  refine ⟨A,t,d,?_⟩
  rintro i n m lo b ⟨h,p,q⟩
  obtain ⟨w,s,u,v⟩ := ha i lo b h
  have next := h.move v.save (by rw [v.endPos]; omega)
  have := cost i
  exact ⟨w,s,u,next.unit,next.base,by rw [v.endPos,p],by omega,by rw [← p]; exact v.read⟩

structure flatDividingSubwalls_aux_outputTape (l : List ℕ) (m : flatDividingSubwalls_aux_mem) : Prop where
  len : m 0 = l.length
  unit : m 2 = 1
  apart : l.length+8 ≤ m 4
  low : ∀ j : Fin l.length, j.val < 7 → m (m 4+j.val) = l.get j
  high : ∀ j : Fin l.length, 7 ≤ j.val → m (j.val+1) = l.get j

theorem flatDividingSubwalls_aux_movePass {l : flatDividingSubwalls_aux_inp r → List ℕ} {c : ℕ}
    (cost : ∀ i, (l i).length ≤ c*(i.u+i.m+1)) :
    flatDividingSubwalls_aux_pass r (fun i ↦ flatDividingSubwalls_aux_staged (l i) c i) (fun i ↦ flatDividingSubwalls_aux_outputTape (l i)) := by
  obtain ⟨A,t,d,ha⟩ := flatDividingSubwalls_aux_moveFast c
  refine ⟨flatDividingSubwalls_aux_seq A flatDividingSubwalls_aux_copyBlock,t+2+5*c,d+1,?_⟩
  intro i n m lo b h
  have pos : 2 ≤ n := by unfold flatDividingSubwalls_aux_origin at lo; omega
  have cap : n^d ≤ n^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨a,vb⟩ := ha pos b cap
  let v := flatDividingSubwalls_aux_moveOut c m
  have zero : v 0 = (l i).length := by simp [v,flatDividingSubwalls_aux_moveOut,h.unit,h.base,h.pos]
  have one : v 1 = 8 := by simp [v,flatDividingSubwalls_aux_moveOut,h.unit]
  have two : v 2 = 1 := by simp [v,flatDividingSubwalls_aux_moveOut,h.unit]
  have three : v 3 = (c+1)*flatDividingSubwalls_aux_origin i+7 := by simp [v,flatDividingSubwalls_aux_moveOut,h.unit,h.base]
  have four : v 4 = (c+1)*flatDividingSubwalls_aux_origin i := by simp [v,flatDividingSubwalls_aux_moveOut,h.unit,h.base]
  have stop : v 7 = v 3 + ((l i).length-7) := by
    simp [v,flatDividingSubwalls_aux_moveOut,h.unit,h.base,h.pos]
  have apart := h.apart
  have room : v 1 + ((l i).length-7) ≤ n^(d+1) := by
    have upper : v 4 ≤ n^(d+1) := (vb 4).trans cap
    apply le_trans _ upper
    rw [one,four]
    omega
  obtain ⟨w,s,u⟩ := flatDividingSubwalls_aux_copyRun (m := v) (l := (l i).length-7) (vb.up cap) two (by omega) (by omega)
    (Or.inl (by omega)) room stop
  have data (j : Fin (l i).length) : v ((c+1)*flatDividingSubwalls_aux_origin i+j.val) = (l i).get j := by
    rw [← h.words j]
    simp only [v,flatDividingSubwalls_aux_moveOut]
    repeat' rw [Function.update_of_ne (by omega)]
  have eq (j) (x : j ≠ 1) (y : j ≠ 3) (z : j ≠ 5) (g : j < 8 ∨ (l i).length+8 ≤ j) :
      w j = v j := u.keep j x y z (by omega)
  have headPos : w 4 = (c+1)*flatDividingSubwalls_aux_origin i := (eq 4 (by decide) (by decide) (by decide)
    (by omega)).trans four
  refine ⟨_,ruralDivisions_aux_runs.mono (ruralDivisions_aux_runs.seq a s) ?_,u.bound,
    (eq 0 (by decide) (by decide) (by decide) (by omega)).trans zero,
    (eq 2 (by decide) (by decide) (by decide) (by omega)).trans two,
    by rw [headPos]; exact apart,?_,?_⟩
  · have := cost i
    rw [add_mul,mul_assoc,add_mul,Nat.mul_succ t]
    omega
  · intro j _
    rw [headPos,eq _ (by omega) (by omega) (by omega) (by omega),data]
  intro j hj
  rw [show j.val+1 = v 1 + (j.val-7) by omega,u.words _ (by omega),
    show v 3+(j.val-7) = (c+1)*flatDividingSubwalls_aux_origin i+j.val by omega,data]

def flatDividingSubwalls_aux_result (l : List ℕ) (m : flatDividingSubwalls_aux_mem) :=
  m 0 = l.length ∧ ∀ j : Fin l.length, m (j.val+1) = l.get j

theorem flatDividingSubwalls_aux_endPass (l : flatDividingSubwalls_aux_inp r → List ℕ) :
    flatDividingSubwalls_aux_pass r (fun i ↦ flatDividingSubwalls_aux_outputTape (l i)) (fun i ↦ flatDividingSubwalls_aux_result (l i)) := by
  apply flatDividingSubwalls_aux_pass.fixed flatDividingSubwalls_aux_frontFast
  intro i m h
  have := h.apart
  refine ⟨(flatDividingSubwalls_aux_frontKeep m _ (Or.inl rfl)).trans h.len,fun j ↦ ?_⟩
  by_cases lt : j.val < 7
  · rw [flatDividingSubwalls_aux_frontRead m h.unit (by omega) _ lt,h.low j lt]
  rw [flatDividingSubwalls_aux_frontKeep m _ (by omega),h.high j (by omega)]

-- A fixed number of passes over the graph per vertex is allowed in (9.7).
-- The exponent on the memory bound is independent of both dimensions.
def flatDividingSubwalls_aux_schedule (r : ℕ) (P Q : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop) :=
  ∃ (A : flatDividingSubwalls_aux_blockCode) (c d : ℕ), ∀ i {n m}, flatDividingSubwalls_aux_origin i ≤ n → flatDividingSubwalls_aux_bound n m →
    P i m → ∃ w, flatDividingSubwalls_aux_runs A (n^d) m (c*(i.u+1)*(i.m+i.u+1)) w ∧
      flatDividingSubwalls_aux_bound (n^d) w ∧ Q i w

section

variable {P Q R : flatDividingSubwalls_aux_inp r → flatDividingSubwalls_aux_mem → Prop}

theorem flatDividingSubwalls_aux_pass.schedule (a : flatDividingSubwalls_aux_pass r P Q) : flatDividingSubwalls_aux_schedule r P Q := by
  obtain ⟨A,c,d,run⟩ := a
  refine ⟨A,c,d,?_⟩
  intro i n m lo b h
  obtain ⟨w,s,x⟩ := run i lo b h
  refine ⟨w,ruralDivisions_aux_runs.mono s ?_,x⟩
  rw [Nat.add_comm i.m i.u]
  exact Nat.mul_le_mul_right _ (by rw [Nat.mul_succ]; omega)

theorem flatDividingSubwalls_aux_schedule.seq (a : flatDividingSubwalls_aux_schedule r P Q) (b : flatDividingSubwalls_aux_schedule r Q R) :
    flatDividingSubwalls_aux_schedule r P R := by
  obtain ⟨A,t,d,ha⟩ := a
  obtain ⟨C,s,e,hb⟩ := b
  refine ⟨flatDividingSubwalls_aux_seq A C,t+s,(d+1)*(e+1),?_⟩
  intro i n m lo bound h
  have pos : 2 ≤ n := by unfold flatDividingSubwalls_aux_origin at lo; omega
  have v : n ≤ n^(d+1) := Nat.le_self_pow (by omega) _
  have w : n^(d+1) ≤ (n^(d+1))^(e+1) := Nat.le_self_pow (by omega) _
  have p := Nat.pow_le_pow_right (show 0 < n by omega) (Nat.le_succ d)
  have q := Nat.pow_le_pow_right (show 0 < n^(d+1) by omega) (Nat.le_succ e)
  obtain ⟨u,a₁,b₁,z⟩ := ha i lo bound h
  obtain ⟨x,a₂,b₂,y⟩ := hb i (lo.trans v) (b₁.up p) z
  rw [pow_mul,add_mul,add_mul]
  exact ⟨x,ruralDivisions_aux_runs.seq (flatDividingSubwalls_aux_more a₁ (p.trans w)) (flatDividingSubwalls_aux_more a₂ q),b₂.up q,y⟩

theorem flatDividingSubwalls_aux_schedule.run {out : flatDividingSubwalls_aux_inp r → Value} {l : flatDividingSubwalls_aux_inp r → List ℕ}
    (a : flatDividingSubwalls_aux_schedule r flatDividingSubwalls_aux_begin (fun i ↦ flatDividingSubwalls_aux_result (l i)))
    (layout : ∀ i, GraphRAM.Layout (out i) (l i)) (shape : ∀ i, flatDividingSubwalls_aux_shape (out i)) :
    flatDividingSubwalls_aux_graphRun r out := by
  obtain ⟨A,c,d,run⟩ := a
  have base : Time (flatDividingSubwalls_aux_N (r := r)) flatDividingSubwalls_aux_N := Small.base
  have size : Time (flatDividingSubwalls_aux_N (r := r)) (fun i ↦ flatDividingSubwalls_aux_origin i + 2*(r+1)) :=
    ((Small.const 50).add ((Small.const 10).mul base)).add (Small.const _)
  obtain ⟨k,cap⟩ := size.bound
  refine flatDividingSubwalls_aux_fromRAM (code := ruralDivisions_aux_fragment.place A 0) (c := c) (b := k*(d+1)) ?_ shape
  intro i
  have le : flatDividingSubwalls_aux_origin i + 2*(r+1) ≤ (i.u+i.m+2)^k := cap i
  have lo : flatDividingSubwalls_aux_origin i ≤ (i.u+i.m+2)^k := by omega
  have b := flatDividingSubwalls_aux_inputBound i lo (by omega)
  obtain ⟨w,h,_,len,cells⟩ := run i lo b rfl
  rw [pow_mul]
  have big : (i.u+i.m+2)^k ≤ ((i.u+i.m+2)^k)^(d+1) := Nat.le_self_pow (by omega) _
  have inc := Nat.pow_le_pow_right (show 0 < (i.u+i.m+2)^k by positivity) (Nat.le_succ d)
  exact ruralDivisions_aux_runs.exec (flatDividingSubwalls_aux_more h inc) (flatDividingSubwalls_aux_inputLayout i) (layout i) (fun _ ↦ rfl)
    (b.up big) len cells

end

private theorem flatDividingSubwalls_aux_pass.run {out : flatDividingSubwalls_aux_inp r → Value} {l : flatDividingSubwalls_aux_inp r → List ℕ}
    (a : flatDividingSubwalls_aux_pass r flatDividingSubwalls_aux_begin (fun i ↦ flatDividingSubwalls_aux_result (l i)))
    (layout : ∀ i, GraphRAM.Layout (out i) (l i)) (shape : ∀ i, flatDividingSubwalls_aux_shape (out i)) :
    flatDividingSubwalls_aux_graphRun r out := by
  exact a.schedule.run layout shape

theorem flatDividingSubwalls_aux_unrolledRun {out : flatDividingSubwalls_aux_inp r → Value} (T : flatDividingSubwalls_aux_tree flatDividingSubwalls_aux_symbol)
    (eq : ∀ i, (T.eval i).val i = out i) (shape : ∀ i, flatDividingSubwalls_aux_shape (out i)) :
    flatDividingSubwalls_aux_graphRun r out := by
  let l := fun i : flatDividingSubwalls_aux_inp r ↦ flatDividingSubwalls_aux_serial i (T.eval i)
  obtain ⟨emit,c,cost⟩ := flatDividingSubwalls_aux_print.tree (r := r) T
  have a := (flatDividingSubwalls_aux_startPass c).seq (flatDividingSubwalls_aux_stagePass emit cost)
  have b := (flatDividingSubwalls_aux_movePass cost).seq (flatDividingSubwalls_aux_endPass l)
  refine flatDividingSubwalls_aux_pass.run (l := l) (a.seq b) ?_ shape
  intro i
  obtain ⟨k,g⟩ := flatDividingSubwalls_aux_layout (shape i)
  rw [← eq i] at g ⊢
  rw [show l i = k from flatDividingSubwalls_aux_serialEq i _ g]
  exact g

section

open GraphRAM

-- Calls of Graph Minors XIII (8.1) on different compasses use disjoint
-- intervals of memory. Addresses in the callee are relative to cell 19.
structure flatDividingSubwalls_aux_frame (M : flatDividingSubwalls_aux_mem) (b n p k : ℕ) (v m : flatDividingSubwalls_aux_mem) : Prop where
  room : 25 < b
  unit : m 2 = 1
  base : m 19 = b
  limit : m 20 = n
  pc : m 21 = p
  key : m 25 = k
  keep : ∀ j, j < b → (j < 19 ∨ 25 < j) → m j = M j
  tape : ∀ j, m (b+j) = v j

variable {M v m : flatDividingSubwalls_aux_mem} {b n p k : ℕ}

private theorem flatDividingSubwalls_aux_frame.tmp (h : flatDividingSubwalls_aux_frame M b n p k v m) (x : ℕ) {j : ℕ}
    (l : 22 ≤ j) (r : j ≤ 24) : flatDividingSubwalls_aux_frame M b n p k v (update m j x) := by
  have := h.room
  constructor
  · exact h.room
  · rw [Function.update_of_ne (by omega),h.unit]
  · rw [Function.update_of_ne (by omega),h.base]
  · rw [Function.update_of_ne (by omega),h.limit]
  · rw [Function.update_of_ne (by omega),h.pc]
  · rw [Function.update_of_ne (by omega),h.key]
  · intro x lo hi
    rw [Function.update_of_ne (by omega),h.keep x lo hi]
  intro x
  rw [Function.update_of_ne (by omega),h.tape]

private theorem flatDividingSubwalls_aux_frame.pcWrite (h : flatDividingSubwalls_aux_frame M b n p k v m) (x : ℕ) :
    flatDividingSubwalls_aux_frame M b n x k v (update m 21 x) := by
  have := h.room
  refine ⟨h.room,by simp [h.unit],by simp [h.base],by simp [h.limit],by simp,
    by simp [h.key],?_,?_⟩
  · intro j lo hi
    rw [Function.update_of_ne (by omega),h.keep j lo hi]
  intro j
  rw [Function.update_of_ne (by omega),h.tape]

private theorem flatDividingSubwalls_aux_frame.tag (h : flatDividingSubwalls_aux_frame M b n p k v m) (x : ℕ) :
    flatDividingSubwalls_aux_frame M b n p x v (update m 25 x) := by
  have := h.room
  refine ⟨h.room,by simp [h.unit],by simp [h.base],by simp [h.limit],by simp [h.pc],
    by simp,?_,?_⟩
  · intro j lo hi
    rw [Function.update_of_ne (by omega),h.keep j lo hi]
  intro j
  rw [Function.update_of_ne (by omega),h.tape]

private theorem flatDividingSubwalls_aux_frame.write (h : flatDividingSubwalls_aux_frame M b n p k v m) (a x : ℕ) :
    flatDividingSubwalls_aux_frame M b n p k (update v a x) (update m (b+a) x) := by
  have := h.room
  constructor
  · exact h.room
  · rw [Function.update_of_ne (by omega),h.unit]
  · rw [Function.update_of_ne (by omega),h.base]
  · rw [Function.update_of_ne (by omega),h.limit]
  · rw [Function.update_of_ne (by omega),h.pc]
  · rw [Function.update_of_ne (by omega),h.key]
  · intro j lo hi
    rw [Function.update_of_ne (by omega),h.keep j lo hi]
  intro j
  by_cases eq : j = a
  · subst j; simp
  rw [Function.update_of_ne (by omega),h.tape,Function.update_of_ne eq]

private def flatDividingSubwalls_aux_fetch (j a : ℕ) (m : flatDividingSubwalls_aux_mem) :=
  let m := update m j (a * m 2)
  let m := update m j (m 19 + m j)
  update m j (m (m j))

private theorem flatDividingSubwalls_aux_fetchFast (a : ℕ) {j : ℕ} (hj : j ≠ 2) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_fetch j a) :=
  ((flatDividingSubwalls_aux_fast.literal j a hj).comp (flatDividingSubwalls_aux_fast.plus j 19 j)).comp (flatDividingSubwalls_aux_fast.load j j)

private theorem flatDividingSubwalls_aux_frame.fetch (h : flatDividingSubwalls_aux_frame M b n p k v m) (a : ℕ) {j : ℕ}
    (l : 22 ≤ j) (r : j ≤ 24) :
    flatDividingSubwalls_aux_frame M b n p k v (flatDividingSubwalls_aux_fetch j a m) ∧ flatDividingSubwalls_aux_fetch j a m j = v a ∧
      ∀ z, z ≠ j → flatDividingSubwalls_aux_fetch j a m z = m z := by
  have := h.room
  refine ⟨((h.tmp _ l r).tmp _ l r).tmp _ l r,?_,?_⟩
  · simp [flatDividingSubwalls_aux_fetch,h.unit,h.base,show 19 ≠ j by omega,show b+a ≠ j by omega,h.tape]
  intro z ne
  simp [flatDividingSubwalls_aux_fetch,ne]

private def flatDividingSubwalls_aux_commit (m : flatDividingSubwalls_aux_mem) :=
  let m := update m 22 (m 19 + m 22)
  let m := update m (m 22) (m 23)
  update m 21 (m 21 + m 2)

private theorem flatDividingSubwalls_aux_commitFast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_commit :=
  ((flatDividingSubwalls_aux_fast.plus 22 19 22).comp (flatDividingSubwalls_aux_fast.store 22 23)).comp (flatDividingSubwalls_aux_fast.plus 21 21 2)

private theorem flatDividingSubwalls_aux_frame.commit (h : flatDividingSubwalls_aux_frame M b n p k v m) :
    flatDividingSubwalls_aux_frame M b n (p+1) k (update v (m 22) (m 23)) (flatDividingSubwalls_aux_commit m) := by
  have a := h.tmp (b + m 22) (j := 22) (by decide) (by decide)
  have g := a.write (m 22) (m 23)
  unfold flatDividingSubwalls_aux_commit
  simp only [h.base,Function.update_self,Function.update_of_ne (show 23 ≠ (22 : ℕ) by decide)]
  rw [g.pc,g.unit]
  exact g.pcWrite _

private def flatDividingSubwalls_aux_realize (op : Instruction) :=
  ∃ f, flatDividingSubwalls_aux_fast f ∧ ∀ {M b n p v m}, flatDividingSubwalls_aux_frame M b n p p v m →
    flatDividingSubwalls_aux_frame M b n (step p v op).1 p (step p v op).2 (f m)

private theorem flatDividingSubwalls_aux_doWrite (op : Instruction) (j : ℕ) (x : flatDividingSubwalls_aux_mem → ℕ)
    (act : ∀ p v, step p v op = (p+1,update v j (x v)))
    {f} (hf : flatDividingSubwalls_aux_fast f)
    (ok : ∀ {M b n p k v m}, flatDividingSubwalls_aux_frame M b n p k v m →
      flatDividingSubwalls_aux_frame M b n p k v (f m) ∧ f m 23 = x v) : flatDividingSubwalls_aux_realize op := by
  refine ⟨_,(hf.comp (flatDividingSubwalls_aux_fast.literal 22 j (by decide))).comp flatDividingSubwalls_aux_commitFast,?_⟩
  intro M b n p v m h
  obtain ⟨s,eq⟩ := ok h
  have a := s.tmp (j * f m 2) (j := 22) (by decide) (by decide)
  have g := a.commit
  simp only [Function.update_self,Function.update_of_ne (show 23 ≠ (22 : ℕ) by decide),
    s.unit,mul_one,eq] at g
  rw [act]
  simpa only [s.unit,mul_one] using g

private theorem flatDividingSubwalls_aux_doBin (op : Instruction) (j a c : ℕ) (o : ℕ → ℕ → ℕ)
    (act : ∀ p v, step p v op = (p+1,update v j (o (v a) (v c))))
    (fast : flatDividingSubwalls_aux_fast (fun m ↦ update m 23 (o (m 23) (m 24)))) : flatDividingSubwalls_aux_realize op := by
  apply flatDividingSubwalls_aux_doWrite op j (fun v ↦ o (v a) (v c)) act
    (((flatDividingSubwalls_aux_fetchFast a (j := 23) (by decide)).comp (flatDividingSubwalls_aux_fetchFast c (j := 24) (by decide))).comp fast)
  intro M b n p k v m h
  obtain ⟨s,w,_⟩ := h.fetch a (j := 23) (by decide) (by decide)
  obtain ⟨t,u,z⟩ := s.fetch c (j := 24) (by decide) (by decide)
  exact ⟨t.tmp _ (j := 23) (by decide) (by decide),by rw [Function.update_self,z 23 (by decide),w,u]⟩

private theorem flatDividingSubwalls_aux_instruction (op : Instruction) : flatDividingSubwalls_aux_realize op := by
  cases op with
  | one j =>
    apply flatDividingSubwalls_aux_doWrite (.one j) j (fun _ ↦ 1) (by intros; rfl) (flatDividingSubwalls_aux_fast.literal 23 1 (by decide))
    intro M b n p k v m h
    exact ⟨h.tmp _ (j := 23) (by decide) (by decide),by simp [h.unit]⟩
  | add j a c => exact flatDividingSubwalls_aux_doBin (.add j a c) j a c Nat.add (by intros; rfl) (flatDividingSubwalls_aux_fast.plus 23 23 24)
  | sub j a c => exact flatDividingSubwalls_aux_doBin (.sub j a c) j a c Nat.sub (by intros; rfl) (flatDividingSubwalls_aux_fast.minus 23 23 24)
  | mul j a c => exact flatDividingSubwalls_aux_doBin (.mul j a c) j a c Nat.mul (by intros; rfl) (flatDividingSubwalls_aux_fast.times 23 23 24)
  | load j a =>
    apply flatDividingSubwalls_aux_doWrite (.load j a) j (fun v ↦ v (v a)) (by intros; rfl)
      (((flatDividingSubwalls_aux_fetchFast a (j := 23) (by decide)).comp (flatDividingSubwalls_aux_fast.plus 23 19 23)).comp
        (flatDividingSubwalls_aux_fast.load 23 23))
    intro M b n p k v m h
    obtain ⟨s,w,_⟩ := h.fetch a (j := 23) (by decide) (by decide)
    have g := s.tmp (flatDividingSubwalls_aux_fetch 23 a m 19 + flatDividingSubwalls_aux_fetch 23 a m 23) (j := 23) (by decide) (by decide)
    refine ⟨g.tmp _ (j := 23) (by decide) (by decide),?_⟩
    rw [Function.update_self,Function.update_self,s.base,w]
    rw [Function.update_of_ne (by have := h.room; omega),s.tape]
  | store a c =>
    refine ⟨_,((flatDividingSubwalls_aux_fetchFast a (j := 22) (by decide)).comp
      (flatDividingSubwalls_aux_fetchFast c (j := 23) (by decide))).comp flatDividingSubwalls_aux_commitFast,?_⟩
    intro M b n p v m h
    obtain ⟨s,w,_⟩ := h.fetch a (j := 22) (by decide) (by decide)
    obtain ⟨t,u,z⟩ := s.fetch c (j := 23) (by decide) (by decide)
    have g := t.commit
    rw [z 22 (by decide),w,u] at g
    exact g
  | branchLT a c dst =>
    have jump := (flatDividingSubwalls_aux_fast.literal 21 dst (by decide)).comp
      (flatDividingSubwalls_aux_fast.unless 23 24 (flatDividingSubwalls_aux_fast.plus 21 25 2))
    -- The dispatch key is the old program counter.
    refine ⟨_,((flatDividingSubwalls_aux_fetchFast a (j := 23) (by decide)).comp
      (flatDividingSubwalls_aux_fetchFast c (j := 24) (by decide))).comp jump,?_⟩
    intro M b n p v m h
    obtain ⟨s,w,_⟩ := h.fetch a (j := 23) (by decide) (by decide)
    obtain ⟨t,u,z⟩ := s.fetch c (j := 24) (by decide) (by decide)
    simp only [step,t.unit,mul_one,Function.update_of_ne (show 23 ≠ (21 : ℕ) by decide),
      Function.update_of_ne (show 24 ≠ (21 : ℕ) by decide),z 23 (by decide),w,u]
    split
    · exact t.pcWrite _
    simp only [Function.update_of_ne (show 25 ≠ (21 : ℕ) by decide),
      Function.update_of_ne (show 2 ≠ (21 : ℕ) by decide),t.key,t.unit]
    exact (t.pcWrite _).pcWrite _

end

section

open GraphRAM

private def flatDividingSubwalls_aux_case (j : ℕ) (f : flatDividingSubwalls_aux_mem → flatDividingSubwalls_aux_mem) (m : flatDividingSubwalls_aux_mem) :=
  let w := update m 22 (j * m 2)
  if w 25 < w 22 then w else if w 22 < w 25 then w else f w

private theorem flatDividingSubwalls_aux_caseFast (j : ℕ) {f} (a : flatDividingSubwalls_aux_fast f) : flatDividingSubwalls_aux_fast (flatDividingSubwalls_aux_case j f) :=
  (flatDividingSubwalls_aux_fast.literal 22 j (by decide)).comp (flatDividingSubwalls_aux_fast.unless 25 22 (flatDividingSubwalls_aux_fast.unless 22 25 a))

private theorem flatDividingSubwalls_aux_frame.caseEq {M b n p k v m} (h : flatDividingSubwalls_aux_frame M b n p k v m)
    (j : ℕ) (f) :
    flatDividingSubwalls_aux_case j f m = if k = j then f (update m 22 j) else update m 22 j := by
  rcases lt_trichotomy k j with l|l|l <;> simp [flatDividingSubwalls_aux_case,h.unit,h.key] <;>
    split_ifs <;> first | rfl | omega

private def flatDividingSubwalls_aux_dispatch (z : ℕ) (code : List Instruction) :=
  ∃ f, flatDividingSubwalls_aux_fast f ∧
    (∀ {M b n p k v m}, flatDividingSubwalls_aux_frame M b n p k v m → k < z →
      flatDividingSubwalls_aux_frame M b n p k v (f m)) ∧
    ∀ {M b n j v m op}, flatDividingSubwalls_aux_frame M b n (z+j) (z+j) v m → code[j]? = some op →
      flatDividingSubwalls_aux_frame M b n (step (z+j) v op).1 (z+j) (step (z+j) v op).2 (f m)

private theorem flatDividingSubwalls_aux_dispatchCode (code : List Instruction) (z : ℕ) : flatDividingSubwalls_aux_dispatch z code := by
  induction code generalizing z with
  | nil =>
    refine ⟨id,flatDividingSubwalls_aux_fast.idle,fun h _ ↦ h,?_⟩
    intro M b n j v m op h read
    simp at read
  | cons op l ih =>
    obtain ⟨f,a,ok⟩ := flatDividingSubwalls_aux_instruction op
    obtain ⟨g,s,miss,hit⟩ := ih (z+1)
    refine ⟨_,(flatDividingSubwalls_aux_caseFast z a).comp s,?_,?_⟩
    · intro M b n p k v m h lt
      rw [h.caseEq,if_neg lt.ne]
      exact miss (h.tmp _ (j := 22) (by decide) (by decide)) (by omega)
    intro M b n j v m ins h read
    rw [h.caseEq]
    cases j with
    | zero =>
      have e : op = ins := Option.some.inj read
      subst ins
      rw [if_pos (Nat.add_zero _)]
      exact miss (ok (h.tmp _ (j := 22) (by decide) (by decide))) (by omega)
    | succ j =>
      rw [if_neg (by omega)]
      rw [show z+j.succ = z+1+j by omega] at h ⊢
      exact hit (h.tmp _ (j := 22) (by decide) (by decide)) read

private def flatDividingSubwalls_aux_reset (m : flatDividingSubwalls_aux_mem) :=
  let m := update m 22 (m 2 - m 2)
  let m := update m 23 (m 2 - m 2)
  let m := update m 24 (m 2 - m 2)
  update m 25 (m 2 - m 2)

private theorem flatDividingSubwalls_aux_resetFast : flatDividingSubwalls_aux_fast flatDividingSubwalls_aux_reset :=
  (((flatDividingSubwalls_aux_fast.minus 22 2 2).comp (flatDividingSubwalls_aux_fast.minus 23 2 2)).comp
    (flatDividingSubwalls_aux_fast.minus 24 2 2)).comp (flatDividingSubwalls_aux_fast.minus 25 2 2)

private theorem flatDividingSubwalls_aux_frame.reset {M b n p k v m B} (h : flatDividingSubwalls_aux_frame M b n p k v m)
    (bm : flatDividingSubwalls_aux_bound B M) (bv : flatDividingSubwalls_aux_bound B v) (bb : b ≤ B) (bn : n ≤ B) (bp : p ≤ n) :
    flatDividingSubwalls_aux_frame M b n p 0 v (flatDividingSubwalls_aux_reset m) ∧ flatDividingSubwalls_aux_bound B (flatDividingSubwalls_aux_reset m) := by
  have z := (((h.tmp 0 (j := 22) (by decide) (by decide)).tmp 0 (j := 23)
    (by decide) (by decide)).tmp 0 (j := 24) (by decide) (by decide)).tag 0
  have g : flatDividingSubwalls_aux_frame M b n p 0 v (flatDividingSubwalls_aux_reset m) := by simpa [flatDividingSubwalls_aux_reset] using z
  refine ⟨g,?_⟩
  intro j
  by_cases lt : j < b
  · by_cases free : j < 19 ∨ 25 < j
    · rw [g.keep j lt free]
      exact bm _
    have x : 19 ≤ j := by omega
    have y : j ≤ 25 := by omega
    interval_cases j
    · rwa [g.base]
    · rwa [g.limit]
    · rw [g.pc]; exact bp.trans bn
    all_goals simp [flatDividingSubwalls_aux_reset]
  rw [show j = b+(j-b) by omega,g.tape]
  exact bv _

theorem flatDividingSubwalls_aux_machineStep (code : List Instruction) :
    ∃ (a : flatDividingSubwalls_aux_blockCode) (c d : ℕ), ∀ {M b p v m op q w B},
      2 ≤ B → flatDividingSubwalls_aux_bound B M → b ≤ B → code.length ≤ B →
      flatDividingSubwalls_aux_frame M b code.length p 0 v m → flatDividingSubwalls_aux_bound B m →
      code[p]? = some op → step p v op = (q,w) → flatDividingSubwalls_aux_bound B w → q ≤ code.length →
      ∃ u, flatDividingSubwalls_aux_runs a (B^d) m c u ∧ flatDividingSubwalls_aux_frame M b code.length q 0 w u ∧ flatDividingSubwalls_aux_bound B u := by
  obtain ⟨f,g,_,spec⟩ := flatDividingSubwalls_aux_dispatchCode code 0
  obtain ⟨a,c,d,run⟩ := ((flatDividingSubwalls_aux_fast.times 25 21 2).comp g).comp flatDividingSubwalls_aux_resetFast
  refine ⟨a,c,d,?_⟩
  intro M b p v m op q w B pos bm bb bn h bound fetch act bw qle
  obtain ⟨time,_⟩ := run pos bound le_rfl
  refine ⟨_,time,?_⟩
  have state := h.tag p
  have ready := spec (j := p) (by simpa only [Nat.zero_add] using state :
    flatDividingSubwalls_aux_frame M b code.length (0+p) (0+p) v (update m 25 p)) fetch
  rw [Nat.zero_add,act] at ready
  simpa only [h.pc,h.unit,mul_one] using ready.reset bm bw bb bn qle

end
end
end GroupOptimization.DeltaModularIP.Disk
end
