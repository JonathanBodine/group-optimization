import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.ForbiddenProtocolsHelpers
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.PathsAcrossStrandCutHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

section

open Shared

variable {n m : ℕ} {S T : Type} [Fintype T]

private def forbiddenPartitions_aux_end (m : ℕ) (u : Terminal n) : Fin n × Fin (m+1) :=
  (u.1,if u.2 then Fin.last m else 0)

/-- Extend each connected set through the unassigned vertical intervals above it.
Values constant on edges within a label are determined by the terminals. -/
private theorem forbiddenPartitions_aux_fill (part : Terminal n → Fin n) (surj : Surjective part)
    (D : Fin n → Set (Fin n × Fin (m+1))) (dis : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (conn : ∀ i, ∀ u ∈ D i, ∀ v ∈ D i,
      Relation.ReflTransGen (fun a b ↦ a ∈ D i ∧ b ∈ D i ∧ UniqueMinor.GridEdge a b) u v)
    (term : ∀ i u, forbiddenPartitions_aux_end m u ∈ D i ↔ part u = i) :
    ∃ f : Fin n × Fin (m+1) → Fin n,
      (∀ u, f (forbiddenPartitions_aux_end m u) = part u) ∧
      ∀ g : Fin n × Fin (m+1) → ZMod 2,
        (∀ a b, UniqueMinor.GridEdge a b → f a = f b → g a = g b) →
        ∀ a b, f a = f b → g a = g b := by
  let covered := fun v ↦ ∃ i, v ∈ D i
  let f : Fin n × Fin (m+1) → Fin n := fun v ↦
    Fin.induction (motive := fun _ ↦ Fin n) (part (v.1,false))
      (fun l prev ↦ if h : covered (v.1,l.succ) then h.choose else prev) v.2
  have step (i : Fin n) (l : Fin m) :
      f (i,l.succ) = if h : covered (i,l.succ) then h.choose else f (i,l.castSucc) := by
    simp only [f,Fin.induction_succ]
  have respect (v) (i) (h : v ∈ D i) : f v = i := by
    obtain ⟨r,l⟩ := v
    cases l using Fin.cases with
    | zero => exact (term i (r,false)).mp h
    | succ l =>
      have hc : covered (r,l.succ) := ⟨i,h⟩
      rw [step,dite_eq_left hc]
      exact by_contra fun ne ↦ Set.disjoint_left.mp (dis ne) hc.choose_spec h
  refine ⟨f,fun u ↦ respect _ _ ((term _ u).mpr rfl),?_⟩
  intro g edge
  choose u hu using surj
  let a i := forbiddenPartitions_aux_end m (u i)
  have mem (i) : a i ∈ D i := (term i _).mpr (hu i)
  have value (v) (h : covered v) : g v = g (a (f v)) := by
    obtain ⟨i,hv⟩ := h
    rw [respect v i hv]
    have walk := conn i (a i) (mem i) v hv
    symm
    clear hv
    induction walk with
    | refl => rfl
    | tail _ e ih =>
      exact ih.trans (edge _ _ e.2.2 ((respect _ i e.1).trans (respect _ i e.2.1).symm))
  have all (i : Fin n) (l : Fin (m+1)) : g (i,l) = g (a (f (i,l))) := by
    induction l using Fin.induction with
    | zero => exact value _ ⟨_,(term _ (i,false)).mpr rfl⟩
    | succ l ih =>
      by_cases h : covered (i,l.succ)
      · exact value _ h
      have same : f (i,l.succ) = f (i,l.castSucc) := by rw [step,dite_eq_right h]
      rw [same,edge _ _ (by simp [UniqueMinor.GridEdge,Nat.dist]) same,ih]
  rintro ⟨i,l⟩ ⟨j,k⟩ eq
  rw [all i l,all j k,eq]

private theorem forbiddenPartitions_aux_free (part : Terminal n → Fin n)
    (surj : Surjective part) (other : ¬Through part) (f : Fin n × Fin (m+1) → Fin n)
    (term : ∀ u, f (forbiddenPartitions_aux_end m u) = part u) :
    ∃ i, ∃ l : Fin m, f (i,l.castSucc) ≠ f (i,l.succ) := by
  by_contra! same
  have constant (i : Fin n) (l : Fin (m+1)) : f (i,l) = f (i,0) := by
    induction l using Fin.induction with
    | zero => rfl
    | succ l ih => exact (same i l).symm.trans ih
  let b := fun i ↦ f (i,0)
  have eq (u) : part u = b u.1 := (term u).symm.trans (constant _ _)
  have onto : Surjective b := by
    intro i
    obtain ⟨u,rfl⟩ := surj i
    exact ⟨u.1,(eq u).symm⟩
  apply other
  intro u v
  rw [eq,eq,(Finite.injective_iff_surjective.mpr onto).eq_iff]

private theorem forbiddenPartitions_aux_grid (g : Fin (n+1) × Fin (m+1) → ZMod 2)
    (f : Fin (n+1) × Fin (m+1) → Fin (n+1))
    (v : ∀ i (l : Fin m), f (i,l.castSucc) = f (i,l.succ) → g (i,l.castSucc) = g (i,l.succ))
    (h : ∀ (i : Fin n) l, f (i.castSucc,l) = f (i.succ,l) → g (i.castSucc,l) = g (i.succ,l)) :
    ∀ a b, UniqueMinor.GridEdge a b → f a = f b → g a = g b := by
  have step {a : ℕ} (i j : Fin (a+1)) (lt : i.val + 1 = j.val) :
      ∃ k : Fin a, i = k.castSucc ∧ j = k.succ :=
    ⟨⟨i.val,by omega⟩,rfl,Fin.ext lt.symm⟩
  rintro ⟨i,l⟩ ⟨j,k⟩ edge eq
  simp only [UniqueMinor.GridEdge,Nat.dist] at edge
  have cases : (i = j ∧ (l.val+1 = k.val ∨ k.val+1 = l.val)) ∨
      (l = k ∧ (i.val+1 = j.val ∨ j.val+1 = i.val)) := by omega
  rcases cases with ⟨rfl,e|e⟩ | ⟨rfl,e|e⟩
  · obtain ⟨u,rfl,rfl⟩ := step l k e
    exact v _ u eq
  · obtain ⟨u,rfl,rfl⟩ := step k l e
    exact (v _ u eq.symm).symm
  · obtain ⟨u,rfl,rfl⟩ := step i j e
    exact h u _ eq
  · obtain ⟨u,rfl,rfl⟩ := step j i e
    exact (h u _ eq.symm).symm

private def forbiddenPartitions_aux_offset (P : PathData (n+1) S T) : BottomEnds (Fin (n+1)) T where
  toFun x := Signal.offset (asTimed P) x.1 x.2
  map_add' x y := by
    funext i
    have add := congrFun ((Signal.endRules (asTimed P)).1 x.1 y.1 x.2 y.2) (i,false)
    simpa only [Signal.ends,Bool.false_eq_true,↓reduceIte,add_zero,Pi.add_apply,Prod.fst_add,Prod.snd_add] using add
  map_smul' r x := by
    have zero : Signal.offset (asTimed P) 0 0 = 0 := by
      ext i
      simp [Signal.offset,Signal.integrate,Border.evaluate]
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) r with rfl|rfl <;> simp [zero]

private theorem forbiddenPartitions_aux_read (P : PathData (n+1) S T) (jump : P.jump = Ψ (n+1))
    (x : Fin (n+1) → ZMod 2) (z : T → ZMod 2) (a : Fin (n+1) → ZMod 2) (i : Fin n) :
    ϑ P (forbiddenPartitions_aux_offset P) x z i + (a ᵥ* P.jump) i = 0 ↔
      a i.castSucc = a i.succ := by
  have path : Timed.path (d := n) (asTimed P) := by
    intro r j
    change P.jump r j = _
    rw [jump]
    simp [Ψ,Fin.ext_iff]
  have e := (Signal.values _ path).1 x z a i
  rw [← (show ∀ b c : ZMod 2, b + c = 0 ↔ b = c by decide) (a i.castSucc) (a i.succ),← e]
  unfold Signal.value
  change _ ↔ (x ᵥ* P.A₀) i + (z ᵥ* P.YOut) i +
    ((a + forbiddenPartitions_aux_offset P (x,z)) ᵥ* P.jump) i = 0
  rw [add_vecMul,Pi.add_apply]
  simp only [ϑ,Pi.add_apply,add_assoc,add_comm,add_left_comm]

end

/-- Lemma D.36 (Forbidden partitions). A realizable partition into n parts other
than the through partition cannot determine unique totals with zero output for every z. -/
theorem forbiddenPartitions {n h : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (P : PathData n S T) (hP : AdmissiblePath h P) (part : Terminal n → Fin n)
    (realizable : Realizable part) (other : ¬ Through part) :
    ¬ UniqueZeroOutput P (PartitionSystem P part) := by
  intro unique
  obtain _ | n := n
  · exact other (fun u ↦ Fin.elim0 u.1)
  obtain ⟨surj,m,_,D,dis,conn,term⟩ := realizable
  obtain ⟨f,ends,constant⟩ := forbiddenPartitions_aux_fill part surj D dis conn term
  let V := fun i (l : Fin m) ↦ f (i,l.castSucc) = f (i,l.succ)
  let H := fun (i : Fin n) l ↦ f (i.castSucc,l) = f (i.succ,l)
  let p := forbiddenPartitions_aux_offset P
  apply forbiddenSystems_aux_potentials P hP.1.2.2 p V H
    (forbiddenPartitions_aux_free part surj other f ends)
  intro z
  obtain ⟨x,sol,only,out⟩ := unique z
  choose u hu using surj
  let val := fun i ↦ terminalValues P x z (u i)
  let w := fun (k : ℕ) i ↦ val (f (i,⟨min k m,by omega⟩))
  have atLevel (i) (l : Fin (m+1)) : w l.val i = val (f (i,l)) := by
    have eq : (⟨min l.val m,by omega⟩ : Fin (m+1)) = l := Fin.ext (min_eq_left (by omega))
    simp only [w,eq]
  have endVal (t : Terminal (n+1)) :
      w (forbiddenPartitions_aux_end m t).2.val t.1 = terminalValues P x z t :=
    (atLevel t.1 _).trans (sol _ _ ((hu _).trans (ends t)))
  refine ⟨x,w,⟨?_,?_,?_,?_⟩,out,?_⟩
  · funext i
    have e := endVal (i,false)
    simp only [terminalValues,Bool.false_eq_true,↓reduceIte,add_zero] at e
    exact e
  · funext i
    exact endVal (i,true)
  · intro i l h
    exact (atLevel i l.castSucc).trans ((congrArg val h).trans (atLevel i l.succ).symm)
  · intro c l h
    apply (forbiddenPartitions_aux_read P hP.2 x z _ c).mpr
    exact (atLevel _ l).trans ((congrArg val h).trans (atLevel _ l).symm)
  rintro y v ⟨lo,hi,copy,read⟩ k hk
  let g := fun a : Fin (n+1) × Fin (m+1) ↦ v a.2.val a.1
  have equal := constant g (forbiddenPartitions_aux_grid g f copy
    (fun i l h ↦ (forbiddenPartitions_aux_read P hP.2 y z _ i).mp (read i l h)))
  have agree (t : Terminal (n+1)) :
      g (forbiddenPartitions_aux_end m t) = terminalValues P y z t := by
    rcases t with ⟨i,_|_⟩
    · simp only [g,forbiddenPartitions_aux_end,Bool.false_eq_true,↓reduceIte,Fin.val_zero,
        lo,terminalValues,add_zero]
      rfl
    · change v m i = _
      rw [hi]
      rfl
  have ysol : PartitionSystem P part y z := by
    intro a b h
    rw [← agree, ← agree]
    exact equal _ _ ((ends _).trans (h.trans (ends _).symm))
  obtain rfl := only y ysol
  funext i
  let a := (i, (⟨k,by omega⟩ : Fin (m+1)))
  have eq : f a = f (forbiddenPartitions_aux_end m (u (f a))) :=
    ((ends _).trans (hu _)).symm
  exact (equal _ _ eq).trans ((agree _).trans (atLevel i a.2).symm)

end GroupOptimization.DeltaModularIP
end
