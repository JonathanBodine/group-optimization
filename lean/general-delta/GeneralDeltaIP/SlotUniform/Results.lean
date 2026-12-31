import GeneralDeltaChallenges.SlotUniform
import GeneralDeltaIP.SlotPreserve.Results

/-! # Synchronizing copies of the same active bipartition -/

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset PathMarks
open scoped Classical

theorem ambiguity : Ambiguity := by
  rintro m α B y z p p' vy ⟨a,ha,b,hb,ne⟩ ⟨q,h⟩ ⟨q',h'⟩ diff
  have other : q ≠ q' := by
    rintro rfl
    have fixed (t) (ht : t ∈ B) : z t = q := by
      rcases h t ht with e|e
      · exact (h' t ht).resolve_left (e.symm ▸ diff)
      exact e
    exact ne ((fixed a ha).trans (fixed b hb).symm)
  have prop (t) (ht : t ∈ B) :
      (y t = p ∧ z t = q') ∨ (y t = p' ∧ z t = q) := by
    rcases h t ht with e|e
    · exact .inl ⟨e,(h' t ht).resolve_left (fun e' ↦ diff (e.symm.trans e'))⟩
    exact .inr ⟨(h' t ht).resolve_right (fun e' ↦ other (e.symm.trans e')),e⟩
  refine ⟨⟨vy,p,p',fun t ht ↦ (prop t ht).imp And.left And.left⟩,?_⟩
  intro i hi j hj
  rcases prop i hi with ⟨u,v⟩|⟨u,v⟩ <;> rcases prop j hj with ⟨w,t⟩|⟨w,t⟩ <;>
    simp [u,v,w,t,diff,diff.symm,other,other.symm]

variable {s m k : ℕ} {α : Type} {g : Fin m → Fin k} {x : Fin s → Fin m → α}
    {A : Finset (Fin k)} {B : Finset (Fin m)} {i : Fin s}

private theorem variation (hi : i ∈ occurs g x A) (ha : A.Nonempty) :
    varies (carrier g A) (x i) := by
  obtain ⟨u,hu⟩ := ha
  have hit : u ∈ active g (x i) := by rwa [(mem_filter.mp hi).2]
  obtain ⟨j,l,hj,hl,ne⟩ := (mem_filter.mp hit).2
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj.symm ▸ hu⟩,l,
    mem_filter.mpr ⟨mem_univ _,hl.symm ▸ hu⟩,ne⟩

private theorem aim_hits {y z : Fin m → α} {p : α} (var : varies B z)
    (aim : aimed B y z p) : ∃ j ∈ B, y j = p := by
  obtain ⟨a,ha,b,hb,ne⟩ := var
  obtain ⟨q,h⟩ := aim
  rcases h a ha with e|e
  · exact ⟨a,ha,e⟩
  exact ⟨b,hb,(h b hb).resolve_right (fun f ↦ ne (e.trans f.symm))⟩

private theorem carrier_positions (dir : directed g x) :
    ∃ f : Fin s → Fin m → Fin m, (∀ i j, x i j = x i (f i j)) ∧
      ∀ i j, (active g (x i)).Nonempty → f i j ∈ carrier g (active g (x i)) := by
  have pick (i j) : ∃ a, x i j = x i a ∧
      ((active g (x i)).Nonempty → a ∈ carrier g (active g (x i))) := by
    let A := active g (x i)
    have hi : i ∈ occurs g x A := mem_filter.mpr ⟨mem_univ _,rfl⟩
    by_cases ha : A.Nonempty
    · by_cases hj : g j ∈ A
      · exact ⟨j,rfl,fun _ ↦ mem_filter.mpr ⟨mem_univ _,hj⟩⟩
      rcases dir A ha ⟨i,hi⟩ _ hj with ⟨a,mem,eq⟩|⟨L,var,aim⟩
      · exact ⟨a,eq i hi j rfl,fun _ ↦ mem⟩
      obtain ⟨a,mem,eq⟩ := aim_hits var (aim i hi j rfl)
      exact ⟨a,eq.symm,fun _ ↦ mem⟩
    exact ⟨j,rfl,fun h ↦ (ha h).elim⟩
  choose f eq mem using pick
  exact ⟨f,eq,mem⟩

private structure Leaders (g : Fin m → Fin k) (x : Fin s → Fin m → α)
    (c : Fin s → Fin s) : Prop where
  active_eq : ∀ i, active g (x (c i)) = active g (x i)
  fixed : ∀ i, ¬ (active g (x (c i))).Nonempty → c i = i
  same : ∀ i, sameOn (carrier g (active g (x i))) (x (c i)) (x i)
  repeated : ∀ i j, i ≠ j → c i = c j →
    splitOn (carrier g (active g (x (c i)))) (x (c i))
  together : ∀ A, ∀ i ∈ occurs g x A, ∀ j ∈ occurs g x A,
    splitOn (carrier g A) (x i) → splitOn (carrier g A) (x j) →
    sameOn (carrier g A) (x i) (x j) → c i = c j

private theorem leaders (g : Fin m → Fin k) (x : Fin s → Fin m → α) :
    ∃ c, Leaders g x c := by
  let key := fun i ↦
    let A := active g (x i)
    let B := carrier g A
    (A, if splitOn B (x i) then none else some i, fun a b ↦ a ∈ B ∧ b ∈ B ∧ x i a = x i b)
  let q := Quotient.mk (Setoid.ker key)
  let c := fun i ↦ (q i).out
  have eq (i) : key (c i) = key i :=
    Quotient.exact (show q (c i) = q i from (q i).out_eq)
  have ae (i) : active g (x (c i)) = active g (x i) := congrArg Prod.fst (eq i)
  refine ⟨c,ae,?_,?_,?_,?_⟩
  · intro i ne
    have no : ¬ splitOn (carrier g (active g (x (c i)))) (x (c i)) := by
      rintro ⟨⟨a,ha,_⟩,_⟩
      exact ne ⟨_,(mem_filter.mp ha).2⟩
    have h := congrArg (fun t ↦ t.2.1) (eq i)
    simp only [key,ite_eq_right no] at h
    split at h
    · simp at h
    exact Option.some.inj h
  · intro i a ha b hb
    have h := congrArg (fun t ↦ t.2.2 a b) (eq i)
    simpa [key,ae,ha,hb] using h
  · intro i j ne same
    have h (l) := congrArg (fun t ↦ t.2.1) (eq l)
    by_contra no
    have hi := h i
    have hj := h j
    rw [← same] at hj
    simp only [key,ite_eq_right no] at hi hj
    split at hi <;> split at hj <;> simp_all only [reduceCtorEq,Option.some.injEq]
  intro A i hi j hj si sj same
  apply congrArg Quotient.out
  apply Quotient.sound
  change key i = key j
  simp only [key,(mem_filter.mp hi).2,(mem_filter.mp hj).2,ite_eq_left si,ite_eq_left sj]
  congr 2
  funext a b
  exact propext ⟨fun ⟨ha,hb,e⟩ ↦ ⟨ha,hb,(same a ha b hb).mp e⟩,
    fun ⟨ha,hb,e⟩ ↦ ⟨ha,hb,(same a ha b hb).mpr e⟩⟩

variable {c : Fin s → Fin s}

private theorem inactive {y : Fin m → α} {j l : Fin m}
    (off : g j ∉ active g y) (eq : g j = g l) : y j = y l := by
  by_contra ne
  exact off (mem_filter.mpr ⟨mem_univ _,j,l,rfl,eq.symm,ne⟩)

private theorem copy_positions (cov : compatible univ x) (dir : directed g x)
    (rep : Leaders g x c) :
    ∃ y, compatible univ y ∧ (∀ i, move g (x i) (y i)) ∧
      ∀ A, ∀ i ∈ occurs g x A, ∀ j, ∀ a ∈ carrier g A, x (c i) j = x (c i) a →
        y i j = x i a := by
  obtain ⟨f,eq,mem⟩ := carrier_positions dir
  let y := fun i j ↦ x i (f (c i) j)
  have send (i j a) (ha : a ∈ carrier g (active g (x i))) (e : x (c i) j = x (c i) a) :
      y i j = x i a := by
    have ne : (active g (x (c i))).Nonempty := by
      rw [rep.active_eq]
      exact ⟨_,(mem_filter.mp ha).2⟩
    have hf := mem (c i) j ne
    rw [rep.active_eq] at hf
    exact (rep.same i _ hf a ha).mp ((eq _ _).symm.trans e)
  have keep (i j) (hj : g j ∈ active g (x i)) : y i j = x i j :=
    send i j j (mem_filter.mpr ⟨mem_univ _,hj⟩) rfl
  have merge (i) : merges (x (c i)) (y i) := by
    intro j l h
    by_cases ne : (active g (x (c i))).Nonempty
    · have hl := mem (c i) l ne
      rw [rep.active_eq] at hl
      exact send _ _ _ hl (h.trans (eq _ _))
    have single : c i = i := rep.fixed i ne
    unfold y
    rw [single] at h ⊢
    exact (eq i j).symm.trans (h.trans (eq i l))
  refine ⟨y,?_,?_,?_⟩
  · intro i hi j hj ne
    obtain ⟨a,_,_⟩ := cov i hi j hj ne
    let : Nonempty α := ⟨a⟩
    apply preserve _ _ _ _ _ (merge i) (merge j)
    by_cases same : c i = c j
    · rw [← same]
      obtain ⟨⟨u,hu,_⟩,p,q,h⟩ := rep.repeated i j ne same
      have ha : (active g (x (c i))).Nonempty := ⟨_,(mem_filter.mp hu).2⟩
      exact ⟨p,q,fun l ↦ by rw [eq (c i) l]; exact h _ (mem _ _ ha)⟩
    exact cov _ (mem_univ _) _ (mem_univ _) same
  · intro i
    refine ⟨fun _ ↦ ⟨_,rfl⟩,keep i,fun j l e h ↦ ?_⟩
    by_cases hj : g j ∈ active g (x i)
    · rw [keep i j hj,keep i l (e ▸ hj),h]
    exact merge i j l (inactive (by rwa [rep.active_eq]) e)
  intro A i hi j a ha
  rw [← (mem_filter.mp hi).2] at ha
  exact send _ _ _ ha

private theorem points_iff {y z : Fin m → α} {a : Fin m} (var : varies B y) :
    pointsTo B (ker y) (ker z) a ↔ aimed B y z (y a) := by
  constructor
  · rintro ⟨q,_,h⟩
    exact ⟨z q,h⟩
  rintro ⟨w,h⟩
  have hit : ∃ q ∈ B, z q = w :=
    aim_hits var ⟨y a,fun j hj ↦ (h j hj).symm⟩
  obtain ⟨q,hq,eq⟩ := hit
  subst w
  exact ⟨q,hq,h⟩

private theorem chosen_point {y z : Fin m → α} {a : Fin m}
    (var : varies B y) (varZ : varies B z) (ha : a ∈ B) (aim : aimed B y z (y a))
    (d : Fin m) (force : splitOn B y → sameOn B y z → d ∈ B ∧ y a = y d) :
    y a = y (copies B (ker y) (ker z) d) := by
  let C := B.filter (pointsTo B (ker y) (ker z))
  have ne : C.Nonempty := ⟨a,mem_filter.mpr ⟨ha,(points_iff var).mpr aim⟩⟩
  let v := copies B (ker y) (ker z) d
  have mem : v ∈ C := by
    change (if d ∈ C then d else if h : C.Nonempty then C.min' h else d) ∈ C
    by_cases hd : d ∈ C
    · rwa [ite_eq_left hd]
    rw [ite_eq_right hd,dite_eq_left ne]
    exact min'_mem _ _
  by_contra bad
  have second : aimed B y z (y v) := (points_iff var).mp (mem_filter.mp mem).2
  obtain ⟨split,same⟩ := ambiguity var varZ aim second bad
  obtain ⟨hd,eq⟩ := force split same
  have h : d ∈ C := mem_filter.mpr ⟨hd,(points_iff var).mpr (eq ▸ aim)⟩
  unfold copies at bad
  rw [ite_eq_left h] at bad
  exact bad eq

theorem uniform : Uniform := by
  intro s m k α g x cov dir
  obtain ⟨c,rep⟩ := leaders g x
  obtain ⟨y,pair,moves,send⟩ := copy_positions cov dir rep
  refine ⟨y,pair,moves,?_⟩
  intro A ne occ u off
  let B := carrier g A
  have leader (i) (hi : i ∈ occurs g x A) : c i ∈ occurs g x A :=
    mem_filter.mpr ⟨mem_univ _,(rep.active_eq i).trans (mem_filter.mp hi).2⟩
  have agree (i) (hi : i ∈ occurs g x A) : sameOn B (x (c i)) (x i) := by
    have h := rep.same i
    rw [(mem_filter.mp hi).2] at h
    exact h
  rcases dir A ne occ u off with ⟨a,ha,eq⟩ | ⟨L,var,aim⟩
  · exact .inl ⟨a,ha,fun i hi j hj ↦ send A i hi j a ha (eq _ (leader i hi) j hj)⟩
  have real (i) (hi : i ∈ occurs g x A) (j) (hj : g j = u) :
      ∃ a ∈ B, x (c i) j = x (c i) a := by
    obtain ⟨a,ha,h⟩ := aim_hits var (aim _ (leader i hi) _ hj)
    exact ⟨a,ha,h.symm⟩
  let special := fun i ↦ splitOn B (x i) ∧ sameOn B (x i) (x L)
  have common : ∃ d ∈ B, ∀ i ∈ occurs g x A, special i →
      ∀ j, g j = u → x (c i) j = x (c i) d := by
    by_cases ex : ∃ i ∈ occurs g x A, special i ∧ ∃ j, g j = u
    · obtain ⟨i,hi,si,j,hj⟩ := ex
      obtain ⟨d,hd,h⟩ := real i hi j hj
      refine ⟨d,hd,fun l hl sl a ha ↦ ?_⟩
      have eq := rep.together A l hl i hi sl.1 si.1
        (fun t ht w hw ↦ (sl.2 t ht w hw).trans (si.2 t ht w hw).symm)
      rw [eq]
      have inactive_a : g a ∉ active g (x (c i)) := by
        rwa [(mem_filter.mp (leader i hi)).2,ha]
      exact (inactive inactive_a (ha.trans hj.symm)).trans h
    obtain ⟨d,hd,_⟩ := var
    exact ⟨d,hd,fun i hi si j hj ↦ (ex ⟨i,hi,si,j,hj⟩).elim⟩
  obtain ⟨d,hd,all⟩ := common
  refine .inr ⟨L,d,hd,?_⟩
  intro i hi j hj
  obtain ⟨a,ha,eq⟩ := real i hi j hj
  rw [send A i hi j a ha eq]
  have target : aimed B (x i) (x L) (x i a) := by
    obtain ⟨q,hq⟩ := aim _ (leader i hi) _ hj
    rw [eq] at hq
    exact ⟨q,fun t ht ↦ (hq t ht).imp_left (agree i hi t ht a ha).mp⟩
  refine chosen_point (variation hi ne) var ha target d (fun split same ↦ ⟨hd,?_⟩)
  exact (agree i hi a ha d hd).mp (eq.symm.trans (all i hi ⟨split,same⟩ j hj))

end GroupOptimization.GeneralDeltaIP.PathSlots
