import GeneralDeltaChallenges.AstraRegularAssembly
import GeneralDeltaIP.PathClassChild.Results
import GeneralDeltaIP.PathAttach.Results
import GeneralDeltaIP.PathCubeReal.Results
import GeneralDeltaIP.BinaryAdvance.Basic
import GeneralDeltaIP.PathSize.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open PathCube PathPlacement BinaryCode PathTest
open scoped Classical

namespace Assembly

variable {r n k p : ℕ} {D A C : Mat r n} {P : Plan n k p}
    {B : Fin p → Finset (Fin r)} {X : Fin p → Finset (Bits r)}

/-- Identifying all roots suffices since the same parcel correction
may absorb even a change of route between two parts. -/
theorem Data.wedge (h : Data D A C P B X) (J : Finset (Fin p)) :
    ∃ Z, Shape (J.biUnion B) Z ∧ ∀ i ∈ J, X i ⊆ Z := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨{0},⟨by simp,?_,by simp [axes],by simp⟩,by simp⟩
    intro v hv
    rw [mem_singleton.mp hv]
    exact fun _ _ ↦ rfl
  | @insert i J hi ih =>
    obtain ⟨Z,tree,old⟩ := ih
    have dis : Disjoint (J.biUnion B) (B i) := by
      refine disjoint_left.mpr fun a ha ↦ ?_
      obtain ⟨j,hj,mem⟩ := mem_biUnion.mp ha
      exact disjoint_left.mp (h.apart j i (ne_of_mem_of_not_mem hj hi)) mem
    obtain ⟨all,_⟩ := attach_ok tree (h.tree i) dis 0 tree.root
    rw [biUnion_insert,union_comm]
    refine ⟨_,all,?_⟩
    intro j hj v hv
    rcases mem_insert.mp hj with rfl|m
    · exact mem_union_right _ (mem_image.mpr ⟨v,hv,add_zero _⟩)
    exact mem_union_left _ (old j m hv)

private theorem star (S : Finset (Fin r)) : Shape S (insert 0 (S.image oneBit)) := by
  refine ⟨by simp,?_,?_,(card_insert_le ..).trans (Nat.add_le_add_right card_image_le _)⟩
  · intro x hx i hi
    rcases mem_insert.mp hx with rfl | h
    · rfl
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    simp [oneBit,(ne_of_mem_of_not_mem hj hi).symm]
  intro i hi
  exact ⟨0,by simp,_,mem_insert_of_mem (mem_image_of_mem _ hi),sub_zero _⟩

theorem Data.build (h : Data D A C P B X) : solution D P (C - A) := by
  obtain ⟨W,localTree,incl⟩ := h.wedge univ
  let S := univ.biUnion B
  let Z := PathCube.attach W (insert 0 (Sᶜ.image oneBit)) 0
  have tree : Shape univ Z := by
    simpa [S,Z] using (attach_ok localTree (star Sᶜ) disjoint_compl_right 0 localTree.root).1
  have sub (i) (hi : i ∈ univ) : X i ⊆ Z := fun _ hv ↦ mem_union_left _ (incl i hi hv)
  have inside (j) (hj : j ∈ P.inner) : (C-A).col j = D.col j := by
    change C.col j - A.col j = _
    rw [(h.inside j hj).1,(h.inside j hj).2.1,sub_zero]
  refine ⟨(PathCube.realization _).mpr ⟨Z,tree,?_⟩,inside,?_⟩
  · intro j
    by_cases hj : j ∈ P.inner
    · rw [inside j hj]
      rcases (h.inside j hj).2.2 with eq | ⟨i,x,hx,y,hy,eq⟩
      · rw [eq]
        exact link_zero ⟨_,tree.root⟩
      exact ⟨_,sub _ (mem_univ i) hx,_,sub _ (mem_univ i) hy,eq⟩
    obtain ⟨a,c,_⟩ := h.flags j hj
    exact ⟨_,sub _ (mem_univ _) a,_,sub _ (mem_univ _) c,rfl⟩
  intro j l same
  change C.col j - A.col j - (C.col l - A.col l) = _
  rw [sub_sub_sub_comm,(h.paths j l same).1,(h.paths j l same).2,sub_eq_add_neg,minus]
  have dis := h.apart _ _ (h.flags j same.1).2.2
  funext i
  by_cases a : i ∈ B (P.left (P.group j))
  · simp [keep,a,disjoint_left.mp dis a]
  by_cases b : i ∈ B (P.right (P.group j))
  · simp [keep,a,b]
  have zero := h.domain j l same i (by simp [a,b])
  simp only [Pi.add_apply,keep,ite_eq_right a,ite_eq_right b,add_zero]
  exact zero.symm

open TrimodularIP.Margin TrimodularIP.Program Certificates

structure Request where
  r : ℕ
  n : ℕ
  A : Mat r n
  C : Mat r n

def Request.dim (u : Request) := u.r + u.n
def Request.input (u : Request) := src u.A u.C

theorem sourceTime : Time Request.dim (fun i ↦ size i.input) := by
  have nr : Time Request.dim Request.r := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have nc : Time Request.dim Request.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  exact PathSize.pair (SignTable.sourceTime (A := Request.C) nr nc)
    (PathSize.mat (A := Request.A) nr nc)

theorem subtract {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A C : ∀ i, Mat (r i) (n i)}
    (h : SP E (fun i ↦ src (A i) (C i))) :
    SP E (fun i ↦ SignTable.source (C i - A i)) := by
  refine h.fst.fst.both (h.fst.snd.fst.both (Q := fun _ _ ↦ True) ?_)
  refine h.snd.len.vec fun _ l j ↦ ?_
  exact BinaryCode.difference ((h.fst.snd.snd.pull l).get (i := fun i ↦ i.2) j)
    ((h.snd.pull l).get (i := fun i ↦ i.2) j)

end Assembly

open Astra.Regular.Assembly TrimodularIP.Margin TrimodularIP.Program Certificates

theorem assemblyBound : AssemblyBound := by
  have arg : Binary Request.input Request.input := Act.arg _ rfl
  have data := Binary.map arg.fst.fst arg fun _ h ↦ subtract (A := Request.A) (C := Request.C) h
  obtain ⟨y,exec,ok⟩ := Procedure.iff_binary.mp
    (graphicCode (A := fun i ↦ Request.C i - Request.A i) data)
  have words : Time Request.dim (fun u ↦ u.input.words) :=
    sourceTime.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make Request.dim Request.input words) y := exec.rescale sourceTime
  obtain ⟨q,a,b,run⟩ := Act.finish active ok
  refine ⟨q,a,b,?_⟩
  intro r n k p F D A C P B X V z near same h
  obtain ⟨t,v,steps,s,time,bits,reply⟩ := run ⟨r,n,A,C⟩
  refine ⟨t,v,steps,s,time,bits,?_⟩
  rcases PathClass.useGraph same h.build reply with ⟨_,bad⟩|⟨w,⟨m,u,v,dist,eq⟩,e⟩
  · rcases reply with ⟨no,_⟩|⟨_,_,_,yes⟩
    · obtain ⟨T,G,tree,eq⟩ := h.build.1
      refine (no ⟨_,G.tail,G.head,?_⟩).elim
      rw [← pathSpace T G tree,Binary.rowSpace,eq]
      rfl
    rw [bad] at yes
    cases yes
  exact ⟨w,⟨m,u,v,(Binary.codimSum_triangle _ (space F) _).trans
    (Nat.add_le_add near dist),eq⟩,e⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular
