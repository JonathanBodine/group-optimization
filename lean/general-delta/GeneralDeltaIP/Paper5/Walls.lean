module
public import GeneralDeltaChallenges.Paper5Walls
import all GroupOptimization.Digraph.FenceClosure
import all GroupOptimization.Wall.Quotient
import all GroupOptimization.EP.QuotientWallBridge
import GroupOptimization.Wall.Localization

/-! # Theorem 5.1 and Lemma 5.2

Contract each subdivided arc towards its head by attaching its interior to
the head bag. At an interior crossing the root is the outgoing nail.
For the quotient we use Paper II's construction, sharpening the accounting
for nonsingleton parts from s to s - 1.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open DirectedPaths LinkageWall BrambleWall RootedWall FenceClosure Finset
open scoped Classical

variable {V U : Type} {D : Digraph V} {H : Digraph U} {q : ℕ}

private theorem endpoint {P : DirWalk D} {x y : V} (h : P.HasArc x y) :
    D.Adj x y ∧ (y = P.finish ∨ y ∈ P.verts.tail.dropLast) := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp h
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
  simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  refine ⟨P.chain.getElem i (by omega), ?_⟩
  have h' : i < P.verts.tail.length := by rw [List.length_tail]; omega
  have v : P.verts[i+1] ∈ P.verts.tail := by simpa using List.getElem_mem h'
  have ne : P.verts.tail ≠ [] := List.ne_nil_of_mem v
  rw [← List.dropLast_append_getLast ne, List.mem_append, List.mem_singleton, List.getLast_tail] at v
  exact v.symm

private def bag (S : Subdivision H D) (j : U) : Set V :=
  {x | x = S.branch j ∨ ∃ (i : U) (e : H.Adj i j), x ∈ (S.arcPath e).verts.tail.dropLast}

private def subdivision (S : Subdivision H D) : InModel D H where
  bag := bag S
  root := S.branch
  mem _ := Or.inl rfl
  unique := by
    intro x i j hx hy
    rcases hx with rfl | ⟨a,e,he⟩ <;> rcases hy with h | ⟨b,f,hf⟩
    · exact S.branch.injective h
    · exact (S.avoidsBranch f i hf).elim
    · exact (S.avoidsBranch e j (h ▸ he)).elim
    · by_contra ne
      exact S.disjointInteriors e f (fun eq ↦ ne (congrArg Prod.snd eq)) he hf
  route := by
    intro i j e
    rw [← (S.endpoints e).1, ← (S.endpoints e).2]
    apply walkRoute (S.arcPath e).toDirWalk
    intro x y h _ _
    obtain ⟨adj,eq | inner⟩ := endpoint h
    · exact ⟨adj,Or.inl (eq.trans (S.endpoints e).2)⟩
    exact ⟨adj,Or.inr ⟨i,e,inner⟩⟩

private def crossings (q : ℕ) : InModel (CylindricalWall q) (CylindricalGrid q) where
  bag c := {x | x.1 = c}
  root := outNail
  mem _ := rfl
  unique := by intro x i j hx hy; exact Eq.trans (Eq.symm hx) hy
  route := by
    intro i j h
    have p : Route (CylindricalWall q) {x | x.1 = j} (outNail i) (inNail j) :=
      .single ⟨Or.inr ⟨h, rfl, rfl⟩, rfl⟩
    by_cases he : lastHalf j.1 = 0
    · have e : inNail j = outNail j := by
        unfold inNail outNail
        congr 1
        exact Fin.ext (by simp [he])
      rwa [e] at p
    have one : lastHalf j.1 = 1 := by unfold lastHalf at *; split <;> simp_all
    exact p.tail ⟨Or.inl ⟨rfl,by simp [inNail, outNail, one]⟩,rfl⟩

public theorem gridOfWall [Finite V] (S : WallSubdivision D q) :
    HasButterflyMinor D (CylindricalGrid q) :=
  ((subdivision S).comp (crossings q)).hasButterflyMinor (grid_loopless q)

public theorem cylindrical : Cylindrical := by
  intro q hq
  obtain ⟨a, _, pos, wall⟩ := GroupOptimization.Wall.threshold.{0}
  refine ⟨_, pos q, fun V _ _ G B ↦ wall q hq V G.val B, ?_⟩
  intro V _ _ G B hb ht
  obtain ⟨W⟩ := wall q hq V G.val B hb ht
  exact gridOfWall W

variable [Fintype V] [DecidableEq V] {ℬ : Finset (Finset V)} {k s b : ℕ}
  {Q : Finset V → Finset V}

/-- Refined version of Paper II's projected bramble estimate. -/
private theorem projectBound {P : Finset (Finset V)}
    (h : SimpleIsIntersectingBramble D ℬ) (hk : SimpleHittingNumberGe ℬ b) (ht : max 1 (s-1) * (k-1) + 1 ≤ b)
    (hq : Centers D ℬ s Q) (hf : FinalQuotient D Q s P) :
    ∃ ℱ, SimpleIsIntersectingBramble (quotientDigraph D P).val ℱ ∧ SimpleHittingNumberGe ℱ k := by
  let part : Parts P := hf.2.1
  let f (B : Finset V) := B.image (owner part)
  refine ⟨ℬ.image f,⟨?_,?_⟩,?_⟩
  · intro U hu
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hu
    exact strong_image part (h.1 _ hb)
  · intro U hu W hw
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hu
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hw
    obtain ⟨x,hx⟩ := h.2 _ hb _ hc
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    exact ⟨_,mem_inter.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩⟩
  · intro Y hit
    have charge (A : P) : ∃ X : Finset V, X.card ≤ max 1 (s-1) ∧
        ∀ B ∈ ℬ, (B ∩ A.val).Nonempty → (B ∩ X).Nonempty := by
      by_cases ha : 1 < A.val.card
      · obtain ⟨X,hx,_,hd⟩ := (hf.2.2.1 A).2 ha
        refine ⟨X,by omega,fun B hb hh ↦ not_disjoint_iff_nonempty_inter.mp fun hn ↦ ?_⟩
        obtain ⟨x,hx'⟩ := hh
        obtain ⟨hb',ha'⟩ := mem_inter.mp hx'
        exact disjoint_left.mp hd ha' ((hq X hx).2 _ hb hn hb')
      exact ⟨A.val,by omega,fun _ _ hh ↦ hh⟩
    choose X size use using charge
    have small : (Y.biUnion X).card ≤ Y.card * max 1 (s-1) :=
      card_biUnion_le_card_mul _ _ _ fun B _ ↦ size B
    have large : b ≤ (Y.biUnion X).card := by
      apply hk
      intro B hb
      obtain ⟨A,ha⟩ := hit _ (mem_image_of_mem f hb)
      obtain ⟨hm,hy⟩ := mem_inter.mp ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      obtain ⟨z,hz⟩ := use _ _ hb ⟨x,mem_inter.mpr ⟨hx,owner_mem part x⟩⟩
      obtain ⟨hz,hz'⟩ := mem_inter.mp hz
      exact ⟨z,mem_inter.mpr ⟨hz,mem_biUnion.mpr ⟨_,hy,hz'⟩⟩⟩
    rw [mul_comm] at small
    by_contra! lt
    have h := (large.trans small).trans (Nat.mul_le_mul_left _ (show Y.card ≤ k-1 by omega))
    omega

public theorem rooted : Rooted := by
  intro q s b t hs hq sb _ wall ht V _ _ D B hb order
  obtain ⟨Q,cent⟩ := centers hb order sb
  obtain ⟨P,hf⟩ := final_for_components (fun X hx ↦ (cent X hx).1)
  obtain ⟨A,br,large⟩ := projectBound hb order ht cent hf
  obtain ⟨S⟩ := wall _ (quotientDigraph D P) A br large
  obtain ⟨W,lift⟩ := lift_wall S hf.2.1 (fun B ↦ (hf.2.2.1 B).1)
  exact ⟨Q,cent,W,survives_lift (by omega) hf lift⟩

end GroupOptimization.GeneralDeltaIP.Paper.S5
