import GroupOptimization.CongruencySubmodular.LatticeHomomorphisms
import GroupOptimization.CongruencySubmodular.TransversalWithTables

/-!
# Finite tables for the two applications of Theorem 6.1

After fixing the paid options, both restrictions have modular base labels
and totally ordered traces. Proposition C.4 gives chain lists for the traces.
Keep just the patterns attained by a member of the restricted family.
-/

noncomputable section

namespace GroupOptimization.Positive.Local.Menu

open Finset CongruencySubmodular CongruencySubmodular.Tables
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G] {d : ℕ}
variable {L : Finset (Finset V)} {F : Finset V → ℝ} {M : Menu V G ι d} {J : Finset ι}

private theorem chainList (hL : RingFamily L) {C : Finset V} (ho : Ordered L C) :
    ∃ xs : List V, Chain L xs ∧ ∀ X ∈ L, ∀ Y ∈ L,
      (X ∩ xs.toFinset).card = (Y ∩ xs.toFinset).card → X ∩ C = Y ∩ C := by
  let f (X : Finset V) := ((X ∩ C).card : ℤ)
  have h (X) (hx : X ∈ L) (Y) (hy : Y ∈ L) :
      f (X ∩ Y) = min (f X) (f Y) ∧ f (X ∪ Y) = max (f X) (f Y) := by
    have e : X ∩ Y ∩ C = (X ∩ C) ∩ (Y ∩ C) := by ext; simp
    unfold f
    rw [e, union_inter_distrib_right]
    rcases ho hx hy with a|a
    · have b : ((X ∩ C).card : ℤ) ≤ (Y ∩ C).card := by exact_mod_cast card_le_card a
      rw [inter_eq_left.mpr a, union_eq_right.mpr a, min_eq_left b, max_eq_right b]
      exact ⟨rfl,rfl⟩
    · have b : ((Y ∩ C).card : ℤ) ≤ (X ∩ C).card := by exact_mod_cast card_le_card a
      rw [inter_eq_right.mpr a, union_eq_left.mpr a, min_eq_right b, max_eq_left b]
      exact ⟨rfl,rfl⟩
  obtain ⟨xs,hxs,read⟩ := latticeHomomorphisms L f hL
    (fun X hx Y hy ↦ (h X hx Y hy).1) (fun X hx Y hy ↦ (h X hx Y hy).2)
  refine ⟨xs,hxs,fun X hx Y hy he ↦ ?_⟩
  have eq : (X ∩ C).card = (Y ∩ C).card := Int.ofNat_inj.mp (read X hx Y hy he)
  rcases ho hx hy with a|a
  · exact eq_of_subset_of_card_le a eq.ge
  · exact (eq_of_subset_of_card_le a eq.le).symm

def FiniteOffers (M : Menu V G ι d) (L : Finset (Finset V)) (J : Finset ι) : Prop :=
  ∀ X ∈ L, ∀ j ∈ J, {t | ∃ b, M.offer j X b t}.Finite

private theorem finiteTable (hL : RingFamily L) (h : M.Valid L J F)
    (hf : M.FiniteOffers L J) (j : J) :
    ∃ T : Table V G ℝ d, T.Valid L ∧ ∀ X ∈ L,
      (∃ row ∈ T.rows, row.lengths = T.pattern X ∧ row.defaultLabel = M.defaultLabel j X) ∧
      ∀ a, T.Offers X a ↔ M.offer j X a.1 a.2 := by
  choose xs hxs read using fun i ↦ chainList hL (h.ordered j j.property i)
  let pat (X : Finset V) := fun i ↦ (X ∩ (xs i).toFinset).card
  let R := L.image pat
  have repr (r : R) : ∃ X ∈ L, pat X = r.val := mem_image.mp r.property
  choose X hx eq using repr
  have fin (r : R) : {a : G × ℝ | M.offer j (X r) a.1 a.2}.Finite :=
    (Set.finite_univ.prod (hf _ (hx r) j j.property)).subset fun a ha ↦
      ⟨Set.mem_univ _,a.1,ha⟩
  let row (r : R) : Row G ℝ d := ⟨r.val,M.defaultLabel j (X r),(fin r).toFinset.toList⟩
  let T : Table V G ℝ d := ⟨xs,univ.toList.map row⟩
  have rep (Y) (hy : Y ∈ L) : ∃ r : R, r.val = pat Y :=
    ⟨⟨pat Y,mem_image_of_mem _ hy⟩,rfl⟩
  have mem (r : R) : row r ∈ T.rows := List.mem_map.mpr ⟨r,by simp,rfl⟩
  have depends (r : R) (Y) (hy : Y ∈ L) (e : r.val = pat Y) :=
    h.depends j j.property (hx r) hy (fun i ↦ read i _ (hx r) _ hy (congrFun ((eq r).trans e) i))
  refine ⟨T,⟨hxs,?_,?_,?_⟩,?_⟩
  · change ((univ.toList.map row).map Row.lengths).Nodup
    rw [List.map_map]
    exact (nodup_toList _).map (show Function.Injective (Row.lengths ∘ row) from
      fun _ _ he ↦ Subtype.ext he)
  · intro Y hy
    obtain ⟨r,hr⟩ := rep Y hy
    exact ⟨row r,mem r,hr⟩
  · intro a ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    constructor
    · intro i
      change r.val i ≤ (xs i).length
      rw [← eq r]
      exact (card_le_card inter_subset_right).trans (List.toFinset_card_le _)
    · intro b hb
      exact h.nonneg j j.property (hx r) ((fin r).mem_toFinset.mp (mem_toList.mp hb))
  intro Y hy
  obtain ⟨r,hr⟩ := rep Y hy
  refine ⟨⟨row r,mem r,hr,(depends r Y hy hr).1⟩,fun a ↦ ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,he,ha⟩
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hz
    rw [← (depends s Y hy he).2]
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.defaults j j.property (hx s)
    · exact (fin s).mem_toFinset.mp (mem_toList.mp ha)
  · intro ha
    rw [← (depends r Y hy hr).2] at ha
    exact ⟨row r,mem r,hr,List.mem_cons.mpr (.inr (mem_toList.mpr ((fin r).mem_toFinset.mpr ha)))⟩

private theorem activeSum {k : ℕ} (e : Fin k ≃ J) {A : Type*} [AddCommMonoid A] (f : ι → A) :
      ∑ i, f (e i) = ∑ j ∈ J, f j :=
    (Equiv.sum_comp e (fun j ↦ f j.val)).trans (sum_attach J f)

theorem finiteTransversal (hd : 1 ≤ d) {Z : Finset G}
    (hL : UnionInterClosed L) (h0 : ∅ ∈ L) (hs : RewardSupermodular L F)
    (hz : F ∅ = 0) (h : M.Valid L J F) (ht : M.total J ∅ = 0) (hZ : 0 ∈ Z)
    (ha : M.Safe L J F Z) (hf : M.FiniteOffers L J) :
    ∃ P : Finset V, P.card ≤ beta (Fintype.card G) d Z.card ∧ Meets L F P := by
  have ring : RingFamily L := ⟨fun _ hx _ hy ↦ hL.union hx hy, fun _ hx _ hy ↦ hL.inter hx hy⟩
  obtain ⟨g,_,hg⟩ := h.modular.represent hL h0 (fun _ _ ↦ empty_subset _)
  let e := (Fintype.equivFin J).symm
  choose T valid rows using fun i ↦ finiteTable ring h hf (e i)
  apply transversalWithTables G d hd V L ring h0 g (M.base ∅) T valid F _ hz _ Z hZ
  · refine ⟨fun i ↦ M.defaultLabel (e i) ∅,fun i ↦ ?_,?_⟩
    · obtain ⟨a,hm,he,hd⟩ := (rows i _ h0).1
      exact ⟨a,hm,by rw [he]; ext; simp [Table.pattern],hd⟩
    · rw [activeSum e (fun j ↦ M.defaultLabel j ∅)]
      exact ht
  · intro X hx w hw hp hm
    let v (j : ι) := if h : j ∈ J then w (e.symm ⟨j,h⟩) else (0,0)
    have ve (i) : v (e i) = w i := by simp [v,(e i).property]
    have hc : M.Choices J X (fun j ↦ (v j).1) (fun j ↦ (v j).2) := by
      intro j hj
      obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
      change M.offer j X (v j).1 (v j).2
      rw [← show (e i).val = j from congrArg Subtype.val hi, ve]
      exact (rows i X hx).2 _ |>.mp (hw i)
    have lab : M.value J X (fun j ↦ (v j).1) ∈ Z := by
      unfold value
      rw [← activeSum e (fun j ↦ (v j).1)]
      simp only [ve]
      simpa only [Tables.total,← hg _ hx,add_comm (M.base ∅),sub_add_cancel] using hm
    have hle := ha X hx _ _ hc lab
    rw [← activeSum e (fun j ↦ (v j).2)] at hle
    simp only [ve] at hle
    exact (not_lt_of_ge hle) (sub_pos.mp hp)
  · intro X Y hx hy
    simpa only [Pi.neg_apply, ← neg_add, neg_le_neg_iff] using hs hx hy
  · intro i X hx Y hy a b ha hb
    obtain ⟨u,v,r,s,hu,hv,lab,cost⟩ := h.uncross _ (e i).property hx hy
      (((rows i _ hx).2 a).mp ha) (((rows i _ hy).2 b).mp hb)
    exact ⟨(u,r),(v,s),((rows i _ (hL.inter hx hy)).2 _).mpr hu,
      ((rows i _ (hL.union hx hy)).2 _).mpr hv,lab,cost⟩

end GroupOptimization.Positive.Local.Menu
