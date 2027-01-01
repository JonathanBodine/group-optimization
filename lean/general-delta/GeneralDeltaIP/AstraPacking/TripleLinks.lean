import GeneralDeltaIP.AstraPacking.Slots
import GeneralDeltaIP.Paper2.TUTrees

/-! # Ordered disjoint triples in a collection of bags -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Joins
open Matrix Finset StarRefinement LaminarTrees Paper.S2.Assembly
open scoped Classical

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
  {n : ℕ} {o : Output} {s : Finset (Index o)}

open private label_at_end key_owner from GroupOptimization.TU.StarRefinement

variable {T : Links o s → Triple (Slot o s)}

theorem info (j : Links o s) :
    j.val ∈ o.tree.links ∧ j.val.keys.length = 3 ∧ ∃ i : ↥s, j.val.incident (bag o i.val).id := by
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp j.property
  obtain ⟨v,z,k⟩ := mem_filter.mp m
  exact ⟨List.mem_toFinset.mp v,k,⟨i,hi⟩,z⟩

theorem enumerate (h : Valid o n) (s : Finset (Index o)) :
    ∃ T : Links o s → Triple (Slot o s), Ordered T := by
  have choice (j : Links o s) :
      ∃ t : Triple (Slot o s), j.val.keys = [t.a.val,t.b.val,t.c.val] := by
    obtain ⟨m,len,i,endpt⟩ := info j
    have nd := (List.nodup_flatMap.mp h.proper.2.1.2.2.1).1 j.val m
    have lift (e : ℕ) (u : e ∈ j.val.keys) : e ∈ labels o s := by
      obtain ⟨k,rfl⟩ := h.slot i.val m endpt u
      exact (column o s i k).property
    obtain ⟨a,b,c,e⟩ : ∃ a b c, j.val.keys = [a,b,c] := by
      match w : j.val.keys with
      | [a,b,c] => exact ⟨a,b,c,rfl⟩
      | [] | [_] | [_,_] | _::_::_::_::_ => simp [w] at len
    simp [e] at nd
    exact ⟨⟨⟨a,lift a (by simp [e])⟩,⟨b,lift b (by simp [e])⟩,⟨c,lift c (by simp [e])⟩,
      fun f ↦ nd.1.1 (congrArg Subtype.val f), fun f ↦ nd.1.2 (congrArg Subtype.val f),
      fun f ↦ nd.2 (congrArg Subtype.val f)⟩,e⟩
  choose T hT using choice
  exact ⟨T,hT⟩

theorem Ordered.at_slot (ord : Ordered T) (j : Links o s) (e : Slot o s) :
    (T j).has e ↔ e.val ∈ j.val.keys := by
  rw [ord j]
  simp only [Triple.has,List.mem_cons,List.not_mem_nil,or_false]
  exact or_congr Subtype.ext_iff (or_congr Subtype.ext_iff Subtype.ext_iff)

theorem Ordered.separate (ord : Ordered T) (h : Valid o n) : Triple.Separate T :=
  fun e i j a b ↦ Subtype.ext (key_owner h.proper.2.1.2.2.1 (info i).1 (info j).1
    ((ord.at_slot i e).mp a) ((ord.at_slot j e).mp b))

theorem Ordered.inc (ord : Ordered T) (h : Valid o n) (j : Links o s)
    (i : ↥s) (k : Fin (bag o i.val).edges) (e : (T j).has (column o s i k)) :
    j.val.incident (bag o i.val).id :=
  label_at_end h.proper.2.1 (bag_mem _ _) (info j).1
    (show (bag o i.val).label k ∈ j.val.keys from (ord.at_slot _ _).mp e) ⟨k,rfl⟩

end GroupOptimization.GeneralDeltaIP.AstraPacking.Joins