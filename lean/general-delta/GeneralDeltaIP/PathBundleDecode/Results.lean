import GeneralDeltaChallenges.PathBundle
import GeneralDeltaIP.PathPositions.Results
import GeneralDeltaIP.PathTwigCommon.Results
import GeneralDeltaIP.PathTwigGrow.Results
import GeneralDeltaIP.PathTwigTrim.Results
import GeneralDeltaIP.PathAttach.Results

/-! # Recovering the common endpoints from the extra tree edges -/

namespace GroupOptimization.GeneralDeltaIP.PathBundle

open Finset PathCube

theorem decode : Decode := by
  intro r n m d U Z c T P tree eq
  obtain ⟨shape,edges,cols⟩ := positions T P tree
  rw [eq] at cols
  have mem (v) : position T v ∈ nodes T := mem_image_of_mem _ (mem_univ v)
  have links (j) : link (nodes T) ((combined U Z c).col j) :=
    ⟨_,mem _,_,mem _,cols j⟩
  change ∀ j, link (nodes T) (Fin.append (fun j ↦ grow (U.col j) d)
    (Fin.append (fun j ↦ grow (Z.col j) d)
      (fun j ↦ grow (Z.col j) d + oneBit ((c j).natAdd r))) j) at links
  refine ⟨(nodes T).image (cut (r := r) (d := d)),trim_ok shape,?_,?_,?_⟩
  · intro j
    have h := links (j.castAdd (m+m))
    rw [Fin.append_left] at h
    obtain ⟨x,hx,y,hy,hxy⟩ := h
    refine ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,?_⟩
    change cut (r := r) (d := d) (y-x) = _
    rw [hxy,cut_grow]
  · exact fun i ↦ mem_image_of_mem _ (mem (T.tail (i.natAdd r)))
  intro j
  have first := links ((j.castAdd m).natAdd n)
  have second := links ((j.natAdd m).natAdd n)
  rw [Fin.append_right,Fin.append_left] at first
  rw [Fin.append_right,Fin.append_right] at second
  have off : (c j).natAdd r ∉ old r d := by
    intro h
    obtain ⟨i,_,bad⟩ := mem_image.mp h
    have e : i.val = r + (c j).val := congrArg Fin.val bad
    omega
  have atBase := common shape (subset_univ (old r d)) _ (mem_univ _) off
    _ (mem _) _ (mem _) (edges _) _ (grow_supported (Z.col j) d) first second
  obtain ⟨x,hx,proj⟩ := mem_image.mp atBase
  refine mem_image.mpr ⟨x,hx,?_⟩
  rw [keep_old,keep_old] at proj
  have h := congrArg (cut (r := r) (d := d)) proj
  rw [cut_grow] at h
  rw [h,anchors]
  change cut (r := r) (d := d) (grow _ d) + cut (r := r) (d := d) (grow _ d) = _
  rw [cut_grow,cut_grow]

end GroupOptimization.GeneralDeltaIP.PathBundle
