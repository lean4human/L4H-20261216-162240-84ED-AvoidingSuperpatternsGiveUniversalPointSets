import NoCollinearTriple
import Mathlib.Data.Finset.Sort

namespace OrderFive

open UniversalSets

private def sweep (r : ℝ) (a : Pt45) : ℝ := a 0 + r * a 1

private theorem exists_injective_sweep (p : Fin 5 → Pt45) (injective : Function.Injective p) :
    ∃ r : ℝ, Function.Injective (fun i => sweep r (p i)) := by
  classical
  let forbidden := (Finset.univ : Finset (Fin 5 × Fin 5)).image
    fun (i,j) => (p j 0 - p i 0) / (p i 1 - p j 1)
  obtain ⟨r, outside⟩ := Infinite.exists_notMem_finset forbidden
  refine ⟨r, fun i j eq => ?_⟩
  by_cases equalY : p i 1 = p j 1
  · apply injective
    apply PiLp.ext
    intro k
    fin_cases k
    · change p i 0 + r * p i 1 = p j 0 + r * p j 1 at eq
      rw [equalY] at eq
      change p i 0 = p j 0
      linarith only [eq]
    · exact equalY
  · exfalso
    apply outside
    refine Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, ?_⟩
    change (p j 0 - p i 0) / (p i 1 - p j 1) = r
    apply (div_eq_iff (sub_ne_zero.mpr equalY)).mpr
    unfold sweep at eq
    linarith only [eq]

private theorem area_projected (r : ℝ) (a b c : Pt45) :
    orient a b c = (sweep r b - sweep r a) * (c 1 - a 1) -
      (sweep r c - sweep r a) * (b 1 - a 1) := by
  unfold orient sweep
  ring

/-- A strict complete drawing has a reindexing with an extreme pivot
and a consistent orientation around that pivot. -/
theorem exists_ordered_fan {G : SimpleGraph (Fin 5)} {p : Fin 5 → Pt45}
    (strict : Strict45 G p) (complete : ∀ u v, u ≠ v → G.Adj u v) :
    ∃ labels : Fin 5 → Fin 5, Function.Injective labels ∧
      ∀ a b : Fin 5, 0 < a → a < b →
        0 < orient (p (labels 0)) (p (labels a)) (p (labels b)) := by
  classical
  obtain ⟨r, distinct⟩ := exists_injective_sweep p strict.1.1
  obtain ⟨pivot, _, least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 5))
    (fun i => sweep r (p i)) Finset.univ_nonempty
  let width (i : Fin 5) := sweep r (p i) - sweep r (p pivot)
  let height (i : Fin 5) := p i 1 - p pivot 1
  let slope (i : {i : Fin 5 // i ≠ pivot}) := height i / width i
  have widthPos (i : {i : Fin 5 // i ≠ pivot}) : 0 < width i :=
    sub_pos.mpr (lt_of_le_of_ne (least i (Finset.mem_univ _)) (fun eq => i.2 (distinct eq.symm)))
  have orient_eq (i j : {i : Fin 5 // i ≠ pivot}) :
      orient (p pivot) (p i) (p j) = width i * height j - width j * height i := by
    exact area_projected r (p pivot) (p i) (p j)
  have sortInjective : Function.Injective slope := by
    intro i j equal
    by_contra distinctSub
    have ij : (i : Fin 5) ≠ j := fun h => distinctSub (Subtype.ext h)
    have area := no_collinear_triple_in_complete_strict_drawing strict complete i.2.symm j.2.symm ij
    apply area
    rw [orient_eq]
    change height i / width i = height j / width j at equal
    have cross := (div_eq_div_iff (widthPos i).ne' (widthPos j).ne').mp equal
    linarith only [cross]
  let values := (Finset.univ : Finset {i : Fin 5 // i ≠ pivot}).image slope
  have count : values.card = 4 := by
    rw [Finset.card_image_of_injective _ sortInjective, Finset.card_univ]
    simp
  let embed (i : {i : Fin 5 // i ≠ pivot}) : values :=
    ⟨slope i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let swap := Equiv.ofBijective embed
    ⟨fun _ _ eq => sortInjective (congrArg Subtype.val eq), by
      intro x
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.2
      exact ⟨i, Subtype.ext hi⟩⟩
  let ordered (k : Fin 4) := swap.symm (values.orderIsoOfFin count k)
  let labels : Fin 5 → Fin 5 := Fin.cases pivot (fun k => (ordered k).val)
  have labelsDistinct : Function.Injective labels := by
    intro i j eq
    induction i using Fin.cases <;> induction j using Fin.cases
    · rfl
    · exact ((ordered _).2 eq.symm).elim
    · exact ((ordered _).2 eq).elim
    · have subEq := Subtype.ext (show (ordered _).val = (ordered _).val from eq)
      exact congrArg Fin.succ ((values.orderIsoOfFin count).injective (swap.symm.injective subEq))
  have increasing : StrictMono (fun k : Fin 4 => slope (ordered k)) := by
    intro i j less
    change ((embed (ordered i) : values) : ℝ) < ((embed (ordered j) : values) : ℝ)
    change (((swap (swap.symm (values.orderIsoOfFin count i))) : values) : ℝ) <
      (((swap (swap.symm (values.orderIsoOfFin count j))) : values) : ℝ)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (values.orderIsoOfFin count).strictMono less
  refine ⟨labels, labelsDistinct, ?_⟩
  intro a b aPos ab
  obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.mpr aPos.ne'
  obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr (aPos.trans ab).ne'
  change 0 < orient (p pivot) (p (ordered a')) (p (ordered b'))
  rw [orient_eq]
  have less := increasing (show a' < b' from Fin.succ_lt_succ_iff.mp ab)
  change height (ordered a') / width (ordered a') < height (ordered b') / width (ordered b') at less
  have cross := (div_lt_div_iff₀ (widthPos _) (widthPos _)).mp less
  linarith only [cross]

end OrderFive

#print axioms OrderFive.exists_ordered_fan
