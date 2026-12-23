import Target
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Card

namespace SuperpatternLength

/-- The increasing and decreasing patterns meet in at most one host position. -/
theorem twice_size_le_host_add_one {k m : ℕ} {host : Equiv.Perm (Fin m)}
    (contains : super45 k host) : 2 * k ≤ m + 1 := by
  have increasingAvoids : avoids45 (Equiv.refl (Fin k)) := by
    intro i j _ ij _ forbidden
    exact (not_lt_of_ge ij.le) forbidden.1
  have decreasingAvoids : avoids45 (@Fin.revPerm k) := by
    intro i j l ij jl forbidden
    have li : l.rev < i.rev := Fin.rev_lt_rev.mpr (ij.trans jl)
    exact (not_lt_of_ge li.le) forbidden.2
  obtain ⟨inc, incMono, incOrder⟩ := contains (Equiv.refl _) increasingAvoids
  obtain ⟨dec, decMono, decOrder⟩ := contains Fin.revPerm decreasingAvoids
  let increasingPositions := Finset.univ.map (⟨inc, incMono.injective⟩ : Fin k ↪ Fin m)
  let decreasingPositions := Finset.univ.map (⟨dec, decMono.injective⟩ : Fin k ↪ Fin m)
  have separates {x y : Fin m} (xIn : x ∈ increasingPositions ∩ decreasingPositions)
      (yIn : y ∈ increasingPositions ∩ decreasingPositions) (xy : x < y) : False := by
    obtain ⟨xInc, xDec⟩ := Finset.mem_inter.mp xIn
    obtain ⟨yInc, yDec⟩ := Finset.mem_inter.mp yIn
    obtain ⟨i, _, (hi : inc i = x)⟩ := Finset.mem_map.mp xInc
    obtain ⟨j, _, (hj : inc j = y)⟩ := Finset.mem_map.mp yInc
    obtain ⟨a, _, (ha : dec a = x)⟩ := Finset.mem_map.mp xDec
    obtain ⟨b, _, (hb : dec b = y)⟩ := Finset.mem_map.mp yDec
    have ij : i < j := incMono.lt_iff_lt.mp (by simpa only [hi, hj] using xy)
    have ab : a < b := decMono.lt_iff_lt.mp (by simpa only [ha, hb] using xy)
    have rise : host x < host y := by
      simpa only [hi, hj] using (incOrder i j).mp ij
    have fall : host y < host x := by
      simpa only [hb, ha] using (decOrder b a).mp (Fin.rev_lt_rev.mpr ab)
    exact (not_lt_of_ge fall.le) rise
  have shared : (increasingPositions ∩ decreasingPositions).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x xIn y yIn
    rcases lt_trichotomy x y with xy | equal | yx
    · exact (separates xIn yIn xy).elim
    · exact equal
    · exact (separates yIn xIn yx).elim
  have unionBound : (increasingPositions ∪ decreasingPositions).card ≤ m := by
    simpa using (increasingPositions ∪ decreasingPositions).card_le_univ
  have counted := Finset.card_union_add_card_inter increasingPositions decreasingPositions
  have incSize : increasingPositions.card = k := by simp [increasingPositions]
  have decSize : decreasingPositions.card = k := by simp [decreasingPositions]
  omega

theorem point_budget_lower_bound {n m : ℕ} {host : Equiv.Perm (Fin m)}
    (contains : super45 (n - 3) host) : 2 * n - 4 ≤ m + 3 := by
  have bound := twice_size_le_host_add_one contains
  omega

end SuperpatternLength

#print axioms SuperpatternLength.twice_size_le_host_add_one

#print axioms SuperpatternLength.point_budget_lower_bound
