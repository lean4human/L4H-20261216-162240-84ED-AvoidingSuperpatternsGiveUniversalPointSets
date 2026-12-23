import Target
import Mathlib.Tactic

namespace UniversalSets

def orient (a b c : Pt45) : ℝ :=
  (b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0)

private theorem zero_parameter {u v : ℝ} (opposite : u*v < 0) :
    u-v ≠ 0 ∧ 0 < u/(u-v) ∧ u/(u-v) < 1 := by
  rcases mul_neg_iff.mp opposite with ⟨uPositive, vNegative⟩ | ⟨uNegative, vPositive⟩
  · have diff : 0 < u-v := by linarith
    exact ⟨diff.ne', div_pos uPositive diff, (div_lt_iff₀ diff).2 (by linarith)⟩
  · have diff : u-v < 0 := by linarith
    exact ⟨diff.ne, div_pos_of_neg_of_neg uNegative diff, (div_lt_iff_of_neg diff).2 (by linarith)⟩

/-- Mutual strict opposite-side tests force a point on both segments. -/
theorem segments_cross_of_opposite_signs {a b c d : Pt45}
    (acrossAB : orient a b c * orient a b d < 0)
    (acrossCD : orient c d a * orient c d b < 0) :
    ∃ w, w ∈ segment ℝ a b ∧ w ∈ segment ℝ c d := by
  have ⟨cdNonzero, cdPos, cdOne⟩ := zero_parameter acrossAB
  have ⟨abNonzero, abPos, abOne⟩ := zero_parameter acrossCD
  let s := orient a b c / (orient a b c - orient a b d)
  let t := orient c d a / (orient c d a - orient c d b)
  have equal : AffineMap.lineMap a b t = AffineMap.lineMap c d s := by
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      dsimp [s,t] <;> field_simp <;> simp only [orient] <;> ring
  refine ⟨AffineMap.lineMap a b t, lineMap_mem_segment ℝ a b ⟨abPos.le, abOne.le⟩, ?_⟩
  rw [equal]
  exact lineMap_mem_segment ℝ c d ⟨cdPos.le, cdOne.le⟩

/-- A crossing of edges on four different vertices contradicts a drawing
satisfying the frozen segment-intersection condition. -/
theorem drawing_rejects_opposite_signs {n : ℕ} {G : SimpleGraph (Fin n)}
    {p : Fin n → Pt45} (drawing : Drawing45 G p) {a b c d : Fin n}
    (edgeAB : G.Adj a b) (edgeCD : G.Adj c d) (different : s(a,b) ≠ s(c,d))
    (noCommon : Disjoint ({a,b} : Set (Fin n)) {c,d})
    (acrossAB : orient (p a) (p b) (p c) * orient (p a) (p b) (p d) < 0)
    (acrossCD : orient (p c) (p d) (p a) * orient (p c) (p d) (p b) < 0) : False := by
  obtain ⟨w, onAB, onCD⟩ := segments_cross_of_opposite_signs acrossAB acrossCD
  obtain ⟨vertex, inBoth, _⟩ := drawing.2 a b c d edgeAB edgeCD different ⟨onAB,onCD⟩
  exact Set.disjoint_left.mp noCommon inBoth.1 inBoth.2

private theorem opposite_of_unequal_positive_bits {u v : ℝ} {left right : Bool}
    (uNonzero : u ≠ 0) (vNonzero : v ≠ 0)
    (leftCorrect : left = true ↔ 0 < u) (rightCorrect : right = true ↔ 0 < v)
    (unequal : left ≠ right) : u*v < 0 := by
  cases left <;> cases right
  · exact (unequal rfl).elim
  · have uNonpositive : u ≤ 0 := le_of_not_gt fun positive => by
      have impossible := leftCorrect.mpr positive
      contradiction
    exact mul_neg_of_neg_of_pos (lt_of_le_of_ne uNonpositive uNonzero)
      (rightCorrect.mp rfl)
  · have vNonpositive : v ≤ 0 := le_of_not_gt fun positive => by
      have impossible := rightCorrect.mpr positive
      contradiction
    exact mul_neg_of_pos_of_neg (leftCorrect.mp rfl)
      (lt_of_le_of_ne vNonpositive vNonzero)
  · exact (unequal rfl).elim

theorem drawing_rejects_orientation_bits {n : ℕ} {G : SimpleGraph (Fin n)}
    {p : Fin n → Pt45} (drawing : Drawing45 G p) {a b c d : Fin n}
    (edgeAB : G.Adj a b) (edgeCD : G.Adj c d) (different : s(a,b) ≠ s(c,d))
    (noCommon : Disjoint ({a,b} : Set (Fin n)) {c,d})
    (bit : Fin n → Fin n → Fin n → Bool)
    (correct : ∀ i j k, bit i j k = true ↔ 0 < orient (p i) (p j) (p k))
    (nonzeroAB : orient (p a) (p b) (p c) ≠ 0 ∧ orient (p a) (p b) (p d) ≠ 0)
    (nonzeroCD : orient (p c) (p d) (p a) ≠ 0 ∧ orient (p c) (p d) (p b) ≠ 0)
    (unequalAB : bit a b c ≠ bit a b d) (unequalCD : bit c d a ≠ bit c d b) : False := by
  apply drawing_rejects_opposite_signs drawing edgeAB edgeCD different noCommon
  · exact opposite_of_unequal_positive_bits nonzeroAB.1 nonzeroAB.2
      (correct a b c) (correct a b d) unequalAB
  · exact opposite_of_unequal_positive_bits nonzeroCD.1 nonzeroCD.2
      (correct c d a) (correct c d b) unequalCD

end UniversalSets

#print axioms UniversalSets.segments_cross_of_opposite_signs
#print axioms UniversalSets.drawing_rejects_opposite_signs

#print axioms UniversalSets.drawing_rejects_orientation_bits
