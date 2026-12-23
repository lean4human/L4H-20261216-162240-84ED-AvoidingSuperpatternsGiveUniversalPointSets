import CrossingSoundness

namespace OrderFive

open UniversalSets

private theorem collinear_lineMap {a b c : Pt45} (different : a ≠ b)
    (area : orient a b c = 0) : ∃ t : ℝ, c = AffineMap.lineMap a b t := by
  have coordinates (t : ℝ) (hx : c 0 = t * (b 0 - a 0) + a 0)
      (hy : c 1 = t * (b 1 - a 1) + a 1) : c = AffineMap.lineMap a b t := by
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
    · exact hx
    · exact hy
  unfold orient at area
  by_cases nz : b 0 - a 0 = 0
  · have ny : b 1 - a 1 ≠ 0 := by
      intro yn
      apply different
      apply PiLp.ext
      intro i
      fin_cases i
      · exact (sub_eq_zero.mp nz).symm
      · exact (sub_eq_zero.mp yn).symm
    refine ⟨(c 1 - a 1) / (b 1 - a 1), coordinates _ ?_ ?_⟩
    · rw [nz, mul_zero, zero_add]
      have prod : (b 1 - a 1) * (c 0 - a 0) = 0 := by simpa only [nz, zero_mul, zero_sub, neg_eq_zero] using area
      exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left ny)
    · field_simp
      ring
  · refine ⟨(c 0 - a 0) / (b 0 - a 0), coordinates _ ?_ ?_⟩
    · field_simp
      ring
    · apply (mul_right_inj' nz).mp
      field_simp
      nlinarith only [area]

private theorem on_one_segment {a b c : Pt45}
    (different : a ≠ b) (area : orient a b c = 0) :
    c ∈ segment ℝ a b ∨ b ∈ segment ℝ a c ∨ a ∈ segment ℝ b c := by
  obtain ⟨t, ht⟩ := collinear_lineMap different area
  by_cases small : t < 0
  · right
    right
    have den : 0 < 1 - t := by linarith
    have parameter : (1 - t)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨(inv_pos.mpr den).le, ?_⟩
      rw [inv_eq_one_div, div_le_iff₀ den]
      linarith
    have point : AffineMap.lineMap b c (1 - t)⁻¹ = a := by
      rw [ht]
      apply PiLp.ext
      intro i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [← point]
    exact lineMap_mem_segment ℝ b c parameter
  · by_cases large : 1 < t
    · right
      left
      have pos : 0 < t := by linarith
      have parameter : t⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨(inv_pos.mpr pos).le, ?_⟩
        rw [inv_eq_one_div, div_le_iff₀ pos]
        simpa using large.le
      have point : AffineMap.lineMap a c t⁻¹ = b := by
        rw [ht]
        apply PiLp.ext
        intro i
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [← point]
      exact lineMap_mem_segment ℝ a c parameter
    · exact Or.inl (ht ▸ lineMap_mem_segment ℝ a b ⟨le_of_not_gt small, le_of_not_gt large⟩)

theorem no_collinear_triple_in_complete_strict_drawing {n : ℕ}
    {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (strict : Strict45 G p) (complete : ∀ u v, u ≠ v → G.Adj u v)
    {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    orient (p a) (p b) (p c) ≠ 0 := by
  intro zero
  rcases on_one_segment (strict.1.1.ne ab) zero with h | h | h
  · exact (strict.2 a b (complete a b ab) c h).elim ac.symm bc.symm
  · exact (strict.2 a c (complete a c ac) b h).elim ab.symm bc
  · exact (strict.2 b c (complete b c bc) a h).elim ab ac

end OrderFive

#print axioms OrderFive.no_collinear_triple_in_complete_strict_drawing
