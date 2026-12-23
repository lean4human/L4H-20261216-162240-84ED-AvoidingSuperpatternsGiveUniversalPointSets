import CrossingSoundness

namespace OrderFive

open UniversalSets

private theorem orient_cycle (a b c : Pt45) : orient a b c = orient b c a := by
  unfold orient
  ring

private theorem orient_flip (a b c : Pt45) : orient a c b = -orient a b c := by
  unfold orient
  ring

private theorem with_sorted_triple {G : SimpleGraph (Fin 5)} {p : Fin 5 → Pt45}
    (drawn : Drawing45 G p) (complete : ∀ u v, u ≠ v → G.Adj u v)
    (a b c : Fin 5) (aPositive : 0 < a) (ab : a < b) (bc : b < c)
    (pab : 0 < orient (p 0) (p a) (p b))
    (pac : 0 < orient (p 0) (p a) (p c))
    (pbc : 0 < orient (p 0) (p b) (p c))
    (noncollinear : orient (p a) (p b) (p c) ≠ 0) :
    orient (p a) (p b) (p c) < 0 := by
  by_contra! nonnegative
  have positive : 0 < orient (p a) (p b) (p c) :=
    lt_of_le_of_ne nonnegative (Ne.symm noncollinear)
  have sep₀ : orient (p 0) (p b) (p a) * orient (p 0) (p b) (p c) < 0 := by
    rw [orient_flip (p 0) (p a) (p b)]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos pab) pbc
  have sep₁ : orient (p a) (p c) (p 0) * orient (p a) (p c) (p b) < 0 := by
    rw [← orient_cycle (p 0) (p a) (p c), orient_flip (p a) (p b) (p c)]
    exact mul_neg_of_pos_of_neg pac (neg_neg_of_pos positive)
  have zeroNotC := (aPositive.trans (ab.trans bc)).ne
  have shared : Disjoint ({0,b} : Set (Fin 5)) {a,c} := by
    rw [Set.disjoint_left]
    intro i left right
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at left right
    rcases left with eq | eq <;> subst i
    · exact right.elim aPositive.ne zeroNotC
    · exact right.elim ab.ne' bc.ne
  have different : s((0 : Fin 5),b) ≠ s(a,c) := by
    intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact aPositive.ne h.1
    · exact zeroNotC h.1
  exact drawing_rejects_opposite_signs drawn (complete _ _ (aPositive.trans ab).ne)
    (complete _ _ (ab.trans bc).ne) different shared sep₀ sep₁

/-- A crossing is forced in a complete drawing whenever the four sites
other than the pivot form a consistently ordered open fan. -/
theorem complete_graph_cannot_draw_ordered_fan {G : SimpleGraph (Fin 5)} {p : Fin 5 → Pt45}
    (drawn : Drawing45 G p) (complete : ∀ u v, u ≠ v → G.Adj u v)
    (fan : ∀ a b : Fin 5, 0 < a → a < b → 0 < orient (p 0) (p a) (p b))
    (noncollinear : ∀ a b c : Fin 5, 0 < a → a < b → b < c →
      orient (p a) (p b) (p c) ≠ 0) : False := by
  have negative (a b c : Fin 5) (aPositive : 0 < a) (ab : a < b) (bc : b < c) :=
    with_sorted_triple drawn complete a b c aPositive ab bc
      (fan a b aPositive ab) (fan a c aPositive (ab.trans bc)) (fan b c (aPositive.trans ab) bc)
      (noncollinear a b c aPositive ab bc)
  have n123 := negative 1 2 3 (by decide) (by decide) (by decide)
  have n134 := negative 1 3 4 (by decide) (by decide) (by decide)
  have n124 := negative 1 2 4 (by decide) (by decide) (by decide)
  have n234 := negative 2 3 4 (by decide) (by decide) (by decide)
  have across13 : orient (p 1) (p 3) (p 2) * orient (p 1) (p 3) (p 4) < 0 := by
    rw [orient_flip (p 1) (p 2) (p 3)]
    exact mul_neg_of_pos_of_neg (neg_pos_of_neg n123) n134
  have across24 : orient (p 2) (p 4) (p 1) * orient (p 2) (p 4) (p 3) < 0 := by
    rw [← orient_cycle (p 1) (p 2) (p 4), orient_flip (p 2) (p 3) (p 4)]
    exact mul_neg_of_neg_of_pos n124 (neg_pos_of_neg n234)
  have different : s((1 : Fin 5),3) ≠ s(2,4) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with h | h
    · exact (by decide : (1 : Fin 5) ≠ 2) h.1
    · exact (by decide : (1 : Fin 5) ≠ 4) h.1
  have shared : Disjoint ({1,3} : Set (Fin 5)) {2,4} := by
    simp [Set.disjoint_left, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact drawing_rejects_opposite_signs drawn (complete 1 3 (by decide)) (complete 2 4 (by decide))
    different shared across13 across24

end OrderFive

#print axioms OrderFive.complete_graph_cannot_draw_ordered_fan
