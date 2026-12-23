import CrossingSoundness
import Mathlib.Data.Fin.VecNotation

namespace SixSites

open UniversalSets

private theorem segment_parameter {a b z : Pt45} (member : z ∈ segment ℝ a b) :
    ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧ z = AffineMap.lineMap a b t := by
  obtain ⟨s,t,hs,ht,sum,eq⟩ := member
  refine ⟨t,⟨ht,by linarith⟩,?_⟩
  rw [AffineMap.lineMap_apply_module, show 1-t=s by linarith]
  exact eq.symm

private theorem orient_lineMap (a b c d : Pt45) (t : ℝ) :
    orient a b (AffineMap.lineMap c d t) =
      (1-t)*orient a b c + t*orient a b d := by
  simp only [orient, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem orient_segment_self {a b z : Pt45} (member : z ∈ segment ℝ a b) :
    orient a b z = 0 := by
  obtain ⟨t,_,hz⟩ := segment_parameter member
  rw [hz, orient_lineMap]
  unfold orient
  ring

private theorem shared_origin {a b c z : Pt45}
    (turn : orient a b c ≠ 0) (first : z ∈ segment ℝ a b) (second : z ∈ segment ℝ a c) :
    z = a := by
  have zero := orient_segment_self first
  obtain ⟨t,_,hz⟩ := segment_parameter second
  have start : orient a b a = 0 := by unfold orient; ring
  rw [hz, orient_lineMap, start, mul_zero, zero_add] at zero
  have ht : t = 0 := (mul_eq_zero.mp zero).resolve_right turn
  simpa [ht, AffineMap.lineMap_apply_module] using hz

private theorem disjoint_of_same_side {a b c d : Pt45}
    (same : 0 < orient a b c * orient a b d) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  apply Set.disjoint_left.mpr
  intro z first second
  have zero := orient_segment_self first
  obtain ⟨t,ht,hz⟩ := segment_parameter second
  rw [hz, orient_lineMap] at zero
  rcases (mul_pos_iff.mp same) with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · rcases eq_or_lt_of_le ht.2 with done | interior
    · subst t
      simp at zero
      exact hd.ne' zero
    · have h₁ := mul_pos (sub_pos.mpr interior) hc
      have h₂ := mul_nonneg ht.1 hd.le
      linarith
  · rcases eq_or_lt_of_le ht.2 with done | interior
    · subst t
      simp at zero
      exact hd.ne zero
    · have h₁ := mul_neg_of_pos_of_neg (sub_pos.mpr interior) hc
      have h₂ := mul_nonpos_of_nonneg_of_nonpos ht.1 hd.le
      linarith

private theorem strict_of_separation {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (injective : Function.Injective p)
    (noncollinear : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (separate : ∀ a b c d, G.Adj a b → G.Adj c d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      0 < orient (p a) (p b) (p c) * orient (p a) (p b) (p d) ∨
      0 < orient (p c) (p d) (p a) * orient (p c) (p d) (p b)) :
    Strict45 G p := by
  refine ⟨⟨injective,?_⟩,?_⟩
  · intro a b c d ab cd edges z ⟨onAB,onCD⟩
    by_cases ac : a = c
    · subst c
      have bd : b ≠ d := by rintro rfl; exact edges rfl
      have eq := shared_origin (noncollinear a b d ab.ne cd.ne bd) onAB onCD
      exact ⟨a,by simp,eq.symm⟩
    by_cases ad : a = d
    · subst d
      have bc : b ≠ c := by rintro rfl; exact edges Sym2.eq_swap
      rw [segment_symm ℝ (p c) (p a)] at onCD
      have eq := shared_origin (noncollinear a b c ab.ne cd.ne.symm bc) onAB onCD
      exact ⟨a,by simp,eq.symm⟩
    by_cases bc : b = c
    · subst c
      rw [segment_symm ℝ (p a) (p b)] at onAB
      have eq := shared_origin (noncollinear b a d ab.ne.symm cd.ne ad) onAB onCD
      exact ⟨b,by simp,eq.symm⟩
    by_cases bd : b = d
    · subst d
      rw [segment_symm ℝ (p a) (p b)] at onAB
      rw [segment_symm ℝ (p c) (p b)] at onCD
      have eq := shared_origin (noncollinear b a c ab.ne.symm cd.ne.symm ac) onAB onCD
      exact ⟨b,by simp,eq.symm⟩
    · rcases separate a b c d ab cd ac ad bc bd with first | second
      · exact False.elim (Set.disjoint_left.mp (disjoint_of_same_side first) onAB onCD)
      · exact False.elim (Set.disjoint_left.mp (disjoint_of_same_side second) onCD onAB)
  · intro a b ab c member
    by_contra! exclusions
    exact noncollinear a b c ab.ne exclusions.1.symm exclusions.2.symm
      (orient_segment_self member)

private def coordinates : Fin 6 → ℤ × ℤ :=
  ![(3,8), (4,6), (1,4), (1,11), (2,9), (8,4)]

private def octahedronOrder : Fin 6 → Fin 6 := ![0,2,1,3,4,5]
private def stackedOrder : Fin 6 → Fin 6 := ![0,3,1,4,2,5]

private def location (a : ℤ × ℤ) : Pt45 :=
  WithLp.toLp 2 ![(a.1 : ℝ), (a.2 : ℝ)]

private def areaZ (a b c : ℤ × ℤ) : ℤ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

private theorem orient_location (a b c : ℤ × ℤ) :
    orient (location a) (location b) (location c) = (areaZ a b c : ℝ) := by
  simp only [orient, location, areaZ, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.cast_sub, Int.cast_mul]

private def adjExcept (missing : Finset (Fin 6 × Fin 6)) (i j : Fin 6) : Prop :=
  i ≠ j ∧ (min i j,max i j) ∉ missing

private instance (missing : Finset (Fin 6 × Fin 6)) (i j : Fin 6) :
    Decidable (adjExcept missing i j) := by unfold adjExcept; infer_instance

private def except (missing : Finset (Fin 6 × Fin 6)) : SimpleGraph (Fin 6) where
  Adj := adjExcept missing
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm,by simpa only [min_comm,max_comm] using h.2⟩
  loopless := by
    constructor
    intro i h
    exact h.1 rfl

def octahedron : SimpleGraph (Fin 6) := except {(0,1),(2,3),(4,5)}
def stacked : SimpleGraph (Fin 6) := except {(0,1),(1,2),(2,3)}

private def drawing (order : Fin 6 → Fin 6) : Fin 6 → Pt45 := location ∘ coordinates ∘ order

private def certificate (order : Fin 6 → Fin 6) (missing : Finset (Fin 6 × Fin 6)) : Prop :=
    let area (a b c : Fin 6) := areaZ (coordinates (order a)) (coordinates (order b))
      (coordinates (order c))
    (∀ a b, coordinates (order a) = coordinates (order b) → a = b) ∧
    (∀ a b c, a ≠ b → a ≠ c → b ≠ c → area a b c ≠ 0) ∧
    (∀ a b c d, adjExcept missing a b → adjExcept missing c d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      0 < area a b c * area a b d ∨ 0 < area c d a * area c d b)

private theorem explain_certificate {order : Fin 6 → Fin 6} {missing : Finset (Fin 6 × Fin 6)}
    (cert : certificate order missing) : Strict45 (except missing) (drawing order) := by
  apply strict_of_separation
  · intro a b h
    apply cert.1 a b
    have x := congrArg (fun v : Pt45 => v 0) h
    have y := congrArg (fun v : Pt45 => v 1) h
    change ((coordinates (order a)).1 : ℝ) = ((coordinates (order b)).1 : ℝ) at x
    change ((coordinates (order a)).2 : ℝ) = ((coordinates (order b)).2 : ℝ) at y
    apply Prod.ext
    · exact_mod_cast x
    · exact_mod_cast y
  · intro a b c ab ac bc
    have area := cert.2.1 a b c ab ac bc
    simpa only [drawing, Function.comp_apply, orient_location, Int.cast_ne_zero] using area
  · intro a b c d ab cd ac ad bc bd
    rcases cert.2.2 a b c d ab cd ac ad bc bd with h | h
    · left
      simp only [drawing, Function.comp_apply, orient_location, ← Int.cast_mul]
      exact_mod_cast h
    · right
      simp only [drawing, Function.comp_apply, orient_location, ← Int.cast_mul]
      exact_mod_cast h

private theorem octahedronCertificate : certificate octahedronOrder {(0,1),(2,3),(4,5)} := by
  dsimp only [certificate]
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private theorem stackedCertificate : certificate stackedOrder {(0,1),(1,2),(2,3)} := by
  dsimp only [certificate]
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- One six-point set supports strict drawings of the octahedral graph and the
graph whose three missing edges form a path. -/
theorem two_drawings :
    ∃ P : Finset Pt45, P.card = 6 ∧
      (∃ p, Strict45 octahedron p ∧ ∀ i, p i ∈ P) ∧
      (∃ p, Strict45 stacked p ∧ ∀ i, p i ∈ P) := by
  classical
  let P := Finset.univ.image (location ∘ coordinates)
  have injective : Function.Injective (location ∘ coordinates) := by
    intro a b h
    have coords : coordinates a = coordinates b := by
      have x := congrArg (fun v : Pt45 => v 0) h
      have y := congrArg (fun v : Pt45 => v 1) h
      change ((coordinates a).1 : ℝ) = ((coordinates b).1 : ℝ) at x
      change ((coordinates a).2 : ℝ) = ((coordinates b).2 : ℝ) at y
      apply Prod.ext
      · exact_mod_cast x
      · exact_mod_cast y
    exact (show ∀ i j, coordinates i = coordinates j → i = j by decide +kernel) a b coords
  refine ⟨P,by rw [Finset.card_image_of_injective _ injective]; simp,?_,?_⟩
  · exact ⟨drawing octahedronOrder,explain_certificate octahedronCertificate,
      fun i => Finset.mem_image.mpr ⟨octahedronOrder i,Finset.mem_univ _,rfl⟩⟩
  · exact ⟨drawing stackedOrder,explain_certificate stackedCertificate,
      fun i => Finset.mem_image.mpr ⟨stackedOrder i,Finset.mem_univ _,rfl⟩⟩

end SixSites

#print axioms SixSites.two_drawings
