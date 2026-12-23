import Target
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OrderFive

def sites (i : Fin 5) : Pt45 :=
  WithLp.toLp 2 (![![0,0], ![6,0], ![0,6], ![2,2], ![3,1]] i)

def maximalGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ¬ (u = 2 ∧ v = 4) ∧ ¬ (u = 4 ∧ v = 2)
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, fun hab => h.2.2 ⟨hab.2, hab.1⟩,
      fun hab => h.2.1 ⟨hab.2, hab.1⟩⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

set_option linter.unusedTactic false in
theorem sitesInjective : Function.Injective sites := by
  intro i j h
  have hx := congrArg (fun p : Pt45 => p 0) h
  have hy := congrArg (fun p : Pt45 => p 1) h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | norm_num [sites, WithLp.toLp] at hx <;>
        norm_num [sites, WithLp.toLp] at hy

set_option linter.unusedTactic false in
private theorem siteOnEdge {u v w : Fin 5}
    (h : sites w ∈ segment ℝ (sites u) (sites v)) : w = u ∨ w = v := by
  obtain ⟨a,b,ha,hb,hab,he⟩ := h
  have hx := congrArg (fun p : Pt45 => p 0) he
  have hy := congrArg (fun p : Pt45 => p 1) he
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | norm_num [sites, WithLp.toLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx <;>
        norm_num [sites, WithLp.toLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy <;>
        linarith only [hx,hy,ha,hb,hab]

set_option maxHeartbeats 0 in
private theorem edgesOnlyMeetAtSharedSite {u v x y : Fin 5}
    (uv : maximalGraph.Adj u v) (xy : maximalGraph.Adj x y)
    (different : s(u,v) ≠ s(x,y)) (p : Pt45)
    (hp : p ∈ segment ℝ (sites u) (sites v) ∩ segment ℝ (sites x) (sites y)) :
    p ∈ sites '' (({u,v} : Set (Fin 5)) ∩ {x,y}) := by
  obtain ⟨⟨a,b,ha,hb,hab,he⟩,⟨c,d,hc,hd,hcd,hf⟩⟩ := hp
  have l₁ := congrArg (fun p : Pt45 => p 0) he
  have l₂ := congrArg (fun p : Pt45 => p 1) he
  have r₁ := congrArg (fun p : Pt45 => p 0) hf
  have r₂ := congrArg (fun p : Pt45 => p 1) hf
  fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y
  all_goals try (simp [maximalGraph] at uv xy)
  all_goals try first
    | exact (different rfl).elim
    | exact (different Sym2.eq_swap).elim
  all_goals
    norm_num [sites, WithLp.toLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at l₁ l₂ r₁ r₂
    first
    | exfalso
      linarith only [l₁,l₂,r₁,r₂,ha,hb,hc,hd,hab,hcd]
    | refine ⟨0, by decide, ?_⟩
    | refine ⟨1, by decide, ?_⟩
    | refine ⟨2, by decide, ?_⟩
    | refine ⟨3, by decide, ?_⟩
    | refine ⟨4, by decide, ?_⟩
  all_goals
    ext i
    fin_cases i <;> norm_num [sites, WithLp.toLp] <;>
      linarith only [l₁,l₂,r₁,r₂,ha,hb,hc,hd,hab,hcd]

theorem sitesDrawMaximalGraph : Strict45 maximalGraph sites := by
  refine ⟨⟨sitesInjective, ?_⟩, ?_⟩
  · exact fun _ _ _ _ h₁ h₂ distinct p hp => edgesOnlyMeetAtSharedSite h₁ h₂ distinct p hp
  · exact fun _ _ _ _ h => siteOnEdge h

end OrderFive

#print axioms OrderFive.sitesDrawMaximalGraph
