import FiveSites
import Mathlib.Logic.Equiv.Basic

namespace OrderFive

private theorem pairRelabel {u v : Fin 5} (distinct : u ≠ v) :
    ∃ e : Equiv.Perm (Fin 5), e u = 2 ∧ e v = 4 := by
  let first := Equiv.swap u (2 : Fin 5)
  have firstU : first u = 2 := Equiv.swap_apply_left _ _
  have firstV : first v ≠ 2 := by
    intro eq
    exact distinct (first.injective (firstU.trans eq.symm))
  let second := Equiv.swap (first v) 4
  refine ⟨first.trans second, ?_, Equiv.swap_apply_left _ _⟩
  change second (first u) = 2
  rw [firstU]
  exact Equiv.swap_apply_of_ne_of_ne firstV.symm (by decide)

private theorem relabelStrict {G : SimpleGraph (Fin 5)}
    (e : Equiv.Perm (Fin 5))
    (edge : ∀ i j, G.Adj i j → maximalGraph.Adj (e i) (e j)) :
    Strict45 G (sites ∘ e) := by
  refine ⟨⟨sitesInjective.comp e.injective, ?_⟩, ?_⟩
  · intro u v x y uv xy different p hp
    have distinct : s(e u,e v) ≠ s(e x,e y) := by
      intro eq
      apply different
      rw [Sym2.eq_iff] at eq ⊢
      rcases eq with ⟨a,b⟩ | ⟨a,b⟩
      · exact Or.inl ⟨e.injective a,e.injective b⟩
      · exact Or.inr ⟨e.injective a,e.injective b⟩
    obtain ⟨w, ⟨mem₁,mem₂⟩, hit⟩ :=
      sitesDrawMaximalGraph.1.2 (e u) (e v) (e x) (e y) (edge u v uv) (edge x y xy) distinct hp
    refine ⟨e.symm w, ⟨?_, ?_⟩, ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at mem₁ ⊢
      rcases mem₁ with eq | eq
      · exact Or.inl (by simp [eq])
      · exact Or.inr (by simp [eq])
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at mem₂ ⊢
      rcases mem₂ with eq | eq
      · exact Or.inl (by simp [eq])
      · exact Or.inr (by simp [eq])
    · simpa using hit
  · intro u v uv w contained
    have onEdge := sitesDrawMaximalGraph.2 (e u) (e v) (edge u v uv) (e w) contained
    rcases onEdge with hw | hw
    · exact Or.inl (e.injective hw)
    · exact Or.inr (e.injective hw)

/-- One fixed set of five sites works for every graph on five vertices
that has a distinct nonadjacent pair. -/
theorem five_sites_for_every_graph_with_missing_edge :
    ∃ P : Finset Pt45, P.card = 5 ∧ ∀ G : SimpleGraph (Fin 5),
      (∃ u v, u ≠ v ∧ ¬ G.Adj u v) →
      ∃ p, Strict45 G p ∧ ∀ i, p i ∈ P := by
  let P : Finset Pt45 := Finset.univ.map ⟨sites, sitesInjective⟩
  use P
  refine ⟨by simp [P], ?_⟩
  rintro G ⟨u,v,different,missing⟩
  obtain ⟨e,eu,ev⟩ := pairRelabel different
  have edge (i j : Fin 5) (h : G.Adj i j) : maximalGraph.Adj (e i) (e j) := by
    refine ⟨fun eq => h.ne (e.injective eq), ?_, ?_⟩
    · rintro ⟨hi,hj⟩
      have iu : i = u := e.injective (hi.trans eu.symm)
      have jv : j = v := e.injective (hj.trans ev.symm)
      exact missing (iu ▸ jv ▸ h)
    · rintro ⟨hi,hj⟩
      have iv : i = v := e.injective (hi.trans ev.symm)
      have ju : j = u := e.injective (hj.trans eu.symm)
      exact missing (iv ▸ ju ▸ h.symm)
  refine ⟨sites ∘ e, relabelStrict e edge, fun i => ?_⟩
  exact Finset.mem_map.mpr ⟨e i,Finset.mem_univ _,rfl⟩

end OrderFive

#print axioms OrderFive.five_sites_for_every_graph_with_missing_edge
