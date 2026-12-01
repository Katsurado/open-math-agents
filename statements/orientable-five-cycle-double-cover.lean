import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Set.Card

/-!
# Orientable five-cycle double cover conjecture

Source: Sang-il Oum, section 9.3, Conjecture 21 (Archdeacon and Jaeger),
https://arxiv.org/pdf/2607.16356#page=8
Credit: @Katsurado

The graph may have loops and parallel edges. Each edge has a reference direction
and belongs to two different members of the cover, once in each direction.
At every vertex, each member has equal indegree and outdegree. Unused indices
represent empty subgraphs, as in the padding used in the proof of Lemma 22.
-/

namespace OMA.S_orientable_five_cycle_double_cover

/-- A bridge is the unique edge crossing some vertex cut. -/
def Bridgeless {V E : Type*} (G : Graph V E) : Prop :=
  ∀ S : Set V, ¬ ∃! e : E, ∃ x ∈ S, ∃ y ∉ S, G.IsLink e x y

/-- Count traversals of an indexed member starting (or ending) at a vertex. -/
noncomputable def endpointCount {V E : Type*} (label : E → Fin 5) (endpoint : E → V)
    (c : Fin 5) (v : V) : ℕ :=
  {e : E | label e = c ∧ endpoint e = v}.ncard

/-- Forward and reverse labels describe the two opposite uses of each edge. -/
def HasOrientableFiveCover {V E : Type*} (G : Graph V E) : Prop :=
  ∃ (tail head : G.edgeSet → V) (forward reverse : G.edgeSet → Fin 5),
    (∀ e, G.IsLink e.val (tail e) (head e)) ∧
    (∀ e, forward e ≠ reverse e) ∧
    ∀ c : Fin 5, ∀ v ∈ G.vertexSet,
      endpointCount forward tail c v + endpointCount reverse head c v =
      endpointCount forward head c v + endpointCount reverse tail c v

/-- Every finite bridgeless graph admits an orientable five-cycle double cover. -/
theorem main : ∀ (V E : Type) (G : Graph V E),
    G.vertexSet.Finite → G.edgeSet.Finite → Bridgeless G → HasOrientableFiveCover G := by
  sorry

end OMA.S_orientable_five_cycle_double_cover
