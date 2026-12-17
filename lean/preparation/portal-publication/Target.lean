import Mathlib

universe u v

/-- A finite simple graph with its vertices labelled by a finite ordinal. -/
def Erdos638.FiniteGraph := Σ n : ℕ, SimpleGraph (Fin n)

/-- Membership is independent of how the vertices have been labelled. -/
def Erdos638.IsomorphismClosed (S : Set Erdos638.FiniteGraph) : Prop :=
  ∀ H K : Erdos638.FiniteGraph, H ∈ S → Nonempty (H.2 ≃g K.2) → K ∈ S

/-- Every edge colouring into the palette has a triangle with all three edges the same colour. -/
def Erdos638.TriangleRamsey {V : Type*} (G : SimpleGraph V) (C : Type*) : Prop :=
  ∀ c : G.EdgeLabeling C,
    ∃ (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z),
      c.get x y hxy = c.get y z hyz ∧ c.get y z hyz = c.get x z hxz

def Erdos638.HasFiniteRamseyMembers (S : Set Erdos638.FiniteGraph) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ H ∈ S, Erdos638.TriangleRamsey H.2 (Fin n)

/-- Edges are preserved and both vertices and edges may be deleted. -/
def Erdos638.IsOrdinarySubgraph {V : Type*}
    (H : Erdos638.FiniteGraph) (G : SimpleGraph V) : Prop :=
  ∃ f : H.2 →g G, Function.Injective f

/-- Saturnino’s ordinary-subgraph hereditary question. -/
def wishpool_target_prop : Prop :=
  ∀ S : Set Erdos638.FiniteGraph,
    Erdos638.IsomorphismClosed S →
    (∀ H K : Erdos638.FiniteGraph, K ∈ S → Erdos638.IsOrdinarySubgraph H K.2 → H ∈ S) →
    Erdos638.HasFiniteRamseyMembers S →
    ∀ C : Type u, Infinite C →
      ∃ (V : Type (max (u + 1) v)) (G : SimpleGraph V),
        (∀ H : Erdos638.FiniteGraph, Erdos638.IsOrdinarySubgraph H G → H ∈ S) ∧
          Erdos638.TriangleRamsey G C
