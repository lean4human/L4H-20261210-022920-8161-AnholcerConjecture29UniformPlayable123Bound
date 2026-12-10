import Mathlib

/-- Every edge shares a vertex with some other edge. -/
def AnholcerPlay.NoIsolatedEdges {n m : ℕ} (edges : Fin m → Finset (Fin n)) : Prop :=
  ∀ e, ∃ v ∈ edges e, ∃ d, d ≠ e ∧ v ∈ edges d

/-- The sum of assigned edge weights incident with a vertex. -/
def AnholcerPlay.vertexSum {F : Type*} [Field F] {n m : ℕ}
    (edges : Fin m → Finset (Fin n)) (w : Fin m → Option F) (v : Fin n) : F :=
  (Finset.univ.filter fun e => v ∈ edges e).sum fun e => (w e).getD 0

/-- Definition 23. An unassigned edge has weight none and carries an allowance. -/
inductive AnholcerPlay.Game {F : Type*} [Field F] {n m : ℕ}
    (edges : Fin m → Finset (Fin n)) :
    (Fin m → ℕ) → Set F → (Fin m → Option F) → Prop where
  | terminal (f : Fin m → ℕ) (A : Set F) (w : Fin m → Option F)
      (hA : A.Nonempty) (hassigned : ∀ e, w e ≠ none)
      (hproper : ∀ v u : Fin n, v ≠ u → (∃ e, v ∈ edges e ∧ u ∈ edges e) →
        AnholcerPlay.vertexSum edges w v ≠ AnholcerPlay.vertexSum edges w u) :
      AnholcerPlay.Game edges f A w
  | move (f : Fin m → ℕ) (A : Set F) (w : Fin m → Option F)
      (hA : A.Nonempty) (hunassigned : ∃ e, w e = none)
      (hpositive : ∀ e, w e = none → 0 < f e)
      (respond : (X : Finset (Fin m)) → F → {Y : Finset (Fin m) // Y ⊆ X})
      (hmove : ∀ (X : Finset (Fin m)), X.Nonempty →
        (∀ e ∈ X, w e = none) → ∀ a ∈ A,
          AnholcerPlay.Game edges
            (fun e => if e ∈ X then f e - 1 else f e)
            (A \ {a})
            (fun e => if e ∈ (respond X a).val then some a else w e)) :
      AnholcerPlay.Game edges f A w

/-- Definition 24. Start with all edges unassigned for every infinite palette. -/
def AnholcerPlay.FUnbalanceable {F : Type*} [Field F] {n m : ℕ}
    (edges : Fin m → Finset (Fin n)) (f : Fin m → ℕ) : Prop :=
  ∀ A : Set F, A.Infinite → AnholcerPlay.Game edges f A (fun _ => none)

/-- Distinct two-element endpoint sets enumerate the edges of any finite simple graph.
Conjecture 29 quantifies over one allowance before all graph and field choices. -/
def wishpool_target_prop : Prop :=
  ∃ c : ℕ, ∀ (n m : ℕ) (edges : Fin m → Finset (Fin n)),
    Function.Injective edges → (∀ e, (edges e).card = 2) →
    AnholcerPlay.NoIsolatedEdges edges →
    ∀ (F : Type) [Field F], AnholcerPlay.FUnbalanceable (F := F) edges (fun _ => c)
