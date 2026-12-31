import Target

open scoped BigOperators

private abbrev CounterexampleField (p : ℕ) := RatFunc (ZMod p)

private noncomputable abbrev residueWeight (p : ℕ) [Fact (Nat.Prime p)] :
    ZMod p →+* CounterexampleField p :=
  algebraMap (ZMod p) (CounterexampleField p)

private theorem noSeparation {p m : ℕ} [Fact (Nat.Prime p)]
    (edges : Fin m → Finset (Fin (p + 1)))
    (pairCovered : ∀ v u, v ≠ u → ∃ e, v ∈ edges e ∧ u ∈ edges e)
    (weights : Fin m → Option (CounterexampleField p))
    (smallWeights : ∀ e, ∃ b, residueWeight p b = (weights e).getD 0) :
    ¬ (∀ v u, v ≠ u → (∃ e, v ∈ edges e ∧ u ∈ edges e) →
      AnholcerPlay.vertexSum edges weights v ≠ AnholcerPlay.vertexSum edges weights u) := by
  classical
  intro separates
  choose weight mapsTo using smallWeights
  let sumAt (v : Fin (p + 1)) : ZMod p :=
    (Finset.univ.filter fun e => v ∈ edges e).sum weight
  have mapSumAt (v : Fin (p + 1)) :
      residueWeight p (sumAt v) = AnholcerPlay.vertexSum edges weights v := by
    unfold sumAt AnholcerPlay.vertexSum
    rw [map_sum]
    exact Finset.sum_congr rfl (fun e _ => mapsTo e)
  have injectiveSum : Function.Injective sumAt := by
    intro v u equal
    by_contra different
    apply separates v u different (pairCovered v u different)
    rw [← mapSumAt v, ← mapSumAt u, equal]
  have cardBound := Fintype.card_le_of_injective sumAt injectiveSum
  rw [Fintype.card_fin, ZMod.card] at cardBound
  omega

-- Offer the residue just below the shared budget to every unassigned edge.
private theorem noWinning {p m : ℕ} [Fact (Nat.Prime p)]
    (edges : Fin m → Finset (Fin (p + 1)))
    (pairCovered : ∀ v u, v ≠ u → ∃ e, v ∈ edges e ∧ u ∈ edges e)
    (budget : ℕ) (budgetBound : budget ≤ p)
    (allowance : Fin m → ℕ) (palette : Set (CounterexampleField p))
    (weights : Fin m → Option (CounterexampleField p))
    (remainingBudget : ∀ e, weights e = none → allowance e = budget)
    (smallWeights : ∀ e, ∃ b, residueWeight p b = (weights e).getD 0)
    (nextOffers : ∀ b : ZMod p, b.val < budget → residueWeight p b ∈ palette) :
    ¬ AnholcerPlay.Game edges allowance palette weights := by
  classical
  induction budget generalizing allowance palette weights with
  | zero =>
    intro won
    cases won with
    | terminal _ _ _ _ _ proper => exact noSeparation edges pairCovered weights smallWeights proper
    | move _ _ _ _ unassigned safe _ _ =>
      obtain ⟨e, he⟩ := unassigned
      exact (Nat.lt_irrefl 0) (remainingBudget e he ▸ safe e he)
  | succ budget ih =>
    intro won
    cases won with
    | terminal _ _ _ _ _ proper => exact noSeparation edges pairCovered weights smallWeights proper
    | move _ _ _ _ unassigned _ respond next =>
      let marked : Finset (Fin m) := Finset.univ.filter fun e => weights e = none
      have nonemptyMarked : marked.Nonempty := by
        obtain ⟨e, he⟩ := unassigned
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
      let offered : ZMod p := (budget : ZMod p)
      have offeredVal : offered.val = budget := ZMod.val_natCast_of_lt (by omega)
      have available : residueWeight p offered ∈ palette :=
        nextOffers offered (by rw [offeredVal]; omega)
      have nextWin := next marked nonemptyMarked
        (fun e he => (Finset.mem_filter.mp he).2) (residueWeight p offered) available
      refine ih (by omega) _ _ _ ?_ ?_ ?_ nextWin
      · intro e missing
        have rejected : e ∉ (respond marked (residueWeight p offered)).val := by
          intro accepted
          rw [ite_eq_left accepted] at missing
          cases missing
        have oldMissing : weights e = none := by
          rw [ite_eq_right rejected] at missing
          exact missing
        have wasMarked : e ∈ marked := Finset.mem_filter.mpr ⟨Finset.mem_univ e, oldMissing⟩
        simp [wasMarked, remainingBudget e oldMissing]
      · intro e
        by_cases accepted : e ∈ (respond marked (residueWeight p offered)).val
        · rw [ite_eq_left accepted]
          exact ⟨offered, rfl⟩
        · rw [ite_eq_right accepted]
          exact smallWeights e
      · intro b valueBound
        refine ⟨nextOffers b (by omega), ?_⟩
        intro same
        have sameResidue : b = offered :=
          (residueWeight p).injective (Set.mem_singleton_iff.mp same)
        rw [sameResidue, offeredVal] at valueBound
        exact Nat.lt_irrefl _ valueBound

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro uniformBound
  obtain ⟨c, worksForAll⟩ := uniformBound
  obtain ⟨p, cLeP, pPrime⟩ := Nat.exists_infinite_primes c
  let : Fact (Nat.Prime p) := ⟨pPrime⟩
  have pPos : 0 < p := pPrime.pos
  have pTwo : 2 ≤ p := pPrime.two_le
  let pairs := (Finset.univ : Finset (Fin (p + 1))).powersetCard 2
  let edges (e : Fin pairs.card) : Finset (Fin (p + 1)) := (pairs.equivFin.symm e).val
  have injectiveEdges : Function.Injective edges :=
    Subtype.val_injective.comp pairs.equivFin.symm.injective
  have edgeCard (e : Fin pairs.card) : (edges e).card = 2 :=
    (Finset.mem_powersetCard.mp (pairs.equivFin.symm e).property).2
  have hasEdge (v u : Fin (p + 1)) (different : v ≠ u) : ∃ e, edges e = {v, u} := by
    have pairMem : {v, u} ∈ pairs :=
      Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair different⟩
    exact ⟨pairs.equivFin ⟨{v, u}, pairMem⟩, by simp [edges]⟩
  have noIsolated : AnholcerPlay.NoIsolatedEdges edges := by
    intro e
    obtain ⟨v, u, different, pairEq⟩ := Finset.card_eq_two.mp (edgeCard e)
    obtain ⟨x, outside⟩ : ∃ x : Fin (p + 1), x ∉ edges e := by
      by_contra noOutside
      have full : edges e = Finset.univ :=
        Finset.eq_univ_of_forall (fun x => by by_contra missing; exact noOutside ⟨x, missing⟩)
      have two := edgeCard e
      rw [full, Finset.card_univ, Fintype.card_fin] at two
      omega
    have vMem : v ∈ edges e := by simp [pairEq]
    have vx : v ≠ x := fun equal => outside (equal ▸ vMem)
    obtain ⟨d, otherEdge⟩ := hasEdge v x vx
    refine ⟨v, vMem, d, ?_, by simp [otherEdge]⟩
    intro same
    exact outside (by simp [← same, otherEdge])
  have pairCovered (v u : Fin (p + 1)) (different : v ≠ u) :
      ∃ e, v ∈ edges e ∧ u ∈ edges e := by
    obtain ⟨e, eqPair⟩ := hasEdge v u different
    exact ⟨e, by simp [eqPair]⟩
  let : Infinite (CounterexampleField p) :=
    Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  exact noWinning edges pairCovered c cLeP (fun _ => c) Set.univ (fun _ => none)
    (fun _ _ => rfl) (fun _ => ⟨0, map_zero _⟩) (fun _ _ => Set.mem_univ _)
    (worksForAll (p + 1) pairs.card edges injectiveEdges edgeCard noIsolated
      (CounterexampleField p) Set.univ Set.infinite_univ)
