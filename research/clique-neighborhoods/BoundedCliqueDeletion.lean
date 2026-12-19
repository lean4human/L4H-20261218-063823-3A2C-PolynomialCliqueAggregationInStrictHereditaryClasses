import CliqueExtension

open scoped Finset

namespace CliqueAggregation

theorem cliquesIn_card_le_of_clique_number {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (r : ℕ) (small : ∀ C ∈ cliquesIn G M, (C : Finset V).card ≤ r) :
    #(cliquesIn G M) ≤ (r + 1) * (M.card + 1) ^ r := by
  classical
  have subset : cliquesIn G M ⊆ (Finset.range (r + 1)).biUnion (fun j => M.powersetCard j) := by
    intro C hC
    apply Finset.mem_biUnion.mpr
    refine ⟨C.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (small C hC)), ?_⟩
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1, rfl⟩
  calc
    #(cliquesIn G M) ≤ #((Finset.range (r + 1)).biUnion fun j => M.powersetCard j) :=
      Finset.card_le_card subset
    _ ≤ ∑ j ∈ Finset.range (r + 1), #(M.powersetCard j) := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (r + 1), (M.card + 1) ^ r := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
    _ = (r + 1) * (M.card + 1) ^ r := by simp

theorem cover_of_bounded_clique_deletion {V : Type*} [Fintype V]
    (G : SimpleGraph V) {e : ℝ} (he : 0 ≤ e) (M : Finset V) (r A d : ℕ)
    (small : ∀ C : Finset V, C ⊆ M → G.IsClique (C : Set V) → C.card ≤ r)
    (localCover : ∀ C : Finset V, C ⊆ M → G.IsClique (C : Set V) →
      ∃ F : Finset (Finset V), F.card ≤ A * (Fintype.card V + 1) ^ d ∧
        (∀ X ∈ F, X ⊆ commonOutside G M C ∧ Dense G e X) ∧
        (∀ K : Finset V, K ⊆ commonOutside G M C → G.IsClique (K : Set V) →
          ∃ X ∈ F, K ⊆ X)) :
    ∃ F : Finset (Finset V), F.card ≤ ((r + 1) * A) * (Fintype.card V + 1) ^ (r + d) ∧
      (∀ X ∈ F, Dense G e X) ∧
      (∀ K : Finset V, G.IsClique (K : Set V) → ∃ X ∈ F, K ⊆ X) := by
  classical
  obtain ⟨F, count, dense, covers⟩ := cover_with_clique_count G he M _ localCover
  refine ⟨F, count.trans ?_, dense, covers⟩
  have hCount := cliquesIn_card_le_of_clique_number G M r
    (fun C hC => by
      have facts : C ⊆ M ∧ G.IsClique (C : Set V) := by simpa [cliquesIn] using hC
      exact small C facts.1 facts.2)
  have base : M.card + 1 ≤ Fintype.card V + 1 :=
    Nat.add_le_add_right (Finset.card_le_univ M) _
  have count' := hCount.trans
    (Nat.mul_le_mul_left (r + 1) (Nat.pow_le_pow_left base r))
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ count').trans (by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, le_refl])

end CliqueAggregation

#print axioms CliqueAggregation.cover_of_bounded_clique_deletion
