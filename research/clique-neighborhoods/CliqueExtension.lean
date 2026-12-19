import Target

open SimpleGraph

namespace CliqueAggregation

def Dense {V : Type*} (G : SimpleGraph V) (e : ℝ) (X : Finset V) : Prop :=
  (1 - e) * (Nat.choose X.card 2 : ℝ) ≤ ((G.induce (X : Set V)).edgeSet.ncard : ℝ)

theorem edges_complement_add {V : Type*} (G : SimpleGraph V) (X : Finset V) :
    (G.induce (X : Set V)).edgeSet.ncard +
      ((G.induce (X : Set V))ᶜ).edgeSet.ncard = Nat.choose X.card 2 := by
  classical
  let L := G.induce (X : Set V)
  change L.edgeSet.ncard + Lᶜ.edgeSet.ncard = _
  calc
    L.edgeSet.ncard + Lᶜ.edgeSet.ncard = (L ⊔ Lᶜ).edgeSet.ncard := by
      rw [edgeSet_sup, Set.ncard_union_eq (disjoint_edgeSet.mpr disjoint_compl_right)]
    _ = (⊤ : SimpleGraph ↥(X : Set V)).edgeSet.ncard :=
      congrArg (fun M : SimpleGraph ↥(X : Set V) => M.edgeSet.ncard) sup_compl_eq_top
    _ = _ := by
      rw [← Set.fintypeCard_eq_ncard, card_edgeSet]
      simpa using (card_edgeFinset_top_eq_card_choose_two (V := ↥(X : Set V)))

theorem dense_iff_complement {V : Type*} (G : SimpleGraph V) (e : ℝ) (X : Finset V) :
    Dense G e X ↔
      (((G.induce (X : Set V))ᶜ).edgeSet.ncard : ℝ) ≤ e * (Nat.choose X.card 2 : ℝ) := by
  have total := congrArg (fun x : ℕ => (x : ℝ)) (edges_complement_add G X)
  push_cast at total
  unfold Dense
  let N : ℝ := Nat.choose X.card 2
  let E : ℝ := (G.induce (X : Set V)).edgeSet.ncard
  let M : ℝ := ((G.induce (X : Set V))ᶜ).edgeSet.ncard
  change E + M = N at total
  change (1 - e) * N ≤ E ↔ M ≤ e * N
  have split : N - e * N = E + (M - e * N) := calc
    N - e * N = (E + M) - e * N := congrArg (fun y : ℝ => y - e * N) total.symm
    _ = _ := add_sub_assoc _ _ _
  rw [sub_mul, one_mul, split, add_le_iff_nonpos_right, sub_nonpos]

theorem dense_union_clique {V : Type*} (G : SimpleGraph V) [DecidableEq V] {e : ℝ}
    (he : 0 ≤ e) {X C : Finset V} (hX : Dense G e X)
    (hC : G.IsClique (C : Set V))
    (cross : ∀ x ∈ C, ∀ y ∈ X, G.Adj x y) : Dense G e (X ∪ C) := by
  classical
  let Y := (X ∪ C : Finset V)
  let L := G.induce (Y : Set V)
  let S : Set ↥(Y : Set V) := {x | x.val ∈ X}
  have support : Lᶜ.support ⊆ S := by
    intro a ha
    rcases ha with ⟨b, hab⟩
    change a.val ∈ X
    by_contra not_x
    have aY : a.val ∈ X ∪ C := a.property
    have bY : b.val ∈ X ∪ C := b.property
    have aC : a.val ∈ C := (Finset.mem_union.mp aY).resolve_left not_x
    have distinct : a.val ≠ b.val := fun eq => (Lᶜ.ne_of_adj hab) (Subtype.ext eq)
    have adj : G.Adj a.val b.val := by
      rcases Finset.mem_union.mp bY with bX | bC
      · exact cross _ aC _ bX
      · exact hC aC bC distinct
    exact ((SimpleGraph.compl_adj L a b).mp hab).2 adj
  have count := card_edgeFinset_induce_of_support_subset support
  let eqv : S ≃ ↥(X : Set V) :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, Finset.mem_union_left _ x.property⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let iso : (Lᶜ.induce S) ≃g (G.induce (X : Set V))ᶜ :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro a b
        simp only [SimpleGraph.compl_adj, SimpleGraph.induce_adj]
        apply and_congr (not_congr ?_) Iff.rfl
        exact ⟨fun h => congrArg Subtype.val (eqv.injective h),
          fun h => congrArg eqv (Subtype.ext h)⟩ }
  have count_eq :
      Lᶜ.edgeSet.ncard = ((G.induce (X : Set V))ᶜ).edgeSet.ncard := by
    simpa only [← Set.fintypeCard_eq_ncard, card_edgeSet] using
      (count.symm.trans iso.card_edgeFinset_eq)
  rw [dense_iff_complement] at hX ⊢
  change (Lᶜ.edgeSet.ncard : ℝ) ≤ _
  rw [count_eq]
  refine hX.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) he)
  exact Nat.choose_le_choose 2 (Finset.card_le_card Finset.subset_union_left)

noncomputable def commonOutside {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M C : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∉ M ∧ ∀ c ∈ C, G.Adj c v)

noncomputable def cliquesIn {V : Type*} (G : SimpleGraph V) (M : Finset V) :
    Finset (Finset V) := by
  classical
  exact M.powerset.filter (fun C => G.IsClique (C : Set V))

theorem cover_with_clique_count {V : Type*} [Fintype V]
    (G : SimpleGraph V) {e : ℝ} (he : 0 ≤ e) (M : Finset V) (B : ℕ)
    (localCover : ∀ C : Finset V, C ⊆ M → G.IsClique (C : Set V) →
      ∃ F : Finset (Finset V), F.card ≤ B ∧
        (∀ X ∈ F, X ⊆ commonOutside G M C ∧ Dense G e X) ∧
        (∀ K : Finset V, K ⊆ commonOutside G M C → G.IsClique (K : Set V) →
          ∃ X ∈ F, K ⊆ X)) :
    ∃ F : Finset (Finset V), F.card ≤ (cliquesIn G M).card * B ∧
      (∀ X ∈ F, Dense G e X) ∧
      (∀ K : Finset V, G.IsClique (K : Set V) → ∃ X ∈ F, K ⊆ X) := by
  classical
  let cliques := cliquesIn G M
  have usable {C : Finset V} (hC : C ∈ cliques) : C ⊆ M ∧ G.IsClique (C : Set V) := by
    simpa [cliques, cliquesIn] using hC
  choose family hCard hDense hCover using localCover
  let extend (C : Finset V) := if hC : C ∈ cliques then
    (family C (usable hC).1 (usable hC).2).image (fun X => X ∪ C) else ∅
  refine ⟨cliques.biUnion extend, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ C ∈ cliques, (extend C).card := Finset.card_biUnion_le
      _ ≤ ∑ _C ∈ cliques, B := by
        apply Finset.sum_le_sum
        intro C hC
        rw [show extend C = (family C (usable hC).1 (usable hC).2).image
          (fun X => X ∪ C) by simp [extend, hC]]
        exact Finset.card_image_le.trans (hCard C (usable hC).1 (usable hC).2)
      _ = cliques.card * B := by simp

  · intro Y hY
    obtain ⟨C, hC, hY⟩ := Finset.mem_biUnion.mp hY
    simp only [extend, dite_eq_left hC, Finset.mem_image] at hY
    obtain ⟨X, hX, rfl⟩ := hY
    obtain ⟨inside, dense⟩ := hDense C (usable hC).1 (usable hC).2 X hX
    apply dense_union_clique G he dense (usable hC).2
    intro c hc x hx
    exact ((Finset.mem_filter.mp (inside hx)).2.2) c hc
  · intro K hK
    let C := K ∩ M
    have hC_subset : C ⊆ M := Finset.inter_subset_right
    have hC_clique : G.IsClique (C : Set V) :=
      fun _ hx _ hy hne => hK (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hne
    have hC : C ∈ cliques := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC_subset, hC_clique⟩
    have outside : K \ M ⊆ commonOutside G M C := by
      intro v hv
      obtain ⟨vK, vM⟩ := Finset.mem_sdiff.mp hv
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, vM, ?_⟩
      intro c hc
      obtain ⟨cK, cM⟩ := Finset.mem_inter.mp hc
      exact hK cK vK (fun eq => vM (eq ▸ cM))
    have outside_clique : G.IsClique ((K \ M : Finset V) : Set V) :=
      fun _ hx _ hy hne => hK (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne
    obtain ⟨X, hX, contains⟩ :=
      hCover C (usable hC).1 (usable hC).2 (K \ M) outside outside_clique
    refine ⟨X ∪ C, Finset.mem_biUnion.mpr ⟨C, hC, ?_⟩, ?_⟩
    · simp only [extend, dite_eq_left hC, Finset.mem_image]
      exact ⟨X, hX, rfl⟩
    · rw [← Finset.sdiff_union_inter K M]
      exact Finset.union_subset_union contains (Finset.Subset.refl _)

theorem cover_of_common_neighborhoods {V : Type*} [Fintype V]
    (G : SimpleGraph V) {e : ℝ} (he : 0 ≤ e) (M : Finset V) (B : ℕ)
    (localCover : ∀ C : Finset V, C ⊆ M → G.IsClique (C : Set V) →
      ∃ F : Finset (Finset V), F.card ≤ B ∧
        (∀ X ∈ F, X ⊆ commonOutside G M C ∧ Dense G e X) ∧
        (∀ K : Finset V, K ⊆ commonOutside G M C → G.IsClique (K : Set V) →
          ∃ X ∈ F, K ⊆ X)) :
    ∃ F : Finset (Finset V), F.card ≤ 2 ^ M.card * B ∧
      (∀ X ∈ F, Dense G e X) ∧
      (∀ K : Finset V, G.IsClique (K : Set V) → ∃ X ∈ F, K ⊆ X) := by
  classical
  obtain ⟨F, counted, dense, covers⟩ := cover_with_clique_count G he M B localCover
  refine ⟨F, counted.trans (Nat.mul_le_mul_right _ ?_), dense, covers⟩
  rw [← Finset.card_powerset]
  exact Finset.card_filter_le _ _

#print axioms dense_union_clique
#print axioms cover_of_common_neighborhoods

end CliqueAggregation
