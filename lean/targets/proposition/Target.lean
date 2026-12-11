import Mathlib

def wishpool_target_prop : Prop :=
  let cellRegion : ℤ × ℤ × Bool → Set (ℝ × ℝ) := fun cell =>
    {p |
      let u : ℝ := p.1 - (cell.1 : ℝ)
      let v : ℝ := p.2 - (cell.2.1 : ℝ)
      0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
        (if cell.2.2 = true then 1 ≤ u + v else u + v ≤ 1)}
  let pieceRegion : Finset (ℤ × ℤ × Bool) → Set (ℝ × ℝ) := fun cells =>
    {p | ∃ cell ∈ cells, p ∈ cellRegion cell}
  let hexagon : ℕ → Set (ℝ × ℝ) := fun n =>
    {p | |p.1| ≤ (n : ℝ) ∧ |p.2| ≤ (n : ℝ) ∧ |p.1 + p.2| ≤ (n : ℝ)}
  let squaredDistance : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p q =>
    let u := p.1 - q.1
    let v := p.2 - q.2
    u ^ 2 + u * v + v ^ 2
  let congruent : Set (ℝ × ℝ) → Set (ℝ × ℝ) → Prop := fun A B =>
    ∃ f : (ℝ × ℝ) → (ℝ × ℝ),
      Function.Bijective f ∧
        (∀ p q : ℝ × ℝ, squaredDistance (f p) (f q) = squaredDistance p q) ∧
        Set.image f A = B
  let defect : (Fin 4 → Finset (ℤ × ℤ × Bool)) → ℕ := fun pieces =>
    let area : Fin 4 → ℕ := fun i => (pieces i).card
    let largest := max (max (area 0) (area 1)) (max (area 2) (area 3))
    let smallest := min (min (area 0) (area 1)) (min (area 2) (area 3))
    largest - smallest
  ∀ n : ℕ, 0 < n →
    (∃ pieces : Fin 4 → Finset (ℤ × ℤ × Bool),
      (∀ i : Fin 4, (pieces i).Nonempty ∧ Convex ℝ (pieceRegion (pieces i))) ∧
      (∀ i j : Fin 4, i ≠ j →
        Disjoint (pieces i) (pieces j) ∧
          ¬ congruent (pieceRegion (pieces i)) (pieceRegion (pieces j))) ∧
      (∀ p : ℝ × ℝ, (∃ i : Fin 4, p ∈ pieceRegion (pieces i)) ↔ p ∈ hexagon n) ∧
      defect pieces = 2) →
    ∃ m x : ℕ, 0 < m ∧ 0 < x ∧ n = 2 * m ∧ x ^ 2 = 10 * m ^ 2 + 1
