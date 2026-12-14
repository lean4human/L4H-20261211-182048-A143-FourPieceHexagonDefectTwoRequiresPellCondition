-- trureturing-ref: 1cb3afc6e7375e5f00b5f63c0b63e4107d7b826e
import Target
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.Necessity
import D5.S3.Geometry.Polygons.Roldan.FourPiece.CellGeometry

open D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification
open Set

private abbrev Label := ℤ × ℤ × Bool
private abbrev LabelledPieces := Fin 4 → Finset Label

private def targetCellRegion (cell : Label) : Set Plane :=
  {p |
    let u : ℝ := p.1 - (cell.1 : ℝ)
    let v : ℝ := p.2 - (cell.2.1 : ℝ)
    0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      (if cell.2.2 = true then 1 ≤ u + v else u + v ≤ 1)}

private def targetPieceRegion (cells : Finset Label) : Set Plane :=
  {p | ∃ cell ∈ cells, p ∈ targetCellRegion cell}

private def targetHexagon (n : ℕ) : Set Plane :=
  {p | |p.1| ≤ (n : ℝ) ∧ |p.2| ≤ (n : ℝ) ∧ |p.1 + p.2| ≤ (n : ℝ)}

private def squaredDistance (p q : Plane) : ℝ :=
  let u := p.1 - q.1
  let v := p.2 - q.2
  u ^ 2 + u * v + v ^ 2

private def targetCongruent (s t : Set Plane) : Prop :=
  ∃ f : Plane → Plane,
    Function.Bijective f ∧
      (∀ p q : Plane, squaredDistance (f p) (f q) = squaredDistance p q) ∧
      Set.image f s = t

private def largest (a : Fin 4 → ℕ) : ℕ := max (max (a 0) (a 1)) (max (a 2) (a 3))
private def smallest (a : Fin 4 → ℕ) : ℕ := min (min (a 0) (a 1)) (min (a 2) (a 3))

private def targetDefect (pieces : LabelledPieces) : ℕ :=
  largest (fun i => (pieces i).card) - smallest (fun i => (pieces i).card)

private def cellEquiv : Label ≃ Cell where
  toFun c := ⟨c.1, c.2.1, c.2.2⟩
  invFun c := (c.x, c.y, c.upper)
  left_inv := by
    rintro ⟨x, y, upper⟩
    rfl
  right_inv := by
    rintro ⟨x, y, upper⟩
    rfl

private def mapPieces (pieces : LabelledPieces) : Pieces4 :=
  fun i => (pieces i).map cellEquiv.toEmbedding

private theorem mem_cell_region (c : Label) (z : Plane) :
    z ∈ (cellEquiv c).region ↔ z ∈ targetCellRegion c := by
  rcases c with ⟨x, y, upper⟩
  cases upper <;>
    simp only [cellEquiv, Equiv.coe_fn_mk, targetCellRegion, Cell.region, Cell.bounds,
      Cell.bit, Bounds.region, between, Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte,
      Int.cast_add, Int.cast_zero, Int.cast_one, add_zero]
  all_goals
    constructor
    · rintro ⟨⟨hxlo, hxhi⟩, ⟨hylo, hyhi⟩, hslo, hshi⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨hxlo, hxhi, hylo, hyhi, hs⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩

private theorem piece_region_eq (pieces : LabelledPieces) (i : Fin 4) :
    piece (mapPieces pieces) i = targetPieceRegion (pieces i) := by
  ext z
  simp only [_root_.D5.S3.Geometry.Polygons.Roldan.FourPiece.piece, mapPieces, realization,
    Set.mem_iUnion, exists_prop, Finset.mem_map, Equiv.toEmbedding_apply, targetPieceRegion,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, ⟨c, hc, hcd⟩, hz⟩
    subst d
    exact ⟨c, hc, (mem_cell_region c z).mp hz⟩
  · rintro ⟨c, hc, hz⟩
    exact ⟨cellEquiv c, ⟨c, hc, rfl⟩, (mem_cell_region c z).mpr hz⟩

private theorem hex_region_eq (n : ℕ) : (hex (n : ℤ)).region = targetHexagon n := by
  ext z
  simp only [hex, Bounds.region, between, targetHexagon, Set.mem_ofPred_eq, abs_le,
    Int.cast_neg, Int.cast_natCast]

private theorem mapped_interiors_disjoint {s t : Finset Label} (h : Disjoint s t) :
    Disjoint (interior (realization (s.map cellEquiv.toEmbedding)))
      (interior (realization (t.map cellEquiv.toEmbedding))) := by
  have hm : Disjoint (s.map cellEquiv.toEmbedding) (t.map cellEquiv.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro c hs ht
    exact Finset.disjoint_left.mp h (Finset.mem_map_equiv.mp hs) (Finset.mem_map_equiv.mp ht)
  have hr : Disjoint (interior (realization (s.map cellEquiv.toEmbedding)))
      (realization (t.map cellEquiv.toEmbedding)) := interior_disjoint_real hm
  exact Set.disjoint_left.mpr fun _ hs ht => Set.disjoint_left.mp hr hs (interior_subset ht)

private theorem partition_of_target {n : ℕ} {pieces : LabelledPieces}
    (hpieces : ∀ i, (pieces i).Nonempty ∧ Convex ℝ (targetPieceRegion (pieces i)))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (pieces i) (pieces j))
    (hcover : ∀ z : Plane,
      (∃ i, z ∈ targetPieceRegion (pieces i)) ↔ z ∈ targetHexagon n) :
    Partitions (n : ℤ) (mapPieces pieces) := by
  refine partitions_of_regions ?_ ?_ ?_ ?_
  · ext z
    simpa only [Set.mem_iUnion, piece_region_eq, hex_region_eq] using hcover z
  · intro i j hij
    exact mapped_interiors_disjoint (hdisjoint i j hij)
  · intro i
    exact (hpieces i).1.map
  · intro i
    rw [piece_region_eq]
    exact (hpieces i).2

private theorem target_congruent_of_congruent {s t : Set Plane} (h : Congruent s t) :
    targetCongruent s t := by
  obtain ⟨f, himage, hdist⟩ := h
  refine ⟨(f : Plane → Plane), f.bijective, ?_, himage⟩
  intro p q
  change normSq (f p - f q) = normSq (p - q)
  exact hdist p q

private theorem side_ge_two {n : ℕ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions (n : ℤ) p) (hnc : Noncongruent p) : 2 ≤ n := by
  by_contra h
  have hone : n = 1 := by omega
  subst n
  have hp₁ : Partitions 1 p := by simpa using hp
  exact no_pairwise_noncongruent_unit hp₁ hnc

private theorem int_defect_of_target {pieces : LabelledPieces} (hd : targetDefect pieces = 2) :
    defect (mapPieces pieces) = 2 := by
  let p := mapPieces pieces
  let count (i : Fin 4) := (pieces i).card
  have area_eq (i : Fin 4) : area p i = (count i : ℤ) := by
    simp only [p, count, area, mapPieces, Finset.card_map]
  have greatest : greatestArea p = (largest count : ℤ) := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := greatestArea_attained p
      rw [← hi, area_eq]
      have h : count i ≤ largest count := by
        fin_cases i
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      exact_mod_cast h
    · have bound (i : Fin 4) : (count i : ℤ) ≤ greatestArea p :=
        (area_eq i) ▸ area_le_greatest p i
      simp only [largest, max_def]
      split_ifs <;> first | exact bound 0 | exact bound 1 | exact bound 2 | exact bound 3
  have least : leastArea p = (smallest count : ℤ) := by
    apply le_antisymm
    · have bound (i : Fin 4) : leastArea p ≤ (count i : ℤ) :=
        (area_eq i) ▸ least_le_area p i
      simp only [smallest, min_def]
      split_ifs <;> first | exact bound 0 | exact bound 1 | exact bound 2 | exact bound 3
    · obtain ⟨i, hi⟩ := leastArea_attained p
      rw [← hi, area_eq]
      have h : smallest count ≤ count i := by
        fin_cases i
        · exact le_trans (min_le_left _ _) (min_le_left _ _)
        · exact le_trans (min_le_left _ _) (min_le_right _ _)
        · exact le_trans (min_le_right _ _) (min_le_left _ _)
        · exact le_trans (min_le_right _ _) (min_le_right _ _)
      exact_mod_cast h
  change largest count - smallest count = 2 at hd
  have hle : smallest count ≤ largest count := by omega
  have hcast := congrArg (fun a : ℕ => (a : ℤ)) hd
  change ((largest count - smallest count : ℕ) : ℤ) = 2 at hcast
  rw [Nat.cast_sub hle] at hcast
  change greatestArea p - leastArea p = 2
  rw [greatest, least]
  exact hcast

private theorem natural_pell_witness {n : ℕ}
    (h : ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ (n : ℤ) = 2 * m ∧ x ^ 2 - 10 * m ^ 2 = 1) :
    ∃ m x : ℕ, 0 < m ∧ 0 < x ∧ n = 2 * m ∧ x ^ 2 = 10 * m ^ 2 + 1 := by
  obtain ⟨m, x, hm, hx, hn, hpell⟩ := h
  have hmcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
  have hxcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
  have hmpos : (0 : ℤ) < (m.toNat : ℤ) := by simpa only [hmcast] using hm
  have hxpos : (0 : ℤ) < (x.toNat : ℤ) := by simpa only [hxcast] using hx
  have hncast : (n : ℤ) = 2 * (m.toNat : ℤ) := by simpa only [hmcast] using hn
  have hpellcast : (x.toNat : ℤ) ^ 2 = 10 * (m.toNat : ℤ) ^ 2 + 1 := by
    rw [hmcast, hxcast, add_comm (10 * m ^ 2) 1]
    exact sub_eq_iff_eq_add.mp hpell
  exact ⟨m.toNat, x.toNat, by exact_mod_cast hmpos, by exact_mod_cast hxpos,
    by exact_mod_cast hncast, by exact_mod_cast hpellcast⟩

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro n hn h
  obtain ⟨pieces, hpieces, hpair, hcover, hdefect⟩ := h
  change (∀ i, (pieces i).Nonempty ∧ Convex ℝ (targetPieceRegion (pieces i))) at hpieces
  change (∀ i j, i ≠ j → Disjoint (pieces i) (pieces j) ∧
    ¬ targetCongruent (targetPieceRegion (pieces i)) (targetPieceRegion (pieces j))) at hpair
  change (∀ z : Plane, (∃ i, z ∈ targetPieceRegion (pieces i)) ↔ z ∈ targetHexagon n) at hcover
  change targetDefect pieces = 2 at hdefect
  have hp := partition_of_target hpieces (fun i j hij => (hpair i j hij).1) hcover
  have hnc : Noncongruent (mapPieces pieces) := by
    intro i j hij hc
    apply (hpair i j hij).2
    rw [← piece_region_eq pieces i, ← piece_region_eq pieces j]
    exact target_congruent_of_congruent hc
  have hn₂ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast side_ge_two hn hp hnc
  exact natural_pell_witness (hp.pell_of_defect_two hn₂ hnc (int_defect_of_target hdefect))
