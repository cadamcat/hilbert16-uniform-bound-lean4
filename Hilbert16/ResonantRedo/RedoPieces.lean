import Hilbert16.Blueprint.Subdivision.Covers.Regular
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Atlas.TaggedAtlasCover
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.Init.InitialScalarCover
import Hilbert16.RegularSubdivision.Pending.AnnulusRegionChoice
import Hilbert16.RegularSubdivision.Pending.RootBoxChoice
import Hilbert16.RegularSubdivision.RegularRoomSubdivision
import Hilbert16.RegularSubdivision.TaggedCover
import Hilbert16.RegularSubdivision.WSplit.WeightedBand
import Hilbert16.ResonantRedo.AnnulusTolerance
import Hilbert16.ResonantRedo.LinearZoneRedo
import Hilbert16.ResonantRedo.RegularLaterFrame
import Hilbert16.ResonantRedo.RegularRedo
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.ResonanceMargins
/-! # The pieces of the one-redo cover

The regular cover at a quarter of the final tolerance consists of
constant-state pieces, terminal boxes with state rooms and annuli with
definable data. Its linear zero-time annuli lie in finitely many prepared
pole-band pieces with exponents in a fixed finite list. On each such piece the
resonances, weighted preparations, small-slope thresholds, widths and margins
are fixed before the tolerance; every linear zone then subdivides into
regular alternatives with a uniform rate margin and amplitude bound.
Source: 09-subdivision.tex:207–292,556–650.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision
open Hilbert16.RegularSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A piece of the redo cover: a constant-state piece with a literal state
atlas, a terminal box with a state room, or an annulus with definable data and
no linear zero-time branch, each with a literal chart atlas, or a linear zone of
a tagged pole-band piece.
Source: 09-subdivision.tex:50–67,343–595,749–760. -/
def RedoPiece (P : ScalarIdentityPiece A) (ε : ℝ) (W : Set (ScalarIdentityPiece A))
    (L : Set (ℚ × ℚ)) : Prop :=
  ((∀ x ∈ P.region, P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0) ∧
      P.HasLiteralStateAtlas) ∨
    (RegBox P ε ∧ P.HasLiteralChartAtlas) ∨ (RegAnn P ε ∧ P.HasLiteralChartAtlas) ∨
    ∃ Q ∈ W, LinearZone Q L P ε

/-- The weighted rational fields of a prepared pole-band piece are prepared on
their unrestricted domains before any tolerance: for every rational weight the
weighted subpieces subdivide at every small tolerance into constant-state
pieces with literal atlases, regular boxes and regular annuli whose linear
zero-time branch has exponents in a list fixed first and amplitude at most four
times the weighted state derivative. Source: 09-subdivision.tex:600–650. -/
theorem preparedBandPiece_weightedSubdivisions {Q : ScalarIdentityPiece A}
    (hQ : PreparedBandPiece Q) (hQat : Q.HasLiteralChartAtlas) : ParentWeightedSubdivisions Q :=
  preparedBandPiece_parentWeightedSubdivisions hQ hQat

/-- Regular covers at every tolerance whose tags are fixed before the
tolerance: finitely many prepared pole-band pieces, each with weighted
subdivisions fixed before the tolerance, and one finite exponent list. Every
linear zero-time annulus is a linear zone of a tagged piece, and every
constant-state piece carries a literal state atlas.
Source: 09-subdivision.tex:207–292,343–595,617–624,749–760. -/
theorem exists_redo_cover (A : PolynomialFieldFamily d a) :
    ∃ (W : Set (ScalarIdentityPiece A)) (L : Set (ℚ × ℚ)), W.Finite ∧ L.Finite ∧
      (∀ Q ∈ W, ParentWeightedSubdivisions Q ∧ Q.HasLiteralChartAtlas) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ T : ScalarCover A, ∀ k, RedoPiece (T.piece k) ε W L := by
  obtain ⟨W, L, hW, hL, hband, hcover⟩ := exists_tagged_chart_atlas_cover A
  refine ⟨W, L, hW, hL, fun Q hQ => ⟨preparedBandPiece_weightedSubdivisions (hband Q hQ).1
    (hband Q hQ).2, (hband Q hQ).2⟩, fun {ε} hε => ?_⟩
  obtain ⟨T, hT⟩ := hcover hε
  refine ⟨T, fun k => ?_⟩
  obtain ⟨hatlas, htag⟩ := hT k
  rcases htag with hz | hb | ⟨N, ho, hc, hlin⟩
  · exact Or.inl ⟨hz, hatlas.to_hasLiteralStateAtlas⟩
  · exact Or.inr (Or.inl ⟨hb, hatlas⟩)
  · by_cases hst : N.statePower = 1 ∧ N.clockPower = 0
    · obtain ⟨hexp, hclock, Q, hQ, hsub, hcoord, hscalar⟩ := hlin hst.1 hst.2
      exact Or.inr (Or.inr (Or.inr
        ⟨Q, hQ, N, hst.1, hst.2, ho, hc, hexp, hclock, hsub, hcoord, hscalar⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨⟨N, ho, hc, fun hs ht => hst ⟨hs, ht⟩⟩, hatlas⟩))

/-- A redo piece at a quarter of the tolerance is a regular alternative at
the tolerance, or a linear zone of one of the tagged pole-band pieces.
Source: 09-subdivision.tex:50–67,556–558. -/
theorem redoPiece_regular_or_linearZone {P : ScalarIdentityPiece A} {η δ K : ℝ}
    (hη : 0 < η) (hη1 : η < 1) {W : Set (ScalarIdentityPiece A)} {L : Set (ℚ × ℚ)}
    (h : RedoPiece P (η / 4) W L) :
    RegularPieceForm P η δ K ∨ ∃ Q ∈ W, LinearZone Q L P (η / 4) := by
  have hq : η / 4 ≤ η := by linarith
  rcases h with hz | ⟨⟨B, hB⟩, hat⟩ | ⟨⟨N, ho, hc, hlin⟩, hat⟩ | hzone
  · exact Or.inl (Or.inl hz)
  · obtain ⟨B', hB'⟩ := exists_regular_box_of_stateRegular B hB
    obtain ⟨B'', hB''⟩ := regularBox_weaken ⟨B', hB'⟩ hq
    exact Or.inl (Or.inr (Or.inl ⟨B'', hB'', hat⟩))
  · obtain ⟨N', hN', hs, ht⟩ :=
      regular_annulus_of_regionDefinable (by linarith : η / 4 < 1) N ho hc
    refine Or.inl (Or.inr (Or.inr ⟨AnnulusForm.weaken N' hq, hN', hat, fun hs' ht' => ?_⟩))
    exact absurd (ht ▸ ht') (hlin (hs ▸ hs'))
  · exact Or.inr hzone

/-- The regular subdivision at a tolerance chosen after the rate margin and
the amplitude bound of all linear zero-time annuli.
Source: 09-subdivision.tex:556–650. -/
theorem redo_complete_pieces_of_zones (A : PolynomialFieldFamily d a) (ε : ℝ) (hε : 0 < ε) :
    ∃ η δ B : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 / 4 ∧ 0 < δ ∧ 0 ≤ B ∧ 4 * η * B ≤ δ ∧
      ∃ T : ScalarCover A, ∀ k, RegularPieceForm (T.piece k) η δ B := by
  classical
  obtain ⟨W, L, hW, hL, hWw, hcover⟩ := exists_redo_cover A
  have hzone : ∀ Q : W, ∃ δ K η₁ : ℝ, 0 < δ ∧ 0 ≤ K ∧ 0 < η₁ ∧ ∀ η : ℝ, 0 < η → η ≤ η₁ →
      ∀ P : ScalarIdentityPiece A, LinearZone Q L P (η / 4) →
        ∃ D : ScalarPieceSubdivision P, ∀ l, RegularPieceForm (D.piece l) η δ K :=
    fun Q => linearZone_subdivision Q.val hL (hWw Q.val Q.2).1 (hWw Q.val Q.2).2
  haveI : Fintype W := hW.fintype
  choose δ K η₁ hδ hK hη₁ hsub using hzone
  obtain ⟨δm, hδm, hδle⟩ := finite_positive_floor δ hδ
  obtain ⟨ηm, hηm, hηle⟩ := finite_positive_floor η₁ hη₁
  let Ks : ℝ := ∑ Q, K Q
  have hKs : 0 ≤ Ks := Finset.sum_nonneg fun Q _ => hK Q
  have hKle : ∀ Q, K Q ≤ Ks := fun Q =>
    Finset.single_le_sum (fun i _ => hK i) (Finset.mem_univ Q)
  have h41 : (0 : ℝ) < 4 * Ks + 1 := by linarith
  let η := min (min (min ε ηm) (1 / 8)) (δm / (4 * Ks + 1))
  have hη : 0 < η := lt_min (lt_min (lt_min hε hηm) (by norm_num)) (div_pos hδm h41)
  have hηε : η ≤ ε := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηm' : η ≤ ηm := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη8 : η ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hsmall : 4 * η * Ks ≤ δm := by
    have hle : η ≤ δm / (4 * Ks + 1) := min_le_right _ _
    calc 4 * η * Ks ≤ 4 * (δm / (4 * Ks + 1)) * Ks := by
          apply mul_le_mul_of_nonneg_right _ hKs
          exact mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = δm * (4 * Ks / (4 * Ks + 1)) := by ring
      _ ≤ δm * 1 := by
          apply mul_le_mul_of_nonneg_left _ hδm.le
          rw [div_le_one h41]
          linarith
      _ = δm := mul_one δm
  obtain ⟨T, hT⟩ := hcover (show 0 < η / 4 by positivity)
  have hpieces : ∀ k, ∃ D : ScalarPieceSubdivision (T.piece k),
      ∀ l, RegularPieceForm (D.piece l) η δm Ks := by
    intro k
    rcases redoPiece_regular_or_linearZone (δ := δm) (K := Ks) hη (by linarith) (hT k) with
      hr | ⟨Q, hQ, hz⟩
    · exact ⟨identityPieceSubdivision _, fun _ => hr⟩
    · obtain ⟨D, hD⟩ := hsub ⟨Q, hQ⟩ η hη (hηm'.trans (hηle ⟨Q, hQ⟩)) (T.piece k) hz
      exact ⟨D, fun l => (hD l).mono (hδle ⟨Q, hQ⟩) (hKle ⟨Q, hQ⟩)⟩
  choose D hD using hpieces
  refine ⟨η, δm, Ks, hη, hηε, hη8.trans (by norm_num), hδm, hKs, hsmall,
    assembledCover T D, fun k => ?_⟩
  let e := Fintype.equivFin ((j : Fin T.count) × Fin (D j).count)
  exact hD (e.symm k).1 (e.symm k).2

end Hilbert16.ResonantRedo
