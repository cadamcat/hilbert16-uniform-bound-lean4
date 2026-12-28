import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.AnalyticInputs
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CoupledCover
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.GlueRegularity
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.GluedPieceValues
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamGlue
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceCentral
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.PackageProofs.WeightedMaximum.NamedPieces
/-!
# The packet of the original seam gluing

The literal glued value and the glued scales satisfy the packet identities.
The original scalar join estimates and finite supported sources are retained.
Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E : PacketEvaluation C T} {sign : Bool} {p : Fin m} {ell : Space m} {H : RateThreshold m}

/-- A closed interior point of a band in the coupled domain lies at or below the band's side. -/
theorem coupledClosedInterior_belowSide {P : FreePath F} (geometry : AngularGeometry P)
    {j q : Fin m} (hjq : j ≤ q) {z : ℂ}
    (hz : z ∈ coupledClosedInterior geometry sign j q) (hzc : z ∈ coupledDomain geometry sign q) :
    z ∈ (geometry.room sign j).belowSide := by
  refine ⟨hz.1, ?_⟩
  by_cases hj : j < q
  · have hstart := hz.1.1
    have ho := (geometry.room sign j).ordered z.re hstart
    have hc := (geometry.room sign j).collar_positive z.re hstart
    have hs := (geometry.room sign j).side_positive z.re hstart
    have h := hz.2.2 hj
    linarith [ho.2.1]
  · have hjeq : j = q := le_antisymm hjq (not_lt.mp hj)
    subst hjeq
    exact (Hilbert16.PackageProofs.SourceEnvelope.coupledDomain_below_outer_side geometry hzc).le

/-- A collar point of a band lies below the side of that band and of the next band, and below
the entering collar's top of the next band. -/
theorem coupledCollar_belowSide_next {P : FreePath F} (geometry : AngularGeometry P)
    {j : Fin m} (hj : j.val + 1 < m) {z : ℂ} (hz : z ∈ (geometry.room sign j).collar) :
    z ∈ (geometry.room sign j).belowSide ∧ z ∈ (geometry.room sign ⟨j.val + 1, hj⟩).belowSide ∧
      signedHeight sign z < (geometry.room sign ⟨j.val + 1, hj⟩).good z.re +
        (geometry.room sign ⟨j.val + 1, hj⟩).collarWidth z.re := by
  have hstart := hz.1.1
  have hcommon : geometry.commonStart < z.re := by
    rw [← geometry.common_start sign j]
    exact hstart
  have hnext := Hilbert16.PackageProofs.WeightedMaximum.next_band_of_collar geometry hj hz
  have ho := (geometry.room sign j).ordered z.re hstart
  have hs := (geometry.room sign j).side_positive z.re hstart
  have hup := (abs_lt.mp hz.2).2
  have hnest := geometry.contours_nested sign j hj z.re hcommon
  have ho' := (geometry.room sign ⟨j.val + 1, hj⟩).ordered z.re hnext.1
  have hs' := (geometry.room sign ⟨j.val + 1, hj⟩).side_positive z.re hnext.1
  have hc' := (geometry.room sign ⟨j.val + 1, hj⟩).collar_positive z.re hnext.1
  exact ⟨⟨hz.1, by linarith [ho.2.1]⟩, ⟨hnext, by linarith [ho'.2.1]⟩, by linarith⟩

/-- The piece domain contains the window points of a closed interior of the coupled domain. -/
theorem coupledPiece_mem_closed
    (hdomain : ∀ j : Fin m, j ≤ p → ∀ z ∈ T.admittedRegion H sign j .band,
      (j < p → signedHeight sign z < (T.geometry.room sign j).good z.re +
        (T.geometry.room sign j).collarWidth z.re) →
      z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    {j : Fin m} (hj : j ≤ p) {z : ℂ} (hz : z ∈ coupledClosedInterior T.geometry sign j p)
    (hzc : z ∈ coupledDomain T.geometry sign p) (hwin : T.InWindow H z.re) :
    z ∈ (T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ :=
  ⟨hz.1, hdomain j hj z ⟨coupledClosedInterior_belowSide T.geometry hj hz hzc, hwin⟩ (fun h =>
    (hz.2.2 h).trans_lt (by
      have := (T.geometry.room sign j).collar_positive z.re hz.1.1
      linarith))⟩

/-- The piece domains of a band and the next contain the window points of its collar. -/
theorem coupledPiece_mem_collar
    (hdomain : ∀ j : Fin m, j ≤ p → ∀ z ∈ T.admittedRegion H sign j .band,
      (j < p → signedHeight sign z < (T.geometry.room sign j).good z.re +
        (T.geometry.room sign j).collarWidth z.re) →
      z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    {j : Fin m} (hj : j < p) (hjnext : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).collar) (hwin : T.InWindow H z.re) :
    z ∈ (T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ ∧
      z ∈ (T.geometry.room sign ⟨j.val + 1, hjnext⟩).domain ∩
        E.domain sign ⟨(⟨j.val + 1, hjnext⟩ : Fin m).castSucc,
          prefixCoefficients ell ⟨j.val + 1, hjnext⟩⟩ := by
  obtain ⟨hb, hb', ht'⟩ := coupledCollar_belowSide_next T.geometry hjnext hz
  refine ⟨⟨hz.1, hdomain j hj.le z ⟨hb, hwin⟩ (fun _ => by
    have := (abs_lt.mp hz.2).2
    linarith)⟩, ⟨hb'.1, hdomain ⟨j.val + 1, hjnext⟩
      (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj) z ⟨hb', hwin⟩ (fun _ => ht')⟩⟩

/-- Construct the native coupled packet from the actual seams and plain
join and source components, without selecting new values or scales. Each piece lives where the
evaluation represents its raw label, which contains the admitted band below the next collar.
Source: 03-separation.tex:91–112,270–294,1065–1116. -/
def packetOfSourceData
    (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1)
    (hdominance : 2 + (∑ j, |ell j|) ≤ T.geometry.sideWeight)
    (piece : ∀ j : Fin m, j ≤ p →
      FormulaEvaluation E (coupledFormula sign j p ell)
        ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hdomain : ∀ j : Fin m, j ≤ p → ∀ z ∈ T.admittedRegion H sign j .band,
      (j < p → signedHeight sign z < (T.geometry.room sign j).good z.re +
        (T.geometry.room sign j).collarWidth z.re) →
      z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (KJ β : ℝ) (hKJ : 0 < KJ) (hβ : 0 < β)
    (hjoin : ∀ j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      T.InWindow H z.re →
      ‖(piece j hj.le).jet [] z -
        (piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
          (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
        KJ * Real.exp (-β * T.path.joinCost j z.re))
    (total : ℕ) (band : Fin total → Fin m) (hband : ∀ q, band q ≤ p)
    (source : ∀ q, PacketSource E sign (band q) H)
    (hsupp : ∀ q, Function.support (source q).value ⊆ (T.geometry.room sign (band q)).domain)
    (hstop : ∀ q z, (source q).value z ≠ 0 → band q < p →
      signedHeight sign z < (T.geometry.room sign (band q)).good z.re +
        (T.geometry.room sign (band q)).collarWidth z.re)
    (hexact : ∀ z ∈ coupledDomain T.geometry sign p, T.InWindow H z.re →
      fderiv ℝ (seamGlue rule sign (bandPieceJets piece)) z Complex.I -
        Complex.I * fderiv ℝ (seamGlue rule sign (bandPieceJets piece)) z 1 =
          ∑ q, (source q).value z) :
    CoupledPacket E sign p ell H where
  normalization_dominance := hdominance
  piece := piece
  piece_domain := hdomain
  value := seamGlue rule sign (bandPieceJets piece)
  smooth := fun z hz hwin => seamGlue_contDiffAt rule left right sign (bandPieceJets piece) hz
    (fun j hj hzj => (bandPieceJets_contDiffOn piece j).contDiffAt
      (((Hilbert16.PackageProofs.FiniteChildIsolation.bandRoom_domain_isOpen _).inter (E.domain_open sign _)).mem_nhds
        (coupledPiece_mem_closed hdomain hj hzj hz hwin)))
    (fun j hj hzc => by
      have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
      obtain ⟨ha, hb⟩ := coupledPiece_mem_collar hdomain hj hjnext hzc hwin
      exact ⟨(bandPieceJets_contDiffOn piece j).contDiffAt
          (((Hilbert16.PackageProofs.FiniteChildIsolation.bandRoom_domain_isOpen _).inter (E.domain_open sign _)).mem_nhds
            ha),
        (bandPieceJets_contDiffOn piece ⟨j.val + 1, hjnext⟩).contDiffAt
          (((Hilbert16.PackageProofs.FiniteChildIsolation.bandRoom_domain_isOpen _).inter (E.domain_open sign _)).mem_nhds
            hb)⟩)
  central_holomorphic := fun z hz hwin => by
    have hroot : C.firstBand ≤ p := by
      change C.firstBand.val ≤ p.val
      rw [C.firstBand_zero]
      exact Nat.zero_le _
    have hloc := (seamGlue_local rule left right sign (bandPieceJets piece)).1 C.firstBand hroot z
      (⟨hz.1.1, fun h => (hz.1.2.1 h).le, fun h => (hz.1.2.2 h).le⟩)
    rw [show bandPieceJets piece C.firstBand = (piece C.firstBand hroot).jet [] from dite_eq_left hroot] at hloc
    have hzD := coupledPiece_mem_closed hdomain hroot
      ⟨hz.1.1, fun h => (hz.1.2.1 h).le, fun h => (hz.1.2.2 h).le⟩ hz.2 hwin
    exact (coupledPiece_root_analytic E sign p ell (piece C.firstBand hroot) z hzD).congr hloc.symm
  interior_identity := fun j hj z hz _ _ => by
    have hloc := (seamGlue_local rule left right sign (bandPieceJets piece)).1 j hj z
      (⟨hz.1, fun h => (hz.2.1 h).le, fun h => (hz.2.2 h).le⟩)
    rw [show bandPieceJets piece j = (piece j hj).jet [] from dite_eq_left hj] at hloc
    exact hloc.eq_of_nhds
  closed_interior_local := fun j hj z hz _ _ => by
    have hloc := (seamGlue_local rule left right sign (bandPieceJets piece)).1 j hj z hz
    rwa [show bandPieceJets piece j = (piece j hj).jet [] from dite_eq_left hj] at hloc
  joinRule := rule sign
  join_left := fun j hj z hz hheight => left sign j hj z hz (by
    have := (T.geometry.room sign j).collar_positive z.re hz.1.1
    linarith)
  join_right := right sign
  interpolation := fun j hj z hz _ _ => by
    have hloc := ((seamGlue_local rule left right sign (bandPieceJets piece)).2.1 j hj z hz).eq_of_nhds
    have hnext : (⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ : Fin m) ≤ p := by
      change j.val + 1 ≤ p.val
      exact Nat.succ_le_of_lt hj
    rw [show bandPieceJets piece j = (piece j hj.le).jet [] from dite_eq_left hj.le,
      show bandPieceJets piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ =
        (piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ hnext).jet [] from
        dite_eq_left hnext] at hloc
    exact hloc
  rate := fun l => seamGlue rule sign (fun j => (T.geometry.determination sign j).scale l)
  rate_smooth := fun l _ => (seamGlue_local rule left right sign _).2.2 (fun j =>
    ((((T.geometry.determination sign j).logarithm_smooth l).of_le (by simp)).cexp).mono
      (fun _ hz => T.geometry.domain_inside sign j hz))
  rate_piece := fun j hj l z _ hz _ =>
    ((seamGlue_local rule left right sign _).1 j hj z (⟨hz.1, fun h => (hz.2.1 h).le, fun h => (hz.2.2 h).le⟩)).eq_of_nhds
  rate_interpolation := fun j hj l z _ hz _ => ((seamGlue_local rule left right sign _).2.1 j hj z hz).eq_of_nhds
  closed_rate_local := fun j hj l z _ hz _ => (seamGlue_local rule left right sign _).1 j hj z hz
  cover := fun z hz => coupled_domain_closed_cover T.geometry sign p z hz
  joinConstant := KJ
  joinConstant_positive := hKJ
  joinPrecision := β
  joinPrecision_positive := hβ
  join_error := hjoin
  sourceCount := total
  sourceBand := band
  sourceBand_le := hband
  source := source
  source_in_band := hsupp
  source_stops_at_join := fun q z hz hq => (hstop q z hz hq).le
  exact_defect := hexact


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
