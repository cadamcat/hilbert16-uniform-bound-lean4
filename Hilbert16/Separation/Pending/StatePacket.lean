import Hilbert16.Blueprint.CoupledCover
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.Pending.StateGlueLocal
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
/-!
# The coupled packet of a state from its seams

Given seam cutoffs of a state, the coupled pieces where the evaluation
represents their raw labels, their join errors and the sources of the glued
value, the coupled packet is the gluing of the pieces (its value) and of the
band scales (its rates) by the seams. Every local identity of the packet is a
local formula of the gluing at the window points of the coupled domain.
Source: 03-separation.tex:270–294, 1065–1116.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E : PacketEvaluation C T} {sign : Bool} {p : Fin m} {ell : Space m}

/-- The jets of the pieces, extended by zero beyond the level. -/
def pieceJets (piece : ∀ j : Fin m, j ≤ p →
    FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) :
    Fin m → ℂ → ℂ :=
  fun j => if hj : j ≤ p then (piece j hj).jet [] else fun _ => 0

/-- Join constants and join errors of the pieces of one coupling.
Source: 03-separation.tex:270–294, 1065–1102. -/
structure PieceJoinErrors (piece : ∀ j : Fin m, j ≤ p →
    FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (H : RateThreshold m) where
  joinConstant : ℝ
  joinConstant_positive : 0 < joinConstant
  joinPrecision : ℝ
  joinPrecision_positive : 0 < joinPrecision
  /-- The comparison uses the pieces at the same admitted time.
  Source: 03-separation.tex:270–294, 1065–1102. -/
  join_error : ∀ j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
    T.InWindow H z.re →
    ‖(piece j hj.le).jet [] z -
      (piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
        (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
      joinConstant * Real.exp (-joinPrecision * T.path.joinCost j z.re)

/-- Supported sources whose sum is the derivative defect of a glued value.
Source: 03-separation.tex:174–205, 379–411. -/
structure GlueSources (E : PacketEvaluation C T) (sign : Bool) (p : Fin m) (H : RateThreshold m)
    (value : ℂ → ℂ) where
  sourceCount : ℕ
  sourceBand : Fin sourceCount → Fin m
  sourceBand_le : ∀ q, sourceBand q ≤ p
  source : ∀ q, PacketSource E sign (sourceBand q) H
  source_in_band : ∀ q, Function.support (source q).value ⊆
    (T.geometry.room sign (sourceBand q)).domain
  /-- Inner sources stop strictly below the top of their join collar (the gluing weights vanish
  above the middle half), as `CoupledQuantitativeControl.source_owned` asks.
  Source: 03-separation.tex:174–205, 280–284. -/
  source_stops_at_join : ∀ q z, (source q).value z ≠ 0 → sourceBand q < p →
    signedHeight sign z < (T.geometry.room sign (sourceBand q)).good z.re +
      (T.geometry.room sign (sourceBand q)).collarWidth z.re
  /-- The defect is read at the window points of the coupled domain.
  Source: 03-separation.tex:174–205, 379–411. -/
  exact_defect : ∀ z ∈ coupledDomain T.geometry sign p, T.InWindow H z.re →
    fderiv ℝ value z Complex.I - Complex.I * fderiv ℝ value z 1 = ∑ q, (source q).value z

/-- The piece domain contains the window points of a closed interior of the coupled domain. -/
private theorem piece_mem_closed_of_seams {H : RateThreshold m}
    (hdomain : ∀ j : Fin m, j ≤ p → ∀ z ∈ T.admittedRegion H sign j .band,
      (j < p → signedHeight sign z < (T.geometry.room sign j).good z.re +
        (T.geometry.room sign j).collarWidth z.re) →
      z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    {j : Fin m} (hj : j ≤ p) {z : ℂ} (hz : z ∈ coupledClosedInterior T.geometry sign j p)
    (hzc : z ∈ coupledDomain T.geometry sign p) (hwin : T.InWindow H z.re) :
    z ∈ (T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ :=
  ⟨hz.1, hdomain j hj z
    ⟨⟨hz.1, (coupledClosedInterior_below_own_side T.geometry hj hz hzc).le⟩, hwin⟩ (fun h =>
      (hz.2.2 h).trans_lt (by
        have := (T.geometry.room sign j).collar_positive z.re hz.1.1
        linarith))⟩

/-- The piece domains of a band and the next contain the window points of its collar. -/
private theorem piece_mem_collar_of_seams {H : RateThreshold m}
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
  obtain ⟨hnextBand, hown, hnextSide⟩ := collar_inward_next T.geometry hjnext hz
  have hstart := hz.1.1
  have hcommon : T.geometry.commonStart < z.re := by
    rw [← T.geometry.common_start sign j]
    exact hstart
  have ho := (T.geometry.room sign j).ordered z.re hstart
  have hs := (T.geometry.room sign j).side_positive z.re hstart
  have hup := (abs_lt.mp hz.2).2
  have hnest := T.geometry.contours_nested sign j hjnext z.re hcommon
  have ho' := (T.geometry.room sign ⟨j.val + 1, hjnext⟩).ordered z.re hnextBand.1
  have hs' := (T.geometry.room sign ⟨j.val + 1, hjnext⟩).side_positive z.re hnextBand.1
  have hc' := (T.geometry.room sign ⟨j.val + 1, hjnext⟩).collar_positive z.re hnextBand.1
  exact ⟨⟨hz.1, hdomain j hj.le z ⟨⟨hz.1, hown.le⟩, hwin⟩ (fun _ => by linarith)⟩,
    ⟨hnextBand, hdomain ⟨j.val + 1, hjnext⟩
      (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj) z
      ⟨⟨hnextBand, hnextSide.le⟩, hwin⟩ (fun _ => by linarith)⟩⟩

/-- The coupled packet glued by the seams. Each piece lives where the evaluation represents its
raw label, which contains the admitted band below the next collar.
Source: 03-separation.tex:270–294, 1065–1116. -/
def coupledPacketOfSeams {H : RateThreshold m} (σ : StateSeams T H p)
    (hdominance : 2 + (∑ j, |ell j|) ≤ T.geometry.sideWeight)
    (piece : ∀ j : Fin m, j ≤ p →
      FormulaEvaluation E (coupledFormula sign j p ell)
        ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hdomain : ∀ j : Fin m, j ≤ p → ∀ z ∈ T.admittedRegion H sign j .band,
      (j < p → signedHeight sign z < (T.geometry.room sign j).good z.re +
        (T.geometry.room sign j).collarWidth z.re) →
      z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (hsmooth : ∀ j (hj : j ≤ p), ContDiffOn ℝ 1 ((piece j hj).jet [])
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hcentral : ∀ hroot : C.firstBand ≤ p,
      AnalyticOnNhd ℂ ((piece C.firstBand hroot).jet [])
        ((T.geometry.room sign C.firstBand).domain ∩
          E.domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩))
    (J : PieceJoinErrors piece H)
    (S : GlueSources E sign p H (σ.glue sign (pieceJets piece))) :
    CoupledPacket E sign p ell H where
  normalization_dominance := hdominance
  piece := piece
  piece_domain := hdomain
  value := σ.glue sign (pieceJets piece)
  smooth := fun z hz hwin => σ.glue_contDiffAt sign (pieceJets piece) hz
    (fun j hj hzj => by
      rw [show pieceJets piece j = (piece j hj).jet [] from dite_eq_left hj]
      exact (hsmooth j hj).contDiffAt (((bandRoom_domain_isOpen _).inter
        (E.domain_open sign _)).mem_nhds (piece_mem_closed_of_seams hdomain hj hzj hz hwin)))
    (fun j hj hzc => by
      have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
      have hnext : (⟨j.val + 1, hjnext⟩ : Fin m) ≤ p := by
        change j.val + 1 ≤ p.val
        exact Nat.succ_le_of_lt hj
      obtain ⟨ha, hb⟩ := piece_mem_collar_of_seams hdomain hj hjnext hzc hwin
      rw [show pieceJets piece j = (piece j hj.le).jet [] from dite_eq_left hj.le,
        show pieceJets piece ⟨j.val + 1, hjnext⟩ = (piece ⟨j.val + 1, hjnext⟩ hnext).jet [] from
          dite_eq_left hnext]
      exact ⟨(hsmooth j hj.le).contDiffAt (((bandRoom_domain_isOpen _).inter
          (E.domain_open sign _)).mem_nhds ha),
        (hsmooth ⟨j.val + 1, hjnext⟩ hnext).contDiffAt (((bandRoom_domain_isOpen _).inter
          (E.domain_open sign _)).mem_nhds hb)⟩)
  central_holomorphic := fun z hz hwin => by
    have hroot : C.firstBand ≤ p := by
      change C.firstBand.val ≤ p.val
      rw [C.firstBand_zero]
      exact Nat.zero_le _
    have hclosed := coupledInterior_subset_closedInterior _ _ _ _ hz.1
    have hloc := (σ.glue_local sign (pieceJets piece)).1 C.firstBand hroot z hclosed
    rw [show pieceJets piece C.firstBand = (piece C.firstBand hroot).jet [] from dite_eq_left hroot] at hloc
    exact (hcentral hroot z (piece_mem_closed_of_seams hdomain hroot hclosed hz.2 hwin)).congr
      hloc.symm
  interior_identity := fun j hj z hz _ _ => by
    have hloc := (σ.glue_local sign (pieceJets piece)).1 j hj z
      (coupledInterior_subset_closedInterior _ _ _ _ hz)
    rw [show pieceJets piece j = (piece j hj).jet [] from dite_eq_left hj] at hloc
    exact hloc.eq_of_nhds
  closed_interior_local := fun j hj z hz _ _ => by
    have hloc := (σ.glue_local sign (pieceJets piece)).1 j hj z hz
    rwa [show pieceJets piece j = (piece j hj).jet [] from dite_eq_left hj] at hloc
  joinRule := σ.rule sign
  join_left := fun j hj z hz hheight => σ.left sign j hj z hz (by
    have := (T.geometry.room sign j).collar_positive z.re hz.1.1
    linarith)
  join_right := σ.right sign
  interpolation := fun j hj z hz _ _ => by
    have hloc := ((σ.glue_local sign (pieceJets piece)).2.1 j hj z hz).eq_of_nhds
    have hnext : (⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ : Fin m) ≤ p := by
      change j.val + 1 ≤ p.val
      exact Nat.succ_le_of_lt hj
    rw [show pieceJets piece j = (piece j hj.le).jet [] from dite_eq_left hj.le,
      show pieceJets piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ =
        (piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ hnext).jet [] from
        dite_eq_left hnext] at hloc
    exact hloc
  rate := fun l => σ.glue sign (fun j => (T.geometry.determination sign j).scale l)
  rate_smooth := fun l _ => (σ.glue_local sign _).2.2 (fun j =>
    ((((T.geometry.determination sign j).logarithm_smooth l).of_le (by simp)).cexp).mono
      (fun _ hz => T.geometry.domain_inside sign j hz))
  rate_piece := fun j hj l z _ hz _ =>
    ((σ.glue_local sign _).1 j hj z (coupledInterior_subset_closedInterior _ _ _ _ hz)).eq_of_nhds
  rate_interpolation := fun j hj l z _ hz _ => ((σ.glue_local sign _).2.1 j hj z hz).eq_of_nhds
  closed_rate_local := fun j hj l z _ hz _ => (σ.glue_local sign _).1 j hj z hz
  cover := fun z hz => coupled_domain_closed_cover T.geometry sign p z hz
  joinConstant := J.joinConstant
  joinConstant_positive := J.joinConstant_positive
  joinPrecision := J.joinPrecision
  joinPrecision_positive := J.joinPrecision_positive
  join_error := J.join_error
  sourceCount := S.sourceCount
  sourceBand := S.sourceBand
  sourceBand_le := S.sourceBand_le
  source := S.source
  source_in_band := S.source_in_band
  source_stops_at_join := fun q z hz hq => (S.source_stops_at_join q z hz hq).le
  exact_defect := S.exact_defect

end Hilbert16.Separation
