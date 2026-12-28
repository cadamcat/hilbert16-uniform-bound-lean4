import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.RegularPieces
import Hilbert16.PackageProofs.TerminalIsolation.Thresholds
import Hilbert16.PackageProofs.TerminalIsolation.UniformPieceSourceData
import Hilbert16.Separation.RateDefects
/-!
# Common regular band pieces and their supported sources

The actual common family supplies regular evaluations on every used band.
One threshold and prefactor control their finite source lists uniformly.
Source: 03-separation.tex:174–205,270–294,1118–1147,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The common differentiated bounds produce all actual band evaluations
and supported defects with one positive precision and one prefactor. -/
theorem probe_terminal_piece_data {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (p : Fin m) (ell : Space m)
    (raw : ∀ sign (j : Fin m), j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (zeroth : [] ∈ R.derivatives) :
    ∃ piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S.evaluation q)
        (coupledFormula sign j p ell)
        (((S.family.test q).geometry.room sign j).domain ∩
          (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩),
      (∀ q sign j (hj : j ≤ p), ContDiffOn ℝ 1 ((piece q sign j hj).jet [])
        (((S.family.test q).geometry.room sign j).domain ∩
          (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) ∧
      (∀ q sign (hroot : C.firstBand ≤ p), AnalyticOnNhd ℂ
        ((piece q sign C.firstBand hroot).jet [])
        (((S.family.test q).geometry.room sign C.firstBand).domain ∩
          (S.evaluation q).domain sign
            ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)) ∧
      ∃ H₀ : RateThreshold m, Hilbert16.PackageProofs.TerminalIsolation.familyGate S.family H₀ ∧
        Hilbert16.PackageProofs.TerminalIsolation.ThresholdAbove S.family H₀ S.bounds.threshold ∧
        ∃ K : ℝ, 0 < K ∧ ∀ H : RateThreshold m,
          Hilbert16.PackageProofs.TerminalIsolation.ThresholdAbove S.family H H₀ →
          ∀ q sign (j : Fin m) (hj : j ≤ p),
            ∃ (count : ℕ) (source : Fin count → PacketSource (S.evaluation q) sign j H),
              count ≤ S.bounds.sourceCount + m * m * S.bounds.sourceCount ∧
              (∀ l, Function.support (source l).value ⊆
                ((S.family.test q).geometry.room sign j).domain) ∧
              (∀ z ∈ (S.family.test q).admittedRegion H sign j .band,
                z ∈ (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ →
                Hilbert16.Separation.pathDefect ((piece q sign j hj).jet []) z =
                  ∑ l, (source l).value z) ∧
              ∀ l, S.bounds.sourcePrecision / 2 ≤ (source l).precision ∧
                (source l).prefactor ≤ K ∧ S.bounds.sourcePrecision / 2 ≤ (source l).costLower := by
  classical
  choose piece regular central using fun q =>
    Hilbert16.PackageProofs.TerminalIsolation.exists_regular_pieces (S.evaluation q) p ell raw
  obtain ⟨H₀, hgate, hAbove, K, hK, data⟩ :=
    Hilbert16.PackageProofs.TerminalIsolation.exists_uniform_piece_source_data S.bounds p ell raw zeroth
  exact ⟨piece, regular, central, H₀, hgate, hAbove, K, hK,
    fun H hH q sign j hj => data H hH q sign j hj (piece q sign j hj)⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
