import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceCentral
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceEvaluation
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceSmooth
/-!
# Regular band evaluations from the requested raw labels

Choose the actual formula evaluations once. Their empty jets are
continuously differentiable on every used band, and the central piece is
holomorphic for either side of the same family of evaluations.
Source: 03-separation.tex:114–120,270–294; 04-calculus.tex:101–109.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Requested raw labels construct one family of band evaluations, on the part of each room
where the evaluation represents the raw label, with all the regularity inputs needed for
recoupling. Source: 03-separation.tex:91–120,270–294; 04-calculus.tex:46–77,101–109. -/
theorem exists_regular_pieces (E : PacketEvaluation C T) (p : Fin m) (ell : Space m)
    (hraw : ∀ sign (j : Fin m), j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels) :
    ∃ piece : ∀ sign (j : Fin m), j ≤ p →
        FormulaEvaluation E (coupledFormula sign j p ell)
          ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩),
      (∀ sign j (hj : j ≤ p), ContDiffOn ℝ 1 ((piece sign j hj).jet [])
        ((T.geometry.room sign j).domain ∩
          E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) ∧
      (∀ sign (hroot : C.firstBand ≤ p), AnalyticOnNhd ℂ
        ((piece sign C.firstBand hroot).jet [])
        ((T.geometry.room sign C.firstBand).domain ∩
          E.domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩)) := by
  let piece := fun sign j (hj : j ≤ p) =>
    (exists_coupled_piece_evaluation E sign j p ell (hraw sign j hj)).some
  exact ⟨piece, fun sign j hj => coupledPiece_jet_contDiffOn E sign j p ell (piece sign j hj),
    fun sign hroot => coupledPiece_root_analytic E sign p ell (piece sign C.firstBand hroot)⟩

end Hilbert16.PackageProofs.FiniteChildIsolation
