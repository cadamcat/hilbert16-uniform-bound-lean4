import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceSmooth
/-!
# The band values in a finite gluing

Extend the actual empty jets by zero past the selected level. The extended
family is continuously differentiable on every original band room.
Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic (pathDefect pathDefect_congr pathDefect_add pathDefect_mul)
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E : PacketEvaluation C T} {sign : Bool} {p : Fin m} {ell : Space m}

def bandPieceJets (piece : ∀ j : Fin m, j ≤ p →
    FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) :
    Fin m → ℂ → ℂ :=
  fun j => if hj : j ≤ p then (piece j hj).jet [] else fun _ => 0

theorem bandPieceJets_contDiffOn
    (piece : ∀ j : Fin m, j ≤ p → FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (j : Fin m) :
    ContDiffOn ℝ 1 (bandPieceJets piece j)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) := by
  unfold bandPieceJets
  split_ifs with hj
  · exact coupledPiece_jet_contDiffOn E sign j p ell (piece j hj)
  · exact contDiffOn_const

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
