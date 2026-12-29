import Hilbert16.PackageProofs.FiniteChildIsolation.PieceEvaluation
import Hilbert16.ZeroTargets.AnalyticDepth
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.ChildOldJoinErrors
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
/-!
# Labels, inputs, costs and raw-domain coverage

Source: 03-separation.tex:901–907,1045–1058,1065–1116,1243–1256.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.PackageProofs.ChildUpgradeTransport

/-- Tests on the same path inputs share their join costs. -/
theorem samePacketPath_joinCost_eq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (U : PacketTest F n b R')
    (h : SamePacketPath T U) (i : Fin m) (u : ℝ) :
    T.path.joinCost i u = U.path.joinCost i u := by
  obtain ⟨_, href, _, _, _, _⟩ := h
  have hi : T.path.referenceLog i = U.path.referenceLog i :=
    congrFun href i
  show Real.exp (T.path.referenceLog i u) / deriv (T.path.referenceLog i) u
    = Real.exp (U.path.referenceLog i u) / deriv (U.path.referenceLog i) u
  rw [hi]

/-- Tests on the same path inputs share their input function. -/
theorem samePacketPath_input_eq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (U : PacketTest F n b R')
    (h : SamePacketPath T U) : T.input = U.input := by
  obtain ⟨hfree, _, _, _, _, hord⟩ := h
  funext z
  simp only [PacketTest.input, hfree, hord]

end Hilbert16.PackageProofs.ChildUpgradeTransport
