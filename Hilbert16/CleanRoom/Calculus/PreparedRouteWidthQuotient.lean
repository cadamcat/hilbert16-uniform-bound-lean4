import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteLeadingFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromFormation
import Hilbert16.CleanRoom.Tools.PhysicalRegularTaylor
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.PassiveInjection
import Hilbert16.CleanRoom.Tools.ImplicitWidthCurve
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.RelativeMonomialJet
import Hilbert16.CleanRoom.ReciprocalNear
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.BoundedDomain
import Mathlib.Data.Fin.Tuple.Embedding
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.Axis
import Hilbert16.CleanRoom.SchurBlockInverse
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalJetLimits
/-! # The retained monomial normalization of the fitted quotient -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

/-- The selected center width is the literal monomial obtained by dividing
its exponent by the fixed even power.
Source: `05-elimination.tex:750–759`. -/
theorem prepared_centerRoot_as_monomial {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (Q : RealPacketField Tag F n b) (ν : FlagExponent m) (l : ℕ)
    (x : Space (n+k)) :
    preparedCenterRoot Q ν l x =
      Q.monomial (exponentOfCoordinates m ((1 / (2 * (l : ℝ))) • exponentCoordinates m ν)) x := by
  unfold preparedCenterRoot RealPacketField.monomial
  rw [exponentCoordinates_ofCoordinates, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

end Hilbert16.CleanRoom.Route
