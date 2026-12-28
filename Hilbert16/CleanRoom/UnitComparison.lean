import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.UnitCalls
/-! # The analytic calls of a corrected monomial

The correction of an inverted factor reads the stored
reciprocal by arithmetic on the current monomials.
Source: `05-elimination.tex:295–317,408–423,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {f : U.Expression} {g : E.Expression}

theorem carriesCalls.monomial {γ : Space U.m} (calls : g.calls = []) :
    R.carriesCalls h (.monomial γ) g :=
  empty rfl calls

theorem carriesCalls.deriv {i : Fin U.n} {j : Fin E.n}
    (calls : R.carriesCalls h f g) : R.carriesCalls h (.deriv i f) (.deriv j g) := calls

theorem carriesCalls.freeDeriv {i : Fin U.k} {j : Fin E.k}
    (calls : R.carriesCalls h f g) : R.carriesCalls h (.freeDeriv i f) (.freeDeriv j g) := calls

#print axioms carriesCalls.monomial

end Hilbert16.CleanRoom.LiftRequest
