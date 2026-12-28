import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDerivativeCoordinate
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegularSlot
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The regular derivative equation on a scheduled graph -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

/-- The chosen reading of a repeated ordinary derivative is positive.
Its two zero coefficients agree with those of the derivative packet
by uniqueness of the ordinary limit on the common physical inputs.
Source: `04-calculus.tex:197–205,356–402,561–586`, `05-elimination.tex:710–724`. -/
theorem ScheduledPreparedFormationOn.directional_slot {N : ℕ} {c : Space N}
    {Z : Fin (d + 1) → RealPacketField Tag F N c} {C : PacketRegimeWitness (Z 0).core}
    (formation : ScheduledPreparedFormationOn source) (J : ScheduledPreparedChain source free Z C)
    (i : Fin (d + 1)) (z : Fin N) (p : ℕ) {g : Space N → ℝ} (an : AnalyticAt ℝ g c)
    (coeff : ∀ side, ((Z i).core.tree.array side).coeff 0 = realCoefficientGerm g an) :
    ∃ read : ScheduledPreparedState.Reading Z C (value Z ((PacketFormula.deriv z)^[p] (.base i))),
      (read.next.fields read.slot).Positive ∧
      ∀ side, ((read.stored (Fin.last (d + 1))).core.tree.array side).coeff 0 =
        realCoefficientGerm (ambientJet (List.replicate p z) g)
          (analyticAt_ambientJet an (List.replicate p z)) := by
  obtain ⟨R, law, pos, cut, read, rule⟩ := selected_directional_jet_coefficient
    (J.rawReady.1.complex i) (J.rawReady.2.2.1 i) (fun _ _ => rfl) (J.solverReady.2.1 i) an coeff z p
  have asJet : value Z ((PacketFormula.deriv z)^[p] (.base i)) =
      ambientJet (List.replicate p (Fin.castAdd k z)) (Z i).value :=
    eval_iterate_deriv (.base i) z (fun j => (Z j).value) (Z 0).scale p
  rw [← asJet] at read
  obtain ⟨out⟩ := formation (ScheduledPreparedRawStack.start J) _ (derivative_power_wellFormed i z p)
  have outPos := out.positive_of_bound (boundedNear_of_restriction (A := C) cut read law pos)
  obtain ⟨L⟩ := out.ordinary_limit outPos
  obtain ⟨M⟩ := limit_of_positive R law pos
  have equal := ordinary_limits_of_common_value C out.restriction cut out.value_on_result read L M
  have germ : realCoefficientGerm L.value L.analytic_at = realCoefficientGerm M.value M.analytic_at := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact equal.mono fun _ eq => congrArg (fun t : ℝ => (t : ℂ)) eq
  refine ⟨out, outPos, fun side => ?_⟩
  rw [out.stored_last]
  exact (L.zero_coefficient side).trans (germ.trans ((M.zero_coefficient side).symm.trans (rule side)))

/-- Store the transverse equation and retain its regular graph
on the restricted ambient product.
Source: `04-calculus.tex:197–241,943–953,1068–1105`, `05-elimination.tex:710–748`. -/
structure ScheduledDerivativeSection (H : ScheduledPreparedChain source free Y B)
    (i : Fin (d + 1)) (p : ℕ) where
  read : ScheduledPreparedState.Reading Y B (value Y ((PacketFormula.deriv (Fin.last n))^[p] (.base i)))
  positive : (read.next.fields read.slot).Positive
  regular : Stage.Regular read.stored (fun _ : Fin 1 => Fin.last (d + 1))
  step : ScheduledPreparedRegularStep (Stage.system read.stored (fun _ : Fin 1 => Fin.last (d + 1))
    (H.absorb _ (derivative_power_wellFormed i (Fin.last n) p) read positive).solverReady regular)
    read.stored read.storedMap.anchors

/-- A nonzero next derivative at a vanishing jet gives a regular
last-coordinate equation on the actual stored product.
Source: `05-elimination.tex:710–748`. -/
theorem ScheduledPreparedRouteLaws.derivative_section (laws : ScheduledPreparedRouteLaws source)
    (H : ScheduledPreparedChain source free Y B) (i : Fin (d + 1)) (p : ℕ)
    {g : Space (n + 1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (lower : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) = 0)
    (top : iteratedFDeriv ℝ (p+1) g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0) :
    Nonempty (ScheduledDerivativeSection H i p) := by
  obtain ⟨read, positive, rule⟩ := ScheduledPreparedFormationOn.directional_slot laws.formation H i (Fin.last n) p an coeff
  let J := H.absorb _ (derivative_power_wellFormed i (Fin.last n) p) read positive
  obtain ⟨zero, slope⟩ := derivative_germ_regular an (Fin.last n) p lower top
  have regular := Stage.regular_slot read.stored (Fin.last (d+1))
    (analyticAt_ambientJet an (List.replicate p (Fin.last n))) rule zero slope
  obtain ⟨step⟩ := laws.solves J (fun _ : Fin 1 => Fin.last (d + 1)) regular
  exact ⟨⟨read, positive, regular, step⟩⟩

#print axioms ScheduledPreparedFormationOn.directional_slot
#print axioms ScheduledPreparedRouteLaws.derivative_section

end Hilbert16.CleanRoom.Route
