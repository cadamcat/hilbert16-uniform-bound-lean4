import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The prepared regular derivative coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft Hilbert16.EliminationCharts

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

theorem derivative_germ_regular {g : Space n → ℝ} (an : AnalyticAt ℝ g b) (z : Fin n) (p : ℕ)
    (lower : iteratedFDeriv ℝ p g b (fun _ => Pi.single z 1) = 0)
    (top : iteratedFDeriv ℝ (p + 1) g b (fun _ => Pi.single z 1) ≠ 0) :
    let w := ambientJet (List.replicate p z) g
    w b = 0 ∧ fderiv ℝ w b (Pi.single z 1) ≠ 0 := by
  refine ⟨(repeated_jet an z p).trans lower, ?_⟩
  have derivative := (repeated_jet an z (p + 1)).trans_ne top
  erw [List.replicate_succ] at derivative
  exact derivative

/-- The order just below the first nonzero homogeneous term gives
the regular coordinate on the actual prepared derivative room.
Source: `04-calculus.tex:197–221,356–402`; `05-elimination.tex:710–728`. -/
theorem PreparedFormulaFormation.derivative_coordinate
    (laws : PreparedFormulaFormation LaterWords Y B) (ready : PreparedRawReady LaterWords Y)
    (i : Fin (d + 1)) (z : Fin n) (p : ℕ) (positive : (Y i).Positive)
    {g : Space n → ℝ} (an : AnalyticAt ℝ g b)
    (coeff : ∀ sign, ((Y i).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (lower : iteratedFDeriv ℝ p g b (fun _ => Pi.single z 1) = 0)
    (top : iteratedFDeriv ℝ (p + 1) g b (fun _ => Pi.single z 1) ≠ 0) :
    let w := ambientJet (List.replicate p z) g
    ∃ read : (PreparedState.initial (A := B) ready).Reading
        (value Y ((PacketFormula.deriv z)^[p] (.base i))),
      (read.next.fields read.slot).Positive ∧
        (∀ sign, ((read.next.fields read.slot).core.tree.array sign).coeff 0 =
          realCoefficientGerm w (analyticAt_ambientJet an (List.replicate p z))) ∧
        Nonempty (OrdinaryPacketLimit (read.next.fields read.slot)) ∧
        w b = 0 ∧ fderiv ℝ w b (Pi.single z 1) ≠ 0 := by
  obtain ⟨read, pos, exactCoeff⟩ := laws.derivative_power_read ready i z positive an coeff p
  exact ⟨read, pos, exactCoeff, read.ordinary_limit pos, derivative_germ_regular an z p lower top⟩

#print axioms derivative_germ_regular
#print axioms PreparedFormulaFormation.derivative_coordinate

end Hilbert16.CleanRoom.PacketFormula
