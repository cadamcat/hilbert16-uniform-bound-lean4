import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteNormalization
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.RealOrdinaryDerivative
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The prepared repeated derivative in the selected direction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

theorem derivative_power_wellFormed (i : Fin (d + 1)) (z : Fin n) (p : ℕ) :
    Stage.wellFormed Y B ((PacketFormula.deriv z)^[p] (.base i)) := by
  induction p with
  | zero => trivial
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    exact ih

/-- Each selected derivative reads the prepared product of its actual
operand. Positivity and the differentiated signed coefficient follow
from the declared rule of every append.
Source: `04-calculus.tex:197–205,356–402`; `05-elimination.tex:710–724`. -/
theorem PreparedFormulaFormation.derivative_power_read
    (laws : PreparedFormulaFormation LaterWords Y B) (ready : PreparedRawReady LaterWords Y)
    (i : Fin (d + 1)) (z : Fin n) (positive : (Y i).Positive)
    {g : Space n → ℝ} (an : AnalyticAt ℝ g b)
    (coeff : ∀ sign, ((Y i).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (p : ℕ) :
    ∃ read : (PreparedState.initial (A := B) ready).Reading
        (value Y ((PacketFormula.deriv z)^[p] (.base i))),
      (read.next.fields read.slot).Positive ∧
        ∀ sign, ((read.next.fields read.slot).core.tree.array sign).coeff 0 =
          realCoefficientGerm (ambientJet (List.replicate p z) g)
            (analyticAt_ambientJet an (List.replicate p z)) := by
  induction p with
  | zero =>
    let S := PreparedState.initial (A := B) ready
    exact ⟨⟨S, PreparedState.Retains.refl S, S.original i, S.value i⟩, positive, coeff⟩
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨before, pos, prior⟩ := ih
    obtain ⟨out, rule, _⟩ := (laws.ordinaryDerivative before.next _ before.slot z
      (derivative_power_wellFormed i z p) before.value).reading_with_rule
    obtain ⟨law, eq⟩ := rule
    let W := before.next.fields before.slot
    let J := Calculation.selectedDerivative W.core law (Fin.castAdd k z)
    refine ⟨out.after before.change, ?_, ?_⟩
    · change (out.next.fields out.slot).core.tree.array.IsPositive
      rw [eq]
      exact J.positive pos
    · intro sign
      change ((out.next.fields out.slot).core.tree.array sign).coeff 0 = _
      rw [eq]
      exact derivativeRealField_zero_coefficient W z J pos (ambientJet (List.replicate p z) g)
        (analyticAt_ambientJet an _) sign (prior sign)

#print axioms PreparedFormulaFormation.derivative_power_read

end Hilbert16.CleanRoom.PacketFormula
