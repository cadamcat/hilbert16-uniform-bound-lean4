import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedSums
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The prepared even sum of lower derivatives -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

private theorem bounded_power {v : Space (n + k) → ℝ} (bounded : BoundedNear B.point b v) (q : ℕ) :
    BoundedNear B.point b (fun x => v x ^ q) := by
  induction q with
  | zero =>
    simp only [pow_zero]
    exact bounded_ordinary (v := fun _ => 1) continuousAt_const _
  | succ q ih =>
    simpa only [pow_succ] using ih.mul bounded

/-- Each lower derivative bounds the literal formula on an ordinary
neighborhood before the center is projected. Source: `04-calculus.tex:197–205,561–586`;
`05-elimination.tex:737–748`. -/
theorem PreparedFormulaFormation.centerSum_bound
    (laws : PreparedFormulaFormation LaterWords Y B) (ready : PreparedRawReady LaterWords Y)
    (i : Fin (d + 1)) (z : Fin n) (p l q : ℕ) (positive : (Y i).Positive)
    {g : Space n → ℝ} (an : AnalyticAt ℝ g b)
    (coeff : ∀ sign, ((Y i).core.tree.array sign).coeff 0 = realCoefficientGerm g an) :
    BoundedNear B.point b (value Y ((PacketFormula.base i).centerSum z p l q)) := by
  have eq : value Y ((PacketFormula.base i).centerSum z p l q) =
      fun x => ∑ j ∈ Finset.range q, value Y ((PacketFormula.deriv z)^[j] (.base i)) x ^ (2 * (l / (p - j))) := by
    funext x
    exact eval_centerSum (.base i) z p l (fun e => (Y e).value) (Y 0).scale x q
  rw [eq]
  refine BoundedNear.sum (Finset.range q) _ (fun j _ => ?_)
  obtain ⟨read, pos, _⟩ := laws.derivative_power_read ready i z positive an coeff j
  have bound := boundedNear_of_restriction (A := B) read.restriction read.value_on_result
    (read.next.ready.1.complex read.slot) pos
  exact bounded_power bound _

/-- The selected center sum is positive on its prepared room. Its
real bounds are paid by the finitely many actual lower derivatives.
Source: `04-calculus.tex:191–241,561–586,607–615`; `05-elimination.tex:737–748`. -/
theorem PreparedFormulaFormation.centerSum_read
    (laws : PreparedFormulaFormation LaterWords Y B) (ready : PreparedRawReady LaterWords Y)
    (i : Fin (d + 1)) (z : Fin n) (p l q : ℕ) (positive : (Y i).Positive)
    {g : Space n → ℝ} (an : AnalyticAt ℝ g b)
    (coeff : ∀ sign, ((Y i).core.tree.array sign).coeff 0 = realCoefficientGerm g an) :
    let f := (PacketFormula.base i).centerSum z p l q
    ∃ read : (PreparedState.initial (A := B) ready).Reading (value Y f),
      (read.next.fields read.slot).Positive ∧ Nonempty (OrdinaryPacketLimit (read.next.fields read.slot)) := by
  have admissible (j : ℕ) : Stage.wellFormed Y B ((PacketFormula.base i).centerSum z p l j) := by
    induction j with
    | zero => trivial
    | succ j ih =>
      exact ⟨ih, admissible_pow _ (derivative_power_wellFormed i z j) _⟩
  obtain ⟨read⟩ := laws.evaluate _ (admissible q) (PreparedState.initial (A := B) ready)
  have pos := read.positive_of_bound (laws.centerSum_bound ready i z p l q positive an coeff)
  exact ⟨read, pos, read.ordinary_limit pos⟩

#print axioms PreparedFormulaFormation.centerSum_bound
#print axioms PreparedFormulaFormation.centerSum_read

end Hilbert16.CleanRoom.PacketFormula
