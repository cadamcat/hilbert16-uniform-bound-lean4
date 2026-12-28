import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticChart
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticOperands
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSlot
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPowerInduction
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledRebuildHead
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedAppend
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedStore
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
/-! # Reading the analytic node of a formula

The common product and the regular operation are those of the
actual selected slots. Append the resulting atom to the whole list,
and then return to the visible slots on the same product and the
same tail of the anchors.
Source: `04-calculus.tex:197–241,407–432,557–615,623–652`. -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)
open Hilbert16.CleanRoom.PositiveAnalytic
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.CleanRoom.Route

variable {Tag : Type} {m n k d s : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {V : ServedChart (Y 0).core} {order : ℕ} {S : ScheduledPreparedState Y B}
  {g : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}

set_option maxHeartbeats 4400000 in
theorem Sourced.analyticOfCharts (sources : S.Sourced V order)
    (close : ∀ K : PacketCore Tag F n b, UsesPaidContinuations K)
    (operands : ∀ K : PacketCore Tag F n b, DerivativeRule.PreparedOperands K)
    (evolution : ∀ K : PacketCore Tag F n b, DirectWindowEvolution K)
    {zone : Set (ComplexSpace n)} (fixed : CommonFrameRooms V zone)
    (wf : Stage.wellFormed Y B (.analytic s g U args)) (slots : Fin s → Fin (S.count + 1))
    (reads : ∀ i, EqOn (S.fields (slots i)).value (PacketFormula.value Y (args i)) (S.fields 0).core.realDomain)
    (append : ∀ {K : PacketCore Tag F n b} {v : ℕ} {chart : ServedChart K}
      {L : Fin v → FrameAtom K}
      (old : SourcedAtPowers chart order L) (regime : PacketRegimeWitness K)
      (A : PacketTuple K s) (coeff : ∀ i, ZeroCoefficientData (A.core i))
      (H : RegularOperation A coeff) (rm : Room A H.domain) (free : rm.free = K.freeDomain)
      (c : Fin v) (pick : Fin s → Fin v),
      rm.ordinary = K.ordinaryDomain → (L c).core = K → (∀ i, (L (pick i)).core = A.core i) →
      (∀ i, (A.core i).tree.array.IsPositive) → H.value = g → H.domain = U →
      ∃ (p : ℝ) (low : 2 < p) (high : p ≤ chart.power) (nextArea : ℕ → Set (ComplexSpace n)),
        Nonempty (ScheduledSourcedChart (chart.atPower p low high) nextArea order (Fin.snoc L (analyticAtom H rm free)))) :
    S.SourcedRead V order (PacketFormula.value Y (.analytic s g U args)) := by
  obtain ⟨ordinary, free, within, regime, A, coeff, H, rm, p, low, high, near, stored, cores, positive,
      operation, domain, box, tail, cut, step⟩ :=
    sources.analyticOperands close operands wf slots reads
  obtain ⟨v, L, index, same, ⟨old⟩⟩ := stored
  have input (i : Fin s) : (L ((index ∘ slots) i)).core = A.core i :=
    (same (slots i)).trans (congrFun cores i).symm
  have active := old.atPowers (close _) (operands _) (evolution _) (area := zone) (fixed.atPower low high)
  obtain ⟨power, low', high', area, ⟨next⟩⟩ := append active regime A coeff H rm tail (index 0)
    (index ∘ slots) box (same 0) input positive operation domain
  have under : power ≤ V.power := le_trans (show power ≤ p from high') high
  have after := next.selectedAppend index
  rw [funext same] at after
  let K := core H rm
  have read : ∃ inside : ∀ i, Inside (S.fields i).core K.ordinaryDomain K.freeDomain,
      ScheduledSourcedOn (((V.restrict S.context).atPower power low' under).recut (inside 0)) area order
        (Fin.snoc (fun i => recut (S.fields i).core K.ordinaryDomain K.freeDomain (inside i)) K) := by
    rw [show K.ordinaryDomain = ordinary from box, show K.freeDomain = free from tail]
    exact ⟨within, after⟩
  obtain ⟨inside, selected⟩ := read
  exact sourcedRead_analytic ⟨zone, fixed⟩ low' under slots reads cut step inside selected

#print axioms Sourced.analyticOfCharts

end Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState
