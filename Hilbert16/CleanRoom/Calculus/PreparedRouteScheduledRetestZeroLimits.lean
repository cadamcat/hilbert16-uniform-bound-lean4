import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common ordinary limiting germs of positive retested slots -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} {p : ScheduledPreparedRetention E D}

/-- For positive slots the common physical product and matched clocks
determine both exponent-zero coefficients.
Source: `04-calculus.tex:197–209,561–586,1121–1133`. -/
theorem SameStage.zero_coefficients {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}
    (same : p.SameStage sub compare) (i : Fin (E.d + 1)) : p.zeroCoefficients i := by
  let f : PacketFormula (E.d + 1) E.n E.m E.k := .base i
  obtain ⟨U⟩ := limit_of_positive (E.slots i) (E.chain.rawReady.1.complex i) (E.chain.solverReady.2.1 i)
  obtain ⟨W⟩ := limit_of_positive (D.slots (p.slot i)) (D.chain.rawReady.1.complex (p.slot i))
    (D.chain.solverReady.2.1 (p.slot i))
  have readU : EqOn (E.slots i).value (PacketFormula.value E.slots f) (E.slots i).core.realDomain :=
    fun _ _ => rfl
  have readW : EqOn (D.slots (p.slot i)).value (PacketFormula.value D.slots (p.raise f))
      (D.slots (p.slot i)).core.realDomain := fun _ _ => rfl
  obtain ⟨rU, hrU, hU⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := E.anchors) U
    (E.chain.rawReady.2.2.1 i) readU
  obtain ⟨rW, hrW, hW⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := D.anchors) W
    (D.chain.rawReady.2.2.1 (p.slot i)) readW
  have limits := same.matched_ordinary_limits f hrU hrW hU hW
  intro sign
  change ((D.slots (p.slot i)).core.tree.array sign).coeff 0 =
    p.coefficientPullback (((E.slots i).core.tree.array sign).coeff 0)
  rw [U.zero_coefficient sign, W.zero_coefficient sign]
  apply Subtype.ext
  change ((fun t : Space D.n => (W.value t : ℂ)) : Germ (𝓝 D.b) ℂ) =
    ((fun t : Space D.n => (U.value (t ∘ p.ordinary) : ℂ)) : Germ (𝓝 D.b) ℂ)
  exact Germ.coe_eq.mpr (limits.mono fun _ eq => congrArg Complex.ofReal eq)

#print axioms SameStage.zero_coefficients

/-- A fixed implication between the slot comparisons can be applied
on the current charts and at each matched earlier position.
Source: `04-calculus.tex:1121–1133`. -/
theorem Chronological.of_slot_implication {sub : ℕ → ℕ} {before after : SlotComparison source}
    (prior : p.Chronological sub before)
    (imp : ∀ (U W : ScheduledPreparedEndpoint source) (g : ScheduledPreparedRetention U W) i,
      before U W g i → after U W g i) :
    p.Chronological sub after := by
  obtain ⟨stage, passive, skip, bound, selected, matched⟩ := prior
  refine ⟨⟨stage.strict, stage.anchors, stage.clock, stage.common,
    fun i => imp E D p i (stage.arrays i)⟩, passive, skip, bound, selected, ?_⟩
  apply matched.imp
  intro old new pair
  obtain ⟨g, seq, stage, slots, instruction, clock, deep, inputs⟩ := pair
  exact ⟨g, seq, ⟨stage.strict, stage.anchors, stage.clock, stage.common,
    fun i => imp old.before new.before g i (stage.arrays i)⟩, slots, instruction, clock, deep, inputs⟩

/-- An exact signed retest also gives the ordinary limiting comparisons
along the same selected recipe.
Source: `04-calculus.tex:1090–1101,1121–1133`. -/
theorem Chronological.zero_coefficients {sub : ℕ → ℕ} (prior : p.Chronological sub) :
    p.Chronological sub (fun _ _ g => g.zeroCoefficients) := by
  refine prior.of_slot_implication fun _ _ g i arrays side => ?_
  have coeff := arrays.1 side 0
  rw [show raiseExponent g.node 0 = 0 from (raiseExponentAdd g.node).map_zero] at coeff
  exact coeff

#print axioms Chronological.zero_coefficients

end Hilbert16.CleanRoom.ScheduledPreparedRetention
