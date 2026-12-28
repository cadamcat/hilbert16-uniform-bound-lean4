import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The transverse germ at the last retained ordinary coordinate -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source}

/-- Both signed limiting germs give the same regular coordinate. -/
def ScheduledTransverse (E : ScheduledPreparedEndpoint source) (i : Fin (E.d + 1)) : Prop :=
  ∃ (g : Space E.n → ℝ) (an : AnalyticAt ℝ g E.b) (z : Fin E.n),
    z.val + 1 = E.n ∧
    (∀ side, ((E.slots i).core.tree.array side).coeff 0 = realCoefficientGerm g an) ∧
    g E.b = 0 ∧ fderiv ℝ g E.b (Pi.single z 1) ≠ 0

/-- The extra ordinary inputs precede the old block. Pullback of
the two limiting germs keeps the regular last derivative and the
zero at the center.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–239,710–729`. -/
theorem ScheduledTransverse.retained {i : Fin (E.d + 1)} (old : ScheduledTransverse E i)
    (p : ScheduledPreparedRetention E D) (passive : p.Passive) (limits : p.zeroCoefficients i) :
    ScheduledTransverse D (p.slot i) := by
  obtain ⟨g, an, z, last, coeff, zero, slope⟩ := old
  let L := coordinateSelector (𝕜 := ℝ) p.ordinary
  have base : L D.b = E.b := funext p.base
  have analytic := an.comp_of_eq (L.analyticAt D.b) base
  refine ⟨g ∘ L, analytic, p.ordinary z, ?_, ?_, (congrArg g base).trans zero, ?_⟩
  · have le : E.n ≤ D.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
    rw [passive.1 z]
    omega
  · intro side
    have same := limits side
    rw [coeff side] at same
    exact same.trans (ComplexOrdinaryGerm.pullback_ofFun L (L.analyticAt D.b) base
      (fun x => (g x : ℂ)) (((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt _).comp an))
  · have dg : HasFDerivAt g (fderiv ℝ g E.b) (L D.b) := by
      rw [base]
      exact an.differentiableAt.hasFDerivAt
    have projection : L (Pi.single (p.ordinary z) (1 : ℝ)) = Pi.single z 1 := by
      funext j
      simp [L, coordinateSelector_apply, Pi.single_apply, p.ordinary.injective.eq_iff]
    rw [(dg.comp D.b L.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, projection]
    exact slope

theorem ScheduledPromotionReplay.transverse {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
    (R : ScheduledPromotionReplay E O w) (i : Fin (E.d + 1)) (old : ScheduledTransverse E i) :
    ScheduledTransverse R.result (R.paired.slot i) :=
  old.retained R.paired R.history.2.1 (R.history.1.arrays i).limits

#print axioms ScheduledTransverse.retained
#print axioms ScheduledPromotionReplay.transverse

end Hilbert16.CleanRoom.Route
