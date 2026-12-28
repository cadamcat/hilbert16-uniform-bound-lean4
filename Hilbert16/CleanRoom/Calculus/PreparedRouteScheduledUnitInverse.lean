import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMonomialLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Regular inversion on the actual receiving product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {f : PacketFormula (D.d + 1) D.n D.m D.k}

theorem scheduled_inverse_limit (D : ScheduledPreparedEndpoint source)
    (f : PacketFormula (D.d + 1) D.n D.m D.k) {c : ℝ} (nonzero : c ≠ 0)
    (limit : Tendsto (value D.slots f) D.sourceFilter (𝓝 c)) :
    Tendsto (value D.slots f.unitInverse) D.sourceFilter (𝓝 c⁻¹) :=
  (limit.inv₀ nonzero).congr fun x => (f.eval_unitInverse _ _ x).symm

/-- Check the analytic argument on an ordinary neighborhood
before taking the reciprocal. Source: `04-calculus.tex:197–205,245–285`,
`05-elimination.tex:295–332`. -/
theorem scheduled_inverse_admissible (D : ScheduledPreparedEndpoint source)
    (f : PacketFormula (D.d + 1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
    {c : ℝ} (nonzero : c ≠ 0) (limit : Tendsto (value D.slots f) D.sourceFilter (𝓝 c)) :
    Stage.wellFormed D.slots D.anchors f.unitInverse := by
  have bounded := ScheduledPreparedEndpoint.bounded_of_tendsto limit
  have samples := limit.comp (D.near_self.tendsto_source strictMono_id)
  unfold Stage.wellFormed PacketFormula.unitInverse
  rw [PacketFormula.Admissible]
  refine ⟨isOpen_ne_fun (continuous_apply _) continuous_const, ?_, ?_, fun _ => adm,
    fun _ => bounded, fun _ => (c : ℂ), Complex.ofReal_ne_zero.mpr nonzero,
    tendsto_pi_nhds.mpr fun _ => ?_⟩
  · intro z hz
    exact ((ContinuousLinearMap.proj 0 : ComplexSpace 1 →L[ℂ] ℂ).analyticAt z).inv hz
  · intro t _ ht
    simp [Complex.inv_im, ht]
  · exact Complex.continuous_ofReal.continuousAt.tendsto.comp samples

/-- Inverting a regular relative correction retains the strict
factor in its difference from one, so the resulting computed slot
has both constant germs one. Source: `05-elimination.tex:295–317,436–443`. -/
theorem ScheduledPreparedFormationOn.inverse_unit (formation : ScheduledPreparedFormationOn source)
    (D : ScheduledPreparedEndpoint source) (f : PacketFormula (D.d + 1) D.n D.m D.k)
    (adm : Stage.wellFormed D.slots D.anchors f)
    (limit : Tendsto (value D.slots f) D.sourceFilter (𝓝 1))
    (δ : Space D.m) (pos : 0 < exponentOfCoordinates D.m δ)
    (error : Tendsto (fun x => (value D.slots f x - 1) / monomialValue D.field δ x)
      D.sourceFilter (𝓝 0)) :
    Stage.wellFormed D.slots D.anchors f.unitInverse ∧
    ∃ read : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots f.unitInverse),
      (read.next.fields read.slot).Positive ∧
      ∀ side, ((read.next.fields read.slot).core.tree.array side).coeff 0 =
        realCoefficientGerm (fun _ : Space D.n => (1 : ℝ)) analyticAt_const := by
  have ok := scheduled_inverse_admissible D f adm one_ne_zero limit
  obtain ⟨read⟩ := formation (ScheduledPreparedRawStack.start D.chain) f.unitInverse ok
  have bound := ScheduledPreparedEndpoint.bounded_of_tendsto
    (scheduled_inverse_limit D f one_ne_zero limit)
  have reduced : Tendsto (fun x => (value D.slots f.unitInverse x - 1) / monomialValue D.field δ x)
      D.sourceFilter (𝓝 0) := by
    have estimate := error.neg.div limit one_ne_zero
    rw [neg_zero, zero_div] at estimate
    refine estimate.congr' ?_
    filter_upwards [limit.eventually_ne one_ne_zero] with x hx
    have readInv : value D.slots f.unitInverse x = (value D.slots f x)⁻¹ :=
      f.eval_unitInverse _ _ _
    have nz : monomialValue D.field δ x ≠ 0 := (Real.exp_pos _).ne'
    rw [Pi.div_apply, readInv]
    field_simp
    ring
  exact ⟨ok, read, read.positive_of_bound bound,
    formation.germ_of_strict_error D δ pos read (read.positive_of_bound bound)
      (g := fun _ => 1) analyticAt_const (ScheduledPreparedEndpoint.bounded_of_tendsto reduced)⟩

#print axioms scheduled_inverse_limit
#print axioms scheduled_inverse_admissible
#print axioms ScheduledPreparedFormationOn.inverse_unit

end Hilbert16.CleanRoom.Route
