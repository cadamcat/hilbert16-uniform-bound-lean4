import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.RepresentativeProjections
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
/-! # Recovery of original evaluations from function representatives -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Recover the original raw representatives; every other evaluation function
is copied, including the actual cutoff function.
Source: 04-calculus.tex:90–127,239–241,1006–1105. -/
def Input.projection (A : Input n b) (P : RealPacketField Tag F n b) :
    PacketRepresentativeProjection P.core (A.core P) where
  raw := fun _ _ => ⟨id, fun _ => rfl, fun _ => inter_subset_left⟩
  background := fun _ _ _ => LiftedRepresentativeProjection.identity _
  background_value := fun _ _ _ _ _ _ => rfl
  logarithm := fun _ _ _ => LiftedRepresentativeProjection.identity _
  logarithm_value := fun _ _ _ _ _ _ => rfl
  backgroundRaw := fun _ _ _ => LiftedRepresentativeProjection.identity _
  backgroundRaw_value := fun _ _ _ _ _ _ => rfl
  cutoffIndex := id
  cutoff := fun _ => LiftedRepresentativeProjection.identity _
  cutoff_value := fun _ _ _ _ => rfl

/-- The copied cutoff values have exactly the original representative
independence property. -/
theorem Input.cutoff_independent (A : Input n b) (P : RealPacketField Tag F n b)
    (h : ∀ c r s, (P.core.cutoff c).value r = (P.core.cutoff c).value s) :
    ∀ c r s, ((A.core P).cutoff c).value r = ((A.core P).cutoff c).value s := h

/-- Targets of a prepared request lie in the cut ordinary domain.
Source: 04-calculus.tex:34–42,210–241,623–652. -/
theorem Input.core_cofinal (A : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) (T : PacketTargets P.core (A.prepare R)) :
    ∀ᶠ q in atTop, T.point q ∈ (A.core P).realDomain := by
  apply Filter.Eventually.of_forall
  intro q
  rw [A.core_realDomain P]
  refine ⟨T.point_admissible q, ?_⟩
  have hball : (fun j => (T.point q (Fin.castAdd k j) : ℂ)) ∈
      Metric.ball (fun j => (b j : ℂ)) A.radius := (T.ordinary_range q).2
  apply A.closedBall_subset
  apply Metric.ball_subset_closedBall
  exact Metric.ball_subset_ball (by linarith [A.radius_pos]) hball

end Hilbert16.OrdinaryPacketPackages.FunctionSource
