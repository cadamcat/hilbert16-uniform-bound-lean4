import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ComplexifyBall
/-!
# Restricting a flag chart extension to a small ordinary ball

The holomorphic chart data of a flag substitution can be restricted to a
complex ordinary ball around the germ point, with the real ordinary ball
shrunk accordingly. On a ball whose doubled ball lies in the original domains
all holomorphic data and their derivatives are bounded, uniformly for every
test that uses them.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The restriction of a chart extension to the complex ordinary ball of
radius `ρ` about the germ point, with real radius at most `ρ / 2`. -/
def FlagChartExtension.restrict (E : FlagChartExtension D) (ρ : ℝ) (hρ : 0 < ρ) :
    FlagChartExtension D where
  radius := min E.radius (ρ / 2)
  radius_positive := lt_min E.radius_positive (half_pos hρ)
  ball_inside := (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans E.ball_inside
  domain := E.domain ∩ Metric.ball (complexify b) ρ
  domain_open := E.domain_open.inter Metric.isOpen_ball
  ball_domain := fun t ht =>
    ⟨E.ball_domain t (Metric.ball_subset_ball (min_le_left _ _) ht),
      complexify_mem_ball.mpr (Metric.ball_subset_ball
        ((min_le_right _ _).trans (half_le_self hρ.le)) ht)⟩
  background := E.background
  background_analytic := fun l => (E.background_analytic l).mono inter_subset_left
  real_agreement := fun t ht l => E.real_agreement t (Metric.ball_subset_ball (min_le_left _ _) ht) l

theorem FlagChartExtension.restrict_domain (E : FlagChartExtension D) (ρ : ℝ) (hρ : 0 < ρ) :
    (E.restrict ρ hρ).domain ⊆ Metric.ball (complexify b) ρ := inter_subset_right

/-- The restriction of an ordinary holomorphic extension to a restricted chart. -/
def FlagOrdinaryExtension.restrict {E : FlagChartExtension D} {f : Space n → ℝ}
    (o : FlagOrdinaryExtension E f) (ρ : ℝ) (hρ : 0 < ρ) :
    FlagOrdinaryExtension (E.restrict ρ hρ) f where
  domain := o.domain
  domain_open := o.domain_open
  ball_domain := fun t ht => o.ball_domain t (Metric.ball_subset_ball (min_le_left _ _) ht)
  value := o.value
  analytic := o.analytic
  real_agreement := fun t ht => o.real_agreement t (Metric.ball_subset_ball (min_le_left _ _) ht)

variable {S : LayerSpec} {a : ℕ} {K : ScalarKernel a} {C : LayerCertificate K S}

/-- The restriction of layer chart data to a restricted chart. -/
def LayerChartData.restrict {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D}
    (Y : LayerChartData A E) (ρ : ℝ) (hρ : 0 < ρ) : LayerChartData A (E.restrict ρ hρ) where
  clock := Y.clock.restrict ρ hρ
  bounded := fun j => (Y.bounded j).restrict ρ hρ

theorem LayerChartData.restrict_ordinaryDomain {A : PrimitiveFlagMap (.layer S C) D}
    {E : FlagChartExtension D} (Y : LayerChartData A E) (ρ : ℝ) (hρ : 0 < ρ) :
    (Y.restrict ρ hρ).ordinaryDomain ⊆ Y.ordinaryDomain ∩ Metric.ball (complexify b) ρ :=
  fun _ hw => ⟨⟨⟨hw.1.1.1, hw.1.2⟩, hw.2⟩, hw.1.1.2⟩

end Hilbert16.OneRateLayers
