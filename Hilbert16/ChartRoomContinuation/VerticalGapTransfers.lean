import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartVerticalNode
import Hilbert16.ChartRoomContinuation.FreeAdjacentVertical
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxAffine
/-! # Transfers of vertical bounds to logarithmic gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
  {R : PacketRequest m n k b} {t : PacketTest F n b R} (I : InterpolatedMember E t)

local notation "P" => t.path
local notation "D" => chartDetermination E t.path I.formula.test.value
  I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic

private theorem plog_budget_le {x y K : ℝ} {p q : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hK : 0 ≤ K) (hp : p ≤ q) : K * x * plog p x ≤ K * y * plog q y :=
  mul_le_mul (mul_le_mul_of_nonneg_left hxy hK)
    ((plog_mono_pow hx hp).trans (plog_mono hx hxy _))
    (plog_nonneg hx _) (mul_nonneg hK (zero_le_one.trans (hx.trans hxy)))

/-- If the logarithmic gap is at least half the earlier logarithm, the
two individual vertical jet bounds suffice for the gap.
Source: `02-flags.tex:449–492,510–547`. -/
theorem interpolatedPath_verticalGap_of_comparable {N : ℕ} {i l : Fin m} (hil : i < l)
    (hi : ChartVerticalNodeJets D N i) (hl : ChartVerticalNodeJets D N l)
    (comparable : ∀ᶠ u in atTop, (P).referenceLog i u / 2 ≤
      (P).referenceLog i u - (P).referenceLog l u) : ChartVerticalGapJets D N i l := by
  let G := t.geometry
  obtain ⟨K, p, Knonneg, hj⟩ := hi
  obtain ⟨L, q, Lnonneg, hk⟩ := hl
  let r := max p q
  refine ⟨(K + L) * (2 ^ r / (1 / 2)), r, by positivity, ?_⟩
  filter_upwards [hj, hk, comparable, interpolatedPath_slices_thin G,
    (G.reference_diverges i).eventually_ge_atTop 1,
    (G.reference_diverges l).eventually_ge_atTop 1,
    (G.gap_diverges i l hil).eventually_ge_atTop 2] with u hu hv hc thin hi₁ hl₁ gap₂
  intro j hjl
  let U := chartVerticalSlice P j u
  let f := (P).referenceLog i u
  let f' := (P).referenceLog l u
  let gap := f - f'
  have order : f' ≤ f := by change 2 ≤ f - f' at gap₂; linarith
  have smooth (a : Fin m) : VSm (chartVerticalLog D a u) U :=
    interpolatedPath_slice_smooth E I (fun w hw => (thin j w hw).trans (by norm_num)) a
  have bound : f * plog r f ≤ 2 ^ r / (1 / 2) * (gap * plog r gap) := by
    exact Hilbert16.OneRateLayers.PathSupply.OnPath.plog_scale
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (by change f / 2 ≤ gap at hc; linarith) hi₁ (by norm_num; exact gap₂)
  apply ((hu j hjl).sub isOpen_Ioo (hv j (hjl.trans hil.le)) (smooth i) (smooth l)).mono
  change K * f * plog p f + L * f' * plog q f' ≤
    (K + L) * (2 ^ r / (1 / 2)) * gap * plog r gap
  calc
    _ ≤ K * f * plog r f + L * f * plog r f := add_le_add
      (plog_budget_le hi₁ le_rfl Knonneg (le_max_left _ _))
      (plog_budget_le hl₁ order Lnonneg (le_max_right _ _))
    _ = (K + L) * (f * plog r f) := by ring
    _ ≤ (K + L) * (2 ^ r / (1 / 2) * (gap * plog r gap)) :=
      mul_le_mul_of_nonneg_left bound (add_nonneg Knonneg Lnonneg)
    _ = _ := by ring

/-- Two consecutive gaps add on every angular slice up through their
earliest node. Source: `02-flags.tex:499–501,535–547`. -/
theorem interpolatedPath_verticalGap_add {N : ℕ} {i l a : Fin m} (hil : i < l) (hla : l < a)
    (left : ChartVerticalGapJets D N i l) (right : ChartVerticalGapJets D N l a) :
    ChartVerticalGapJets D N i a := by
  let G := t.geometry
  obtain ⟨K, p, Knonneg, hj⟩ := left
  obtain ⟨L, q, Lnonneg, hk⟩ := right
  refine ⟨K + L, max p q, add_nonneg Knonneg Lnonneg, ?_⟩
  filter_upwards [hj, hk, interpolatedPath_slices_thin G,
    (G.gap_diverges i l hil).eventually_ge_atTop 1,
    (G.gap_diverges l a hla).eventually_ge_atTop 1] with u hu hv thin hleft hright
  intro j hjl
  let U := chartVerticalSlice P j u
  let f := (P).referenceLog i u - (P).referenceLog l u
  let g := (P).referenceLog l u - (P).referenceLog a u
  let gap := (P).referenceLog i u - (P).referenceLog a u
  have fg : f + g = gap := by dsimp [f, g, gap]; ring
  have fbound : f ≤ gap := by linarith [show 1 ≤ g from hright]
  have gbound : g ≤ gap := by linarith [show 1 ≤ f from hleft]
  have smooth (a : Fin m) : VSm (chartVerticalLog D a u) U :=
    interpolatedPath_slice_smooth E I (fun w hw => (thin j w hw).trans (by norm_num)) a
  have summed := (hu j hjl).add isOpen_Ioo (hv j (hjl.trans hil.le))
    ((smooth i).sub (smooth l)) ((smooth l).sub (smooth a))
  have formula : EqOn (fun v => chartVerticalLog D i u v - chartVerticalLog D a u v)
      (fun v => (chartVerticalLog D i u v - chartVerticalLog D l u v) +
        (chartVerticalLog D l u v - chartVerticalLog D a u v)) U := fun _ _ => by ring
  apply (summed.congr isOpen_Ioo formula).mono
  change K * f * plog p f + L * g * plog q g ≤ (K + L) * gap * plog (max p q) gap
  calc
    _ ≤ K * gap * plog (max p q) gap + L * gap * plog (max p q) gap :=
      add_le_add (plog_budget_le hleft fbound Knonneg (le_max_left _ _))
        (plog_budget_le hright gbound Lnonneg (le_max_right _ _))
    _ = _ := by ring

#print axioms interpolatedPath_verticalGap_of_comparable
#print axioms interpolatedPath_verticalGap_add

end Hilbert16.FramePolynomial.ChartRoomAssembly
