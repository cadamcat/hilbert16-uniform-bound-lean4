import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AffineChartVertical
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartBackgroundVertical
import Hilbert16.ChartRoomContinuation.ChartLogarithmAxis
import Hilbert16.ChartRoomContinuation.ChartVerticalNode
import Hilbert16.ChartRoomContinuation.DependentGapVertical
import Hilbert16.ChartRoomContinuation.DependentLeadingLimits
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.Uniform
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxAffine
/-! # The vertical induction step at a dependent chart node -/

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

/-- Finitely many later logarithms share an exponent and bound and stay
within one of their real reference values on the vertical slices.
Source: `02-flags.tex:510–547`. -/
theorem interpolatedPath_later_vertical_bounds {N : ℕ} (hN : 2 ≤ N) (d : Fin m)
    (later : ∀ l, d < l → ChartVerticalNodeJets D N l) :
    ∃ K p, 0 ≤ K ∧ ∀ᶠ u in atTop, ∀ j ≤ d, ∀ l, d < l →
      VJ N (K * (P).referenceLog l u * plog p ((P).referenceLog l u))
        (chartVerticalLog D l u) (chartVerticalSlice P j u) ∧
      ∀ v ∈ chartVerticalSlice P j u, (chartVerticalLog D l u v).re ≤ (P).referenceLog l u + 1 := by
  classical
  have one (l : Fin m) : ∃ K p, 0 ≤ K ∧ ∀ᶠ u in atTop, d < l → ∀ j ≤ d,
      VJ N (K * (P).referenceLog l u * plog p ((P).referenceLog l u))
        (chartVerticalLog D l u) (chartVerticalSlice P j u) ∧
      ∀ v ∈ chartVerticalSlice P j u, (chartVerticalLog D l u v).re ≤ (P).referenceLog l u + 1 := by
    by_cases h : d < l
    · obtain ⟨K, p, nonneg, jets⟩ := later l h
      refine ⟨K, p, nonneg, ?_⟩
      filter_upwards [jets, interpolatedPath_vertical_close E I hN (later l h) one_pos]
        with u hu close _ j hj
      have h' := hj.trans h.le
      exact ⟨hu j h', fun v hv => by
        have hclose := close j h' v hv
        linarith [le_abs_self ((chartVerticalLog D l u v).re - (P).referenceLog l u)]⟩
    · exact ⟨0, 0, le_rfl, Eventually.of_forall fun _ h' => (h h').elim⟩
  choose K p nonneg jets using one
  have total : 0 ≤ ∑ l, K l := Finset.sum_nonneg fun l _ => nonneg l
  refine ⟨∑ l, K l, ∑ l, p l, total, ?_⟩
  have large := eventually_all.mpr fun l =>
    (t.geometry.reference_diverges l).eventually_ge_atTop 1
  filter_upwards [eventually_all.mpr jets, large] with u hu hlarge j hj l hl
  obtain ⟨hjet, hclose⟩ := hu l hl j hj
  exact ⟨hjet.mono (bound_mono (hlarge l)
    (Finset.single_le_sum (fun l _ => nonneg l) (Finset.mem_univ l)) total
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))), hclose⟩

/-- The selected dependent logarithm has vertical jets at every fixed order
given the later logarithms on the same path. Source:
`02-flags.tex:409–424,510–547`, `04-calculus.tex:755–784`. -/
theorem interpolatedPath_dependent_vertical {N : ℕ} (hN : 2 ≤ N) {d : Fin m}
    (hd : d ∉ range F.freeNode) (later : ∀ l, d < l → ChartVerticalNodeJets D N l) :
    ChartVerticalNodeJets D N d := by
  let G := t.geometry
  obtain ⟨lead, child⟩ := exists_leadingChild hd
  obtain ⟨K, p, Knonneg, laterBounds⟩ := interpolatedPath_later_vertical_bounds E I hN d later
  obtain ⟨B, Bnonneg, background⟩ := interpolatedPath_background_vertical E I N
  obtain ⟨domain, _, _⟩ := interpolatedPath_logarithm_axis E I
  let c := F.coefficient d
  let a := c lead
  let lam : ℝ := min (a / 2) 1
  have ha : 0 < a := child.2.2.1
  have lamPositive : 0 < lam := lt_min (half_pos ha) one_pos
  have lamSmall : lam ≤ 1 := min_le_right _ _
  have small : ∀ᶠ u in atTop, lam * (P).scale lead u ≤ (P).referenceLog d u := by
    have limit := (interpolatedPath_dependent_limits E t I child).1
    filter_upwards [(tendsto_order.mp limit).1 (a / 2) (by linarith)] with u h
    have hZ : 0 < (P).scale lead u := Real.exp_pos _
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hZ.le).trans
      ((lt_div_iff₀ hZ).mp h).le
  have ordered : ∀ᶠ u in atTop, ∀ l, lead ≤ l → (P).referenceLog l u ≤ (P).referenceLog lead u := by
    refine eventually_all.mpr fun l => ?_
    by_cases h : lead < l
    · exact ((G.gap_diverges lead l h).eventually_ge_atTop 0).mono fun _ hu _ => sub_nonneg.mp hu
    · exact Eventually.of_forall fun u h' => by rw [le_antisymm h' (le_of_not_gt h)]
  have large : ∀ᶠ u in atTop, ∀ l, 1 ≤ (P).referenceLog l u :=
    eventually_all.mpr fun l => (G.reference_diverges l).eventually_ge_atTop 1
  let L : ℝ := Real.exp 1 * ((N.factorial : ℝ) * 4 ^ N * (1 + K) ^ N)
  let q := (p + 1) * N
  let C₀ := coeffMass c * L + B
  have C₀nonneg : 0 ≤ C₀ := by
    dsimp [C₀, L]
    have := coeffMass_nonneg c
    positivity
  refine ⟨C₀ * (2 ^ q / lam), q, by positivity, ?_⟩
  filter_upwards [laterBounds, interpolatedPath_slices_thin G, small, ordered, large,
    (G.reference_diverges d).eventually_ge_atTop (1 / lam)] with u hl thin hlow hord hlarge hdlarge
  intro j hj
  let U := chartVerticalSlice P j u
  let β (v : ℝ) := E.background (I.formula.test.value ((u : ℂ) + Complex.I * v)) d
  have inHalf {v : ℝ} (hv : v ∈ U) : v ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := abs_lt.mp (thin j v hv)
  have openU : IsOpen U := isOpen_Ioo
  have smooth (l : Fin m) : VSm (chartVerticalLog D l u) U :=
    interpolatedPath_slice_smooth E I (fun v hv => (thin j v hv).trans (by norm_num)) l
  have affine := affineChart_vertical_jets openU Knonneg Bnonneg c lead child.2.2.2
    (fun l => (P).referenceLog l u) (fun l => chartVerticalLog D l u) β smooth
    (fun r => ((background d u).1 r).mono fun _ hv => inHalf hv)
    (fun v hv r h₁ h₂ => (background d u).2 v (inHalf hv) r h₁ h₂)
    (fun l _ => hlarge l) hord (fun l h => (hl j hj l (child.2.1.trans_le h)).1)
    (fun l h => (hl j hj l (child.2.1.trans_le h)).2)
  have formula : EqOn (chartVerticalLog D d u)
      (fun v => ∑ l, (c l : ℂ) * Complex.exp (chartVerticalLog D l u v) + β v) U := by
    intro v hv
    let z := (u : ℂ) + Complex.I * v
    have hz : z ∈ interpolationStrip 1 := by
      change |z.im| < 1
      simpa [z] using ((thin j v hv).trans (by norm_num : (1 / 2 : ℝ) < 1))
    have hz' : z ∈ (D).domain := domain.symm ▸ hz
    exact (D).dependency_identity z hz' d hd
  have bound : (P).scale lead u * plog q ((P).scale lead u) ≤
      2 ^ q / lam * ((P).referenceLog d u * plog q ((P).referenceLog d u)) :=
    Hilbert16.OneRateLayers.PathSupply.OnPath.plog_scale lamPositive lamSmall hlow
      (Real.one_le_exp (zero_le_one.trans (hlarge lead))) hdlarge
  apply (affine.congr openU formula).mono
  change C₀ * (P).scale lead u * plog q ((P).scale lead u) ≤
    C₀ * (2 ^ q / lam) * (P).referenceLog d u * plog q ((P).referenceLog d u)
  calc
    _ = C₀ * ((P).scale lead u * plog q ((P).scale lead u)) := by ring
    _ ≤ C₀ * (2 ^ q / lam * ((P).referenceLog d u * plog q ((P).referenceLog d u))) :=
      mul_le_mul_of_nonneg_left bound C₀nonneg
    _ = _ := by ring

#print axioms interpolatedPath_dependent_vertical

end Hilbert16.FramePolynomial.ChartRoomAssembly
