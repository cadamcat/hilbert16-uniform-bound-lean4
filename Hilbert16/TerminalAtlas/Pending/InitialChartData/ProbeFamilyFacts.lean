import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeFamilyData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeGeometrySpec
/-! # Future target identities and controls of the exponential probe family -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

open private probeOrdinary probeCenter probeMemberRate probeMemberRate_pos probeMemberRate_le_sq
  probeCeiling probeCeiling_pos AimedContours.dominanceWeight probeRate probeRate_compact
  probeInterpolant probeInterpolant_anchor
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests

namespace ProbeFamilyData

variable {R : PacketRequest m n k b}
  {T : PacketTargets (initialChartCore C hm E V hV hVsub) R} (D : ProbeFamilyData R T)

/-- Keep the actual tests and expose their geometric start floor. -/
def profileFamily : ControlledPacketTests F b R ℕ :=
  { D.family with
    startFloor := seedBackstep R / 2
    start_floor := fun i sign j _ => by
      rw [(D.family.test i).geometry.common_start, (D.geometry i).geom_commonStart,
        (D.geometry i).path_anchor]
      unfold seedBackstep
      linarith }

/-- The strict target subsequence after selecting the common geometric tail. -/
def subsequence : ℕ → ℕ := fun q => D.targetIndex (q + D.indexStart)

/-- The future distance from the working anchor to its target time. -/
def lead : ℕ → ℝ := fun q => ((q + D.indexStart : ℕ) : ℝ)

theorem subsequence_strict : StrictMono D.subsequence :=
  D.targetIndex_strict.comp (fun _ _ h => Nat.add_lt_add_right h D.indexStart)

theorem lead_nonnegative (q : ℕ) : 0 ≤ D.lead q := Nat.cast_nonneg _

theorem lead_tendsto : Tendsto D.lead atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge M
  refine eventually_atTop.2 ⟨N, fun q hq => ?_⟩
  have h : (N : ℝ) ≤ ((q + D.indexStart : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ q + D.indexStart)
  exact hN.trans h

theorem path_anchor (q : ℕ) : (D.family.test q).path.anchor = (D.family.test q).workingAnchor :=
  (D.geometry q).path_anchor.trans (D.geometry q).workingAnchor_eq.symm

theorem center (q : ℕ) : (D.family.test q).workingAnchor + D.lead q =
    probeCenter D.paths (q + D.indexStart) := by
  change (D.family.test q).workingAnchor + ((q + D.indexStart : ℕ) : ℝ) = _
  rw [(D.geometry q).workingAnchor_eq, D.variation.same_anchor]
  rfl

/-- The actual geometries have one set of angular family controls. -/
def controls : UniformFamilyControls D.profileFamily :=
  { start := 0
    start_bound := fun q => by
      have h : (D.family.test q).geometry.commonStart ≤ max (D.family.test q).path.start 0 := by
        rw [(D.geometry q).geom_commonStart, (D.geometry q).path_start]
        exact le_max_left _ _
      exact h.trans (max_le_max (le_max_left _ _) le_rfl)
    path_bound := fun q => by
      change (D.family.test q).path.start ≤ max ((D.family.test q).workingAnchor - R.backstep) 0
      rw [(D.geometry q).path_start, (D.geometry q).workingAnchor_eq]
      have hB : seedBackstep R / 2 = R.backstep + 3 := by unfold seedBackstep; ring
      exact le_trans (by linarith) (le_max_left _ _)
    polylogPower := D.contours.polylogPower
    polylog_bound := fun q => (D.geometry q).geom_polylog
    bufferPower := max D.contours.bufferPower 6
    buffer_bound := fun q => (D.geometry q).geom_buffer
    sideWeight := max R.minimumSideWeight (AimedContours.dominanceWeight F)
    side_weight_bound := fun q => (D.geometry q).geom_sideWeight.le
    epsilon := probeCeiling R
    epsilon_positive := probeCeiling_pos R
    epsilon_fixed := fun q j => (D.geometry q).geom_epsilon j }

theorem anchors_far : Tendsto (fun q => (D.family.test q).workingAnchor) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (D.paths.anchors_diverge.eventually_ge_atTop M)
  refine eventually_atTop.2 ⟨N, fun q hq => ?_⟩
  rw [(D.geometry q).workingAnchor_eq, D.variation.same_anchor]
  exact hN (q + D.indexStart) (by omega)

theorem rate (q : ℕ) (j : Fin m) (u : ℝ)
    (hu : (D.family.test q).geometry.commonStart < u) :
    (D.family.test q).path.referenceLog j u ≤ 2 * (D.family.test q).path.rate j u := by
  rw [(D.geometry q).geom_commonStart] at hu
  have hfirst : D.contours.first ≤ q + D.indexStart := by have := D.first_before; omega
  have H := D.estimates.estimate (q + D.indexStart) (D.contours.first_after.trans hfirst)
  have h1 := (H.first_bounds j u (by unfold seedBackstep; linarith [R.backstep_positive])).1
  change (D.family.test q).path.referenceLog j u ≤ 2 * deriv ((D.family.test q).path.referenceLog j) u
  rw [(D.geometry q).path_referenceLog]
  unfold FreePath.rate at h1
  linarith

/-- At its specified future time the test hits the entire prescribed target. -/
theorem hit (q : ℕ) : (D.family.test q).input
    (((D.family.test q).workingAnchor + D.lead q : ℝ) : ℂ) =
      fun j => (T.point (D.subsequence q) j : ℂ) := by
  funext j
  unfold PacketTest.input
  rw [D.center q, (D.geometry q).ord_value, (D.geometry q).path_freeLog, D.variation.same_free]
  refine Fin.addCases ?_ ?_ j
  · intro i
    rw [Fin.append_left]
    unfold probeOrdinary
    rw [probeInterpolant_anchor]
    rfl
  · intro l
    rw [Fin.append_right]
    let Q := D.subsequence q
    have hhit : (D.paths.path (q + D.indexStart)).freeLog
        ((probeCenter D.paths (q + D.indexStart) : ℝ) : ℂ) l =
        ((Real.log (T.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) := D.hits _ l
    have hlog : ((Real.log (T.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) =
        (T.logarithm Q (F.freeNode l)).value := by
      apply Complex.ext
      · rw [Complex.ofReal_re, T.flag_scale Q (F.freeNode l), Real.log_exp]
      · rw [Complex.ofReal_im, T.logarithm_real Q (F.freeNode l)]
    rw [hhit, hlog]
    exact ((initialChartCore C hm E V hV hVsub).flag_identity true T.firstBand (T.lift Q)
      (fun i => (T.point Q i : ℂ)) (T.logarithm Q) (T.background Q)).1 l

theorem band_lift (q : ℕ) : flagBandLift (D.family.test q).path
    (initialChartCore C hm E V hV hVsub).firstBand = T.lift (D.subsequence q) := by
  rw [T.lift_real]
  unfold flagBandLift
  rw [if_pos (initialChartCore C hm E V hV hVsub).firstBand_zero]
  rfl

/-- The exponential rate of a member at its retained source index. -/
def delta : ℕ → ℝ := fun q => probeMemberRate R D.paths (q + D.indexStart)

theorem delta_tendsto_zero : Tendsto D.delta atTop (𝓝 0) := by
  have hden : Tendsto (fun q : ℕ => ((q + D.indexStart : ℕ) : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [D.lead_tendsto.eventually_ge_atTop M] with q hq
    change M ≤ ((q + D.indexStart : ℕ) : ℝ) at hq
    linarith
  have hinv : Tendsto (fun q : ℕ => probeRate R / (((q + D.indexStart : ℕ) : ℝ) + 1))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
  refine squeeze_zero (fun q => (probeMemberRate_pos R D.paths (q + D.indexStart)).le)
    (fun q => ?_) hinv
  have hx : 1 ≤ ((q + D.indexStart : ℕ) : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) (q + D.indexStart)
    linarith
  have hsq : ((q + D.indexStart : ℕ) : ℝ) + 1 ≤
      (((q + D.indexStart : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
  exact (probeMemberRate_le_sq R D.paths (q + D.indexStart)).trans
    (div_le_div_of_nonneg_left (probeRate_compact R).1.le (by positivity) hsq)

/-- Every ordinary value is the exponential return centred at its target time. -/
theorem value_formula (t : Space n) (hT : ∀ q j, T.point q (Fin.castAdd k j) = t j) :
    ∀ q (z : ℂ) j, (D.family.test q).ordinary.value z j = (b j : ℂ) +
      ((t j - b j : ℝ) : ℂ) * Complex.exp (-(D.delta q : ℂ) *
        (z - (((D.family.test q).workingAnchor + D.lead q : ℝ) : ℂ))) := by
  intro q z j
  rw [(D.geometry q).ord_value, D.center]
  change (b j : ℂ) + ((T.point (D.targetIndex (q + D.indexStart)) (Fin.castAdd k j) - b j : ℝ) : ℂ) *
    Complex.exp (-(D.delta q : ℂ) * (z - (probeCenter D.paths (q + D.indexStart) : ℂ))) = _
  rw [hT]

theorem ordinary_constraint (t : Space n) (hT : ∀ q j, T.point q (Fin.castAdd k j) = t j)
    {p : ℕ} (M : Fin p → Fin n → ℝ) (ht : OrdinaryConstraint b M (fun j => (t j : ℂ))) :
    ∀ q z, OrdinaryConstraint b M ((D.family.test q).ordinary.value z) := by
  intro q z e
  have he := ht e
  change ∑ j, (M e j : ℂ) * ((t j : ℂ) - (b j : ℂ)) = 0 at he
  change ∑ j, (M e j : ℂ) * ((D.family.test q).ordinary.value z j - (b j : ℂ)) = 0
  calc
    ∑ j, (M e j : ℂ) * ((D.family.test q).ordinary.value z j - (b j : ℂ)) =
        Complex.exp (-(D.delta q : ℂ) *
          (z - (((D.family.test q).workingAnchor + D.lead q : ℝ) : ℂ))) *
          ∑ j, (M e j : ℂ) * ((t j : ℂ) - (b j : ℂ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [D.value_formula t hT q z j, Complex.ofReal_sub]
      ring
    _ = 0 := by rw [he]; simp

end ProbeFamilyData
end Hilbert16.TerminalAtlas.InitialChartData
