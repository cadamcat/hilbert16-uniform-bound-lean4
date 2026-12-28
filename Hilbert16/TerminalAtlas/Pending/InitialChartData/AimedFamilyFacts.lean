import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedFamilyData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedTestGeometry
/-! # Future target identities and controls of the aimed family -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

open private aimedOrdinary aimedRate aimedRate_pos aimedRate_le aimedCenter
  aimedCeiling aimedCeiling_pos AimedContours.dominanceWeight ordinaryRoom_bounded
  norm_deriv_expInterpolant_le aimedExpInterpolant_constraint
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests

namespace AimedFamilyData

variable {R : PacketRequest m n k b}
  {T : PacketTargets (initialChartCore C hm E V hV hVsub) R} (D : AimedFamilyData R T)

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
    aimedCenter D.paths (q + D.indexStart) := by
  change (D.family.test q).workingAnchor + ((q + D.indexStart : ℕ) : ℝ) = _
  rw [(D.geometry q).workingAnchor_eq, D.variation.same_anchor]
  rfl

/-- The actual geometries have one set of angular family controls. -/
def controls : UniformFamilyControls D.family :=
  { start := 0
    start_bound := fun q => by
      have h : (D.family.test q).geometry.commonStart ≤ max (D.family.test q).path.start 0 := by
        rw [(D.geometry q).geom_commonStart, (D.geometry q).path_start]
        exact le_max_left _ _
      exact h.trans (max_le_max (le_max_left _ _) le_rfl)
    path_bound := fun q => by
      rw [(D.geometry q).path_start, (D.geometry q).workingAnchor_eq]
      have hB : seedBackstep R / 2 = R.backstep + 3 := by unfold seedBackstep; ring
      exact le_trans (by linarith) (le_max_left _ _)
    polylogPower := D.contours.polylogPower
    polylog_bound := fun q => (D.geometry q).geom_polylog
    bufferPower := max D.contours.bufferPower 6
    buffer_bound := fun q => (D.geometry q).geom_buffer
    sideWeight := max R.minimumSideWeight (AimedContours.dominanceWeight F)
    side_weight_bound := fun q => (D.geometry q).geom_sideWeight.le
    epsilon := aimedCeiling R
    epsilon_positive := aimedCeiling_pos R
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
    unfold aimedOrdinary
    rw [expInterpolant_anchor]
    rfl
  · intro l
    rw [Fin.append_right]
    let Q := D.subsequence q
    have hhit : (D.paths.path (q + D.indexStart)).freeLog
        ((aimedCenter D.paths (q + D.indexStart) : ℝ) : ℂ) l =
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

theorem rate_tendsto_zero : Tendsto (fun q => aimedRate R D.paths (q + D.indexStart))
    atTop (𝓝 0) := by
  have hden : Tendsto (fun q : ℕ => 1 + |aimedCenter D.paths (q + D.indexStart)|) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (D.paths.anchors_diverge.eventually_ge_atTop M)
    refine eventually_atTop.2 ⟨N, fun q hq => ?_⟩
    have ha := hN (q + D.indexStart) (by omega)
    have hn : (0 : ℝ) ≤ ((q + D.indexStart : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha' : M ≤ aimedCenter D.paths (q + D.indexStart) := by dsimp [aimedCenter]; linarith
    linarith [le_abs_self (aimedCenter D.paths (q + D.indexStart))]
  exact tendsto_const_nhds.div_atTop hden

/-- The ordinary interpolants are slow on the same strip for every backstep. -/
theorem slow_strips : ∀ backstep : ℝ, ∃ (width : ℝ) (slope : ℕ → ℝ),
    0 < width ∧ Tendsto slope atTop (𝓝 0) ∧ ∀ q (z : ℂ),
      (D.family.test q).workingAnchor - backstep ≤ z.re → |z.im| < width →
      z ∈ (D.family.test q).ordinary.domain ∧ ‖deriv (D.family.test q).ordinary.value z‖ ≤ slope q := by
  intro _backstep
  obtain ⟨Kb, _, hKb⟩ := ordinaryRoom_bounded R.ordinary
  let K := 2 * max Kb 0 * Real.exp (seedRate R ^ 2) * (1 + seedRate R)
  have hlim : Tendsto (fun q => K * aimedRate R D.paths (q + D.indexStart)) atTop (𝓝 0) := by
    simpa only [mul_zero] using D.rate_tendsto_zero.const_mul K
  refine ⟨1, _, one_pos, hlim, fun q z _ him => ⟨?_, ?_⟩⟩
  · rw [(D.geometry q).ord_domain]; exact him
  · rw [(D.geometry q).ord_value]
    exact norm_deriv_expInterpolant_le b
      (fun j => T.point (D.targetIndex (q + D.indexStart)) (Fin.castAdd k j))
      (aimedRate_pos R D.paths (q + D.indexStart)) (aimedRate_le R D.paths (q + D.indexStart))
      (fun j => (hKb _ (T.ordinary_range _) j).1) (aimedCenter D.paths (q + D.indexStart)) him

theorem ordinary_constraint {p : ℕ} (M : Fin p → Fin n → ℝ)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∀ q z, OrdinaryConstraint b M ((D.family.test q).ordinary.value z) := by
  intro q z
  rw [(D.geometry q).ord_value]
  unfold aimedOrdinary
  exact aimedExpInterpolant_constraint b _ M (hT (D.subsequence q)) _ _ z

end AimedFamilyData
end Hilbert16.TerminalAtlas.InitialChartData
