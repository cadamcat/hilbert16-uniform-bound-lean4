import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLeadingDivision
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The width of a visible lower scalar tending to zero -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source}

/-- The exact lower samples and the common leading germ force strict
order for the visible factor. Its fixed root measures the same
nonzero limiting quotient. Source: `05-elimination.tex:627–635,731–759`. -/
theorem scheduled_center_unit (formation : ScheduledPreparedFormationOn source)
    (i : Fin (D.d + 1)) (ν : FlagExponent D.m) (l : ℕ) (hl : 0 < l)
    (first : FirstPairedExponent (D.slots i).core ν)
    {g : Space D.n → ℝ} (an : AnalyticAt ℝ g D.b)
    (coeff : ((D.slots i).core.tree.array true).coeff ν = realCoefficientGerm g an)
    (nonzero : g D.b ≠ 0) (small : Tendsto (scheduledSamples D i) atTop (𝓝 0)) :
    0 < ν ∧ Tendsto (fun a => scheduledSamples D i a /
      preparedCenterRoot D.field ν l (D.anchors.point a) ^ (2*l)) atTop (𝓝 (g D.b)) := by
  obtain ⟨read, positive, order⟩ := formation.leading_read D i ν first
  obtain ⟨L⟩ := read.ordinary_limit positive
  have same := (L.zero_coefficient true).symm.trans ((order true).trans coeff)
  have eq : L.value D.b = g D.b :=
    Complex.ofReal_injective (Germ.coe_eq.mp (congrArg Subtype.val same)).self_of_nhds
  have tends := OrdinaryPacketLimit.tendsto_of_frozen (A := D.anchors) L
    read.restriction read.value_on_result D.anchors.point id strictMono_id
    D.anchors.ordinary_converges (fun _ => rfl)
  rw [eq] at tends
  have divided : Tendsto (fun a => scheduledSamples D i a / D.field.monomial ν (D.anchors.point a))
      atTop (𝓝 (g D.b)) := by
    refine tends.congr fun a => ?_
    simp only [scheduledSamples, value, PacketFormula.eval, ScheduledPreparedEndpoint.field,
      RealPacketField.monomial, div_eq_mul_inv, ← Real.exp_neg, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, neg_neg]
  refine ⟨?_, divided.congr fun a => by rw [prepared_centerRoot_power _ _ hl]⟩
  rcases lt_trichotomy 0 ν with lt | zero | neg
  · exact lt
  · have limit : Tendsto (scheduledSamples D i) atTop (𝓝 (g D.b)) := by
      refine divided.congr fun a => ?_
      have coeffZero : exponentCoordinates D.m 0 = 0 := by
        rw [← exponentOfCoordinates_zero D.m, exponentCoordinates_ofCoordinates]
      rw [← zero, RealPacketField.monomial, coeffZero]
      simp
    exact (nonzero (tendsto_nhds_unique limit small)).elim
  · obtain ⟨side, ne⟩ := first.1
    exact (ne (D.chain.solverReady.2.1 i side ν neg)).elim

/-- Select a limiting signed ratio at the visible width. This uses
only the numerical upper bound at the center, before any lift.
Source: `05-elimination.tex:737–767`. -/
theorem scheduled_center_ratio (s w h : ℕ → ℝ) (q : ℕ) (positive : 0 < q)
    (hs : ∀ a, 0 < s a) {v K : ℝ} (hK : 0 < K)
    (pay : ∀ᶠ a in atTop, |w a| ^ q ≤ K * |h a|)
    (limit : Tendsto (fun a => h a / s a ^ q) atTop (𝓝 v)) :
    ∃ (t : ℕ → ℕ) (c : ℝ), StrictMono t ∧ Tendsto (fun a => w (t a) / s (t a)) atTop (𝓝 c) := by
  let M := K * (|v| + 1)
  have pos : 0 < M := by unfold M; positivity
  have bounded : ∀ᶠ a in atTop, w a / s a ∈ closedBall (0 : ℝ) (max 1 M) := by
    filter_upwards [pay, limit.abs.eventually (gt_mem_nhds (lt_add_one (|v|)))] with a bound near
    rw [abs_div, abs_of_pos (pow_pos (hs a) _), div_lt_iff₀ (pow_pos (hs a) _)] at near
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos (hs a), div_le_iff₀ (hs a)]
    apply le_of_pow_le_pow_left₀ positive.ne' (mul_nonneg (by positivity) (hs a).le)
    rw [mul_pow]
    have power : M ≤ max 1 M ^ q := by
      apply (le_max_right 1 M).trans
      simpa only [pow_one] using pow_le_pow_right₀ (le_max_left 1 M) (show 1 ≤ q from positive)
    refine bound.trans ((mul_le_mul_of_nonneg_left near.le hK.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right power (pow_pos (hs a) _).le
  obtain ⟨N, late⟩ := eventually_atTop.mp bounded
  let skip (a : ℕ) := a + N
  have grows : StrictMono skip := fun _ _ h => Nat.add_lt_add_right h _
  obtain ⟨c, _, t, strict, tends⟩ := (isCompact_closedBall (0 : ℝ) (max 1 M)).tendsto_subseq
    (fun a => late (skip a) (Nat.le_add_left _ _))
  exact ⟨skip ∘ t, c, grows.comp strict, tends⟩

#print axioms scheduled_center_unit
#print axioms scheduled_center_ratio

end Hilbert16.CleanRoom.Route
