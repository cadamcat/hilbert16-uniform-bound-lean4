import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Recovering the whole ordinary germ from a strict error bound -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {δ : Space D.m}

/-- The strict width tends to zero at every ordinary point of
one fixed neighborhood, using the reference free inputs.
Source: `04-calculus.tex:197–205,561–586`, `05-elimination.tex:295–332`. -/
theorem ScheduledPreparedFormationOn.strict_frozen (formation : ScheduledPreparedFormationOn source)
    (D : ScheduledPreparedEndpoint source) (δ : Space D.m) (pos : 0 < exponentOfCoordinates D.m δ) :
    ∀ᶠ t in 𝓝 D.b, Tendsto (fun a =>
      monomialValue D.field δ (Fin.append t (packetFreeInput (D.anchors.point a)))) atTop (𝓝 0) := by
  obtain ⟨_, read, positive, _, support, _⟩ :=
    formation.store_promotion_width D _ pos 0 0
  change ∀ s μ, ((read.stored (Fin.last (D.d + 1))).core.tree.array s).coeff μ ≠ 0 → 0 < μ at support
  rw [read.stored_last] at support
  obtain ⟨L⟩ := read.ordinary_limit positive
  have zero : ((read.next.fields read.slot).core.tree.array true).coeff 0 = 0 := by
    by_contra h
    exact (lt_irrefl _) (support true 0 h)
  rw [L.zero_coefficient] at zero
  have germ : ((fun t => (L.value t : ℂ)) : Germ (𝓝 D.b) ℂ) =
      ((fun _ : Space D.n => (0 : ℂ)) : Germ (𝓝 D.b) ℂ) := congrArg Subtype.val zero
  have exactValue : EqOn (read.next.fields read.slot).value (monomialValue D.field δ)
      (read.next.fields read.slot).core.realDomain := by
    intro x hx
    rw [read.value_on_result hx]
    simp only [value, PacketFormula.eval, FloorPlan.logUnit_value, ScheduledPreparedEndpoint.field,
      monomialValue, exponentCoordinates_ofCoordinates, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, neg_zero, Real.exp_zero, one_mul]
  obtain ⟨r, hr, estimates⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := D.anchors) L
    read.restriction exactValue
  filter_upwards [ball_mem_nhds _ hr, Germ.coe_eq.mp germ] with t near z
  have hz : L.value t = 0 := Complex.ofReal_eq_zero.mp z
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  exact (estimates ε hε).mono fun _ h => by rw [Real.dist_eq, ← hz]; exact h t near

/-- A positive reading with a strict monomial bound on its error
has the prescribed coefficient on both sides. Convergence only at
the limiting ordinary argument would not determine this germ.
Source: `04-calculus.tex:197–205,561–586`, `05-elimination.tex:295–332`. -/
theorem ScheduledPreparedFormationOn.germ_of_strict_error (formation : ScheduledPreparedFormationOn source)
    (D : ScheduledPreparedEndpoint source) (δ : Space D.m) (pos : 0 < exponentOfCoordinates D.m δ)
    {f : Space (D.n + D.k) → ℝ} (read : ScheduledPreparedState.Reading D.slots D.anchors f)
    (positive : (read.next.fields read.slot).Positive) {g : Space D.n → ℝ} (an : AnalyticAt ℝ g D.b)
    (error : BoundedNear D.anchors.point D.b (fun x =>
      (f x - g (packetOrdinaryInput x)) / monomialValue D.field δ x)) :
    ∀ side, ((read.next.fields read.slot).core.tree.array side).coeff 0 = realCoefficientGerm g an := by
  obtain ⟨L⟩ := read.ordinary_limit positive
  obtain ⟨r, hr, estimates⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := D.anchors) L
    read.restriction read.value_on_result
  obtain ⟨s, K, hs, _, bound⟩ := error
  have same : L.value =ᶠ[𝓝 D.b] g := by
    filter_upwards [ball_mem_nhds _ hr, ball_mem_nhds _ hs, formation.strict_frozen D δ pos]
      with t near close small
    let x (a : ℕ) := Fin.append t (packetFreeInput (D.anchors.point a))
    have tends : Tendsto (fun a => f (x a)) atTop (𝓝 (L.value t)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      exact (estimates ε hε).mono fun _ h => by rw [Real.dist_eq]; exact h t near
    have decay : Tendsto (fun a => f (x a) - g t) atTop (𝓝 0) := by
      have major := small.const_mul K
      rw [mul_zero] at major
      refine squeeze_zero_norm' ?_ major
      filter_upwards [bound] with a ha
      have eq : packetOrdinaryInput (x a) = t := funext fun _ => Fin.append_left _ _ _
      have h : |(f (x a) - g (packetOrdinaryInput (x a))) / monomialValue D.field δ (x a)| ≤ K :=
        ha t close
      have hp : 0 < monomialValue D.field δ (x a) := Real.exp_pos _
      rw [eq, abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
      rw [Real.norm_eq_abs]
      exact h
    exact sub_eq_zero.mp (tendsto_nhds_unique (tends.sub_const _) decay)
  intro side
  rw [L.zero_coefficient]
  apply Subtype.ext
  exact Germ.coe_eq.mpr (same.mono fun _ eq => congrArg Complex.ofReal eq)

#print axioms ScheduledPreparedFormationOn.strict_frozen
#print axioms ScheduledPreparedFormationOn.germ_of_strict_error

end Hilbert16.CleanRoom.Route
