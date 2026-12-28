import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedSums
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSignedWidthStore
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegularSlot
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawLiveFormation
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The regular equation of a prepared promotion -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ}
  {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {u : Space 1}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d+1) → RealPacketField Tag F (n+1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

/-- The selected transverse scalar minus its signed promoted width.
The width is already stored on the augmented prepared chart.
Source: `05-elimination.tex:103–117,233–245,354–372`. -/
def scheduledPromotionFormula (w width : Fin (d + 1)) (sign : ℝ) :
    PacketFormula (d + 1) (n + 1) m k :=
  .add (.base w) (.mul (.const (-sign)) (.base width))

/-- The exponent-zero germ of the signed promotion equation is the
transverse germ. The strict positive width contributes zero to that
coefficient, so the equation has the same regular last derivative.
Source: `04-calculus.tex:197–241,561–605,675–687`;
`05-elimination.tex:103–117,233–245,725–729`. -/
theorem scheduled_promotion_equation_formed (H : ScheduledPreparedChain source free Y B)
    (formation : ScheduledPreparedFormationOn source) (w width : Fin (d + 1)) (sign : ℝ)
    {g : Space (n + 1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coefficient : ∀ s, ((Y w).core.tree.array s).coeff 0 = realCoefficientGerm g an)
    (strictWidth : ((Y width).core.tree.array true).coeff 0 = 0)
    (zero : g (Fin.append b u) = 0)
    (slope : fderiv ℝ g (Fin.append b u) (Pi.single (Fin.last n) 1) ≠ 0) :
    let f : PacketFormula (d + 1) (n + 1) m k := scheduledPromotionFormula w width sign
    ∃ read : ScheduledPreparedState.Reading Y B (value Y f),
      (read.next.fields read.slot).Positive ∧ Stage.Regular (q := 1) read.stored (fun _ => Fin.last (d+1)) := by
  dsimp only
  let f : PacketFormula (d + 1) (n + 1) m k := scheduledPromotionFormula w width sign
  have valid : Stage.wellFormed Y B f := ⟨trivial, trivial, trivial⟩
  obtain ⟨read⟩ := formation (ScheduledPreparedRawStack.start H) f valid
  have bound (j : Fin (d + 1)) : BoundedNear B.point (Fin.append b u) (Y j).value :=
    boundedNear_of_restriction (A := B) (H.rawReady.2.2.1 j) (fun _ _ => rfl)
      (H.rawReady.1.complex j) (H.solverReady.2.1 j)
  have constant : BoundedNear B.point (Fin.append b u) (fun _ => -sign) :=
    bounded_ordinary (v := fun _ => -sign) continuousAt_const B.point
  have bounded : BoundedNear B.point (Fin.append b u) (value Y f) :=
    (bound w).add (constant.mul (bound width))
  have positive := read.positive_of_bound bounded
  obtain ⟨L⟩ := read.ordinary_limit positive
  obtain ⟨W⟩ := limit_of_positive (Y w) (H.rawReady.1.complex w) (H.solverReady.2.1 w)
  obtain ⟨R⟩ := limit_of_positive (Y width) (H.rawReady.1.complex width) (H.solverReady.2.1 width)
  have wGerm : W.value =ᶠ[𝓝 (Fin.append b u)] g := by
    have same := (W.zero_coefficient true).symm.trans (coefficient true)
    exact (Germ.coe_eq.mp (congrArg Subtype.val same)).mono fun _ eq => Complex.ofReal_injective eq
  have rGerm : R.value =ᶠ[𝓝 (Fin.append b u)] (fun _ => 0) := by
    have same := (R.zero_coefficient true).symm.trans strictWidth
    have g₀ : ((fun t => (R.value t : ℂ)) : Germ (𝓝 (Fin.append b u)) ℂ) =
        ((fun _ : Space (n + 1) => (0 : ℂ)) : Germ (𝓝 (Fin.append b u)) ℂ) := congrArg Subtype.val same
    exact (Germ.coe_eq.mp g₀).mono fun _ eq => Complex.ofReal_eq_zero.mp eq
  obtain ⟨rL, hL, lEst⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := B) L
    read.restriction read.value_on_result
  obtain ⟨rW, hW, wEst⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := B) W (H.rawReady.2.2.1 w)
    (fun _ _ => rfl : EqOn (Y w).value (Y w).value (Y w).core.realDomain)
  obtain ⟨rR, hR, rEst⟩ := OrdinaryPacketLimit.uniform_of_restriction (A := B) R (H.rawReady.2.2.1 width)
    (fun _ _ => rfl : EqOn (Y width).value (Y width).value (Y width).core.realDomain)
  have germ : L.value =ᶠ[𝓝 (Fin.append b u)] g := by
    filter_upwards [ball_mem_nhds _ (lt_min hL (lt_min hW hR)), wGerm, rGerm] with t near wEq rEq
    have first := ball_subset_ball (min_le_left rL (min rW rR)) near
    have second := ball_subset_ball ((min_le_right rL (min rW rR)).trans (min_le_left rW rR)) near
    have third := ball_subset_ball ((min_le_right rL (min rW rR)).trans (min_le_right rW rR)) near
    let x (a : ℕ) := Fin.append t (packetFreeInput (B.point a))
    have equationLimit : Tendsto (fun a => value Y f (x a)) atTop (𝓝 (L.value t)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      exact (lEst ε hε).mono fun _ h => by rw [Real.dist_eq]; exact h t first
    have wLimit : Tendsto (fun a => (Y w).value (x a)) atTop (𝓝 (g t)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      exact (wEst ε hε).mono fun _ h => by rw [← wEq, Real.dist_eq]; exact h t second
    have rLimit : Tendsto (fun a => (Y width).value (x a)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      exact (rEst ε hε).mono fun _ h => by rw [← rEq, Real.dist_eq]; exact h t third
    have expression := wLimit.add (rLimit.const_mul (-sign))
    rw [mul_zero, add_zero] at expression
    exact tendsto_nhds_unique equationLimit expression
  have retained : realCoefficientGerm L.value L.analytic_at = realCoefficientGerm g an := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact germ.mono fun _ eq => congrArg Complex.ofReal eq
  have coeff (s : Bool) : ((read.stored (Fin.last (d+1))).core.tree.array s).coeff 0 = realCoefficientGerm g an := by
    rw [read.stored_last]
    exact (L.zero_coefficient s).trans retained
  exact ⟨read, positive, Stage.regular_slot read.stored (Fin.last (d+1)) an coeff zero slope⟩

#print axioms scheduled_promotion_equation_formed

end Hilbert16.CleanRoom.Route
