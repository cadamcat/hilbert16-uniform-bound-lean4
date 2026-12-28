import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledArguments
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCarried
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.PrefixSupport
/-! # Growth of the monomial factors in a carried reciprocal -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledReplayPair

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula

variable {R : ScheduledReplayPair D E} {B : ℕ → ℕ} {budget : ℕ} {used : Set (Space D.m)}

theorem Operands.carried_growth (ops : R.Operands B budget used) {γ : Space D.m} (mem : γ ∈ used) :
    E.Grows R.width 0 (B 0) (value E.slots (R.powers γ)) := by
  obtain ⟨cmp, growth⟩ := (ops.2.2 0 0 (Nat.zero_le _)).2 γ mem
  intro s z p near hs power
  have small := (R.uncut.monomial_zero R.positive).comp (near.tendsto_source hs)
  exact (cmp near hs power).growIn (growth near hs power)
    ((small.eventually (ge_mem_nhds one_pos)).mono fun _ h => ⟨(Real.exp_pos _).le, h⟩)

private theorem paid {r m f g L K : ℝ} {a : ℕ}
    (hr : 0 < r) (unit : r ≤ 1) (hm : 0 < m) (large : m⁻¹ ≤ 1)
    (read : f = g⁻¹ * m) (nz : g ≠ 0) (bound : |f| * r^a ≤ K)
    (hl : 0 < L) (upper : |g| ≤ L) (small : L*K*r ≤ 1) :
    r^(a+1) ≤ m ∧ r^(a+1) ≤ m⁻¹ := by
  have exactValue : m = g*f := by rw [read, ← mul_assoc, mul_inv_cancel₀ nz, one_mul]
  refine ⟨(pow_le_one₀ hr.le unit).trans ((inv_le_one₀ hm).mp large), ?_⟩
  rw [← one_div, le_div_iff₀ hm]
  calc
    _ = |g| * (|f| * r^a) * r := by
        have eq : |g| * |f| = m := (abs_mul g f).symm.trans ((congrArg abs exactValue.symm).trans (abs_of_pos hm))
        rw [← mul_assoc, eq, pow_succ]
        ring
    _ ≤ L*K*r := mul_le_mul_of_nonneg_right
      (mul_le_mul upper bound (by positivity) hl.le) hr.le
    _ ≤ 1 := small

/-- The factor extracted from an admissible relative reciprocal
has a two-sided power bound. This uses the growth of the whole
expression and the nonzero ordinary limit of its regular argument.
Source: `05-elimination.tex:295–317,436–461`. -/
theorem reciprocal_charge (formation : ScheduledPreparedFormationOn source)
    (uncut : E.NoCut) {β δ : Space E.m} (strict : 0 < exponentOfCoordinates E.m β)
    (neg : exponentOfCoordinates E.m δ < 0) (i : Fin (E.d+1))
    (valid : Stage.wellFormed E.slots E.anchors (ScheduledCarried.reciprocal i δ).formula)
    {loss : ℕ} (growth : E.Grows β 0 loss (value E.slots (ScheduledCarried.reciprocal i δ).formula)) :
    E.SourceModerate δ β := by
  let f : PacketFormula (E.d+1) E.n E.m E.k := .mul (.base i) (.monomial δ)
  have adm : Stage.wellFormed E.slots E.anchors f.unitInverse := valid.1
  unfold PacketFormula.unitInverse at adm
  obtain ⟨c, inside, limit⟩ := formation.argument_limits uncut adm
  have nz : c 0 ≠ 0 := Complex.ofReal_ne_zero.mp inside
  have converges : Tendsto (value E.slots f) E.sourceFilter (𝓝 (c 0)) := limit 0
  have strict' : 0 < exponentOfCoordinates E.m (-δ) := by rw [negate_order]; exact neg_pos.mpr neg
  have big := (uncut.monomial_zero strict').eventually (ge_mem_nhds one_pos)
  have samples := E.near_self.tendsto_source strictMono_id
  have small := (uncut.monomial_zero strict).comp samples
  let L := |c 0| + 1
  have pos : 0 < L := by unfold L; positivity
  obtain ⟨r, K, hr, _, jets⟩ := growth E.near_self strictMono_id (p := 1) le_rfl
  have fits := small.const_mul (L*K)
  rw [mul_zero] at fits
  apply E.near_self.source_moderate strictMono_id uncut
  refine ⟨loss+1, ?_⟩
  filter_upwards [jets, small.eventually (ge_mem_nhds one_pos),
    samples.eventually big, fits.eventually (ge_mem_nhds one_pos),
    samples.eventually (converges.abs.eventually (ge_mem_nhds (lt_add_one _))),
    samples.eventually (converges.eventually (eventually_ne_nhds nz))] with a on unit large tiny bound hn
  let x := E.anchors.point a
  let w := monomialValue E.field β x
  have hw : 0 < w := Real.exp_pos _
  have estimate := (on x ⟨mem_ball_self (mul_pos hr (pow_pos hw _)), fun _ => rfl⟩).2 0 le_rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at estimate
  have large' : (monomialValue E.field δ x)⁻¹ ≤ 1 :=
    (Factors.exponential_neg δ (E.field.scale x)).symm.trans_le large
  have read : value E.slots (ScheduledCarried.reciprocal i δ).formula x =
      (value E.slots f x)⁻¹ * monomialValue E.field δ x :=
    congrArg (· * monomialValue E.field δ x) (f.eval_unitInverse _ _ x)
  exact paid hw unit (Real.exp_pos _) large' read hn estimate pos bound tiny

#print axioms Operands.carried_growth
#print axioms reciprocal_charge

end Hilbert16.CleanRoom.Route.ScheduledReplayPair
