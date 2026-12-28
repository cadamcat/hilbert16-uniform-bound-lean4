import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerError
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.TangentAtAnchor
import Hilbert16.CleanRoom.ThicknessAssembly
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.ThicknessPermutation
import Hilbert16.CleanRoom.ThicknessReference
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.WidthDerivative
/-! # The width factor at the independent thickness anchor

The center width and the current width are evaluated on a segment
with common free inputs. The lower comparison error is smaller
than the center width. The equation for the remaining variable and
the strict derivative bound then give a uniform lower estimate for
the current width, even before imposing an exact physical hit.
Source: `05-elimination.tex:120–135,319–352,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy budget pw cnt exponent : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e r} {p : CommonInputs D E R.mode.fresh}
  {time : ℕ → ℕ} {u : ℝ} {fresh : Fin E.n} {ρ : ℕ → ℝ}

theorem thickness_factor_lower {s w a d ε : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (half : ε ≤ 1 / 2)
    (small : |a| * ε ≤ 1)
    (near : d ≤ max s |w * a|) (width : dist s w ≤ ε * d) :
    s ≤ 2 * |w| := by
  have bound : s ≤ ε * d + |w| :=
    (le_abs_self s).trans (by
      have h := abs_sub_abs_le_abs_sub s w
      rw [Real.dist_eq] at width
      linarith)
  rcases le_max_iff.mp near with left | right
  · have hi := (mul_le_mul_of_nonneg_left left hε.le).trans
      (mul_le_mul_of_nonneg_right half hs.le)
    linarith
  · have h : ε * d ≤ |w| := by
      refine (mul_le_mul_of_nonneg_left right hε.le).trans ?_
      rw [abs_mul, mul_comm ε, mul_assoc]
      exact mul_le_of_le_one_right (abs_nonneg _) small
    linarith

theorem ThicknessEquation.response_at_anchor (calculus : Packages.FormulaPacketClosure source)
    (eq : R.ThicknessEquation V.earlier u time fresh)
    (thick : R.mode.fresh = 1) (perm : M.perm = thicknessOrder thick p)
    (retain : V.retention = R.retention) (keep : p.retains)
    (ht : Tendsto time atTop atTop)
    (clock : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i))
    (aligned : ∀ᶠ i in atTop, p.project (E.anchors.point i) = D.anchors.point (time i))
    (center : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = E.anchors.point i)
    (estimate : R.inputsAtAnchor V D E ρ pw order accuracy)
    (lim : Tendsto (V.hitScale ρ) atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < V.hitScale ρ i)
    (scale : ∀ i, R.referenceTransverse (time i) = V.hitScale ρ i ^ exponent)
    (depth : exponent < accuracy) :
    ∀ᶠ i in atTop, ∀ v, V.hitScale ρ i ^ exponent * |R.parameter v| ≤
      2 * (‖fderiv ℝ (M.square i) (M.anchor i) v‖ + ‖M.tangent i (M.anchor i) v‖) := by
  let x := V.atStart ∘ E.anchors.point
  let y := R.zeroHit ∘ time
  let ε := 1 / (2 * (|E.b fresh| + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have half : ε ≤ 1 / 2 := by
    unfold ε
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [abs_nonneg (E.b fresh)])
  have limit : Tendsto (fun i => (E.anchors.point i) (Fin.castAdd E.k fresh)) atTop
      (𝓝 (E.b fresh)) := tendsto_pi_nhds.mp E.anchors.ordinary_converges _
  obtain ⟨proj, lower, move⟩ := estimate.lower_error p keep aligned lim pos depth
  obtain ⟨fixed, near⟩ := zeroHit_near (R := R) (V := V) ht clock aligned
  have analytic := R.regular.derivative_segment calculus R.power_pos V.earlier.tracks_anchors
    (Eventually.of_forall fun i => V.earlier.inside _ (E.anchors.admissible i)) fixed near hε
  filter_upwards [center, analytic, move 1 one_pos, pos,
    limit.abs.eventually (gt_mem_nhds (lt_add_one |E.b fresh|))]
    with i hc ha hm hp hb v
  have inside : M.anchor i ∈ M.domain i := by
    change M.assemble i (M.anchor i) ∈ E.field.core.realDomain
    rw [hc]
    exact E.anchors.admissible _
  have small : |R.parameter (M.anchor i)| * ε ≤ 1 := by
    have read := thickness_assemble_parameter thick perm eq.1 i
      (R.lowerVariables (M.anchor i)) (R.parameter (M.anchor i)) (unknownBlock (M.anchor i))
    rw [R.withParameter_recovers, hc] at read
    rw [← read]
    refine (mul_le_mul_of_nonneg_right (le_of_lt hb) hε.le).trans ?_
    unfold ε
    field_simp
    linarith [abs_nonneg (E.b fresh)]
  obtain ⟨smooth, deriv, close⟩ := ha
  refine eq.response thick perm retain inside ?_ ?_ ?_ v
  · rw [hc]
    exact smooth.differentiableAt
  · rw [hc]
    exact (mul_le_mul_of_nonneg_left deriv (abs_nonneg _)).trans small
  · have base := R.zeroHit_dist lower (time i) (x i)
    have read : x i R.augmented.transverseIndex =
        R.widthPower (x i) * R.parameter (M.anchor i) := by
      have h := eq.on_layout thick perm inside
      rw [hc] at h
      exact h
    rw [read] at base
    rw [hc]
    have s : 0 < V.hitScale ρ i ^ exponent := pow_pos hp _
    refine thickness_factor_lower (d := dist (y i) (x i)) s hε half small ?_ ?_
    · rw [one_mul] at hm
      exact base.trans (max_le_max hm.le le_rfl)
    · rw [← scale, ← R.zeroHit_width]
      exact close

#print axioms thickness_factor_lower
#print axioms ThicknessEquation.response_at_anchor

end Hilbert16.CleanRoom.LiftRequest
