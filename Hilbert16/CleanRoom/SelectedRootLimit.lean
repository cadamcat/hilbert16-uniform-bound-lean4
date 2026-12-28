import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrialEquation
import Hilbert16.CleanRoom.Unit
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The selected regular root tends to the base unknown along regimes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m k n M K l q d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space l} {u : Space q}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

include H in
/-- Each equation of a regular square system tends along every regime of
the chart to its limiting value at the base, which is zero.
Source lines `04-calculus.tex:197–220,561–586,675–687`. -/
theorem selected_equation_tendsto_zero (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (W : PacketRegimeWitness (Y 0).core) (i : Fin q) :
    Tendsto (fun a => (Y (idx i)).value (W.point a)) atTop (𝓝 0) := by
  obtain ⟨L⟩ := H.ordinary_limit (idx i)
  have cut := (H.packet_result (.base (idx i))
    (show H.packet (.base (idx i)) = some (Y (idx i)) from rfl)).1
  have conv := limit_at_anchors (P := Y 0) (A := W) cut L true
  have germ : Germ.value (((Y (idx i)).core.tree.array true).coeff 0 :
      Germ (𝓝 (Fin.append c u)) ℂ) = 0 := by
    rw [← reg.choose_spec.choose_spec.1 i true]
    change ((reg.choose (Fin.append c u) i : ℝ) : ℂ) = 0
    rw [reg.choose_spec.choose_spec.2.1]
    simp
  rw [germ] at conv
  have real := (Complex.continuous_re.tendsto (0 : ℂ)).comp conv
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using real

/-- Along parameters in the selected source domain whose ordinary block
tends to the base and whose free block is that of a regime of the chart,
the selected regular root tends to the base unknown. The correction bound of
the branch reduces this to the vanishing limit of the equations at the base
unknown, read on a regime selected from every subsequence.
Source lines `04-calculus.tex:675–687,943–953`, `05-elimination.tex:319–332,528–567`. -/
theorem selected_root_tendsto (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome)
    (A' : PacketRegimeWitness (Y 0).core) {y : ℕ → Space (l + K)}
    (inside : ∀ᶠ a in atTop,
      y a ∈ ((Stage.solveWithRaws Y B idx H.ready reg).get ok).1.problem.sourceDomain)
    (ordinary : Tendsto (fun a => packetOrdinaryInput (y a)) atTop (𝓝 c))
    (free : ∀ a, packetFreeInput (y a) = packetFreeInput (A'.point a)) :
    Tendsto (fun a => ((Stage.solveWithRaws Y B idx H.ready reg).get ok).2.1.value (y a))
      atTop (𝓝 u) := by
  let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
  let x : ℕ → Space ((l + q) + K) := fun a => realOrdinaryGraphInput (y a) u
  have center : u ∈ Metric.closedBall u J.1.problem.radius :=
    Metric.mem_closedBall_self J.1.problem.radius_positive.le
  have room (a : ℕ) (ha : y a ∈ J.1.problem.sourceDomain) : x a ∈ (Y 0).core.realDomain :=
    J.1.context_room (y a) ha u center
  have residual (a : ℕ) (ha : y a ∈ J.1.problem.sourceDomain) :
      J.1.problem.equation (Fin.append (y a) u) = fun i => (Y (idx i)).value (x a) := by
    rw [J.1.actual_equation]
    funext i
    rw [(Stage.system Y idx H.ready reg).equation_append,
      Stage.equation_value Y idx H.ready reg i _ (room a ha)]
  have rootEq : J.1.problem.root = u := J.1.root_eq
  have bound (a : ℕ) (ha : y a ∈ J.1.problem.sourceDomain) :
      ‖J.2.1.value (y a) - u‖ ≤
        2 * ‖J.1.problem.linearization.symm.toContinuousLinearMap‖ *
          ‖J.1.problem.equation (Fin.append (y a) u)‖ := by
    have h := J.2.1.correction (y a) ha
    rw [rootEq] at h
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (J.1.problem.linearization.symm.toContinuousLinearMap.le_opNorm _) zero_le_two
  have xOrdinary : Tendsto (fun a => packetOrdinaryInput (x a)) atTop (𝓝 (Fin.append c u)) := by
    have join : Continuous fun v : Space l => (Fin.append v u : Space (l + q)) :=
      (Fin.appendIsometry (α := ℝ) l q).continuous.comp (continuous_id.prodMk continuous_const)
    have same : (fun a => packetOrdinaryInput (x a)) =
        fun a => Fin.append (packetOrdinaryInput (y a)) u := by
      funext a
      funext j
      simp only [x, realOrdinaryGraphInput, packetOrdinaryInput, Fin.append_left]
    rw [same]
    exact (join.tendsto c).comp ordinary
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨φ, -, tMono⟩ := strictMono_subseq_of_tendsto_atTop hns
  let t := ns ∘ φ
  have tTendsto : Tendsto t atTop atTop := tMono.tendsto_atTop
  obtain ⟨s, sMono, ⟨W, hW⟩⟩ := regimeAt_of_free_tail (reindex A' t tMono) (Y 0).core (x ∘ t)
    (tTendsto.eventually (inside.mono fun a ha => room a ha))
    (xOrdinary.comp tTendsto)
    (fun a i => by
      change x (t a) (Fin.natAdd (l + q) i) = A'.point (t a) (Fin.natAdd (l + q) i)
      have read := congrFun (free (t a)) i
      simpa only [x, realOrdinaryGraphInput, packetFreeInput, Fin.append_right] using read)
  refine ⟨φ ∘ s, ?_⟩
  have along : Tendsto (t ∘ s) atTop atTop := tTendsto.comp sMono.tendsto_atTop
  have equations : Tendsto (fun a => J.1.problem.equation (Fin.append (y (t (s a))) u))
      atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have limit := H.selected_equation_tendsto_zero idx reg W i
    refine limit.congr' ?_
    filter_upwards [along.eventually inside] with a ha
    rw [residual (t (s a)) ha]
    change (Y (idx i)).value (W.point a) = (Y (idx i)).value (x (t (s a)))
    rw [hW]
    rfl
  have small : Tendsto (fun a => 2 * ‖J.1.problem.linearization.symm.toContinuousLinearMap‖ *
      ‖J.1.problem.equation (Fin.append (y (t (s a))) u)‖) atTop (𝓝 0) := by
    simpa using equations.norm.const_mul (2 * ‖J.1.problem.linearization.symm.toContinuousLinearMap‖)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
  filter_upwards [along.eventually inside] with a ha
  exact bound _ ha

#print axioms selected_equation_tendsto_zero
#print axioms selected_root_tendsto

end Hilbert16.CleanRoom.StageHistory
