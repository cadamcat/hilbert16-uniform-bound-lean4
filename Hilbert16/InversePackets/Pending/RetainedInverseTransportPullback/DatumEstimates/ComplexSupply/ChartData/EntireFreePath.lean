import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.FreeReferencePath
/-! # Entire free logarithms of the global continuation formulas -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

private theorem leadingChain_first_le {length : ℕ} (chain : Fin (length + 1) → Fin m)
    (edges : ∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)) :
    ∀ i, chain 0 ≤ chain i := by
  intro i
  induction i using Fin.induction with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (edges i).2.1.le

/-- The global free-node formulas define entire logarithms. Each recursive
input has a later node index. The exponential cap has nonzero denominator
because its tuning is positive; no reciprocal of a capped gap is taken.
Source: 02-flags.tex:288–336,429–487. -/
theorem followsFreeRules_freeLog_entire (P : FreePath F) (rules : FollowsFreeRules P) :
    AnalyticOnNhd ℂ P.freeLog Set.univ := by
  obtain ⟨seq, q, B, tuning, hrules⟩ := rules
  have coordinate : ∀ d : ℕ, ∀ l : Fin k, m - (F.freeNode l).val = d →
      ∀ z : ℂ, AnalyticAt ℂ (fun w => P.freeLog w l) z := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro l hd z
      have later (child : Fin k) (order : F.freeNode l < F.freeNode child) :
          AnalyticAt ℂ (fun w => P.freeLog w child) z := by
        apply ih (m - (F.freeNode child).val) _ child rfl z
        have hl := (F.freeNode l).isLt
        have hc := (F.freeNode child).isLt
        change (F.freeNode l).val < (F.freeNode child).val at order
        omega
      rcases hrules l with last | successor | tower
      · have formula : (fun w => P.freeLog w l) = Complex.exp :=
          funext fun w => (last.2 w).1
        rw [formula]
        exact analyticAt_id.cexp
      · obtain ⟨next, hnext, cases⟩ := successor
        have hnextOrder : F.freeNode l < F.freeNode next := by
          change (F.freeNode l).val < (F.freeNode next).val
          omega
        have hn := later next hnextOrder
        dsimp only at cases
        rcases cases with uncapped | capped
        · obtain ⟨_, _, _, formula⟩ := uncapped
          rw [funext formula]
          exact hn.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const).cexp)
        · obtain ⟨d, child, owner, positive, _, _, _, _, _, formula⟩ := capped
          have hyChild := later child owner.2.2.1
          let gap := Real.log (seq.scale q (F.freeNode l)) -
            Real.log (seq.scale q (F.freeNode next))
          let y₀ := tuning l * seq.scale q (F.freeNode child)
          let x₀ := y₀ * Real.log (y₀ / (y₀ - gap))
          let x : ℂ → ℂ := fun w => (x₀ : ℂ) * Complex.exp (w - (P.anchor : ℂ))
          let y : ℂ → ℂ := fun w => (tuning l : ℂ) * Complex.exp (P.freeLog w child)
          have hx : AnalyticAt ℂ x z :=
            analyticAt_const.mul (analyticAt_id.sub analyticAt_const).cexp
          have hy : AnalyticAt ℂ y z := analyticAt_const.mul hyChild.cexp
          have hyzero : y z ≠ 0 := mul_ne_zero
            (Complex.ofReal_ne_zero.mpr (ne_of_gt positive)) (Complex.exp_ne_zero _)
          have hformula : (fun w => P.freeLog w l) = fun w =>
              P.freeLog w next + y w * (1 - Complex.exp (-(x w / y w))) := by
            funext w
            exact formula w
          rw [hformula]
          exact hn.add (hy.mul (analyticAt_const.sub (hx.div hy hyzero).neg.cexp))
      · obtain ⟨length, chain, terminal, _, first, last, edges, _, _, formula⟩ := tower
        have htOrder : F.freeNode l < F.freeNode terminal := by
          have hle := leadingChain_first_le chain edges (Fin.last length)
          rw [last] at hle
          change (chain 0).val ≤ (F.freeNode terminal).val at hle
          change (F.freeNode l).val < (F.freeNode terminal).val
          omega
        have ht := later terminal htOrder
        have hiter : ∀ r : ℕ, AnalyticAt ℂ
            (fun w => (Complex.exp^[r]) (Complex.exp (P.freeLog w terminal) ^ 2)) z := by
          intro r
          induction r with
          | zero => exact ht.cexp.pow 2
          | succ r ih =>
            simp only [Function.iterate_succ_apply']
            exact ih.cexp
        rw [funext formula]
        exact (hiter (length - 1)).pow 2 |>.add
          (analyticAt_const.mul (analyticAt_id.sub analyticAt_const).cexp)
  intro z _
  exact analyticAt_pi_iff.mpr fun l => coordinate _ l rfl z

/-- Enlarge only the analytic domain of a path satisfying the global free
rules. The logarithms, references, start, anchor and exceptional data are
unchanged.
Source: 02-flags.tex:288–336,338–364. -/
def entireFreePath (P : FreePath F) (rules : FollowsFreeRules P) : FreePath F :=
  { P with
    domain := Set.univ
    domain_open := isOpen_univ
    ray := fun _ _ => mem_univ _
    freeLog_analytic := followsFreeRules_freeLog_entire P rules }

/-- The same coherent free-node certificate is valid on the enlarged
path, including its original anchor backsteps and cap tunings.
Source: 02-flags.tex:288–336,429–487. -/
theorem entireFreePath_follows (P : FreePath F) (rules : FollowsFreeRules P) :
    FollowsFreeRules (entireFreePath P rules) :=
  followsFreeRules_of_retained_free_data P (entireFreePath P rules)
    rfl rfl rfl (fun _ _ => rfl) rules

/-- Recompute the chart backgrounds of the actual selected interpolant
on the entire free path. All old free functions and real free references
are retained; the analytic domain is no longer restricted to an earlier
choice of angular widths.
Source: 02-flags.tex:288–364; 04-calculus.tex:695–794. -/
theorem chartInterpolant_entireFreePath {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {A : PrimitiveFlagMap model C}
    {word : List (Fin a)} {E : FlagChartExtension C} {V : Set (Space k)}
    (P : ChartFramePacket A word E V) (T : PacketRequest m n k b)
    {Q : OrdinaryInterpolationRequest n b}
    (room : Q.room = (P.data.plan T).working.ordinary)
    {D : OrdinaryInterpolationDatum Q} {c c₀ M : ℝ}
    (I : LowerJetInterpolant Q D c c₀ M) (old : FreePath F) (rules : FollowsFreeRules old) :
    ∃ next : FreePath F, next.domain = Set.univ ∧ next.start = old.start ∧
      next.anchor = old.anchor ∧ next.freeLog = old.freeLog ∧
      next.uncappedAnchor = old.uncappedAnchor ∧ next.smallestNode = old.smallestNode ∧
      (∀ l u, next.referenceLog (F.freeNode l) u = old.referenceLog (F.freeNode l) u) ∧
      FollowsFreeRules next ∧
      ∀ u, old.start < u → ∀ l,
        (next.referenceBackground u l : ℂ) = E.background (I.test.value u) l := by
  exact chartInterpolant_path_with_free_rules P T room I
    (entireFreePath old rules) (entireFreePath_follows old rules)

end Hilbert16.InversePackets.DatumEstimates
