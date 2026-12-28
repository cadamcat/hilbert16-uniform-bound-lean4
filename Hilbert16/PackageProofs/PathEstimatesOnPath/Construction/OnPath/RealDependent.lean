import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.AffineSum
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Blocks
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.LeadingDifference
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealAffine
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealCapped
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealFree
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Tail
/-!
# Real control at dependent nodes

Dependent nodes are affine exponential sums of later logarithms plus their
varied backgrounds. A gap to a dependent successor is again such a sum, with
a positive leading coefficient. Source: 02-flags.tex:415–424,493–498.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}
variable [FirstZero V]

/-- The background of a dependent node as a real function. -/
def bgFun (V : ControlledPathVariations X J) (q : ℕ) (d : Fin m) (t : ℝ) : ℝ :=
  (V.path q).referenceBackground t d

theorem bgFun_smooth (q : ℕ) (d : Fin m) : Smooth (bgFun V q d) := fun n =>
  (contDiff_apply ℝ ℝ d).comp (((V.path q).referenceBackground_smooth).of_le
    (by exact_mod_cast le_top))

theorem bgFun_jets (hSJ : S ≤ J) (d : Fin m) :
    Tail (startOf V) (fun q u => ∀ r, r ≤ S + 1 → |iteratedDeriv r (bgFun V q d) u| ≤ V.constant) :=
  Tail.of_forall fun q u hu r hr => background_jets q d (by omega) hu

theorem pathLog_eq_affSum {d : Fin m} (hd : d ∉ Set.range F.freeNode) (q : ℕ) (u : ℝ)
    (hu : startOf V q < u) :
    pathLog V q d u = affSum (F.coefficient d) (logs V q) (bgFun V q d) u :=
  pathLog_dependent V hd hu

/-- The node estimates of a dependent node. -/
theorem dependent_node (hSJ : S ≤ J) {d : Fin m} (hd : d ∉ Set.range F.freeNode)
    (hg : ∀ j, d < j → Good V S j) :
    Tail (startOf V) (fun q u =>
      3 / 4 * F.coefficient d (leadingOf d hd) * Real.exp (pathLog V q (leadingOf d hd) u) ≤
          pathLog V q d u ∧
        pathLog V q d u ≤ 2 * coeffMass (F.coefficient d) *
          Real.exp (pathLog V q (leadingOf d hd) u) ∧
        3 / 4 * F.coefficient d (leadingOf d hd) *
            (Real.exp (pathLog V q (leadingOf d hd) u) * deriv (pathLog V q (leadingOf d hd)) u) ≤
          deriv (pathLog V q d) u ∧
        deriv (pathLog V q d) u ≤ 2 * coeffMass (F.coefficient d) *
            (Real.exp (pathLog V q (leadingOf d hd) u) * deriv (pathLog V q (leadingOf d hd)) u)) ∧
    UJets V S (fun q => pathLog V q d) ∧
    Tail (startOf V) (fun q u => Real.exp u ≤ pathLog V q d u) ∧
    UGrowth V (fun q => pathLog V q d) := by
  have hlc := leadingChild_leadingOf hd
  exact affine_estimates (fun j hj => hlc.2.2.2 j hj) hlc.2.2.1
    (fun j hj => hg j (lt_of_lt_of_le hlc.2.1 hj)) (fun q => bgFun_smooth q d)
    V.constant_positive.le (bgFun_jets hSJ d)
    (fun q u hu => pathLog_eq_affSum hd q u hu)

theorem rate_pos {j : Fin m} (hj : Good V S j) :
    Tail (startOf V) (fun q u => 0 < deriv (pathLog V q j) u) :=
  (hj.growth.and hj.exp_le).mono fun q u _ ⟨h1, h2⟩ => by
    simp only at h1; have := Real.exp_pos u; linarith

theorem pathLog_nonneg {j : Fin m} (hj : Good V S j) :
    Tail (startOf V) (fun q u => 0 ≤ pathLog V q j u) :=
  hj.exp_le.mono fun q u _ h => le_trans (Real.exp_pos u).le h

/-- The exceptional constant at a dependent node is one. -/
theorem entering_dependent {d : Fin m} (hd : d ∉ Set.range F.freeNode) (q : ℕ) :
    entering V q d = 1 := by
  unfold entering FreePath.exceptional
  rw [V.same_exceptional q, X.dependent_uncapped q d hd]

/-- Assembling the control of a dependent node from its node estimates and
the adjacent gap. -/
theorem good_dependent_assemble (hSJ : S ≤ J) {d : Fin m} (hd : d ∉ Set.range F.freeNode)
    (hg : ∀ j, d < j → Good V S j) (h : d.val + 1 < m)
    (hj : UJets V S (fun q => gapFun V q d (succNode d h)))
    (hl : ULarge V (fun q => gapFun V q d (succNode d h)))
    (hgr : UGrowth V (fun q => gapFun V q d (succNode d h)))
    (hadj : ∃ C : ℝ, Tail (startOf V) (fun q u =>
      deriv (gapFun V q d (succNode d h)) u / gapFun V q d (succNode d h) u ≤
        C * deriv (pathLog V q (succNode d h)) u))
    (hlog : ∃ C : ℝ, Tail (startOf V) (fun q u =>
      Real.log (1 + gapFun V q d (succNode d h) u) ≤
        C * entering V q d + C * pathLog V q (succNode d h) u)) :
    Good V S d := by
  obtain ⟨hlead, hjets, hexp, hgrowth⟩ := dependent_node hSJ hd hg
  obtain ⟨gj, gl, gg⟩ := gap_fields_of_adjacent h (hg _ (succNode_lt d h)) hj hl hgr
  refine ⟨hjets, hexp, hgrowth, gj, gl, gg, fun h' => hadj, fun _ => hlead, fun h' => hlog,
    fun h' => ⟨2, by norm_num, Tail.of_forall fun q u _ hlt => absurd hlt (by
      rw [entering_dependent hd q]; norm_num)⟩⟩

/-! ### A dependent successor -/

theorem dependent_dependent_gap (hSJ : S ≤ J) {d : Fin m} (hd : d ∉ Set.range F.freeNode)
    (hg : ∀ j, d < j → Good V S j) (h : d.val + 1 < m)
    (he : succNode d h ∉ Set.range F.freeNode) : Good V S d := by
  set e := succNode d h
  have hde : d < e := succNode_lt d h
  obtain ⟨j₀, hbefore, hpos⟩ := exists_leading_difference A hd he hde
  set c : Fin m → ℝ := fun j => F.coefficient d j - F.coefficient e j with hc
  have hj₀ : e ≤ j₀ := by
    by_contra hlt
    push Not at hlt
    have h1 : F.coefficient d j₀ = 0 := by
      by_cases hle : j₀ ≤ d
      · exact F.triangular d j₀ hle
      · push Not at hle
        exfalso
        simp only [e, succNode, Fin.lt_def] at hlt hle; omega
    have h2 : F.coefficient e j₀ = 0 := F.triangular e j₀ hlt.le
    rw [h1, h2] at hpos; norm_num at hpos
  have hgj : ∀ j, j₀ ≤ j → Good V S j := fun j hj => hg j (lt_of_lt_of_le hde (hj₀.trans hj))
  set β : ℕ → ℝ → ℝ := fun q t => bgFun V q d t - bgFun V q e t with hβ
  have hβs : ∀ q, Smooth (β q) := fun q => (bgFun_smooth q d).sub (bgFun_smooth q e)
  have hβj : Tail (startOf V) (fun q u => ∀ r, r ≤ S + 1 →
      |iteratedDeriv r (β q) u| ≤ 2 * V.constant) := by
    refine ((bgFun_jets hSJ d).and (bgFun_jets hSJ e)).mono fun q u _ ⟨h1, h2⟩ r hr => ?_
    simp only [hβ]
    rw [show (fun t => bgFun V q d t - bgFun V q e t) = bgFun V q d - bgFun V q e from rfl,
      iteratedDeriv_sub ((bgFun_smooth q d).contDiffAt r u) ((bgFun_smooth q e).contDiffAt r u)]
    have := abs_sub (iteratedDeriv r (bgFun V q d) u) (iteratedDeriv r (bgFun V q e) u)
    linarith [h1 r hr, h2 r hr]
  have hG : ∀ q u, startOf V q < u → gapFun V q d e u = affSum c (logs V q) (β q) u := by
    intro q u hu
    unfold gapFun
    rw [pathLog_eq_affSum hd q u hu, pathLog_eq_affSum he q u hu]
    simp only [affSum, hc, hβ, sub_mul, Finset.sum_sub_distrib]
    ring
  obtain ⟨hb, hjets, hexp, hgrowth⟩ := affine_estimates hbefore hpos hgj hβs
    (by have := V.constant_positive; positivity) hβj hG
  have hlarge : ULarge V (fun q => gapFun V q d e) := by
    intro M
    refine (hexp.and (Tail.start_ge (tendsto_startOf V) M)).mono fun q u _ ⟨h1, h2⟩ => ?_
    have := Real.add_one_le_exp u; simp only at h1 ⊢; linarith
  have hM : 0 ≤ coeffMass c := coeffMass_nonneg c
  refine good_dependent_assemble hSJ hd hg h hjets hlarge hgrowth ?_ ?_
  · refine ⟨8 * coeffMass c / (3 * c j₀),
      (((hb.and (rate_le_of_le hj₀ (hg e hde))).and (rate_pos (hgj j₀ le_rfl))).and
        (rate_pos (hg e hde))).mono fun q u _ ⟨⟨⟨⟨h1, _, _, h4⟩, hr⟩, hΛ0⟩, hΛe⟩ => ?_⟩
    have hZ := Real.exp_pos (pathLog V q j₀ u)
    have hGpos : 0 < gapFun V q d e u := lt_of_lt_of_le (by positivity) h1
    rw [div_le_iff₀ hGpos]
    have hc0 : 0 < c j₀ := hpos
    have e1 : 2 * coeffMass c * (Real.exp (pathLog V q j₀ u) * deriv (pathLog V q j₀) u) ≤
        2 * coeffMass c * (Real.exp (pathLog V q j₀ u) * deriv (pathLog V q e) u) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hr hZ.le
    have e2 : 2 * coeffMass c * (Real.exp (pathLog V q j₀ u) * deriv (pathLog V q e) u) =
        8 * coeffMass c / (3 * c j₀) * deriv (pathLog V q e) u *
          (3 / 4 * c j₀ * Real.exp (pathLog V q j₀ u)) := by
      field_simp; ring
    have e3 : 8 * coeffMass c / (3 * c j₀) * deriv (pathLog V q e) u *
          (3 / 4 * c j₀ * Real.exp (pathLog V q j₀ u)) ≤
        8 * coeffMass c / (3 * c j₀) * deriv (pathLog V q e) u * gapFun V q d e u :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  · refine ⟨Real.log (1 + 2 * coeffMass c) + 1,
      ((hb.and (value_le_of_le hj₀ (hg e hde))).and ((pathLog_nonneg (hgj j₀ le_rfl)).and
        (pathLog_nonneg (hg e hde)))).mono fun q u _ ⟨⟨⟨h1, h2, _⟩, hv⟩, hn0, hne⟩ => ?_⟩
    rw [entering_dependent hd q]
    have hZ1 : 1 ≤ Real.exp (pathLog V q j₀ u) := Real.one_le_exp hn0
    have hZ := Real.exp_pos (pathLog V q j₀ u)
    have hGpos : 0 < gapFun V q d e u := lt_of_lt_of_le (by positivity) h1
    have hle : 1 + gapFun V q d e u ≤ (1 + 2 * coeffMass c) * Real.exp (pathLog V q j₀ u) := by
      nlinarith
    have hlog := Real.log_le_log (by linarith) hle
    rw [Real.log_mul (by positivity) hZ.ne', Real.log_exp] at hlog
    have : 0 ≤ Real.log (1 + 2 * coeffMass c) := Real.log_nonneg (by linarith)
    nlinarith

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
