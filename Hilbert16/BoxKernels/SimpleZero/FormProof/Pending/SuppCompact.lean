import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.RealizedGap
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.TubeOpen
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
/-!
# Branch readings: `brSupp_compact`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ M₁ C₁ : ℝ} {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

namespace ZeroLinearization

variable (L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁)

/-- The norm of a factor argument is at most the sum of its block norms. -/
theorem norm_le_blocks {k r : ℕ} (y : Space (k + r + 1)) :
    ‖y‖ ≤ ‖argOrd y‖ + ‖argProf y‖ + ‖y (Fin.last _)‖ := by
  have h0 : 0 ≤ ‖argOrd y‖ + ‖argProf y‖ + ‖y (Fin.last _)‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have := norm_nonneg (argOrd y); have := norm_nonneg (argProf y); linarith
  · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · have h := norm_le_pi_norm (argOrd y) j'
      have := norm_nonneg (argProf y); have := norm_nonneg (y (Fin.last _))
      change ‖argOrd y j'‖ ≤ _; linarith
    · have h := norm_le_pi_norm (argProf y) j'
      have := norm_nonneg (argOrd y); have := norm_nonneg (y (Fin.last _))
      change ‖argProf y j'‖ ≤ _; linarith

/-- The realized arguments of the branch lie in a compact subset of the
reading domain. Source: 10-terminal.tex:196–218. -/
theorem brSupp_compact (F : TerminalAnalyticFrame) (hsimple : SimpleRootHyp F N)
    (hεR : ε ≤ N.factor.radius) (hε : 4 * C₁ * ε < ρ₂) (hε₁ : 2 * ε < ρ₁) (hC₁ : 1 ≤ C₁)
    (hρ₁ : 0 < ρ₁) :
    ∃ K : Set (Space (N.factor.ordinaryCount + N.profiles.count + 1)),
      IsCompact K ∧ K ⊆ L.tube (7 * ρ₁ / 8) ∧ ∀ x ∈ L.brSupp,
        boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) ∈ K := by
  set S := (fun x : Space (a + 2) => boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x)) ''
    L.brSupp with hSdef
  have hpt : ∀ y ∈ S, 0 < ε ∧ ‖argOrd y - ω₀‖ < 3 * ρ₁ / 4 ∧ ‖argProf y‖ < ε ∧
      |y (Fin.last _) - L.rRoot y| < ε ∧ |L.rRoot y - ζ₀| < ρ₂ := by
    rintro _ ⟨x, ⟨hx, hT⟩, rfl⟩
    have hT' := hT
    obtain ⟨hTo, -, hTs⟩ := hT'
    have hω : ‖N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) - ω₀‖ < ρ₁ := by
      rw [boxArg_ord] at hTo; linarith
    have hgap := L.realized_gap F hsimple hεR hε hε₁ hC₁ hx hω
    rw [boxArg_last] at hTs
    have hs : |(P.coordinate x).2 - L.rRoot (boxArg N (fun i => x (Fin.castAdd 2 i))
        (P.coordinate x))| < ε := by
      rcases hgap with h | h
      · exact h
      · have : 0 < ρ₂ := by have := abs_nonneg ((P.coordinate x).2 -
            L.rRoot (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x))); linarith
        linarith
    have hεpos : 0 < ε := (abs_nonneg _).trans_lt hs
    have hbase : complexify (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x)) ∈
        baseBoxC (complexify ω₀) ρ₁ :=
      complexify_mem_baseBoxC (by rw [boxArg_ord]; exact hω)
        ((realized_prof_norm hx hεpos).trans (by linarith))
    refine ⟨hεpos, hTo, realized_prof_norm hx hεpos, ?_, ?_⟩
    · dsimp only; rw [boxArg_last]; exact hs
    · have h := L.root_near _ hbase
      have e : L.rRoot (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x)) - ζ₀ =
          (L.root (complexify (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x))) -
            (ζ₀ : ℂ)).re := by
        unfold rRoot; simp
      rw [e]
      exact (Complex.abs_re_le_norm _).trans_lt h
  have hOrdPi : Continuous (fun w : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      argOrd w) := continuous_pi fun i => continuous_apply _
  have hProfPi : Continuous (fun w : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      argProf w) := continuous_pi fun i => continuous_apply _
  have hcomplexify : Continuous (@complexify (N.factor.ordinaryCount + N.profiles.count + 1)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨3 * ρ₁ / 4 + ‖ω₀‖ + ε + (ε + ρ₂ + |ζ₀|), fun y hy => ?_⟩
    obtain ⟨-, h1, h2, h3, h4⟩ := hpt y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_blocks y).trans ?_
    have hO : ‖argOrd y‖ ≤ 3 * ρ₁ / 4 + ‖ω₀‖ := by
      have := norm_le_insert' (argOrd y) ω₀; linarith
    have hL : ‖y (Fin.last _)‖ ≤ ε + ρ₂ + |ζ₀| := by
      rw [Real.norm_eq_abs]
      have := abs_sub_le (y (Fin.last _)) (L.rRoot y) ζ₀
      have := abs_sub_abs_le_abs_sub (y (Fin.last _)) ζ₀
      linarith
    linarith
  refine ⟨closure S, isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure, ?_,
    fun x hx => subset_closure ⟨x, hx, rfl⟩⟩
  intro y hy
  obtain ⟨y0, hy0⟩ : S.Nonempty := closure_nonempty_iff.mp ⟨y, hy⟩
  have hεpos : 0 < ε := (hpt y0 hy0).1
  have hclosed : IsClosed {w : Space (N.factor.ordinaryCount + N.profiles.count + 1) |
      ‖argOrd w - ω₀‖ ≤ 3 * ρ₁ / 4 ∧ ‖argProf w‖ ≤ ε} :=
    (isClosed_le (continuous_norm.comp (hOrdPi.sub continuous_const)) continuous_const).inter
      (isClosed_le (continuous_norm.comp hProfPi) continuous_const)
  have hyT : ‖argOrd y - ω₀‖ ≤ 3 * ρ₁ / 4 ∧ ‖argProf y‖ ≤ ε :=
    closure_minimal (s := S) (fun w hw => (⟨(hpt w hw).2.1.le, (hpt w hw).2.2.1.le⟩ :
      ‖argOrd w - ω₀‖ ≤ 3 * ρ₁ / 4 ∧ ‖argProf w‖ ≤ ε)) hclosed hy
  have hbase : complexify y ∈ baseBoxC (complexify ω₀) ρ₁ :=
    complexify_mem_baseBoxC (by linarith [hyT.1]) (by linarith [hyT.2])
  have hG : ContinuousAt (fun w => |w (Fin.last _) - L.rRoot w|) y := by
    have hr : ContinuousAt (fun w => L.rRoot w) y := by
      change ContinuousAt (fun w => (L.root (complexify w)).re) y
      exact Complex.continuous_re.continuousAt.comp
        ((L.root_analytic _ hbase).continuousAt.comp hcomplexify.continuousAt)
    exact ((continuous_apply _).continuousAt.sub hr).abs
  have hGle : |y (Fin.last _) - L.rRoot y| ≤ ε := by
    by_contra hlt
    push Not at hlt
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.mp hy _ (hG.preimage_mem_nhds (Ioi_mem_nhds hlt))
    exact absurd (hpt z hz2).2.2.2.1 (not_lt.mpr (le_of_lt hz1))
  have hεC : ε ≤ C₁ * ε := by nlinarith
  refine ⟨by linarith [hyT.1], ?_, by nlinarith⟩
  unfold profRad
  refine lt_of_le_of_lt hyT.2 (lt_min (by linarith) ?_)
  rw [lt_div_iff₀ (by linarith)]; nlinarith

end ZeroLinearization

end Hilbert16.BoxKernels
