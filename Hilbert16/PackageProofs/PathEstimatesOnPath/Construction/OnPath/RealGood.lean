import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.AffineSum
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Blocks
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.LineDerivatives
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealClasses
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary.BackgroundRealPoint
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Tail
/-!
# Uniform real control of the varied paths

The properties proved for every node by downward induction: polylogarithmic
jets, domination of the smallest scale, logarithmic growth, the same for all
gaps to later nodes, the adjacent-gap speed bound, the leading-term bounds of
dependent nodes, and the bounds used for the entering exceptional constants.
All hold with constants common to all paths, sufficiently far out on each
individual path (02-flags.tex:409–553: "sufficiently far out").
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J) (S : ℕ)
variable [FirstZero V]

/-- The gap between two real logarithms. -/
def gapFun (q : ℕ) (i j : Fin m) (t : ℝ) : ℝ := pathLog V q i t - pathLog V q j t

/-- Uniform polylogarithmic jets. -/
def UJets (g : ℕ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ P : ℕ, 0 ≤ C ∧ Tail (startOf V) (fun q u => JetsAt S C P (g q) u)

/-- Uniform logarithmic growth. -/
def UGrowth (g : ℕ → ℝ → ℝ) : Prop :=
  Tail (startOf V) (fun q u => g q u / 2 ≤ deriv (g q) u)

/-- Uniform largeness. -/
def ULarge (g : ℕ → ℝ → ℝ) : Prop := ∀ M : ℝ, Tail (startOf V) (fun q u => M ≤ g q u)

/-- The successor node. -/
def succNode (i : Fin m) (h : i.val + 1 < m) : Fin m := ⟨i.val + 1, h⟩

/-- The exceptional constant entering the band after `i`. -/
def entering (q : ℕ) (i : Fin m) : ℝ := (V.path q).exceptional i

/-- The real control of one node and of its gaps to all later nodes. -/
structure Good (i : Fin m) : Prop where
  jets : UJets V S (fun q => pathLog V q i)
  exp_le : Tail (startOf V) (fun q u => Real.exp u ≤ pathLog V q i u)
  growth : UGrowth V (fun q => pathLog V q i)
  gap_jets : ∀ j, i < j → UJets V S (fun q => gapFun V q i j)
  gap_large : ∀ j, i < j → ULarge V (fun q => gapFun V q i j)
  gap_growth : ∀ j, i < j → UGrowth V (fun q => gapFun V q i j)
  adjacent : ∀ h : i.val + 1 < m, ∃ C : ℝ, Tail (startOf V) (fun q u =>
    deriv (gapFun V q i (succNode i h)) u / gapFun V q i (succNode i h) u ≤
      C * deriv (pathLog V q (succNode i h)) u)
  leading : ∀ hi : i ∉ Set.range F.freeNode, Tail (startOf V) (fun q u =>
    3 / 4 * F.coefficient i (leadingOf i hi) * Real.exp (pathLog V q (leadingOf i hi) u) ≤
        pathLog V q i u ∧
      pathLog V q i u ≤ 2 * coeffMass (F.coefficient i) *
        Real.exp (pathLog V q (leadingOf i hi) u) ∧
      3 / 4 * F.coefficient i (leadingOf i hi) *
          (Real.exp (pathLog V q (leadingOf i hi) u) * deriv (pathLog V q (leadingOf i hi)) u) ≤
        deriv (pathLog V q i) u ∧
      deriv (pathLog V q i) u ≤ 2 * coeffMass (F.coefficient i) *
          (Real.exp (pathLog V q (leadingOf i hi) u) * deriv (pathLog V q (leadingOf i hi)) u))
  log_gap : ∀ h : i.val + 1 < m, ∃ C : ℝ, Tail (startOf V) (fun q u =>
    Real.log (1 + gapFun V q i (succNode i h) u) ≤
      C * entering V q i + C * pathLog V q (succNode i h) u)
  speed : ∀ h : i.val + 1 < m, ∃ C : ℝ, 0 < C ∧ Tail (startOf V) (fun q u =>
    C < entering V q i →
      Real.exp (entering V q i) * Real.exp (u - anchorOf V q) / C ≤ deriv (pathLog V q i) u)

/-! ### Elementary consequences -/

variable {V S}

theorem gapFun_smooth (q : ℕ) (i j : Fin m) : Smooth (gapFun V q i j) :=
  (pathLog_smooth V q i).sub (pathLog_smooth V q j)

theorem gapFun_add (q : ℕ) (i j l : Fin m) :
    gapFun V q i l = fun t => gapFun V q i j t + gapFun V q j l t := by
  funext t; unfold gapFun; ring

theorem deriv_gapFun (q : ℕ) (i j : Fin m) (u : ℝ) :
    deriv (gapFun V q i j) u = deriv (pathLog V q i) u - deriv (pathLog V q j) u := by
  unfold gapFun
  exact deriv_sub (((pathLog_smooth V q i) 1).differentiable (by norm_num) u)
    (((pathLog_smooth V q j) 1).differentiable (by norm_num) u)

/-- Sums of good gaps. -/
theorem UJets.gap_add {i j l : Fin m} (h₁ : UJets V S (fun q => gapFun V q i j))
    (h₂ : UJets V S (fun q => gapFun V q j l)) (hl₁ : ULarge V (fun q => gapFun V q i j))
    (hl₂ : ULarge V (fun q => gapFun V q j l)) : UJets V S (fun q => gapFun V q i l) := by
  obtain ⟨C₁, P₁, hC₁, t₁⟩ := h₁
  obtain ⟨C₂, P₂, hC₂, t₂⟩ := h₂
  refine ⟨C₁ + C₂, max P₁ P₂, by linarith, ?_⟩
  refine ((t₁.and t₂).and ((hl₁ 1).and (hl₂ 1))).mono fun q u _ ⟨⟨j₁, j₂⟩, b₁, b₂⟩ => ?_
  dsimp only at j₁ j₂ b₁ b₂ ⊢
  rw [gapFun_add q i j l]
  exact j₁.add j₂ b₁ b₂ (gapFun_smooth q i j) (gapFun_smooth q j l)

theorem ULarge.gap_add {i j l : Fin m} (hl₁ : ULarge V (fun q => gapFun V q i j))
    (hl₂ : ULarge V (fun q => gapFun V q j l)) : ULarge V (fun q => gapFun V q i l) := by
  intro M
  refine ((hl₁ M).and (hl₂ 0)).mono fun q u _ ⟨h₁, h₂⟩ => ?_
  dsimp only at h₁ h₂ ⊢
  rw [gapFun_add q i j l]; linarith

theorem UGrowth.gap_add {i j l : Fin m} (g₁ : UGrowth V (fun q => gapFun V q i j))
    (g₂ : UGrowth V (fun q => gapFun V q j l)) : UGrowth V (fun q => gapFun V q i l) := by
  refine (g₁.and g₂).mono fun q u _ ⟨h₁, h₂⟩ => ?_
  dsimp only at h₁ h₂ ⊢
  have e : deriv (gapFun V q i l) u = deriv (gapFun V q i j) u + deriv (gapFun V q j l) u := by
    rw [deriv_gapFun, deriv_gapFun, deriv_gapFun]; ring
  rw [e, gapFun_add q i j l]
  linarith

/-- The smallest node of every varied path is the last node. -/
theorem smallestNode_eq (q : ℕ) (i : Fin m) (hi : i.val + 1 = m) : (V.path q).smallestNode = i :=
  Fin.ext (by have := (V.path q).smallest_last; omega)

/-- The rate of the smallest node is `e^u`. -/
theorem rate_smallest (q : ℕ) {u : ℝ} (hu : (V.path q).start < u) :
    (V.path q).rate (V.path q).smallestNode u = Real.exp u := by
  unfold FreePath.rate
  have : deriv ((V.path q).referenceLog (V.path q).smallestNode) u = deriv Real.exp u :=
    deriv_eq_of_eqOn (s := (V.path q).start) (fun t ht => (V.path q).smallest_log t ht) hu
  rw [this, Real.deriv_exp]

/-- Real backgrounds are bounded with their jets on the range. -/
theorem background_jets (q : ℕ) (d : Fin m) {r : ℕ} (hr : r ≤ J + 1) {u : ℝ}
    (hu : startOf V q < u) :
    |iteratedDeriv r (fun t => (V.path q).referenceBackground t d) u| ≤ V.constant := by
  set j₀ := (V.path q).smallestNode
  have hu' : (V.path q).start < u := (V_start_lt V q).trans hu
  have hmem : (u : ℂ) ∈ angularRange (V.path q) j₀ V.width ((V.path q).anchor - B) := by
    refine ⟨by simpa [startOf] using hu, ?_⟩
    simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re]
    rw [rate_smallest q hu']
    have := V.width_large
    positivity
  have hdom := V.background_domain q (first_le V q) true j₀ d hmem
  have hb := Auxiliary.ControlledBackground.realJetBound_at_real (V.background q true j₀ d) r hr u hdom
  have href : (V.background q true j₀ d).reference =
      fun t => (((V.path q).referenceBackground t d : ℝ) : ℂ) := by
    funext t; exact V.real_background q true j₀ d t
  have hsm : Smooth (fun t => (V.path q).referenceBackground t d) := fun n =>
    (contDiff_apply ℝ ℝ d).comp
      (((V.path q).referenceBackground_smooth).of_le (by exact_mod_cast le_top))
  rw [href, realJet_ofReal hsm, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb.trans (V.background_bound q true j₀ d)

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
