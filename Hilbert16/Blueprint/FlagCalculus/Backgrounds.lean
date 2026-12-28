import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.BackgroundMarginOrder.MarginBounds
import Hilbert16.PackageProofs.BackgroundSensitivity.EndpointPropagation
/-!
# Finite-jet sensitivity of triangular determinations

A comparison segment retains the same free logarithms and the same ordinary
slack. Its backgrounds are the actual affine segment, and every intermediate
determination remains in the controlled broad angular range.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Controlled interpolation between two background determinations.
Source: 02-flags.tex:735–774. -/
structure BackgroundSegment {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (N : ℕ) (width start : ℝ) where
  real_background_derivative_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ i u, start < u →
    |deriv (fun v => P.referenceBackground v i) u| ≤ M
  determination : ℝ → Bool → Fin m → BandDetermination P
  estimate : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    PathEstimates P (determination θ) N width start
  constant : ℝ
  constant_positive : 0 < constant
  estimate_bound : ∀ θ hθ, (estimate θ hθ).constant ≤ constant
  error : VanishingModulus
  error_bound : ∀ θ hθ u, (estimate θ hθ).error.value u ≤ error.value u
  affine_background : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ sign j l z,
    z ∈ angularRange P j width start →
    (determination θ sign j).background z l =
      (1 - (θ : ℂ)) * (determination 0 sign j).background z l +
        (θ : ℂ) * (determination 1 sign j).background z l

namespace Packages

/-- Finite Taylor agreement propagates through the exact triangular formulas
with the current logarithmic speed as its sensitivity factor.
Source: 02-flags.tex:735–774. -/
theorem flag_background_sensitivity {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {N : ℕ} {width start : ℝ}
    (S : BackgroundSegment P N width start) (q : ℕ) (hq : 2 ≤ q)
    (L : ℝ) (hL : 0 ≤ L)
    (hdifference : ∀ sign j l z, z ∈ angularRange P j width start →
      ‖(S.determination 1 sign j).background z l -
        (S.determination 0 sign j).background z l‖ ≤ L * |z.im| ^ q) :
    ∃ C : ℝ, 0 < C ∧ ∃ U : ℝ, ∀ sign j l z, j ≤ l →
      z ∈ angularRange P j width start → U ≤ z.re →
      ‖(S.determination 1 sign j).logarithm l z -
        (S.determination 0 sign j).logarithm l z‖ ≤
          C * P.rate l z.re * |z.im| ^ q := by
  obtain ⟨M, _, hM⟩ := S.real_background_derivative_bound
  exact Hilbert16.PackageProofs.BackgroundSensitivity.background_sensitivity_of_derivative_bound
    (S.estimate 0 ⟨le_rfl, zero_le_one⟩) (S.estimate 1 ⟨zero_le_one, le_rfl⟩)
    q L hL hdifference M hM

/-- One sufficiently high finite agreement order preserves every requested
polynomial angular margin and the fixed good-contour cosine margin.
Source: 02-flags.tex:745–774. -/
theorem flag_background_margin_order {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
    {N : ℕ} {width start : ℝ} (H : PathEstimates P D N width start)
    (powers : List ℕ) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (S : BackgroundSegment P N width start) (L ε : ℝ),
      0 ≤ L → 0 < ε →
      (∀ sign j l z, z ∈ angularRange P j width start →
        ‖(S.determination 1 sign j).background z l -
          (S.determination 0 sign j).background z l‖ ≤ L * |z.im| ^ Q) →
      ∃ U : ℝ, ∀ sign j l z, j ≤ l → z ∈ angularRange P j width start → U ≤ z.re →
        (∀ power ∈ powers,
          ‖(S.determination 1 sign j).logarithm l z -
            (S.determination 0 sign j).logarithm l z‖ ≤
              ε / (1 + P.referenceLog l z.re) ^ power) ∧
        ‖(S.determination 1 sign j).logarithm j z -
          (S.determination 0 sign j).logarithm j z‖ ≤ ε / P.rate j z.re := by
  let Q := powers.foldr max 0 + 3
  have hQ : 2 ≤ Q := by omega
  refine ⟨Q, hQ, ?_⟩
  intro S L ε hL hε hdifference
  obtain ⟨C, hC, U_sens, hsens⟩ :=
    flag_background_sensitivity S Q hQ L hL hdifference
  exact Hilbert16.PackageProofs.BackgroundMarginOrder.margin_bounds
    H powers Q le_rfl hC U_sens ε hε hsens

end Packages

#print axioms Packages.flag_background_sensitivity
#print axioms Packages.flag_background_margin_order

end Hilbert16.Blueprint
