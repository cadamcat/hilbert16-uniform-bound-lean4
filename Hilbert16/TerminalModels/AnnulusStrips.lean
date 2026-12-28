import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.AnnulusCells
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusFramed
import Hilbert16.TerminalModels.AnnulusGrid
import Hilbert16.TerminalModels.AnnulusTimeBin
/-! # Strips of a monomial annulus

A strip is a part of an annulus where one direction class of generators is
not small while every other generator is. In logarithmic coordinates it is
unbounded along the class.

* A pure-time class pins the clock: relative clock bins give annuli in the
  chart of the relative clock, with the state-dependent generators as the
  remaining generators.
* Any other class is a function of the weighted state `z τ^q`: relative
  bins of the weighted state give, in the chart of the relative weighted
  state, the field `u (q + A τ^(λ') u^(m-1) F)`. At zero weighted clock
  power `λ'` this is an annulus away from the resonance `q + A u^(m-1) F = 0`;
  otherwise the slow and fast parts of `A τ^(λ')` are annuli and the
  comparable part is a bounded cell.

Source: 09-subdivision.tex:130–146,233–254,556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The weighted state `z τ^q` of a point. -/
def annulusWeightedState (P : ScalarIdentityPiece A) (q : ℚ) (x : Space (a + 2)) : ℝ :=
  (P.coordinate x).2 * Real.rpow (P.coordinate x).1 (q : ℝ)

/-- Pure-time strips: one frame frames every coordinate-preserving subpiece
on which the clock stays within a ratio of a definable parameter-only value
and every generator with nonzero state power is below `η / K`.
Source: 09-subdivision.tex:130–146,233–254. -/
theorem annulus_timeStrip_framed {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (N : AnnulusForm P ε) (hN : N.Regular) (hatlas : P.HasLiteralChartAtlas) :
    ∃ F : TerminalAnalyticFrame, ∃ K : ℝ, 0 < K ∧ ∀ η : ℝ, 0 < η → η ≤ ε →
      ∀ (Λ : ℝ) (τ₀ : Space a → ℝ), GloballySubanalyticOn univ τ₀ →
        ∀ Q : ScalarIdentityPiece A, Q.region ⊆ P.region → Q.coordinate = P.coordinate →
          Q.scalar = P.scalar →
          (∀ x ∈ Q.region, 0 < τ₀ (fun i => x (Fin.castAdd 2 i)) ∧
            τ₀ (fun i => x (Fin.castAdd 2 i)) ≤ (P.coordinate x).1 ∧
            (P.coordinate x).1 ≤ Λ * τ₀ (fun i => x (Fin.castAdd 2 i)) ∧
            ∀ k, N.profiles.statePower k ≠ 0 → |annulusGen N x k| < η / K) →
          HasFramedSubdivision Q F η := by
  classical
  obtain ⟨F, θ, K, hθ, hθ8, hK, hbin⟩ := annulus_timeBin_framed hε4 N hN hatlas
  refine ⟨F, K, hK, fun η hη hηε Λ τ₀ hτ₀ Q hsub hcoord hscalar hstrip => ?_⟩
  have hη1 : η ≤ 1 := by linarith
  set h := θ * η / 3 with hhdef
  have hθη : θ * η ≤ 1 / 8 := (mul_le_of_le_one_right hθ.le hη1).trans hθ8
  have hh : 0 < h := by positivity
  have hh1 : h ≤ 1 := by rw [hhdef]; linarith
  set ρ := 1 + h with hρdef
  have hρ : 1 < ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : ρ * ρ ≤ 1 + θ * η := by
    have : h * h ≤ h := mul_le_of_le_one_right hh.le hh1
    rw [hρdef]; nlinarith
  obtain ⟨I, hI⟩ := exists_grid_bin (Λ := Λ) hρ
  let τc : Fin I → Space a → ℝ := fun n p => |τ₀ p| * (ρ ^ (n : ℕ) / ρ)
  have hτc : ∀ n, GloballySubanalyticOn univ (τc n) := fun n =>
    globallySubanalyticOn_mul (globallySubanalyticOn_abs hτ₀)
      (GloballySubanalyticOn.const (globallySubanalytic_univ a) _)
  have hτc2 : ∀ n, GloballySubanalyticOn univ (fun p => τc n p * (ρ * ρ)) := fun n =>
    globallySubanalyticOn_mul (hτc n) (GloballySubanalyticOn.const (globallySubanalytic_univ a) _)
  let U : Fin I → Set (Space (a + 2)) := fun n =>
    cutRegion Q.region (fun x => (Q.coordinate x).1) (τc n) (fun p => τc n p * (ρ * ρ))
  have hUsub : ∀ n, U n ⊆ Q.region := fun n => cutRegion_subset _ _ _ _
  have hUdef : ∀ n, GloballySubanalytic (U n) := fun n =>
    cutRegion_definable Q.region_definable (coordinate_fst_definable Q) (hτc n) (hτc2 n)
  have hUopen : ∀ n p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U n} := fun n =>
    cutRegion_fiber_open Q.region_fiber_open (coordinate_fst_continuousOn Q) _ _
  refine hasFramedSubdivision_of_cover U hUsub hUopen hUdef ?_ (fun n => ?_)
  · intro x hx
    obtain ⟨hτ0, h1, h2, -⟩ := hstrip x hx
    rw [← hcoord] at h1 h2
    set p : Space a := fun i => x (Fin.castAdd 2 i)
    obtain ⟨n, hn1, hn2⟩ := hI ((Q.coordinate x).1 / τ₀ p) ((one_le_div hτ0).mpr h1)
      ((div_le_iff₀ hτ0).mpr (by linarith))
    refine mem_iUnion.mpr ⟨n, ?_⟩
    have hτa : |τ₀ p| = τ₀ p := abs_of_pos hτ0
    rw [lt_div_iff₀ hτ0, div_lt_iff₀ hτ0] at *
    refine ⟨hx, ?_, ?_⟩
    · show |τ₀ p| * (ρ ^ (n : ℕ) / ρ) < _; rw [hτa]; linarith
    · show _ < |τ₀ p| * (ρ ^ (n : ℕ) / ρ) * (ρ * ρ); rw [hτa]
      have : τ₀ p * (ρ ^ (n : ℕ) / ρ) * (ρ * ρ) = ρ ^ (n : ℕ) * ρ * τ₀ p := by field_simp
      linarith
  · refine hbin η hη hη1 (τc n) (hτc n) (U n) ((hUsub n).trans hsub) (hUopen n) (hUdef n)
      (fun x hx => ?_) _ rfl
    obtain ⟨hxQ, ht1, ht2⟩ := hx
    obtain ⟨hτ0, -, -, hfree⟩ := hstrip x hxQ
    rw [← hcoord]
    have hpn : 0 < ρ ^ ((n : ℕ)) / ρ := by positivity
    have hc : 0 < τc n (fun i => x (Fin.castAdd 2 i)) := mul_pos (abs_pos.mpr hτ0.ne') hpn
    exact ⟨hc, ht1, lt_of_lt_of_le ht2 (mul_le_mul_of_nonneg_left hρ2 hc.le), hfree⟩

end Hilbert16.TerminalModels
