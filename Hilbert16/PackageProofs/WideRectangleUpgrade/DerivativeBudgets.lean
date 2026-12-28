import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffFringe
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.DerivativeBudgets
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.PointLeadingRates
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
/-!
# Common absolute derivative budgets

One finite threshold pays the absolute triangular coefficient sum and every
higher child-rate power with the actual owning rate, even when the first
positive child skips an index.
Source: 02-flags.tex:338–407; 03-separation.tex:959–1001.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WideRectangleUpgrade

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.HolomorphicProxies
open Hilbert16.PackageProofs.SourceRatios
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One permitted common threshold bounds the full absolute derivative
budget by six times the ACTUAL dependent rate, without an adjacent child. -/
theorem exists_dependent_derivative_budget_threshold (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r : Fin m) (u : ℝ),
        (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        r ∉ Set.range F.freeNode →
        (∑ l, |F.coefficient r l| * (A.test i).path.scale l u * (A.test i).path.rate l u) ≤
          6 * (A.test i).path.rate r u := by
  obtain ⟨δ, hδ, hcoeff⟩ := Hilbert16.PackageProofs.SourceEnvelope.exists_coefficient_tail_tolerance F.coefficient
  let K : ℝ := 1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|
  let level := max 1 (max (-Real.log δ) (4 * A.commonBound * K))
  let far := enlargeCoupledFarThreshold base level
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i r u hu hready hr
  apply dependent_derivative_budget_point hu hr hδ hcoeff
  · intro l
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons l
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  · intro l
    obtain ⟨e, he, hexpr⟩ := A.speed_comparisons l
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans h
  · intro child l hl
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons child l hl
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    have hlevel : -Real.log δ ≤ level := (le_max_left _ _).trans (le_max_right _ _)
    linarith

/-- The SAME common threshold pays every higher retained rate power and
every admissible owning index; its choice precedes the derivative order. -/
theorem exists_dependent_rate_power_budget_threshold (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r owner : Fin m) (s : ℕ) (u : ℝ),
        (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        r ∉ Set.range F.freeNode → owner.val ≤ r.val + 1 →
        (∑ l, |F.coefficient r l| * (A.test i).path.scale l u *
          (A.test i).path.rate l u ^ (s + 1)) ≤
          6 * (A.test i).path.rate r u * (A.test i).path.rate owner u ^ s := by
  obtain ⟨far, hbase, hbudget⟩ := exists_dependent_derivative_budget_threshold base
  exact ⟨far, hbase, fun i r owner s u hu hready hr howner =>
    dependent_rate_power_sum_le hu howner (hbudget i r u hu hready hr) s⟩

/-- The actual preceding dependency has the owning index p in every
retained rate-power estimate, even if its first child lies strictly after p. -/
theorem exists_preceding_rate_power_budget_threshold (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (s : ℕ) (u : ℝ),
        (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        Hilbert16.Blueprint.previousLevel p hp ∉ Set.range F.freeNode →
        (∑ l, |F.coefficient (Hilbert16.Blueprint.previousLevel p hp) l| * (A.test i).path.scale l u *
          (A.test i).path.rate l u ^ (s + 1)) ≤
          6 * (A.test i).path.rate (Hilbert16.Blueprint.previousLevel p hp) u * (A.test i).path.rate p u ^ s := by
  obtain ⟨far, hbase, hbudget⟩ := exists_dependent_rate_power_budget_threshold base
  refine ⟨far, hbase, ?_⟩
  intro i hp s u hu hready hr
  exact hbudget i (Hilbert16.Blueprint.previousLevel p hp) p s u hu hready hr (by dsimp [Hilbert16.Blueprint.previousLevel]; omega)

end Hilbert16.PackageProofs.WideRectangleUpgrade
