import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Source Geometry

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

/-- Nested contours give a strict ordering of all side heights. -/
theorem side_height_strictMono {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) :
    StrictMono (fun j => (geometry.room sign j).side u) := by
  cases m with
  | zero => exact fun i => Fin.elim0 i
  | succ m =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hj : (geometry.room sign j.castSucc).start < u := by
      rw [geometry.common_start]; exact hu
    have hn : (geometry.room sign j.succ).start < u := by
      rw [geometry.common_start]; exact hu
    have hnest := geometry.contours_nested sign j.castSucc (Nat.succ_lt_succ j.isLt) u hu
    have hside := (geometry.room sign j.castSucc).side_positive u hj
    have hnextside := (geometry.room sign j.succ).side_positive u hn
    have hnextcollar := (geometry.room sign j.succ).collar_positive u hn
    have hnext := ((geometry.room sign j.succ).ordered u hn).2.1
    change (geometry.room sign j.castSucc).side u +
      (geometry.room sign j.castSucc).sideWidth u <
        (geometry.room sign j.succ).good u - (geometry.room sign j.succ).collarWidth u at hnest
    linarith

end

section

/-- Every piece of the actual coupled domain lies below its outer side. -/
theorem coupledDomain_below_outer_side {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) {sign : Bool} {p : Fin m}
    {z : ℂ} (hz : z ∈ coupledDomain geometry sign p) :
    signedHeight sign z < (geometry.room sign p).side z.re := by
  obtain ⟨j, hjp, hzj, hstop⟩ := hz
  have hstart : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hzj.1
  by_cases hj : j < p
  · have hinner : signedHeight sign z <
        (geometry.room sign j).good z.re + (geometry.room sign j).collarWidth z.re := by
      simpa only [hj, ↓reduceIte] using hstop
    have hside := (geometry.room sign j).side_positive z.re hzj.1
    have horder := ((geometry.room sign j).ordered z.re hzj.1).2.1
    have hown : signedHeight sign z < (geometry.room sign j).side z.re := by linarith
    exact hown.trans_le ((side_height_strictMono geometry sign hstart).monotone hjp)
  · simpa only [hj, ↓reduceIte] using hstop

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A dependent equation retains its actual real background and every
coefficient after taking real parts. -/
theorem dependent_real_equation {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) (hr : r ∉ Set.range F.freeNode) :
    ((geometry.determination sign j).logarithm r z).re =
      (∑ l, F.coefficient r l * ((geometry.determination sign j).scale l z).re) +
        ((geometry.determination sign j).background z r).re := by
  have heq := (geometry.determination sign j).dependency_identity z
    (geometry.domain_inside sign j hz) r hr
  simpa [BandDetermination.scale] using congrArg Complex.re heq

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The retained buffer pays for an actual secondary cosine by a fixed
polynomial, with the angular real-part error kept explicitly. -/
theorem retained_cosine_lower_bound {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j l : Fin m} {z : ℂ}
    (hjl : j ≤ l) (hz : z ∈ (geometry.room sign j).domain) :
    Real.exp (-geometry.error.value z.re) / (1 + P.referenceLog l z.re) ^ geometry.bufferPower ≤
      Real.cos (((geometry.determination sign j).logarithm l z).im) := by
  let f := (geometry.determination sign j).logarithm l z
  let d := (1 + P.referenceLog l z.re) ^ geometry.bufferPower
  have hpositive := geometry.reference_positive sign j l z.re hz.1
  have hd : 0 < d := pow_pos (by linarith) _
  have hbuffer := geometry.retained_buffer sign j l z hjl hz
  change Real.exp (P.referenceLog l z.re) / d ≤ (Complex.exp f).re at hbuffer
  rw [Complex.exp_re] at hbuffer
  have hreal := (abs_le.mp (geometry.angular_real sign j l z hjl hz)).2
  have hexp : Real.exp (f.re - geometry.error.value z.re) ≤ Real.exp (P.referenceLog l z.re) :=
    Real.exp_le_exp.mpr (by dsimp only [f]; linarith)
  have hbound : Real.exp (f.re - geometry.error.value z.re) / d ≤
      Real.exp f.re * Real.cos f.im :=
    (div_le_div_of_nonneg_right hexp hd.le).trans hbuffer
  have hproduct : Real.exp f.re * (Real.exp (-geometry.error.value z.re) / d) ≤
      Real.exp f.re * Real.cos f.im := by
    rw [← mul_div_assoc, ← Real.exp_add]
    simpa only [sub_eq_add_neg] using hbound
  exact (mul_le_mul_iff_right₀ (Real.exp_pos f.re)).mp hproduct

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The first positive dependent child of a permitted cutoff cannot precede
its original band. -/
theorem cutoff_leading_at_or_after_band {r j child : Fin m}
    (hchild : 0 < F.coefficient r child)
    (hbefore : ∀ l, l < j → F.coefficient r l = 0) : j ≤ child := by
  by_contra h
  have hz := hbefore child (lt_of_not_ge h)
  linarith

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
