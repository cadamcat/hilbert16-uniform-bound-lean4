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
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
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
# Good Phase

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

/-- atHeight signedHeight. -/
theorem atHeight_signedHeight (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [signedHeight, atHeight, lateralSign]

end

section

/-- atHeight re. -/
theorem atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

end

section

/-- signedHeight atHeight. -/
theorem signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

end

section

/-- A band slice consists of its full named open vertical interval. -/
theorem atHeight_mem_band_iff {sign : Bool} (room : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ room.domain ↔
      room.start < u ∧ room.lower u < v ∧ v < room.upper u := by
  simp only [BandRoom.domain, mem_ofPred_eq, atHeight_re, signedHeight_atHeight]

end

section

/-- The selected good contour lies strictly inside the original room. -/
theorem good_height_mem_band {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : atHeight sign u (room.good u) ∈ room.domain := by
  apply (atHeight_mem_band_iff room _ _).mpr
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  exact ⟨hu, by linarith, by linarith⟩

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The phase uses the same signed height coordinate for both determinations. -/
def signedPhase (geometry : AngularGeometry P) (sign : Bool) (j l : Fin m)
    (u v : ℝ) : ℝ :=
  lateralSign sign * ((geometry.determination sign j).logarithm l (atHeight sign u v)).im

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Differentiating the actual vertical phase cancels the two lateral signs. -/
theorem hasDerivAt_signedPhase (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain) :
    HasDerivAt (signedPhase geometry sign j l u)
      (fderiv ℝ (fun w => ((geometry.determination sign j).logarithm l w).im)
        (atHeight sign u v) Complex.I) v := by
  let g : ℂ → ℝ := fun w => ((geometry.determination sign j).logarithm l w).im
  have hlog := ((geometry.determination sign j).logarithm_smooth l).contDiffAt
    ((geometry.determination sign j).domain_open.mem_nhds (geometry.domain_inside sign j hv))
  have hg : DifferentiableAt ℝ g (atHeight sign u v) :=
    Complex.imCLM.differentiableAt.comp _ (hlog.differentiableAt (by simp))
  have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := v))
  have hatt : HasDerivAt (fun t => atHeight sign u t)
      ((lateralSign sign : ℂ) * Complex.I) v := by
    simpa [atHeight, mul_comm, mul_left_comm, mul_assoc] using
      (hof.mul_const ((lateralSign sign : ℂ) * Complex.I)).const_add (u : ℂ)
  have hphase := (hg.hasFDerivAt.comp_hasDerivAt v hatt).const_mul (lateralSign sign)
  change HasDerivAt
    (fun t => lateralSign sign * ((geometry.determination sign j).logarithm l (atHeight sign u t)).im)
    _ v
  cases sign <;> simpa [lateralSign, g, map_neg] using hphase

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Small angular error makes the actual phase strictly increasing along
the entire vertical slice of its owning band. -/
theorem signedPhase_strictMonoOn (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u : ℝ} (hu : (geometry.room sign j).start < u)
    (hjl : j ≤ l) (herror : geometry.error.value u < 1) :
    StrictMonoOn (signedPhase geometry sign j l u)
      (Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u)) := by
  have hderiv (v : ℝ) (hv : v ∈ Ioo ((geometry.room sign j).lower u)
      ((geometry.room sign j).upper u)) :=
    hasDerivAt_signedPhase geometry (l := l) ((atHeight_mem_band_iff _ _ _).mpr ⟨hu, hv⟩)
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro v hv
    exact (hderiv v hv).continuousAt.continuousWithinAt
  · intro v hv
    have hv' := interior_subset hv
    rw [(hderiv v hv').deriv]
    have hspeed := geometry.angular_speed sign j l (atHeight sign u v) hjl
      ((atHeight_mem_band_iff _ _ _).mpr ⟨hu, hv'⟩)
    rw [atHeight_re] at hspeed
    have hpos := geometry.rates_positive sign l u (by rwa [geometry.common_start] at hu ⊢)
    have hpay := mul_lt_mul_of_pos_right herror hpos
    have hle := (abs_le.mp hspeed).1
    nlinarith

end

section

/-- atHeight im. -/
theorem atHeight_im (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).im = lateralSign sign * v := by
  simp [atHeight]

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Positive signed height gives a nonnegative signed phase whenever the
relative imaginary-part error is at most one. -/
theorem signedPhase_nonnegative (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) (hvpos : 0 ≤ v) (herror : geometry.error.value u ≤ 1) :
    0 ≤ signedPhase geometry sign j l u v := by
  have him := geometry.angular_imaginary sign j l (atHeight sign u v) hjl hv
  have hstart : (geometry.room sign l).start < u := by
    have hu : (geometry.room sign j).start < u := by simpa only [atHeight_re] using hv.1
    rwa [geometry.common_start] at hu ⊢
  have hrate := geometry.rates_positive sign l u hstart
  have hpay := mul_le_mul_of_nonneg_right herror (mul_nonneg hvpos hrate.le)
  rw [atHeight_re, atHeight_im] at him
  cases sign <;>
    simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
      abs_neg, abs_of_nonneg hvpos] at him <;>
    simp only [signedPhase, lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
    have hle := (abs_le.mp him).1 <;> have hge := (abs_le.mp him).2 <;> nlinarith

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every retained later phase is below the owning phase at positive
height, by the actual angular gap and ordered real rates. -/
theorem signedPhase_le_owning (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) (hvpos : 0 ≤ v) (herror : geometry.error.value u ≤ 1) :
    signedPhase geometry sign j l u v ≤ signedPhase geometry sign j j u v := by
  rcases lt_or_eq_of_le hjl with hjl | rfl
  · have hgap := geometry.angular_gap sign j j l (atHeight sign u v) le_rfl hjl hv
    have hstart : (geometry.room sign j).start < u := by simpa only [atHeight_re] using hv.1
    have hrate := geometry.real_rate_order sign j j l u hstart hjl
    have hpay := mul_le_mul_of_nonneg_right herror
      (mul_nonneg hvpos (sub_nonneg.mpr hrate.le))
    rw [atHeight_re, atHeight_im] at hgap
    cases sign <;>
      simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, Complex.sub_im,
        one_mul, neg_one_mul, abs_neg, abs_of_nonneg hvpos] at hgap <;>
      simp only [signedPhase, lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
      have hle := (abs_le.mp hgap).1 <;> have hge := (abs_le.mp hgap).2 <;> nlinarith
  · exact le_rfl

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- All retained later cosines have the owning good-contour lower bound
at positive height below that contour. -/
theorem cosine_ge_good_of_below (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) (hjl : j ≤ l)
    (hheight : 0 ≤ signedHeight sign z)
    (hgood : signedHeight sign z ≤ (geometry.room sign j).good z.re)
    (herror : geometry.error.value z.re < 1) :
    geometry.epsilon j / P.rate j z.re ≤
      Real.cos (((geometry.determination sign j).logarithm l z).im) := by
  let v := signedHeight sign z
  have hv : atHeight sign z.re v ∈ (geometry.room sign j).domain := by
    simpa only [v, atHeight_signedHeight] using hz
  have hgoodmem := good_height_mem_band (geometry.room sign j) hz.1
  have hmono := (signedPhase_strictMonoOn geometry hz.1 (le_refl j) herror).monotoneOn
  have hphasegood := geometry.good_phase sign j z.re hz.1
  have hlow := signedPhase_nonnegative geometry hv hjl hheight herror.le
  have hown := signedPhase_le_owning geometry hv hjl hheight herror.le
  have htop := hmono ((atHeight_mem_band_iff _ _ _).mp hv).2
    ((atHeight_mem_band_iff _ _ _).mp hgoodmem).2 hgood
  have hbound : signedPhase geometry sign j l z.re v ≤
      signedPhase geometry sign j j z.re ((geometry.room sign j).good z.re) := hown.trans htop
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hlow
    (hphasegood.2.le.trans (by linarith [Real.pi_pos])) hbound
  have hgoodcos := geometry.good_equation sign j z.re hz.1
  cases sign <;> simpa [signedPhase, lateralSign, v, atHeight_signedHeight, hgoodcos] using hcos

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every nonroot band starts above a positive preceding good collar. -/
theorem signedHeight_positive_of_nonroot (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} (hj : 0 < j.val) {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) : 0 < signedHeight sign z := by
  have hu : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hz.1
  let previous : Fin m := ⟨j.val - 1, by omega⟩
  have hpstart : (geometry.room sign previous).start < z.re := by
    rw [geometry.common_start]; exact hu
  have hsmall := (geometry.room sign previous).collar_small z.re hpstart
  have henter := geometry.entering_boundary sign j hj z.re hu
  have hlower := hz.2.1
  rw [henter] at hlower
  change (geometry.room sign previous).good z.re -
    (geometry.room sign previous).collarWidth z.re < signedHeight sign z at hlower
  linarith

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
