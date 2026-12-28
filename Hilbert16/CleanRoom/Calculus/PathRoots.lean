import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.TaylorProducts
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # One root for each complex input along one free path

In the later bands a sheet carries the free path of its test. The last free logarithm is the exponential of
the time, so the free inputs near the path determine the time, and the Taylor centres along the path at two
near times almost agree. The root recorded by one path at one complex input is therefore unique.
Source: `02-flags.tex:288–304`; `04-calculus.tex:223–231,825–855,889–939,998–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k}

/-- The real free logarithms of a path about one time, run in the direction of a sign. -/
def pathCurve (path : ℂ → Fin k → ℂ) (sign : Bool) (u t : ℝ) (l : Fin k) : ℝ :=
  (path ((u + lateralSign sign * t : ℝ) : ℂ) l).re

/-- The Taylor centre of a free logarithm of a path at one time. -/
def pathCentre (path : ℂ → Fin k → ℂ) (sign : Bool) (M : ℕ) (z : ℂ) (l : Fin k) : ℂ :=
  realTaylor M (fun t => (pathCurve path sign z.re t l : ℂ)) 0 (signedHeight sign z)

/-- Two times of a path with near free logarithms and near Taylor centres.
Source: `04-calculus.tex:927–939,998–1004`. -/
def CloseTimes (path : ℂ → Fin k → ℂ) (sign : Bool) (M : ℕ) (power : ℝ) (z z' : ℂ) : Prop :=
  ∀ l, |pathCurve path sign z'.re 0 l - pathCurve path sign z.re 0 l| ≤ 1 ∧
    ‖pathCentre path sign M z' l - pathCentre path sign M z l‖ ≤
      signedHeight sign z ^ M * Real.exp (power * pathCurve path sign z.re 0 l) ∧
    ‖pathCentre path sign M z' l - pathCentre path sign M z l‖ ≤
      signedHeight sign z' ^ M * Real.exp (power * pathCurve path sign z'.re 0 l)

theorem CloseTimes.symm {path : ℂ → Fin k → ℂ} {sign : Bool} {M : ℕ} {power : ℝ} {z z' : ℂ}
    (h : CloseTimes path sign M power z z') : CloseTimes path sign M power z' z := fun l =>
  ⟨by rw [abs_sub_comm]; exact (h l).1, by rw [norm_sub_rev]; exact (h l).2.2, by rw [norm_sub_rev]; exact (h l).2.1⟩

private theorem jet_translate (f : ℝ → ℝ) (u c : ℝ) (a : ℕ) :
    iteratedDeriv a (fun t => f (u + c * t)) 0 = c ^ a * iteratedDeriv a f u := by
  have h := congrFun (realJet_rescale (fun t => (f (u + t) : ℂ)) c a) 0
  rw [congrFun (realJet_ofReal a fun t => f (u + c * t)) 0, realJet_ofReal a fun t => f (u + t), mul_zero] at h
  beta_reduce at h
  rw [iteratedDeriv_comp_const_add] at h
  beta_reduce at h
  rw [add_zero] at h
  exact_mod_cast h

/-- The Taylor centres of a smooth path move continuously with the time. -/
theorem pathCentre_continuousAt {path : ℂ → Fin k → ℂ} (sign : Bool) (M : ℕ) {z : ℂ} {l : Fin k}
    (smooth : ContDiffAt ℝ ∞ (fun u : ℝ => (path u l).re) z.re) :
    ContinuousAt (fun z => pathCentre path sign M z l) z := by
  have form : (fun z => pathCentre path sign M z l) = fun z : ℂ => ∑ a ∈ Finset.range (M + 1),
      (Complex.I * ((signedHeight sign z : ℝ) : ℂ)) ^ a / (a.factorial : ℂ) *
        ((lateralSign sign ^ a * iteratedDeriv a (fun u : ℝ => (path u l).re) z.re : ℝ) : ℂ) := by
    funext z
    unfold pathCentre realTaylor
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [congrFun (realJet_ofReal a fun t => pathCurve path sign z.re t l) 0]
    congr 3
    exact jet_translate (fun u : ℝ => (path u l).re) z.re (lateralSign sign) a
  rw [form]
  have height : Continuous fun z : ℂ => signedHeight sign z := by
    exact continuous_const.mul Complex.continuous_im
  refine tendsto_finset_sum _ fun a _ => ?_
  have jet : ContinuousAt (iteratedDeriv a fun u : ℝ => (path u l).re) z.re := by
    have h : ContinuousAt (iteratedFDeriv ℝ a fun u : ℝ => (path u l).re) z.re :=
      (smooth.differentiableAt_iteratedFDeriv (m := a) (by exact_mod_cast WithTop.coe_lt_top _)).continuousAt
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin a => ℝ) ℝ fun _ => 1).continuous.continuousAt).comp h
  have jet' : ContinuousAt (fun z : ℂ => iteratedDeriv a (fun u : ℝ => (path u l).re) z.re) z :=
    ContinuousAt.comp (g := iteratedDeriv a fun u : ℝ => (path u l).re) (f := Complex.re) jet
      Complex.continuous_re.continuousAt
  have first : ContinuousAt (fun z : ℂ => (Complex.I * ((signedHeight sign z : ℝ) : ℂ)) ^ a / (a.factorial : ℂ)) z :=
    (((continuous_const.mul (Complex.continuous_ofReal.comp height)).pow a).div_const _).continuousAt
  exact first.mul (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul jet'))

/-- Near times of a smooth path are close. -/
theorem closeTimes_near {path : ℂ → Fin k → ℂ} (sign : Bool) (M : ℕ) (power : ℝ) {z : ℂ}
    (positive : 0 < signedHeight sign z) (smooth : ∀ l, ContDiffAt ℝ ∞ (fun u : ℝ => (path u l).re) z.re) :
    ∀ᶠ z' in 𝓝 z, CloseTimes path sign M power z z' := by
  refine eventually_all.mpr fun l => ?_
  have base (z : ℂ) : pathCurve path sign z.re 0 l = (path (z.re : ℂ) l).re := by
    simp only [pathCurve, mul_zero, add_zero]
  have point : ContinuousAt (fun z : ℂ => pathCurve path sign z.re 0 l) z := by
    have same : (fun z : ℂ => pathCurve path sign z.re 0 l) = fun z : ℂ => (path (z.re : ℂ) l).re := funext base
    rw [same]
    exact ContinuousAt.comp (g := fun u : ℝ => (path u l).re) (f := Complex.re) (smooth l).continuousAt
      Complex.continuous_re.continuousAt
  have centre := pathCentre_continuousAt sign M (smooth l)
  have height : ContinuousAt (fun z : ℂ => signedHeight sign z) z := by
    exact (continuous_const.mul Complex.continuous_im).continuousAt
  have error : Tendsto (fun z' => ‖pathCentre path sign M z' l - pathCentre path sign M z l‖) (𝓝 z) (𝓝 0) := by
    have h := (centre.sub (continuousAt_const (y := pathCentre path sign M z l))).norm
    have h' : Tendsto (fun z' => ‖pathCentre path sign M z' l - pathCentre path sign M z l‖) (𝓝 z)
        (𝓝 ‖pathCentre path sign M z l - pathCentre path sign M z l‖) := h
    simpa only [sub_self, norm_zero] using h'
  have move : Tendsto (fun z' : ℂ => |pathCurve path sign z'.re 0 l - pathCurve path sign z.re 0 l|) (𝓝 z) (𝓝 0) := by
    have h : Tendsto (fun z' : ℂ => |pathCurve path sign z'.re 0 l - pathCurve path sign z.re 0 l|) (𝓝 z)
        (𝓝 |pathCurve path sign z.re 0 l - pathCurve path sign z.re 0 l|) :=
      (point.sub (continuousAt_const (y := pathCurve path sign z.re 0 l))).abs
    simpa only [sub_self, abs_zero] using h
  have own : 0 < signedHeight sign z ^ M * Real.exp (power * pathCurve path sign z.re 0 l) :=
    mul_pos (pow_pos positive _) (Real.exp_pos _)
  have other : Tendsto (fun z' : ℂ => signedHeight sign z' ^ M * Real.exp (power * pathCurve path sign z'.re 0 l)) (𝓝 z)
      (𝓝 (signedHeight sign z ^ M * Real.exp (power * pathCurve path sign z.re 0 l))) :=
    (height.pow M).mul (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul point))
  filter_upwards [move.eventually (gt_mem_nhds one_pos), error.eventually (gt_mem_nhds own),
    error.eventually_lt other own] with z' h₁ h₂ h₃
  exact ⟨h₁.le, h₂.le, h₃.le⟩

/-- The last free scale determines the time below the first period. -/
theorem time_of_last {z : ℂ} (low : |z.im| < Real.pi) (inner : |(Complex.exp z).im| < Real.pi) {U : Set ℂ}
    (hU : U ∈ 𝓝 z) : ∃ δ : ℝ, 0 < δ ∧ ∀ z' : ℂ, |z'.im| < Real.pi → |(Complex.exp z').im| < Real.pi →
      ‖Complex.exp (Complex.exp z') - Complex.exp (Complex.exp z)‖ < 2 * δ → z' ∈ U := by
  have back (z : ℂ) (h : |z.im| < Real.pi) : Complex.log (Complex.exp z) = z :=
    Complex.log_exp (abs_lt.mp h).1 (abs_lt.mp h).2.le
  have slit (z : ℂ) (h : |z.im| < Real.pi) : Complex.exp z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [← Complex.log_im, back z h]
    exact (abs_lt.mp h).2.ne
  have continuous : ContinuousAt (fun y => Complex.log (Complex.log y)) (Complex.exp (Complex.exp z)) := by
    refine ContinuousAt.comp (g := Complex.log) (f := Complex.log) ?_ (continuousAt_clog (slit _ inner))
    rw [back _ inner]
    exact continuousAt_clog (slit _ low)
  have value : Complex.log (Complex.log (Complex.exp (Complex.exp z))) = z := by rw [back _ inner, back _ low]
  have target : U ∈ 𝓝 ((fun y => Complex.log (Complex.log y)) (Complex.exp (Complex.exp z))) := by
    beta_reduce
    rw [value]
    exact hU
  have near : ∀ᶠ y in 𝓝 (Complex.exp (Complex.exp z)), Complex.log (Complex.log y) ∈ U := continuous target
  obtain ⟨δ, positive, fit⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨δ / 2, half_pos positive, fun z' low' inner' h => ?_⟩
  have := fit (show dist (Complex.exp (Complex.exp z')) (Complex.exp (Complex.exp z)) < δ by
    rw [dist_eq_norm]; linarith)
  rwa [back _ inner', back _ low'] at this

open Classical in
/-- A distance below which the last free input determines a close time. -/
def pathTolerance (path : ℂ → Fin k → ℂ) (sign : Bool) (M : ℕ) (power : ℝ) (z : ℂ) : ℝ :=
  if h : ∃ δ : ℝ, 0 < δ ∧ ∀ z' : ℂ, |z'.im| < Real.pi → |(Complex.exp z').im| < Real.pi →
      ‖Complex.exp (Complex.exp z') - Complex.exp (Complex.exp z)‖ < 2 * δ → CloseTimes path sign M power z z'
  then h.choose else 0

theorem pathTolerance_positive {path : ℂ → Fin k → ℂ} (sign : Bool) (M : ℕ) (power : ℝ) {z : ℂ}
    (low : |z.im| < Real.pi) (inner : |(Complex.exp z).im| < Real.pi) (positive : 0 < signedHeight sign z)
    (smooth : ∀ l, ContDiffAt ℝ ∞ (fun u : ℝ => (path u l).re) z.re) : 0 < pathTolerance path sign M power z := by
  have h : ∃ δ : ℝ, 0 < δ ∧ ∀ z' : ℂ, |z'.im| < Real.pi → |(Complex.exp z').im| < Real.pi →
      ‖Complex.exp (Complex.exp z') - Complex.exp (Complex.exp z)‖ < 2 * δ → CloseTimes path sign M power z z' :=
    time_of_last low inner (closeTimes_near sign M power positive smooth)
  rw [pathTolerance, dif_pos h]
  exact h.choose_spec.1

theorem pathTolerance_close {path : ℂ → Fin k → ℂ} {sign : Bool} {M : ℕ} {power : ℝ} {z z' : ℂ}
    (low : |z'.im| < Real.pi) (inner : |(Complex.exp z').im| < Real.pi)
    (near : ‖Complex.exp (Complex.exp z') - Complex.exp (Complex.exp z)‖ < 2 * pathTolerance path sign M power z) :
    CloseTimes path sign M power z z' := by
  unfold pathTolerance at near
  split at near
  · rename_i h
    exact h.choose_spec.2 z' low inner near
  · rw [mul_zero] at near
    exact absurd near (not_lt.mpr (norm_nonneg _))

/-- A recorded root of one free path: its curve runs along the path at the time of the input.
Source: `04-calculus.tex:223–231,825–855,889–939,998–1004`. -/
def PathRoot (X : CentreScheme F n q) (E : Fin q → LiftedFunction Tag ((n + q) + k)) (t : Tag)
    (path : ℂ → Fin k → ℂ) (sign : Bool) (w : ComplexSpace (n + k)) (x : ComplexSpace q) : Prop :=
  ∃ (z : ℂ) (size : ℝ) (γ : ℝ → Space (n + k)) (last : Fin k), (F.freeNode last).val + 1 = m ∧
    |z.im| < Real.pi ∧ |(Complex.exp z).im| < Real.pi ∧
    (∀ s l, γ s (Fin.natAdd n l) = pathCurve path sign z.re s l) ∧
    CurveRoot X E t w x (signedHeight sign z) size γ ∧
    ‖w (Fin.natAdd n last) - Complex.exp (Complex.exp z)‖ < pathTolerance path sign X.order X.power z

/-- Two roots recorded by one path and one sign at one complex input are equal, as soon as each is a zero of the
equations of the other at its determination.
Source: `04-calculus.tex:223–231,825–855,889–939,998–1004`. -/
theorem pathRoot_unique_cross (n k M broad : ℕ) (orders : broad + 2 ≤ M) {power K : ℝ} (power0 : 0 ≤ power)
    (K1 : 1 ≤ K) :
    ∃ height : ℝ, 0 < height ∧ ∀ {Tag : Type} {m q : ℕ} {F : FlagSignature m k} (X : CentreScheme F n q),
      X.order = M → X.broad = broad → X.power = power → X.height ≤ height → X.Regular K →
      ∀ (E E' : Fin q → LiftedFunction Tag ((n + q) + k)) (t t' : Tag) (path : ℂ → Fin k → ℂ) (sign : Bool)
        (w : ComplexSpace (n + k)) (x x' : ComplexSpace q),
        PathRoot X E t path sign w x → PathRoot X E' t' path sign w x' → ZeroAt E t w x' → ZeroAt E' t' w x →
          x = x' := by
  obtain ⟨height, height0, unique⟩ := curveRoot_unique_cross n k M broad orders (ρ := 1) power0 K1 zero_le_one
  refine ⟨height, height0, ?_⟩
  intro Tag m q F X order_ broad_ power_ height_ regular E E' t t' path sign w x x'
  rintro ⟨z, size, γ, last, isLast, low, inner, along, root, near⟩
    ⟨z', size', γ', last', isLast', low', inner', along', root', near'⟩ zero zero'
  have same : last' = last := F.freeNode.injective (Fin.ext (by omega))
  subst same
  have close : CloseTimes path sign X.order X.power z z' := by
    have triangle : ‖Complex.exp (Complex.exp z') - Complex.exp (Complex.exp z)‖ <
        pathTolerance path sign X.order X.power z + pathTolerance path sign X.order X.power z' := by
      have h := norm_sub_le (w (Fin.natAdd n last') - Complex.exp (Complex.exp z))
        (w (Fin.natAdd n last') - Complex.exp (Complex.exp z'))
      rw [sub_sub_sub_cancel_left] at h
      linarith
    rcases le_total (pathTolerance path sign X.order X.power z') (pathTolerance path sign X.order X.power z) with h | h
    · exact pathTolerance_close low' inner' (by linarith)
    · exact (pathTolerance_close low inner (by rw [norm_sub_rev]; linarith)).symm
  have ordered (E E' : Fin q → LiftedFunction Tag ((n + q) + k)) (t t' : Tag) (x₀ x₁ : ComplexSpace q) (z₀ z₁ : ℂ)
      (size₀ size₁ : ℝ) (γ₀ γ₁ : ℝ → Space (n + k))
      (along₀ : ∀ s l, γ₀ s (Fin.natAdd n l) = pathCurve path sign z₀.re s l)
      (along₁ : ∀ s l, γ₁ s (Fin.natAdd n l) = pathCurve path sign z₁.re s l)
      (le : signedHeight sign z₁ ≤ signedHeight sign z₀) (root₀ : CurveRoot X E t w x₀ (signedHeight sign z₀) size₀ γ₀)
      (root₁ : CurveRoot X E' t' w x₁ (signedHeight sign z₁) size₁ γ₁) (zero₁ : ZeroAt E t w x₁)
      (close : CloseTimes path sign X.order X.power z₀ z₁) : x₀ = x₁ := by
    refine unique X order_ broad_ power_ height_ regular E E' t t' w x₀ x₁ _ _ size₀ size₁ γ₀ γ₁ le root₀ root₁ zero₁
      (fun l => by rw [along₀, along₁]; exact (close l).1) fun l => ?_
    subst order_ power_
    simp only [along₀, along₁, one_mul]
    exact (close l).2.1
  rcases le_total (signedHeight sign z') (signedHeight sign z) with h | h
  · exact ordered E E' t t' x x' z z' size size' γ γ' along along' h root root' zero close
  · exact (ordered E' E t' t x' x z' z size' size γ' γ along' along h root' root zero' close.symm).symm

theorem PathRoot.zero {X : CentreScheme F n q} {E : Fin q → LiftedFunction Tag ((n + q) + k)} {t : Tag}
    {path : ℂ → Fin k → ℂ} {sign : Bool} {w : ComplexSpace (n + k)} {x : ComplexSpace q}
    (h : PathRoot X E t path sign w x) : ZeroAt E t w x := by
  obtain ⟨_, _, _, _, _, _, _, _, root, _⟩ := h
  exact root.zero

/-- A complex input has at most one root recorded by one path, one sign and one determination.
Source: `04-calculus.tex:223–231,825–855,889–939,998–1004`. -/
theorem pathRoot_unique (n k M broad : ℕ) (orders : broad + 2 ≤ M) {power K : ℝ} (power0 : 0 ≤ power) (K1 : 1 ≤ K) :
    ∃ height : ℝ, 0 < height ∧ ∀ {Tag : Type} {m q : ℕ} {F : FlagSignature m k} (X : CentreScheme F n q),
      X.order = M → X.broad = broad → X.power = power → X.height ≤ height → X.Regular K →
      ∀ (E : Fin q → LiftedFunction Tag ((n + q) + k)) (t : Tag) (path : ℂ → Fin k → ℂ) (sign : Bool)
        (w : ComplexSpace (n + k)) (x x' : ComplexSpace q),
        PathRoot X E t path sign w x → PathRoot X E t path sign w x' → x = x' := by
  obtain ⟨height, height0, unique⟩ := pathRoot_unique_cross n k M broad orders power0 K1
  exact ⟨height, height0, fun X order_ broad_ power_ height_ regular E t path sign w x x' h h' =>
    unique X order_ broad_ power_ height_ regular E E t t path sign w x x' h h' h'.zero h.zero⟩

#print axioms closeTimes_near
#print axioms time_of_last
#print axioms pathTolerance_positive
#print axioms pathRoot_unique_cross
#print axioms pathRoot_unique

end Hilbert16.CleanRoom
