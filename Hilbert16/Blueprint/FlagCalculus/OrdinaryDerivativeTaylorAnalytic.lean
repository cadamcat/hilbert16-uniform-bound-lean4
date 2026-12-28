import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Differentiated Taylor control from strip derivatives -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Filter Set
open scoped Topology

/-- On a vertical line, the real order-`p` jet is the complex order-`p`
jet multiplied by the corresponding power of `I`. -/
theorem realJet_verticalLine {f : ℂ → ℂ} {U : Set ℂ} (openU : IsOpen U)
    (analytic : AnalyticOnNhd ℂ f U) (u v : ℝ) (p : ℕ)
    (inside : (u : ℂ) + Complex.I * v ∈ U) :
    realJet p (fun t : ℝ => f ((u : ℂ) + Complex.I * t)) v =
      Complex.I ^ p * iteratedDeriv p f ((u : ℂ) + Complex.I * v) := by
  let line := fun t : ℝ => (u : ℂ) + Complex.I * t
  have smooth : Continuous line := by
    change Continuous (fun t : ℝ => (u : ℂ) + Complex.I * Complex.ofRealCLM t)
    exact continuous_const.add (continuous_const.mul Complex.ofRealCLM.continuous)
  change realJet p (f ∘ line) v = _
  simp only [realJet, ← iteratedDeriv_eq_iterate]
  change iteratedDeriv p (f ∘ line) v = Complex.I ^ p * iteratedDeriv p f (line v)
  induction p generalizing v with
  | zero => simp [Function.comp_def]
  | succ p ih =>
    have event : iteratedDeriv p (f ∘ line) =ᶠ[𝓝 v]
        fun t => Complex.I ^ p * iteratedDeriv p f (line t) := by
      filter_upwards [smooth.continuousAt.eventually (openU.mem_nhds inside)] with t ht
      exact ih t ht
    have outer : AnalyticAt ℂ (iteratedDeriv p f) (line v) := by
      rw [iteratedDeriv_eq_iterate]
      exact (analytic.iterated_deriv p) _ inside
    have inner : HasDerivAt line Complex.I v := by
      simpa only [Complex.ofReal_one, mul_one, line, Complex.ofRealCLM_apply] using
        ((Complex.ofRealCLM.hasFDerivAt (x := v).hasDerivAt).const_mul Complex.I).const_add (u : ℂ)
    have derivative := ((outer.differentiableAt.hasDerivAt.scomp v inner).const_mul
      (Complex.I ^ p)).deriv
    simp only [Function.comp_apply] at derivative
    rw [iteratedDeriv_succ, event.deriv_eq, derivative, iteratedDeriv_succ, pow_succ, smul_eq_mul]
    ring

private theorem iteratedDeriv_iteratedDeriv_add {f : ℂ → ℂ} (p h : ℕ) :
    iteratedDeriv h (iteratedDeriv p f) = iteratedDeriv (h + p) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- The order-`p` vertical derivative of the Taylor error is estimated by
the Taylor remainder for the order-`p` complex derivative along the segment.
Source: 04-calculus.tex:746–784. -/
theorem norm_ordinary_differentiatedTaylor_le {f : ℂ → ℂ} {g : ℝ → ℂ} {U : Set ℂ}
    (openU : IsOpen U) (analytic : AnalyticOnNhd ℂ f U) (u v : ℝ)
    (segment : ∀ t ∈ Icc (0 : ℝ) 1, (u : ℂ) + (t : ℂ) * (Complex.I * v) ∈ U)
    (q p : ℕ) (order : p ≤ q) {B : ℝ}
    (center : ∀ h : ℕ, realJet h g u = iteratedDeriv h f (u : ℂ))
    (next : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv (q + 1) f ((u : ℂ) + (t : ℂ) * (Complex.I * v))‖ ≤ B) :
    ‖realJet p (fun y => f ((u : ℂ) + Complex.I * y)) v - realJet p (realTaylor q g u) v‖ ≤
      B * |v| ^ (q + 1 - p) := by
  have Bnonneg := (norm_nonneg _).trans (next 0 (left_mem_Icc.mpr zero_le_one))
  let w := Complex.I * (v : ℂ)
  let r := q - p
  have endpoint : (u : ℂ) + Complex.I * (v : ℂ) ∈ U := by
    simpa only [one_mul, Complex.ofReal_one] using segment 1 (right_mem_Icc.mpr zero_le_one)
  have jet := realJet_verticalLine openU analytic u v p endpoint
  have analyticP : AnalyticOnNhd ℂ (iteratedDeriv p f) U := by
    rw [iteratedDeriv_eq_iterate]
    exact analytic.iterated_deriv p
  have error := Hilbert16.ImplicitRoots.norm_taylor_segment_le openU analyticP segment r
    (B := B) (by
      intro t ht
      rw [iteratedDeriv_iteratedDeriv_add, show r + 1 + p = q + 1 by dsimp [r]; omega]
      exact next t ht)
  have count : q + 1 - p = r + 1 := by dsimp [r]; omega
  have polynomial : realJet p (realTaylor q g u) v =
      Complex.I ^ p * ∑ h ∈ Finset.range (r + 1), w ^ h / (h.factorial : ℂ) *
        iteratedDeriv h (iteratedDeriv p f) (u : ℂ) := by
    rw [Hilbert16.OneRateLayers.PathSupply.realJet_realTaylor, count, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [center, iteratedDeriv_iteratedDeriv_add, pow_add]
    simp only [w, mul_pow]
    ring
  rw [jet, polynomial, ← mul_sub, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  refine error.trans ?_
  rw [count, show ‖w‖ = |v| by simp [w, Complex.norm_real, Real.norm_eq_abs]]
  have fact : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one fact)).mpr
    (le_mul_of_one_le_right (mul_nonneg Bnonneg (pow_nonneg (abs_nonneg v) _)) fact)

/-- The same ordinary input supplies its differentiated Taylor comparison
from bounds on the complex jets on the vertical segments it reads. -/
theorem OrdinaryDerivativeTaylor.of_complexJetsOnSegments {m n N : ℕ} {b : Space n} {ι : Type}
    (ordinary : ι → OrdinaryTest n b N) (rooms : ι → Bool → Fin m → Set ℂ)
    (M : ℕ) (B : ℝ) (nonneg : 0 ≤ B)
    (segment : ∀ i sign band (u v : ℝ), (u : ℂ) + Complex.I * v ∈ rooms i sign band →
      ∀ t ∈ Icc (0 : ℝ) 1, (u : ℂ) + (t : ℂ) * (Complex.I * v) ∈ (ordinary i).domain)
    (bound : ∀ i sign band j (u v : ℝ), (u : ℂ) + Complex.I * v ∈ rooms i sign band →
      ∀ p : ℕ, 0 < p → p ≤ max 1 M + 1 → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedDeriv p (fun w => (ordinary i).value w j)
          ((u : ℂ) + (t : ℂ) * (Complex.I * v))‖ ≤ B) :
    OrdinaryDerivativeTaylor ordinary rooms M := by
  refine ⟨B, nonneg, ?_⟩
  intro i sign band j u v inside
  let O := ordinary i
  let f := fun z => O.value z j
  let g := fun x => (O.real_reference x j : ℂ)
  have segments := segment i sign band u v inside
  have center : (u : ℂ) ∈ O.domain := by simpa using segments 0 (left_mem_Icc.mpr zero_le_one)
  have analytic : AnalyticOnNhd ℂ f O.domain := fun z hz =>
    ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).analyticAt _).comp (O.holomorphic z hz)
  have real : g =ᶠ[𝓝 u] fun x : ℝ => f (x : ℂ) := by
    filter_upwards [Complex.ofRealCLM.continuous.continuousAt.eventually
      (O.domain_open.mem_nhds center)] with x hx
    exact (congrFun (O.real_agreement x hx) j).symm
  have jets (p : ℕ) : realJet p g u = iteratedDeriv p f (u : ℂ) := by
    have germ : realJet p g u = realJet p (fun x : ℝ => f (x : ℂ)) u := by
      simpa only [realJet, iteratedDeriv_eq_iterate] using real.iteratedDeriv_eq p
    exact germ.trans (Hilbert16.ImplicitRoots.realJet_restrict O.domain_open analytic p center)
  refine ⟨fun p pos order => ?_, fun q p hq _ hp => ?_⟩
  · change ‖realJet p g u‖ ≤ B
    rw [jets]
    simpa using bound i sign band j u v inside p pos (by omega) 0
      (left_mem_Icc.mpr zero_le_one)
  · exact norm_ordinary_differentiatedTaylor_le O.domain_open analytic u v segments q p hp jets
      (fun t ht => bound i sign band j u v inside (q + 1) (by omega) (by omega) t ht)

theorem OrdinaryDerivativeTaylor.of_complexJets {m n N : ℕ} {b : Space n} {ι : Type}
    (ordinary : ι → OrdinaryTest n b N) (rooms : ι → Bool → Fin m → Set ℂ)
    (M : ℕ) (B : ℝ) (nonneg : 0 ≤ B)
    (segment : ∀ i sign band (u v : ℝ), (u : ℂ) + Complex.I * v ∈ rooms i sign band →
      ∀ t ∈ Icc (0 : ℝ) 1, (u : ℂ) + (t : ℂ) * (Complex.I * v) ∈ (ordinary i).domain)
    (bound : ∀ i j p, 0 < p → p ≤ max 1 M + 1 → ∀ z ∈ (ordinary i).domain,
      ‖iteratedDeriv p (fun w => (ordinary i).value w j) z‖ ≤ B) :
    OrdinaryDerivativeTaylor ordinary rooms M :=
  OrdinaryDerivativeTaylor.of_complexJetsOnSegments ordinary rooms M B nonneg segment
    (fun i sign band j u v inside p pos order t ht =>
      bound i j p pos order _ (segment i sign band u v inside t ht))

#print axioms norm_ordinary_differentiatedTaylor_le
#print axioms OrdinaryDerivativeTaylor.of_complexJetsOnSegments
#print axioms OrdinaryDerivativeTaylor.of_complexJets

end Hilbert16.Blueprint
