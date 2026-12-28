import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorAnalytic
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Differentiated Taylor control on a narrower forward strip -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Filter Set Metric
open scoped Topology

/-- A family has one offset from its anchors after which the first ordinary
derivatives are uniformly bounded on the unit strip. -/
def OrdinaryForwardUnitStrip {n N : ℕ} {ι : Type} {b : Space n}
    (ordinary : ι → OrdinaryTest n b N) (anchor : ι → ℝ) : Prop :=
  ∃ offset B : ℝ, 0 ≤ offset ∧ 0 ≤ B ∧
    ∀ i z, anchor i + offset ≤ z.re → |z.im| < 1 →
      z ∈ (ordinary i).domain ∧ ‖deriv (ordinary i).value z‖ ≤ B

/-- Later anchors and left cuts preserve the common derivative bound on the
same ordinary functions. The new ordinary domain contains the old strip past
each new anchor. Source: 03-separation.tex:91–112; 04-calculus.tex:746–784. -/
theorem OrdinaryForwardUnitStrip.restrictForward {n N N' : ℕ} {ι κ : Type} {b : Space n}
    {ordinary : ι → OrdinaryTest n b N} {anchor : ι → ℝ}
    {ordinary' : κ → OrdinaryTest n b N'} {anchor' : κ → ℝ}
    (H : OrdinaryForwardUnitStrip ordinary anchor) (index : κ → ι)
    (value : ∀ i, (ordinary' i).value = (ordinary (index i)).value)
    (later : ∀ i, anchor (index i) ≤ anchor' i)
    (domain : ∀ i z, anchor' i ≤ z.re →
      z ∈ (ordinary (index i)).domain → z ∈ (ordinary' i).domain) :
    OrdinaryForwardUnitStrip ordinary' anchor' := by
  obtain ⟨offset, bound, nonnegative, bound_nonnegative, strip⟩ := H
  refine ⟨offset, bound, nonnegative, bound_nonnegative, ?_⟩
  intro i z front thin
  obtain ⟨inside, derivative⟩ := strip (index i) z (by linarith [later i]) thin
  exact ⟨domain i z (by linarith) inside, by rw [value i]; exact derivative⟩

#print axioms OrdinaryForwardUnitStrip.restrictForward

/-- A common first derivative bound on the same ordinary tests' forward unit
strips supplies every fixed differentiated Taylor estimate on the narrower
rooms. The horizontal and vertical margins admit a common Cauchy radius.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,746–784. -/
theorem OrdinaryDerivativeTaylor.of_forwardUnitStrip {m n N : ℕ} {b : Space n}
    {ι κ : Type} (old : ι → OrdinaryTest n b N) (index : κ → ι)
    (room : κ → Bool → Fin m → Set ℂ) (start : ι → ℝ) (M : ℕ) {B : ℝ} (nonneg : 0 ≤ B)
    (strip : ∀ i w, start i ≤ w.re → |w.im| < 1 → w ∈ (old i).domain)
    (derivative : ∀ i w, start i ≤ w.re → |w.im| < 1 → ‖deriv (old i).value w‖ ≤ B)
    (margin : ∀ i sign j z, z ∈ room i sign j →
      start (index i) + 1 ≤ z.re ∧ |z.im| ≤ 1 / 2) :
    OrdinaryDerivativeTaylor (fun i => old (index i)) room M := by
  let L := max 1 M
  let K := (L.factorial : ℝ) * B * 4 ^ L
  have Knonneg : 0 ≤ K := by positivity
  refine ⟨K, Knonneg, ?_⟩
  intro i sign band j u v inside
  let a := index i
  let O := old a
  let f := fun z : ℂ => O.value z j
  let g := fun x : ℝ => (O.real_reference x j : ℂ)
  obtain ⟨forward, narrow⟩ := margin i sign band _ inside
  have forwardU : start a + 1 ≤ u := by simpa [a] using forward
  have narrowV : |v| ≤ 1 / 2 := by simpa using narrow
  have analytic : AnalyticOnNhd ℂ f O.domain :=
    fun z hz => ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).analyticAt _).comp
      (O.holomorphic z hz)
  have disk (z : ℂ) (after : start a + 1 ≤ z.re) (small : |z.im| ≤ 1 / 2) :
      ∀ w ∈ closedBall z (1 / 4 : ℝ), start a ≤ w.re ∧ |w.im| < 1 := by
    intro w hw
    have normDiff : ‖w - z‖ ≤ 1 / 4 := by simpa [mem_closedBall, dist_eq_norm] using hw
    have reDiff := (Complex.abs_re_le_norm (w - z)).trans normDiff
    have imDiff := (Complex.abs_im_le_norm (w - z)).trans normDiff
    rw [Complex.sub_re] at reDiff
    rw [Complex.sub_im] at imDiff
    refine ⟨by linarith [(abs_le.mp reDiff).1], ?_⟩
    calc
      |w.im| = |(w.im - z.im) + z.im| := by rw [sub_add_cancel]
      _ ≤ |w.im - z.im| + |z.im| := abs_add_le _ _
      _ < 1 := by linarith
  have jets (p : ℕ) (positive : 0 < p) (order : p ≤ L + 1) (z : ℂ)
      (after : start a + 1 ≤ z.re) (small : |z.im| ≤ 1 / 2) :
      ‖iteratedDeriv p f z‖ ≤ K := by
    have ball := disk z after small
    have domain : closedBall z (1 / 4 : ℝ) ⊆ O.domain :=
      fun w hw => strip a w (ball w hw).1 (ball w hw).2
    have analyticDeriv : AnalyticOnNhd ℂ (deriv f) O.domain := by
      simpa only [Function.iterate_one] using analytic.iterated_deriv 1
    have derivativeBound (w : ℂ) (hw : w ∈ closedBall z (1 / 4 : ℝ)) : ‖deriv f w‖ ≤ B := by
      have hwO := domain hw
      have coord : deriv f w = deriv O.value w j :=
        ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt w
          (O.holomorphic w hwO).differentiableAt.hasDerivAt).deriv
      rw [coord]
      exact (norm_le_pi_norm _ j).trans (derivative a w (ball w hw).1 (ball w hw).2)
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    have low : p ≤ L := by omega
    rw [iteratedDeriv_succ']
    refine (Hilbert16.ImplicitRoots.norm_iteratedDeriv_le_of_closedBall O.domain_open
      analyticDeriv (by norm_num) domain derivativeBound p).trans ?_
    have fact : (p.factorial : ℝ) ≤ L.factorial := by exact_mod_cast Nat.factorial_le low
    have power : (4 : ℝ) ^ p ≤ 4 ^ L := pow_le_pow_right₀ (by norm_num) low
    dsimp [K]
    rw [div_eq_mul_inv, ← inv_pow, show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
    exact mul_le_mul (mul_le_mul_of_nonneg_right fact nonneg) power (by positivity) (by positivity)
  have onAxis : (u : ℂ) ∈ O.domain := strip a _ (by simpa using (by linarith : start a ≤ u)) (by simp)
  have agreement : g =ᶠ[𝓝 u] fun x : ℝ => f (x : ℂ) := by
    filter_upwards [(O.domain_open.preimage Complex.continuous_ofReal).mem_nhds onAxis] with x hx
    exact (congrFun (O.real_agreement x hx) j).symm
  have center (p : ℕ) : realJet p g u = iteratedDeriv p f (u : ℂ) := by
    have germ : realJet p g u = realJet p (fun x : ℝ => f (x : ℂ)) u := by
      simpa only [realJet, iteratedDeriv_eq_iterate] using agreement.iteratedDeriv_eq p
    exact germ.trans (Hilbert16.ImplicitRoots.realJet_restrict O.domain_open analytic p onAxis)
  have segment (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      start a + 1 ≤ ((u : ℂ) + (t : ℂ) * (Complex.I * v)).re ∧
        |((u : ℂ) + (t : ℂ) * (Complex.I * v)).im| ≤ 1 / 2 := by
    constructor
    · simpa using forwardU
    · have im : ((u : ℂ) + (t : ℂ) * (Complex.I * v)).im = t * v := by simp
      rw [im, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg v) ht.2).trans narrowV
  refine ⟨fun p positive order => ?_, fun q p order positive pq => ?_⟩
  · change ‖realJet p g u‖ ≤ K
    rw [center]
    exact jets p positive (order.trans (Nat.le_succ _)) _ (by simpa using forwardU) (by simp)
  · have segmentMem : ∀ t ∈ Icc (0 : ℝ) 1,
        (u : ℂ) + (t : ℂ) * (Complex.I * v) ∈ O.domain := by
      intro t ht
      obtain ⟨after, small⟩ := segment t ht
      exact strip a _ (by linarith) (small.trans_lt (by norm_num))
    refine norm_ordinary_differentiatedTaylor_le O.domain_open analytic u v
      segmentMem q p pq center ?_
    intro t ht
    obtain ⟨after, small⟩ := segment t ht
    exact jets (q + 1) (by omega) (Nat.succ_le_succ order) _ after small

#print axioms OrdinaryDerivativeTaylor.of_forwardUnitStrip

end Hilbert16.Blueprint
