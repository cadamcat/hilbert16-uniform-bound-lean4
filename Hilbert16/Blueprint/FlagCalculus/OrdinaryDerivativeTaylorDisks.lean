import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorAnalytic
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Differentiated Taylor control from disks along vertical columns -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Filter Metric Set
open scoped Topology

/-- A common disk radius and first derivative bound along the vertical
segments give all requested differentiated Taylor comparisons. -/
theorem OrdinaryDerivativeTaylor.of_derivativeDisks {m n N : ℕ} {ι : Type} {b : Space n}
    (ordinary : ι → OrdinaryTest n b N) (room : ι → Bool → Fin m → Set ℂ)
    (M : ℕ) {ρ B : ℝ} (radius : 0 < ρ) (nonnegative : 0 ≤ B)
    (disks : ∀ i sign band (u v : ℝ), (u : ℂ) + Complex.I * v ∈ room i sign band →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall ((u : ℂ) + (t : ℂ) * (Complex.I * v)) ρ,
        w ∈ (ordinary i).domain ∧ ‖deriv (ordinary i).value w‖ ≤ B) :
    OrdinaryDerivativeTaylor ordinary room M := by
  let L := max 1 M
  let R := max 1 ρ⁻¹
  let K := (L.factorial : ℝ) * B * R ^ L
  have Rpos : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  refine ⟨K, mul_nonneg (mul_nonneg (by positivity) nonnegative) (pow_nonneg Rpos _), ?_⟩
  intro i sign band j u v here
  let O := ordinary i
  let f := fun z : ℂ => O.value z j
  let g := fun x : ℝ => (O.real_reference x j : ℂ)
  let segment := fun t : ℝ => (u : ℂ) + (t : ℂ) * (Complex.I * v)
  have domain (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : closedBall (segment t) ρ ⊆ O.domain :=
    fun w hw => (disks i sign band u v here t ht w hw).1
  have onAxis : (u : ℂ) ∈ O.domain := by
    have center := domain 0 (left_mem_Icc.mpr zero_le_one) (mem_closedBall_self radius.le)
    simpa [segment] using center
  have column (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : segment t ∈ O.domain :=
    domain t ht (mem_closedBall_self radius.le)
  have analytic : AnalyticOnNhd ℂ f O.domain :=
    fun z hz => ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).analyticAt _).comp
      (O.holomorphic z hz)
  have analyticDeriv : AnalyticOnNhd ℂ (deriv f) O.domain := by
    simpa only [Function.iterate_one] using analytic.iterated_deriv 1
  have agreement : g =ᶠ[𝓝 u] fun x : ℝ => f (x : ℂ) := by
    filter_upwards [(O.domain_open.preimage Complex.continuous_ofReal).mem_nhds onAxis] with x hx
    exact (congrFun (O.real_agreement x hx) j).symm
  have center (p : ℕ) : realJet p g u = iteratedDeriv p f (u : ℂ) := by
    have germ : realJet p g u = realJet p (fun x : ℝ => f (x : ℂ)) u := by
      simpa only [realJet, iteratedDeriv_eq_iterate] using agreement.iteratedDeriv_eq p
    exact germ.trans (Hilbert16.ImplicitRoots.realJet_restrict O.domain_open analytic p onAxis)
  have jets (p : ℕ) (positive : 0 < p) (order : p ≤ L + 1) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) : ‖iteratedDeriv p f (segment t)‖ ≤ K := by
    have derivative (w : ℂ) (hw : w ∈ closedBall (segment t) ρ) : ‖deriv f w‖ ≤ B := by
      obtain ⟨hwO, bound⟩ := disks i sign band u v here t ht w hw
      have coord : deriv f w = deriv O.value w j :=
        ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt w
          (O.holomorphic w hwO).differentiableAt.hasDerivAt).deriv
      rw [coord]
      exact (norm_le_pi_norm _ j).trans bound
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    have low : p ≤ L := by omega
    rw [iteratedDeriv_succ']
    refine (Hilbert16.ImplicitRoots.norm_iteratedDeriv_le_of_closedBall O.domain_open
      analyticDeriv radius (domain t ht) derivative p).trans ?_
    have fact : (p.factorial : ℝ) ≤ L.factorial := by exact_mod_cast Nat.factorial_le low
    have power : (ρ⁻¹ : ℝ) ^ p ≤ R ^ L :=
      (pow_le_pow_left₀ (inv_nonneg.mpr radius.le) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) low)
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_right fact nonnegative) power
      (pow_nonneg (inv_nonneg.mpr radius.le) _) (by positivity)
  refine ⟨fun p positive order => ?_, fun q p order positive pq => ?_⟩
  · change ‖realJet p g u‖ ≤ K
    rw [center]
    simpa [segment] using jets p positive (order.trans (Nat.le_succ _)) 0
      (left_mem_Icc.mpr zero_le_one)
  · exact norm_ordinary_differentiatedTaylor_le O.domain_open analytic u v column q p pq center
      (fun t ht => jets (q + 1) (Nat.succ_pos q) (Nat.succ_le_succ order) t ht)

#print axioms OrdinaryDerivativeTaylor.of_derivativeDisks

/-- A forward strip supplies fixed-radius disks whenever the angular rooms
leave a common margin at the left edge and both horizontal edges. -/
theorem OrdinaryDerivativeTaylor.of_forwardStrip {m n N : ℕ} {ι : Type} {b : Space n}
    (ordinary : ι → OrdinaryTest n b N) (room : ι → Bool → Fin m → Set ℂ)
    (M : ℕ) (start : ι → ℝ) (width : ℝ) {gap B : ℝ} (positive : 0 < gap) (nonnegative : 0 ≤ B)
    (strip : ∀ i z, start i < z.re → |z.im| < width →
      z ∈ (ordinary i).domain ∧ ‖deriv (ordinary i).value z‖ ≤ B)
    (margin : ∀ i sign band z, z ∈ room i sign band →
      start i + gap ≤ z.re ∧ |z.im| + gap ≤ width) :
    OrdinaryDerivativeTaylor ordinary room M := by
  refine OrdinaryDerivativeTaylor.of_derivativeDisks ordinary room M (half_pos positive) nonnegative ?_
  intro i sign band u v here t ht w hw
  let z := (u : ℂ) + (t : ℂ) * (Complex.I * v)
  obtain ⟨after, short⟩ := margin i sign band _ here
  have real : start i + gap ≤ u := by simpa using after
  have imag : |v| + gap ≤ width := by simpa using short
  have realZ : z.re = u := by simp [z]
  have imagZ : z.im = t * v := by simp [z]
  have height : |z.im| ≤ |v| := by
    rw [imagZ, abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have close : ‖w - z‖ ≤ gap / 2 := by
    simpa [mem_closedBall, dist_eq_norm, z] using hw
  have realDiff := (Complex.abs_re_le_norm (w - z)).trans close
  have imagDiff := (Complex.abs_im_le_norm (w - z)).trans close
  rw [Complex.sub_re, realZ] at realDiff
  rw [Complex.sub_im] at imagDiff
  refine strip i w (by linarith [(abs_le.mp realDiff).1]) ?_
  calc
    |w.im| = |(w.im - z.im) + z.im| := by rw [sub_add_cancel]
    _ ≤ |w.im - z.im| + |z.im| := abs_add_le _ _
    _ < width := by linarith

#print axioms OrdinaryDerivativeTaylor.of_forwardStrip

/-- Bound a singleton's differentiated comparisons after moving its room
strictly past the strip start and inside half the usable width. -/
theorem PacketTest.ordinaryDerivativeTaylor_of_derivativeHalfStrip {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {W : PacketRequest m n k b}
    (test : PacketTest F n b W) (start width floor : ℝ) {B : ℝ}
    (width_positive : 0 < width) (nonnegative : 0 ≤ B)
    (later : max start test.ordinary.start < floor)
    (derivative : ∀ z, start < z.re → |z.im| < width → ‖deriv test.ordinary.value z‖ ≤ B)
    (fit : ∀ sign j z, z ∈ (test.geometry.room sign j).domain →
      floor ≤ z.re ∧ |z.im| ≤ min width test.ordinary.halfWidth / 2) :
    OrdinaryDerivativeTaylor (fun _ : Unit => test.ordinary)
      (fun _ sign j => (test.geometry.room sign j).domain) W.taylorOrder := by
  let left := max start test.ordinary.start
  let fullWidth := min width test.ordinary.halfWidth
  let gap := min ((floor - left) / 2) (fullWidth / 2)
  have gap_positive : 0 < gap :=
    lt_min (half_pos (sub_pos.mpr later)) (half_pos (lt_min width_positive test.ordinary.halfWidth_positive))
  refine OrdinaryDerivativeTaylor.of_forwardStrip (fun _ : Unit => test.ordinary) _ W.taylorOrder
    (fun _ => left) fullWidth gap_positive nonnegative ?_ ?_
  · intro _ z front thin
    exact ⟨test.ordinary.forward_domain z ((le_max_right _ _).trans_lt front)
      (thin.trans_le (min_le_right _ _)), derivative z ((le_max_left _ _).trans_lt front)
        (thin.trans_le (min_le_left _ _))⟩
  · intro _ sign j z inside
    obtain ⟨front, thin⟩ := fit sign j z inside
    have horizontally : gap ≤ (floor - left) / 2 := min_le_left _ _
    have vertically : gap ≤ fullWidth / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩

#print axioms PacketTest.ordinaryDerivativeTaylor_of_derivativeHalfStrip

end Hilbert16.Blueprint
