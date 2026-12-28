import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.DerivativeBudget
import Hilbert16.Separation.ProxyIdentities
import Hilbert16.Separation.RawScaleTaylor
import Hilbert16.Separation.RealAnchors
import Hilbert16.Separation.RemainderOscillation
/-!
The selected interpolation transfers raw quadratic Taylor estimates to
actual retained proxies, including all collar endpoints. The first and
second derivative budgets then bound dependent logarithmic coordinates
without amplifying absolute proxy errors by reference scales.
Source: §3, lines 959–1001.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every actual retained raw rate inherits a common comparison bound
from its original bands at the same point, including collar endpoints. -/
theorem norm_rawRate_sub_le_of_band_bounds (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} {z t : ℂ} {M : ℝ} (hpr : p ≤ r) (hz : z ∈ B.domain i)
    (hband : ∀ (sign : Bool) (j : Fin m), j ≤ p →
      z ∈ ((A.test i).geometry.room sign j).domain →
      ‖((A.test i).geometry.determination sign j).scale r z - t‖ ≤ M) :
    ‖B.rawRate i r z - t‖ ≤ M := by
  obtain ⟨sign, hsign⟩ := hz
  have hold := (B.narrowing i).coupled_subset sign hsign
  rw [B.rate_on i sign r hpr hsign]
  rcases (G.packet i sign).cover z hold with ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [((G.packet i sign).closed_rate_local j hjp r z hpr hpiece hold).eq_of_nhds]
    exact hband sign j hjp hpiece.1
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    have hnext := (collar_inward_next (A.test i).geometry hjnext hcollar).1
    have hnextp : (⟨j.val + 1, hjnext⟩ : Fin m) ≤ p := Nat.succ_le_of_lt hj
    obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hj).real_range z hcollar
    rw [(G.packet i sign).rate_interpolation j hj r z hpr hcollar hold, ← heq]
    exact norm_affine_interpolation_sub_le hθ (hband sign j hj.le hcollar.1)
      (hband sign ⟨j.val + 1, hjnext⟩ hnextp hnext)

/-- The actual proxy adds its absolute correction only after the
original raw interpolation has preserved the comparison bound. -/
theorem norm_proxy_scale_sub_le_of_band_bounds (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} {z t : ℂ} {M : ℝ} (hpr : p ≤ r) (hz : z ∈ B.domain i)
    (hband : ∀ (sign : Bool) (j : Fin m), j ≤ p →
      z ∈ ((A.test i).geometry.room sign j).domain →
      ‖((A.test i).geometry.determination sign j).scale r z - t‖ ≤ M) :
    ‖B.scale i r z - t‖ ≤ M + B.error.value z.re := by
  have hraw := norm_rawRate_sub_le_of_band_bounds B hpr hz hband
  have h := (norm_sub_le_norm_sub_add_norm_sub (B.scale i r z) (B.rawRate i r z) t).trans
    (add_le_add (B.scale_approximation i r z hpr hz) hraw)
  exact h.trans_eq (add_comm _ _)

/-- One common threshold gives the actual retained proxy Taylor bound
with the same individual squared rates and weighted vanishing error as
the raw scales, plus only the absolute proxy correction. -/
theorem exists_proxy_scale_quadratic_taylor_threshold (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r : Fin m) (z : ℂ), p ≤ r → z ∈ B.domain i →
        far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) →
        ‖B.scale i r z - ((A.test i).path.scale r z.re : ℂ) -
          Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale r z.re * (A.test i).path.rate r z.re : ℝ) : ℂ)‖ ≤
          ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * z.im ^ 2 *
            (A.test i).path.scale r z.re * (A.test i).path.rate r z.re ^ 2 +
          (rawScaleTaylorError A).value z.re * |z.im| * (A.test i).path.scale r z.re *
            (A.test i).path.rate r z.re + B.error.value z.re := by
  obtain ⟨far, hbase, hraw⟩ := exists_band_scale_quadratic_taylor_threshold Q base
  refine ⟨far, hbase, ?_⟩
  intro i r z hr hz hready hmargin hheight
  have h := norm_proxy_scale_sub_le_of_band_bounds B hr hz
    (t := ((A.test i).path.scale r z.re : ℂ) + Complex.I * (z.im : ℂ) *
      (((A.test i).path.scale r z.re * (A.test i).path.rate r z.re : ℝ) : ℂ))
    (fun sign j hj hband => by
      simpa only [sub_add_eq_sub_sub] using hraw i sign j r z hj hr hband hready hmargin hheight)
  simpa only [sub_add_eq_sub_sub] using h

/-- The actual dependent proxy linearization pays weighted child Taylor
errors by the two absolute derivative budgets. The absolute correction
is multiplied only by the fixed finite coefficient mass. -/
theorem norm_proxy_dependent_weighted_linearization_le (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} (hindex : p.val ≤ r.val + 1) (hr : r ∉ Set.range F.freeNode)
    {z : ℂ} (hz : z ∈ B.domain i) (hu : (A.test i).geometry.commonStart < z.re)
    {K ε η : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hfirst : (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
      (A.test i).path.rate l z.re) ≤ 6 * (A.test i).path.rate r z.re)
    (hsecond : (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
      (A.test i).path.rate l z.re ^ 2) ≤
        6 * (A.test i).path.rate r z.re * (A.test i).path.rate p z.re)
    (hscale : ∀ l, r < l →
      ‖B.scale i l z - ((A.test i).path.scale l z.re : ℂ) - Complex.I * (z.im : ℂ) *
        (((A.test i).path.scale l z.re * (A.test i).path.rate l z.re : ℝ) : ℂ)‖ ≤
        K * z.im ^ 2 * (A.test i).path.scale l z.re * (A.test i).path.rate l z.re ^ 2 +
          ε * |z.im| * (A.test i).path.scale l z.re * (A.test i).path.rate l z.re + η) :
    ‖B.logarithm i r z - ((A.test i).path.referenceLog r z.re : ℂ) -
      Complex.I * (z.im : ℂ) * ((A.test i).path.rate r z.re : ℂ)‖ ≤
      6 * K * z.im ^ 2 * (A.test i).path.rate r z.re * (A.test i).path.rate p z.re +
        6 * ε * |z.im| * (A.test i).path.rate r z.re +
        η * (∑ l, |F.coefficient r l|) + |z.im| * A.commonBound +
        (remainderBackgroundError B).value z.re := by
  classical
  let a : Fin m → ℂ := fun l => (F.coefficient r l : ℂ)
  let e : Fin m → ℂ := fun l => B.scale i l z - ((A.test i).path.scale l z.re : ℂ) -
    Complex.I * (z.im : ℂ) *
      (((A.test i).path.scale l z.re * (A.test i).path.rate l z.re : ℝ) : ℂ)
  have hterms (l : Fin m) : ‖a l * e l‖ ≤
      K * z.im ^ 2 * (|F.coefficient r l| * (A.test i).path.scale l z.re *
        (A.test i).path.rate l z.re ^ 2) +
      ε * |z.im| * (|F.coefficient r l| * (A.test i).path.scale l z.re *
        (A.test i).path.rate l z.re) + η * |F.coefficient r l| := by
    by_cases hl : l ≤ r
    · simp only [a, F.triangular r l hl, Complex.ofReal_zero, zero_mul, norm_zero, abs_zero,
        mul_zero, add_zero, le_refl]
    · have h := mul_le_mul_of_nonneg_left (hscale l (lt_of_not_ge hl)) (abs_nonneg (F.coefficient r l))
      simpa only [norm_mul, a, Complex.norm_real, Real.norm_eq_abs, mul_add] using
        h.trans_eq (by ring)
  have hsum : ‖∑ l, a l * e l‖ ≤
      6 * K * z.im ^ 2 * (A.test i).path.rate r z.re * (A.test i).path.rate p z.re +
        6 * ε * |z.im| * (A.test i).path.rate r z.re + η * (∑ l, |F.coefficient r l|) := by
    calc
      _ ≤ ∑ l, ‖a l * e l‖ := norm_sum_le _ _
      _ ≤ ∑ l, (K * z.im ^ 2 * (|F.coefficient r l| * (A.test i).path.scale l z.re *
          (A.test i).path.rate l z.re ^ 2) +
          ε * |z.im| * (|F.coefficient r l| * (A.test i).path.scale l z.re *
            (A.test i).path.rate l z.re) + η * |F.coefficient r l|) :=
        Finset.sum_le_sum fun l _ => hterms l
      _ = K * z.im ^ 2 * (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
          (A.test i).path.rate l z.re ^ 2) +
          ε * |z.im| * (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
            (A.test i).path.rate l z.re) + η * (∑ l, |F.coefficient r l|) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left hsecond (mul_nonneg hK (sq_nonneg z.im))
        have h₂ := mul_le_mul_of_nonneg_left hfirst (mul_nonneg hε (abs_nonneg z.im))
        nlinarith only [h₁, h₂]
  let d : ℂ := B.logarithm i r z - ((A.test i).path.referenceLog r z.re : ℂ) -
    ∑ l, a l * (B.scale i l z - ((A.test i).path.scale l z.re : ℂ))
  have hd : ‖d‖ ≤ (remainderBackgroundError B).value z.re := by
    simpa only [d, a, sum_flag_coefficients_eq_later F r] using
      norm_proxy_dependent_displacement_sub_scale_changes_le B hindex hr hz
  let bg : ℝ := deriv (fun v => (A.test i).path.referenceBackground v r) z.re
  have hbg : ‖Complex.I * (z.im : ℂ) * (bg : ℂ)‖ ≤ |z.im| * A.commonBound := by
    simpa only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul] using
      mul_le_mul_of_nonneg_left (abs_deriv_referenceBackground_le i r hu) (abs_nonneg z.im)
  have hrate : ((A.test i).path.rate r z.re : ℂ) =
      (∑ l, a l * (((A.test i).path.scale l z.re * (A.test i).path.rate l z.re : ℝ) : ℂ)) +
        (bg : ℂ) := by
    rw [path_rate_dependent_identity (A.test i).path r hr
      ((A.test i).geometry.path_start.trans_lt hu)]
    simp only [a, bg, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, mul_assoc]
  have heq : B.logarithm i r z - ((A.test i).path.referenceLog r z.re : ℂ) -
      Complex.I * (z.im : ℂ) * ((A.test i).path.rate r z.re : ℂ) =
      d + ∑ l, a l * e l - Complex.I * (z.im : ℂ) * (bg : ℂ) := by
    rw [hrate, mul_add, Finset.mul_sum]
    simp only [d, e, mul_sub, Finset.sum_sub_distrib]
    have hcomm : (∑ l, (Complex.I * (z.im : ℂ)) *
        (a l * (((A.test i).path.scale l z.re * (A.test i).path.rate l z.re : ℝ) : ℂ))) =
        ∑ l, a l * (Complex.I * (z.im : ℂ) *
          (((A.test i).path.scale l z.re * (A.test i).path.rate l z.re : ℝ) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hcomm]
    ring
  rw [heq]
  have hnorm := (norm_sub_le (d + ∑ l, a l * e l) (Complex.I * (z.im : ℂ) * (bg : ℂ))).trans
    (add_le_add (norm_add_le d _) le_rfl)
  linarith only [hnorm, hd, hsum, hbg]

/-- The weighted dependent-coordinate bound holds on one permitted common
threshold for all actual retained or preceding dependent coordinates. -/
theorem exists_proxy_dependent_quadratic_taylor_threshold (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r : Fin m) (z : ℂ), p.val ≤ r.val + 1 → r ∉ Set.range F.freeNode →
        z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) →
        ‖B.logarithm i r z - ((A.test i).path.referenceLog r z.re : ℂ) -
          Complex.I * (z.im : ℂ) * ((A.test i).path.rate r z.re : ℂ)‖ ≤
          6 * ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * z.im ^ 2 *
            (A.test i).path.rate r z.re * (A.test i).path.rate p z.re +
          6 * (rawScaleTaylorError A).value z.re * |z.im| * (A.test i).path.rate r z.re +
          B.error.value z.re * (∑ l, |F.coefficient r l|) + |z.im| * A.commonBound +
          (remainderBackgroundError B).value z.re := by
  obtain ⟨scale, hbase, hscale⟩ := exists_proxy_scale_quadratic_taylor_threshold B Q base
  obtain ⟨far, hscaleReady, hbudget⟩ := exists_dependent_rate_power_budget_threshold scale
  refine ⟨far, fun i u h => hbase i u (hscaleReady i u h), ?_⟩
  intro i r z hindex hr hz hready hmargin hheight
  have hu : (A.test i).geometry.commonStart < z.re := by
    obtain ⟨sign, hsign⟩ := hz
    obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
    simpa only [(A.test i).geometry.common_start] using hband.1
  have hfirst := hbudget i r p 0 z.re hu hready hr hindex
  simp only [Nat.zero_add, pow_one, pow_zero, mul_one] at hfirst
  have hsecond := hbudget i r p 1 z.re hu hready hr hindex
  simp only [Nat.reduceAdd, pow_one] at hsecond
  have hK : 0 ≤ (8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2) := by positivity
  exact norm_proxy_dependent_weighted_linearization_le B hindex hr hz hu hK
    ((rawScaleTaylorError A).nonnegative z.re) hfirst hsecond (fun l hl =>
      hscale i l z (by change p.val ≤ l.val; change r.val < l.val at hl; omega)
        hz (hscaleReady i z.re hready) hmargin hheight)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_rawRate_sub_le_of_band_bounds
#print axioms Hilbert16.Separation.norm_proxy_scale_sub_le_of_band_bounds
#print axioms Hilbert16.Separation.exists_proxy_scale_quadratic_taylor_threshold
#print axioms Hilbert16.Separation.norm_proxy_dependent_weighted_linearization_le
#print axioms Hilbert16.Separation.exists_proxy_dependent_quadratic_taylor_threshold
