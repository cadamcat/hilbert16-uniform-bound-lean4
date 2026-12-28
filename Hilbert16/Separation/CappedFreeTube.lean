import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.CappedFreeIdentity
import Hilbert16.Separation.CappedGap
import Hilbert16.Separation.CappedGapTaylor
import Hilbert16.Separation.DependentTube
import Hilbert16.Separation.DomainArea
import Hilbert16.Separation.FreeGapPaths
import Hilbert16.Separation.FreeScaleTaylor
import Hilbert16.Separation.ProxyIdentities
import Hilbert16.Separation.RawScaleTaylor
import Hilbert16.Separation.TubeGeometry
import Hilbert16.Separation.UncappedFreeTube
/-!
The original retained free-child exponential controls the capped preceding
free logarithm on wider tubes. The cap's weighted rate is paid by the actual
preceding rate. A common vanishing modulus accounts only for the original
angular comparison and the final absolute proxy correction.
Source: §2, lines 307–320 and 426–447; §3, lines 959–977.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

/-- Dividing an original scale Taylor error by its positive real reference
preserves the quadratic coefficient and removes the scale amplitude. -/
theorem norm_relative_scale_linear_remainder_le {w : ℂ} {s K v L : ℝ}
    (hs : 0 < s)
    (h : ‖w - (s : ℂ) - Complex.I * (v : ℂ) * ((s * L : ℝ) : ℂ)‖ ≤
      K * v ^ 2 * s * L ^ 2) :
    ‖w / (s : ℂ) - 1 - Complex.I * (v : ℂ) * (L : ℂ)‖ ≤ K * v ^ 2 * L ^ 2 := by
  have hsComplex : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have heq : w / (s : ℂ) - 1 - Complex.I * (v : ℂ) * (L : ℂ) =
      (w - (s : ℂ) - Complex.I * (v : ℂ) * ((s * L : ℝ) : ℂ)) / (s : ℂ) := by
    push_cast
    field_simp [hsComplex]
  rw [heq, norm_div, Complex.norm_of_nonneg hs.le]
  apply (div_le_iff₀ hs).mpr
  convert h using 1
  ring

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The capped free tube adds only the common original angular error and
the absolute proxy correction after its explicit inverse-slope cost. -/
noncomputable def cappedFreeTubeError (B : CoupledProxyFamily G) (W : ℝ) : VanishingModulus where
  value u := B.error.value u + (1 + 2 * |W|) * A.geometry_error.value u
  nonnegative u := by
    have hproxy := B.error.nonnegative u
    have hgeometry := A.geometry_error.nonnegative u
    positivity
  tends_zero := by
    simpa only [mul_zero, add_zero] using
      B.error.tends_zero.add (A.geometry_error.tends_zero.const_mul (1 + 2 * |W|))

/-- The actual capped adjacent-free recursion has an explicit inverse-slope
quadratic error and one common vanishing remainder on the full wider tube.
All child Taylor and rate budgets follow from the actual data; the original
left real margin and the exact free recursion remain explicit. -/
theorem exists_capped_preceding_free_tube_bound (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W : ℝ} (hW : 0 ≤ W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧
      64 * W * (2048 * Real.exp 2 + 1) ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (t next child : Fin k) (x₀ η : ℝ),
        F.freeNode t = previousLevel p hp → F.freeNode next = p → p ≤ F.freeNode child →
        0 < x₀ → 0 < η →
        (∀ w ∈ (A.test i).path.domain,
          (A.test i).path.freeLog w t = (A.test i).path.freeLog w next +
            cappedGap ((x₀ : ℂ) * Complex.exp (w - ((A.test i).path.anchor : ℂ)))
              ((η : ℂ) * Complex.exp ((A.test i).path.freeLog w child))) →
        ∀ z : ℂ, z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        ‖B.logarithm i (previousLevel p hp) z -
          ((A.test i).path.referenceLog (previousLevel p hp) z.re : ℂ) -
          Complex.I * (z.im : ℂ) * ((A.test i).path.rate (previousLevel p hp) z.re : ℂ)‖ ≤
          4 * (2048 * Real.exp 2 + 32) * W ^ 2 /
            (1 + precedingSlope (A.test i).path p hp z.re) + (cappedFreeTubeError B W).value z.re := by
  obtain ⟨far, hbase, htaylor⟩ := exists_free_exp_quadratic_taylor_threshold Q base
  let K : ℝ := 2048 * Real.exp 2
  let M : ℝ := max 1 (64 * W * (K + 1))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMwide : 64 * W * (K + 1) ≤ M := le_max_right _ _
  have hK : 1 ≤ K := by
    have h := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [K]
    nlinarith only [h]
  refine ⟨far, M, zero_lt_one.trans_le hM1, hMwide, hbase, ?_⟩
  intro i hp t next child x₀ η ht hnext hchild hx₀ hη hrule z hz hready hmargin hslope hheight
  let P := (A.test i).path
  let L := P.rate (F.freeNode child) z.re
  let x := exponentialGap x₀ P.anchor z.re
  let y := η * P.scale (F.freeNode child) z.re
  let g : ℝ := cappedGap x y
  let θ := x / (x + y)
  let D : ℝ := g * (1 - θ) + g * θ * L
  let a := Complex.exp (Complex.I * (z.im : ℂ)) - 1
  let b := Complex.exp (P.freeLog z child) / ((P.scale (F.freeNode child) z.re : ℝ) : ℂ) - 1
  let c : ℂ := cappedGap ((x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)))
    ((η : ℂ) * Complex.exp (P.freeLog z child))
  have hstart : (A.test i).geometry.commonStart < z.re := by
    obtain ⟨sign, hsign⟩ := hz
    obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
    simpa only [(A.test i).geometry.common_start] using hband.1
  have hpath : P.start < z.re := (A.test i).geometry.path_start.trans_lt hstart
  have hprevious := rate_pos_of_proxy_mem B (previousLevel p hp) hz
  have hcurrent := rate_pos_of_proxy_mem B p hz
  have hLpositive : 0 < L := rate_pos_of_proxy_mem B (F.freeNode child) hz
  have hLcurrent : L ≤ P.rate p z.re := by
    rcases eq_or_lt_of_le hchild with heq | hlt
    · simpa only [L, ← heq] using (le_refl (P.rate p z.re))
    · exact ((A.test i).geometry.real_rate_order true p p (F.freeNode child) z.re
        (by rwa [(A.test i).geometry.common_start]) hlt).le
  have hLlower : Real.exp z.re ≤ L :=
    path_rate_ge_exp_of_common_start (A.test i).geometry (F.freeNode child) hstart
  have hLone : 1 ≤ L := (Real.one_le_exp (proxy_domain_exponential_width B hz).1.le).trans hLlower
  have hangle := tube_current_angle_le hprevious hcurrent hheight
  have hchildAngle := (mul_le_mul_of_nonneg_left hLcurrent (abs_nonneg z.im)).trans hangle
  have hden : 0 < 1 + precedingSlope P p hp z.re := by linarith only [hM1, hslope]
  have hsize : |z.im| * L ≤ 1 / (32 * (K + 1)) := by
    apply hchildAngle.trans
    apply (div_le_div_iff₀ hden (by positivity : 0 < 32 * (K + 1))).mpr
    nlinarith only [hMwide, hslope]
  have hscalarSmall : |z.im| * L ≤ 1 / (4 * (K + 1)) := hsize.trans
    (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hK]))
  have hownSmall : |z.im| * L ≤ 1 / 32 := hsize.trans
    (one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hK]))
  have hvL : |z.im| ≤ |z.im| * L := by
    nlinarith only [mul_nonneg (abs_nonneg z.im) (sub_nonneg.mpr hLone)]
  have hunit : |z.im| ≤ 1 := by linarith only [hvL, hownSmall]
  have hownTube : |z.im| ≤ 1 / (32 * L) := by
    apply (le_div_iff₀ (by positivity : 0 < 32 * L)).mpr
    nlinarith only [hownSmall]
  have hradius : 1 / (32 * L) ≤ Real.exp (-z.re) / 32 := by
    calc
      _ = (1 / L) / 32 := by field_simp
      _ ≤ (1 / Real.exp z.re) / 32 := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hLlower) (by norm_num)
      _ = _ := by rw [one_div, Real.exp_neg]
  have hownMargin : (A.test i).geometry.commonStart + 1 / (32 * L) < z.re :=
    (add_le_add le_rfl hradius).trans_lt hmargin
  have ha : ‖a - Complex.I * (z.im : ℂ)‖ ≤ z.im ^ 2 := by
    have hnorm : ‖Complex.I * (z.im : ℂ)‖ = |z.im| := by simp
    simpa only [a, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, sq_abs]
      using Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * (z.im : ℂ)) (hnorm ▸ hunit)
  have hraw := htaylor i child z hstart hready hownMargin hownTube
  have hb : ‖b - Complex.I * (z.im : ℂ) * (L : ℂ)‖ ≤ K * z.im ^ 2 * L ^ 2 :=
    norm_relative_scale_linear_remainder_le (Real.exp_pos _) hraw
  have hx : 0 < x := exponentialGap_pos hx₀ P.anchor z.re
  have hy : 0 < y := mul_pos hη (Real.exp_pos _)
  have hscalar := norm_cappedGap_linear_remainder_le hx hy hK hLone hscalarSmall ha hb
  change ‖cappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) - (g : ℂ) -
    Complex.I * (z.im : ℂ) * (D : ℂ)‖ ≤ (K + 32) * z.im ^ 2 * D * L at hscalar
  have hcapNorm : ‖c - (g : ℂ) - Complex.I * (z.im : ℂ) * (D : ℂ)‖ ≤
      (K + 32) * z.im ^ 2 * D * L := by
    dsimp only [c]
    rw [capped_free_inputs_relative P child x₀ η z]
    exact hscalar
  have hident := capped_free_reference_and_rate P t next child hx₀ hη hrule hpath
  rw [ht, hnext] at hident
  have href : P.referenceLog (previousLevel p hp) z.re = P.referenceLog p z.re + g := hident.1
  have hrate : P.rate (previousLevel p hp) z.re = P.rate p z.re + D := by
    change P.rate (previousLevel p hp) z.re = P.rate p z.re +
      (g * (1 - θ) + g * θ * L)
    simpa only [add_assoc] using hident.2
  have hDprevious : D ≤ P.rate (previousLevel p hp) z.re := by
    linarith only [hrate, hcurrent]
  have hpaid := mul_le_mul_of_nonneg_left
    (mul_le_mul hDprevious hLcurrent hLpositive.le hprevious.le)
    (show 0 ≤ (K + 32) * z.im ^ 2 by positivity)
  have hcapLe : ‖c - (g : ℂ) - Complex.I * (z.im : ℂ) * (D : ℂ)‖ ≤
      (K + 32) * z.im ^ 2 * P.rate (previousLevel p hp) z.re * P.rate p z.re := by
    nlinarith only [hcapNorm, hpaid]
  have hquad := tube_quadratic_error_le (K := K + 32) (by positivity) hprevious hcurrent hheight
  change 6 * (K + 32) * z.im ^ 2 * P.rate (previousLevel p hp) z.re * P.rate p z.re ≤
    24 * (K + 32) * W ^ 2 / (1 + precedingSlope P p hp z.re) at hquad
  have hfactor : 24 * (K + 32) * W ^ 2 / (1 + precedingSlope P p hp z.re) =
      6 * (4 * (K + 32) * W ^ 2 / (1 + precedingSlope P p hp z.re)) := by ring
  rw [hfactor] at hquad
  have hcapBound : ‖c - (g : ℂ) - Complex.I * (z.im : ℂ) * (D : ℂ)‖ ≤
      4 * (K + 32) * W ^ 2 / (1 + precedingSlope P p hp z.re) := by
    nlinarith only [hcapLe, hquad]
  have hproxy := norm_proxy_free_logarithm_sub_freePath B t (Or.inr (by
    rw [ht]; dsimp only [previousLevel]; omega)) hz
  rw [ht] at hproxy
  have hretained := norm_retained_free_linear_remainder B next (by rw [hnext]) hz
  rw [hnext] at hretained
  have hangleWide : |z.im| * P.rate p z.re ≤ 2 * W := by
    have htotal := (le_div_iff₀ hprevious).mp hheight
    have hpreviousLt : previousLevel p hp < p := by
      change p.val - 1 < p.val
      omega
    have horder : P.rate p z.re ≤ P.rate (previousLevel p hp) z.re := by
      exact ((A.test i).geometry.real_rate_order true p (previousLevel p hp) p z.re
        (by rwa [(A.test i).geometry.common_start]) hpreviousLt).le
    exact (mul_le_mul_of_nonneg_left horder (abs_nonneg z.im)).trans htotal
  have hgeometry := mul_le_mul (A.geometry_error_bound i z.re ((A.test i).geometry_backstep.ge.trans hstart.le)) (add_le_add le_rfl hangleWide)
    (by positivity : 0 ≤ 1 + |z.im| * P.rate p z.re) (A.geometry_error.nonnegative z.re)
  have hrecursive : P.freeLog z t = P.freeLog z next + c :=
    hrule z (proxy_domain_subset_path B i hz)
  let q0 := B.logarithm i (previousLevel p hp) z - P.freeLog z t
  let q1 := P.freeLog z next - (P.referenceLog p z.re : ℂ) -
    Complex.I * (z.im : ℂ) * (P.rate p z.re : ℂ)
  let q2 := c - (g : ℂ) - Complex.I * (z.im : ℂ) * (D : ℂ)
  have heq : B.logarithm i (previousLevel p hp) z - (P.referenceLog (previousLevel p hp) z.re : ℂ) -
      Complex.I * (z.im : ℂ) * (P.rate (previousLevel p hp) z.re : ℂ) = q0 + q1 + q2 := by
    dsimp only [q0, q1, q2]
    rw [hrecursive, href, hrate]
    push_cast
    ring
  have hnorm : ‖B.logarithm i (previousLevel p hp) z - (P.referenceLog (previousLevel p hp) z.re : ℂ) -
      Complex.I * (z.im : ℂ) * (P.rate (previousLevel p hp) z.re : ℂ)‖ ≤ ‖q0‖ + ‖q1‖ + ‖q2‖ := by
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  change ‖q0‖ ≤ B.error.value z.re at hproxy
  change ‖q1‖ ≤ (A.test i).geometry.error.value z.re * (1 + |z.im| * P.rate p z.re) at hretained
  change ‖q2‖ ≤ 4 * (K + 32) * W ^ 2 / (1 + precedingSlope P p hp z.re) at hcapBound
  change ‖_‖ ≤ 4 * (K + 32) * W ^ 2 / (1 + precedingSlope P p hp z.re) +
    (B.error.value z.re + (1 + 2 * |W|) * A.geometry_error.value z.re)
  rw [abs_of_nonneg hW]
  nlinarith only [hnorm, hproxy, hretained, hcapBound, hgeometry]

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_relative_scale_linear_remainder_le
#print axioms Hilbert16.Separation.cappedFreeTubeError
#print axioms Hilbert16.Separation.exists_capped_preceding_free_tube_bound
