import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.DefectPropagation
import Hilbert16.Separation.DomainArea
import Hilbert16.Separation.ProxyPhaseStrip
import Hilbert16.Separation.SideWidth
/-!
Actual corrected logarithms retain their free and triangular identities,
up to the common absolute correction and finite background Taylor errors.
The estimates hold through all selected joins and collar endpoints.
Source: §3, lines 321–433 and 959–1001.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- Real triangular coefficients vanish outside the strict later suffix. -/
theorem sum_flag_coefficients_eq_later {m k : ℕ} (F : FlagSignature m k)
    (r : Fin m) (x : Fin m → ℂ) :
    (∑ l, (F.coefficient r l : ℂ) * x l) =
      ∑ l ∈ Finset.univ.filter (r < ·), (F.coefficient r l : ℂ) * x l := by
  classical
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro l _ hnot
  have hle : l ≤ r := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hnot
  simp only [F.triangular r l hle, Complex.ofReal_zero, zero_mul]

/-- A real convex interpolation preserves one absolute error bound. -/
theorem norm_affine_interpolation_sub_le {a b t : ℂ} {θ M : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (ha : ‖a - t‖ ≤ M) (hb : ‖b - t‖ ≤ M) :
    ‖(1 - (θ : ℂ)) * a + (θ : ℂ) * b - t‖ ≤ M := by
  have heq : (1 - (θ : ℂ)) * a + (θ : ℂ) * b - t =
      (1 - (θ : ℂ)) * (a - t) + (θ : ℂ) * (b - t) := by ring
  have hleft : ‖1 - (θ : ℂ)‖ = 1 - θ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
  rw [heq]
  calc
    _ ≤ ‖(1 - (θ : ℂ)) * (a - t)‖ + ‖(θ : ℂ) * (b - t)‖ := norm_add_le _ _
    _ = (1 - θ) * ‖a - t‖ + θ * ‖b - t‖ := by
      rw [norm_mul, norm_mul, hleft, Complex.norm_of_nonneg hθ.1]
    _ ≤ (1 - θ) * M + θ * M := add_le_add
      (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left hb hθ.1)
    _ = M := by ring

/-- At a fixed real anchor the actual finite Taylor polynomial is continuous. -/
theorem continuous_realTaylor_vertical (N : ℕ) (reference : ℝ → ℂ) (u : ℝ) :
    Continuous (realTaylor N reference u) := by
  unfold realTaylor
  fun_prop

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every actual full proxy domain is contained in its original free path. -/
theorem proxy_domain_subset_path (B : CoupledProxyFamily G) (i : ι) :
    B.domain i ⊆ (A.test i).path.domain := by
  rintro z ⟨sign, hz⟩
  obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hz
  exact (A.test i).geometry.path_domain sign j hband

/-- The actual background has its common finite Taylor error on every
original band, with the same specified reference on all determinations. -/
theorem norm_band_background_sub_realTaylor (i : ι) (sign : Bool) (j r : Fin m)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
    ‖((A.test i).geometry.determination sign j).background z r -
      realTaylor R.taylorOrder (fun u => ((A.test i).path.referenceBackground u r : ℂ)) z.re z.im‖ ≤
      A.commonBound * |z.im| ^ (R.taylorOrder + 1) := by
  let control := A.backgroundControl i sign j r
  have hmem := A.background_domain i sign j r ⟨hz, (A.test i).cut_le_re_of_mem_room hz⟩
  have hpoint : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have h := control.comparison 0 (Nat.zero_le _) z.re z.im (by
    rwa [hpoint])
  have href : control.reference = fun u => ((A.test i).path.referenceBackground u r : ℂ) := by
    funext u
    exact A.background_reference i sign j r u
  simp only [realJet, Function.iterate_zero, id_eq, Nat.sub_zero] at h
  rw [href, hpoint, A.background_value i sign j r hz] at h
  exact h.trans (mul_le_mul_of_nonneg_right (A.background_bound i sign j r)
    (pow_nonneg (abs_nonneg _) _))

private theorem raw_log_free_on_named (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} (t : Fin k) {z : ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hnamed : (∃ j : Fin m, j ≤ p ∧ z ∈ coupledInterior (A.test i).geometry sign j p) ∨
      ∃ j : Fin m, j < p ∧ z ∈ ((A.test i).geometry.room sign j).collar) :
    B.rawLog i (F.freeNode t) z = (A.test i).path.freeLog z t := by
  have hband (j : Fin m) (hmem : z ∈ ((A.test i).geometry.room sign j).domain) :
      ((A.test i).geometry.determination sign j).logarithm (F.freeNode t) z =
        (A.test i).path.freeLog z t :=
    ((A.test i).geometry.determination sign j).free_identity z
      ((A.test i).geometry.domain_inside sign j hmem) t
  rcases hnamed with ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [B.raw_log_piece i sign j (F.freeNode t) z hjp hpiece hz]
    exact hband j hpiece.1
  · have hnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    have hnextBand := (collar_inward_next (A.test i).geometry hnext hcollar).1
    rw [B.raw_log_join i sign j hj (F.freeNode t) z hcollar hz,
      hband j hcollar.1, hband ⟨j.val + 1, hnext⟩ hnextBand]
    ring

/-- Each retained or preceding free coordinate keeps its original free
path with only the supplied absolute proxy error, through all endpoints. -/
theorem norm_proxy_free_logarithm_sub_freePath (B : CoupledProxyFamily G)
    {i : ι} (t : Fin k) (hindex : p ≤ F.freeNode t ∨ (F.freeNode t).val + 1 = p.val)
    {z : ℂ} (hz : z ∈ B.domain i) :
    ‖B.logarithm i (F.freeNode t) z - (A.test i).path.freeLog z t‖ ≤ B.error.value z.re := by
  have hfree : ContinuousOn (fun w => (A.test i).path.freeLog w t) (B.domain i) :=
    ((continuous_apply t).comp_continuousOn ((A.test i).path.freeLog_analytic.continuousOn)).mono
      (proxy_domain_subset_path B i)
  have hlog := ((B.logarithm_holomorphic i (F.freeNode t) hindex).continuousOn.mono subset_closure)
  have hf : ContinuousOn (fun w => -‖B.logarithm i (F.freeNode t) w -
      (A.test i).path.freeLog w t‖) (B.domain i) := (hlog.sub hfree).norm.neg
  have hbound : -B.error.value z.re ≤ -‖B.logarithm i (F.freeNode t) z -
      (A.test i).path.freeLog z t‖ := by
    apply le_of_named_proxy_pieces B hf hz
    intro w sign hw hreal hnamed
    have h := B.logarithm_approximation i (F.freeNode t) w hindex ⟨sign, hw⟩
    rw [raw_log_free_on_named B t hw hnamed, hreal] at h
    exact neg_le_neg h
  exact neg_le_neg_iff.mp hbound

private theorem raw_dependent_residual_on_named (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} {r : Fin m} {z : ℂ}
    (hindex : p.val ≤ r.val + 1) (hr : r ∉ Set.range F.freeNode)
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hnamed : (∃ j : Fin m, j ≤ p ∧ z ∈ coupledInterior (A.test i).geometry sign j p) ∨
      ∃ j : Fin m, j < p ∧ z ∈ ((A.test i).geometry.room sign j).collar) :
    ‖B.rawLog i r z -
      (∑ l ∈ Finset.univ.filter (r < ·), (F.coefficient r l : ℂ) * B.rawRate i l z) -
      realTaylor R.taylorOrder (fun u => ((A.test i).path.referenceBackground u r : ℂ)) z.re z.im‖ ≤
      A.commonBound * |z.im| ^ (R.taylorOrder + 1) := by
  let S := Finset.univ.filter (r < ·)
  let T := realTaylor R.taylorOrder (fun u => ((A.test i).path.referenceBackground u r : ℂ)) z.re z.im
  have hretained (l : Fin m) (hl : l ∈ S) : p ≤ l := by
    have hrl := (Finset.mem_filter.mp hl).2
    change r.val < l.val at hrl
    change p.val ≤ l.val
    omega
  have hband (j : Fin m) (hmem : z ∈ ((A.test i).geometry.room sign j).domain) :
      ((A.test i).geometry.determination sign j).logarithm r z =
        (∑ l ∈ S, (F.coefficient r l : ℂ) *
          ((A.test i).geometry.determination sign j).scale l z) +
            ((A.test i).geometry.determination sign j).background z r := by
    rw [((A.test i).geometry.determination sign j).dependency_identity z
      ((A.test i).geometry.domain_inside sign j hmem) r hr,
      sum_flag_coefficients_eq_later F r]
    rfl
  have hold := (B.narrowing i).coupled_subset sign hz
  rcases hnamed with ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · have hrates : (∑ l ∈ S, (F.coefficient r l : ℂ) * B.rawRate i l z) =
        ∑ l ∈ S, (F.coefficient r l : ℂ) *
          ((A.test i).geometry.determination sign j).scale l z := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [B.rate_on i sign l (hretained l hl) hz,
        (G.packet i sign).rate_piece j hjp l z (hretained l hl) hpiece hold]
    change ‖B.rawLog i r z - (∑ l ∈ S, (F.coefficient r l : ℂ) * B.rawRate i l z) - T‖ ≤ _
    rw [B.raw_log_piece i sign j r z hjp hpiece hz, hrates, hband j hpiece.1, add_sub_cancel_left]
    exact norm_band_background_sub_realTaylor i sign j r hpiece.1
  · have hnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    have hnextBand := (collar_inward_next (A.test i).geometry hnext hcollar).1
    have hrates : (∑ l ∈ S, (F.coefficient r l : ℂ) * B.rawRate i l z) =
        (1 - ((G.packet i sign).joinRule j hj).value z) *
          (∑ l ∈ S, (F.coefficient r l : ℂ) * ((A.test i).geometry.determination sign j).scale l z) +
        ((G.packet i sign).joinRule j hj).value z *
          (∑ l ∈ S, (F.coefficient r l : ℂ) *
            ((A.test i).geometry.determination sign ⟨j.val + 1, hnext⟩).scale l z) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      rw [B.rate_on i sign l (hretained l hl) hz,
        (G.packet i sign).rate_interpolation j hj l z (hretained l hl) hcollar hold]
      ring
    rw [B.raw_log_join i sign j hj r z hcollar hz]
    change ‖_ - (∑ l ∈ S, (F.coefficient r l : ℂ) * B.rawRate i l z) - T‖ ≤ _
    rw [hrates, hband j hcollar.1, hband ⟨j.val + 1, hnext⟩ hnextBand]
    obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hj).real_range z hcollar
    rw [← heq]
    have hequal :
        (1 - (θ : ℂ)) * ((∑ l ∈ S, (F.coefficient r l : ℂ) *
          ((A.test i).geometry.determination sign j).scale l z) +
            ((A.test i).geometry.determination sign j).background z r) +
        (θ : ℂ) * ((∑ l ∈ S, (F.coefficient r l : ℂ) *
          ((A.test i).geometry.determination sign ⟨j.val + 1, hnext⟩).scale l z) +
            ((A.test i).geometry.determination sign ⟨j.val + 1, hnext⟩).background z r) -
        ((1 - (θ : ℂ)) * (∑ l ∈ S, (F.coefficient r l : ℂ) *
          ((A.test i).geometry.determination sign j).scale l z) +
         (θ : ℂ) * (∑ l ∈ S, (F.coefficient r l : ℂ) *
          ((A.test i).geometry.determination sign ⟨j.val + 1, hnext⟩).scale l z)) - T =
        (1 - (θ : ℂ)) * ((A.test i).geometry.determination sign j).background z r +
          (θ : ℂ) * ((A.test i).geometry.determination sign ⟨j.val + 1, hnext⟩).background z r - T := by
      ring
    rw [hequal]
    exact norm_affine_interpolation_sub_le hθ
      (norm_band_background_sub_realTaylor i sign j r hcollar.1)
      (norm_band_background_sub_realTaylor i sign ⟨j.val + 1, hnext⟩ r hnextBand)

/-- A dependent retained or preceding logarithm keeps its actual triangular
identity with one absolute correction loss and its finite background error.
The bound includes every collar endpoint. -/
theorem norm_proxy_dependent_sub_realTaylor (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} (hindex : p.val ≤ r.val + 1) (hr : r ∉ Set.range F.freeNode)
    {z : ℂ} (hz : z ∈ B.domain i) :
    ‖B.logarithm i r z -
      (∑ l ∈ Finset.univ.filter (r < ·), (F.coefficient r l : ℂ) * B.scale i l z) -
      realTaylor R.taylorOrder (fun u => ((A.test i).path.referenceBackground u r : ℂ)) z.re z.im‖ ≤
      (1 + ∑ l ∈ Finset.univ.filter (r < ·), |F.coefficient r l|) * B.error.value z.re +
        A.commonBound * |z.im| ^ (R.taylorOrder + 1) := by
  let S := Finset.univ.filter (r < ·)
  let T : ℂ → ℂ := fun w => realTaylor R.taylorOrder
    (fun u => ((A.test i).path.referenceBackground u r : ℂ)) z.re w.im
  let mass : ℝ := ∑ l ∈ S, |F.coefficient r l|
  have hlogIndex : p ≤ r ∨ r.val + 1 = p.val := by
    by_cases h : p ≤ r
    · exact Or.inl h
    · right
      change ¬ p.val ≤ r.val at h
      omega
  have hretained (l : Fin m) (hl : l ∈ S) : p ≤ l := by
    have hrl := (Finset.mem_filter.mp hl).2
    change r.val < l.val at hrl
    change p.val ≤ l.val
    omega
  have hlog : ContinuousOn (B.logarithm i r) (B.domain i) :=
    (B.logarithm_holomorphic i r hlogIndex).continuousOn.mono subset_closure
  have hsum : ContinuousOn
      (fun w => ∑ l ∈ S, (F.coefficient r l : ℂ) * B.scale i l w) (B.domain i) :=
    continuousOn_finsetSum _ (fun l hl => continuousOn_const.mul
      ((B.scale_holomorphic i l (hretained l hl)).continuousOn.mono subset_closure))
  have hT : Continuous T :=
    (continuous_realTaylor_vertical R.taylorOrder _ z.re).comp Complex.continuous_im
  let f : ℂ → ℝ := fun w => (1 + mass) * B.error.value z.re +
    A.commonBound * |w.im| ^ (R.taylorOrder + 1) -
      ‖B.logarithm i r w - (∑ l ∈ S, (F.coefficient r l : ℂ) * B.scale i l w) - T w‖
  have hf : ContinuousOn f (B.domain i) :=
    (continuousOn_const.add (continuousOn_const.mul
      (Complex.continuous_im.abs.pow _).continuousOn)).sub
      (((hlog.sub hsum).sub hT.continuousOn).norm)
  have hbound : 0 ≤ f z := by
    apply le_of_named_proxy_pieces B hf hz
    intro w sign hw hreal hnamed
    have hdom : w ∈ B.domain i := ⟨sign, hw⟩
    let rawSum : ℂ := ∑ l ∈ S, (F.coefficient r l : ℂ) * B.rawRate i l w
    let proxySum : ℂ := ∑ l ∈ S, (F.coefficient r l : ℂ) * B.scale i l w
    have hcorrection : ‖rawSum - proxySum‖ ≤ mass * B.error.value w.re := by
      dsimp only [rawSum, proxySum, mass]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro l hl
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (B.scale_approximation i l w (hretained l hl) hdom)
        (abs_nonneg _)
    have hraw := raw_dependent_residual_on_named B hindex hr hw hnamed
    have hlogBound := B.logarithm_approximation i r w hlogIndex hdom
    have htriangle : ‖B.logarithm i r w - proxySum -
        realTaylor R.taylorOrder (fun u => ((A.test i).path.referenceBackground u r : ℂ)) w.re w.im‖ ≤
        (1 + mass) * B.error.value w.re + A.commonBound * |w.im| ^ (R.taylorOrder + 1) := by
      calc
        _ ≤ ‖B.logarithm i r w - B.rawLog i r w‖ +
            ‖B.rawLog i r w - proxySum - realTaylor R.taylorOrder
              (fun u => ((A.test i).path.referenceBackground u r : ℂ)) w.re w.im‖ := by
          simpa only [sub_add_eq_sub_sub] using norm_sub_le_norm_sub_add_norm_sub
            (B.logarithm i r w) (B.rawLog i r w)
            (proxySum + realTaylor R.taylorOrder
              (fun u => ((A.test i).path.referenceBackground u r : ℂ)) w.re w.im)
        _ ≤ B.error.value w.re + (‖rawSum - proxySum‖ +
            ‖B.rawLog i r w - rawSum - realTaylor R.taylorOrder
              (fun u => ((A.test i).path.referenceBackground u r : ℂ)) w.re w.im‖) := by
          apply add_le_add hlogBound
          have heq : B.rawLog i r w - proxySum - realTaylor R.taylorOrder
              (fun u => ((A.test i).path.referenceBackground u r : ℂ)) w.re w.im =
              (rawSum - proxySum) + (B.rawLog i r w - rawSum - realTaylor R.taylorOrder
                (fun u => ((A.test i).path.referenceBackground u r : ℂ)) w.re w.im) := by ring
          rw [heq]
          exact norm_add_le _ _
        _ ≤ B.error.value w.re + (mass * B.error.value w.re +
            A.commonBound * |w.im| ^ (R.taylorOrder + 1)) :=
          add_le_add le_rfl (add_le_add hcorrection hraw)
        _ = _ := by ring
    rw [hreal] at htriangle
    exact sub_nonneg.mpr htriangle
  exact sub_nonneg.mp hbound

/-- One explicit common modulus absorbs all absolute correction and
finite background Taylor errors on the entire actual domain. -/
noncomputable def coupledIdentityError (B : CoupledProxyFamily G) : VanishingModulus where
  value u := (1 + flagCoefficientNormSum F) * B.error.value u +
    A.commonBound * (A.commonBound * Real.exp (-u)) ^ (R.taylorOrder + 1)
  nonnegative u := by
    have hmass : 0 ≤ flagCoefficientNormSum F :=
      Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun l _ => abs_nonneg _))
    exact add_nonneg (mul_nonneg (by linarith) (B.error.nonnegative u))
      (mul_nonneg A.commonBound_positive.le
        (pow_nonneg (mul_nonneg A.commonBound_positive.le (Real.exp_pos _).le) _))
  tends_zero := by
    have h : Tendsto (fun u : ℝ =>
        A.commonBound * (A.commonBound * Real.exp (-u)) ^ (R.taylorOrder + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_pow (Nat.succ_ne_zero _)] using
        ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul A.commonBound).pow
          (R.taylorOrder + 1)).const_mul A.commonBound
    simpa only [mul_zero, zero_add] using
      (B.error.tends_zero.const_mul (1 + flagCoefficientNormSum F)).add h

/-- The actual dependent triangular residual has one common vanishing
modulus, independent of the member, retained index and coupling height. -/
theorem norm_proxy_dependent_residual_le_error (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} (hindex : p.val ≤ r.val + 1) (hr : r ∉ Set.range F.freeNode)
    {z : ℂ} (hz : z ∈ B.domain i) :
    ‖B.logarithm i r z -
      (∑ l ∈ Finset.univ.filter (r < ·), (F.coefficient r l : ℂ) * B.scale i l z) -
      realTaylor R.taylorOrder (fun u => ((A.test i).path.referenceBackground u r : ℂ)) z.re z.im‖ ≤
      (coupledIdentityError B).value z.re := by
  have hmass : (∑ l ∈ Finset.univ.filter (r < ·), |F.coefficient r l|) ≤
      flagCoefficientNormSum F := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun l _ _ => abs_nonneg (F.coefficient r l))).trans
    exact Finset.single_le_sum
      (fun t _ => Finset.sum_nonneg (fun l _ => abs_nonneg (F.coefficient t l))) (Finset.mem_univ r)
  have hwidth := (proxy_domain_exponential_width B hz).2
  exact (norm_proxy_dependent_sub_realTaylor B hindex hr hz).trans (add_le_add
    (mul_le_mul_of_nonneg_right (by linarith :
      1 + (∑ l ∈ Finset.univ.filter (r < ·), |F.coefficient r l|) ≤
        1 + flagCoefficientNormSum F) (B.error.nonnegative z.re))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hwidth _) A.commonBound_positive.le))

/-- Removing the retained affine scale sum leaves an actual analytic
function on a neighborhood of the full proxy closure. -/
theorem analyticOnNhd_proxy_triangular_remainder (B : CoupledProxyFamily G)
    (i : ι) (r : Fin m) (hindex : p.val ≤ r.val + 1) :
    AnalyticOnNhd ℂ (fun z => B.logarithm i r z -
      ∑ l ∈ Finset.univ.filter (r < ·), (F.coefficient r l : ℂ) * B.scale i l z)
        (closure (B.domain i)) := by
  have hlogIndex : p ≤ r ∨ r.val + 1 = p.val := by
    by_cases h : p ≤ r
    · exact Or.inl h
    · right
      change ¬ p.val ≤ r.val at h
      omega
  intro z hz
  apply (B.logarithm_holomorphic i r hlogIndex z hz).sub
  apply Finset.analyticAt_fun_sum
  intro l hl
  have hrl := (Finset.mem_filter.mp hl).2
  have hpl : p ≤ l := by
    change r.val < l.val at hrl
    change p.val ≤ l.val
    omega
  exact analyticAt_const.mul (B.scale_holomorphic i l hpl z hz)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.sum_flag_coefficients_eq_later
#print axioms Hilbert16.Separation.norm_affine_interpolation_sub_le
#print axioms Hilbert16.Separation.continuous_realTaylor_vertical
#print axioms Hilbert16.Separation.proxy_domain_subset_path
#print axioms Hilbert16.Separation.norm_band_background_sub_realTaylor
#print axioms Hilbert16.Separation.norm_proxy_free_logarithm_sub_freePath
#print axioms Hilbert16.Separation.norm_proxy_dependent_sub_realTaylor

#print axioms Hilbert16.Separation.coupledIdentityError
#print axioms Hilbert16.Separation.norm_proxy_dependent_residual_le_error
#print axioms Hilbert16.Separation.analyticOnNhd_proxy_triangular_remainder
#print axioms Hilbert16.Separation.le_of_named_proxy_pieces
