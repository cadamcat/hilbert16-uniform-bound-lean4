import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.WeightedVanishing
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExponentPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.PrefixSupport
/-! # Finitely many inverse-clock degrees in the terminal stable extraction -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-! ### Private helpers for the last band

Copies of the Taylor-coefficient and analytic-factor lemmas behind the late prefix function, restricted
to what the last band needs. -/

section LastBandHelpers

variable {E : FlagChartExtension D}

/-- A nonzero exponent tuple of positive weight has its first nonzero index below its length. -/
private theorem flagFirstIndex_lt_of_pos_exponent {m : ℕ} {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  classical
  have h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra hne
    push_neg at hne
    have h0 : ν = 0 := funext fun l => hne l.val l.isLt
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hfind : flagFirstIndex ν = Nat.find h := by
    simp only [flagFirstIndex]
    exact dif_pos h
  rw [hfind]
  exact (Nat.find_spec h).1

/-- Directions of a profile word, viewed in the product of small arguments and ordinary inputs. -/
private def sliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem sliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    sliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [sliceDirs]

private theorem sliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (sliceDirs (n := n) (i :: w)) = sliceDirs w := by
  funext r
  change sliceDirs (n := n) (i :: w) r.succ = sliceDirs (n := n) w r
  simp [sliceDirs]

/-- A profile jet in the small arguments is the iterated derivative in those directions. -/
private theorem profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (sliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[nhds X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (sliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.coordDeriv, hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (sliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (sliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := sliceDirs (n := n) (i :: rest))
    rw [sliceDirs_cons_zero, sliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

/-- At the origin of the small arguments, the small-argument Taylor coefficient is the
multi-index coefficient of the slice in those arguments. -/
private theorem smallTaylorCoeff_zero_eq_multiTaylor {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (hc : ((0 : Fin p → ℂ), c) ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v (0, c) β =
      multiTaylorCoefficient (fun X : ComplexSpace p => v (X, c)) β := by
  have h := profileJet_slice_eq_iterated hroom hv c (multiIndexList β) hc
  unfold smallTaylorCoeff multiTaylorCoefficient
  congr 1
  exact h.symm

/-- Below the degree of a coordinate power factor, the Taylor coefficients of the product
with an analytic factor vanish. -/
private theorem multiTaylorCoefficient_pow_mul_eq_zero {p : ℕ} {t : Fin p} {d : ℕ}
    {G : ComplexSpace p → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 ρ'))
    {β : Fin p → ℕ} (hβ : β t < d) :
    multiTaylorCoefficient (fun z => z t ^ d * G z) β = 0 := by
  classical
  set s : ℕ := ∑ i, β i with hs
  set w : Fin p → ℕ := fun i => if i = t then s + 1 else 1 with hw
  set K : ℕ := s + s * β t with hK
  have hd : 1 ≤ d := by omega
  -- the bound of the factor on the closed polydisc
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ComplexSpace p) ρ).exists_bound_of_continuousOn
    (hG.continuousOn.mono (fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hx hρρ'))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Metric.mem_closedBall_self hρ.le))
  have hfun_an : AnalyticOnNhd ℂ (fun z : ComplexSpace p => z t ^ d * G z) (Metric.ball 0 ρ') := by
    intro z hz
    exact (((ContinuousLinearMap.proj t : ComplexSpace p →L[ℂ] ℂ).analyticAt z).pow d).mul
      (hG z hz)
  refine multiTaylorCoefficient_eq_zero_of_weighted (g := fun z : ComplexSpace p => z t ^ d * G z)
    (C := M * ρ ^ d) hfun_an w K hρ ?_ ?_
  · intro ε hε hε1 y hy
    have hyle : ∀ i, ‖y i‖ ≤ ρ := by
      intro i
      refine le_trans (hy i) ?_
      exact mul_le_of_le_one_left hρ.le (pow_le_one₀ hε.le hε1)
    have hyball : y ∈ Metric.ball 0 ρ' := by
      rw [Metric.mem_ball, dist_zero_right]
      refine lt_of_le_of_lt ?_ hρρ'
      exact (pi_norm_le_iff_of_nonneg hρ.le).mpr hyle
    refine ⟨hyball, ?_⟩
    have hGbound : ‖G y‖ ≤ M := hM y (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hρ.le).mpr hyle)
    have hyt : ‖y t‖ ≤ ε ^ (s + 1) * ρ := by
      have := hy t
      simpa [hw] using this
    have hexp : K + 1 ≤ (s + 1) * d := by
      have hβle : β t + 1 ≤ d := hβ
      have hsum : β t ≤ s := by
        rw [hs]
        exact Finset.single_le_sum (f := fun i => β i) (fun i _ => Nat.zero_le _) (Finset.mem_univ t)
      have : (s + 1) * (β t + 1) ≤ (s + 1) * d := Nat.mul_le_mul_left _ hβle
      have : s + s * β t + 1 ≤ (s + 1) * (β t + 1) := by
        rw [Nat.mul_succ]
        nlinarith
      omega
    calc ‖(fun z : ComplexSpace p => z t ^ d * G z) y‖
        = ‖y t‖ ^ d * ‖G y‖ := by
          rw [norm_mul, norm_pow]
      _ ≤ (ε ^ (s + 1) * ρ) ^ d * M := by
          apply mul_le_mul _ hGbound (norm_nonneg _) (by positivity)
          exact pow_le_pow_left₀ (norm_nonneg _) hyt d
      _ = (M * ρ ^ d) * ε ^ ((s + 1) * d) := by
          rw [mul_pow, ← pow_mul]
          ring
      _ ≤ (M * ρ ^ d) * ε ^ (K + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one hε.le hε1 hexp
  · -- the weighted degree of `β` is `K`
    have hwsum : ∑ i, w i * β i = K := by
      have hstep : ∀ i, w i * β i = β i + (if i = t then s * β t else 0) := by
        intro i
        have hw' : w i = if i = t then s + 1 else 1 := by simp only [hw]
        rw [hw']
        split_ifs with h
        · rw [h]; ring
        · ring
      calc ∑ i, w i * β i = ∑ i, (β i + (if i = t then s * β t else 0)) :=
            Finset.sum_congr rfl fun i _ => hstep i
        _ = (∑ i, β i) + ∑ i, (if i = t then s * β t else 0) := Finset.sum_add_distrib
        _ = s + s * β t := by
            rw [hs]
            simp
        _ = K := hK.symm
    rw [hwsum]

/-- The analytic factor of the stable value after removing the `d`-th power of the
inverse leading clock. -/
private def stableLateFactor (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (κ d : ℕ) (w : ComplexSpace n) (z : Fin (m + 3) → ℂ) : ℂ :=
  ∑ ℓ ∈ Finset.range (κ + 1),
    stableTripleJetCoefficient C word X.coefficient κ ℓ d (stableBoundedPointAt Y w) *
      z 0 ^ (κ - ℓ) * ((stableLeadCoeff A : ℂ) * z 1 * (1 + stableTheta Y (z, w))) ^ ℓ *
      (1 + stableTheta Y (z, w))⁻¹ ^ d

private theorem stableValue_eq_pow_mul_lateFactor (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (w : ComplexSpace n) (z : Fin (m + 3) → ℂ) :
    stableValue X C word Y κ d (z, w) = z 2 ^ d * stableLateFactor X C word Y κ d w z := by
  unfold stableValue stableLateFactor
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [mul_pow]
  ring

private theorem analyticAt_stableLateFactor (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (w : ComplexSpace n) (z : Fin (m + 3) → ℂ)
    (hz : 1 + stableTheta Y (z, w) ≠ 0) :
    AnalyticAt ℂ (stableLateFactor X C word Y κ d w) z := by
  have hsmall : AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => z) z := analyticAt_id
  have hcoord : ∀ t : Fin (m + 3), AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => z t) z :=
    fun t => (analyticAt_pi_iff.mp hsmall) t
  have htheta : AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => stableTheta Y (z, w)) z := by
    have hratio : AnalyticAt ℂ
        (fun z : Fin (m + 3) → ℂ =>
          ∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z (stableRatioIndex l)) z :=
      Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (hcoord _)
    have hcorr : AnalyticAt ℂ
        (fun z : Fin (m + 3) → ℂ =>
          Y.clock.value w * z 2) z :=
      analyticAt_const.mul (hcoord 2)
    have heq : (fun z : Fin (m + 3) → ℂ => stableTheta Y (z, w)) = fun z =>
        (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z (stableRatioIndex l)) +
          Y.clock.value w * z 2 := rfl
    rw [heq]
    exact hratio.add hcorr
  have hunit : AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => 1 + stableTheta Y (z, w)) z :=
    analyticAt_const.add htheta
  have hinv : AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => (1 + stableTheta Y (z, w))⁻¹) z :=
    hunit.inv hz
  unfold stableLateFactor
  refine Finset.analyticAt_fun_sum _ fun ℓ _ => ?_
  have hbase : AnalyticAt ℂ
      (fun z : Fin (m + 3) → ℂ => (stableLeadCoeff A : ℂ) * z 1 * (1 + stableTheta Y (z, w))) z :=
    (analyticAt_const.mul (hcoord 1)).mul hunit
  exact ((analyticAt_const.mul (hcoord 0 |>.pow (κ - ℓ))).mul (hbase.pow ℓ)).mul
    (hinv.pow d)

private theorem isOpen_stableTheta_slice_ne {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (w : ComplexSpace n) :
    IsOpen {z : Fin (m + 3) → ℂ | 1 + stableTheta Y (z, w) ≠ 0} := by
  have hcont : Continuous (fun z : Fin (m + 3) → ℂ => 1 + stableTheta Y (z, w)) := by
    have heq : (fun z : Fin (m + 3) → ℂ => 1 + stableTheta Y (z, w)) = fun z =>
        1 + ((∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z (stableRatioIndex l)) +
          Y.clock.value w * z 2) := rfl
    rw [heq]
    fun_prop
  exact isOpen_ne.preimage hcont

private theorem exists_ball_analyticOnNhd_lateFactor_comp (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (w : ComplexSpace n) (z₀ : Fin (m + 3) → ℂ)
    (hz₀ : 1 + stableTheta Y (z₀, w) ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ AnalyticOnNhd ℂ
      (fun X' : Fin (m + 3) → ℂ => stableLateFactor X C word Y κ d w (z₀ + X'))
      (Metric.ball 0 ρ) := by
  have hopen := isOpen_stableTheta_slice_ne (A := A) Y w
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  refine ⟨ρ, hρ, fun X' hX' => ?_⟩
  have hXρ : ‖X'‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hX'
  have hmem : z₀ + X' ∈ {z : Fin (m + 3) → ℂ | 1 + stableTheta Y (z, w) ≠ 0} := by
    apply hball
    rw [Metric.mem_ball]
    simpa [dist_eq_norm] using hXρ
  have hAt := analyticAt_stableLateFactor X C word Y κ d w (z₀ + X') hmem
  have hcomp := hAt.comp (analyticAt_const.add analyticAt_id :
    AnalyticAt ℂ (fun X' : Fin (m + 3) → ℂ => z₀ + X') X')
  simpa [Function.comp_def] using hcomp

end LastBandHelpers

/-- **Finitely many inverse-clock degrees at the last band**: for every exponent tuple there is a degree
above which the band-`m` extraction of its charge part vanishes at every point where the stable value is
analytic on the zero section.
Source: `07-regular.tex:478–509`. -/
theorem stableLeafExtract_degree_zero (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (ν : Space m) :
    ∃ Dd : ℕ, ∀ d, Dd < d → ∀ w : ComplexSpace n,
      AnalyticAt ℂ (stableValue X C word (stableChartData A) (stableCharge A ν) d) (0, w) →
        (stablePresentation X C word (stableChartData A) (stableCharge A ν) d).extract m le_rfl ν
          (Fin.append w 0) = 0 := by
  classical
  have hm3 : 2 < m + 3 := by omega
  let t₀ : Fin (m + 3) := 2
  -- the matching set is finite, and it does not depend on the charge or the degree
  have hfin : {β : Fin (m + 3) → ℕ |
      (stablePresentation X C word (stableChartData A) (stableCharge A ν) 0).Matches m le_rfl ν β}.Finite :=
    (stablePresentation X C word (stableChartData A) (stableCharge A ν) 0).matches_finite m le_rfl ν
  refine ⟨hfin.toFinset.sup (fun β => β t₀), ?_⟩
  intro d hd w hana
  have hmatch : ∀ (d' : ℕ) (β : Fin (m + 3) → ℕ),
      (stablePresentation X C word (stableChartData A) (stableCharge A ν) d').Matches m le_rfl ν β ↔
        (stablePresentation X C word (stableChartData A) (stableCharge A ν) 0).Matches m le_rfl ν β :=
    fun _ _ => Iff.rfl
  have hle : ∀ β : Fin (m + 3) → ℕ,
      (stablePresentation X C word (stableChartData A) (stableCharge A ν) 0).Matches m le_rfl ν β →
        β t₀ ≤ hfin.toFinset.sup (fun β => β t₀) := fun β hβ =>
    Finset.le_sup (f := fun β : Fin (m + 3) → ℕ => β t₀) ((Set.Finite.mem_toFinset hfin).mpr hβ)
  -- every extracted argument is early at the last band, so the evaluation point is `(0, w)`
  have hpt : (stablePresentation X C word (stableChartData A) (stableCharge A ν) d).pointAt m
      (Fin.append w 0) = (0, w) := by
    have hearly : ∀ t : Fin (m + 3),
        flagFirstIndex ((stablePresentation X C word (stableChartData A) (stableCharge A ν) d).exponent t) < m :=
      fun t => flagFirstIndex_lt_of_pos_exponent (stableExponent_positive A t)
    refine Prod.ext ?_ ?_
    · funext t
      simp [FlagPresentation.pointAt, FlagPresentation.Early, hearly t]
    · funext j
      simp [FlagPresentation.pointAt, complexOrdinaryPart]
  have hfinD := (stablePresentation X C word (stableChartData A) (stableCharge A ν) d).matches_finite m le_rfl ν
  rw [FlagPresentation.extract_eq_sum (stablePresentation X C word (stableChartData A) (stableCharge A ν) d)
    m le_rfl ν hfinD]
  refine Finset.sum_eq_zero fun β hβ => ?_
  have hm : (stablePresentation X C word (stableChartData A) (stableCharge A ν) d).Matches m le_rfl ν β :=
    (Set.Finite.mem_toFinset hfinD).mp hβ
  have hlt : β t₀ < d := lt_of_le_of_lt (hle β ((hmatch d β).mp hm)) hd
  -- the Taylor coefficient of order `β` vanishes: the value is `z 2 ^ d` times an analytic factor
  have hcoef : smallTaylorCoeff
      (stablePresentation X C word (stableChartData A) (stableCharge A ν) d).value
      ((stablePresentation X C word (stableChartData A) (stableCharge A ν) d).pointAt m
        (Fin.append w 0)) β = 0 := by
    rw [hpt]
    change smallTaylorCoeff (stableValue X C word (stableChartData A) (stableCharge A ν) d) (0, w) β = 0
    obtain ⟨U, hUsub, hUopen, hUmem⟩ := eventually_nhds_iff.1 hana.eventually_analyticAt
    have hUan : AnalyticOnNhd ℂ (stableValue X C word (stableChartData A) (stableCharge A ν) d) U :=
      fun z hz => hUsub z hz
    rw [smallTaylorCoeff_zero_eq_multiTaylor hUopen hUan w hUmem β]
    have hfun : (fun z : Fin (m + 3) → ℂ =>
        stableValue X C word (stableChartData A) (stableCharge A ν) d (z, w)) =
        fun z => z 2 ^ d * stableLateFactor X C word (stableChartData A) (stableCharge A ν) d w z :=
      funext fun z => stableValue_eq_pow_mul_lateFactor X C word (stableChartData A) (stableCharge A ν) d w z
    rw [hfun]
    -- the analytic factor is analytic on a ball around the origin, where `1 + Θ = 1`
    have hz0 : 1 + stableTheta (stableChartData A) ((0 : Fin (m + 3) → ℂ), w) ≠ 0 := by
      simp [stableTheta]
    obtain ⟨ρ, hρ, hGan⟩ := exists_ball_analyticOnNhd_lateFactor_comp X C word
      (stableChartData A) (stableCharge A ν) d w 0 hz0
    have hG : AnalyticOnNhd ℂ
        (fun z : Fin (m + 3) → ℂ => stableLateFactor X C word (stableChartData A) (stableCharge A ν) d w z)
        (Metric.ball 0 ρ) := by
      simpa only [zero_add] using hGan
    exact multiTaylorCoefficient_pow_mul_eq_zero (t := t₀) (d := d) (ρ := ρ / 2) (ρ' := ρ)
      (by linarith) (by linarith) hG hlt
  rw [hcoef, zero_mul]

end Hilbert16.OneRateLayers
