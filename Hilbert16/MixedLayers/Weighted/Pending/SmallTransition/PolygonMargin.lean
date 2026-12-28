import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Expansion
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# The polygon margin at far fringe points of the leading band of the small slope

At far fringe points of the band of the leading node `i` of `L`, `Re (W conj L) ≥ -‖L‖/8` once the imaginary part of
the ordinary part of `W` is at most `1/8` on the box. This gives clause 4 of `mixedFastPolygonClocks` with a margin on
balls about these points. The bound on the box is an explicit hypothesis: the test hypotheses alone do not control the
imaginary part of the ordinary input at the fringe height.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}


/-! Copied helper block: fringe cosine bound (private copy). -/
section FringeCosineCopy

open Hilbert16.Blueprint

/-- A real function whose derivative lies in `[lo, hi]` on a closed interval changes between
the endpoints at a rate between `lo` and `hi`: the mean value bound. -/
private theorem fringe_cos_slope_bounds {f f' : ℝ → ℝ} {a b lo hi : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hlo : ∀ x ∈ Set.Icc a b, lo ≤ f' x) (hhi : ∀ x ∈ Set.Icc a b, f' x ≤ hi) :
    lo * (b - a) ≤ f b - f a ∧ f b - f a ≤ hi * (b - a) := by
  have hh : ∀ x ∈ Set.Icc a b, HasDerivWithinAt (fun y => f y - (lo + hi) / 2 * y)
      (f' x - (lo + hi) / 2) (Set.Icc a b) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => (lo + hi) / 2 * y) ((lo + hi) / 2) x := by
      simpa using (hasDerivAt_id x).const_mul ((lo + hi) / 2)
    exact ((hd x hx).sub h1).hasDerivWithinAt
  have hbd : ∀ x ∈ Set.Ico a b, ‖f' x - (lo + hi) / 2‖ ≤ (hi - lo) / 2 := by
    intro x hx
    have hx' : x ∈ Set.Icc a b := Set.Ico_subset_Icc_self hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hlo x hx', hhi x hx']
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hh hbd b ⟨hab, le_refl b⟩
  rw [Real.norm_eq_abs, abs_le] at key
  constructor <;> linarith [key.1, key.2]

/-- The sine is at most twice its argument in absolute value. -/
private theorem fringe_cos_abs_sin_le (t : ℝ) : |Real.sin t| ≤ 2 * |t| := by
  rcases le_total |t| 1 with ht | ht
  · have hb := abs_le.mp (Real.sin_bound ht)
    have h0 : 0 ≤ |t| := abs_nonneg t
    have h3 : |t ^ 3| ≤ |t| := by
      rw [abs_pow]
      exact pow_le_of_le_one h0 ht (by norm_num)
    have h5 : |t| ^ 5 / 100 ≤ |t| / 100 := by
      have := pow_le_of_le_one h0 ht (by norm_num : (5 : ℕ) ≠ 0)
      linarith
    have h3' := abs_le.mp h3
    have ht1 := neg_abs_le t
    have ht2 := le_abs_self t
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  · linarith [Real.abs_sin_le_one t, abs_nonneg t]

/- Proof sketch. Write `u := z.re`, `s := lateralSign sign` (`s * s = 1`), `Λ := P.rate j u` (`0 < Λ`:
`G.rates_positive`, start from `hz.1.1`), `φ w := ((G.determination sign j).logarithm j w).im` and
`h t := φ (atHeight sign u t)`.
1. `atHeight sign u (signedHeight sign z) = z` (`Complex.ext`, `s * s = 1`); for `lower u < t < upper u` the point
   `atHeight sign u t` lies in `(G.room sign j).domain` (its real part is `u`, its signed height `t`), hence in the open
   determination domain (`G.domain_inside`), where `φ` is `ContDiffOn ℝ ⊤` (`logarithm_smooth`, `Complex.imCLM`), so
   differentiable at that point; chain rule with `d/dt atHeight sign u t = I * s`:
   `HasDerivAt h (s * fderiv ℝ φ (atHeight sign u t) I) t` (linearity of the derivative in the direction).
   `G.angular_speed sign j j _ le_rfl` with `herr` gives `3 Λ / 4 ≤ s * h' t ≤ 5 Λ / 4`.
2. The good height `t_g := good u` and `t_z := signedHeight sign z` both lie in `(lower u, upper u)`
   (`hz.1.2`; `G.room … .ordered`, `collar_positive`, `side_positive`). Mean value theorem
   (`exists_hasDerivAt_eq_slope`) for `t ↦ s * h t` between `t_g` and `t_z` (when they differ).
3. `G.good_equation`: `cos (h t_g) = ε_j / Λ`; `G.good_phase`: `0 < s * h t_g < π / 2`.
   Case `t_g ≤ t_z`: `s * h t_g ≤ s * h t_z = s * φ z < π / 2` (`hprin`), and `cos` is antitone on `[0, π]`
   (`Real.cos_le_cos_of_nonneg_of_le_pi`), so `cos (φ z) = cos (s φ z) ≤ cos (s h t_g) = ε_j / Λ`.
   Case `t_z < t_g`: `t_g - t_z < collarWidth u` (`hz.2.1`) `≤ ε_j / (4 Λ²)` (`G.collar_width_quarter`), so
   `|s φ z - s h t_g| ≤ (5 Λ / 4) ε_j / (4 Λ²)`; `cos` is `1`-Lipschitz (`Real.abs_cos_sub_cos_le` or the mean value
   bound), so `cos (φ z) ≤ ε_j / Λ + 5 ε_j / (16 Λ) ≤ 2 ε_j / Λ` (`G.epsilon_positive`). `cos (s x) = cos x` for
   `s = ± 1` (`Real.cos_neg`). -/
/-- On the fringe of band `j` the cosine of the own phase is at most twice its value `ε_j / Λ_j` on the good contour:
the phase increases with the height at the speed `Λ_j (1 + O(error))`, below the good contour the fringe reaches only
the collar of width at most `ε_j / (4 Λ_j²)`, and above it the phase stays below `π / 2`. -/
private theorem fringe_cos_phase_le {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).fringe)
    (herr : G.error.value z.re ≤ 1 / 4)
    (hprin : ((G.determination sign j).logarithm j z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos ((G.determination sign j).logarithm j z).im ≤ 2 * G.epsilon j / P.rate j z.re := by
  have hs2 : lateralSign sign * lateralSign sign = 1 := by
    cases sign <;> simp [lateralSign]
  have hcos : ∀ x : ℝ, Real.cos (lateralSign sign * x) = Real.cos x := by
    intro x
    cases sign <;> simp [lateralSign]
  have hstart : (G.room sign j).start < z.re := hz.1.1
  have hsz_low : (G.room sign j).lower z.re < signedHeight sign z := hz.1.2.1
  have hsz_up : signedHeight sign z < (G.room sign j).upper z.re := hz.1.2.2
  have hsz_fr : (G.room sign j).good z.re - (G.room sign j).collarWidth z.re <
      signedHeight sign z := hz.2.1
  have hord := (G.room sign j).ordered z.re hstart
  have hcol := (G.room sign j).collar_positive z.re hstart
  have hside := (G.room sign j).side_positive z.re hstart
  have hgood_low : (G.room sign j).lower z.re < (G.room sign j).good z.re := by
    linarith [hord.1]
  have hgood_up : (G.room sign j).good z.re < (G.room sign j).upper z.re := by
    linarith [hord.2.1, hord.2.2]
  have hΛ : 0 < P.rate j z.re := G.rates_positive sign j z.re hstart
  have hΛne : P.rate j z.re ≠ 0 := ne_of_gt hΛ
  have hε : 0 < G.epsilon j := G.epsilon_positive j
  have hq : 0 < G.epsilon j / P.rate j z.re := div_pos hε hΛ
  have hgeq := G.good_equation sign j z.re hstart
  have hgph := G.good_phase sign j z.re hstart
  have hquarter := G.collar_width_quarter sign j z.re hstart
  -- the signed own phase `g σ` along the horizontal line through `z.re`, at signed height `σ`
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ τ : ℝ,
      g τ = lateralSign sign * ((G.determination sign j).logarithm j (atHeight sign z.re τ)).im :=
    ⟨fun τ => lateralSign sign * ((G.determination sign j).logarithm j (atHeight sign z.re τ)).im,
      fun τ => rfl⟩
  have hgfun : g = fun τ : ℝ =>
      lateralSign sign * ((G.determination sign j).logarithm j (atHeight sign z.re τ)).im :=
    funext hg
  have hre : ∀ τ : ℝ, (atHeight sign z.re τ).re = z.re := fun τ => by simp [atHeight]
  have him : ∀ τ : ℝ, (atHeight sign z.re τ).im = lateralSign sign * τ :=
    fun τ => by simp [atHeight]
  have hsig : ∀ τ : ℝ, signedHeight sign (atHeight sign z.re τ) = τ := by
    intro τ
    unfold signedHeight
    rw [him, ← mul_assoc, hs2, one_mul]
  have hatz : atHeight sign z.re (signedHeight sign z) = z := by
    apply Complex.ext
    · rw [hre]
    · rw [him]
      unfold signedHeight
      rw [← mul_assoc, hs2, one_mul]
  have hline : ∀ τ : ℝ, (G.room sign j).lower z.re < τ → τ < (G.room sign j).upper z.re →
      atHeight sign z.re τ ∈ (G.room sign j).domain := by
    intro τ hl1 hl2
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]; exact hstart
    · rw [hre, hsig]; exact hl1
    · rw [hre, hsig]; exact hl2
  -- the angular speed of the own phase, in the signed height variable
  have hbd : ∀ τ : ℝ, (G.room sign j).lower z.re < τ → τ < (G.room sign j).upper z.re →
      3 / 4 * P.rate j z.re ≤
        fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
          (atHeight sign z.re τ) Complex.I ∧
      fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
          (atHeight sign z.re τ) Complex.I ≤ 5 / 4 * P.rate j z.re := by
    intro τ hl1 hl2
    have h := G.angular_speed sign j j (atHeight sign z.re τ) (le_refl j) (hline τ hl1 hl2)
    rw [hre] at h
    have herr' : G.error.value z.re * P.rate j z.re ≤ 1 / 4 * P.rate j z.re :=
      mul_le_mul_of_nonneg_right herr hΛ.le
    have habs := abs_le.mp h
    constructor <;> linarith [habs.1, habs.2]
  -- `g` has that derivative
  have hderiv : ∀ τ : ℝ, (G.room sign j).lower z.re < τ → τ < (G.room sign j).upper z.re →
      HasDerivAt g (fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re τ) Complex.I) τ := by
    intro τ hl1 hl2
    have hDmem : atHeight sign z.re τ ∈ (G.determination sign j).domain :=
      G.domain_inside sign j (hline τ hl1 hl2)
    have hdiffΦ : DifferentiableAt ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re τ) := by
      have hL := ((G.determination sign j).logarithm_smooth j).contDiffAt
        ((G.determination sign j).domain_open.mem_nhds hDmem)
      have hLd := hL.differentiableAt (by simp)
      exact DifferentiableAt.comp (atHeight sign z.re τ) Complex.imCLM.differentiableAt hLd
    have hw : HasDerivAt (fun τ' : ℝ => atHeight sign z.re τ')
        (Complex.I * (lateralSign sign : ℂ)) τ := by
      have h0 : HasDerivAt (fun τ' : ℝ => lateralSign sign * τ') (lateralSign sign) τ := by
        simpa using (hasDerivAt_id τ).const_mul (lateralSign sign)
      have h0c := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ h0
      have h1c := (h0c.const_mul Complex.I).const_add (z.re : ℂ)
      simpa [atHeight, Complex.ofRealCLM_apply] using h1c
    have hc1 := hdiffΦ.hasFDerivAt.comp_hasDerivAt τ hw
    have hc2 : fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re τ) (Complex.I * (lateralSign sign : ℂ)) =
        lateralSign sign * fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
          (atHeight sign z.re τ) Complex.I := by
      rw [show Complex.I * (lateralSign sign : ℂ) = lateralSign sign • Complex.I by
        rw [Complex.real_smul, mul_comm], map_smul, smul_eq_mul]
    have hc3 := hc1.const_mul (lateralSign sign)
    rw [hc2, ← mul_assoc, hs2, one_mul] at hc3
    rw [hgfun]
    exact hc3
  -- the slope bound between two heights of the room
  have hslope : ∀ a b : ℝ, (G.room sign j).lower z.re < a → a ≤ b →
      b < (G.room sign j).upper z.re →
      3 / 4 * P.rate j z.re * (b - a) ≤ g b - g a ∧
        g b - g a ≤ 5 / 4 * P.rate j z.re * (b - a) := by
    intro a b ha hab hb
    have hin : ∀ x ∈ Set.Icc a b,
        (G.room sign j).lower z.re < x ∧ x < (G.room sign j).upper z.re :=
      fun x hx => ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
    exact fringe_cos_slope_bounds (f := g)
      (f' := fun x => fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re x) Complex.I)
      (lo := 3 / 4 * P.rate j z.re) (hi := 5 / 4 * P.rate j z.re) hab
      (fun x hx => hderiv x (hin x hx).1 (hin x hx).2)
      (fun x hx => (hbd x (hin x hx).1 (hin x hx).2).1)
      (fun x hx => (hbd x (hin x hx).1 (hin x hx).2).2)
  -- values at the good height and at the point itself
  have hcos_g : Real.cos (g ((G.room sign j).good z.re)) = G.epsilon j / P.rate j z.re := by
    rw [hg, hcos]
    exact hgeq
  have hg0 : 0 ≤ g ((G.room sign j).good z.re) := by
    rw [hg]
    exact hgph.1.le
  have hgz : g (signedHeight sign z) =
      lateralSign sign * ((G.determination sign j).logarithm j z).im := by
    rw [hg, hatz]
  have hcos_z : Real.cos ((G.determination sign j).logarithm j z).im =
      Real.cos (g (signedHeight sign z)) := by
    rw [hgz, hcos]
  have hgz_lt : g (signedHeight sign z) < Real.pi / 2 := by
    rw [hgz]
    obtain ⟨hp1, hp2⟩ := hprin
    cases sign <;> simp [lateralSign] <;> linarith
  have h2eq : 2 * G.epsilon j / P.rate j z.re = 2 * (G.epsilon j / P.rate j z.re) := by ring
  rw [hcos_z, h2eq]
  rcases le_total ((G.room sign j).good z.re) (signedHeight sign z) with hle | hle
  · -- the point lies on or above the good contour, where the phase is at least its good value
    have hsl := hslope _ _ hgood_low hle hsz_up
    have h34 : 0 ≤ 3 / 4 * P.rate j z.re := by linarith
    have hmono : g ((G.room sign j).good z.re) ≤ g (signedHeight sign z) := by
      have hnn := mul_nonneg h34 (sub_nonneg.mpr hle)
      linarith [hsl.1]
    have hcm := Real.cos_le_cos_of_nonneg_of_le_pi hg0 (by linarith [Real.pi_pos]) hmono
    linarith
  · -- the point lies in the collar below the good contour
    have hsl := hslope _ _ hsz_low hle hgood_up
    have h34 : 0 ≤ 3 / 4 * P.rate j z.re := by linarith
    have hd_le : (G.room sign j).good z.re - signedHeight sign z ≤
        G.epsilon j / (4 * P.rate j z.re ^ 2) := by
      linarith
    have h5 : 5 / 4 * P.rate j z.re * ((G.room sign j).good z.re - signedHeight sign z) ≤
        5 / 4 * P.rate j z.re * (G.epsilon j / (4 * P.rate j z.re ^ 2)) :=
      mul_le_mul_of_nonneg_left hd_le (by linarith)
    have key : 5 / 4 * P.rate j z.re * (G.epsilon j / (4 * P.rate j z.re ^ 2)) =
        5 / 16 * (G.epsilon j / P.rate j z.re) := by
      field_simp
      ring
    have hlow0 : 0 ≤ g ((G.room sign j).good z.re) - g (signedHeight sign z) := by
      have hnn := mul_nonneg h34 (sub_nonneg.mpr hle)
      linarith [hsl.1]
    have hup5 : g ((G.room sign j).good z.re) - g (signedHeight sign z) ≤
        5 / 16 * (G.epsilon j / P.rate j z.re) := by
      linarith [hsl.2]
    -- `cos` is 1-Lipschitz up to the factor 2 from `cos x - cos y = -2 sin((x+y)/2) sin((x-y)/2)`
    have hcs := Real.cos_sub_cos (g ((G.room sign j).good z.re)) (g (signedHeight sign z))
    have hsA := Real.abs_sin_le_one ((g ((G.room sign j).good z.re) + g (signedHeight sign z)) / 2)
    have hsB := fringe_cos_abs_sin_le ((g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2)
    have hdabs : |(g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2| =
        (g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2 :=
      abs_of_nonneg (by linarith)
    have hprod : |Real.sin ((g ((G.room sign j).good z.re) + g (signedHeight sign z)) / 2) *
        Real.sin ((g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2)| ≤
        |Real.sin ((g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hsA
    have hself := le_abs_self (Real.sin ((g ((G.room sign j).good z.re) +
        g (signedHeight sign z)) / 2) * Real.sin ((g ((G.room sign j).good z.re) -
        g (signedHeight sign z)) / 2))
    linarith


end FringeCosineCopy

/-! Copied helper block: box, gap and phase helpers (private copies). -/
private theorem fastExtraWeight_ge_clockRow_sum_sm {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) :
    4 * (∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0 ≤ fastExtraWeight g := by
  classical
  let s₀ : FastSlotIndex g := ⟨FastSlot.charge, trivial⟩
  let l₀ : Fin m := g.leadingNode 0
  have hl₀_pos : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hexp : ∀ l : Fin m,
      fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l = g.clockRow 0 l := by
    intro l
    have hcw : fastChargeWeight 1 = 1 := by unfold fastChargeWeight; norm_num
    simp [s₀, fastSlotExponent, hcw]
  have hexp₀ : |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l₀| = g.leadingCoeff 0 := by
    rw [hexp l₀]
    exact abs_of_pos hl₀_pos
  have hsum_s₀ :
      ∑ l : Fin m, |g.clockRow 0 l| / g.leadingCoeff 0 ≤
        ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l'| := by
    refine Finset.sum_le_sum (fun l _ => ?_)
    have hmem : l₀ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ l₀
    have hle := Finset.single_le_sum
      (f := fun l' : Fin m => |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l| /
        |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l'|)
      (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) hmem
    simpa [hexp l, hexp₀] using hle
  have hsum_all :
      ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l'| ≤
        ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
    refine Finset.single_le_sum
      (f := fun s : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
      (fun s _ => ?_) (Finset.mem_univ s₀)
    exact Finset.sum_nonneg (fun l _ => Finset.sum_nonneg (fun l' _ =>
      div_nonneg (abs_nonneg _) (abs_nonneg _)))
  unfold fastExtraWeight
  have hdiv : 4 * (∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0 =
      4 * (∑ l : Fin m, |g.clockRow 0 l| / g.leadingCoeff 0) := by
    rw [← Finset.sum_div]
    ring
  rw [hdiv]
  exact mul_le_mul_of_nonneg_left (hsum_s₀.trans hsum_all) (by norm_num)

private theorem exp_ge_mul_pow_eventually_local_sm (q : ℕ) (B : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, B * x ^ q ≤ Real.exp x := by
  have hpow := Real.tendsto_exp_div_pow_atTop q
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (hpow.eventually_ge_atTop B)
  refine ⟨max x₁ 1, le_max_right _ _, fun x hx => ?_⟩
  have hx₁x : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hxpow_pos : 0 < x ^ q := pow_pos (by linarith) q
  exact (le_div_iff₀ hxpow_pos).1 (hx₁ x hx₁x)

private theorem exp_div_one_add_pow_eventually_ge_local'_sm (p : ℕ) (B : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, B ≤ Real.exp x / (1 + x) ^ p := by
  obtain ⟨x₀, hx₀1, hx₀⟩ := exp_ge_mul_pow_eventually_local_sm p (B * (2 : ℝ) ^ p)
  refine ⟨x₀, hx₀1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hx₀1.trans hx
  have hden_pos : 0 < (1 + x) ^ p := pow_pos (by linarith) p
  rw [le_div_iff₀ hden_pos]
  have hden_le : (1 + x) ^ p ≤ (2 * x) ^ p :=
    pow_le_pow_left₀ (by linarith) (by linarith) p
  rcases le_or_gt 0 B with hB | hB
  · calc
      B * (1 + x) ^ p ≤ B * (2 * x) ^ p := mul_le_mul_of_nonneg_left hden_le hB
      _ = B * (2 : ℝ) ^ p * x ^ p := by rw [mul_pow]; ring
      _ ≤ Real.exp x := hx₀ x hx
  · have hneg : B * (1 + x) ^ p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hB.le hden_pos.le
    linarith [Real.exp_pos x]

private theorem exists_clock_box_bound_local_sm {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {Gt : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g Gt) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius), ∀ c : Fin 2,
      ‖((fastChartData A).clock c).value w‖ ≤ R₀ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center (2 * κ.radius)
  have hK_compact : IsCompact Kset := isCompact_closedBall center (2 * κ.radius)
  have hK_nonempty : Kset.Nonempty :=
    ⟨center, Metric.mem_closedBall_self (by linarith [κ.radius_pos])⟩
  have hK_ord : Kset ⊆ (fastChartData A).ordinaryDomain := by
    intro w hw
    apply κ.ball_inside
    exact Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith [κ.radius_pos]))
  have hbound_c : ∀ c : Fin 2, ∃ Bc : ℝ, ∀ w ∈ Kset,
      ‖((fastChartData A).clock c).value w‖ ≤ Bc := by
    intro c
    have hK_dom : Kset ⊆ ((fastChartData A).clock c).domain := by
      intro w hw
      have hord := hK_ord hw
      match c with
      | ⟨0, _⟩ => exact hord.1.1.2
      | ⟨1, _⟩ => exact hord.1.2
    have hcont : ContinuousOn (fun w => ‖((fastChartData A).clock c).value w‖) Kset :=
      (((fastChartData A).clock c).analytic.continuousOn.mono hK_dom).norm
    obtain ⟨w₀, _, hw₀⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont
    exact ⟨‖((fastChartData A).clock c).value w₀‖, fun w hw => hw₀ hw⟩
  obtain ⟨B₀, hB₀⟩ := hbound_c 0
  obtain ⟨B₁, hB₁⟩ := hbound_c 1
  refine ⟨max 1 (max B₀ B₁), le_max_left _ _, fun w hw c => ?_⟩
  match c with
  | ⟨0, _⟩ => exact (hB₀ w hw).trans ((le_max_left B₀ B₁).trans (le_max_right 1 _))
  | ⟨1, _⟩ => exact (hB₁ w hw).trans ((le_max_right B₀ B₁).trans (le_max_right 1 _))

private theorem charge_sideWeight_le_fastExtraWeight_local_sm {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) :
    4 * ∑ l : Fin m, |if l = g.leadingNode 0 then 0
      else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤ fastExtraWeight g := by
  have hpos : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hle : ∑ l : Fin m, |if l = g.leadingNode 0 then 0
      else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤
        (∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun l _ => ?_)
    split_ifs
    · rw [abs_zero]
      exact div_nonneg (abs_nonneg _) hpos.le
    · rw [abs_div]
      change |g.clockRow 0 l| / |g.leadingCoeff 0| ≤ |g.clockRow 0 l| / g.leadingCoeff 0
      rw [abs_of_pos hpos]
  have hmain := fastExtraWeight_ge_clockRow_sum_sm g
  have h4 := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 4)
  have hrew : 4 * ((∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0) =
      4 * (∑ l : Fin m, |g.clockRow 0 l|) / g.leadingCoeff 0 := by ring
  linarith

private def laterGapComparisons_local_sm (m : ℕ) (a : Fin m) (g₀ : ℝ) :
    List (RateExpression m × ℝ) :=
  ((List.finRange m).filter (fun b' => decide (a < b'))).map (fun b' => (gapExpression a b', g₀))

private theorem laterGapComparisons_chart_local_sm {a : Fin m} {g₀ : ℝ} :
    ∀ e ∈ laterGapComparisons_local_sm m a g₀, ChartComparison e := by
  intro e he
  simp only [laterGapComparisons_local_sm, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and] at he
  obtain ⟨b', hab, rfl⟩ := he
  exact Or.inr ⟨a, b', hab, rfl⟩

private theorem ready_laterGapComparisons_local_sm {P : FreePath F} {a : Fin m} {g₀ u : ℝ}
    (h : (⟨laterGapComparisons_local_sm m a g₀⟩ : RateThreshold m).Ready P u) :
    ∀ b' : Fin m, a < b' → g₀ ≤ P.referenceLog a u - P.referenceLog b' u := by
  intro b' hab
  have hmem : (gapExpression a b', g₀) ∈ laterGapComparisons_local_sm m a g₀ := by
    simp only [laterGapComparisons_local_sm, List.mem_map, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and]
    exact ⟨b', hab, rfl⟩
  have heval := h _ hmem
  change g₀ ≤ P.referenceLog a u + -1 * P.referenceLog b' u at heval
  linarith

private theorem sum_leading_split_local_sm (c : Space m) (lead : Fin m)
    (hlow : ∀ l, l < lead → c l = 0) (Z : Fin m → ℂ) :
    ∑ l : Fin m, (c l : ℂ) * Z l =
      (c lead : ℂ) * Z lead + ∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lead)]
  congr 1
  symm
  apply Finset.sum_subset
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_erase.mpr ⟨hl.ne', Finset.mem_univ l⟩
  · intro l hl hnot
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hlt : l < lead := lt_of_le_of_ne (le_of_not_gt hnot) hl
    simp [hlow l hlt]

private theorem clock_norm_approx_local_sm {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j lead : Fin m} {z : ℂ} (hj : j ≤ lead)
    (hz : z ∈ (G.room sign j).domain) (herr : G.error.value z.re ≤ 1)
    {c : Space m} (hlead_pos : 0 < c lead) (hlow : ∀ l, l < lead → c l = 0)
    {rem : ℂ} {R₀ : ℝ} (hrem : ‖rem‖ ≤ R₀)
    (hlog_lead : 1 + Real.log (max 1 (64 * R₀ / c lead)) ≤ P.referenceLog lead z.re)
    (hgap : ∀ l : Fin m, lead < l →
      2 + Real.log (max 1 (64 * (∑ q : Fin m, |c q|) / c lead)) ≤
        P.referenceLog lead z.re - P.referenceLog l z.re) :
    ‖(∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z + rem) -
        (c lead : ℂ) * (G.determination sign j).scale lead z‖ ≤
      (1 / 32 : ℝ) * ‖(c lead : ℂ) * (G.determination sign j).scale lead z‖ := by
  let B := G.determination sign j
  let u := z.re
  let Z : Fin m → ℂ := fun l => B.scale l z
  have hlead_norm : ‖(c lead : ℂ) * Z lead‖ = c lead * ‖Z lead‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlead_pos.le]
  have hZlead_norm : ‖Z lead‖ = Real.exp ((B.logarithm lead z).re) := by
    simp [Z, BandDetermination.scale, Complex.norm_exp]
  have hang_lead := G.angular_real sign j lead z hj hz
  have hre_lead_lower : P.referenceLog lead u - 1 ≤ (B.logarithm lead z).re := by
    have h1 := (abs_le.mp hang_lead).1
    linarith
  have hrem_bound : ‖rem‖ ≤ (1 / 64 : ℝ) * (c lead * ‖Z lead‖) := by
    have hmax_pos : 0 < max 1 (64 * R₀ / c lead) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hexp_le : max 1 (64 * R₀ / c lead) ≤ ‖Z lead‖ := by
      rw [hZlead_norm, ← Real.exp_log hmax_pos]
      exact Real.exp_le_exp.mpr (by linarith [hlog_lead, hre_lead_lower])
    have hdiv_le : 64 * R₀ / c lead ≤ ‖Z lead‖ := (le_max_right _ _).trans hexp_le
    have hmul : 64 * R₀ ≤ c lead * ‖Z lead‖ := by
      have := (div_le_iff₀ hlead_pos).mp hdiv_le
      linarith
    linarith
  let Sc : ℝ := ∑ q : Fin m, |c q|
  have hSc_pos : 0 < Sc := by
    have hle : |c lead| ≤ Sc :=
      Finset.single_le_sum (fun q _ => abs_nonneg (c q)) (Finset.mem_univ lead)
    linarith [abs_of_pos hlead_pos]
  have hlater_term : ∀ l ∈ Finset.univ.filter (lead < ·),
      ‖(c l : ℂ) * Z l‖ ≤ |c l| * ((c lead / (64 * Sc)) * ‖Z lead‖) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hjl : j ≤ l := hj.trans hl.le
    have hang_l := G.angular_real sign j l z hjl hz
    have hre_l_upper : (B.logarithm l z).re ≤ P.referenceLog l u + 1 := by
      have h2 := (abs_le.mp hang_l).2
      linarith
    have hgap_l := hgap l hl
    have hmax_pos : 0 < max 1 (64 * Sc / c lead) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hre_ineq : (B.logarithm l z).re + Real.log (max 1 (64 * Sc / c lead)) ≤
        (B.logarithm lead z).re := by
      linarith
    have hexp_ineq : ‖Z l‖ * max 1 (64 * Sc / c lead) ≤ ‖Z lead‖ := by
      have hZl_norm : ‖Z l‖ = Real.exp ((B.logarithm l z).re) := by
        simp [Z, BandDetermination.scale, Complex.norm_exp]
      rw [hZl_norm, hZlead_norm, ← Real.exp_log hmax_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hre_ineq
    have hZl_mul : ‖Z l‖ * (64 * Sc / c lead) ≤ ‖Z lead‖ := by
      calc
        ‖Z l‖ * (64 * Sc / c lead) ≤ ‖Z l‖ * max 1 (64 * Sc / c lead) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
        _ ≤ ‖Z lead‖ := hexp_ineq
    have hZl_bound : ‖Z l‖ ≤ (c lead / (64 * Sc)) * ‖Z lead‖ := by
      have hpos : 0 < 64 * Sc / c lead := by positivity
      have h1 : ‖Z l‖ ≤ ‖Z lead‖ / (64 * Sc / c lead) := (le_div_iff₀ hpos).mpr hZl_mul
      have h2 : ‖Z lead‖ / (64 * Sc / c lead) = (c lead / (64 * Sc)) * ‖Z lead‖ := by
        field_simp
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hZl_bound (abs_nonneg _)
  have hlater_sum : ‖∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l‖ ≤
      (1 / 64 : ℝ) * (c lead * ‖Z lead‖) := by
    calc
      ‖∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l‖ ≤
          ∑ l ∈ Finset.univ.filter (lead < ·), ‖(c l : ℂ) * Z l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.univ.filter (lead < ·), |c l| * ((c lead / (64 * Sc)) * ‖Z lead‖) :=
          Finset.sum_le_sum hlater_term
      _ ≤ ∑ l : Fin m, |c l| * ((c lead / (64 * Sc)) * ‖Z lead‖) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro l
          exact mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
      _ = Sc * ((c lead / (64 * Sc)) * ‖Z lead‖) := by
          dsimp [Sc]
          rw [Finset.sum_mul]
      _ = (1 / 64 : ℝ) * (c lead * ‖Z lead‖) := by
          have : Sc ≠ 0 := hSc_pos.ne'
          field_simp
  have hsplit : (∑ l : Fin m, (c l : ℂ) * Z l + rem) - (c lead : ℂ) * Z lead =
      (∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l) + rem := by
    rw [sum_leading_split_local_sm c lead hlow Z]
    ring
  change ‖(∑ l : Fin m, (c l : ℂ) * Z l + rem) - (c lead : ℂ) * Z lead‖ ≤
    (1 / 32 : ℝ) * ‖(c lead : ℂ) * Z lead‖
  rw [hsplit, hlead_norm]
  linarith [norm_add_le (∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l) rem,
    hlater_sum, hrem_bound]

private theorem positive_cos_phase_bound_local'_sm {θ : ℝ} (hcos : 0 < Real.cos θ)
    (hbound : |θ| < 3 * Real.pi / 2) : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  constructor
  · by_contra h
    have hθ : θ ≤ -(Real.pi / 2) := le_of_not_gt h
    have hneg : Real.pi / 2 ≤ -θ := by linarith
    have hup : -θ ≤ Real.pi + Real.pi / 2 := by
      have habs := (abs_lt.mp hbound).1
      linarith
    have hn := Real.cos_nonpos_of_pi_div_two_le_of_le hneg hup
    have hp : 0 < Real.cos (-θ) := by simpa only [Real.cos_neg] using hcos
    linarith
  · by_contra h
    have hθ : Real.pi / 2 ≤ θ := le_of_not_gt h
    have hup : θ ≤ Real.pi + Real.pi / 2 := by
      have habs := (abs_lt.mp hbound).2
      linarith
    have hn := Real.cos_nonpos_of_pi_div_two_le_of_le hθ hup
    linarith

private theorem positive_cos_phase_propagates_local'_sm {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc (min a b) (max a b)))
    (hcos : ∀ x ∈ Set.Icc (min a b) (max a b), 0 < Real.cos (f x))
    (ha : f a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    f b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  by_cases hab : a ≤ b
  · have hf' : ContinuousOn f (Set.Icc a b) := by
      simpa [min_eq_left hab, max_eq_right hab] using hf
    have hcos' : ∀ x ∈ Set.Icc a b, 0 < Real.cos (f x) := fun x hx =>
      hcos x (by simpa [min_eq_left hab, max_eq_right hab] using hx)
    constructor
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hf' ⟨le_of_not_gt h, ha.1.le⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_neg, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf' ⟨ha.2.le, le_of_not_gt h⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
  · have hba : b ≤ a := (le_total b a).resolve_right hab
    have hf' : ContinuousOn f (Set.Icc b a) := by
      simpa [min_eq_right hba, max_eq_left hba] using hf
    have hcos' : ∀ x ∈ Set.Icc b a, 0 < Real.cos (f x) := fun x hx =>
      hcos x (by simpa [min_eq_right hba, max_eq_left hba] using hx)
    constructor
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hba hf' ⟨le_of_not_gt h, ha.1.le⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_neg, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hba hf' ⟨ha.2.le, le_of_not_gt h⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx

private theorem atHeight_re_cov_local_sm (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).re = u := by
  simp [atHeight]

private theorem signedHeight_atHeight_cov_local_sm (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private theorem atHeight_signedHeight_cov_local_sm (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [signedHeight, atHeight, lateralSign]

private theorem atHeight_mem_band_iff_cov_local_sm {sign : Bool} (B : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ B.domain ↔ B.start < u ∧ B.lower u < v ∧ v < B.upper u := by
  simp [BandRoom.domain, atHeight_re_cov_local_sm, signedHeight_atHeight_cov_local_sm]

private theorem retained_phase_principal_on_band_sm {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {i kb : Fin m} {z : ℂ} (hik : i ≤ kb)
    (hz : z ∈ (G.room sign i).domain) (herror : G.error.value z.re ≤ (1 / 4 : ℝ)) :
    ((G.determination sign i).logarithm kb z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  let u := z.re
  have hroomstart : (G.room sign i).start < u := hz.1
  have hratekPos : 0 < P.rate kb u :=
    lt_of_lt_of_le (div_pos (by linarith [G.reference_positive sign i kb u hroomstart])
      G.constant_positive) (G.real_rate_bounds sign i kb u hroomstart).1
  have hcosRoom (w : ℂ) (hw : w ∈ (G.room sign i).domain) :
      0 < Real.cos ((G.determination sign i).logarithm kb w).im := by
    have hlog := G.reference_positive sign i kb w.re hw.1
    have hden : 0 < (1 + P.referenceLog kb w.re) ^ G.bufferPower := pow_pos (by linarith) _
    have hnum : 0 < P.scale kb w.re := Real.exp_pos _
    have hre : 0 < ((G.determination sign i).scale kb w).re :=
      (div_pos hnum hden).trans_le (G.retained_buffer sign i kb w hik hw)
    change 0 < (Complex.exp ((G.determination sign i).logarithm kb w)).re at hre
    rw [Complex.exp_re] at hre
    by_contra hcos
    have hnonpos : Real.exp ((G.determination sign i).logarithm kb w).re *
        Real.cos ((G.determination sign i).logarithm kb w).im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (Real.exp_pos ((G.determination sign i).logarithm kb w).re).le (le_of_not_gt hcos)
    linarith
  let gp := (G.room sign i).good u
  have hsmall := (G.room sign i).collar_small u hroomstart
  have hcollar := (G.room sign i).collar_positive u hroomstart
  have hwidth := (G.room sign i).side_positive u hroomstart
  have horder := (G.room sign i).ordered u hroomstart
  have hgoodLower : (G.room sign i).lower u < gp :=
    horder.1.trans (sub_lt_self _ hcollar)
  have hgoodUpper : gp < (G.room sign i).upper u := by
    have h₁ : gp < gp + (G.room sign i).collarWidth u := by linarith
    have h₂ := horder.2.1
    have h₃ : (G.room sign i).side u - (G.room sign i).sideWidth u <
        (G.room sign i).side u + (G.room sign i).sideWidth u := by linarith
    exact h₁.trans (h₂.trans (h₃.trans horder.2.2))
  have hwgood : atHeight sign u gp ∈ (G.room sign i).domain :=
    (atHeight_mem_band_iff_cov_local_sm (G.room sign i) u gp).2 ⟨hroomstart, hgoodLower, hgoodUpper⟩
  let wgood := atHeight sign u gp
  let θi := ((G.determination sign i).logarithm i wgood).im
  have hgoodphase := G.good_phase sign i u hroomstart
  have hθiabs : |θi| < Real.pi / 2 := by
    cases sign with
    | false =>
        have hneg : θi < 0 := by simpa [θi, wgood, gp, lateralSign] using hgoodphase.1
        rw [abs_of_neg hneg]
        simpa [θi, wgood, gp, lateralSign] using hgoodphase.2
    | true =>
        have hpos : 0 < θi := by simpa [θi, wgood, gp, lateralSign] using hgoodphase.1
        rw [abs_of_pos hpos]
        simpa [θi, wgood, gp, lateralSign] using hgoodphase.2
  have hrateiPos : 0 < P.rate i u := G.rates_positive sign i u hroomstart
  have hanglei := G.angular_imaginary sign i i wgood le_rfl hwgood
  have himg : wgood.im = lateralSign sign * gp := by simp [wgood, atHeight]
  have hlateralAbs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  have himgAbs : |wgood.im| = gp := by
    rw [himg, abs_mul, hlateralAbs, one_mul, abs_of_pos hsmall.1]
  have hangleiBound : |θi - wgood.im * P.rate i u| ≤ (1 / 4 : ℝ) * (gp * P.rate i u) := by
    calc
      |θi - wgood.im * P.rate i u| ≤ G.error.value u * |wgood.im| * P.rate i u := by
        simpa [θi, wgood, atHeight, u] using hanglei
      _ = G.error.value u * (gp * P.rate i u) := by rw [himgAbs]; ring
      _ ≤ (1 / 4 : ℝ) * (gp * P.rate i u) :=
        mul_le_mul_of_nonneg_right herror (mul_nonneg hsmall.1.le hrateiPos.le)
  have hprodAbs : |wgood.im * P.rate i u| = gp * P.rate i u := by
    rw [abs_mul, himgAbs, abs_of_pos hrateiPos]
  have htrianglei : gp * P.rate i u ≤ |θi| + |wgood.im * P.rate i u - θi| := by
    calc
      gp * P.rate i u = |wgood.im * P.rate i u| := hprodAbs.symm
      _ = |(wgood.im * P.rate i u - θi) + θi| := by congr 1; ring
      _ ≤ |θi| + |wgood.im * P.rate i u - θi| := by
        simpa [add_comm] using abs_add_le (wgood.im * P.rate i u - θi) θi
  have hdiffi : |wgood.im * P.rate i u - θi| ≤ (1 / 4 : ℝ) * (gp * P.rate i u) := by
    simpa [abs_sub_comm] using hangleiBound
  have hgoodRate : gp * P.rate i u < 2 * Real.pi / 3 := by
    linarith [htrianglei, hdiffi, hθiabs]
  have hrateOrder : P.rate kb u ≤ P.rate i u := by
    rcases eq_or_lt_of_le hik with rfl | hlt
    · exact le_rfl
    · exact (G.real_rate_order sign i i kb u hroomstart hlt).le
  have hgpRatek : gp * P.rate kb u ≤ gp * P.rate i u :=
    mul_le_mul_of_nonneg_left hrateOrder hsmall.1.le
  let f : ℝ → ℝ := fun t => ((G.determination sign i).logarithm kb (atHeight sign u t)).im
  have hanglek := G.angular_imaginary sign i kb wgood hik hwgood
  have hanglekBound : |f gp - wgood.im * P.rate kb u| ≤ (1 / 4 : ℝ) * (gp * P.rate kb u) := by
    calc
      |f gp - wgood.im * P.rate kb u| ≤ G.error.value u * |wgood.im| * P.rate kb u := by
        simpa [f, wgood, atHeight, u] using hanglek
      _ = G.error.value u * (gp * P.rate kb u) := by rw [himgAbs]; ring
      _ ≤ (1 / 4 : ℝ) * (gp * P.rate kb u) :=
        mul_le_mul_of_nonneg_right herror (mul_nonneg hsmall.1.le hratekPos.le)
  have hprodkAbs : |wgood.im * P.rate kb u| = gp * P.rate kb u := by
    rw [abs_mul, himgAbs, abs_of_pos hratekPos]
  have htrianglek : |f gp| ≤ |f gp - wgood.im * P.rate kb u| + |wgood.im * P.rate kb u| := by
    simpa [sub_add_cancel] using abs_add_le (f gp - wgood.im * P.rate kb u) (wgood.im * P.rate kb u)
  have hboundk : |f gp| < 3 * Real.pi / 2 := by
    linarith [htrianglek, hanglekBound, hprodkAbs, hgpRatek, hgoodRate]
  have hphase₀ : f gp ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    positive_cos_phase_bound_local'_sm (hcosRoom _ hwgood) hboundk
  have hanchorBounds := (atHeight_mem_band_iff_cov_local_sm (G.room sign i) u gp).1 hwgood
  let v := signedHeight sign z
  have hzline : atHeight sign u v = z := atHeight_signedHeight_cov_local_sm sign z
  have hzroomline : atHeight sign u v ∈ (G.room sign i).domain := by rw [hzline]; exact hz
  have hzBounds := (atHeight_mem_band_iff_cov_local_sm (G.room sign i) u v).1 hzroomline
  have hpoints : ∀ s ∈ Set.Icc (min gp v) (max gp v),
      atHeight sign u s ∈ (G.room sign i).domain := by
    intro s hs
    exact (atHeight_mem_band_iff_cov_local_sm (G.room sign i) u s).2
      ⟨hroomstart, (lt_min hanchorBounds.2.1 hzBounds.2.1).trans_le hs.1,
        hs.2.trans_lt (max_lt hanchorBounds.2.2 hzBounds.2.2)⟩
  have hlogContinuous : ContinuousOn
      (fun w : ℂ => ((G.determination sign i).logarithm kb w).im)
      ((G.determination sign i).domain) :=
    Complex.continuous_im.continuousOn.comp
      ((G.determination sign i).logarithm_smooth kb).continuousOn
      (fun _ _ => Set.mem_univ _)
  have hlineContinuous : Continuous (fun s : ℝ => atHeight sign u s) := by
    unfold atHeight
    fun_prop
  have hphaseContinuous : ContinuousOn f (Set.Icc (min gp v) (max gp v)) :=
    hlogContinuous.comp hlineContinuous.continuousOn
      (fun s hs => G.domain_inside sign i (hpoints s hs))
  have hcosSlice : ∀ s ∈ Set.Icc (min gp v) (max gp v), 0 < Real.cos (f s) :=
    fun s hs => hcosRoom _ (hpoints s hs)
  have hphaseTarget := positive_cos_phase_propagates_local'_sm hphaseContinuous hcosSlice hphase₀
  change ((G.determination sign i).logarithm kb (atHeight sign u v)).im ∈ _ at hphaseTarget
  rwa [hzline] at hphaseTarget


/-! Copied helper block: cover of the leading ball (private copy). -/
private lemma exp_ge_mul_pow_eventually_smc (q : ℕ) (B : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, B * x ^ q ≤ Real.exp x := by
  have hpow := Real.tendsto_exp_div_pow_atTop q
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (hpow.eventually_ge_atTop B)
  refine ⟨max x₁ 1, le_max_right _ _, fun x hx => ?_⟩
  have hx₁x : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hxpow_pos : 0 < x ^ q := pow_pos (by linarith) q
  exact (le_div_iff₀ hxpow_pos).1 (hx₁ x hx₁x)

private lemma fastClock_growth_smc (a b R₀ T₁ K₁ : ℝ) (p : ℕ)
    (ha : 0 < a) (hb : 0 ≤ b) (hR₀ : 1 ≤ R₀) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x ≥ X,
      T₁ < a * Real.exp x / (1 + x) ^ p - R₀ ∧
        max K₁ 0 * (x + Real.log (b + R₀) + 1) < a * Real.exp x / (1 + x) ^ p - R₀ := by
  let Kplus := max K₁ 0
  let B := ((Kplus + 1) * (2 : ℝ) ^ p) / a
  obtain ⟨x₀, hx₀, hlarge⟩ := exp_ge_mul_pow_eventually_smc (p + 1) B
  let X := max x₀ (max 1 (max (T₁ + R₀ + 1)
    (Kplus * (Real.log (b + R₀) + 1) + R₀ + 1)))
  have hBpos : 0 < B := by dsimp [B, Kplus]; positivity
  have hlog_arg : 0 < b + R₀ := by linarith
  have hlog_nonneg : 0 ≤ Real.log (b + R₀) :=
    Real.log_nonneg (by linarith)
  have hX1 : 1 ≤ X := (le_max_left 1 _).trans (le_max_right x₀ _)
  refine ⟨X, hX1, ?_⟩
  intro x hx
  have hx₀x : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_left 1 _).trans ((le_max_right x₀ _).trans hx)
  have hxt : T₁ + R₀ + 1 ≤ x :=
    ((le_max_left _ _).trans (le_max_right 1 _)).trans ((le_max_right x₀ _).trans hx)
  have hxk : Kplus * (Real.log (b + R₀) + 1) + R₀ + 1 ≤ x :=
    ((le_max_right _ _).trans (le_max_right 1 _)).trans ((le_max_right x₀ _).trans hx)
  have hpow_den : (1 + x) ^ p ≤ (2 * x) ^ p :=
    pow_le_pow_left₀ (by linarith) (by linarith) p
  have hratio : B * (x / (2 : ℝ) ^ p) ≤ Real.exp x / (1 + x) ^ p := by
    apply (le_div_iff₀ (pow_pos (by linarith) p)).2
    have hratio_pow : x / (2 : ℝ) ^ p * (1 + x) ^ p ≤ x ^ (p + 1) := by
      calc
        x / (2 : ℝ) ^ p * (1 + x) ^ p ≤ x / (2 : ℝ) ^ p * (2 * x) ^ p :=
          mul_le_mul_of_nonneg_left hpow_den (div_nonneg (by linarith) (by positivity))
        _ = x ^ (p + 1) := by
          rw [mul_pow]
          field_simp
          <;> ring_nf
    calc
      B * (x / (2 : ℝ) ^ p) * (1 + x) ^ p =
          B * (x / (2 : ℝ) ^ p * (1 + x) ^ p) := by ring
      _ ≤ B * x ^ (p + 1) := mul_le_mul_of_nonneg_left hratio_pow hBpos.le
      _ ≤ Real.exp x := hlarge x hx₀x
  have hlinear : (Kplus + 1) * x ≤ a * (Real.exp x / (1 + x) ^ p) := by
    calc
      (Kplus + 1) * x = a * (B * (x / (2 : ℝ) ^ p)) := by
        dsimp [B]
        field_simp [ha.ne']
        <;> ring_nf
      _ ≤ a * (Real.exp x / (1 + x) ^ p) := mul_le_mul_of_nonneg_left hratio ha.le
  have hlinear' : (Kplus + 1) * x ≤ a * Real.exp x / (1 + x) ^ p := by
    calc
      (Kplus + 1) * x ≤ a * (Real.exp x / (1 + x) ^ p) := hlinear
      _ = a * Real.exp x / (1 + x) ^ p := by ring
  have hbase : (Kplus + 1) * x - R₀ ≤ a * Real.exp x / (1 + x) ^ p - R₀ := by
    linarith
  constructor
  · have hle : T₁ + R₀ + 1 ≤ (Kplus + 1) * x := by
      have hK : 1 ≤ Kplus + 1 := by
        have hKplus : 0 ≤ Kplus := by dsimp [Kplus]; exact le_max_right _ _
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ x by linarith)]
    linarith
  · have hle : Kplus * (x + Real.log (b + R₀) + 1) + R₀ + 1 ≤ (Kplus + 1) * x := by
      have hK : 0 ≤ Kplus := by dsimp [Kplus]; exact le_max_right _ _
      nlinarith [hlog_nonneg]
    linarith

private lemma exists_fast_clock_box_bound_smc {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {Gt : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g Gt) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ w ∈ κ.box, ∀ c : Fin 2,
      ‖((fastChartData A).clock c).value w‖ ≤ R₀ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center κ.radius
  have hK_compact : IsCompact Kset := isCompact_closedBall center κ.radius
  have hK_ord : Kset ⊆ (fastChartData A).ordinaryDomain := by
    intro w hw
    apply κ.ball_inside
    exact Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith [κ.radius_pos]))
  have hbound_c : ∀ c : Fin 2, ∃ Bc : ℝ, ∀ w ∈ Kset,
      ‖((fastChartData A).clock c).value w‖ ≤ Bc := by
    intro c
    have hK_dom : Kset ⊆ ((fastChartData A).clock c).domain := by
      intro w hw
      have hord := hK_ord hw
      fin_cases c
      · exact hord.1.1.2
      · exact hord.1.2
    have hcont : ContinuousOn (fun w => ‖((fastChartData A).clock c).value w‖) Kset :=
      (((fastChartData A).clock c).analytic.continuousOn.mono hK_dom).norm
    obtain ⟨w₀, _, hw₀⟩ := hK_compact.exists_isMaxOn ⟨center, Metric.mem_closedBall_self (le_of_lt κ.radius_pos)⟩ hcont
    exact ⟨‖((fastChartData A).clock c).value w₀‖, fun w hw => hw₀ hw⟩
  obtain ⟨B₀, hB₀⟩ := hbound_c 0
  obtain ⟨B₁, hB₁⟩ := hbound_c 1
  refine ⟨max 1 (max B₀ B₁), le_max_left _ _, fun w hw c => ?_⟩
  have hwK : w ∈ Kset := Metric.ball_subset_closedBall (κ.box_sub hw).2
  fin_cases c
  · exact (hB₀ w hwK).trans ((le_max_left B₀ B₁).trans (le_max_right 1 _))
  · exact (hB₁ w hwK).trans ((le_max_right B₀ B₁).trans (le_max_right 1 _))

private def fastLaterGapComparisons_smc (m : ℕ) (i : Fin m) : List (RateExpression m × ℝ) :=
  ((List.finRange m).filter (fun l => decide (i < l))).map (fun l => (gapExpression i l, 0))

private lemma fastLaterGapComparisons_chart_smc {i : Fin m} :
    ∀ e ∈ fastLaterGapComparisons_smc m i, ChartComparison e := by
  intro e he
  simp only [fastLaterGapComparisons_smc, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and] at he
  obtain ⟨l, hil, rfl⟩ := he
  exact Or.inr ⟨i, l, hil, rfl⟩

private lemma fastReady_laterGaps_smc {P : FreePath F} {i : Fin m}
    {u : ℝ} (h : (⟨fastLaterGapComparisons_smc m i⟩ : RateThreshold m).Ready P u) :
    ∀ l : Fin m, i < l → P.referenceLog l u ≤ P.referenceLog i u := by
  intro l hil
  have hmem : (gapExpression i l, 0) ∈ fastLaterGapComparisons_smc m i := by
    simp only [fastLaterGapComparisons_smc, List.mem_map, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and]
    exact ⟨l, hil, rfl⟩
  have heval := h (gapExpression i l, 0) hmem
  change 0 ≤ P.referenceLog i u + -1 * P.referenceLog l u at heval
  linarith

private lemma fastPrimaryNormBound_smc {R : PacketRequest m n k b}
    (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (i : Fin m) (c : Space m) (hlow : ∀ l, l < i → c l = 0)
    (hji : j ≤ i) (hz : z ∈ (T.geometry.room sign j).domain)
    (herr : T.geometry.error.value z.re ≤ 1)
    (hgap : ∀ l, i < l → T.path.referenceLog l z.re ≤ T.path.referenceLog i z.re) :
    ‖∑ l, (c l : ℂ) * (T.geometry.determination sign j).scale l z‖ ≤
      (∑ l, |c l|) * Real.exp 1 * T.path.scale i z.re := by
  let B := T.geometry.determination sign j
  let x := T.path.referenceLog i z.re
  have hterm : ∀ l : Fin m, ‖(c l : ℂ) * B.scale l z‖ ≤
      |c l| * (Real.exp 1 * T.path.scale i z.re) := by
    intro l
    by_cases hli : l < i
    · simp [hlow l hli]
    · have hil : i ≤ l := le_of_not_gt hli
      have hlog_le : T.path.referenceLog l z.re ≤ x := by
        by_cases hilt : i < l
        · exact hgap l hilt
        · have heq : l = i := Fin.le_antisymm (le_of_not_gt hilt) hil
          subst l
          rfl
      have hangle := T.geometry.angular_real sign j l z (hji.trans hil) hz
      have hre : (B.logarithm l z).re ≤ x + 1 := by
        have h := (abs_le.mp hangle).2
        linarith
      have hscale : ‖B.scale l z‖ ≤ Real.exp 1 * T.path.scale i z.re := by
        calc
          ‖B.scale l z‖ = Real.exp (B.logarithm l z).re := by
            simp [BandDetermination.scale, Complex.norm_exp]
          _ ≤ Real.exp (x + 1) := Real.exp_le_exp.mpr hre
          _ = Real.exp 1 * T.path.scale i z.re := by
            rw [Real.exp_add, FreePath.scale]
            ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hscale (abs_nonneg _)
  calc
    ‖∑ l, (c l : ℂ) * B.scale l z‖ ≤ ∑ l, ‖(c l : ℂ) * B.scale l z‖ := norm_sum_le _ _
    _ ≤ ∑ l, |c l| * (Real.exp 1 * T.path.scale i z.re) := Finset.sum_le_sum (fun l _ => hterm l)
    _ = (∑ l, |c l|) * (Real.exp 1 * T.path.scale i z.re) := by
      rw [Finset.sum_mul]
    _ = (∑ l, |c l|) * Real.exp 1 * T.path.scale i z.re := by ring

private lemma fastClock_growth_conclusion_smc (q : ℂ) (T₁ K₁ x b R₀ : ℝ)
    (hbound : max T₁ 1 < q.re) (hx : 0 ≤ x) (hb : 0 ≤ b) (hR₀ : 1 ≤ R₀)
    (hnorm : ‖q‖ ≤ b * Real.exp x + R₀)
    (hlarge : max K₁ 0 * (x + Real.log (b + R₀) + 1) < q.re) :
    T₁ < q.re ∧ K₁ * (Real.log ‖q‖ + 1) < q.re := by
  have hqnorm_one : 1 < ‖q‖ := by
    calc
      1 < q.re := lt_of_le_of_lt (le_max_right _ _) hbound
      _ ≤ |q.re| := le_abs_self _
      _ ≤ ‖q‖ := Complex.abs_re_le_norm q
  have hnorm_pos : 0 < ‖q‖ := by linarith
  have hlog_pos : 0 < Real.log ‖q‖ := Real.log_pos hqnorm_one
  have hexp_one : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr hx
  have hfactor_pos : 0 < b + R₀ := by linarith
  have hfactor : ‖q‖ ≤ (b + R₀) * Real.exp x := by
    have hR₀_nonneg : 0 ≤ R₀ := by linarith
    have hR₀_mul : R₀ ≤ R₀ * Real.exp x := by
      calc
        R₀ = R₀ * 1 := by ring
        _ ≤ R₀ * Real.exp x := mul_le_mul_of_nonneg_left hexp_one hR₀_nonneg
    calc
      ‖q‖ ≤ b * Real.exp x + R₀ := hnorm
      _ ≤ b * Real.exp x + R₀ * Real.exp x := add_le_add (le_rfl) hR₀_mul
      _ = (b + R₀) * Real.exp x := by ring
  have hlog : Real.log ‖q‖ ≤ x + Real.log (b + R₀) := by
    calc
      Real.log ‖q‖ ≤ Real.log ((b + R₀) * Real.exp x) :=
        Real.log_le_log hnorm_pos hfactor
      _ = x + Real.log (b + R₀) := by
        rw [Real.log_mul (ne_of_gt hfactor_pos) (ne_of_gt (Real.exp_pos x)), Real.log_exp]
        ring
  have hlog_add : 0 < Real.log ‖q‖ + 1 := by linarith
  have hmul₁ : K₁ * (Real.log ‖q‖ + 1) ≤ max K₁ 0 * (Real.log ‖q‖ + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_add.le
  have hmul₂ : max K₁ 0 * (Real.log ‖q‖ + 1) ≤
      max K₁ 0 * (x + Real.log (b + R₀) + 1) := by
    apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
    linarith
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hbound,
    lt_of_le_of_lt (hmul₁.trans hmul₂) hlarge⟩

private lemma fastClockSideWeight_smc {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (c : Fin 2) :
    4 * ∑ l : Fin m, |if l = g.leadingNode c then 0
      else g.clockRow c l / g.clockRow c (g.leadingNode c)| ≤ fastExtraWeight g := by
  classical
  fin_cases c
  · let s : FastSlotIndex g := ⟨.charge, trivial⟩
    have hexp : ∀ l : Fin m,
        fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l = g.clockRow 0 l := by
      intro l
      simp [s, fastSlotExponent, fastChargeWeight, MixedUnbalancedGeometry.clockRow]
    have hterm : ∀ l : Fin m,
        |if l = g.leadingNode 0 then 0 else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤
          ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
      intro l
      have hle : |if l = g.leadingNode 0 then 0 else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 (g.leadingNode 0)| := by
        rw [hexp l, hexp (g.leadingNode 0)]
        split_ifs
        · rw [abs_zero]
          positivity
        · rw [abs_div]
      exact hle.trans (Finset.single_le_sum
        (f := fun l' : Fin m =>
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
        (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ _))
    have hsum :
        (∑ l : Fin m, |if l = g.leadingNode 0 then 0
          else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)|) ≤
          ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| :=
      Finset.sum_le_sum (fun l _ => hterm l)
    have hslots :
        (∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|) ≤
          ∑ s' : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'| :=
      Finset.single_le_sum
        (f := fun s' : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'|)
        (fun s' _ => Finset.sum_nonneg fun l _ =>
          Finset.sum_nonneg fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ s)
    unfold fastExtraWeight
    exact mul_le_mul_of_nonneg_left (hsum.trans hslots) (by norm_num)
  · let s : FastSlotIndex g := ⟨.shift, trivial⟩
    have hω : (fastOmega S : ℝ) ≠ 0 := (fastOmega_pos S).ne'
    have hexp : ∀ l : Fin m,
        fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l =
          (fastOmega S : ℝ) * g.clockRow 1 l := by
      intro l
      simp [s, fastSlotExponent, MixedUnbalancedGeometry.clockRow, otherMixedClock]
    have hterm : ∀ l : Fin m,
        |if l = g.leadingNode 1 then 0 else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤
          ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
      intro l
      have hle : |if l = g.leadingNode 1 then 0 else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 (g.leadingNode 1)| := by
        rw [hexp l, hexp (g.leadingNode 1)]
        split_ifs
        · rw [abs_zero]
          positivity
        · rw [abs_div, abs_mul, abs_mul]
          have hr : |g.clockRow 1 (g.leadingNode 1)| ≠ 0 := abs_ne_zero.mpr (g.leading_pos 1).ne'
          have hw : |(fastOmega S : ℝ)| ≠ 0 := abs_ne_zero.mpr hω
          field_simp [hr, hw] <;> nlinarith
      exact hle.trans (Finset.single_le_sum
        (f := fun l' : Fin m =>
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
        (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ _))
    have hsum :
        (∑ l : Fin m, |if l = g.leadingNode 1 then 0
          else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)|) ≤
          ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| :=
      Finset.sum_le_sum (fun l _ => hterm l)
    have hslots :
        (∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|) ≤
          ∑ s' : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'| :=
      Finset.single_le_sum
        (f := fun s' : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'|)
        (fun s' _ => Finset.sum_nonneg fun l _ =>
          Finset.sum_nonneg fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ s)
    unfold fastExtraWeight
    exact mul_le_mul_of_nonneg_left (hsum.trans hslots) (by norm_num)

/- Proof sketch. As `layerClock_sector` (`OneRateLayers/Pending/LayerClockSector.lean`), once for each clock. Ordinary part:
`complexOrdinaryPart (T.input z) = T.ordinary.value z ∈ κ.box ⊆ ball germ κ.radius` (`PacketTest.input`, `Fin.append_left`, `κ.box_sub`).
Clock `j ∈ {0, 1}`: `∑ l, c_l Z_l + Y.clock.value (ordinary)` with `c = (A.primary (g.primaryIndex j)).coefficient` (`g.primary_eq`),
leading node `i_j = g.leadingNode j ≥ g.leadingNode 0 ≥` the band `j`, leading coefficient `> 0` (`g.leading_pos`); take `H₁` from
`chart_primary_dominance` for both primaries, then thresholds on the logarithm of `i_j` and on the smallest node (`ε.tends_zero`) as in
`layerClock_sector`: `Re clock_j ≥ (A_j/2) Re Z_{i_j} - K₀ ≥ (A_j/2) e^{L_{i_j}} / (1 + L_{i_j})^p - K₀` (retained buffer) and
`‖clock_0‖ ≤ (Σ |c_l|) e · e^{L_{i_0}} + K₀`, which give `Re > T₁` and `Re clock_0 > K₁ (log ‖clock_0‖ + 1)` once `L_{i_j}` is large. The
remainder bound `K₀` comes from the clock extensions on the closed doubled chart ball (`κ.ball_inside`, compactness). -/

/-- Up to the leading band, far room points of chart-room tests map to clocks with large real parts and the polygon offset room.
Source: `08-mixed.tex:100–127,209–305`. -/
private theorem fastCentral_cover_clocks_smc {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {Gt : MixedTreeCoefficients S} (κ : MixedSmallConstants g Gt) (T₁ K₁ : ℝ) :
    ∀ (W : PacketRequest m n k b),
      2 + fastExtraWeight g ≤ W.minimumSideWeight →
        ∀ (M : ℝ) (p : ℕ) (ε : VanishingModulus),
          ∃ (H : RateThreshold m),
            (∀ e ∈ H.comparisons, ChartComparison e) ∧
              ∀ (T : PacketTest F n b W),
                (∀ (sign : Bool) (j : Fin m), ∀ z ∈ (T.geometry.room sign j).domain, T.ordinary.value z ∈ κ.box) →
                  ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                    T.geometry.constant ≤ M →
                      T.geometry.bufferPower ≤ p →
                        T.geometry.polylogPower ≤ p →
                          (∀ (u : ℝ), T.geometry.error.value u ≤ ε.value u) →
                            ∀ (sign : Bool) (j : Fin m) (z : ℂ),
                              j ≤ g.leadingNode 0 →
                                z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
                                  complexOrdinaryPart (T.input z) ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius ∧
                                    T₁ < ((fastChartData A).point (T.input z)).1.2.re ∧
                                    T₁ < ((fastChartData A).point (T.input z)).1.1.re ∧
                                    K₁ * (Real.log ‖((fastChartData A).point (T.input z)).1.2‖ + 1) <
                                      ((fastChartData A).point (T.input z)).1.2.re := by
  intro W hW M p ε
  let i₁ : Fin m := g.leadingNode 0
  let i₀ : Fin m := g.leadingNode 1
  let c₀ : Space m := g.clockRow 1
  let c₁ : Space m := g.clockRow 0
  let A₀ : ℝ := c₀ i₀
  let A₁ : ℝ := c₁ i₁
  have hpos₀ : 0 < A₀ := g.leading_pos 1
  have hpos₁ : 0 < A₁ := g.leading_pos 0
  have hlow₀ : ∀ l, l < i₀ → c₀ l = 0 := g.leading_before 1
  have hlow₁ : ∀ l, l < i₁ → c₁ l = 0 := g.leading_before 0
  have hi₁₀ : i₁ < i₀ := by
    simpa [i₁, i₀, otherMixedClock] using g.dominant_earlier
  have hm : 0 < m := Nat.zero_lt_of_lt i₁.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨R₀, hR₀, hclock_bound⟩ := exists_fast_clock_box_bound_smc κ
  let b₀ : ℝ := (∑ l : Fin m, |c₀ l|) * Real.exp 1
  let b₁ : ℝ := (∑ l : Fin m, |c₁ l|) * Real.exp 1
  have hb₀ : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have hb₁ : 0 ≤ b₁ := by dsimp [b₁]; positivity
  obtain ⟨x₀, hx₀, hgrowth₀⟩ := fastClock_growth_smc (A₀ / 2) b₀ R₀ (max T₁ 1) K₁ p
    (by positivity) hb₀ hR₀
  obtain ⟨x₁, hx₁, hgrowth₁⟩ := fastClock_growth_smc (A₁ / 2) b₁ R₀ (max T₁ 1) K₁ p
    (by positivity) hb₁ hR₀
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, ∀ u ≥ u₁, ε.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds zero_lt_one))
  obtain ⟨H₀, hH₀, hdom₀⟩ :=
    chart_primary_dominance (C := D) c₀ i₀ hpos₀ hlow₀ M p ε
  obtain ⟨H₁, hH₁, hdom₁⟩ :=
    chart_primary_dominance (C := D) c₁ i₁ hpos₁ hlow₁ M p ε
  let Hlogs : RateThreshold m :=
    ⟨[(.logarithm i₀, x₀), (.logarithm i₁, x₁), (.logarithm last, Real.exp u₁)]⟩
  let Hgap₀ : RateThreshold m := ⟨fastLaterGapComparisons_smc m i₀⟩
  let Hgap₁ : RateThreshold m := ⟨fastLaterGapComparisons_smc m i₁⟩
  let H : RateThreshold m :=
    thresholdJoin H₀ (thresholdJoin H₁ (thresholdJoin Hlogs (thresholdJoin Hgap₀ Hgap₁)))
  have hHlogs : ∀ e ∈ Hlogs.comparisons, ChartComparison e := by
    intro e he
    simp only [Hlogs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl ⟨i₀, rfl⟩
    · exact Or.inl ⟨i₁, rfl⟩
    · exact Or.inl ⟨last, rfl⟩
  have hHchart : ∀ e ∈ H.comparisons, ChartComparison e := by
    exact thresholdJoin_comparisons hH₀
      (thresholdJoin_comparisons hH₁
        (thresholdJoin_comparisons hHlogs
          (thresholdJoin_comparisons fastLaterGapComparisons_chart_smc fastLaterGapComparisons_chart_smc)))
  refine ⟨H, hHchart, ?_⟩
  intro T hbox hrooms hM hbuf hpoly herr sign j z hji hz hr
  let G := T.geometry
  let B := G.determination sign j
  let u := z.re
  have hji₀ : j ≤ i₀ := hji.trans hi₁₀.le
  simp only [H, ready_thresholdJoin] at hr
  rcases hr with ⟨hr₀, hr₁, hrlogs, hrgap₀, hrgap₁⟩
  have hroomstart : (G.room sign j).start < u := hz.1
  have hstart : T.path.start < u := by
    have hcommon : G.commonStart < u := by
      rw [← G.common_start sign j]
      exact hroomstart
    exact lt_of_le_of_lt G.path_start hcommon
  have hready_x₀ : x₀ ≤ T.path.referenceLog i₀ u :=
    hrlogs (.logarithm i₀, x₀) (by simp [Hlogs])
  have hready_x₁ : x₁ ≤ T.path.referenceLog i₁ u :=
    hrlogs (.logarithm i₁, x₁) (by simp [Hlogs])
  have hready_last : Real.exp u₁ ≤ T.path.referenceLog last u :=
    hrlogs (.logarithm last, Real.exp u₁) (by simp [Hlogs])
  have hlast : T.path.smallestNode = last := by
    apply Fin.ext
    simp only [last]
    have hs := T.path.smallest_last
    omega
  rw [← hlast, T.path.smallest_log u hstart, Real.exp_le_exp] at hready_last
  have hu₁_le : u₁ ≤ u := hready_last
  have herr_one : G.error.value u ≤ 1 := (herr u).trans (hu₁ u hu₁_le)
  have hgap₀ : ∀ l, i₀ < l → T.path.referenceLog l u ≤ T.path.referenceLog i₀ u :=
    fastReady_laterGaps_smc hrgap₀
  have hgap₁ : ∀ l, i₁ < l → T.path.referenceLog l u ≤ T.path.referenceLog i₁ u :=
    fastReady_laterGaps_smc hrgap₁
  have hside₀ : 2 + 4 * ∑ l : Fin m, |if l = i₀ then 0 else c₀ l / c₀ i₀| ≤ G.sideWeight := by
    have hratio := fastClockSideWeight_smc g 1
    unfold c₀ i₀
    have h0 :
        2 + 4 * ∑ l : Fin m,
          |if l = g.leadingNode 1 then 0 else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤
          2 + fastExtraWeight g := by linarith
    exact h0.trans (hW.trans T.side_weight_guard)
  have hside₁ : 2 + 4 * ∑ l : Fin m, |if l = i₁ then 0 else c₁ l / c₁ i₁| ≤ G.sideWeight := by
    have hratio := fastClockSideWeight_smc g 0
    unfold c₁ i₁
    have h1 :
        2 + 4 * ∑ l : Fin m,
          |if l = g.leadingNode 0 then 0 else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤
          2 + fastExtraWeight g := by linarith
    exact h1.trans (hW.trans T.side_weight_guard)
  have hdom₀' := hdom₀ ((fastExtension D).restrict κ.radius κ.radius_pos) T hrooms hside₀ hM
    hbuf hpoly herr sign j z hji₀ hz hr₀
  have hdom₁' := hdom₁ ((fastExtension D).restrict κ.radius κ.radius_pos) T hrooms hside₁ hM
    hbuf hpoly herr sign j z hji hz hr₁
  have hbg : ∀ l, B.background z l = (fastExtension D).background (T.ordinary.value z) l :=
    hrooms.1 sign j z hz
  have hscales : ∀ l, flagScales (fastExtension D) (T.input z) l = B.scale l z :=
    fun l => flagScales_input_eq_scale (fastExtension D) T hz hbg l
  have hord_input : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext q
    dsimp [complexOrdinaryPart, PacketTest.input]
    exact Fin.append_left _ _ q
  let q₀ : ℂ := ((fastChartData A).point (T.input z)).1.2
  let q₁ : ℂ := ((fastChartData A).point (T.input z)).1.1
  let rem₀ : ℂ := ((fastChartData A).clock 1).value (T.ordinary.value z)
  let rem₁ : ℂ := ((fastChartData A).clock 0).value (T.ordinary.value z)
  let S₀ : ℂ := ∑ l : Fin m, (c₀ l : ℂ) * B.scale l z
  let S₁ : ℂ := ∑ l : Fin m, (c₁ l : ℂ) * B.scale l z
  have hq₀ : q₀ = S₀ + rem₀ := by
    dsimp [q₀, S₀, MixedChartData.point, flagComplexClock, rem₀]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 1, hscales l]
    rfl
  have hq₁ : q₁ = S₁ + rem₁ := by
    dsimp [q₁, S₁, MixedChartData.point, flagComplexClock, rem₁]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 0, hscales l]
    rfl
  have hwbox : T.ordinary.value z ∈ κ.box := hbox sign j z hz
  have hrem₀_norm : ‖rem₀‖ ≤ R₀ := hclock_bound _ hwbox 1
  have hrem₁_norm : ‖rem₁‖ ≤ R₀ := hclock_bound _ hwbox 0
  let xval₀ := T.path.referenceLog i₀ u
  let xval₁ := T.path.referenceLog i₁ u
  have hxval₀ : 1 ≤ xval₀ := hx₀.trans hready_x₀
  have hxval₁ : 1 ≤ xval₁ := hx₁.trans hready_x₁
  have hpow₀ : (1 + xval₀) ^ G.bufferPower ≤ (1 + xval₀) ^ p :=
    pow_le_pow_right₀ (by linarith) hbuf
  have hpow₁ : (1 + xval₁) ^ G.bufferPower ≤ (1 + xval₁) ^ p :=
    pow_le_pow_right₀ (by linarith) hbuf
  have hscale₀ : Real.exp xval₀ / (1 + xval₀) ^ p ≤ (B.scale i₀ z).re := by
    have hbuf₀ := G.retained_buffer sign j i₀ z hji₀ hz
    have hquot := div_le_div_of_nonneg_left (Real.exp_pos xval₀).le
      (pow_pos (by linarith) _) hpow₀
    have hscale_eq : T.path.scale i₀ u = Real.exp xval₀ := rfl
    rw [hscale_eq] at hbuf₀
    exact hquot.trans hbuf₀
  have hscale₁ : Real.exp xval₁ / (1 + xval₁) ^ p ≤ (B.scale i₁ z).re := by
    have hbuf₁ := G.retained_buffer sign j i₁ z hji hz
    have hquot := div_le_div_of_nonneg_left (Real.exp_pos xval₁).le
      (pow_pos (by linarith) _) hpow₁
    have hscale_eq : T.path.scale i₁ u = Real.exp xval₁ := rfl
    rw [hscale_eq] at hbuf₁
    exact hquot.trans hbuf₁
  have hsum₀_re : (A₀ / 2) * (Real.exp xval₀ / (1 + xval₀) ^ p) ≤ S₀.re := by
    have h1 := mul_le_mul_of_nonneg_left hscale₀ (by positivity : 0 ≤ A₀ / 2)
    exact h1.trans hdom₀'
  have hsum₁_re : (A₁ / 2) * (Real.exp xval₁ / (1 + xval₁) ^ p) ≤ S₁.re := by
    have h1 := mul_le_mul_of_nonneg_left hscale₁ (by positivity : 0 ≤ A₁ / 2)
    exact h1.trans hdom₁'
  have hrem₀_re : -R₀ ≤ rem₀.re :=
    (abs_le.mp ((Complex.abs_re_le_norm rem₀).trans hrem₀_norm)).1
  have hrem₁_re : -R₀ ≤ rem₁.re :=
    (abs_le.mp ((Complex.abs_re_le_norm rem₁).trans hrem₁_norm)).1
  have hq₀_re : (A₀ / 2) * (Real.exp xval₀ / (1 + xval₀) ^ p) - R₀ ≤ q₀.re := by
    rw [hq₀, Complex.add_re]
    linarith
  have hq₁_re : (A₁ / 2) * (Real.exp xval₁ / (1 + xval₁) ^ p) - R₀ ≤ q₁.re := by
    rw [hq₁, Complex.add_re]
    linarith
  have hS₀_norm : ‖S₀‖ ≤ b₀ * Real.exp xval₀ := by
    have h := fastPrimaryNormBound_smc T i₀ c₀ hlow₀ hji₀ hz herr_one hgap₀
    simpa [S₀, b₀, FreePath.scale] using h
  have hS₁_norm : ‖S₁‖ ≤ b₁ * Real.exp xval₁ := by
    have h := fastPrimaryNormBound_smc T i₁ c₁ hlow₁ hji hz herr_one hgap₁
    simpa [S₁, b₁, FreePath.scale] using h
  have hq₀_norm : ‖q₀‖ ≤ b₀ * Real.exp xval₀ + R₀ := by
    rw [hq₀]
    calc
      ‖S₀ + rem₀‖ ≤ ‖S₀‖ + ‖rem₀‖ := norm_add_le _ _
      _ ≤ b₀ * Real.exp xval₀ + R₀ := add_le_add hS₀_norm hrem₀_norm
  have hq₁_norm : ‖q₁‖ ≤ b₁ * Real.exp xval₁ + R₀ := by
    rw [hq₁]
    calc
      ‖S₁ + rem₁‖ ≤ ‖S₁‖ + ‖rem₁‖ := norm_add_le _ _
      _ ≤ b₁ * Real.exp xval₁ + R₀ := add_le_add hS₁_norm hrem₁_norm
  have hgrowth₀_re := (hgrowth₀ xval₀ hready_x₀).1
  have hgrowth₁_re := (hgrowth₁ xval₁ hready_x₁).1
  have hq₀_growth_bound :
      (A₀ / 2) * Real.exp xval₀ / (1 + xval₀) ^ p - R₀ ≤ q₀.re := by
    have h := hq₀_re
    rw [← mul_div_assoc] at h
    exact h
  have hq₁_growth_bound :
      (A₁ / 2) * Real.exp xval₁ / (1 + xval₁) ^ p - R₀ ≤ q₁.re := by
    have h := hq₁_re
    rw [← mul_div_assoc] at h
    exact h
  have hlarge₀ := (hgrowth₀ xval₀ hready_x₀).2.trans_le hq₀_growth_bound
  have hlarge₁ := (hgrowth₁ xval₁ hready_x₁).2.trans_le hq₁_growth_bound
  have hfinish₀ := fastClock_growth_conclusion_smc q₀ T₁ K₁ xval₀ b₀ R₀
    (lt_of_lt_of_le hgrowth₀_re hq₀_growth_bound) (by linarith) hb₀ hR₀ hq₀_norm hlarge₀
  have hfinish₁ := fastClock_growth_conclusion_smc q₁ T₁ K₁ xval₁ b₁ R₀
    (lt_of_lt_of_le hgrowth₁_re hq₁_growth_bound) (by linarith) hb₁ hR₀ hq₁_norm hlarge₁
  refine ⟨?_, hfinish₀.1, hfinish₁.1, hfinish₀.2⟩
  rw [hord_input]
  exact (κ.box_sub hwbox).2



/-! ### Helpers for the sign argument at the fringe -/

private theorem exp_neg_threshold_le {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (-(1 + Real.log (max 1 (1 / δ)))) ≤ δ := by
  have hM : 1 / δ ≤ max 1 (1 / δ) := le_max_right _ _
  have hMpos : 0 < max 1 (1 / δ) := lt_of_lt_of_le (by positivity) hM
  have h1 : Real.exp (-(1 + Real.log (max 1 (1 / δ)))) ≤ (max 1 (1 / δ))⁻¹ := by
    rw [show -(1 + Real.log (max 1 (1 / δ))) = -Real.log (max 1 (1 / δ)) + (-1) by ring,
      Real.exp_add, Real.exp_neg (Real.log (max 1 (1 / δ))), Real.exp_log hMpos]
    have hexp1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    exact mul_le_of_le_one_right (inv_nonneg.mpr hMpos.le) hexp1
  have h2 : (max 1 (1 / δ))⁻¹ ≤ δ := by
    have := inv_anti₀ (by positivity : (0:ℝ) < 1 / δ) hM
    simpa using this
  exact h1.trans h2

private theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have hA : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hB : -(1 / 2 : ℝ) + 1 ≤ Real.exp (-(1 / 2)) := Real.add_one_le_exp _
  have hpos := Real.exp_pos (1 / 2)
  nlinarith [mul_le_mul_of_nonneg_left hB hpos.le]

private theorem sign_mul_im_exp {s : ℝ} (hs : s = 1 ∨ s = -1) (w : ℂ) :
    s * (Complex.exp w).im = Real.exp w.re * Real.sin (s * w.im) := by
  rw [Complex.exp_im]
  rcases hs with rfl | rfl
  · simp only [one_mul]
  · simp only [neg_one_mul, Real.sin_neg]; ring

private theorem abs_sin_le_abs_of_lt {x : ℝ} (hx : |x| < Real.pi / 2) :
    |Real.sin x| ≤ |x| := by
  have key : ∀ y : ℝ, 0 ≤ y → y < Real.pi / 2 → |Real.sin y| ≤ y := by
    intro y h0 hy
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))]
    rcases h0.eq_or_lt with h | h
    · subst h; simp
    · exact (Real.sin_lt h).le
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx ⊢
    exact key x h0 hx
  · rw [abs_of_nonpos h0] at hx ⊢
    have h1 : |Real.sin x| = |Real.sin (-x)| := by rw [Real.sin_neg, abs_neg]
    rw [h1]
    exact key (-x) (by linarith) (by linarith)

private theorem half_le_sin_of_cos_le {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x < Real.pi / 2)
    (hcos : Real.cos x ≤ 1 / 4) : 1 / 2 ≤ Real.sin x := by
  have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxπ.le⟩
  have h1 := Real.sin_sq_add_cos_sq x
  nlinarith

/-- The phase of a band with `s v > 0`: the signed phase `s θ` is at least `(3/4) |v| Λ` and positive. -/
private theorem phase_sign_bound {s v θ Λ e : ℝ} (hs : s = 1 ∨ s = -1) (hsv : 0 < s * v) (hΛ : 0 < Λ)
    (he0 : 0 ≤ e) (he : e ≤ 1 / 4) (h : |θ - v * Λ| ≤ e * |v| * Λ) :
    (3 / 4) * |v| * Λ ≤ s * θ ∧ 0 < s * θ ∧ |v| = s * v := by
  have hvs : |v| = s * v := by
    rcases hs with rfl | rfl
    · rw [one_mul] at hsv ⊢; exact abs_of_pos hsv
    · have hv : v < 0 := by linarith
      rw [abs_of_neg hv]; ring
  have hab : |s * θ - s * v * Λ| ≤ e * |v| * Λ := by
    have hsplit : s * θ - s * v * Λ = s * (θ - v * Λ) := by ring
    rw [hsplit, abs_mul]
    rcases hs with rfl | rfl
    · simpa using h
    · simpa [abs_neg] using h
  have hpos : 0 ≤ |v| * Λ := by positivity
  have h1 : e * |v| * Λ ≤ (1 / 4) * |v| * Λ := by
    nlinarith [mul_le_mul_of_nonneg_right he hpos]
  have hlow := (abs_le.mp hab).1
  have h2 : s * v * Λ = |v| * Λ := by rw [hvs]
  have hmain : (3 / 4) * |v| * Λ ≤ s * θ := by nlinarith
  have hvpos : 0 < |v| := by rw [hvs]; exact hsv
  refine ⟨hmain, ?_, hvs⟩
  have : 0 < (3 / 4) * |v| * Λ := by positivity
  linarith

/-- The absolute value of the imaginary part of a finite sum of real multiples of complex numbers. -/
private theorem abs_im_sum_ofReal_mul_le {m : ℕ} (s : Finset (Fin m)) (c : Fin m → ℝ) (Z : Fin m → ℂ) :
    |(∑ l ∈ s, (c l : ℂ) * Z l).im| ≤ ∑ l ∈ s, |c l| * |(Z l).im| := by
  rw [Complex.im_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
  rw [abs_mul]

/-- At far ready fringe points of the band of the leading node of `L`, the clocks satisfy `Re (W conj L) ≥ -‖L‖/8`, when
the ordinary part of `W` has imaginary part at most `1/8` on the box. Source: `08-mixed.tex:100–160,261–290`. -/
theorem small_polygon_margin {G : MixedTreeCoefficients S} {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G)
    (hIm : ∀ w ∈ κ.box, |(((fastChartData A).clock 1).value w).im| ≤ 1 / 8) :
    ∀ (W : PacketRequest m n k b),
      2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight →
        ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus),
          ∃ (H : RateThreshold m),
            (∀ e ∈ H.comparisons, ChartComparison e) ∧
              ∀ (T : PacketTest F n b W),
                (∀ (sign : Bool) (j : Fin m), ∀ z ∈ (T.geometry.room sign j).domain, T.ordinary.value z ∈ κ.box) →
                  ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                    T.geometry.constant ≤ M →
                      T.geometry.bufferPower ≤ pw →
                        T.geometry.polylogPower ≤ pw →
                          (∀ (u : ℝ), T.geometry.error.value u ≤ εm.value u) →
                            ∀ (sign : Bool), ∀ z ∈ (T.geometry.room sign (g.leadingNode 0)).fringe,
                              H.Ready T.path z.re →
                                -(‖((fastChartData A).point (T.input z)).1.1‖ / 8) ≤ (((fastChartData A).point (T.input z)).1.2 * (starRingEnd ℂ) ((fastChartData A).point (T.input z)).1.1).re := by
  intro W hW M pw εm
  have hWf : 2 + fastExtraWeight g ≤ W.minimumSideWeight := by
    linarith [smallSlopeWeight_nonneg g]
  obtain ⟨H₁, hH₁c, hH₁⟩ := fastCentral_cover_clocks_smc g κ 0 0 W hWf M pw εm
  let i : Fin m := g.leadingNode 0
  let nn : Fin m := g.leadingNode 1
  have hi_lt_n : i < nn := by simpa [i, nn, otherMixedClock] using g.dominant_earlier
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  let cL : Space m := g.clockRow 0
  let cW : Space m := g.clockRow 1
  have hAL : 0 < cL i := g.leading_pos 0
  have hAW : 0 < cW nn := g.leading_pos 1
  have hlowL : ∀ l, l < i → cL l = 0 := g.leading_before 0
  have hlowW : ∀ l, l < nn → cW l = 0 := g.leading_before 1
  obtain ⟨R₀, hR₀1, hR₀⟩ := exists_clock_box_bound_local_sm κ
  let E' : ℝ := max (W.maximumJoinEpsilon i) 1
  have hE'1 : 1 ≤ E' := le_max_right _ _
  let M' : ℝ := max M 1
  have hM'1 : 1 ≤ M' := le_max_right M 1
  let Sl : ℝ := ∑ q : Fin m, |cL q|
  let Sw : ℝ := ∑ q : Fin m, |cW q|
  have hSl : 0 ≤ Sl := Finset.sum_nonneg (fun q _ => abs_nonneg _)
  have hSw : 0 ≤ Sw := Finset.sum_nonneg (fun q _ => abs_nonneg _)
  let δL : ℝ := cL i / (16 * Sl + 1)
  let δW : ℝ := (2 / Real.pi) * (3 / 4) * cW nn / (5 * Sw + 1)
  have hδL : 0 < δL := div_pos hAL (by linarith)
  have hX : 0 < (2 / Real.pi) * (3 / 4) * cW nn := mul_pos (by positivity) hAW
  have hδW : 0 < δW := div_pos hX (by linarith)
  have hδLeq : δL * (16 * Sl + 1) = cL i := div_mul_cancel₀ _ (by linarith)
  have hδWeq : δW * (5 * Sw + 1) = (2 / Real.pi) * (3 / 4) * cW nn := div_mul_cancel₀ _ (by linarith)
  let gL : ℝ := 1 + Real.log (max 1 (1 / δL))
  let gW : ℝ := 1 + Real.log (max 1 (1 / δW))
  have hexpL : Real.exp (-gL) ≤ δL := exp_neg_threshold_le hδL
  have hexpW : Real.exp (-gW) ≤ δW := exp_neg_threshold_le hδW
  let xi : ℝ := max (1 / 4 + Real.log (max 1 (4 * R₀ / cL i))) (8 * E' * M')
  have hvanish : ∀ᶠ u : ℝ in Filter.atTop, εm.value u < 1 / 4 :=
    εm.tends_zero.eventually (isOpen_Iio.mem_nhds (by norm_num : (0:ℝ) < 1 / 4))
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 hvanish
  let H_gL : RateThreshold m := ⟨laterGapComparisons_local_sm m i gL⟩
  let H_gW : RateThreshold m := ⟨laterGapComparisons_local_sm m nn gW⟩
  let H_logs : RateThreshold m :=
    ⟨[(RateExpression.logarithm last, Real.exp u₀), (RateExpression.logarithm i, xi)]⟩
  have hH_logs_chart : ∀ e ∈ H_logs.comparisons, ChartComparison e := by
    intro e he
    simp only [H_logs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨last, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
  refine ⟨thresholdJoin H₁ (thresholdJoin H_gL (thresholdJoin H_gW H_logs)), ?_, ?_⟩
  · exact thresholdJoin_comparisons hH₁c (thresholdJoin_comparisons laterGapComparisons_chart_local_sm
      (thresholdJoin_comparisons laterGapComparisons_chart_local_sm hH_logs_chart))
  intro T hbox hrooms hM hbuf hpoly herr sign z hzf hready
  simp only [ready_thresholdJoin] at hready
  rcases hready with ⟨hr₁, hr_gL, hr_gW, hr_logs⟩
  have hz : z ∈ (T.geometry.room sign i).domain :=
    (BandRoom.fringe_subset_belowSide _).trans (BandRoom.belowSide_subset_domain _) hzf
  obtain ⟨-, hWre, hLre, -⟩ := hH₁ T hbox hrooms hM hbuf hpoly herr sign i z le_rfl hz hr₁
  let G := T.geometry
  let B := G.determination sign i
  have hroomstart : (G.room sign i).start < z.re := hz.1
  have hcommon : G.commonStart < z.re := by
    rw [← G.common_start sign i]; exact hroomstart
  have hpathstart : T.path.start < z.re := lt_of_le_of_lt G.path_start hcommon
  have hready_last : Real.exp u₀ ≤ T.path.referenceLog last z.re :=
    hr_logs (RateExpression.logarithm last, Real.exp u₀) (by simp [H_logs])
  have hlast_eq : T.path.smallestNode = last := by
    apply Fin.ext
    have := T.path.smallest_last
    dsimp [last]
    omega
  rw [← hlast_eq, T.path.smallest_log z.re hpathstart] at hready_last
  have hu₀_le : u₀ ≤ z.re := Real.exp_le_exp.mp hready_last
  have herror_quarter : G.error.value z.re ≤ 1 / 4 := (herr z.re).trans (hu₀ z.re hu₀_le).le
  have herr0 : 0 ≤ G.error.value z.re := G.error.nonnegative _
  have hxi_i : xi ≤ T.path.referenceLog i z.re :=
    hr_logs (RateExpression.logarithm i, xi) (by simp [H_logs])
  have hgapL : ∀ l : Fin m, i < l → gL ≤ T.path.referenceLog i z.re - T.path.referenceLog l z.re :=
    ready_laterGapComparisons_local_sm hr_gL
  have hgapW : ∀ l : Fin m, nn < l → gW ≤ T.path.referenceLog nn z.re - T.path.referenceLog l z.re :=
    ready_laterGapComparisons_local_sm hr_gW
  have hconst : 0 < G.constant := G.constant_positive
  have href : ∀ l : Fin m, 1 < T.path.referenceLog l z.re :=
    fun l => G.reference_positive sign i l z.re hroomstart
  have hrate_pos : ∀ l : Fin m, 0 < T.path.rate l z.re := fun l =>
    lt_of_lt_of_le (div_pos (by linarith [href l]) hconst) (G.real_rate_bounds sign i l z.re hroomstart).1
  have hc_le : G.constant ≤ M' := hM.trans (le_max_left M 1)
  have hrate_i_big : 8 * E' ≤ T.path.rate i z.re := by
    have h1 : 8 * E' * M' ≤ T.path.referenceLog i z.re :=
      (le_max_right (1 / 4 + Real.log (max 1 (4 * R₀ / cL i))) (8 * E' * M')).trans hxi_i
    have hE0 : 0 ≤ 8 * E' := by linarith
    have h2 : 8 * E' * G.constant ≤ 8 * E' * M' := mul_le_mul_of_nonneg_left hc_le hE0
    have h3 : 8 * E' ≤ T.path.referenceLog i z.re / G.constant := by
      rw [le_div_iff₀ hconst]; linarith
    exact h3.trans (G.real_rate_bounds sign i i z.re hroomstart).1
  have hεi : G.epsilon i ≤ E' := (T.join_epsilon_guard i).trans (le_max_left _ _)
  -- the phases of the leading nodes lie in the principal range
  have hθi : (B.logarithm i z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    retained_phase_principal_on_band_sm G le_rfl hz herror_quarter
  have hθn : (B.logarithm nn z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    retained_phase_principal_on_band_sm G hi_lt_n.le hz herror_quarter
  have hθl : ∀ l : Fin m, nn < l → (B.logarithm l z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun l hl => retained_phase_principal_on_band_sm G (le_trans hi_lt_n.le hl.le) hz herror_quarter
  have hs : lateralSign sign = 1 ∨ lateralSign sign = -1 := by
    cases sign <;> simp [lateralSign]
  have hsv : 0 < lateralSign sign * z.im := by
    have h1 : (G.room sign i).good z.re - (G.room sign i).collarWidth z.re < signedHeight sign z :=
      hzf.2.1
    have h2 := (G.room sign i).collar_small z.re hroomstart
    change 0 < signedHeight sign z
    linarith [h2.1, h2.2]
  have hang_i := G.angular_imaginary sign i i z le_rfl hz
  have hang_n := G.angular_imaginary sign i nn z hi_lt_n.le hz
  have hang_l : ∀ l : Fin m, nn < l → |(B.logarithm l z).im - z.im * T.path.rate l z.re| ≤
      G.error.value z.re * |z.im| * T.path.rate l z.re :=
    fun l hl => G.angular_imaginary sign i l z (le_trans hi_lt_n.le hl.le) hz
  -- the leading phase of `L` is near `π/2`, so its sine is at least `1/2`
  obtain ⟨-, hsθi_pos, hvs⟩ := phase_sign_bound hs hsv (hrate_pos i) herr0 herror_quarter hang_i
  have hsθi_lt : lateralSign sign * (B.logarithm i z).im < Real.pi / 2 := by
    obtain ⟨h1, h2⟩ := hθi
    rcases hs with h | h <;> rw [h] <;> linarith
  have hcos_s : Real.cos (lateralSign sign * (B.logarithm i z).im) = Real.cos (B.logarithm i z).im := by
    rcases hs with h | h <;> rw [h] <;> simp [Real.cos_neg]
  have hcos_i : Real.cos (B.logarithm i z).im ≤ 1 / 4 := by
    refine (fringe_cos_phase_le G hzf herror_quarter hθi).trans ?_
    rw [div_le_iff₀ (hrate_pos i)]
    linarith [hεi, hrate_i_big]
  have hsin_i : 1 / 2 ≤ Real.sin (lateralSign sign * (B.logarithm i z).im) :=
    half_le_sin_of_cos_le hsθi_pos.le hsθi_lt (by rw [hcos_s]; exact hcos_i)
  have hImZi : Real.exp (B.logarithm i z).re * (1 / 2) ≤ lateralSign sign * (B.scale i z).im := by
    have h2 : B.scale i z = Complex.exp (B.logarithm i z) := rfl
    rw [h2, sign_mul_im_exp hs (B.logarithm i z)]
    exact mul_le_mul_of_nonneg_left hsin_i (Real.exp_pos _).le
  -- the leading phase of `W` is positive and bounded by `π/2`
  obtain ⟨hn_lower, hsθn_pos, hvs'⟩ := phase_sign_bound hs hsv (hrate_pos nn) herr0 herror_quarter hang_n
  have hsθn_lt : lateralSign sign * (B.logarithm nn z).im < Real.pi / 2 := by
    obtain ⟨h1, h2⟩ := hθn
    rcases hs with h | h <;> rw [h] <;> linarith
  have hvpos : 0 < |z.im| := by rw [hvs]; exact hsv
  -- the decomposition of the two clocks at the fringe point
  let remL : ℂ := ((fastChartData A).clock 0).value (T.ordinary.value z)
  let remW : ℂ := ((fastChartData A).clock 1).value (T.ordinary.value z)
  have hord_input : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext q
    dsimp [complexOrdinaryPart, PacketTest.input]
    exact Fin.append_left _ _ q
  have hbg : ∀ l, B.background z l = (fastExtension D).background (T.ordinary.value z) l :=
    hrooms.1 sign i z hz
  have hscale_eq : ∀ l, flagScales (fastExtension D) (T.input z) l = B.scale l z :=
    fun l => flagScales_input_eq_scale (fastExtension D) T hz hbg l
  have hL_eq : ((fastChartData A).point (T.input z)).1.1 =
      ∑ l : Fin m, (cL l : ℂ) * B.scale l z + remL := by
    dsimp [MixedChartData.point, flagComplexClock, remL]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 0, hscale_eq l]
    rfl
  have hW_eq : ((fastChartData A).point (T.input z)).1.2 =
      ∑ l : Fin m, (cW l : ℂ) * B.scale l z + remW := by
    dsimp [MixedChartData.point, flagComplexClock, remW]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 1, hscale_eq l]
    rfl
  have hw_box : T.ordinary.value z ∈ κ.box := hbox sign i z hz
  have hw_cb2 : T.ordinary.value z ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [κ.radius_pos]) (κ.box_sub hw_box).2)
  have hremL : ‖remL‖ ≤ R₀ := hR₀ _ hw_cb2 0
  have hremW_im : -(1 / 8) ≤ lateralSign sign * remW.im := by
    have h := hIm _ hw_box
    rcases hs with h' | h' <;> rw [h'] <;> simp only [remW] <;> linarith [abs_le.mp h]
  have hre_l : ∀ l : Fin m, i ≤ l → |(B.logarithm l z).re - T.path.referenceLog l z.re| ≤
      G.error.value z.re :=
    fun l hl => G.angular_real sign i l z hl hz
  have hrem_im : |remL.im| ≤ R₀ := (Complex.abs_im_le_norm remL).trans hremL
  have hremL_im : -R₀ ≤ lateralSign sign * remL.im := by
    rcases hs with h | h <;> rw [h] <;> linarith [abs_le.mp hrem_im]
  -- the later clocks are small against the leading one (gap thresholds)
  have hexpL_l : ∀ l : Fin m, i < l →
      Real.exp (B.logarithm l z).re ≤ Real.exp (B.logarithm i z).re * (2 * δL) := by
    intro l hl
    have hr1 := (abs_le.mp (hre_l l hl.le)).2
    have hr2 := (abs_le.mp (hre_l i le_rfl)).1
    have hg := hgapL l hl
    have hkey : (B.logarithm l z).re - (B.logarithm i z).re ≤ -gL + 1 / 2 := by linarith
    calc Real.exp (B.logarithm l z).re
        = Real.exp (B.logarithm i z).re * Real.exp ((B.logarithm l z).re - (B.logarithm i z).re) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (B.logarithm i z).re * Real.exp (-gL + 1 / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hkey) (Real.exp_pos _).le
      _ = Real.exp (B.logarithm i z).re * (Real.exp (-gL) * Real.exp (1 / 2)) := by
          rw [Real.exp_add]
      _ ≤ Real.exp (B.logarithm i z).re * (δL * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hexpL exp_half_le_two (Real.exp_pos _).le hδL.le)
            (Real.exp_pos _).le
      _ = Real.exp (B.logarithm i z).re * (2 * δL) := by ring
  have hexpW_l : ∀ l : Fin m, nn < l →
      Real.exp (B.logarithm l z).re ≤ Real.exp (B.logarithm nn z).re * (2 * δW) := by
    intro l hl
    have hr1 := (abs_le.mp (hre_l l (hi_lt_n.le.trans hl.le))).2
    have hr2 := (abs_le.mp (hre_l nn hi_lt_n.le)).1
    have hg := hgapW l hl
    have hkey : (B.logarithm l z).re - (B.logarithm nn z).re ≤ -gW + 1 / 2 := by linarith
    calc Real.exp (B.logarithm l z).re
        = Real.exp (B.logarithm nn z).re * Real.exp ((B.logarithm l z).re - (B.logarithm nn z).re) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (B.logarithm nn z).re * Real.exp (-gW + 1 / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hkey) (Real.exp_pos _).le
      _ = Real.exp (B.logarithm nn z).re * (Real.exp (-gW) * Real.exp (1 / 2)) := by
          rw [Real.exp_add]
      _ ≤ Real.exp (B.logarithm nn z).re * (δW * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hexpW exp_half_le_two (Real.exp_pos _).le hδW.le)
            (Real.exp_pos _).le
      _ = Real.exp (B.logarithm nn z).re * (2 * δW) := by ring
  -- the leading clock of `L`: its imaginary part dominates the later terms and the bounded remainder
  have hsplitL : ∑ l : Fin m, (cL l : ℂ) * B.scale l z =
      (cL i : ℂ) * B.scale i z + ∑ l ∈ Finset.univ.filter (i < ·), (cL l : ℂ) * B.scale l z :=
    sum_leading_split_local_sm cL i hlowL (fun l => B.scale l z)
  have hsplitW : ∑ l : Fin m, (cW l : ℂ) * B.scale l z =
      (cW nn : ℂ) * B.scale nn z + ∑ l ∈ Finset.univ.filter (nn < ·), (cW l : ℂ) * B.scale l z :=
    sum_leading_split_local_sm cW nn hlowW (fun l => B.scale l z)
  have hSigL : |(∑ l ∈ Finset.univ.filter (i < ·), (cL l : ℂ) * B.scale l z).im| ≤
      cL i / 8 * Real.exp (B.logarithm i z).re := by
    have hterm : ∀ l ∈ Finset.univ.filter (i < ·), |cL l| * |(B.scale l z).im| ≤
        |cL l| * (Real.exp (B.logarithm i z).re * (2 * δL)) := by
      intro l hl
      have hil : i < l := (Finset.mem_filter.mp hl).2
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [show B.scale l z = Complex.exp (B.logarithm l z) from rfl, Complex.norm_exp]
      exact hexpL_l l hil
    have hsum : ∑ l ∈ Finset.univ.filter (i < ·), |cL l| * (Real.exp (B.logarithm i z).re * (2 * δL)) ≤
        Sl * (Real.exp (B.logarithm i z).re * (2 * δL)) := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.exp_pos _).le (by linarith))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    have hdelta : 2 * δL * Sl ≤ cL i / 8 := by
      have e : 2 * δL * Sl = (δL * (16 * Sl + 1) - δL) / 8 := by ring
      rw [e, hδLeq]; linarith
    have hE := Real.exp_pos (B.logarithm i z).re
    calc |(∑ l ∈ Finset.univ.filter (i < ·), (cL l : ℂ) * B.scale l z).im|
        ≤ ∑ l ∈ Finset.univ.filter (i < ·), |cL l| * |(B.scale l z).im| :=
          abs_im_sum_ofReal_mul_le _ cL (fun l => B.scale l z)
      _ ≤ ∑ l ∈ Finset.univ.filter (i < ·), |cL l| * (Real.exp (B.logarithm i z).re * (2 * δL)) :=
          Finset.sum_le_sum hterm
      _ ≤ Sl * (Real.exp (B.logarithm i z).re * (2 * δL)) := hsum
      _ = (2 * δL * Sl) * Real.exp (B.logarithm i z).re := by ring
      _ ≤ (cL i / 8) * Real.exp (B.logarithm i z).re := mul_le_mul_of_nonneg_right hdelta hE.le
      _ = cL i / 8 * Real.exp (B.logarithm i z).re := rfl
  have hLim : ((fastChartData A).point (T.input z)).1.1.im =
      cL i * (B.scale i z).im + (∑ l ∈ Finset.univ.filter (i < ·), (cL l : ℂ) * B.scale l z).im +
        remL.im := by
    rw [hL_eq, hsplitL]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, zero_add]
  have he_i_lb : 4 * R₀ / cL i ≤ Real.exp (B.logarithm i z).re := by
    have hre_i_lb : Real.log (max 1 (4 * R₀ / cL i)) ≤ (B.logarithm i z).re := by
      have h1 := (abs_le.mp (hre_l i le_rfl)).1
      have h3 : 1 / 4 + Real.log (max 1 (4 * R₀ / cL i)) ≤ xi := le_max_left _ _
      linarith
    have hpos : 0 < max 1 (4 * R₀ / cL i) := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc 4 * R₀ / cL i ≤ max 1 (4 * R₀ / cL i) := le_max_right _ _
      _ = Real.exp (Real.log (max 1 (4 * R₀ / cL i))) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (B.logarithm i z).re := Real.exp_le_exp.mpr hre_i_lb
  have hcL_e : 4 * R₀ ≤ cL i * Real.exp (B.logarithm i z).re := by
    have := (div_le_iff₀ hAL).mp he_i_lb
    linarith [mul_comm (Real.exp (B.logarithm i z).re) (cL i)]
  have hpos_L : 0 < lateralSign sign * ((fastChartData A).point (T.input z)).1.1.im := by
    have hA1 : cL i * (Real.exp (B.logarithm i z).re * (1 / 2)) ≤
        cL i * (lateralSign sign * (B.scale i z).im) :=
      mul_le_mul_of_nonneg_left hImZi hAL.le
    have hA2 : -(cL i / 8 * Real.exp (B.logarithm i z).re) ≤
        lateralSign sign * (∑ l ∈ Finset.univ.filter (i < ·), (cL l : ℂ) * B.scale l z).im := by
      have := abs_le.mp hSigL
      rcases hs with h | h <;> rw [h] <;> linarith [this.1, this.2]
    have hsplit_s : lateralSign sign * ((fastChartData A).point (T.input z)).1.1.im =
        cL i * (lateralSign sign * (B.scale i z).im) +
          lateralSign sign * (∑ l ∈ Finset.univ.filter (i < ·), (cL l : ℂ) * B.scale l z).im +
          lateralSign sign * remL.im := by
      rw [hLim]; ring
    rw [hsplit_s]
    linarith [hA1, hA2, hremL_im, hcL_e, hR₀1]
  -- the leading clock of `W`: its phase is in `(0, π/2)` and dominates the later clocks
  have hX_nonneg : 0 ≤ (2 / Real.pi) * (3 / 4) * cW nn := by
    have : 0 < (2 / Real.pi) * (3 / 4) := by positivity
    exact (mul_nonneg this.le hAW.le)
  have hKn_nonneg : 0 ≤ Real.exp (B.logarithm nn z).re * (|z.im| * T.path.rate nn z.re) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (hrate_pos nn).le)
  have hZn_low : (2 / Real.pi) * (3 / 4) *
      (Real.exp (B.logarithm nn z).re * (|z.im| * T.path.rate nn z.re)) ≤
      lateralSign sign * (B.scale nn z).im := by
    have h2 : B.scale nn z = Complex.exp (B.logarithm nn z) := rfl
    rw [h2, sign_mul_im_exp hs (B.logarithm nn z)]
    have hsin := Real.mul_le_sin hsθn_pos.le hsθn_lt.le
    have h3 : (2 / Real.pi) * (3 / 4) * (|z.im| * T.path.rate nn z.re) ≤
        2 / Real.pi * (lateralSign sign * (B.logarithm nn z).im) := by
      have := mul_le_mul_of_nonneg_left hn_lower (by positivity : (0:ℝ) ≤ 2 / Real.pi)
      linarith
    have hE := Real.exp_pos (B.logarithm nn z).re
    calc (2 / Real.pi) * (3 / 4) *
          (Real.exp (B.logarithm nn z).re * (|z.im| * T.path.rate nn z.re))
        = Real.exp (B.logarithm nn z).re * ((2 / Real.pi) * (3 / 4) * (|z.im| * T.path.rate nn z.re)) := by
          ring
      _ ≤ Real.exp (B.logarithm nn z).re * (2 / Real.pi * (lateralSign sign * (B.logarithm nn z).im)) :=
          mul_le_mul_of_nonneg_left h3 hE.le
      _ ≤ Real.exp (B.logarithm nn z).re * Real.sin (lateralSign sign * (B.logarithm nn z).im) :=
          mul_le_mul_of_nonneg_left hsin hE.le
  -- later phases of `W` are at most `5/4 |v| Λ_nn`
  have hθl_abs : ∀ l : Fin m, nn < l →
      |(B.logarithm l z).im| ≤ 5 / 4 * (|z.im| * T.path.rate nn z.re) := by
    intro l hl
    have hΛle : T.path.rate l z.re ≤ T.path.rate nn z.re :=
      (G.real_rate_order sign i nn l z.re hroomstart hl).le
    have hang := hang_l l hl
    have hP : 0 ≤ |z.im| * T.path.rate l z.re := mul_nonneg (abs_nonneg _) (hrate_pos l).le
    have hQ : |z.im| * T.path.rate l z.re ≤ |z.im| * T.path.rate nn z.re :=
      mul_le_mul_of_nonneg_left hΛle (abs_nonneg _)
    have hv1 : z.im * T.path.rate l z.re ≤ |z.im| * T.path.rate l z.re :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (hrate_pos l).le
    have hv2 : -(z.im * T.path.rate l z.re) ≤ |z.im| * T.path.rate l z.re := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le z.im) (hrate_pos l).le
      linarith [abs_nonneg z.im, this]
    have he1 : G.error.value z.re * (|z.im| * T.path.rate l z.re) ≤
        1 / 4 * (|z.im| * T.path.rate nn z.re) := by
      have a1 := mul_le_mul_of_nonneg_right herror_quarter hP
      have a2 := mul_le_mul_of_nonneg_left hQ (by norm_num : (0:ℝ) ≤ 1 / 4)
      linarith
    have hh := abs_le.mp hang
    have hupper : (B.logarithm l z).im ≤ 5 / 4 * (|z.im| * T.path.rate nn z.re) := by
      have hh2 : |(B.logarithm l z).im - z.im * T.path.rate l z.re| ≤
          G.error.value z.re * (|z.im| * T.path.rate l z.re) := by
        have := hang
        rwa [mul_assoc] at this
      have := (abs_le.mp hh2).2
      linarith
    have hlower : -(5 / 4 * (|z.im| * T.path.rate nn z.re)) ≤ (B.logarithm l z).im := by
      have hh2 : |(B.logarithm l z).im - z.im * T.path.rate l z.re| ≤
          G.error.value z.re * (|z.im| * T.path.rate l z.re) := by
        have := hang
        rwa [mul_assoc] at this
      have := (abs_le.mp hh2).1
      linarith
    exact abs_le.mpr ⟨hlower, hupper⟩
  have hZl_im : ∀ l : Fin m, nn < l →
      |(B.scale l z).im| ≤ (Real.exp (B.logarithm nn z).re * (2 * δW)) *
        (5 / 4 * (|z.im| * T.path.rate nn z.re)) := by
    intro l hl
    have hA : |(Complex.exp (B.logarithm l z)).im| ≤
        Real.exp (B.logarithm l z).re * |(B.logarithm l z).im| := by
      rw [Complex.exp_im, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (abs_sin_le_abs_of_lt (abs_lt.mpr (hθl l hl))) (Real.exp_pos _).le
    have hE2 : 0 ≤ Real.exp (B.logarithm nn z).re * (2 * δW) :=
      mul_nonneg (Real.exp_pos _).le (by linarith)
    show |(Complex.exp (B.logarithm l z)).im| ≤ _
    exact hA.trans (mul_le_mul (hexpW_l l hl) (hθl_abs l hl) (abs_nonneg _) hE2)
  have hSigW : |(∑ l ∈ Finset.univ.filter (nn < ·), (cW l : ℂ) * B.scale l z).im| ≤
      (2 / Real.pi) * (3 / 4) * cW nn / 2 * (Real.exp (B.logarithm nn z).re * (|z.im| * T.path.rate nn z.re)) := by
    have hterm : ∀ l ∈ Finset.univ.filter (nn < ·), |cW l| * |(B.scale l z).im| ≤
        |cW l| * ((Real.exp (B.logarithm nn z).re * (2 * δW)) *
          (5 / 4 * (|z.im| * T.path.rate nn z.re))) := by
      intro l hl
      exact mul_le_mul_of_nonneg_left (hZl_im l (Finset.mem_filter.mp hl).2) (abs_nonneg _)
    have hKn := hKn_nonneg
    have hsum : ∑ l ∈ Finset.univ.filter (nn < ·), |cW l| *
        ((Real.exp (B.logarithm nn z).re * (2 * δW)) * (5 / 4 * (|z.im| * T.path.rate nn z.re))) ≤
        Sw * ((Real.exp (B.logarithm nn z).re * (2 * δW)) * (5 / 4 * (|z.im| * T.path.rate nn z.re))) := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by
        apply mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith))
        exact mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (hrate_pos nn).le))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    have hdelta : 5 * Sw * δW ≤ (2 / Real.pi) * (3 / 4) * cW nn := by
      have e : 5 * Sw * δW = δW * (5 * Sw + 1) - δW := by ring
      rw [e, hδWeq]; linarith
    calc |(∑ l ∈ Finset.univ.filter (nn < ·), (cW l : ℂ) * B.scale l z).im|
        ≤ ∑ l ∈ Finset.univ.filter (nn < ·), |cW l| * |(B.scale l z).im| :=
          abs_im_sum_ofReal_mul_le _ cW (fun l => B.scale l z)
      _ ≤ ∑ l ∈ Finset.univ.filter (nn < ·), |cW l| *
          ((Real.exp (B.logarithm nn z).re * (2 * δW)) * (5 / 4 * (|z.im| * T.path.rate nn z.re))) :=
          Finset.sum_le_sum hterm
      _ ≤ Sw * ((Real.exp (B.logarithm nn z).re * (2 * δW)) * (5 / 4 * (|z.im| * T.path.rate nn z.re))) := hsum
      _ = (5 / 2 * Sw * δW) * (Real.exp (B.logarithm nn z).re * (|z.im| * T.path.rate nn z.re)) := by ring
      _ ≤ ((2 / Real.pi) * (3 / 4) * cW nn / 2) * (Real.exp (B.logarithm nn z).re * (|z.im| * T.path.rate nn z.re)) := by
          apply mul_le_mul_of_nonneg_right _ hKn
          linarith
  have hWim : ((fastChartData A).point (T.input z)).1.2.im =
      cW nn * (B.scale nn z).im + (∑ l ∈ Finset.univ.filter (nn < ·), (cW l : ℂ) * B.scale l z).im +
        remW.im := by
    rw [hW_eq, hsplitW]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, zero_add]
  have hW_im : -(1 / 8) ≤ lateralSign sign * ((fastChartData A).point (T.input z)).1.2.im := by
    have hsplit_s : lateralSign sign * ((fastChartData A).point (T.input z)).1.2.im =
        cW nn * (lateralSign sign * (B.scale nn z).im) +
          lateralSign sign * (∑ l ∈ Finset.univ.filter (nn < ·), (cW l : ℂ) * B.scale l z).im +
          lateralSign sign * remW.im := by
      rw [hWim]; ring
    have hT := abs_le.mp hSigW
    have hA2 : -((2 / Real.pi) * (3 / 4) * cW nn / 2 * (Real.exp (B.logarithm nn z).re * (|z.im| * T.path.rate nn z.re))) ≤
        lateralSign sign * (∑ l ∈ Finset.univ.filter (nn < ·), (cW l : ℂ) * B.scale l z).im := by
      rcases hs with h | h <;> rw [h] <;> linarith [hT.1, hT.2]
    have hA1 : cW nn * ((2 / Real.pi) * (3 / 4) *
        (Real.exp (B.logarithm nn z).re * (|z.im| * T.path.rate nn z.re))) ≤
        cW nn * (lateralSign sign * (B.scale nn z).im) :=
      mul_le_mul_of_nonneg_left hZn_low hAW.le
    rw [hsplit_s]
    have hXK : 0 ≤ (2 / Real.pi) * (3 / 4) * cW nn / 2 *
        (Real.exp (B.logarithm nn z).re * (|z.im| * T.path.rate nn z.re)) :=
      mul_nonneg (by linarith [hX_nonneg]) hKn_nonneg
    linarith [hA1, hA2, hremW_im, hXK]
  -- the real parts come from the cover lemma; the imaginary parts from the sign facts above
  have hp_le : lateralSign sign * ((fastChartData A).point (T.input z)).1.1.im ≤
      ‖((fastChartData A).point (T.input z)).1.1‖ := by
    rcases hs with h | h <;> rw [h] <;> linarith [Complex.abs_im_le_norm ((fastChartData A).point (T.input z)).1.1,
      le_abs_self (((fastChartData A).point (T.input z)).1.1.im),
      neg_abs_le (((fastChartData A).point (T.input z)).1.1.im)]
  have hsq : lateralSign sign * lateralSign sign = 1 := by
    rcases hs with h | h <;> rw [h] <;> norm_num
  have hWL : ((fastChartData A).point (T.input z)).1.2.im * ((fastChartData A).point (T.input z)).1.1.im =
      (lateralSign sign * ((fastChartData A).point (T.input z)).1.2.im) *
        (lateralSign sign * ((fastChartData A).point (T.input z)).1.1.im) := by
    rw [show (lateralSign sign * ((fastChartData A).point (T.input z)).1.2.im) *
        (lateralSign sign * ((fastChartData A).point (T.input z)).1.1.im) =
        (lateralSign sign * lateralSign sign) *
          (((fastChartData A).point (T.input z)).1.2.im * ((fastChartData A).point (T.input z)).1.1.im) by ring,
      hsq, one_mul]
  have hq_p : -(1 / 8) * (lateralSign sign * ((fastChartData A).point (T.input z)).1.1.im) ≤
      (lateralSign sign * ((fastChartData A).point (T.input z)).1.2.im) *
        (lateralSign sign * ((fastChartData A).point (T.input z)).1.1.im) :=
    mul_le_mul_of_nonneg_right hW_im hpos_L.le
  have hWre_Lre : 0 ≤ ((fastChartData A).point (T.input z)).1.2.re *
      ((fastChartData A).point (T.input z)).1.1.re := mul_nonneg hWre.le hLre.le
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hneg : ((fastChartData A).point (T.input z)).1.2.im * -((fastChartData A).point (T.input z)).1.1.im =
      -(((fastChartData A).point (T.input z)).1.2.im * ((fastChartData A).point (T.input z)).1.1.im) := by ring
  rw [hneg]
  linarith [hWL, hq_p, hWre_Lre, hp_le]

end Hilbert16.MixedLayers
