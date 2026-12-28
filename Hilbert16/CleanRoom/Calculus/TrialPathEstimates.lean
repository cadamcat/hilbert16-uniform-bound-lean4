import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.BackgroundImaginarySlope
import Hilbert16.CleanRoom.Calculus.DependentColumnJets
import Hilbert16.CleanRoom.Calculus.FreeColumnAllOrders
import Hilbert16.CleanRoom.Calculus.FreeColumnCrude
import Hilbert16.CleanRoom.Calculus.FreeColumnJets
import Hilbert16.CleanRoom.Calculus.PreparedAngularModulus
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.PreparedNativePathEstimates
import Hilbert16.CleanRoom.Calculus.ProvisionalMarks
import Hilbert16.CleanRoom.Calculus.TrialRealColumn
import Hilbert16.CleanRoom.Calculus.TrialRealJets
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.PackageProofs.PathEstimates.Construction.CxDerived
import Hilbert16.PackageProofs.PathEstimates.Construction.ExponentialJets
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.VertCalc
import Hilbert16.PackageProofs.PathEstimates.HorizontalPhase
import Hilbert16.PackageProofs.PathEstimates.LogarithmDefect
/-! # The path estimates of a smooth determination on a trial path

The real columns and the vertical jets of a determination with a smooth background give the
estimates which the contour construction reads. The background is asked for two bounded vertical
jets, its real value and its real first jet, and for a defect which vanishes on the real ray.
Source: `02-flags.tex:352–407,495–552,793–835`; `04-calculus.tex:46–77`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates
open scoped ContDiff Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The background of a determination near the real point of one column.
Source: `02-flags.tex:338–364`; `04-calculus.tex:46–57,141–173`. -/
structure TrialBackground (P : FreePath F) (D : BandDetermination P) (u M width : ℝ) : Prop where
  domain : ∀ w ∈ Ioo (-width) width, (u : ℂ) + Complex.I * (w : ℂ) ∈ D.domain
  jets : ∀ i, VJ 2 M (fun w : ℝ => D.background ((u : ℂ) + Complex.I * (w : ℂ)) i) (Ioo (-width) width)
  value : ∀ i, D.background (u : ℂ) i = (P.referenceBackground u i : ℂ)
  first : ∀ i, deriv (fun w : ℝ => D.background ((u : ℂ) + Complex.I * (w : ℂ)) i) 0 =
    Complex.I * ((deriv (fun t => P.referenceBackground t i) u : ℝ) : ℂ)

/-- The derivative along a vertical line is the real directional derivative. -/
theorem verticalLine_hasDerivAt {g : ℂ → ℂ} {u v : ℝ}
    (smooth : DifferentiableAt ℝ g ((u : ℂ) + Complex.I * (v : ℂ))) :
    HasDerivAt (fun w : ℝ => g ((u : ℂ) + Complex.I * (w : ℂ)))
      (fderiv ℝ g ((u : ℂ) + Complex.I * (v : ℂ)) Complex.I) v := by
  have line : HasDerivAt (fun w : ℝ => (u : ℂ) + Complex.I * (w : ℂ)) Complex.I v := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul Complex.I).const_add (u : ℂ)
    simpa using h
  exact smooth.hasFDerivAt.comp_hasDerivAt v line

theorem verticalLine_im {g : ℂ → ℂ} {z : ℂ} (smooth : DifferentiableAt ℝ g z) :
    fderiv ℝ (fun w => (g w).im) z Complex.I = (fderiv ℝ g z Complex.I).im := by
  have h := (Complex.imCLM.hasFDerivAt (x := g z)).comp z smooth.hasFDerivAt
  have e : fderiv ℝ (fun w => (g w).im) z = Complex.imCLM.comp (fderiv ℝ g z) := h.fderiv
  rw [e]; rfl

theorem verticalLine_re {g : ℂ → ℂ} {z : ℂ} (smooth : DifferentiableAt ℝ g z) :
    fderiv ℝ (fun w => (g w).re) z Complex.I = (fderiv ℝ g z Complex.I).re := by
  have h := (Complex.reCLM.hasFDerivAt (x := g z)).comp z smooth.hasFDerivAt
  have e : fderiv ℝ (fun w => (g w).re) z = Complex.reCLM.comp (fderiv ℝ g z) := h.fderiv
  rw [e]; rfl

/-- The path estimates of a smooth determination over regular real columns with controlled jets of the real
logarithms, for any marks whose exceptional costs are paid.
Source: `02-flags.tex:352–407,495–552,793–835`. -/
theorem trialPathEstimates_of_jets (F : FlagSignature m k) {K M Kr width : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (nonnegr : 0 ≤ Kr) (widthPositive : 0 < width) (p qr N : ℕ) :
    ∃ (floor clock L : ℝ) (power : ℕ) (error : VanishingModulus), 2 ≤ floor ∧ 0 < L ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (start : ℝ) (Kx : ℝ) (Ex : ℕ → VanishingModulus),
        P.start ≤ start → clock ≤ start → FollowsFreeRules P → P.domain = univ →
        (∀ i, Tendsto (P.referenceLog i) atTop atTop) → (∀ i, Tendsto (P.rate i) atTop atTop) →
        (∀ i j, i < j → Tendsto (fun u => P.referenceLog i u - P.referenceLog j u) atTop atTop) →
        (∀ u, start < u → TrialColumn P u floor K p) →
        (∀ u, start < u → (∀ i, JetsAt (max N 2) Kr qr (P.referenceLog i) u) ∧
          ∀ i j, i < j → JetsAt (max N 2) Kr qr (fun t => P.referenceLog i t - P.referenceLog j t) u) →
        (∀ u, start < u → TrialBackground P D u M width) →
        (∀ i, ∃ c : ℝ, ∀ z : ℂ, start < z.re → |z.im| < width →
          ‖fderiv ℝ (fun w => D.background w i) z 1 +
            Complex.I * fderiv ℝ (fun w => D.background w i) z Complex.I‖ ≤ c * |z.im|) →
        (∀ (j : Fin m) (h : 0 < j.val) (loss : ℕ) u, start < u →
          Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ u) ≤
            Kx * P.enteringExceptional j + (Ex loss).value u * P.scale j u / (1 + P.referenceLog j u) ^ loss) →
        (0 < Kx → ∀ (j : Fin m) (h : 0 < j.val) u, start < u → Kx < P.enteringExceptional j →
          Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / Kx ≤ P.rate ⟨j.val - 1, by omega⟩ u) →
        0 < Kx →
        ∃ H : PathEstimates P (fun _ _ => D) N 4 start,
          H.constant = max L Kx ∧ H.polylogPower = power ∧ H.error = error ∧ H.exceptional_error = Ex := by
  obtain ⟨floorv, Kv, qv, onev, nonnegv, vertical⟩ := bandTrace_jets F hK hM p
  obtain ⟨floorc, Kc, onec, nonnegc, crude⟩ := freeColumn_crude F hK p N
  let q := qv + qr
  let B := Kv + Kr + 1
  have Bpos : 0 < B := by dsimp only [B]; linarith only [nonnegv, nonnegr]
  obtain ⟨clock, polylog⟩ := polylog_over_scale_le_of_clock q
  let error := nativeAngularError B Bpos.le
  obtain ⟨late, small⟩ := eventually_atTop.mp (error.tends_zero.eventually (Iio_mem_nhds zero_lt_one))
  let Kf := Real.exp 1 * ((N.factorial : ℝ) * 4 ^ N) + N * (Kc + 1) + 1
  have Kf0 : 0 ≤ Kf := by positivity
  let L := max K (max B Kf)
  have LK : K ≤ L := le_max_left _ _
  have LB : B ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have LKf : Kf ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have Lpos : 0 < L := by linarith only [LK, hK]
  let power := max p q
  let floor := 2 + floorv + floorc + 8 / width
  have w0 : 0 ≤ 8 / width := by positivity
  refine ⟨floor, max clock late, L, power, error, by dsimp only [floor]; linarith only [onev, onec, w0], Lpos, ?_⟩
  intro P D start Kx Ex pathStart clockStart rules whole diverges rateDiverges gapDiverges columns data backgrounds
    defect exceptional speed Kxpos
  have col (u : ℝ) (past : start < u) : RealColumn P u floorv K p :=
    (columns u past).column.mono (by dsimp only [floor]; linarith only [onev, onec, w0])
  have colc (u : ℝ) (past : start < u) : FreeColumn P u floorc K p :=
    (columns u past).column.free.mono (by dsimp only [floor]; linarith only [onev, onec, w0])
  have two : 2 ≤ floor := by dsimp only [floor]; linarith only [onev, onec, w0]
  have f2 (i : Fin m) (u : ℝ) (past : start < u) : 2 ≤ P.referenceLog i u := two.trans ((columns u past).column.value i)
  have f1 (i : Fin m) (u : ℝ) (past : start < u) : 1 ≤ P.referenceLog i u := by linarith only [f2 i u past]
  have g1 (i j : Fin m) (o : i < j) (u : ℝ) (past : start < u) : 1 ≤ P.referenceLog i u - P.referenceLog j u := by
    linarith only [two.trans ((columns u past).column.gap i j o)]
  have Λpos (i : Fin m) (u : ℝ) (past : start < u) : 0 < P.rate i u := by
    linarith only [two.trans ((columns u past).speed i)]
  have first (i : Fin m) (u : ℝ) (past : start < u) : P.referenceLog i u / 2 ≤ P.rate i u := (columns u past).column.rate i
  have ordered (i j : Fin m) (o : i ≤ j) (u : ℝ) (past : start < u) : P.rate j u ≤ P.rate i u :=
    (columns u past).column.order i j o
  have clockAt (i : Fin m) (u : ℝ) (past : start < u) : Real.exp u ≤ P.referenceLog i u := by
    rw [← P.smallest_log u (pathStart.trans_lt past)]
    rcases (Fin.le_def.mpr (by have := P.smallest_last; have := i.isLt; omega) : i ≤ P.smallestNode).lt_or_eq with o | o
    · linarith only [g1 i _ o u past]
    · rw [o]
  have wide (i : Fin m) (u : ℝ) (past : start < u) : 8 / P.rate i u ≤ width := by
    have h := (columns u past).speed i
    rw [div_le_iff₀ (Λpos i u past)]
    have : 8 / width ≤ P.rate i u := le_trans (by dsimp only [floor]; linarith only [onev, onec]) h
    rwa [div_le_iff₀ widthPositive, mul_comm] at this
  let V (u : ℝ) (i : Fin m) : ℝ → ℂ := fun w => D.logarithm i ((u : ℂ) + Complex.I * (w : ℂ))
  have inDomain (u : ℝ) (past : start < u) (band : Fin m) (w : ℝ) (hw : w ∈ nodeSegment P u band) :
      (u : ℂ) + Complex.I * (w : ℂ) ∈ D.domain :=
    (backgrounds u past).domain w (Ioo_subset_Ioo (neg_le_neg (wide band u past)) (wide band u past) hw)
  have lineSmooth (u : ℝ) (n : ℕ) : ContDiff ℝ n (fun w : ℝ => (u : ℂ) + Complex.I * (w : ℂ)) :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have trace (u : ℝ) (past : start < u) (band : Fin m) :
      BandTrace P u band M (V u) (fun i w => D.background ((u : ℂ) + Complex.I * (w : ℂ)) i) := by
    have sub : nodeSegment P u band ⊆ Ioo (-width) width :=
      Ioo_subset_Ioo (neg_le_neg (wide band u past)) (wide band u past)
    refine ⟨fun l _ w hw => D.free_identity _ (inDomain u past band w hw) l,
      fun i _ dep w hw => D.dependency_identity _ (inDomain u past band w hw) i dep, fun i _ n => ?_,
      fun i _ w hw => (backgrounds u past).jets i w (sub hw), fun i _ => ?_, fun i _ => (backgrounds u past).first i⟩
    · have bg : ContDiffOn ℝ n (fun z => D.background z i) D.domain :=
        ((ContinuousLinearMap.proj (R := ℝ) i : ComplexSpace m →L[ℝ] ℂ).contDiff.comp_contDiffOn
          D.background_smooth).of_le (by exact_mod_cast le_top)
      exact bg.comp (lineSmooth u n).contDiffOn (fun w hw => inDomain u past band w hw)
    · have := (backgrounds u past).value i
      simpa using this
  have jetsAt (u : ℝ) (past : start < u) (band : Fin m) := vertical P u rules (col u past) band (V u) _ (trace u past band)
  have enlarge {x : ℝ} (one : 1 ≤ x) {a : ℝ} {e : ℕ} (a0 : 0 ≤ a) (aL : a ≤ L) (ep : e ≤ power) :
      a * x * plog e x ≤ max L Kx * x * plog power x := polylog_enlarge one a0 (aL.trans (le_max_left _ _)) ep
  have up (x : ℝ) (one : 1 ≤ x) : Kv * x * plog qv x ≤ B * x * plog q x :=
    polylog_enlarge one nonnegv (by dsimp only [B]; linarith only [nonnegr]) (by dsimp only [q]; omega)
  have upr (x : ℝ) (one : 1 ≤ x) : Kr * x * plog qr x ≤ B * x * plog q x :=
    polylog_enlarge one nonnegr (by dsimp only [B]; linarith only [nonnegv]) (by dsimp only [q]; omega)
  have qpower : q ≤ power := le_max_right _ _
  have ppower : p ≤ power := le_max_left _ _
  have K0 : 0 ≤ K := zero_le_one.trans hK
  have range (band : Fin m) (z : ℂ) (hz : z ∈ angularRange P band 4 start) :
      z = (z.re : ℂ) + Complex.I * (z.im : ℂ) ∧ z.im ∈ nodeSegment P z.re band ∧ z ∈ D.domain := by
    have identity : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    have pos := Λpos band z.re hz.1
    have hit : z.im ∈ nodeSegment P z.re band := by
      have h : |z.im| < 8 / P.rate band z.re :=
        hz.2.trans (div_lt_div_of_pos_right (by norm_num) pos)
      exact abs_lt.mp h
    refine ⟨identity, hit, ?_⟩
    have := inDomain z.re hz.1 band z.im hit
    rwa [← identity] at this
  have pay (band i : Fin m) (kept : band ≤ i) (u : ℝ) (past : start < u) {v : ℝ} (hv : |v| ≤ 4 / P.rate band u) {gap gapSpeed : ℝ}
      (gapOne : 1 ≤ gap) (gapLe : gap ≤ P.referenceLog i u) (gapRate : gap / 2 ≤ gapSpeed) :=
    angularRemainder_of_polylog (K := B) q (f1 i u past) gapOne gapLe (first i u past) gapRate
      (show P.referenceLog i u / 2 ≤ P.rate band u from (first i u past).trans (ordered band i kept u past)) Bpos.le
      (by norm_num : (0 : ℝ) ≤ 4) (Real.exp_pos (-u / 2)).le hv
      (polylog u _ (((le_max_left _ _).trans clockStart).trans past.le) (clockAt i u past))
  have errorValue (u : ℝ) : error.value u = 84 * B * Real.exp (-u / 2) := rfl
  have δ0 (u : ℝ) : 0 ≤ B * Real.exp (-u / 2) := by positivity
  have angular (band i : Fin m) (z : ℂ) (kept : band ≤ i) (hz : z ∈ angularRange P band 4 start) :
      |(D.logarithm i z).re - P.referenceLog i z.re| ≤ error.value z.re ∧
      |(D.logarithm i z).im - z.im * P.rate i z.re| ≤ error.value z.re * |z.im| * P.rate i z.re ∧
      ‖fderiv ℝ (D.logarithm i) z Complex.I - Complex.I * (P.rate i z.re : ℂ)‖ ≤ error.value z.re * P.rate i z.re := by
    obtain ⟨identity, hit, onD⟩ := range band z hz
    obtain ⟨sm, jt, val, der, _⟩ := jetsAt z.re hz.1 band i kept
    obtain ⟨re, im, d⟩ := taylor_consequences le_rfl sm jt val der hit
    have value : V z.re i z.im = D.logarithm i z := by change D.logarithm i _ = _; rw [← identity]
    have deriv : deriv (V z.re i) z.im = fderiv ℝ (D.logarithm i) z Complex.I := by
      have diff : DifferentiableAt ℝ (D.logarithm i) z :=
        ((D.logarithm_smooth i).differentiableOn (by simp)).differentiableAt (D.domain_open.mem_nhds onD)
      rw [identity] at diff
      have h := (verticalLine_hasDerivAt diff).deriv
      rw [← identity] at h
      exact h
    rw [value] at re im
    rw [deriv] at d
    have h := pay band i kept z.re hz.1 hz.2.le (le_refl (1 : ℝ)) (f1 i z.re hz.1) (by norm_num : (1 : ℝ) / 2 ≤ 1)
    have bound := up _ (f1 i z.re hz.1)
    have b1 := mul_le_mul_of_nonneg_right bound (sq_nonneg z.im)
    have b2 := mul_le_mul_of_nonneg_right bound (abs_nonneg z.im)
    have Λ0 := (Λpos i z.re hz.1).le
    have h1 : B * P.referenceLog i z.re * plog q (P.referenceLog i z.re) * |z.im| ^ 2 ≤ 4 * B * 4 ^ 2 * Real.exp (-z.re / 2) := h.1
    have h2 : B * P.referenceLog i z.re * plog q (P.referenceLog i z.re) * |z.im| ≤
      4 * B * 4 * Real.exp (-z.re / 2) * P.rate i z.re := h.2.1
    rw [sq_abs] at h1
    have e0 := δ0 z.re
    refine ⟨re.trans (b1.trans (h1.trans ?_)), im.trans (b1.trans ?_), d.trans (b2.trans (h2.trans ?_))⟩
    · rw [errorValue]; linarith only [e0]
    · have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg z.im)
      rw [errorValue, ← sq_abs]
      have : 0 ≤ B * Real.exp (-z.re / 2) * |z.im| * P.rate i z.re := by positivity
      linarith only [h3, this]
    · rw [errorValue]
      have : 0 ≤ B * Real.exp (-z.re / 2) * P.rate i z.re := by positivity
      linarith only [this]
  have angularGap (band i j : Fin m) (z : ℂ) (kept : band ≤ i) (o : i < j) (hz : z ∈ angularRange P band 4 start) :
      |(D.logarithm i z - D.logarithm j z).im - z.im * (P.rate i z.re - P.rate j z.re)| ≤
        error.value z.re * |z.im| * (P.rate i z.re - P.rate j z.re) := by
    obtain ⟨identity, hit, _⟩ := range band z hz
    obtain ⟨smi, _, vali, deri, gaps⟩ := jetsAt z.re hz.1 band i kept
    obtain ⟨smj, _, valj, derj, _⟩ := jetsAt z.re hz.1 band j (kept.trans o.le)
    have zero : (0 : ℝ) ∈ nodeSegment P z.re band := by
      have := div_pos (by norm_num : (0 : ℝ) < 8) (Λpos band z.re hz.1)
      exact ⟨by linarith only [this], this⟩
    have U : IsOpen (nodeSegment P z.re band) := isOpen_Ioo
    have val : (fun w => V z.re i w - V z.re j w) 0 = ((P.referenceLog i z.re - P.referenceLog j z.re : ℝ) : ℂ) := by
      change V z.re i 0 - V z.re j 0 = _
      rw [vali, valj]; push_cast; ring
    have der : deriv (fun w => V z.re i w - V z.re j w) 0 = Complex.I * ((P.rate i z.re - P.rate j z.re : ℝ) : ℂ) := by
      rw [deriv_fun_sub ((smi.contDiffAt U zero 1).differentiableAt (by norm_num))
        ((smj.contDiffAt U zero 1).differentiableAt (by norm_num)), deri, derj]
      push_cast; ring
    obtain ⟨_, im, _⟩ := taylor_consequences le_rfl (smi.sub smj) (gaps j o) val der hit
    have value : V z.re i z.im - V z.re j z.im = D.logarithm i z - D.logarithm j z := by
      change D.logarithm i _ - D.logarithm j _ = _
      rw [← identity]
    rw [value] at im
    have G := g1 i j o z.re hz.1
    have h := pay band i kept z.re hz.1 hz.2.le G (by linarith only [f1 j z.re hz.1]) ((columns z.re hz.1).gap_lower i j o)
    have h3 : B * (P.referenceLog i z.re - P.referenceLog j z.re) * plog q (P.referenceLog i z.re - P.referenceLog j z.re) *
      |z.im| ≤ 4 * B * 4 * Real.exp (-z.re / 2) * (P.rate i z.re - P.rate j z.re) := h.2.2.1
    have b1 := mul_le_mul_of_nonneg_right (up _ G) (sq_nonneg z.im)
    refine im.trans (b1.trans ?_)
    have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg z.im)
    rw [errorValue, ← sq_abs]
    have gs : 0 ≤ P.rate i z.re - P.rate j z.re := by linarith only [(columns z.re hz.1).gap_lower i j o, G]
    have : 0 ≤ B * Real.exp (-z.re / 2) * |z.im| * (P.rate i z.re - P.rate j z.re) := by positivity
    linarith only [h4, this]
  have logDiff (i : Fin m) (z : ℂ) (hz : z ∈ D.domain) : DifferentiableAt ℝ (D.logarithm i) z :=
    ((D.logarithm_smooth i).differentiableOn (by simp)).differentiableAt (D.domain_open.mem_nhds hz)
  have angularSpeed (band i : Fin m) (z : ℂ) (kept : band ≤ i) (hz : z ∈ angularRange P band 4 start) :
      |fderiv ℝ (fun w => (D.logarithm i w).im) z Complex.I - P.rate i z.re| ≤ error.value z.re * P.rate i z.re ∧
      |fderiv ℝ (fun w => (D.logarithm i w).re) z Complex.I| ≤ error.value z.re * P.rate i z.re := by
    have diff := logDiff i z (range band z hz).2.2
    have d := (angular band i z kept hz).2.2
    rw [verticalLine_im diff, verticalLine_re diff]
    constructor
    · refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans d)
      simp
    · refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans d)
      simp
  have realLog (i : Fin m) (r : ℕ) (u : ℝ) :
      ‖realJet r (fun v => (P.referenceLog i v : ℂ)) u‖ = |iteratedDeriv r (P.referenceLog i) u| := by
    rw [congrFun (Hilbert16.ImplicitRoots.realJet_ofReal r _) u, Complex.norm_real, Real.norm_eq_abs]
  have realGap (i j : Fin m) (r : ℕ) (u : ℝ) :
      ‖realJet r (fun v => ((P.referenceLog i v - P.referenceLog j v : ℝ) : ℂ)) u‖ =
        |iteratedDeriv r (fun v => P.referenceLog i v - P.referenceLog j v) u| := by
    rw [congrFun (Hilbert16.ImplicitRoots.realJet_ofReal r _) u, Complex.norm_real, Real.norm_eq_abs]
  have marks (j : Fin m) : 0 ≤ P.enteringExceptional j := by
    unfold FreePath.enteringExceptional
    split
    · unfold FreePath.exceptional
      split
      · norm_num
      · rename_i x mark
        exact Real.log_nonneg (by linarith only [P.uncapped_positive _ _ mark])
    · exact le_rfl
  have horizontal := horizontal_phase_of_logarithm_defect (P := P) (D := fun _ _ => D) (R := fun j => angularRange P j 4 start)
    (start := start) error (constant := K) (polylogPower := p) (zero_lt_one.trans_le hK) (fun _ _ hz => hz.1)
    (fun _ j z hz => (range j z hz).2.2) (fun i u past => ⟨by linarith only [f2 i u past], Λpos i u past⟩)
    (fun i u past => (columns u past).rate_upper i) (fun _ j z hz => (angularSpeed j j z le_rfl hz).2)
    (fun sign j => logarithm_defect_eventually (P := P) (D := fun _ _ => D) (R := fun j => angularRange P j 4 start)
      (width := 4) (start := start) error (fun _ _ hz => hz) (fun j z _ => by rw [whole]; exact mem_univ _)
      (fun _ j z hz => (range j z hz).2.2) (fun i u past => ⟨by linarith only [f2 i u past], Λpos i u past⟩)
      (fun i u past => first i u past) gapDiverges (fun _ j i z kept hz => (angular j i z kept hz).1)
      (fun _ j l => by
        obtain ⟨c, bound⟩ := defect l
        refine ⟨c, fun z hz => bound z hz.1 ?_⟩
        have h := (range j z hz).2.1
        have := abs_lt.mpr h
        exact this.trans_le (wide j z.re hz.1)) sign j j le_rfl)
  let H : PathEstimates P (fun _ _ => D) N 4 start := {
    path_domain := fun j z _ => by rw [whole]; exact mem_univ _
    determination_domain := fun _ j z hz => (range j z hz).2.2
    constant := max L Kx
    constant_positive := Lpos.trans_le (le_max_left _ _)
    polylogPower := power
    error := error
    positive := fun i u past => ⟨by linarith only [f2 i u past], Λpos i u past⟩
    diverges := diverges
    rate_diverges := rateDiverges
    gap_diverges := gapDiverges
    first_bounds := fun i u past => ⟨first i u past, ((columns u past).rate_upper i).trans
      (enlarge (f1 i u past) K0 LK ppower)⟩
    gaps := fun i j u o past => ⟨(columns u past).gap_lower i j o, ((columns u past).gap_upper i j o).trans
      (enlarge (g1 i j o u past) K0 LK ppower)⟩
    rate_order := fun i j u o past => by
      linarith only [(columns u past).gap_lower i j o, g1 i j o u past]
    adjacent_speed := fun i h u past => ((columns u past).adjacent_speed i h).trans
      (mul_le_mul_of_nonneg_right (LK.trans (le_max_left _ _)) (Λpos _ u past).le)
    jets := fun i r u hr hrN past => by
      rw [realLog]
      exact ((data u past).1 i r hr (hrN.trans (le_max_left _ _))).trans
        ((upr _ (f1 i u past)).trans (enlarge (f1 i u past) Bpos.le LB qpower))
    gap_jets := fun i j r u o hr hrN past => by
      rw [realGap]
      exact ((data u past).2 i j o r hr (hrN.trans (le_max_left _ _))).trans
        ((upr _ (g1 i j o u past)).trans (enlarge (g1 i j o u past) Bpos.le LB qpower))
    second_small := fun i u past => by
      have h := ((data u past).1 i 2 (by norm_num) (le_max_right _ _)).trans (upr _ (f1 i u past))
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h
      have h4 : B * P.referenceLog i u * plog q (P.referenceLog i u) ≤ 4 * B * Real.exp (-u / 2) * P.rate i u ^ 2 :=
        (pay i i le_rfl u past (v := 0) (by rw [abs_zero]; exact (div_pos (by norm_num) (Λpos i u past)).le) (le_refl (1 : ℝ))
          (f1 i u past) (by norm_num : (1 : ℝ) / 2 ≤ 1)).2.2.2
      refine h.trans (h4.trans ?_)
      rw [errorValue]
      have : 0 ≤ B * Real.exp (-u / 2) * P.rate i u ^ 2 := by positivity
      linarith only [this]
    angular_real := fun _ band i z kept hz => (angular band i z kept hz).1
    angular_imaginary := fun _ band i z kept hz => (angular band i z kept hz).2.1
    angular_gap := fun _ band i j z kept o hz => angularGap band i j z kept o hz
    angular_speed := fun _ band i z kept hz => (angularSpeed band i z kept hz).1
    vertical_real_speed := fun _ band i z kept hz => (angularSpeed band i z kept hz).2
    vertical_jets := fun _ band i r z kept hr hr2 hz => by
      obtain ⟨_, hit, _⟩ := range band z hz
      have h := (jetsAt z.re hz.1 band i kept).2.1 z.im hit r hr hr2
      rw [realJet, ← iteratedDeriv_eq_iterate]
      exact h.trans ((up _ (f1 i z.re hz.1)).trans (enlarge (f1 i z.re hz.1) Bpos.le LB qpower))
    vertical_gap_jets := fun _ band i j r z kept o hr hr2 hz => by
      obtain ⟨_, hit, _⟩ := range band z hz
      have h := (jetsAt z.re hz.1 band i kept).2.2.2.2 j o z.im hit r hr hr2
      rw [realJet, ← iteratedDeriv_eq_iterate]
      exact h.trans ((up _ (g1 i j o z.re hz.1)).trans (enlarge (g1 i j o z.re hz.1) Bpos.le LB qpower))
    free_jets := fun band l r z kept hrN hz => by
      obtain ⟨identity, hit, onD⟩ := range band z hz
      let g : ℂ → ℂ := fun z => Complex.exp (P.freeLog z l)
      have logEntire : AnalyticOnNhd ℂ (fun z => P.freeLog z l) univ := fun z hz =>
        ((ContinuousLinearMap.proj l : ComplexSpace k →L[ℂ] ℂ).analyticAt _).comp
          (FreePath.analytic_freeLog_of_followsFreeRules P rules z hz)
      have entire : AnalyticOnNhd ℂ g univ := fun z hz => (logEntire z hz).cexp
      have own : z.im ∈ nodeSegment P z.re (F.freeNode l) := by
        have le : 8 / P.rate band z.re ≤ 8 / P.rate (F.freeNode l) z.re :=
          div_le_div_of_nonneg_left (by norm_num) (Λpos _ z.re hz.1) (ordered _ _ kept z.re hz.1)
        exact Ioo_subset_Ioo (neg_le_neg le) le hit
      have norm : ‖realJet r (fun u : ℝ => Complex.exp (P.freeLog ((u : ℂ) + Complex.I * z.im) l)) z.re‖ =
          ‖iteratedDeriv r (fun w : ℝ => Complex.exp (freeTrace P z.re l w)) z.im‖ := by
        rw [realJet, ← iteratedDeriv_eq_iterate]
        exact norm_horizontalJet_eq_vertical entire r z.re z.im
      rw [norm]
      have base := crude P z.re rules (colc z.re hz.1) l
      have U : IsOpen (nodeSegment P z.re (F.freeNode l)) := isOpen_Ioo
      have h := norm_iteratedDeriv_cexp_le (𝕜 := ℝ) U (freeTrace_smooth P rules z.re l _) own r (Real.exp_pos _).le
        (fun t ht htr => base z.im own t ht (htr.trans hrN))
      have X1 := f1 (F.freeNode l) z.re hz.1
      have reBound : (freeTrace P z.re l z.im).re ≤ P.referenceLog (F.freeNode l) z.re + 1 := by
        have a := (angular band (F.freeNode l) z kept hz).1
        have e : D.logarithm (F.freeNode l) z = freeTrace P z.re l z.im := by
          rw [D.free_identity z onD l]
          simp only [freeTrace, ← identity]
        rw [e] at a
        have s := small z.re (((le_max_right _ _).trans clockStart).trans hz.1.le)
        have s' : error.value z.re < 1 := s
        linarith only [(abs_le.mp a).2, s']
      have size : ‖Complex.exp (freeTrace P z.re l z.im)‖ ≤ Real.exp 1 * Real.exp (P.referenceLog (F.freeNode l) z.re) := by
        rw [Complex.norm_exp, ← Real.exp_add, add_comm (1 : ℝ)]
        exact Real.exp_le_exp.mpr reBound
      have fact : (r.factorial : ℝ) * 4 ^ r * (1 + Real.exp (Kc * P.referenceLog (F.freeNode l) z.re)) ^ r ≤
          (N.factorial : ℝ) * 4 ^ N * (1 + Real.exp (Kc * P.referenceLog (F.freeNode l) z.re)) ^ N := by
        have a : (r.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hrN
        have b : (4 : ℝ) ^ r ≤ 4 ^ N := pow_le_pow_right₀ (by norm_num) hrN
        have c : (1 + Real.exp (Kc * P.referenceLog (F.freeNode l) z.re)) ^ r ≤
            (1 + Real.exp (Kc * P.referenceLog (F.freeNode l) z.re)) ^ N :=
          pow_le_pow_right₀ (by linarith only [Real.exp_pos (Kc * P.referenceLog (F.freeNode l) z.re)]) hrN
        exact mul_le_mul (mul_le_mul a b (by positivity) (by positivity)) c (by positivity) (by positivity)
      set X := P.referenceLog (F.freeNode l) z.re
      calc _ ≤ _ := h
        _ ≤ Real.exp 1 * Real.exp X * ((N.factorial : ℝ) * 4 ^ N * (1 + Real.exp (Kc * X)) ^ N) :=
            mul_le_mul size fact (by positivity) (by positivity)
        _ = Real.exp (1 * X) * (Real.exp 1 * ((N.factorial : ℝ) * 4 ^ N) * (1 + Real.exp (Kc * X)) ^ N) := by
            rw [one_mul]; ring
        _ ≤ Real.exp (1 * X) * Real.exp ((Real.exp 1 * ((N.factorial : ℝ) * 4 ^ N) + N * (Kc + 1)) * X) :=
            mul_le_mul_of_nonneg_left (crude_absorb (by positivity) nonnegc X1 N) (Real.exp_pos _).le
        _ = Real.exp (Kf * X) := by rw [← Real.exp_add]; dsimp only [Kf]; ring_nf
        _ ≤ _ := crude_mono (LKf.trans (le_max_left _ _)) X1
    exceptional_error := Ex
    exceptional := fun j h loss u past => (exceptional j h loss u past).trans
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (marks j)) le_rfl)
    exceptional_speed := fun j h u past large =>
      (div_le_div_of_nonneg_left (by positivity) Kxpos (le_max_right _ _)).trans
        (speed Kxpos j h u past ((le_max_right _ _).trans_lt large))
    horizontal_phase := horizontal }
  exact ⟨H, rfl, rfl, rfl, rfl⟩

/-- The path estimates of a smooth determination over regular real columns, for any marks whose
exceptional costs are paid. Source: `02-flags.tex:352–407,495–552,793–835`. -/
theorem trialPathEstimates (F : FlagSignature m k) {K M width : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (widthPositive : 0 < width) (p N : ℕ) :
    ∃ (floor clock L : ℝ) (power : ℕ) (error : VanishingModulus), 2 ≤ floor ∧ 0 < L ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (start : ℝ) (Kx : ℝ) (Ex : ℕ → VanishingModulus),
        P.start ≤ start → clock ≤ start → FollowsFreeRules P → P.domain = univ →
        (∀ i, Tendsto (P.referenceLog i) atTop atTop) → (∀ i, Tendsto (P.rate i) atTop atTop) →
        (∀ i j, i < j → Tendsto (fun u => P.referenceLog i u - P.referenceLog j u) atTop atTop) →
        (∀ u, start < u → TrialColumn P u floor K p) →
        (∀ u, start < u → TrialJetData P u K M (max N 2) p) →
        (∀ u, start < u → TrialBackground P D u M width) →
        (∀ i, ∃ c : ℝ, ∀ z : ℂ, start < z.re → |z.im| < width →
          ‖fderiv ℝ (fun w => D.background w i) z 1 +
            Complex.I * fderiv ℝ (fun w => D.background w i) z Complex.I‖ ≤ c * |z.im|) →
        (∀ (j : Fin m) (h : 0 < j.val) (loss : ℕ) u, start < u →
          Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ u) ≤
            Kx * P.enteringExceptional j + (Ex loss).value u * P.scale j u / (1 + P.referenceLog j u) ^ loss) →
        (0 < Kx → ∀ (j : Fin m) (h : 0 < j.val) u, start < u → Kx < P.enteringExceptional j →
          Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / Kx ≤ P.rate ⟨j.val - 1, by omega⟩ u) →
        0 < Kx →
        ∃ H : PathEstimates P (fun _ _ => D) N 4 start,
          H.constant = max L Kx ∧ H.polylogPower = power ∧ H.error = error ∧ H.exceptional_error = Ex := by
  obtain ⟨floorr, Kr, qr, _, nonnegr, real⟩ := trialReference_jets F hK hM (max N 2) p
  obtain ⟨floor, clock, L, power, error, two, Lpos, assemble⟩ := trialPathEstimates_of_jets F hK hM nonnegr widthPositive p qr N
  refine ⟨max floor floorr, clock, L, power, error, two.trans (le_max_left _ _), Lpos, ?_⟩
  intro P D start Kx Ex pathStart clockStart rules whole diverges rateDiverges gapDiverges columns data
  have col (u : ℝ) (past : start < u) {low : ℝ} (le : low ≤ max floor floorr) : TrialColumn P u low K p :=
    { columns u past with
      column := (columns u past).column.mono le
      speed := fun i => le.trans ((columns u past).speed i) }
  exact assemble P D start Kx Ex pathStart clockStart rules whole diverges rateDiverges gapDiverges
    (fun u past => col u past (le_max_left _ _))
    (fun u past => real P u (col u past (le_max_right _ _)) (data u past))

#print axioms trialPathEstimates_of_jets
#print axioms trialPathEstimates

end Hilbert16.CleanRoom
