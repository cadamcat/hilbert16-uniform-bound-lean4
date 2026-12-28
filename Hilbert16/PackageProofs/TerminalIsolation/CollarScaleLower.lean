import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Domains
/-!
# A positive scale real-part bound on thin good collars

Source: 03-separation.tex:132–147,1065–1116; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

private def terminalSignedPhase {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) (j l : Fin m) (u v : ℝ) : ℝ :=
  lateralSign sign * ((geometry.determination sign j).logarithm l (atHeight sign u v)).im

private theorem atHeight_signedHeight_local (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [atHeight, signedHeight, lateralSign]

private theorem atHeight_re_local (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).re = u := by simp [atHeight]

private theorem signedHeight_atHeight_local (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private theorem hasDerivAt_terminalSignedPhase {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ}
    (hv : atHeight sign u v ∈ (geometry.room sign j).domain) :
    HasDerivAt (terminalSignedPhase geometry sign j l u)
      (fderiv ℝ (fun w => ((geometry.determination sign j).logarithm l w).im)
        (atHeight sign u v) Complex.I) v := by
  let g : ℂ → ℝ := fun w => ((geometry.determination sign j).logarithm l w).im
  have hlog := ((geometry.determination sign j).logarithm_smooth l).contDiffAt
    ((geometry.determination sign j).domain_open.mem_nhds (geometry.domain_inside sign j hv))
  have hg : DifferentiableAt ℝ g (atHeight sign u v) :=
    Complex.imCLM.differentiableAt.comp _ (hlog.differentiableAt (by simp))
  have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := v))
  have hatt : HasDerivAt (fun t => atHeight sign u t)
      ((lateralSign sign : ℂ) * Complex.I) v := by
    simpa [atHeight, mul_comm, mul_left_comm, mul_assoc] using
      (hof.mul_const ((lateralSign sign : ℂ) * Complex.I)).const_add (u : ℂ)
  have hphase := (hg.hasFDerivAt.comp_hasDerivAt v hatt).const_mul (lateralSign sign)
  change HasDerivAt
    (fun t => lateralSign sign *
      ((geometry.determination sign j).logarithm l (atHeight sign u t)).im) _ v
  cases sign <;> simpa [lateralSign, g, map_neg] using hphase

private theorem terminalSignedPhase_abs_diff {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u v good : ℝ} (hu : (geometry.room sign j).start < u)
    (hv : v ∈ Set.Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u))
    (hgood : good ∈ Set.Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u)) :
    |terminalSignedPhase geometry sign j j u v - terminalSignedPhase geometry sign j j u good| ≤
      (1 + geometry.error.value u) * P.rate j u * |v - good| := by
  by_cases hvg : v = good
  · simp [hvg]
  · let phi := terminalSignedPhase geometry sign j j u
    let phi' : ℝ → ℝ := fun t =>
      fderiv ℝ (fun w => ((geometry.determination sign j).logarithm j w).im)
        (atHeight sign u t) Complex.I
    let lo := min v good
    let hi := max v good
    have hlohi : lo < hi := by
      rcases lt_trichotomy v good with h | h | h
      · simpa [lo, hi, min_eq_left h.le, max_eq_right h.le] using h
      · exact absurd h hvg
      · simpa [lo, hi, min_eq_right h.le, max_eq_left h.le] using h
    have hlow : (geometry.room sign j).lower u < lo := by
      rw [lt_min_iff]
      exact ⟨hv.1, hgood.1⟩
    have hhigh : hi < (geometry.room sign j).upper u := by
      rw [max_lt_iff]
      exact ⟨hv.2, hgood.2⟩
    have hseg (t : ℝ) (ht : t ∈ Set.Icc lo hi) :
        t ∈ Set.Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u) :=
      ⟨lt_of_lt_of_le hlow ht.1, lt_of_le_of_lt ht.2 hhigh⟩
    have hdom (t : ℝ) (ht : t ∈ Set.Ioo ((geometry.room sign j).lower u)
        ((geometry.room sign j).upper u)) :
        atHeight sign u t ∈ (geometry.room sign j).domain := by
      rw [BandRoom.domain]
      simp only [Set.mem_setOf_eq, atHeight_re_local, signedHeight_atHeight_local]
      exact ⟨hu, ht.1, ht.2⟩
    have hcont : ContinuousOn phi (Set.Icc lo hi) := by
      intro t ht
      simpa [phi] using
        (hasDerivAt_terminalSignedPhase geometry (l := j) (hdom t (hseg t ht))).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo lo hi, HasDerivAt phi (phi' t) t := by
      intro t ht
      simpa [phi, phi'] using
        hasDerivAt_terminalSignedPhase geometry (l := j)
          (hdom t (hseg t ⟨ht.1.le, ht.2.le⟩))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope phi phi' hlohi hcont hderiv
    have hcdom : atHeight sign u c ∈ (geometry.room sign j).domain :=
      hdom c (hseg c ⟨hc.1.le, hc.2.le⟩)
    have hspeed := geometry.angular_speed sign j j (atHeight sign u c) le_rfl hcdom
    have hspeed' : |phi' c - P.rate j u| ≤ geometry.error.value u * P.rate j u := by
      have h := hspeed
      rw [atHeight_re_local] at h
      simpa [phi'] using h
    have hrate : 0 ≤ P.rate j u := (geometry.rates_positive sign j u hu).le
    have hphi : |phi' c| ≤ (1 + geometry.error.value u) * P.rate j u := by
      calc
        |phi' c| = |(phi' c - P.rate j u) + P.rate j u| := by rw [sub_add_cancel]
        _ ≤ |phi' c - P.rate j u| + |P.rate j u| := abs_add_le _ _
        _ ≤ geometry.error.value u * P.rate j u + P.rate j u :=
          add_le_add hspeed' (le_of_eq (abs_of_nonneg hrate))
        _ = (1 + geometry.error.value u) * P.rate j u := by ring
    have hmul : phi' c * (hi - lo) = phi hi - phi lo := by
      rw [eq_div_iff (sub_ne_zero.mpr hlohi.ne')] at hslope
      exact hslope
    have hdiff : |phi hi - phi lo| ≤ (1 + geometry.error.value u) * P.rate j u * (hi - lo) := by
      rw [← hmul, abs_mul, abs_of_pos (sub_pos.mpr hlohi)]
      exact mul_le_mul_of_nonneg_right hphi (sub_nonneg.mpr hlohi.le)
    have hspan : |v - good| = hi - lo := by
      rcases le_total v good with h | h
      · rw [show lo = v from min_eq_left h, show hi = good from max_eq_right h,
          abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [show lo = good from min_eq_right h, show hi = v from max_eq_left h,
          abs_of_nonneg (sub_nonneg.mpr h)]
    have hphase : |phi v - phi good| = |phi hi - phi lo| := by
      rcases le_total v good with h | h
      · rw [show lo = v from min_eq_left h, show hi = good from max_eq_right h, abs_sub_comm]
      · rw [show lo = good from min_eq_right h, show hi = v from max_eq_left h]
    calc
      |phi v - phi good| = |phi hi - phi lo| := hphase
      _ ≤ (1 + geometry.error.value u) * P.rate j u * (hi - lo) := hdiff
      _ = (1 + geometry.error.value u) * P.rate j u * |v - good| := by rw [hspan]

theorem terminalQuarterCollarThin (rate epsilon width error : ℝ)
    (hrate : 0 < rate) (hepsilon : 0 ≤ epsilon) (herror0 : 0 ≤ error)
    (herror : error ≤ 1 / 100) (hwidth : width ≤ epsilon / (4 * rate ^ 2)) :
    (1 + error) * rate * width ≤ epsilon / (2 * rate) := by
  have hK : 0 ≤ (1 + error) * rate := by nlinarith
  have h1 : (1 + error) * rate * width ≤
      (1 + error) * rate * (epsilon / (4 * rate ^ 2)) :=
    mul_le_mul_of_nonneg_left hwidth hK
  have h2 : (1 + error) * rate * (epsilon / (4 * rate ^ 2)) =
      (1 + error) * epsilon / (4 * rate) := by
    have hrate0 : rate ≠ 0 := hrate.ne'
    field_simp [hrate0]
  have hcoeff : (1 + error) / 4 ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have h3 : (1 + error) * epsilon / (4 * rate) ≤ epsilon / (2 * rate) := by
    have hquot : 0 ≤ epsilon / rate := div_nonneg hepsilon hrate.le
    calc
      (1 + error) * epsilon / (4 * rate) = ((1 + error) / 4) * (epsilon / rate) := by ring
      _ ≤ (1 / 2) * (epsilon / rate) := mul_le_mul_of_nonneg_right hcoeff hquot
      _ = epsilon / (2 * rate) := by ring
  calc
    (1 + error) * rate * width ≤
        (1 + error) * rate * (epsilon / (4 * rate ^ 2)) := h1
    _ = (1 + error) * epsilon / (4 * rate) := h2
    _ ≤ epsilon / (2 * rate) := h3

private theorem terminalExp_log_re_lower {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) :
    Real.exp (P.referenceLog j z.re) * Real.exp (-geometry.error.value z.re) ≤
      Real.exp (((geometry.determination sign j).logarithm j z).re) := by
  have hreal := geometry.angular_real sign j j z le_rfl hz
  have hlow : P.referenceLog j z.re - geometry.error.value z.re ≤
      ((geometry.determination sign j).logarithm j z).re := by
    linarith [(abs_le.mp hreal).1]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hlow])

theorem terminalCollarScale_re_lower {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    (z : ℂ) (hz : z ∈ (geometry.room sign j).collar)
    (hthin : (1 + geometry.error.value z.re) * P.rate j z.re *
        (geometry.room sign j).collarWidth z.re ≤ geometry.epsilon j / (2 * P.rate j z.re)) :
    Real.exp (-geometry.error.value z.re) * geometry.epsilon j * P.joinCost j z.re / 2 ≤
      ((geometry.determination sign j).scale j z).re := by
  let u := z.re
  let v := signedHeight sign z
  let good := (geometry.room sign j).good u
  have hu : (geometry.room sign j).start < u := hz.1.1
  have hord := (geometry.room sign j).ordered u hu
  have hvMem : v ∈ Set.Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u) := by
    have hband := hz.1
    change (geometry.room sign j).start < z.re ∧
      (geometry.room sign j).lower z.re < signedHeight sign z ∧
        signedHeight sign z < (geometry.room sign j).upper z.re at hband
    rcases hband with ⟨_, hlow, hhigh⟩
    exact ⟨by simpa [u, v] using hlow, by simpa [u, v] using hhigh⟩
  have hgoodInfo := goodContour_mem_room geometry sign j hu
  have hgoodMem : good ∈ Set.Ioo ((geometry.room sign j).lower u)
      ((geometry.room sign j).upper u) := by
    have hroomGood := hgoodInfo.1
    have hlow := hroomGood.2.1
    have hupper := hroomGood.2.2
    rw [atHeight_re_local, signedHeight_atHeight_local] at hlow hupper
    simpa [good] using ⟨hlow, hupper⟩
  have hrate : 0 < P.rate j u := geometry.rates_positive sign j u hu
  have hosc := terminalSignedPhase_abs_diff geometry sign j hu hvMem hgoodMem
  have hK : 0 < (1 + geometry.error.value u) * P.rate j u := by
    nlinarith [geometry.error.nonnegative u]
  have hphase : |terminalSignedPhase geometry sign j j u v -
      terminalSignedPhase geometry sign j j u good| < geometry.epsilon j / (2 * P.rate j u) := by
    calc
      _ ≤ (1 + geometry.error.value u) * P.rate j u * |v - good| := hosc
      _ < (1 + geometry.error.value u) * P.rate j u * (geometry.room sign j).collarWidth u :=
        mul_lt_mul_of_pos_left hz.2 hK
      _ ≤ geometry.epsilon j / (2 * P.rate j u) := hthin
  have hcos_phase (t : ℝ) :
      Real.cos (terminalSignedPhase geometry sign j j u t) =
        Real.cos (((geometry.determination sign j).logarithm j (atHeight sign u t)).im) := by
    cases sign <;> simp [terminalSignedPhase, lateralSign, Real.cos_neg]
  have hcosGood : Real.cos (terminalSignedPhase geometry sign j j u good) =
      geometry.epsilon j / P.rate j u := by
    rw [hcos_phase good]
    exact geometry.good_equation sign j u hu
  have hcosLip := Real.abs_cos_sub_cos_le
    (terminalSignedPhase geometry sign j j u v)
    (terminalSignedPhase geometry sign j j u good)
  have hcosV : geometry.epsilon j / (2 * P.rate j u) ≤
      Real.cos (terminalSignedPhase geometry sign j j u v) := by
    have hdrop : Real.cos (terminalSignedPhase geometry sign j j u good) -
        |terminalSignedPhase geometry sign j j u v -
          terminalSignedPhase geometry sign j j u good| ≤
          Real.cos (terminalSignedPhase geometry sign j j u v) := by
      linarith [(abs_le.mp hcosLip).1]
    have hhalf : geometry.epsilon j / (2 * P.rate j u) ≤
        geometry.epsilon j / P.rate j u -
          |terminalSignedPhase geometry sign j j u v -
            terminalSignedPhase geometry sign j j u good| := by
      have hsub : geometry.epsilon j / P.rate j u -
          geometry.epsilon j / (2 * P.rate j u) =
            geometry.epsilon j / (2 * P.rate j u) := by ring
      linarith [hphase.le, hsub, geometry.epsilon_positive j, hrate]
    linarith [hdrop, hhalf, hcosGood]
  have hzAt : atHeight sign u v = z := by
    dsimp [u, v]
    exact atHeight_signedHeight_local sign z
  have hexp := terminalExp_log_re_lower geometry sign j hz.1
  rw [BandDetermination.scale, Complex.exp_re]
  have hcosAt : Real.cos (((geometry.determination sign j).logarithm j z).im) =
      Real.cos (terminalSignedPhase geometry sign j j u v) := by
    have h := hcos_phase v
    rw [hzAt] at h
    exact h.symm
  rw [hcosAt]
  calc
    Real.exp (-geometry.error.value u) * geometry.epsilon j * P.joinCost j u / 2
        = Real.exp (P.referenceLog j u) * Real.exp (-geometry.error.value u) *
            (geometry.epsilon j / (2 * P.rate j u)) := by
          rw [FreePath.joinCost, FreePath.scale]
          ring
    _ ≤ Real.exp (((geometry.determination sign j).logarithm j z).re) *
          (geometry.epsilon j / (2 * P.rate j u)) :=
        mul_le_mul_of_nonneg_right hexp
          (div_nonneg (geometry.epsilon_positive j).le (by positivity))
    _ ≤ Real.exp (((geometry.determination sign j).logarithm j z).re) *
          Real.cos (terminalSignedPhase geometry sign j j u v) :=
        mul_le_mul_of_nonneg_left hcosV (Real.exp_pos _).le

end Hilbert16.PackageProofs.TerminalIsolation
