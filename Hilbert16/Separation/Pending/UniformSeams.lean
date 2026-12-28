import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SeamCutoffs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.StateSeams
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# Seam cutoffs of a family with one derivative loss

With one slope bound of the good contours and one family of smooth widths along `readyFilter`,
the smooth seam cutoffs centred at the good contours of every member have one vanishing
derivative loss against the join cost, at every point ready for one gated threshold.
Source: 03-separation.tex:270–294,379–411.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem familyGate_append {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {H₁ H₂ : RateThreshold m}
    (h₁ : familyGate A H₁) (h₂ : familyGate A H₂) :
    familyGate A ⟨H₁.comparisons ++ H₂.comparisons⟩ := by
  intro e he
  exact (List.mem_append.mp he).elim (h₁ e) (h₂ e)

private theorem thresholdAbove_append_left {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H₁ H₂ : RateThreshold m) :
    ThresholdAbove A ⟨H₁.comparisons ++ H₂.comparisons⟩ H₁ := by
  intro i u hu e he
  exact hu e (List.mem_append_left _ he)

private theorem thresholdAbove_append_right {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H₁ H₂ : RateThreshold m) :
    ThresholdAbove A ⟨H₁.comparisons ++ H₂.comparisons⟩ H₂ := by
  intro i u hu e he
  exact hu e (List.mem_append_right _ he)

private theorem exists_gated_threshold_above {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {H₁ H₂ : RateThreshold m} (h₁ : familyGate A H₁)
    (h₂ : familyGate A H₂) :
    ∃ H : RateThreshold m, familyGate A H ∧ ThresholdAbove A H H₁ ∧ ThresholdAbove A H H₂ :=
  ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, familyGate_append A h₁ h₂,
    thresholdAbove_append_left A H₁ H₂, thresholdAbove_append_right A H₁ H₂⟩

private def seamCutoffOf {sign : Bool} (B : BandRoom sign)
    (g w : ℝ → ℝ)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi B.start))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi B.start))
    (hw_pos : ∀ u, B.start < u → 0 < w u) :
    SeamCutoff B.collar where
  value := seamCutoffValue sign g w
  smooth := (seamCutoffValue_contDiffOn hg hw hw_pos).mono (fun _ hz => hz.1.1)
  real_range := fun z _ => seamCutoffValue_mem_real_Icc sign g w z

private theorem seamCutoffOf_left {sign : Bool} (B : BandRoom sign)
    (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi B.start))
    (hw_pos : ∀ u, B.start < u → 0 < w u)
    (hw_le : ∀ u, B.start < u → w u ≤ B.collarWidth u)
    {z : ℂ} (hz : z ∈ B.collar)
    (h : signedHeight sign z ≤ B.good z.re - B.collarWidth z.re / 2) :
    (seamCutoffOf B B.good w B.smooth_good hw hw_pos).value z = 0 := by
  have hleft : ∀ u, B.start < u → B.good u - B.collarWidth u / 2 ≤ B.good u - w u / 2 := by
    intro u hu
    have := hw_le u hu
    linarith
  exact BandRoom.smoothSeamCutoffOf_join_left B B.good w B.smooth_good hw hw_pos hleft hz h

private theorem seamCutoffOf_right {sign : Bool} (B : BandRoom sign)
    (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi B.start))
    (hw_pos : ∀ u, B.start < u → 0 < w u)
    (hw_le : ∀ u, B.start < u → w u ≤ B.collarWidth u)
    {z : ℂ} (hz : z ∈ B.collar)
    (h : B.good z.re + B.collarWidth z.re / 2 ≤ signedHeight sign z) :
    (seamCutoffOf B B.good w B.smooth_good hw hw_pos).value z = 1 := by
  have hright : ∀ u, B.start < u → B.good u + w u / 2 ≤ B.good u + B.collarWidth u / 2 := by
    intro u hu
    have := hw_le u hu
    linarith
  exact BandRoom.smoothSeamCutoffOf_join_right B B.good w B.smooth_good hw hw_pos hright hz h

private theorem hasFDerivAt_signedHeight (sign : Bool) (z : ℂ) :
    HasFDerivAt (signedHeight sign) ((lateralSign sign) • Complex.imCLM) z := by
  unfold signedHeight
  exact Complex.imCLM.hasFDerivAt.const_smul (lateralSign sign)

private theorem fderiv_eq_deriv_line (F : ℂ → ℂ) (z v : ℂ) (hF : DifferentiableAt ℝ F z) :
    fderiv ℝ F z v = deriv (fun t : ℝ => F (z + (t : ℂ) * v)) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => z + (t : ℂ) * v) v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v
    simpa using this.const_add z
  have hF' : HasFDerivAt F (fderiv ℝ F z) (z + ((0 : ℝ) : ℂ) * v) := by
    simpa using hF.hasFDerivAt
  have hcomp := HasFDerivAt.comp_hasDerivAt 0 hF' hγ
  exact hcomp.deriv.symm

private theorem hasDerivAt_smoothTransition_comp (f : ℝ → ℝ) (f' : ℝ) (x : ℝ)
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s : ℝ => ((Real.smoothTransition (f s) : ℝ) : ℂ))
      ((deriv Real.smoothTransition (f x) * f' : ℝ) : ℂ) x := by
  have hdiff : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (f x)) (f x) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable_one (f x)).hasDerivAt
  exact (hdiff.comp x hf).ofReal_comp

private theorem hasDerivAt_smoothTransition_affine (A B t : ℝ) :
    HasDerivAt (fun s : ℝ => ((Real.smoothTransition (A + s * B) : ℝ) : ℂ))
      ((deriv Real.smoothTransition (A + t * B) * B : ℝ) : ℂ) t := by
  have hlin : HasDerivAt (fun s : ℝ => A + s * B) B t := by
    have h1 := (hasDerivAt_id t).mul_const B
    simpa using h1.const_add A
  exact hasDerivAt_smoothTransition_comp (fun s => A + s * B) B t hlin

private theorem deriv_seamCutoffValue_I (sign : Bool) (g w : ℝ → ℝ) (z : ℂ) :
    deriv (fun t : ℝ => seamCutoffValue sign g w (z + (t : ℂ) * Complex.I)) 0 =
      ((deriv Real.smoothTransition (1 / 2 + (signedHeight sign z - g z.re) / w z.re) *
        (lateralSign sign / w z.re) : ℝ) : ℂ) := by
  have heq : (fun t : ℝ => seamCutoffValue sign g w (z + (t : ℂ) * Complex.I)) =
      fun t : ℝ => ((Real.smoothTransition ((1 / 2 + (signedHeight sign z - g z.re) / w z.re) +
        t * (lateralSign sign / w z.re)) : ℝ) : ℂ) := by
    ext t
    unfold seamCutoffValue signedHeight
    congr 2
    have hre : (z + (t : ℂ) * Complex.I).re = z.re := by simp
    have him : (z + (t : ℂ) * Complex.I).im = z.im + t := by simp
    rw [hre, him]
    ring
  rw [heq]
  have hd := (hasDerivAt_smoothTransition_affine
    (1 / 2 + (signedHeight sign z - g z.re) / w z.re)
    (lateralSign sign / w z.re) 0).deriv
  simpa using hd

private theorem seam_abs_lateralSign (sign : Bool) : |lateralSign sign| = 1 := by
  cases sign <;> simp [lateralSign]

private theorem norm_deriv_seamCutoffValue_I (sign : Bool) (g w : ℝ → ℝ) (z : ℂ)
    (M : ℝ) (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (hw : 0 < w z.re) :
    ‖deriv (fun t : ℝ => seamCutoffValue sign g w (z + (t : ℂ) * Complex.I)) 0‖ ≤ M / w z.re := by
  rw [deriv_seamCutoffValue_I]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hM' : |deriv Real.smoothTransition (1 / 2 + (signedHeight sign z - g z.re) / w z.re)| ≤ M :=
    hM _
  have hlat : |lateralSign sign / w z.re| = 1 / w z.re := by
    rw [abs_div, seam_abs_lateralSign, abs_of_pos hw]
  rw [hlat, div_eq_mul_one_div M]
  exact mul_le_mul_of_nonneg_right hM' (by positivity)

private theorem abs_deriv_smoothTransition_mul_sub_half (s : ℝ) (M : ℝ)
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) (hM0 : 0 ≤ M) :
    |deriv Real.smoothTransition s * (s - 1 / 2)| ≤ M := by
  rcases lt_or_ge s 0 with hs0 | hs0
  · have heq : Set.EqOn Real.smoothTransition (fun _ => 0) (Set.Iio 0) :=
      fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
    have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 :=
      heq.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hs0)
    have hd : deriv Real.smoothTransition s = 0 := by
      rw [hev.deriv_eq, deriv_const]
    rw [hd, MulZeroClass.zero_mul, abs_zero]
    exact hM0
  · rcases le_or_gt s 1 with hs1 | hs1
    · rw [abs_mul]
      have hs_half : |s - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith
      have h1 : |deriv Real.smoothTransition s| * |s - 1 / 2| ≤ M * (1 / 2) :=
        mul_le_mul (hM s) hs_half (abs_nonneg _) hM0
      linarith
    · have heq : Set.EqOn Real.smoothTransition (fun _ => 1) (Set.Ioi 1) :=
        fun y hy => Real.smoothTransition.one_of_one_le hy.le
      have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 :=
        heq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs1)
      have hd : deriv Real.smoothTransition s = 0 := by
        rw [hev.deriv_eq, deriv_const]
      rw [hd, MulZeroClass.zero_mul, abs_zero]
      exact hM0

private theorem hasDerivAt_seamCutoffValue_one (sign : Bool) (g w : ℝ → ℝ) (z : ℂ)
    (hg : DifferentiableAt ℝ g z.re) (hw : DifferentiableAt ℝ w z.re) (hw0 : w z.re ≠ 0) :
    HasDerivAt (fun t : ℝ => seamCutoffValue sign g w (z + (t : ℂ)))
      ((deriv Real.smoothTransition (1 / 2 + (signedHeight sign z - g z.re) / w z.re) *
        ((-deriv g z.re * w z.re - (signedHeight sign z - g z.re) * deriv w z.re) / (w z.re) ^ 2) : ℝ) : ℂ) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => z.re + t) 1 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_add z.re
  have hg0 : HasDerivAt g (deriv g z.re) (z.re + 0) := by
    rw [add_zero]
    exact hg.hasDerivAt
  have hw0' : HasDerivAt w (deriv w z.re) (z.re + 0) := by
    rw [add_zero]
    exact hw.hasDerivAt
  have hw_ne : w (z.re + 0) ≠ 0 := by
    rw [add_zero]
    exact hw0
  have hg' : HasDerivAt (fun t : ℝ => g (z.re + t)) (deriv g z.re) 0 := by
    have h := hg0.comp 0 hlin
    rw [mul_one] at h
    exact h
  have hw' : HasDerivAt (fun t : ℝ => w (z.re + t)) (deriv w z.re) 0 := by
    have h := hw0'.comp 0 hlin
    rw [mul_one] at h
    exact h
  have hnum : HasDerivAt (fun t : ℝ => signedHeight sign z - g (z.re + t)) (-deriv g z.re) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (signedHeight sign z)).sub hg'
    rw [zero_sub] at h
    exact h
  have hdiv : HasDerivAt (fun t : ℝ => (signedHeight sign z - g (z.re + t)) / w (z.re + t))
      (((-deriv g z.re) * w z.re - (signedHeight sign z - g z.re) * deriv w z.re) / (w z.re) ^ 2) 0 := by
    have h := hnum.div hw' hw_ne
    rw [add_zero] at h
    exact h
  have harg : HasDerivAt (fun t : ℝ => 1 / 2 + (signedHeight sign z - g (z.re + t)) / w (z.re + t))
      (((-deriv g z.re) * w z.re - (signedHeight sign z - g z.re) * deriv w z.re) / (w z.re) ^ 2) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).add hdiv
    rw [zero_add] at h
    exact h
  have hcomp := hasDerivAt_smoothTransition_comp
    (fun t => 1 / 2 + (signedHeight sign z - g (z.re + t)) / w (z.re + t)) _ 0 harg
  have hcomp' : HasDerivAt (fun s => ((Real.smoothTransition (1 / 2 + (signedHeight sign z - g (z.re + s)) / w (z.re + s)) : ℝ) : ℂ))
      ((deriv Real.smoothTransition (1 / 2 + (signedHeight sign z - g z.re) / w z.re) *
        ((-deriv g z.re * w z.re - (signedHeight sign z - g z.re) * deriv w z.re) / (w z.re) ^ 2) : ℝ) : ℂ) 0 := by
    rw [add_zero] at hcomp
    exact hcomp
  have heq : (fun t : ℝ => seamCutoffValue sign g w (z + (t : ℂ))) =
      fun t : ℝ => ((Real.smoothTransition (1 / 2 + (signedHeight sign z - g (z.re + t)) / w (z.re + t)) : ℝ) : ℂ) := by
    ext t
    simp only [seamCutoffValue, Complex.add_re, Complex.ofReal_re]
    congr 2
    congr 2
    simp only [signedHeight, Complex.add_im, Complex.ofReal_im, add_zero]
  exact heq ▸ hcomp'

private theorem norm_deriv_seamCutoffValue_one (sign : Bool) (g w : ℝ → ℝ) (z : ℂ)
    (M : ℝ) (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) (hM0 : 0 ≤ M)
    (hg : DifferentiableAt ℝ g z.re) (hw : DifferentiableAt ℝ w z.re) (hwpos : 0 < w z.re) :
    ‖deriv (fun t : ℝ => seamCutoffValue sign g w (z + (t : ℂ))) 0‖ ≤
      M * (|deriv g z.re| + |deriv w z.re|) / w z.re := by
  have hd := (hasDerivAt_seamCutoffValue_one sign g w z hg hw hwpos.ne').deriv
  rw [hd, Complex.norm_real, Real.norm_eq_abs]
  set s := 1 / 2 + (signedHeight sign z - g z.re) / w z.re
  set D := deriv Real.smoothTransition s
  have hsplit : D * ((-deriv g z.re * w z.re - (signedHeight sign z - g z.re) * deriv w z.re) / (w z.re) ^ 2) =
      - (D * (deriv g z.re / w z.re)) - (D * (s - 1 / 2)) * (deriv w z.re / w z.re) := by
    dsimp [s]
    have hw_ne := hwpos.ne'
    have hw_sq : (w z.re) ^ 2 = w z.re * w z.re := by ring
    rw [hw_sq]
    field_simp
    ring
  rw [hsplit]
  have htri := abs_sub (- (D * (deriv g z.re / w z.re))) ((D * (s - 1 / 2)) * (deriv w z.re / w z.re))
  refine htri.trans ?_
  simp only [abs_neg, abs_mul, abs_div, abs_of_pos hwpos]
  have h1 : |D| * (|deriv g z.re| / w z.re) ≤ M * (|deriv g z.re| / w z.re) :=
    mul_le_mul_of_nonneg_right (hM s) (by positivity)
  have h2 : |D * (s - 1 / 2)| * (|deriv w z.re| / w z.re) ≤ M * (|deriv w z.re| / w z.re) :=
    mul_le_mul_of_nonneg_right (abs_deriv_smoothTransition_mul_sub_half s M hM hM0) (by positivity)
  have h2' : |D| * |s - 1 / 2| * (|deriv w z.re| / w z.re) ≤ M * (|deriv w z.re| / w z.re) := by
    rwa [← abs_mul]
  have hsum : M * (|deriv g z.re| / w z.re) + M * (|deriv w z.re| / w z.re) =
      M * (|deriv g z.re| + |deriv w z.re|) / w z.re := by ring
  linarith

private theorem exists_exp_div_pow_ge_quadratic (d A : ℝ) (P : ℕ)
    (hd : 0 < d) (hA : 0 < A) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ f : ℝ, T ≤ f →
      A * f ^ 2 ≤ Real.exp f / (d * (1 + f) ^ P) := by
  let D := d * (2 : ℝ) ^ P * A
  have hD : 0 < D := mul_pos (mul_pos hd (pow_pos (by norm_num) _)) hA
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop (P + 2) zero_lt_one).const_mul_left D).bound zero_lt_one
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpoly
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro f hf
  have hf1 : 1 ≤ f := (le_max_left _ _).trans hf
  have hf0 : 0 ≤ f := zero_le_one.trans hf1
  have hb := hT f ((le_max_right _ _).trans hf)
  rw [Real.norm_of_nonneg (mul_nonneg hD.le (pow_nonneg hf0 _)),
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hb
  rw [one_mul] at hb
  have hpow : (1 + f) ^ P ≤ (2 : ℝ) ^ P * f ^ P := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hquad : A * f ^ 2 * (d * (1 + f) ^ P) ≤ D * f ^ (P + 2) := by
    calc A * f ^ 2 * (d * (1 + f) ^ P)
      _ ≤ A * f ^ 2 * (d * ((2 : ℝ) ^ P * f ^ P)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hd.le) (by positivity)
      _ = D * f ^ (P + 2) := by
          dsimp [D]
          have hpow2 : f ^ 2 * f ^ P = f ^ (P + 2) := by
            rw [show P + 2 = 2 + P by omega, pow_add]
          calc A * f ^ 2 * (d * ((2 : ℝ) ^ P * f ^ P))
            _ = (d * (2 : ℝ) ^ P * A) * (f ^ 2 * f ^ P) := by ring
            _ = (d * (2 : ℝ) ^ P * A) * f ^ (P + 2) := by rw [hpow2]
  have hpos : 0 < d * (1 + f) ^ P := mul_pos hd (pow_pos (by linarith) _)
  rw [le_div_iff₀ hpos]
  exact hquad.trans hb

private theorem rate_le_poly {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {C0 : ℝ} {Pp : ℕ}
    (hC : geometry.constant ≤ C0) (hpoly : geometry.polylogPower ≤ Pp)
    (sign : Bool) (t : Fin m) {u : ℝ} (hu : (geometry.room sign t).start < u) :
    P.rate t u ≤ C0 * (1 + P.referenceLog t u) ^ (Pp + 1) := by
  have hgC := geometry.constant_positive
  have hC0 : 0 < C0 := hgC.trans_le hC
  set f := P.referenceLog t u with hf
  have hf1 : 1 < f := geometry.reference_positive sign t t u hu
  have hlogf : Real.log f ≤ f := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog0 : 0 ≤ Real.log f := Real.log_nonneg hf1.le
  have hrate := (geometry.real_rate_bounds sign t t u hu).2
  calc P.rate t u ≤ geometry.constant * f * (1 + Real.log f) ^ geometry.polylogPower := hrate
    _ ≤ C0 * (1 + f) * (1 + f) ^ Pp := by
        apply mul_le_mul (mul_le_mul hC (by linarith) (by linarith) hC0.le)
        · calc (1 + Real.log f) ^ geometry.polylogPower ≤ (1 + f) ^ geometry.polylogPower :=
                pow_le_pow_left₀ (by linarith) (by linarith) _
            _ ≤ (1 + f) ^ Pp := pow_le_pow_right₀ (by linarith) hpoly
        · positivity
        · positivity
    _ = C0 * (1 + f) ^ (Pp + 1) := by rw [pow_succ]; ring

private theorem differentiableAt_seamCutoffValue {sign : Bool} (B : BandRoom sign) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi B.start))
    (hw_pos : ∀ u, B.start < u → 0 < w u)
    {z : ℂ} (hz : B.start < z.re) :
    DifferentiableAt ℝ (seamCutoffValue sign B.good w) z := by
  have hdiff : ContDiffOn ℝ (⊤ : ℕ∞) (seamCutoffValue sign B.good w) {z : ℂ | B.start < z.re} :=
    seamCutoffValue_contDiffOn B.smooth_good hw hw_pos
  have hopen : IsOpen {z : ℂ | B.start < z.re} :=
    isOpen_Ioi.preimage Complex.continuous_re
  exact (hdiff.differentiableOn (by simp) z hz).differentiableAt (hopen.mem_nhds hz)

private theorem seam_logPlusNorm_le_of_norm_le_exp {x : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ‖x‖ ≤ Real.exp t) : logPlusNorm x ≤ t := by
  unfold logPlusNorm
  rw [Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))]
  exact max_le (by simpa using Real.one_le_exp ht) h

private theorem norm_fderiv_seamCutoffValue {sign : Bool} (B : BandRoom sign) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi B.start))
    (hw_pos : ∀ u, B.start < u → 0 < w u)
    (M : ℝ) (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) (hM0 : 0 ≤ M)
    {z : ℂ} (hz : B.start < z.re)
    (direction : ℂ) (hdir : direction ∈ ({1, Complex.I} : Finset ℂ)) :
    ‖fderiv ℝ (seamCutoffValue sign B.good w) z direction‖ ≤
      M * (1 + |deriv B.good z.re| + |deriv w z.re|) / w z.re := by
  have hdiff : DifferentiableAt ℝ (seamCutoffValue sign B.good w) z :=
    differentiableAt_seamCutoffValue B w hw hw_pos hz
  have hline := fderiv_eq_deriv_line (seamCutoffValue sign B.good w) z direction hdiff
  have hg : DifferentiableAt ℝ B.good z.re :=
    (B.smooth_good.differentiableOn (by simp) z.re hz).differentiableAt (isOpen_Ioi.mem_nhds hz)
  have hwd : DifferentiableAt ℝ w z.re :=
    (hw.differentiableOn (by simp) z.re hz).differentiableAt (isOpen_Ioi.mem_nhds hz)
  rcases Finset.mem_insert.mp hdir with rfl | hdir'
  · rw [hline]
    have heq : (fun t : ℝ => seamCutoffValue sign B.good w (z + (t : ℂ) * 1)) =
        fun t : ℝ => seamCutoffValue sign B.good w (z + (t : ℂ)) := by simp only [mul_one]
    rw [heq]
    have h1 := norm_deriv_seamCutoffValue_one sign B.good w z M hM hM0 hg hwd (hw_pos z.re hz)
    have hle : M * (|deriv B.good z.re| + |deriv w z.re|) / w z.re ≤
        M * (1 + |deriv B.good z.re| + |deriv w z.re|) / w z.re := by
      apply div_le_div_of_nonneg_right _ (hw_pos z.re hz).le
      exact mul_le_mul_of_nonneg_left (by linarith) hM0
    exact h1.trans hle
  · obtain rfl : direction = Complex.I := Finset.mem_singleton.mp hdir'
    rw [hline]
    have hI := norm_deriv_seamCutoffValue_I sign B.good w z M hM (hw_pos z.re hz)
    have hle : M / w z.re ≤ M * (1 + |deriv B.good z.re| + |deriv w z.re|) / w z.re := by
      have h1 : 1 ≤ 1 + |deriv B.good z.re| + |deriv w z.re| := by
        linarith [abs_nonneg (deriv B.good z.re), abs_nonneg (deriv w z.re)]
      have hM1 : M ≤ M * (1 + |deriv B.good z.re| + |deriv w z.re|) := by
        simpa using mul_le_mul_of_nonneg_left h1 hM0
      exact div_le_div_of_nonneg_right hM1 (hw_pos z.re hz).le
    exact hI.trans hle

private theorem exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    Real.smoothTransition.contDiff.continuous_deriv_one
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hcont.continuousOn
  refine ⟨max B 1, by positivity, ?_⟩
  intro t
  rcases lt_or_ge t 0 with ht0 | ht0
  · have heq : Set.EqOn Real.smoothTransition (fun _ => 0) (Set.Iio 0) :=
      fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
    have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
      heq.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht0)
    have hd : deriv Real.smoothTransition t = 0 := by
      rw [hev.deriv_eq, deriv_const]
    rw [hd, abs_zero]
    exact le_max_of_le_right zero_le_one
  · rcases le_or_gt t 1 with ht1 | ht1
    · have ht_icc : t ∈ Set.Icc 0 1 := ⟨ht0, ht1⟩
      have hb := hB t ht_icc
      rw [Real.norm_eq_abs] at hb
      exact hb.trans (le_max_left B 1)
    · have heq : Set.EqOn Real.smoothTransition (fun _ => 1) (Set.Ioi 1) :=
        fun y hy => Real.smoothTransition.one_of_one_le hy.le
      have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
        heq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht1)
      have hd : deriv Real.smoothTransition t = 0 := by
        rw [hev.deriv_eq, deriv_const]
      rw [hd, abs_zero]
      exact le_max_of_le_right zero_le_one

private def expNegModulus : VanishingModulus where
  value := fun u => Real.exp (-u)
  nonnegative := fun u => (Real.exp_pos (-u)).le
  tends_zero := Real.tendsto_exp_neg_atTop_nhds_zero

private theorem norm_bound_helper (M C A f : ℝ) (w w' g' : ℝ)
    (hM : 0 < M) (hf : 1 ≤ f) (hC : 0 ≤ C)
    (hA : max 0 (Real.log (3 * M)) + 2 * C + 1 ≤ A)
    (hw_pos : 0 < w)
    (hg : |g'| ≤ Real.exp (C * f))
    (hw : |w'| ≤ Real.exp (C * f))
    (hwinv : 1 / w ≤ Real.exp (C * f)) :
    M * (1 + |g'| + |w'|) / w ≤ Real.exp (A * f) := by
  have hCf0 : 0 ≤ C * f := mul_nonneg hC (zero_le_one.trans hf)
  have hone_le : 1 ≤ Real.exp (C * f) := by
    simpa using Real.exp_le_exp.mpr hCf0
  have hsum : 1 + |g'| + |w'| ≤ 3 * Real.exp (C * f) := by
    linarith
  have hdiv : M * (1 + |g'| + |w'|) / w = (M * (1 + |g'| + |w'|)) * (1 / w) := by ring
  have hprod : (M * (1 + |g'| + |w'|)) * (1 / w) ≤
      (M * (3 * Real.exp (C * f))) * Real.exp (C * f) := by
    apply mul_le_mul _ hwinv (by positivity)
    · exact mul_nonneg hM.le (by linarith [abs_nonneg g', abs_nonneg w'])
    · exact mul_le_mul_of_nonneg_left hsum hM.le
  have h3M : 0 < 3 * M := by linarith
  have hcomb : (M * (3 * Real.exp (C * f))) * Real.exp (C * f) =
      Real.exp (Real.log (3 * M) + 2 * C * f) := by
    have h1 : (M * (3 * Real.exp (C * f))) * Real.exp (C * f) = (3 * M) * Real.exp (2 * C * f) := by
      calc (M * (3 * Real.exp (C * f))) * Real.exp (C * f)
        _ = (3 * M) * (Real.exp (C * f) * Real.exp (C * f)) := by ring
        _ = (3 * M) * Real.exp (C * f + C * f) := by rw [← Real.exp_add]
        _ = (3 * M) * Real.exp (2 * C * f) := by congr 2; ring
    have h2 : (3 * M) * Real.exp (2 * C * f) = Real.exp (Real.log (3 * M) + 2 * C * f) := by
      rw [Real.exp_add, Real.exp_log h3M]
    rw [h1, h2]
  have hexp_le : Real.log (3 * M) + 2 * C * f ≤ A * f := by
    have h1 : Real.log (3 * M) ≤ max 0 (Real.log (3 * M)) * f := by
      have : Real.log (3 * M) ≤ max 0 (Real.log (3 * M)) := le_max_right _ _
      have hpos : 0 ≤ max 0 (Real.log (3 * M)) := le_max_left _ _
      calc Real.log (3 * M) ≤ max 0 (Real.log (3 * M)) := this
        _ ≤ max 0 (Real.log (3 * M)) * f := by
            simpa using mul_le_mul_of_nonneg_left hf hpos
    calc Real.log (3 * M) + 2 * C * f ≤ max 0 (Real.log (3 * M)) * f + (2 * C) * f := by linarith
      _ ≤ max 0 (Real.log (3 * M)) * f + (2 * C) * f + (f - 1) := by linarith
      _ = (max 0 (Real.log (3 * M)) + 2 * C + 1) * f - 1 := by ring
      _ ≤ A * f - 1 := by nlinarith
      _ ≤ A * f := by linarith
  calc M * (1 + |g'| + |w'|) / w
    _ = (M * (1 + |g'| + |w'|)) * (1 / w) := hdiv
    _ ≤ (M * (3 * Real.exp (C * f))) * Real.exp (C * f) := hprod
    _ = Real.exp (Real.log (3 * M) + 2 * C * f) := hcomb
    _ ≤ Real.exp (A * f) := Real.exp_le_exp.mpr hexp_le

private theorem exp_mul_refLog_le_joinCost (u f rate G A : ℝ) (N : ℕ)
    (_hG : 0 < G) (hA : 0 < A) (hrate_pos : 0 < rate)
    (hu_exp : Real.exp u ≤ f)
    (hfT : A * f ^ 2 ≤ Real.exp f / (G * (1 + f) ^ (N + 1)))
    (hrate : rate ≤ G * (1 + f) ^ (N + 1)) :
    A * f ≤ Real.exp (-u) * (Real.exp f / rate) := by
  have hu_pos : 0 < Real.exp u := Real.exp_pos u
  have hf_pos : 0 < f := hu_pos.trans_le hu_exp
  have hdiv_le : Real.exp f / (G * (1 + f) ^ (N + 1)) ≤ Real.exp f / rate :=
    div_le_div_of_nonneg_left (Real.exp_pos f).le hrate_pos hrate
  have hstep1 : Real.exp u * (A * f) ≤ f * (A * f) := by
    exact mul_le_mul_of_nonneg_right hu_exp (by positivity)
  have hstep2 : f * (A * f) = A * f ^ 2 := by ring
  have hstep3 : Real.exp u * (A * f) ≤ Real.exp f / rate :=
    hstep1.trans (hstep2.le.trans (hfT.trans hdiv_le))
  have hmul := mul_le_mul_of_nonneg_left hstep3 (Real.exp_pos (-u)).le
  have hid : Real.exp (-u) * (Real.exp u * (A * f)) = A * f := by
    calc Real.exp (-u) * (Real.exp u * (A * f))
      _ = (Real.exp (-u) * Real.exp u) * (A * f) := by ring
      _ = Real.exp (-u + u) * (A * f) := by rw [← Real.exp_add]
      _ = Real.exp 0 * (A * f) := by ring_nf
      _ = 1 * (A * f) := by rw [Real.exp_zero]
      _ = A * f := by ring
  rwa [hid] at hmul

private theorem seamCutoffOf_resheet_left {sign : Bool} (B : BandRoom sign)
    (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi B.start))
    (hw_pos : ∀ u, B.start < u → 0 < w u)
    {z : ℂ} (hz : z ∈ B.collar)
    (h : signedHeight sign z ≤ B.good z.re) :
    (seamCutoffOf B (fun u => B.good u + (1 / 4 : ℝ) * w u) (fun u => (1 / 2 : ℝ) * w u)
      (B.smooth_good.add ((contDiffOn_const (c := (1 / 4 : ℝ))).mul hw))
      ((contDiffOn_const (c := (1 / 2 : ℝ))).mul hw)
      (fun u hu => mul_pos (by norm_num) (hw_pos u hu))).value z = 0 := by
  have hw_pos_z : 0 < (fun u => (1 / 2 : ℝ) * w u) z.re := mul_pos (by norm_num) (hw_pos z.re hz.1.1)
  have hle : signedHeight sign z ≤
      (fun u => B.good u + (1 / 4 : ℝ) * w u) z.re - (fun u => (1 / 2 : ℝ) * w u) z.re / 2 := by
    dsimp
    linarith
  exact seamCutoffValue_eq_zero_of_le (sign := sign)
    (g := fun u => B.good u + (1 / 4 : ℝ) * w u) (w := fun u => (1 / 2 : ℝ) * w u) (z := z)
    hw_pos_z hle

private theorem seamCutoffOf_resheet_right {sign : Bool} (B : BandRoom sign)
    (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi B.start))
    (hw_pos : ∀ u, B.start < u → 0 < w u)
    (hw_le : ∀ u, B.start < u → w u ≤ B.collarWidth u)
    {z : ℂ} (hz : z ∈ B.collar)
    (h : B.good z.re + B.collarWidth z.re / 2 ≤ signedHeight sign z) :
    (seamCutoffOf B (fun u => B.good u + (1 / 4 : ℝ) * w u) (fun u => (1 / 2 : ℝ) * w u)
      (B.smooth_good.add ((contDiffOn_const (c := (1 / 4 : ℝ))).mul hw))
      ((contDiffOn_const (c := (1 / 2 : ℝ))).mul hw)
      (fun u hu => mul_pos (by norm_num) (hw_pos u hu))).value z = 1 := by
  have hw_pos_z : 0 < (fun u => (1 / 2 : ℝ) * w u) z.re := mul_pos (by norm_num) (hw_pos z.re hz.1.1)
  have hge : (fun u => B.good u + (1 / 4 : ℝ) * w u) z.re + (fun u => (1 / 2 : ℝ) * w u) z.re / 2 ≤
      signedHeight sign z := by
    dsimp
    have := hw_le z.re hz.1.1
    linarith
  exact seamCutoffValue_eq_one_of_le (sign := sign)
    (g := fun u => B.good u + (1 / 4 : ℝ) * w u) (w := fun u => (1 / 2 : ℝ) * w u) (z := z)
    hw_pos_z hge

private theorem differentiableAt_seamCutoffValue' (sign : Bool) (S_start : ℝ) (g w : ℝ → ℝ)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi S_start))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi S_start))
    (hw_pos : ∀ u, S_start < u → 0 < w u)
    {z : ℂ} (hz : S_start < z.re) :
    DifferentiableAt ℝ (seamCutoffValue sign g w) z := by
  have hdiff : ContDiffOn ℝ (⊤ : ℕ∞) (seamCutoffValue sign g w) {z : ℂ | S_start < z.re} :=
    seamCutoffValue_contDiffOn hg hw hw_pos
  have hopen : IsOpen {z : ℂ | S_start < z.re} :=
    isOpen_Ioi.preimage Complex.continuous_re
  exact (hdiff.differentiableOn (by simp) z hz).differentiableAt (hopen.mem_nhds hz)

private theorem norm_fderiv_seamCutoffValue' (sign : Bool) (S_start : ℝ) (g w : ℝ → ℝ)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi S_start))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi S_start))
    (hw_pos : ∀ u, S_start < u → 0 < w u)
    (M : ℝ) (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) (hM0 : 0 ≤ M)
    {z : ℂ} (hz : S_start < z.re)
    (direction : ℂ) (hdir : direction ∈ ({1, Complex.I} : Finset ℂ)) :
    ‖fderiv ℝ (seamCutoffValue sign g w) z direction‖ ≤
      M * (1 + |deriv g z.re| + |deriv w z.re|) / w z.re := by
  have hdiff : DifferentiableAt ℝ (seamCutoffValue sign g w) z :=
    differentiableAt_seamCutoffValue' sign S_start g w hg hw hw_pos hz
  have hline := fderiv_eq_deriv_line (seamCutoffValue sign g w) z direction hdiff
  have hg_diff : DifferentiableAt ℝ g z.re :=
    (hg.differentiableOn (by simp) z.re hz).differentiableAt (isOpen_Ioi.mem_nhds hz)
  have hw_diff : DifferentiableAt ℝ w z.re :=
    (hw.differentiableOn (by simp) z.re hz).differentiableAt (isOpen_Ioi.mem_nhds hz)
  rcases Finset.mem_insert.mp hdir with rfl | hdir'
  · rw [hline]
    have heq : (fun t : ℝ => seamCutoffValue sign g w (z + (t : ℂ) * 1)) =
        fun t : ℝ => seamCutoffValue sign g w (z + (t : ℂ)) := by simp only [mul_one]
    rw [heq]
    have h1 := norm_deriv_seamCutoffValue_one sign g w z M hM hM0 hg_diff hw_diff (hw_pos z.re hz)
    have hle : M * (|deriv g z.re| + |deriv w z.re|) / w z.re ≤
        M * (1 + |deriv g z.re| + |deriv w z.re|) / w z.re := by
      apply div_le_div_of_nonneg_right _ (hw_pos z.re hz).le
      exact mul_le_mul_of_nonneg_left (by linarith) hM0
    exact h1.trans hle
  · obtain rfl : direction = Complex.I := Finset.mem_singleton.mp hdir'
    rw [hline]
    have hI := norm_deriv_seamCutoffValue_I sign g w z M hM (hw_pos z.re hz)
    have hle : M / w z.re ≤ M * (1 + |deriv g z.re| + |deriv w z.re|) / w z.re := by
      have h1 : 1 ≤ 1 + |deriv g z.re| + |deriv w z.re| := by
        linarith [abs_nonneg (deriv g z.re), abs_nonneg (deriv w z.re)]
      have hM1 : M ≤ M * (1 + |deriv g z.re| + |deriv w z.re|) := by
        simpa using mul_le_mul_of_nonneg_left h1 hM0
      exact div_le_div_of_nonneg_right hM1 (hw_pos z.re hz).le
    exact hI.trans hle

private theorem deriv_const_mul (c : ℝ) (g : ℝ → ℝ) (x : ℝ)
    (hg : DifferentiableAt ℝ g x) :
    deriv (fun t => c * g t) x = c * deriv g x := by
  have hd : HasDerivAt (fun t => c * g t) (c * deriv g x) x := by
    have h := (hasDerivAt_const x c).mul hg.hasDerivAt
    simp only [MulZeroClass.zero_mul, zero_add] at h
    exact h
  exact hd.deriv

private theorem deriv_add_const_mul (f g : ℝ → ℝ) (c : ℝ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun t => f t + c * g t) x = deriv f x + c * deriv g x := by
  have hd : HasDerivAt (fun t => f t + c * g t) (deriv f x + c * deriv g x) x := by
    have h1 := hf.hasDerivAt
    have h2 : HasDerivAt (fun t => c * g t) (c * deriv g x) x := by
      have h := (hasDerivAt_const x c).mul hg.hasDerivAt
      simp only [MulZeroClass.zero_mul, zero_add] at h
      exact h
    exact h1.add h2
  exact hd.deriv

private theorem norm_bound_resheet_helper (M C A f : ℝ) (w w' g' : ℝ)
    (hM : 0 < M) (hf : 1 ≤ f) (hC : 0 ≤ C)
    (hA : max 0 (Real.log (8 * M)) + 2 * C + 1 ≤ A)
    (hw_pos : 0 < w)
    (hg : |g'| ≤ Real.exp (C * f))
    (hw : |w'| ≤ Real.exp (C * f))
    (hwinv : 1 / w ≤ Real.exp (C * f)) :
    M * (1 + |g' + (1 / 4 : ℝ) * w'| + |(1 / 2 : ℝ) * w'|) / ((1 / 2 : ℝ) * w) ≤ Real.exp (A * f) := by
  have hCf0 : 0 ≤ C * f := mul_nonneg hC (zero_le_one.trans hf)
  have hone_le : 1 ≤ Real.exp (C * f) := by
    simpa using Real.exp_le_exp.mpr hCf0
  have h_fourth : |(1 / 4 : ℝ)| = (1 / 4 : ℝ) := abs_of_pos (by norm_num)
  have hg_le : |g' + (1 / 4 : ℝ) * w'| ≤ 2 * Real.exp (C * f) := by
    calc |g' + (1 / 4 : ℝ) * w'| ≤ |g'| + |(1 / 4 : ℝ) * w'| := abs_add_le _ _
      _ = |g'| + (1 / 4 : ℝ) * |w'| := by rw [abs_mul, h_fourth]
      _ ≤ Real.exp (C * f) + (1 / 4 : ℝ) * Real.exp (C * f) := by linarith
      _ ≤ 2 * Real.exp (C * f) := by linarith
  have h_half : |(1 / 2 : ℝ)| = (1 / 2 : ℝ) := abs_of_pos (by norm_num)
  have hw_le : |(1 / 2 : ℝ) * w'| ≤ Real.exp (C * f) := by
    calc |(1 / 2 : ℝ) * w'| = (1 / 2 : ℝ) * |w'| := by rw [abs_mul, h_half]
      _ ≤ (1 / 2 : ℝ) * Real.exp (C * f) := mul_le_mul_of_nonneg_left hw (by norm_num)
      _ ≤ Real.exp (C * f) := by linarith [Real.exp_pos (C * f)]
  have hsum : 1 + |g' + (1 / 4 : ℝ) * w'| + |(1 / 2 : ℝ) * w'| ≤ 4 * Real.exp (C * f) := by
    linarith
  have hdiv : M * (1 + |g' + (1 / 4 : ℝ) * w'| + |(1 / 2 : ℝ) * w'|) / ((1 / 2 : ℝ) * w) =
      (M * (1 + |g' + (1 / 4 : ℝ) * w'| + |(1 / 2 : ℝ) * w'|)) * (2 * (1 / w)) := by
    have : (1 / 2 : ℝ) * w ≠ 0 := by positivity
    field_simp
  have hwinv2 : 2 * (1 / w) ≤ 2 * Real.exp (C * f) :=
    mul_le_mul_of_nonneg_left hwinv (by norm_num)
  have hprod : (M * (1 + |g' + (1 / 4 : ℝ) * w'| + |(1 / 2 : ℝ) * w'|)) * (2 * (1 / w)) ≤
      (M * (4 * Real.exp (C * f))) * (2 * Real.exp (C * f)) := by
    apply mul_le_mul _ hwinv2 (by positivity)
    · exact mul_nonneg hM.le (by positivity)
    · exact mul_le_mul_of_nonneg_left hsum hM.le
  have h8M : 0 < 8 * M := by linarith
  have hcomb : (M * (4 * Real.exp (C * f))) * (2 * Real.exp (C * f)) =
      Real.exp (Real.log (8 * M) + 2 * C * f) := by
    have h1 : (M * (4 * Real.exp (C * f))) * (2 * Real.exp (C * f)) = (8 * M) * Real.exp (2 * C * f) := by
      calc (M * (4 * Real.exp (C * f))) * (2 * Real.exp (C * f))
        _ = (8 * M) * (Real.exp (C * f) * Real.exp (C * f)) := by ring
        _ = (8 * M) * Real.exp (C * f + C * f) := by rw [← Real.exp_add]
        _ = (8 * M) * Real.exp (2 * C * f) := by congr 2; ring
    have h2 : (8 * M) * Real.exp (2 * C * f) = Real.exp (Real.log (8 * M) + 2 * C * f) := by
      rw [Real.exp_add, Real.exp_log h8M]
    rw [h1, h2]
  have hexp_le : Real.log (8 * M) + 2 * C * f ≤ A * f := by
    have h1 : Real.log (8 * M) ≤ max 0 (Real.log (8 * M)) * f := by
      have : Real.log (8 * M) ≤ max 0 (Real.log (8 * M)) := le_max_right _ _
      have hpos : 0 ≤ max 0 (Real.log (8 * M)) := le_max_left _ _
      calc Real.log (8 * M) ≤ max 0 (Real.log (8 * M)) := this
        _ ≤ max 0 (Real.log (8 * M)) * f := by
            simpa using mul_le_mul_of_nonneg_left hf hpos
    calc Real.log (8 * M) + 2 * C * f ≤ max 0 (Real.log (8 * M)) * f + (2 * C) * f := by linarith
      _ ≤ max 0 (Real.log (8 * M)) * f + (2 * C) * f + (f - 1) := by linarith
      _ = (max 0 (Real.log (8 * M)) + 2 * C + 1) * f - 1 := by ring
      _ ≤ A * f - 1 := by nlinarith
      _ ≤ A * f := by linarith
  calc M * (1 + |g' + (1 / 4 : ℝ) * w'| + |(1 / 2 : ℝ) * w'|) / ((1 / 2 : ℝ) * w)
    _ = (M * (1 + |g' + (1 / 4 : ℝ) * w'| + |(1 / 2 : ℝ) * w'|)) * (2 * (1 / w)) := hdiv
    _ ≤ (M * (4 * Real.exp (C * f))) * (2 * Real.exp (C * f)) := hprod
    _ = Real.exp (Real.log (8 * M) + 2 * C * f) := hcomb
    _ ≤ Real.exp (A * f) := Real.exp_le_exp.mpr hexp_le

/-- Seam cutoffs of every member with one vanishing derivative loss, for every threshold above one
gated threshold. Source: 03-separation.tex:270–294,379–411. -/
theorem exists_uniform_seams {D : PacketData C} {R : PacketRequest m n k b}
    (S : ControlledHistoryFamily D R) (p : Fin m)
    (hslope : ∃ c : ℝ, ∀ᶠ x in readyFilter S.family, ∀ sign (j : Fin m),
      ((S.family.test x.1).geometry.room sign j).start < x.2 →
      |deriv ((S.family.test x.1).geometry.room sign j).good x.2| ≤
        Real.exp (c * (S.family.test x.1).path.referenceLog j x.2))
    (hwidth : ∃ (c : ℝ) (w : ℕ → Bool → Fin m → ℝ → ℝ),
      (∀ q sign j, ContDiffOn ℝ (⊤ : ℕ∞) (w q sign j)
          (Set.Ioi ((S.family.test q).geometry.room sign j).start) ∧
        ∀ u, ((S.family.test q).geometry.room sign j).start < u →
          0 < w q sign j u ∧
            w q sign j u ≤ ((S.family.test q).geometry.room sign j).collarWidth u) ∧
      ∀ᶠ x in readyFilter S.family, ∀ sign (j : Fin m),
        ((S.family.test x.1).geometry.room sign j).start < x.2 →
        |deriv (w x.1 sign j) x.2| ≤
            Real.exp (c * (S.family.test x.1).path.referenceLog j x.2) ∧
          1 / w x.1 sign j x.2 ≤ Real.exp (c * (S.family.test x.1).path.referenceLog j x.2)) :
    ∃ H₀ : RateThreshold m, familyGate S.family H₀ ∧ ∃ L : VanishingModulus,
      ∀ H : RateThreshold m, ThresholdAbove S.family H H₀ →
        ∃ σ : ∀ q, StateSeams (S.family.test q) H p, ∀ q, (σ q).loss = L := by
  obtain ⟨c_slope, hslope_ev⟩ := hslope
  obtain ⟨H_slope, hgate_slope, -, hslope_ready⟩ :=
    (eventually_readyFilter_iff S.family _).mp hslope_ev
  obtain ⟨c_width, w, hw_prop, hwidth_ev⟩ := hwidth
  have hw_diff (q : ℕ) (sign : Bool) (j : Fin m) := (hw_prop q sign j).1
  have hw_bound (q : ℕ) (sign : Bool) (j : Fin m) := (hw_prop q sign j).2
  obtain ⟨H_width, hgate_width, -, hwidth_ready⟩ :=
    (eventually_readyFilter_iff S.family _).mp hwidth_ev
  obtain ⟨M, hM, hM_bound⟩ := exists_bound_deriv_smoothTransition
  let C : ℝ := max 0 (max c_slope c_width)
  have hC0 : 0 ≤ C := le_max_left _ _
  have hcs : c_slope ≤ C := (le_max_left c_slope c_width).trans (le_max_right 0 _)
  have hcw : c_width ≤ C := (le_max_right c_slope c_width).trans (le_max_right 0 _)
  let A : ℝ := max 0 (Real.log (8 * M)) + 2 * C + 1
  have hA_pos : 0 < A := by
    have : 0 ≤ max 0 (Real.log (8 * M)) := le_max_left _ _
    linarith
  let G := S.family.commonBound
  have hG_pos : 0 < G := S.family.commonBound_positive
  let N := S.family.polylogBound
  obtain ⟨T_quad, hT_quad⟩ := exists_exp_div_pow_ge_quadratic G A (N + 1) hG_pos hA_pos
  let T : ℝ := max T_quad 1
  have hT_ge_quad : T_quad ≤ T := le_max_left _ _
  have hT_ge_one : 1 ≤ T := le_max_right _ _

  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) p.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  have hlast_eq (P : FreePath F) : P.smallestNode = last := by
    apply Fin.ext
    show P.smallestNode.val = m - 1
    have hs := P.smallest_last
    omega

  let logComps : List (RateExpression m × ℝ) :=
    (List.finRange m).map fun j => (.logarithm j, T)
  have hgate_log : familyGate S.family ⟨logComps⟩ := by
    intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨t, ht, hte⟩ := S.family.logarithm_comparisons j
    exact ⟨t, ht, hte.symm⟩

  let gapComps : List (RateExpression m × ℝ) :=
    (List.finRange m).filterMap fun j =>
      if hj : j < last then
        some (.add (.logarithm j) (.mul (.constant (-1)) (.logarithm last)), 0)
      else none
  have hgate_gap : familyGate S.family ⟨gapComps⟩ := by
    intro e he
    rcases List.mem_filterMap.mp he with ⟨j, _, hj_eq⟩
    split_ifs at hj_eq with hj
    cases hj_eq
    obtain ⟨t, ht, hte⟩ := S.family.gap_comparisons j last hj
    exact ⟨t, ht, hte.symm⟩

  let H₀ : RateThreshold m :=
    ⟨H_slope.comparisons ++ H_width.comparisons ++ logComps ++ gapComps⟩
  have hgate_0 : familyGate S.family H₀ := by
    intro e he
    change e ∈ H_slope.comparisons ++ H_width.comparisons ++ logComps ++ gapComps at he
    simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he
    · exact hgate_slope e he
    · exact hgate_width e he
    · exact hgate_log e he
    · exact hgate_gap e he

  refine ⟨H₀, hgate_0, expNegModulus, ?_⟩
  intro H hH
  let σ : ∀ q, StateSeams (S.family.test q) H p := fun q =>
    let Tq := S.family.test q
    let Pq := Tq.path
    let g_cut sign j := fun u => (Tq.geometry.room sign j).good u + (1 / 4 : ℝ) * w q sign j u
    let w_cut sign j := fun u => (1 / 2 : ℝ) * w q sign j u
    let g_diff sign j : ContDiffOn ℝ (⊤ : ℕ∞) (g_cut sign j) (Set.Ioi (Tq.geometry.room sign j).start) :=
      (Tq.geometry.room sign j).smooth_good.add
        ((contDiffOn_const (c := (1 / 4 : ℝ))).mul (hw_diff q sign j))
    let w_diff sign j : ContDiffOn ℝ (⊤ : ℕ∞) (w_cut sign j) (Set.Ioi (Tq.geometry.room sign j).start) :=
      (contDiffOn_const (c := (1 / 2 : ℝ))).mul (hw_diff q sign j)
    let w_cut_pos sign j : ∀ u, (Tq.geometry.room sign j).start < u → 0 < w_cut sign j u :=
      fun u hu => mul_pos (by norm_num) ((hw_bound q sign j u hu).1)
    { rule := fun sign j _ =>
        seamCutoffOf (Tq.geometry.room sign j) (g_cut sign j) (w_cut sign j)
          (g_diff sign j) (w_diff sign j) (w_cut_pos sign j)
      left := fun sign j hj z hz hleft =>
        seamCutoffOf_resheet_left (Tq.geometry.room sign j) (w q sign j)
          (hw_diff q sign j)
          (fun u hu => (hw_bound q sign j u hu).1)
          hz hleft
      right := fun sign j hj z hz hright =>
        seamCutoffOf_resheet_right (Tq.geometry.room sign j) (w q sign j)
          (hw_diff q sign j)
          (fun u hu => (hw_bound q sign j u hu).1)
          (fun u hu => (hw_bound q sign j u hu).2)
          hz hright
      loss := expNegModulus
      loss_bound := by
        intro sign j hj z hz hready direction hdir
        have hz_re : (Tq.geometry.room sign j).start < z.re := hz.1.1
        have h0ready : H₀.Ready Pq z.re := hH q z.re hready
        have hslope_r : H_slope.Ready Pq z.re :=
          fun e he => h0ready e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))
        have hwidth_r : H_width.Ready Pq z.re :=
          fun e he => h0ready e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
        have hlog_r : (⟨logComps⟩ : RateThreshold m).Ready Pq z.re :=
          fun e he => h0ready e (List.mem_append_left _ (List.mem_append_right _ he))
        have hgap_r : (⟨gapComps⟩ : RateThreshold m).Ready Pq z.re :=
          fun e he => h0ready e (List.mem_append_right _ he)

        have hstartq : (S.family.test q).geometry.commonStart < z.re := by
          rw [← (S.family.test q).geometry.common_start sign j]
          exact hz_re
        have hg_deriv := hslope_ready q z.re hstartq hslope_r sign j hz_re
        have hw_est := hwidth_ready q z.re hstartq hwidth_r sign j hz_re
        have hw_deriv := hw_est.1
        have hwinv := hw_est.2

        set f := Pq.referenceLog j z.re
        have hmem_log : (.logarithm j, T) ∈ logComps :=
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
        have hfT : T ≤ f := hlog_r _ hmem_log
        have hf1 : 1 ≤ f := hT_ge_one.trans hfT
        have hf_quad : T_quad ≤ f := hT_ge_quad.trans hfT
        have hf0 : 0 ≤ f := zero_le_one.trans hf1

        have hC_slope : c_slope * f ≤ C * f := mul_le_mul_of_nonneg_right hcs hf0
        have hg_exp : |deriv (Tq.geometry.room sign j).good z.re| ≤ Real.exp (C * f) :=
          hg_deriv.trans (Real.exp_le_exp.mpr hC_slope)
        have hC_width : c_width * f ≤ C * f := mul_le_mul_of_nonneg_right hcw hf0
        have hw_exp : |deriv (w q sign j) z.re| ≤ Real.exp (C * f) :=
          hw_deriv.trans (Real.exp_le_exp.mpr hC_width)
        have hwinv_exp : 1 / w q sign j z.re ≤ Real.exp (C * f) :=
          hwinv.trans (Real.exp_le_exp.mpr hC_width)

        have hfderiv_bound := norm_fderiv_seamCutoffValue' sign (Tq.geometry.room sign j).start
          (g_cut sign j) (w_cut sign j)
          (g_diff sign j) (w_diff sign j) (w_cut_pos sign j)
          M hM_bound hM.le hz_re direction hdir

        have hg_diff_at : DifferentiableAt ℝ (Tq.geometry.room sign j).good z.re :=
          ((Tq.geometry.room sign j).smooth_good.differentiableOn (by simp) z.re hz_re).differentiableAt
            (isOpen_Ioi.mem_nhds hz_re)
        have hw_diff_at : DifferentiableAt ℝ (w q sign j) z.re :=
          ((hw_diff q sign j).differentiableOn (by simp) z.re hz_re).differentiableAt
            (isOpen_Ioi.mem_nhds hz_re)
        have hdg_eq : deriv (g_cut sign j) z.re =
            deriv (Tq.geometry.room sign j).good z.re + (1 / 4 : ℝ) * deriv (w q sign j) z.re :=
          deriv_add_const_mul _ _ (1 / 4) z.re hg_diff_at hw_diff_at
        have hdw_eq : deriv (w_cut sign j) z.re = (1 / 2 : ℝ) * deriv (w q sign j) z.re :=
          deriv_const_mul (1 / 2) _ z.re hw_diff_at
        have h_wcut_eq : w_cut sign j z.re = (1 / 2 : ℝ) * w q sign j z.re := rfl

        have hnorm_exp := norm_bound_resheet_helper M C A f (w q sign j z.re)
          (deriv (w q sign j) z.re) (deriv (Tq.geometry.room sign j).good z.re)
          hM hf1 hC0 le_rfl (hw_bound q sign j z.re hz_re).1
          hg_exp hw_exp hwinv_exp

        rw [hdg_eq, hdw_eq, h_wcut_eq] at hfderiv_bound

        have hAf0 : 0 ≤ A * f := mul_nonneg hA_pos.le hf0
        have hlogPlus : logPlusNorm (fderiv ℝ
            (seamCutoffOf (Tq.geometry.room sign j) (g_cut sign j) (w_cut sign j)
              (g_diff sign j) (w_diff sign j) (w_cut_pos sign j)).value z direction) ≤ A * f :=
          seam_logPlusNorm_le_of_norm_le_exp hAf0 (hfderiv_bound.trans hnorm_exp)

        have hrate_pos : 0 < Pq.rate j z.re :=
          Tq.geometry.rates_positive sign j z.re hz_re
        have hrate_le : Pq.rate j z.re ≤ G * (1 + f) ^ (N + 1) :=
          rate_le_poly Tq.geometry (S.family.geometry_bound q) (S.family.polylog_bound q) sign j hz_re
        have hquad_le : A * f ^ 2 ≤ Real.exp f / (G * (1 + f) ^ (N + 1)) :=
          hT_quad.2 f hf_quad

        have hu_exp : Real.exp z.re ≤ f := by
          have hstart : Pq.start < z.re := path_start_lt_of_band_mem Tq.geometry hz.1
          have hsmallest_log : Pq.referenceLog Pq.smallestNode z.re = Real.exp z.re :=
            Pq.smallest_log z.re hstart
          have hlast_log : Pq.referenceLog last z.re = Real.exp z.re := by
            rw [← hlast_eq Pq, hsmallest_log]
          have hj_le : j ≤ last := Nat.le_pred_of_lt j.isLt
          rcases lt_or_eq_of_le hj_le with hj_lt | rfl
          · have hmem_gap : (.add (.logarithm j) (.mul (.constant (-1)) (.logarithm last)), (0 : ℝ)) ∈ gapComps :=
              List.mem_filterMap.mpr ⟨j, List.mem_finRange j, by simp only [hj_lt, ↓reduceDIte]⟩
            have hgap_ready := hgap_r _ hmem_gap
            dsimp only [RateExpression.eval] at hgap_ready
            linarith [hlast_log]
          · exact hlast_log.symm.le

        have hjoin := exp_mul_refLog_le_joinCost z.re f (Pq.rate j z.re) G A N
          hG_pos hA_pos hrate_pos hu_exp hquad_le hrate_le
        have hcost_eq : expNegModulus.value z.re * Pq.joinCost j z.re =
            Real.exp (-z.re) * (Real.exp f / Pq.rate j z.re) := rfl
        rw [hcost_eq]
        exact hlogPlus.trans hjoin }
  exact ⟨σ, fun q => rfl⟩

end Hilbert16.Separation
