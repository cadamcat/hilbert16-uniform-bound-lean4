import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationCorrectionDegrees
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationTail
import Hilbert16.ImplicitRoots.RealJetBridge
/-!
# Common control of the selected interpolants

Every selected interpolant is the explicit finite-bump formula. Its positive
real jets are bounded by the scheme constant times its amplitude, which the
family bounds by the vanishing modulus at its anchor; far to the right of the
anchor they also decay like the inverse distance, uniformly in the member. The
supremum over the family is therefore a common vanishing jet modulus.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Complex Set Filter Metric
open scoped Topology Real Nat
open Hilbert16.Blueprint

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

theorem basisTail_mono (a : ℕ) {d d' : ℕ} (h : d ≤ d') {c W : ℝ} (hW : 0 < W) :
    basisTail a d c W ≤ basisTail a d' c W := by
  unfold basisTail
  gcongr

/-- Far-field derivative bound for an interpolant, counting only the coefficients it uses. -/
theorem norm_iteratedDeriv_iFun_far (D : OrdinaryInterpolationDatum Q) {c c₀ W : ℝ}
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hW : 0 < W) (hcW : c * W ≤ π / 8) (coeff : ℕ → Space n)
    (ev od : Space n) (j : Fin n) {a : ℕ} (ha : a ≠ 0) {t : ℝ} (hsW : 2 * W ≤ t - D.anchor)
    (hs1 : 1 ≤ t - D.anchor) {d : ℕ} (hm : Q.matchOrder ≤ d)
    (he : interpolationEven Q.lowerOrder ≤ d) (ho : interpolationOdd Q.lowerOrder ≤ d) :
    ‖iteratedDeriv a (fun z => iFun D c c₀ coeff ev od z j) (t : ℂ)‖ ≤
      (bumpTail a c * ‖D.jet 0 - b‖ + (bumpTail a c + basisTail a d c W) *
        ((∑ a' ∈ Finset.range (Q.matchOrder + 1), if a' = 0 then 0 else ‖coeff a'‖) +
          ‖ev‖ + ‖od‖)) / (t - D.anchor) := by
  have hc0 : 0 ≤ c := hc₀.le.trans hc
  set s := t - D.anchor
  have hs0 : 0 < s := by linarith
  have hzp : (t : ℂ) ∈ poleFree c := by show c * |(t : ℂ).im| < π / 2; simp [Real.pi_pos]
  rw [iteratedDeriv_iFun D hc₀.le hc coeff ev od j ha hzp]
  have hts : (t : ℂ) - D.anchor = (s : ℂ) := by simp [s]
  rw [hts]
  set K := bumpTail a c + basisTail a d c W
  have hK : 0 ≤ K := add_nonneg (bumpTail_nonneg a hc0) (basisTail_nonneg a d hW)
  have hB : ∀ a', a' ≤ d → ‖iteratedDeriv a (basisC c c₀ a') (s : ℂ)‖ ≤ K / s := by
    intro a' ha'
    refine (norm_iteratedDeriv_basisC_far hc₀ hc hW hcW a' ha hsW hs1).trans ?_
    apply div_le_div_of_nonneg_right _ hs0.le
    exact add_le_add le_rfl (basisTail_mono a ha' hW)
  have hb : ‖iteratedDeriv a (bumpC c₀) (s : ℂ)‖ ≤ bumpTail a c / s :=
    norm_iteratedDeriv_bumpC_tail hc₀ hc ha hs1
  have h1 : ‖iteratedDeriv a (bumpC c₀) (s : ℂ) * ((D.jet 0 j - b j : ℝ) : ℂ)‖ ≤
      bumpTail a c / s * ‖D.jet 0 - b‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hb (abs_sub_le_norm_offset D j) (abs_nonneg _)
      (div_nonneg (bumpTail_nonneg a hc0) hs0.le)
  have h2 : ‖∑ a' ∈ Finset.range (Q.matchOrder + 1),
      (if a' = 0 then 0 else (coeff a' j : ℂ) * iteratedDeriv a (basisC c c₀ a') (s : ℂ))‖ ≤
      ∑ a' ∈ Finset.range (Q.matchOrder + 1), K / s * (if a' = 0 then 0 else ‖coeff a'‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a' ha' => ?_)
    split_ifs
    · simp
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hB a' (by simp at ha'; omega)) (abs_apply_le_norm _ j) (abs_nonneg _)
        (div_nonneg hK hs0.le)
  have h3 : ∀ (v : Space n) (a' : ℕ), a' ≤ d →
      ‖(v j : ℂ) * iteratedDeriv a (basisC c c₀ a') (s : ℂ)‖ ≤ K / s * ‖v‖ := by
    intro v a' ha'
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (hB a' ha') (abs_apply_le_norm _ j) (abs_nonneg _) (div_nonneg hK hs0.le)
  calc _ ≤ ‖iteratedDeriv a (bumpC c₀) (s : ℂ) * ((D.jet 0 j - b j : ℝ) : ℂ)‖ +
        ‖∑ a' ∈ Finset.range (Q.matchOrder + 1),
          (if a' = 0 then 0 else (coeff a' j : ℂ) * iteratedDeriv a (basisC c c₀ a') (s : ℂ))‖ +
        ‖(ev j : ℂ) * iteratedDeriv a (basisC c c₀ (interpolationEven Q.lowerOrder)) (s : ℂ)‖ +
        ‖(od j : ℂ) * iteratedDeriv a (basisC c c₀ (interpolationOdd Q.lowerOrder)) (s : ℂ)‖ :=
        norm_add₄_le
    _ ≤ bumpTail a c / s * ‖D.jet 0 - b‖ +
        (∑ a' ∈ Finset.range (Q.matchOrder + 1), K / s * (if a' = 0 then 0 else ‖coeff a'‖)) +
        K / s * ‖ev‖ + K / s * ‖od‖ :=
        add_le_add (add_le_add (add_le_add h1 h2) (h3 ev _ he)) (h3 od _ ho)
    _ = _ := by rw [← Finset.mul_sum]; field_simp; ring

section Family

variable {S : OrdinaryInterpolationScheme Q} {ι : Type} (I : OrdinaryInterpolationFamilyInput S ι)

/-- The selected interpolant of a member. -/
def famSel (i : ι) : LowerJetInterpolant Q (I.datum i) S.scale (I.bumpScale i) S.constant :=
  S.interpolate (I.datum i) (I.bumpScale i) (I.bump_positive i) (I.bump_le i) (I.height_small i)
    (I.amplitude_small i)

theorem famSel_value (i : ι) : (famSel I i).test.value = iFun (I.datum i) S.scale (I.bumpScale i)
    (famSel I i).coefficient (famSel I i).evenCorrection (famSel I i).oddCorrection := by
  funext z j; exact (famSel I i).formula z j

theorem real_mem_strip (W : ℝ) (hW : 0 < W) (u : ℝ) : (u : ℂ) ∈ interpolationStrip W := by
  show |(u : ℂ).im| < W; simpa using hW

theorem famSel_real (i : ι) (w : ℝ) (j : Fin n) :
    ((famSel I i).test.real_reference w j : ℂ) = iFun (I.datum i) S.scale (I.bumpScale i)
      (famSel I i).coefficient (famSel I i).evenCorrection (famSel I i).oddCorrection w j := by
  have hmem : (w : ℂ) ∈ (famSel I i).test.domain := by
    rw [(famSel I i).domain]; exact real_mem_strip _ Q.width_positive w
  have := congrFun ((famSel I i).test.real_agreement w hmem) j
  rw [← this, famSel_value]

theorem famSel_jet (i : ι) (j : Fin n) (a : ℕ) (u : ℝ) :
    realJet a (fun w => ((famSel I i).test.real_reference w j : ℂ)) u =
      iteratedDeriv a (fun z => iFun (I.datum i) S.scale (I.bumpScale i) (famSel I i).coefficient
        (famSel I i).evenCorrection (famSel I i).oddCorrection z j) (u : ℂ) := by
  rw [show (fun w => ((famSel I i).test.real_reference w j : ℂ)) = fun w : ℝ =>
    iFun (I.datum i) S.scale (I.bumpScale i) (famSel I i).coefficient
      (famSel I i).evenCorrection (famSel I i).oddCorrection (w : ℂ) j from
    funext fun w => famSel_real I i w j]
  exact realJet_restrict (poleFree_open S.scale) (iFun_analyticOnNhd (I.datum i)
    (I.bump_positive i).le (I.bump_le i) _ _ _ j) a
    (by show S.scale * |(u : ℂ).im| < π / 2; simp [Real.pi_pos])

theorem famSel_jet_le (i : ι) (j : Fin n) {a : ℕ} (ha : 0 < a) (haN : a ≤ Q.derivativeOrder + 1)
    (u : ℝ) : ‖realJet a (fun w => ((famSel I i).test.real_reference w j : ℂ)) u‖ ≤
      S.constant * interpolationAmplitude (I.datum i) (I.bumpScale i) := by
  rw [famSel_jet]
  have h := (famSel I i).derivative_bound a ha haN j (u : ℂ)
    (real_mem_strip _ Q.width_positive u)
  rw [famSel_value] at h
  have hcp : complexPathJet a (fun w => iFun (I.datum i) S.scale (I.bumpScale i)
      (famSel I i).coefficient (famSel I i).evenCorrection (famSel I i).oddCorrection w j) =
      iteratedDeriv a (fun w => iFun (I.datum i) S.scale (I.bumpScale i)
      (famSel I i).coefficient (famSel I i).evenCorrection (famSel I i).oddCorrection w j) := by
    rw [iteratedDeriv_eq_iterate]; rfl
  rwa [hcp] at h

theorem scale_width (S : OrdinaryInterpolationScheme Q) : S.scale * Q.width ≤ π / 8 := by
  have := S.pole_margin; linarith

theorem amplitude_parts (i : ι) :
    I.bumpScale i * ‖(I.datum i).jet 0 - b‖ + interpolationJetSize (I.datum i) ≤
        interpolationAmplitude (I.datum i) (I.bumpScale i) ∧
      (1 + Q.targetError) * |(I.datum i).height| ^ (Q.errorOrder - Q.lowerOrder - 2) ≤
        interpolationAmplitude (I.datum i) (I.bumpScale i) := by
  have h1 : 0 ≤ (1 + Q.targetError) * |(I.datum i).height| ^ (Q.errorOrder - Q.lowerOrder - 2) := by
    have := Q.targetError_nonnegative; positivity
  have h2 : 0 ≤ I.bumpScale i * ‖(I.datum i).jet 0 - b‖ + interpolationJetSize (I.datum i) := by
    have := (I.bump_positive i).le
    have : 0 ≤ interpolationJetSize (I.datum i) := Finset.sum_nonneg fun a _ => by
      split_ifs <;> positivity
    positivity
  unfold interpolationAmplitude
  constructor <;> linarith

/-- The size of the coefficients actually used by a member. -/
theorem famSel_size_le (i : ι) :
    (∑ a' ∈ Finset.range (Q.matchOrder + 1),
        if a' = 0 then 0 else ‖(famSel I i).coefficient a'‖) +
      ‖(famSel I i).evenCorrection‖ + ‖(famSel I i).oddCorrection‖ ≤
      (Q.matchOrder + 2) * (S.constant * S.radius) := by
  have hC := S.constant_positive
  obtain ⟨hA1, hA2⟩ := amplitude_parts I i
  have hamp := I.amplitude_small i
  have hcoef : ∀ a' ∈ Finset.range (Q.matchOrder + 1),
      (if a' = 0 then 0 else ‖(famSel I i).coefficient a'‖) ≤ S.constant * S.radius := by
    intro a' ha'
    split_ifs with h0
    · exact mul_nonneg hC.le S.radius_positive.le
    · refine ((famSel I i).coefficient_bound a' (Nat.pos_of_ne_zero h0)
        (by simp at ha'; omega)).trans ?_
      exact mul_le_mul_of_nonneg_left (hA1.trans hamp.le) hC.le
  have hcorr : ‖(famSel I i).evenCorrection‖ + ‖(famSel I i).oddCorrection‖ ≤
      S.constant * S.radius := by
    refine (famSel I i).correction_bound.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA2.trans hamp.le) hC.le
  have hsum := Finset.sum_le_sum hcoef
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  push_cast at hsum ⊢
  linarith

theorem room_offset_bound : ∃ R, 0 ≤ R ∧ ∀ (D : OrdinaryInterpolationDatum Q),
    ‖D.jet 0 - b‖ ≤ R := by
  obtain ⟨R, hR⟩ := Q.room.compact_closure.isBounded.exists_norm_le
  have hb := hR _ (subset_closure Q.room.contains_germ)
  refine ⟨2 * |R|, by positivity, fun D => ?_⟩
  have hj := hR _ (subset_closure D.value_room)
  have hcoe : ∀ v : Space n, ‖v‖ ≤ ‖(fun j => (v j : ℂ) : ComplexSpace n)‖ := fun v =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
      have := norm_le_pi_norm (fun j => (v j : ℂ) : ComplexSpace n) j
      simpa [Complex.norm_real] using this
  calc ‖D.jet 0 - b‖ ≤ ‖(fun j => ((D.jet 0 - b) j : ℂ) : ComplexSpace n)‖ := hcoe _
    _ = ‖(fun j => (D.jet 0 j : ℂ)) - (fun j => (b j : ℂ))‖ := by congr 1; funext j; simp
    _ ≤ ‖(fun j => (D.jet 0 j : ℂ) : ComplexSpace n)‖ + ‖(fun j => (b j : ℂ) : ComplexSpace n)‖ :=
        norm_sub_le _ _
    _ ≤ 2 * |R| := by linarith [le_abs_self R]

end Family

end Hilbert16.ImplicitRoots

namespace Hilbert16.Blueprint.Packages

open Set Filter Metric Hilbert16.ImplicitRoots
open scoped Topology Real

theorem ordinary_interpolation_controlled_family_proof {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} (S : OrdinaryInterpolationScheme Q) {ι : Type}
    (I : OrdinaryInterpolationFamilyInput S ι) : Nonempty (ControlledOrdinaryInterpolants I) := by
  classical
  set N := Q.derivativeOrder
  set jetF : ι × Fin n × Fin N → ℝ → ℝ := fun p u =>
    ‖realJet (p.2.2.val + 1) (fun w => ((famSel I p.1).test.real_reference w p.2.1 : ℂ)) u‖
  set μ : ℝ → ℝ := fun u => ⨆ p, jetF p u
  have hC := S.constant_positive
  have hjet_le : ∀ p u, jetF p u ≤ S.constant * S.radius := fun p u =>
    (famSel_jet_le I p.1 p.2.1 (Nat.succ_pos _) (by have := p.2.2.isLt; omega) u).trans
      (mul_le_mul_of_nonneg_left (I.amplitude_small p.1).le hC.le)
  have hbdd : ∀ u, BddAbove (Set.range fun p => jetF p u) := fun u =>
    ⟨_, by rintro _ ⟨p, rfl⟩; exact hjet_le p u⟩
  have hμ0 : ∀ u, 0 ≤ μ u := fun u => Real.iSup_nonneg fun p => norm_nonneg _
  -- far-field decay, uniform in the member
  obtain ⟨R, hR0, hR⟩ := room_offset_bound (Q := Q)
  have hW := Q.width_positive
  have hc0 : 0 ≤ S.scale := S.scale_positive.le
  set d := Q.matchOrder + Q.lowerOrder + 2
  set Ksz : ℝ := (Q.matchOrder + 2) * (S.constant * S.radius)
  have hKsz : 0 ≤ Ksz := by have := S.radius_positive; positivity
  set Kfar : ℕ → ℝ := fun a => bumpTail a S.scale * R +
    (bumpTail a S.scale + basisTail a d S.scale Q.width) * Ksz
  have hKfar0 : ∀ a, 0 ≤ Kfar a := fun a => by
    have := bumpTail_nonneg a hc0; have := basisTail_nonneg a d (c := S.scale) hW
    positivity
  set Kmax := ∑ a ∈ Finset.range (N + 2), Kfar a
  have hKmax0 : 0 ≤ Kmax := Finset.sum_nonneg fun a _ => hKfar0 a
  have hKmax : ∀ a, a ≤ N + 1 → Kfar a ≤ Kmax := fun a ha =>
    Finset.single_le_sum (fun a _ => hKfar0 a) (Finset.mem_range.mpr (by omega))
  have hfar : ∀ (p : ι × Fin n × Fin N) (u : ℝ), 2 * Q.width ≤ u - (I.datum p.1).anchor →
      1 ≤ u - (I.datum p.1).anchor → jetF p u ≤ Kmax / (u - (I.datum p.1).anchor) := by
    intro p u hsW hs1
    obtain ⟨he1, he2, ho1, ho2⟩ := interpolation_correction_degrees Q.lowerOrder
    have h := norm_iteratedDeriv_iFun_far (I.datum p.1) (I.bump_positive p.1) (I.bump_le p.1) hW
      (scale_width S) (famSel I p.1).coefficient (famSel I p.1).evenCorrection
      (famSel I p.1).oddCorrection p.2.1 (a := p.2.2.val + 1) (Nat.succ_ne_zero _) hsW hs1
      (d := d) (by omega)
      (by omega) (by omega)
    simp only [jetF]
    rw [famSel_jet]
    refine h.trans ?_
    have hs0 : 0 < u - (I.datum p.1).anchor := by linarith
    apply div_le_div_of_nonneg_right _ hs0.le
    refine le_trans ?_ (hKmax (p.2.2.val + 1) (by have := p.2.2.isLt; omega))
    have hsz := famSel_size_le I p.1
    have := bumpTail_nonneg (p.2.2.val + 1) hc0
    have := basisTail_nonneg (p.2.2.val + 1) d (c := S.scale) hW
    exact add_le_add (mul_le_mul_of_nonneg_left (hR _) (by positivity))
      (mul_le_mul_of_nonneg_left hsz (by positivity))
  have hlim : Tendsto μ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨V, hV⟩ := eventually_atTop.1 (I.small.tends_zero.eventually
      (gt_mem_nhds (show (0 : ℝ) < ε / (2 * S.constant) by positivity)))
    refine ⟨V + max (2 * Q.width) 1 + 2 * Kmax / ε + 1, fun u hu => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hμ0 u)]
    have : μ u ≤ ε / 2 := by
      refine Real.iSup_le (fun p => ?_) (by positivity)
      by_cases hVi : V ≤ (I.datum p.1).anchor
      · refine (famSel_jet_le I p.1 p.2.1 (Nat.succ_pos _)
          (by have := p.2.2.isLt; omega) u).trans ?_
        have h1 := I.amplitude_bound p.1
        have h2 := (hV _ hVi).le
        calc S.constant * interpolationAmplitude (I.datum p.1) (I.bumpScale p.1)
            ≤ S.constant * (ε / (2 * S.constant)) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) hC.le
          _ = ε / 2 := by field_simp
      · push_neg at hVi
        have hmax1 := le_max_left (2 * Q.width) 1
        have hmax2 := le_max_right (2 * Q.width) 1
        have hKe : 0 ≤ 2 * Kmax / ε := by positivity
        set s := u - (I.datum p.1).anchor
        have hs : V + max (2 * Q.width) 1 + 2 * Kmax / ε + 1 ≤ s + V := by linarith
        have hs1 : 1 ≤ s := by linarith
        have hsW : 2 * Q.width ≤ s := by linarith
        refine (hfar p u hsW hs1).trans ?_
        have hs0 : 0 < s := by linarith
        rw [div_le_iff₀ hs0]
        have : 2 * Kmax / ε ≤ s := by linarith
        rw [div_le_iff₀ hε] at this
        linarith
    linarith
  refine ⟨{
    selected := famSel I
    family := {
      test := fun i => (famSel I i).test
      backgroundCount := 0
      background := fun _ k => k.elim0
      commonBound := S.constant
      commonBound_positive := hC
      background_bound := fun _ k => k.elim0
      smallJetModulus := μ
      modulus_nonnegative := hμ0
      modulus_zero := hlim
      jet_bound := fun i j a ha haN u _ => by
        obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
        exact le_ciSup (hbdd u) (i, j, ⟨k, by omega⟩)
      individual_return := fun W' hW' hb i => by
        set φ : ComplexSpace n → Space n := fun z j => (z j).re
        have hφ : Continuous φ := continuous_pi fun j =>
          Complex.continuous_re.comp (continuous_apply j)
        have href : (fun u : ℝ => (famSel I i).test.real_reference u) =
            fun u : ℝ => φ ((famSel I i).test.value (u : ℂ)) := by
          funext u
          have hmem : (u : ℂ) ∈ (famSel I i).test.domain := by
            rw [(famSel I i).domain]; exact real_mem_strip _ Q.width_positive u
          rw [(famSel I i).test.real_agreement u hmem]
          funext j; simp [φ]
        have hlimit : Tendsto (fun u : ℝ => (famSel I i).test.real_reference u) atTop (𝓝 b) := by
          rw [href]
          have := (hφ.tendsto _).comp (famSel I i).test.return_to_germ
          simpa [φ, Function.comp_def] using this
        obtain ⟨u₀, hu₀⟩ := eventually_atTop.1 (hlimit.eventually (hW'.mem_nhds hb))
        exact ⟨u₀, hu₀⟩ }
    actual_test := fun _ => rfl
    common_bound := rfl
    no_backgrounds := rfl }⟩

#print axioms Hilbert16.Blueprint.Packages.ordinary_interpolation_controlled_family_proof

end Hilbert16.Blueprint.Packages
