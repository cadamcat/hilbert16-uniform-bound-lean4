import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorAnalytic
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EarlierAnchor
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantCompact
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantConstraint
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantDeriv
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.GaussianControls
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.GaussianRoomBound
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.GermProbeScalars
/-! # Strip tests through real ordinary points on one Gaussian profile

Real ordinary points of a bounded room are values of strip tests which return to the ordinary point. The offset of every
test is carried by one scalar Gaussian of small rate about a given centre. The rates decrease with the distance of the
centre from zero, so the positive real jets are small far out, with one modulus for the whole family.
Source: `02-flags.tex:338–364`; `04-calculus.tex:46–57,704–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.OneRateLayers.PathSupply
open scoped Topology

open private exists_fullStrip_expInterpolant_test norm_deriv_expInterpolant_le
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
open private norm_iteratedDeriv_scaledGauss_le
  from Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.GaussianControls

/-- The rate of the Gaussian with a given centre. -/
def gaussRate (η c : ℝ) : ℝ := η / (1 + |c|)

theorem gaussRate_positive {η : ℝ} (positive : 0 < η) (c : ℝ) : 0 < gaussRate η c := by
  unfold gaussRate; positivity

theorem gaussRate_le {η : ℝ} (positive : 0 < η) (c : ℝ) : gaussRate η c ≤ η :=
  div_le_self positive.le (by linarith [abs_nonneg c])

variable {n : ℕ} {b : Space n} {ι : Type}

/-- The scalar profiles of strip tests, at every order. The offset of a test is the profile times the offset of its point.
Source: `04-calculus.tex:717–729,743–786`. -/
structure GaussianProfile (O : StripTests n b ι) (x : ι → Space n) (centre : ι → ℝ) (η : ℝ)
    (φ : ∀ N : ℕ, ι → OrdinaryTest 1 (0 : Space 1) N) : Prop where
  rate : 0 < η
  small : η ≤ 1 / 4
  domain : ∀ N i, (φ N i).domain = interpolationStrip 1
  start : ∀ N i, (φ N i).start = O.start i
  width : ∀ N i, (φ N i).halfWidth = 1
  formula : ∀ N i z l, (φ N i).value z l = Complex.exp (-((gaussRate η (centre i) : ℂ) * (z - (centre i : ℂ))) ^ 2)
  reference : ∀ N i u l, (φ N i).real_reference u l = Real.exp (-(gaussRate η (centre i) * (u - centre i)) ^ 2)
  values : ∀ N i z j, O.value i z j = (b j : ℂ) + (φ N i).value z 0 * ((x i j : ℂ) - (b j : ℂ))

private theorem gauss_offset_jet (a : ℕ) (low : 0 < a) (c d : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    realJet a (fun v => ((c + d * g v : ℝ) : ℂ)) u = (d : ℂ) * realJet a (fun v => (g v : ℂ)) u := by
  simp only [realJet, ← iteratedDeriv_eq_iterate]
  have same : (fun v => ((c + d * g v : ℝ) : ℂ)) = fun v => (c : ℂ) + (d : ℂ) * (g v : ℂ) := by
    funext v
    push_cast
    ring
  rw [same, iteratedDeriv_const_add low, iteratedDeriv_const_mul_field]

namespace GaussianProfile

variable {O : StripTests n b ι} {x : ι → Space n} {centre : ι → ℝ} {η : ℝ}
  {φ : ∀ N : ℕ, ι → OrdinaryTest 1 (0 : Space 1) N}

theorem height (P : GaussianProfile O x centre η φ) (i : ι) {t : ℝ} (thin : |t| < 1) :
    |gaussRate η (centre i) * t| ≤ 1 / 2 := by
  have positive := gaussRate_positive P.rate (centre i)
  rw [abs_mul, abs_of_pos positive]
  have := (gaussRate_le P.rate (centre i)).trans P.small
  nlinarith [abs_nonneg t]

theorem half (P : GaussianProfile O x centre η φ) (i : ι) : gaussRate η (centre i) ≤ 1 / 2 :=
  ((gaussRate_le P.rate (centre i)).trans P.small).trans (by norm_num)

theorem anchor (P : GaussianProfile O x centre η φ) (N : ℕ) (i : ι) : (φ N i).value (centre i : ℂ) 0 = 1 := by
  rw [P.formula, sub_self, mul_zero]
  norm_num

/-- The scalars are at most two on the strip. -/
theorem bounded (P : GaussianProfile O x centre η φ) (N : ℕ) (i : ι) {z : ℂ} (thin : |z.im| < 1) :
    ‖(φ N i).value z 0‖ ≤ 2 := by
  rw [P.formula]
  exact norm_gaussian_le_two_of_scaled_height _ _ z (P.height i thin)

/-- Real jets and Taylor errors of every order. -/
theorem controls (P : GaussianProfile O x centre η φ) (N : ℕ) : ScalarFullRealControls (φ N) := by
  refine gaussian_fullRealControls_of_scaled_domain (φ N) (fun i => gaussRate η (centre i)) centre
    (fun i => gaussRate_positive P.rate _) (fun i => ?_) P.half (fun i z hz => ?_) (fun i z => P.formula N i z 0)
    (fun i u => P.reference N i u 0)
  · exact div_le_div_of_nonneg_right P.small (by positivity)
  · rw [P.domain] at hz
    have h := P.height i hz
    rwa [abs_mul, abs_of_pos (gaussRate_positive P.rate _)] at h

/-- Complex jets of every order on the strip. -/
theorem jets (P : GaussianProfile O x centre η φ) (N a : ℕ) (i : ι) (l : Fin 1) {z : ℂ} (thin : |z.im| < 1) :
    ‖iteratedDeriv a (fun w => (φ N i).value w l) z‖ ≤ (a.factorial : ℝ) * 3 := by
  rw [show (fun w => (φ N i).value w l) = _ from funext fun w => P.formula N i w l]
  exact norm_iteratedDeriv_scaledGauss_le (gaussRate_positive P.rate _) (P.half i) (P.height i thin) a

/-- The differentiated Taylor comparison on all rooms inside the strip. -/
theorem taylor (P : GaussianProfile O x centre η φ) (N : ℕ) {m : ℕ} (region : ι → Bool → Fin m → Set ℂ)
    (thin : ∀ i sign j z, z ∈ region i sign j → |z.im| < 1) (M : ℕ) : OrdinaryDerivativeTaylor (φ N) region M := by
  refine OrdinaryDerivativeTaylor.of_complexJets _ _ M (((max 1 M + 1).factorial : ℝ) * 3) (by positivity) ?_ ?_
  · intro i sign j u v inside t ht
    have height : |v| < 1 := by simpa using thin i sign j _ inside
    rw [P.domain]
    change |((u : ℂ) + (t : ℂ) * (Complex.I * v)).im| < 1
    rw [show ((u : ℂ) + (t : ℂ) * (Complex.I * v)).im = t * v by simp, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg v) ht.2).trans_lt height
  · intro i l p _ order z inside
    rw [P.domain] at inside
    exact (P.jets N p i l inside).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le order) (by norm_num))

/-- The derivatives are at most a fixed multiple of the rate on the strip. -/
theorem slope (P : GaussianProfile O x centre η φ) (N : ℕ) (i : ι) {z : ℂ} (thin : |z.im| < 1) :
    ‖deriv (φ N i).value z‖ ≤ (2 * Real.exp (η ^ 2) * (1 + η)) * gaussRate η (centre i) := by
  have value : (φ N i).value = expInterpolant (0 : Space 1) (1 : Space 1) (gaussRate η (centre i)) (centre i) := by
    funext w l
    rw [P.formula]
    simp [expInterpolant]
  rw [value]
  have h := norm_deriv_expInterpolant_le (0 : Space 1) (1 : Space 1) (K := 1) (gaussRate_positive P.rate (centre i))
    (gaussRate_le P.rate (centre i)) (fun j => by simp) (centre i) thin
  simpa using h

/-- Selected members keep the profile. -/
theorem reindex {κ : Type} (P : GaussianProfile O x centre η φ) (index : κ → ι) :
    GaussianProfile (O.reindex index) (fun a => x (index a)) (fun a => centre (index a)) η (fun N a => φ N (index a)) :=
  ⟨P.rate, P.small, fun N a => P.domain N (index a), fun N a => P.start N (index a), fun N a => P.width N (index a),
    fun N a => P.formula N (index a), fun N a => P.reference N (index a), fun N a => P.values N (index a)⟩

end GaussianProfile

set_option maxHeartbeats 1000000 in
/-- Strip tests of width one through given real points of the smaller ordinary room, at given centres. Their values lie
in one compact part of the larger room, and their positive real jets are small far out.
Source: `02-flags.tex:338–364`; `04-calculus.tex:46–57,704–786`. -/
theorem exists_gaussianStrips (room : OrdinaryRoom n b) :
    ∃ K : Set (ComplexSpace n), IsCompact K ∧ K ⊆ room.larger ∧ ∀ (ι : Type) (x : ι → Space n) (centre start : ι → ℝ),
      (∀ i, (fun j => (x i j : ℂ)) ∈ room.smaller) →
      ∃ (O : StripTests n b ι) (η : ℝ) (φ : ∀ N : ℕ, ι → OrdinaryTest 1 (0 : Space 1) N),
        O.width = 1 ∧ O.start = start ∧ (∀ i, MapsTo (O.value i) (interpolationStrip O.width) K) ∧
        (∀ i, O.value i (centre i) = fun j => (x i j : ℂ)) ∧ (∀ s : ι → ℝ, O.SlowAfter s) ∧
        GaussianProfile O x centre η φ ∧
        (∀ (d : ℕ) (M : Fin d → Fin n → ℝ) i, OrdinaryConstraint b M (fun j => (x i j : ℂ)) →
          ∀ z, OrdinaryConstraint b M (O.value i z)) ∧
        ∃ B : ℝ, ∀ i z, |z.im| < 1 → ‖deriv (O.value i) z‖ ≤ B * gaussRate η (centre i) := by
  obtain ⟨ρ, ρPositive, K, compact, inside, fit⟩ := exists_expInterpolant_compact room
  let η := min ρ (1 / 4)
  have ηPositive : 0 < η := lt_min ρPositive (by norm_num)
  obtain ⟨D, spread⟩ := room.compact_closure.isBounded.exists_norm_le
  let c₀ : ComplexSpace n := fun j => (b j : ℂ)
  let M₀ := max (D + ‖c₀‖) 0
  have M0 : 0 ≤ M₀ := le_max_right _ _
  refine ⟨K, compact, inside, fun ι x centre start real => ?_⟩
  have offset (i : ι) (j : Fin n) : |x i j - b j| ≤ M₀ := by
    have first := spread _ (subset_closure (real i))
    have second := norm_le_pi_norm ((fun j => (x i j : ℂ)) - c₀) j
    have third := norm_sub_le (fun j => (x i j : ℂ)) c₀
    have read : ((fun j => (x i j : ℂ)) - c₀) j = ((x i j - b j : ℝ) : ℂ) := by
      simp [c₀]
    rw [read, Complex.norm_real, Real.norm_eq_abs] at second
    exact (second.trans (third.trans (by linarith))).trans (le_max_left _ _)
  let δ (i : ι) := gaussRate η (centre i)
  have δPositive (i : ι) : 0 < δ i := gaussRate_positive ηPositive _
  have δle (i : ι) : δ i ≤ η := gaussRate_le ηPositive _
  have vector (N : ℕ) (i : ι) := exists_fullStrip_expInterpolant_test b (x i) (δPositive i) (centre i) N (start i)
  have scalar (N : ℕ) (i : ι) :=
    exists_fullStrip_expInterpolant_test (0 : Space 1) (1 : Space 1) (δPositive i) (centre i) N (start i)
  choose test value starts widths domains references using vector
  choose φ values' starts' widths' domains' references' using scalar
  -- the profile of any strip tests with these functions
  have profile (O : StripTests n b ι) (same : ∀ i, O.value i = expInterpolant b (x i) (δ i) (centre i))
      (begin : O.start = start) : GaussianProfile O x centre η φ := by
    refine ⟨ηPositive, min_le_right _ _, domains', fun N i => (starts' N i).trans (congrFun begin i).symm, widths',
      fun N i z l => ?_, fun N i u l => ?_, fun N i z j => ?_⟩
    · rw [values' N i]
      simp [expInterpolant, δ]
    · rw [references' N i]
      simp [δ]
    · rw [same i, values' N i]
      simp only [expInterpolant, Pi.zero_apply, Pi.one_apply, sub_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_add,
        one_mul, Complex.ofReal_sub]
      ring
  -- the bounds of the real jets, read on the scalars
  let P₀ : GaussianProfile (constantStrips b one_pos start) (fun _ => b) centre η (fun N i => φ N i) := by
    refine ⟨ηPositive, min_le_right _ _, domains', fun N i => starts' N i, widths', fun N i z l => ?_, fun N i u l => ?_,
      fun N i z j => ?_⟩
    · rw [values' N i]
      simp [expInterpolant, δ]
    · rw [references' N i]
      simp [δ]
    · rw [sub_self, mul_zero, add_zero]
      rfl
  let control (a : ℕ) : ScalarFullRealControlData (φ 0) a := (P₀.controls 0 a).some
  have real_mem (i : ι) (u : ℝ) : (u : ℂ) ∈ (φ 0 i).domain := by
    rw [domains']
    change |(u : ℂ).im| < 1
    simp
  let reference (i : ι) (u : ℝ) : Space n := fun j => b j + (x i j - b j) * Real.exp (-(δ i * (u - centre i)) ^ 2)
  have gauss (i : ι) : (fun u => Real.exp (-(δ i * (u - centre i)) ^ 2)) = fun u => (φ 0 i).real_reference u 0 := by
    funext u
    rw [references' 0 i]
    simp
  have positiveJet (i : ι) (j : Fin n) (a : ℕ) (low : 0 < a) (u : ℝ) :
      realJet a (fun v => (reference i v j : ℂ)) u =
        ((x i j - b j : ℝ) : ℂ) * realJet a (fun v => ((φ 0 i).real_reference v 0 : ℂ)) u := by
    have h := gauss_offset_jet a low (b j) (x i j - b j) (fun u => Real.exp (-(δ i * (u - centre i)) ^ 2)) u
    rw [h]
    congr 2
    funext v
    rw [congrFun (gauss i) v]
  let O : StripTests n b ι := {
    width := 1
    width_positive := one_pos
    value := fun i => expInterpolant b (x i) (δ i) (centre i)
    reference := reference
    start := start
    test := fun N i => test N i
    test_value := fun N i => value N i
    test_reference := fun N i => references N i
    test_start := fun N i => starts N i
    test_domain := fun N i => domains N i
    test_width := fun N i => widths N i
    bound := max (compact.isBounded.exists_norm_le.choose) (M₀ * Real.exp (η ^ 2) * (η + 2 * η ^ 2)) + 1
    bound_positive := by
      have : 0 ≤ M₀ * Real.exp (η ^ 2) * (η + 2 * η ^ 2) := by positivity
      linarith [le_max_right (compact.isBounded.exists_norm_le.choose) (M₀ * Real.exp (η ^ 2) * (η + 2 * η ^ 2))]
    value_bound := fun i z hz => by
      have h := compact.isBounded.exists_norm_le.choose_spec _
        (fit (x i) (real i) (δ i) (centre i) (δPositive i) ((δle i).trans (min_le_left _ _)) z (le_of_lt hz))
      exact h.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
    slope_bound := fun i z hz =>
      (expInterpolant_deriv_le b (x i) (δ i) (centre i) η M₀ (δPositive i).le (δle i) M0 (offset i) z hz).trans
        ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
    jetBound := fun a => ‖b‖ + M₀ * (control a).constant
    jet_bound := fun i j a u => by
      have h := (control a).real_jet_bound i a le_rfl u (real_mem i u)
      rcases Nat.eq_zero_or_pos a with rfl | low
      · change ‖((b j + (x i j - b j) * Real.exp (-(δ i * (u - centre i)) ^ 2) : ℝ) : ℂ)‖ ≤ _
        change ‖((φ 0 i).real_reference u 0 : ℂ)‖ ≤ _ at h
        rw [← congrFun (gauss i) u] at h
        rw [Complex.norm_real] at h ⊢
        refine (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm b j) ?_)
        rw [norm_mul]
        exact mul_le_mul (offset i j) h (norm_nonneg _) M0
      · rw [positiveJet i j a low u, norm_mul, Complex.norm_real]
        exact (mul_le_mul (offset i j) h (norm_nonneg _) M0).trans (le_add_of_nonneg_left (norm_nonneg _)) }
  refine ⟨O, η, φ, rfl, rfl, fun i z hz => ?_, fun i => expInterpolant_anchor b (x i) (δ i) (centre i), fun s a low => ?_,
    profile O (fun _ => rfl) rfl, fun d M i held z => expInterpolant_constraint b (x i) M held (δ i) (centre i) z,
    2 * max M₀ 0 * Real.exp (η ^ 2) * (1 + η), fun i z thin => ?_⟩
  · exact fit (x i) (real i) (δ i) (centre i) (δPositive i) ((δle i).trans (min_le_left _ _)) z (le_of_lt hz)
  · refine ⟨⟨fun u => M₀ * (control a).smallJets.value u, fun u => mul_nonneg M0 ((control a).smallJets.nonnegative u), ?_⟩,
      fun i j u _ => ?_⟩
    · simpa only [mul_zero] using (control a).smallJets.tends_zero.const_mul M₀
    · change ‖realJet a (fun v => (reference i v j : ℂ)) u‖ ≤ _
      rw [positiveJet i j a low u, norm_mul, Complex.norm_real]
      exact mul_le_mul (offset i j) ((control a).positive_jet_small i a low le_rfl u (real_mem i u)) (norm_nonneg _) M0
  · exact norm_deriv_expInterpolant_le b (x i) (δPositive i) (δle i) (offset i) (centre i) thin

#print axioms GaussianProfile.controls
#print axioms GaussianProfile.taylor
#print axioms exists_gaussianStrips

end Hilbert16.CleanRoom
