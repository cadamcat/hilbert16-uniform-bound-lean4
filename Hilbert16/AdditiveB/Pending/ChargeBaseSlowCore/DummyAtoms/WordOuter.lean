import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageSector
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterEndpointArgs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanAdd
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanMul
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.BoxMono
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.Basic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.CauchyEval
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.InitialAtoms
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.PureLeftState
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.WordTransfer
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.OuterDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerWorking
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualOuterSlot
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.TransferDefs
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowProfileEuler
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordForcing
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Endpoint polynomial atoms and outer anchor-normalized word atoms

This file discharges the endpoint polynomial hypothesis `hEndpoint` and the outer word fundamental
matrix hypothesis `hOuter` of `isAtomic_coeff_of_words`:
1. `SlowChargeOuterSlots.exists_slotDeriv` differentiates a 1-slot `SlowChargeOuterSlots` family in
   its state slot via Cauchy circle estimates on concentric discs, proving
   `isAtomic_endpointPolynomial_coeff`.
2. `residualOuterArguments_analytic` and `outerSegment_geometry` establish analyticity and room
   bounds for `residualOuterUnit`, `residualOuterFormalArguments`, and the straight segment from
   `(R : ℂ)` to `W = inverseAction (q, y.1, Q)`.
3. `wordTruncation_hasDerivAt` differentiates `FormalSlowPrimitives.truncation` for arbitrary
   subwords `i < k ≤ L` and expresses the discrepancy with `wordFundamentalMatrix` as a pure
   quadrature system solved by backward induction on `k - i`, yielding
   `isAtomic_wordFundamental_outer`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom additiveAChargeRadius InnerValid SlowChargeInner
  SlowChargeInnerLink SlowChargeOuter SlowChargeOuterLink chargeArguments chargePower
  chargePrefactor inverseAction inverseActionRoom inverseAction_spec lateralApex sideIm
  lateral_logarithm_eq_log oea_zeta0_pow oea_zeta0_negpow oea_zeta1 oea_pow_pred_mul
  oea_unit_bound oea_log_facts oea_W_eq oea_margin_real oea_sigma_sub_le oea_margin_budget
  oea_sq_identity oea_sigma_big clockRoom_mem_inverseActionRoom chargeArguments_wide)
open scoped BigOperators Matrix Polynomial Topology

/-! ### 1. Prefactor-(ζ, w) atoms, Cauchy slot derivatives, and `isAtomic_endpointPolynomial_coeff` -/

/-- Any explicit `chargePrefactor` times a bounded analytic function of `(ζ, w)` on
`Metric.ball 0 (8 * r) ×ˢ room` is atomic. -/
theorem isAtomic_prefactor_analytic_zeta {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    (hr_pos : 0 < r) {room : Set (ComplexSpace a)} {upper : Bool} (π : ℤ × ℤ × ℕ × ℕ)
    {g : (Fin 5 → ℂ) → ComplexSpace a → ℂ}
    (hg_an : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => g p.1 p.2)
      (Metric.ball 0 (8 * r) ×ˢ room))
    {B : ℝ} (hg_bd : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room, ‖g ζ w‖ ≤ B) :
    IsAtomic d r θ₀ s₀ α₀ room upper
      (fun _ q Q w => chargePrefactor d π q Q * g (chargeArguments d q Q) w) := by
  let G : ℝ := max 1 B
  have hG1 : 1 ≤ G := le_max_left 1 B
  have hBG : B ≤ G := le_max_right 1 B
  have hfr : 4 * r < 8 * r := by linarith
  have hp_zw : ∀ s : Set (ℂ × (Fin 5 → ℂ) × ComplexSpace a),
      AnalyticOnNhd ℂ (fun p => (p.2.1, p.2.2)) s := fun s =>
    ((analyticOnNhd_fst.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)).prod
      (analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _))).mono (Set.subset_univ s)
  let O : SlowChargeOuter r θ₀ α₀ room upper :=
    { outer := fun j _ ζ w => if j = 0 then g ζ w else 0
      outerFormal := fun j k ζ w => if j = 0 ∧ k = 0 then g ζ w else 0
      formalRadius := 8 * r
      formalRadius_gt := hfr
      gevrey := G
      one_le_gevrey := hG1
      outer_analytic := by
        intro j
        by_cases hj : j = 0
        · subst hj
          have hfun : (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
              if (0 : ℕ) = 0 then g p.2.1 p.2.2 else 0) = fun p => g p.2.1 p.2.2 := by
            ext p; rfl
          rw [hfun]
          exact hg_an.comp (hp_zw _) fun _ hp =>
            ⟨Metric.ball_subset_ball (by linarith) hp.2.1, hp.2.2⟩
        · have hfun : (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
              if j = 0 then g p.2.1 p.2.2 else 0) = fun _ => 0 := by
            ext p; simp [hj]
          rw [hfun]
          exact analyticOnNhd_const
      outer_bound := by
        intro j _ ζ w _ hζ hw
        by_cases hj : j = 0
        · subst hj
          simp only [ite_true, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one]
          exact (hg_bd ζ (Metric.ball_subset_ball (by linarith) hζ) w hw).trans hBG
        · simp only [hj, ite_false, norm_zero]
          positivity
      outerFormal_analytic := by
        intro j k
        by_cases hj : j = 0 ∧ k = 0
        · rcases hj with ⟨rfl, rfl⟩
          have hfun : (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
              if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then g p.1 p.2 else 0) = fun p => g p.1 p.2 := by
            ext p; rfl
          rw [hfun]
          exact hg_an
        · have hfun : (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
              if j = 0 ∧ k = 0 then g p.1 p.2 else 0) = fun _ => 0 := by
            ext p; simp [hj]
          rw [hfun]
          exact analyticOnNhd_const
      outerFormal_bound := by
        intro j k ζ w hζ hw
        by_cases hj : j = 0 ∧ k = 0
        · rcases hj with ⟨rfl, rfl⟩
          simp only [and_self, ite_true, add_zero, zero_add, pow_one, Nat.factorial_zero,
            Nat.cast_one, mul_one]
          exact (hg_bd ζ hζ w hw).trans hBG
        · simp only [hj, ite_false, norm_zero]
          positivity
      outer_formal := by
        refine ⟨1, one_pos, fun proportion hprop_pos _ => ⟨1, 1, one_pos, one_pos, ?_⟩⟩
        intro j q ζ w hq _ _ J hJ1 _
        have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr (additiveInnerRoom_ne_zero_pub hq)
        have hJ_pos : 0 < J := by
          by_contra h0
          have hJ0 : J = 0 := Nat.eq_zero_of_not_pos h0
          subst hJ0
          have : 0 < proportion * ‖q‖ := mul_pos hprop_pos hq_pos
          simp only [Nat.cast_zero, mul_zero] at hJ1
          linarith
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ_pos.ne'
        by_cases hj : j = 0
        · subst hj
          rw [Finset.sum_range_succ']
          have htail : ∑ i ∈ Finset.range m,
              (if (0 : ℕ) = 0 ∧ i + 1 = 0 then g ζ w else 0) * q⁻¹ ^ (i + 1) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp
          rw [htail]
          simp only [and_self, ite_true, pow_zero, mul_one, zero_add, sub_self, norm_zero]
          positivity
        · have hsum : ∑ k ∈ Finset.range (m + 1),
              (if j = 0 ∧ k = 0 then g ζ w else 0) * q⁻¹ ^ k = 0 :=
            Finset.sum_eq_zero fun k _ => by simp [hj]
          rw [hsum]
          simp only [hj, ite_false, sub_zero, norm_zero]
          positivity }
  have hlink : SlowChargeOuterLink d s₀ O (fun _ q Q w => g (chargeArguments d q Q) w) := by
    refine ⟨1, one_pos, fun proportion hprop_pos _ => ⟨1, 1, 1, one_pos, one_pos, ?_⟩⟩
    intro q Q _ hQ w _ _ _ _ _ J hJ1 _
    have hQ_pos : 0 < ‖Q‖ := by linarith
    have hJ_pos : 0 < J := by
      by_contra h0
      have hJ0 : J = 0 := Nat.eq_zero_of_not_pos h0
      subst hJ0
      have : 0 < proportion * ‖Q‖ := mul_pos hprop_pos hQ_pos
      simp only [Nat.cast_zero, mul_zero] at hJ1
      linarith
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ_pos.ne'
    change ‖g (chargeArguments d q Q) w - ∑ j ∈ Finset.range (m + 1),
        (if j = 0 then g (chargeArguments d q Q) w else 0) * Q⁻¹ ^ j‖ ≤
      1 * Real.exp (-(1 * ‖Q‖))
    rw [Finset.sum_range_succ']
    have htail : ∑ i ∈ Finset.range m,
        (if i + 1 = 0 then g (chargeArguments d q Q) w else 0) * Q⁻¹ ^ (i + 1) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp
    rw [htail]
    simp only [ite_true, pow_zero, mul_one, zero_add, sub_self, norm_zero]
    positivity
  exact isAtomic_ofOuter π O hlink

private lemma analyticOnNhd_iteratedDeriv_one {Ω : Set ℂ} (hΩ : IsOpen Ω) (l : ℕ)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω) :
    AnalyticOnNhd ℂ (iteratedDeriv l f) Ω := by
  let F : Unit × ℂ → ℂ := fun p => f p.2
  have hF : AnalyticOnNhd ℂ F (Set.univ ×ˢ Ω) :=
    hf.comp (analyticOnNhd_snd.mono (Set.subset_univ _)) fun _ hp => hp.2
  have hder := analyticOnNhd_iteratedDeriv_snd (isOpen_univ.prod hΩ) l hF
  intro z hz
  exact (hder ((), z) ⟨ trivial, hz ⟩).comp (f := fun w : ℂ => ((), w))
    (analyticAt_const.prod analyticAt_id)

private lemma iteratedDeriv_translate {c₀ : ℂ} {ρ₀ r₁ : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball c₀ ρ₀)) {u₀ : ℂ}
    (hsub : ∀ w ∈ Metric.ball (0 : ℂ) r₁, u₀ + w ∈ Metric.ball c₀ ρ₀) :
    ∀ (l : ℕ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) r₁ →
      iteratedDeriv l (fun w => f (u₀ + w)) z = iteratedDeriv l f (u₀ + z)
  | 0, _, _ => rfl
  | l + 1, z, hz => by
      have hev : iteratedDeriv l (fun w => f (u₀ + w)) =ᶠ[nhds z]
          fun w => iteratedDeriv l f (u₀ + w) :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw =>
          iteratedDeriv_translate hf hsub l hw
      rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
      have hfl := analyticOnNhd_iteratedDeriv_one Metric.isOpen_ball l hf
      have hd1 : HasDerivAt (iteratedDeriv l f) (deriv (iteratedDeriv l f) (u₀ + z)) (u₀ + z) :=
        (hfl (u₀ + z) (hsub z hz)).differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (fun w : ℂ => u₀ + w) 1 z := (hasDerivAt_id z).const_add u₀
      have hcomp : HasDerivAt (fun w : ℂ => iteratedDeriv l f (u₀ + w))
          (deriv (iteratedDeriv l f) (u₀ + z) * 1) z := hd1.comp z hd2
      simpa only [mul_one] using hcomp.deriv

/-- Cauchy estimate for `iteratedDeriv l f u₀` at any point `u₀` in the half-radius ball
`Metric.ball c₀ (ρ₀ / 2)`. -/
theorem cauchy_iteratedDeriv_bound {c₀ : ℂ} {ρ₀ B : ℝ} (hρ₀ : 0 < ρ₀)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball c₀ ρ₀))
    (hf_bd : ∀ v ∈ Metric.ball c₀ ρ₀, ‖f v‖ ≤ B)
    (l : ℕ) {u₀ : ℂ} (hu₀ : u₀ ∈ Metric.ball c₀ (ρ₀ / 2)) :
    ‖iteratedDeriv l f u₀‖ ≤ (l.factorial : ℝ) * (4 / ρ₀) ^ l * B := by
  have hB0 : 0 ≤ B := (norm_nonneg (f c₀)).trans (hf_bd c₀ (Metric.mem_ball_self hρ₀))
  have hsub : ∀ w ∈ Metric.ball (0 : ℂ) (ρ₀ / 2), u₀ + w ∈ Metric.ball c₀ ρ₀ := by
    intro w hw
    have hu₀' : ‖u₀ - c₀‖ < ρ₀ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu₀
    have hw' : ‖w‖ < ρ₀ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : u₀ + w - c₀ = (u₀ - c₀) + w := by ring
    rw [heq]
    linarith [norm_add_le (u₀ - c₀) w]
  let g : ℂ → ℂ := fun w => f (u₀ + w)
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (ρ₀ / 2)) := by
    intro w hw
    exact (hf (u₀ + w) (hsub w hw)).comp (analyticAt_const.add analyticAt_id)
  have hρ4 : 0 < ρ₀ / 4 := by positivity
  have hg_sph : ∀ w ∈ Metric.sphere (0 : ℂ) (ρ₀ / 4), ‖g w‖ ≤ B := by
    intro w hw
    have hwn : ‖w‖ = ρ₀ / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    refine hf_bd (u₀ + w) (hsub w ?_)
    rw [Metric.mem_ball, dist_zero_right, hwn]
    linarith
  have hc_bd := cauchyTaylorCoeff_bound_pub hρ4 hg_sph l
  have hc_eq := cauchyTaylorCoeff_eq_iteratedDeriv_div_factorial hρ4 (by linarith) hg_an l
  have htr := iteratedDeriv_translate hf hsub l (Metric.mem_ball_self (by positivity))
  simp only [add_zero] at htr
  change cauchyTaylorCoeff (ρ₀ / 4) g l = iteratedDeriv l g 0 / (l.factorial : ℂ) at hc_eq
  rw [htr] at hc_eq
  have hfac_ne : ((l.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hid_eq : iteratedDeriv l f u₀ = (l.factorial : ℂ) * cauchyTaylorCoeff (ρ₀ / 4) g l := by
    rw [hc_eq]
    field_simp
  rw [hid_eq, norm_mul, Complex.norm_natCast]
  calc (l.factorial : ℝ) * ‖cauchyTaylorCoeff (ρ₀ / 4) g l‖
      ≤ (l.factorial : ℝ) * (B / (ρ₀ / 4) ^ l) :=
        mul_le_mul_of_nonneg_left hc_bd (Nat.cast_nonneg _)
    _ = (l.factorial : ℝ) * (4 / ρ₀) ^ l * B := by
        rw [div_eq_mul_inv, ← inv_pow, inv_div]
        ring

private lemma isOpen_additiveInnerRoom (θ₀ α₀ : ℝ) (upper : Bool) :
    IsOpen (additiveInnerRoom θ₀ α₀ upper) := by
  unfold additiveInnerRoom
  rw [Set.ofPred_and]
  refine (isOpen_lt continuous_const Complex.continuous_re).inter ?_
  cases upper
  · simpa using isOpen_lt Complex.continuous_im (continuous_const.mul Complex.continuous_re)
  · simpa using isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im

private lemma mem_ball_fin1_iff {c u : ComplexSpace 1} {ρ : ℝ} (hρ : 0 < ρ) :
    u ∈ Metric.ball c ρ ↔ u 0 ∈ Metric.ball (c 0) ρ := by
  simp only [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hρ]
  exact ⟨fun h => h 0, fun h i => by fin_cases i; exact h⟩

private lemma iteratedDeriv_mul_const_aux (l : ℕ) (f : ℂ → ℂ) (c x : ℂ) :
    iteratedDeriv l (fun z => f z * c) x = iteratedDeriv l f x * c := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have heq : iteratedDeriv l (fun z => f z * c) = fun z => iteratedDeriv l f z * c := funext ih
      rw [heq, deriv_mul_const_field]

private lemma iteratedDeriv_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (l : ℕ) (x : ℂ) (hf : ∀ i ∈ s, ContDiffAt ℂ l (f i) x) :
    iteratedDeriv l (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, iteratedDeriv l (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h_eq : (fun z => ∑ i ∈ insert a s, f i z) =
          (f a + fun z => ∑ i ∈ s, f i z) := by
        ext z; exact Finset.sum_insert ha
      rw [h_eq, Finset.sum_insert ha,
        iteratedDeriv_add (hf a (Finset.mem_insert_self a s))
          (ContDiffAt.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Differentiating a 1-slot `SlowChargeOuterSlots` family `l` times with respect to its state slot
yields a 1-slot `SlowChargeOuterSlots` family on the half-radius ball `O.radius / 2`, linked to
`iteratedDeriv l (g R q Q w)`. -/
theorem SlowChargeOuterSlots.exists_slotDeriv {a : ℕ} {d : ℕ} (hd : 0 < d)
    {r θ₀ s₀ α₀ : ℝ} (hr_eq : r = additiveAChargeRadius d) (hθ₀ : 1 ≤ θ₀)
    {room : Set (ComplexSpace a)} (hroom : IsOpen room) {upper : Bool}
    (O : SlowChargeOuterSlots 1 r θ₀ α₀ room upper) (l : ℕ)
    (g : ℝ → ℂ → ℂ → ComplexSpace a → ℂ → ℂ) (T_an : ℝ)
    (hg_an : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T_an < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        AnalyticOnNhd ℂ (g R q Q w) (Metric.ball (O.center 0) O.radius))
    (hlink : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T₀ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T₀ < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ v ∈ Metric.ball O.center O.radius,
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖g R q Q w (v 0) -
            ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w v * Q⁻¹ ^ j‖ ≤
            constant * Real.exp (-(decay * ‖Q‖))) :
    ∃ O' : SlowChargeOuterSlots 1 r θ₀ α₀ room upper,
      O'.center = O.center ∧ O'.radius = O.radius / 2 ∧
      (∃ proportion₀ : ℝ, 0 < proportion₀ ∧
        ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ T₀ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T₀ < ‖Q‖ →
          ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ∀ v ∈ Metric.ball O'.center O'.radius,
          ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
            ‖iteratedDeriv l (g R q Q w) (v 0) -
              ∑ j ∈ Finset.range J, O'.outer j q (chargeArguments d q Q) w v * Q⁻¹ ^ j‖ ≤
              constant * Real.exp (-(decay * ‖Q‖))) := by
  have hρ_pos : 0 < O.radius := O.radius_pos
  have hρ2_pos : 0 < O.radius / 2 := half_pos hρ_pos
  let C_l : ℝ := (l.factorial : ℝ) * (4 / O.radius) ^ l
  have hCl_pos : 0 < C_l := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos l)) (pow_pos (by positivity) l)
  let M_l : ℝ := max 1 C_l
  have hMl_1 : 1 ≤ M_l := le_max_left 1 C_l
  have hCl_le : C_l ≤ M_l := le_max_right 1 C_l
  let G' : ℝ := M_l * O.gevrey
  have hG'1 : 1 ≤ G' := one_le_mul_of_one_le_of_one_le hMl_1 O.one_le_gevrey
  have hMl_pow : ∀ m : ℕ, 1 ≤ m → C_l * O.gevrey ^ m ≤ G' ^ m := by
    intro m hm
    have hm_ne : m ≠ 0 := by omega
    have h1 : C_l ≤ M_l ^ m := hCl_le.trans (le_self_pow₀ hMl_1 hm_ne)
    calc C_l * O.gevrey ^ m ≤ M_l ^ m * O.gevrey ^ m :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (zero_le_one.trans O.one_le_gevrey) m)
      _ = G' ^ m := (mul_pow M_l O.gevrey m).symm
  let cnst1 : ℂ →L[ℂ] ComplexSpace 1 := ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ
  let proj0 : ComplexSpace 1 →L[ℂ] ℂ := ContinuousLinearMap.proj (0 : Fin 1)
  have hc1_an : AnalyticOnNhd ℂ (fun z : ℂ => (fun _ : Fin 1 => z)) Set.univ :=
    fun z _ => cnst1.analyticAt z
  have hp0_an : AnalyticOnNhd ℂ (fun u : ComplexSpace 1 => u 0) Set.univ :=
    fun u _ => proj0.analyticAt u
  have houter_z_an : ∀ j (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
        AnalyticOnNhd ℂ (fun z => O.outer j q ζ w (fun _ => z)) (Metric.ball (O.center 0) O.radius) := by
    intro j q ζ w hq hζ hw
    have hmap : AnalyticOnNhd ℂ
        (fun z : ℂ => (q, ζ, w, (fun _ : Fin 1 => z))) (Metric.ball (O.center 0) O.radius) :=
      ((analyticOnNhd_const (v := q)).prod
        ((analyticOnNhd_const (v := ζ)).prod
          ((analyticOnNhd_const (v := w)).prod hc1_an))).mono (Set.subset_univ _)
    exact (O.outer_analytic j).comp hmap
      (fun z hz => ⟨hq, hζ, hw, (mem_ball_fin1_iff hρ_pos).mpr hz⟩)
  have hformal_z_an : ∀ j k (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      ζ ∈ Metric.ball 0 O.formalRadius → w ∈ room →
        AnalyticOnNhd ℂ (fun z => O.outerFormal j k ζ w (fun _ => z)) (Metric.ball (O.center 0) O.radius) := by
    intro j k ζ w hζ hw
    have hmap : AnalyticOnNhd ℂ
        (fun z : ℂ => (ζ, w, (fun _ : Fin 1 => z))) (Metric.ball (O.center 0) O.radius) :=
      ((analyticOnNhd_const (v := ζ)).prod
        ((analyticOnNhd_const (v := w)).prod hc1_an)).mono (Set.subset_univ _)
    exact (O.outerFormal_analytic j k).comp hmap
      (fun z hz => ⟨hζ, hw, (mem_ball_fin1_iff hρ_pos).mpr hz⟩)
  let O' : SlowChargeOuterSlots 1 r θ₀ α₀ room upper :=
    { center := O.center
      radius := O.radius / 2
      radius_pos := hρ2_pos
      outer := fun j q ζ w u => iteratedDeriv l (fun z => O.outer j q ζ w (fun _ => z)) (u 0)
      outerFormal := fun j k ζ w u => iteratedDeriv l (fun z => O.outerFormal j k ζ w (fun _ => z)) (u 0)
      formalRadius := O.formalRadius
      formalRadius_gt := O.formalRadius_gt
      gevrey := G'
      one_le_gevrey := hG'1
      outer_analytic := by
        intro j
        let E₁ := ℂ × (Fin 5 → ℂ) × ComplexSpace a
        let U₁ : Set E₁ := additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room
        have hU₁ : IsOpen U₁ :=
          (isOpen_additiveInnerRoom θ₀ α₀ upper).prod (Metric.isOpen_ball.prod hroom)
        let F₁ : E₁ × ℂ → ℂ := fun x => O.outer j x.1.1 x.1.2.1 x.1.2.2 (fun _ => x.2)
        have hF₁ : AnalyticOnNhd ℂ F₁ (U₁ ×ˢ Metric.ball (O.center 0) O.radius) := by
          have he1 : AnalyticOnNhd ℂ (fun y : E₁ × ℂ => y.1) Set.univ := analyticOnNhd_fst
          have hq : AnalyticOnNhd ℂ (fun y : E₁ × ℂ => y.1.1) Set.univ :=
            analyticOnNhd_fst.comp he1 (Set.mapsTo_univ _ _)
          have hrest : AnalyticOnNhd ℂ (fun y : E₁ × ℂ => y.1.2) Set.univ :=
            analyticOnNhd_snd.comp he1 (Set.mapsTo_univ _ _)
          have hζ : AnalyticOnNhd ℂ (fun y : E₁ × ℂ => y.1.2.1) Set.univ :=
            analyticOnNhd_fst.comp hrest (Set.mapsTo_univ _ _)
          have hw : AnalyticOnNhd ℂ (fun y : E₁ × ℂ => y.1.2.2) Set.univ :=
            analyticOnNhd_snd.comp hrest (Set.mapsTo_univ _ _)
          have hu : AnalyticOnNhd ℂ (fun y : E₁ × ℂ => (fun _ : Fin 1 => y.2)) Set.univ :=
            hc1_an.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
          have hφ₁ : AnalyticOnNhd ℂ
              (fun y : E₁ × ℂ => (y.1.1, y.1.2.1, y.1.2.2, (fun _ : Fin 1 => y.2)))
              (U₁ ×ˢ Metric.ball (O.center 0) O.radius) :=
            (hq.prod (hζ.prod (hw.prod hu))).mono (Set.subset_univ _)
          exact (O.outer_analytic j).comp hφ₁
            (fun x hx => ⟨hx.1.1, hx.1.2.1, hx.1.2.2, (mem_ball_fin1_iff hρ_pos).mpr hx.2⟩)
        have hder := analyticOnNhd_iteratedDeriv_snd (hU₁.prod Metric.isOpen_ball) l hF₁
        let Dom₁ : Set (ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1) :=
          additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball 0 (2 * r) ×ˢ room ×ˢ
            Metric.ball O.center (O.radius / 2)
        have hs1 : AnalyticOnNhd ℂ
            (fun y : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => y.2) Set.univ :=
          analyticOnNhd_snd
        have hs2 : AnalyticOnNhd ℂ
            (fun y : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => y.2.2) Set.univ :=
          analyticOnNhd_snd.comp hs1 (Set.mapsTo_univ _ _)
        have hψ₁ : AnalyticOnNhd ℂ
            (fun y : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
              ((y.1, y.2.1, y.2.2.1), y.2.2.2 0)) Dom₁ :=
          ((analyticOnNhd_fst.prod
            ((analyticOnNhd_fst.comp hs1 (Set.mapsTo_univ _ _)).prod
              (analyticOnNhd_fst.comp hs2 (Set.mapsTo_univ _ _)))).prod
            (hp0_an.comp (analyticOnNhd_snd.comp hs2 (Set.mapsTo_univ _ _))
              (Set.mapsTo_univ _ _))).mono (Set.subset_univ _)
        exact hder.comp hψ₁ (fun p hp =>
          ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩,
            Metric.ball_subset_ball (by linarith only [hρ_pos])
              ((mem_ball_fin1_iff hρ2_pos).mp hp.2.2.2)⟩)
      outer_bound := by
        intro j q ζ w u hq hζ hw hu
        have hu0 : u 0 ∈ Metric.ball (O.center 0) (O.radius / 2) :=
          (mem_ball_fin1_iff hρ2_pos).mp hu
        have hcau := cauchy_iteratedDeriv_bound hρ_pos
          (houter_z_an j q ζ w hq hζ hw)
          (fun v hv => O.outer_bound j q ζ w (fun _ => v) hq hζ hw ((mem_ball_fin1_iff hρ_pos).mpr hv))
          l hu0
        calc ‖iteratedDeriv l (fun z => O.outer j q ζ w (fun _ => z)) (u 0)‖
            ≤ C_l * (O.gevrey ^ (j + 1) * (j.factorial : ℝ)) := hcau
          _ = (C_l * O.gevrey ^ (j + 1)) * (j.factorial : ℝ) := by ring
          _ ≤ G' ^ (j + 1) * (j.factorial : ℝ) :=
              mul_le_mul_of_nonneg_right (hMl_pow (j + 1) (Nat.succ_pos j)) (Nat.cast_nonneg _)
      outerFormal_analytic := by
        intro j k
        let E₂ := (Fin 5 → ℂ) × ComplexSpace a
        let U₂ : Set E₂ := Metric.ball 0 O.formalRadius ×ˢ room
        have hU₂ : IsOpen U₂ := Metric.isOpen_ball.prod hroom
        let F₂ : E₂ × ℂ → ℂ := fun x => O.outerFormal j k x.1.1 x.1.2 (fun _ => x.2)
        have hF₂ : AnalyticOnNhd ℂ F₂ (U₂ ×ˢ Metric.ball (O.center 0) O.radius) := by
          have he2 : AnalyticOnNhd ℂ (fun y : E₂ × ℂ => y.1) Set.univ := analyticOnNhd_fst
          have hφ₂ : AnalyticOnNhd ℂ
              (fun y : E₂ × ℂ => (y.1.1, y.1.2, (fun _ : Fin 1 => y.2)))
              (U₂ ×ˢ Metric.ball (O.center 0) O.radius) :=
            ((analyticOnNhd_fst.comp he2 (Set.mapsTo_univ _ _)).prod
              ((analyticOnNhd_snd.comp he2 (Set.mapsTo_univ _ _)).prod
                (hc1_an.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)))).mono (Set.subset_univ _)
          exact (O.outerFormal_analytic j k).comp hφ₂
            (fun x hx => ⟨hx.1.1, hx.1.2, (mem_ball_fin1_iff hρ_pos).mpr hx.2⟩)
        have hder := analyticOnNhd_iteratedDeriv_snd (hU₂.prod Metric.isOpen_ball) l hF₂
        let Dom₂ : Set ((Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1) :=
          Metric.ball 0 O.formalRadius ×ˢ room ×ˢ Metric.ball O.center (O.radius / 2)
        have hq1 : AnalyticOnNhd ℂ
            (fun y : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => y.2) Set.univ :=
          analyticOnNhd_snd
        have hψ₂ : AnalyticOnNhd ℂ
            (fun y : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => ((y.1, y.2.1), y.2.2 0))
            Dom₂ :=
          ((analyticOnNhd_fst.prod (analyticOnNhd_fst.comp hq1 (Set.mapsTo_univ _ _))).prod
            (hp0_an.comp (analyticOnNhd_snd.comp hq1 (Set.mapsTo_univ _ _))
              (Set.mapsTo_univ _ _))).mono (Set.subset_univ _)
        exact hder.comp hψ₂ (fun p hp =>
          ⟨⟨hp.1, hp.2.1⟩,
            Metric.ball_subset_ball (by linarith only [hρ_pos])
              ((mem_ball_fin1_iff hρ2_pos).mp hp.2.2)⟩)
      outerFormal_bound := by
        intro j k ζ w u hζ hw hu
        have hu0 : u 0 ∈ Metric.ball (O.center 0) (O.radius / 2) :=
          (mem_ball_fin1_iff hρ2_pos).mp hu
        have hcau := cauchy_iteratedDeriv_bound hρ_pos
          (hformal_z_an j k ζ w hζ hw)
          (fun v hv => O.outerFormal_bound j k ζ w (fun _ => v) hζ hw ((mem_ball_fin1_iff hρ_pos).mpr hv))
          l hu0
        calc ‖iteratedDeriv l (fun z => O.outerFormal j k ζ w (fun _ => z)) (u 0)‖
            ≤ C_l * (O.gevrey ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ)) := hcau
          _ = (C_l * O.gevrey ^ (j + k + 1)) * (j.factorial : ℝ) * (k.factorial : ℝ) := by ring
          _ ≤ G' ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hMl_pow (j + k + 1) (Nat.succ_pos _)) (Nat.cast_nonneg _))
                (Nat.cast_nonneg _)
      outer_formal := by
        obtain ⟨prop₀, hprop₀, hof⟩ := O.outer_formal
        refine ⟨prop₀, hprop₀, fun prop hp hple => ?_⟩
        obtain ⟨dec, cst, hdec, hcst, hrem⟩ := hof prop hp hple
        refine ⟨dec, cst, hdec, hcst, fun j q ζ w u hq hζ hw hu J hJ1 hJ2 => ?_⟩
        have hu0 : u 0 ∈ Metric.ball (O.center 0) (O.radius / 2) :=
          (mem_ball_fin1_iff hρ2_pos).mp hu
        have hr0 : 0 < r := by
          have h16 : (16 : ℝ) ≤ additiveAChargeRadius d := additiveBChargeRadius_ge_sixteen d
          linarith only [hr_eq, h16]
        have hζ' : ζ ∈ Metric.ball 0 O.formalRadius :=
          Metric.ball_subset_ball (by linarith only [O.formalRadius_gt, hr0]) hζ
        let E_fn : ℂ → ℂ := fun z =>
          O.outer j q ζ w (fun _ => z) -
            ∑ k ∈ Finset.range J, O.outerFormal j k ζ w (fun _ => z) * q⁻¹ ^ k
        have hE_an : AnalyticOnNhd ℂ E_fn (Metric.ball (O.center 0) O.radius) := by
          refine (houter_z_an j q ζ w hq hζ hw).sub ?_
          intro z hz
          have : AnalyticAt ℂ
              (fun z' => ∑ k ∈ Finset.range J, O.outerFormal j k ζ w (fun _ => z') * q⁻¹ ^ k) z := by
            clear E_fn hJ1 hJ2
            induction J with
            | zero => simpa using analyticAt_const
            | succ m ih =>
                simp only [Finset.sum_range_succ]
                exact ih.add ((hformal_z_an j m ζ w hζ' hw z hz).mul analyticAt_const)
          exact this
        have hcau := cauchy_iteratedDeriv_bound hρ_pos hE_an
          (fun v hv => hrem j q ζ w (fun _ => v) hq hζ hw ((mem_ball_fin1_iff hρ_pos).mpr hv) J hJ1 hJ2)
          l hu0
        have hu0_in : u 0 ∈ Metric.ball (O.center 0) O.radius :=
          Metric.ball_subset_ball (by linarith) hu0
        have hcd_out : ContDiffAt ℂ l (fun z => O.outer j q ζ w (fun _ => z)) (u 0) :=
          (houter_z_an j q ζ w hq hζ hw (u 0) hu0_in).contDiffAt
        have hcd_sum : ContDiffAt ℂ l
            (fun z => ∑ k ∈ Finset.range J, O.outerFormal j k ζ w (fun _ => z) * q⁻¹ ^ k) (u 0) :=
          ContDiffAt.sum fun k _ => (hformal_z_an j k ζ w hζ' hw (u 0) hu0_in).contDiffAt.mul contDiffAt_const
        have hid_eq : iteratedDeriv l E_fn (u 0) =
            iteratedDeriv l (fun z => O.outer j q ζ w (fun _ => z)) (u 0) -
              ∑ k ∈ Finset.range J,
                iteratedDeriv l (fun z => O.outerFormal j k ζ w (fun _ => z)) (u 0) * q⁻¹ ^ k := by
          change iteratedDeriv l ((fun z => O.outer j q ζ w (fun _ => z)) -
              (fun z => ∑ k ∈ Finset.range J, O.outerFormal j k ζ w (fun _ => z) * q⁻¹ ^ k))
              (u 0) = _
          rw [iteratedDeriv_sub hcd_out hcd_sum, iteratedDeriv_finset_sum_aux _ _ l (u 0)
            (fun k _ => (hformal_z_an j k ζ w hζ' hw (u 0) hu0_in).contDiffAt.mul contDiffAt_const)]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          exact iteratedDeriv_mul_const_aux l _ _ _
        rw [← hid_eq]
        calc ‖iteratedDeriv l E_fn (u 0)‖
            ≤ C_l * (cst * O.gevrey ^ (j + 1) * (j.factorial : ℝ) * Real.exp (-(dec * ‖q‖))) := hcau
          _ = cst * (C_l * O.gevrey ^ (j + 1)) * (j.factorial : ℝ) * Real.exp (-(dec * ‖q‖)) := by ring
          _ ≤ cst * G' ^ (j + 1) * (j.factorial : ℝ) * Real.exp (-(dec * ‖q‖)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hMl_pow (j + 1) (Nat.succ_pos j)) hcst.le)
                  (Nat.cast_nonneg _))
                (Real.exp_pos _).le }
  refine ⟨O', rfl, rfl, ?_⟩
  obtain ⟨prop₀, hprop₀, hlk⟩ := hlink
  refine ⟨prop₀, hprop₀, fun prop hp hple => ?_⟩
  obtain ⟨T₀, dec, cst, hdec, hcst, hbd⟩ := hlk prop hp hple
  refine ⟨max T₀ T_an, dec, C_l * cst, hdec, mul_pos hCl_pos hcst, ?_⟩
  intro q Q hqQ hT w hw R hR1 hR2 hqR v hv J hJ1 hJ2
  have hT₀ : T₀ < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT
  have hTan : T_an < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT
  have hq_in : q ∈ additiveInnerRoom θ₀ α₀ upper := ⟨hqQ.1, hqQ.2.2.2.1⟩
  have hζ_in : chargeArguments d q Q ∈ Metric.ball 0 (2 * r) := by
    rw [hr_eq]
    exact (chargeArguments_wide hd hθ₀ upper hqQ hR2).1
  have hg_an_pt := hg_an q Q hqQ hTan w hw R hR1 hR2 hqR
  let E_act : ℂ → ℂ := fun z =>
    g R q Q w z -
      ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w (fun _ => z) * Q⁻¹ ^ j
  have hE_an : AnalyticOnNhd ℂ E_act (Metric.ball (O.center 0) O.radius) := by
    refine hg_an_pt.sub ?_
    intro z hz
    have : AnalyticAt ℂ
        (fun z' => ∑ j ∈ Finset.range J,
          O.outer j q (chargeArguments d q Q) w (fun _ => z') * Q⁻¹ ^ j) z := by
      clear E_act hJ1 hJ2
      induction J with
      | zero => simpa using analyticAt_const
      | succ m ih =>
          simp only [Finset.sum_range_succ]
          exact ih.add ((houter_z_an m q (chargeArguments d q Q) w hq_in hζ_in hw z hz).mul analyticAt_const)
    exact this
  have hv0 : v 0 ∈ Metric.ball (O.center 0) (O.radius / 2) :=
    (mem_ball_fin1_iff hρ2_pos).mp hv
  have hv0_in : v 0 ∈ Metric.ball (O.center 0) O.radius :=
    Metric.ball_subset_ball (by linarith) hv0
  have hcau := cauchy_iteratedDeriv_bound hρ_pos hE_an
    (fun z hz => by
      have hz1 : (fun _ : Fin 1 => z) ∈ Metric.ball O.center O.radius :=
        (mem_ball_fin1_iff hρ_pos).mpr hz
      exact hbd q Q hqQ hT₀ w hw R hR1 hR2 hqR (fun _ => z) hz1 J hJ1 hJ2)
    l hv0
  have hcd_g : ContDiffAt ℂ l (g R q Q w) (v 0) := (hg_an_pt (v 0) hv0_in).contDiffAt
  have hcd_sum : ContDiffAt ℂ l
      (fun z => ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w (fun _ => z) * Q⁻¹ ^ j)
      (v 0) :=
    ContDiffAt.sum fun j _ =>
      (houter_z_an j q (chargeArguments d q Q) w hq_in hζ_in hw (v 0) hv0_in).contDiffAt.mul contDiffAt_const
  have hid_eq : iteratedDeriv l E_act (v 0) =
      iteratedDeriv l (g R q Q w) (v 0) -
        ∑ j ∈ Finset.range J, O'.outer j q (chargeArguments d q Q) w v * Q⁻¹ ^ j := by
    change iteratedDeriv l (g R q Q w -
        (fun z => ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w (fun _ => z) * Q⁻¹ ^ j))
        (v 0) = _
    rw [iteratedDeriv_sub hcd_g hcd_sum, iteratedDeriv_finset_sum_aux _ _ l (v 0)
      (fun j _ => (houter_z_an j q (chargeArguments d q Q) w hq_in hζ_in hw (v 0) hv0_in).contDiffAt.mul
        contDiffAt_const)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact iteratedDeriv_mul_const_aux l _ _ _
  rw [← hid_eq]
  calc ‖iteratedDeriv l E_act (v 0)‖
      ≤ C_l * (cst * Real.exp (-(dec * ‖Q‖))) := hcau
    _ = C_l * cst * Real.exp (-(dec * ‖Q‖)) := by ring

/-! ### 2. Analyticity of `residualOuterUnit` / `residualOuterFormalArguments` and outer segment geometry -/

private lemma b_negPower_cast (S : AdditiveBSpec) (j : Fin S.slow.count)
    (hj : S.slow.exponent j < 0) :
    ((residualNegativePower S j : ℕ) : ℂ) =
      -((S.slow.exponent j : ℚ) : ℂ) * (additiveBDenominator S : ℂ) := by
  obtain ⟨k, hk⟩ := additiveBDenominator_dvd_slow S j
  set e := S.slow.exponent j
  have hX : -e * (additiveBDenominator S : ℚ) = ((-(e.num) * (k : ℤ) : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    have h := Rat.mul_den_eq_num e
    linear_combination (-(k : ℚ)) * h
  have hnum : e.num < 0 := Rat.num_neg.mpr hj
  have hnn : 0 ≤ -(e.num) * (k : ℤ) := by
    have : (0 : ℤ) ≤ k := by positivity
    nlinarith
  have hC := congrArg (fun q : ℚ => (q : ℂ)) hX
  push_cast at hC
  unfold residualNegativePower
  rw [hX, Rat.num_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  push_cast
  exact hC.symm

private lemma b_neg_power_le (q : ℚ) (d E : ℕ) (hdvd : q.den ∣ d)
    (hq : -q ≤ (E : ℚ)) : (-q * (d : ℚ)).num.toNat ≤ d * E := by
  obtain ⟨k, hk⟩ := hdvd
  have hcast : -q * (d : ℚ) = ((-q.num * (k : ℤ) : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    have hmd := Rat.mul_den_eq_num q
    linear_combination (-(k : ℚ)) * hmd
  rw [hcast, Rat.num_intCast, Int.toNat_le]
  have hle : (-q * (d : ℚ)) ≤ ((d * E : ℕ) : ℚ) := by
    have hd0 : (0 : ℚ) ≤ d := by positivity
    push_cast
    nlinarith
  rw [hcast] at hle
  exact_mod_cast hle

private lemma b_unit_small (c m R : ℝ) (d E : ℕ) (hc : 0 < c)
    (hm8 : m ≤ 1 / 8) (hR : 2 ≤ R) (hd : 1 ≤ d) (hcore : c * R ^ (d * (1 + E)) ≤ 1 / 2000)
    {y1 : ℝ} (hy : y1 < 7 / 4 * (c * m)) :
    y1 * R ^ d < 7 / 64000 ∧ y1 * R ^ d * E ≤ 7 / 64000 := by
  have hR0 : 0 < R := by linarith
  have hT1 : (1 : ℝ) ≤ R ^ (d * E) := one_le_pow₀ (by linarith)
  have hET : (E : ℝ) ≤ R ^ (d * E) := by
    have h1 : E ≤ d * E := le_mul_of_one_le_left (Nat.zero_le _) hd
    have h2 : (E : ℝ) < 2 ^ E := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ E ≤ R ^ E := pow_le_pow_left₀ (by norm_num) hR E
    have h4 : R ^ E ≤ R ^ (d * E) := pow_le_pow_right₀ (by linarith) h1
    linarith
  have hpow : R ^ (d * (1 + E)) = R ^ d * R ^ (d * E) := by
    rw [show d * (1 + E) = d + d * E by ring, pow_add]
  have hRd0 : 0 < R ^ d := pow_pos hR0 d
  have hKd0 : 0 ≤ c * R ^ d := (mul_pos hc hRd0).le
  have hcK : c * R ^ d * R ^ (d * E) = c * R ^ (d * (1 + E)) := by rw [hpow]; ring
  have hKd1 : c * R ^ d ≤ 1 / 2000 := by
    have : c * R ^ d ≤ c * R ^ d * R ^ (d * E) := le_mul_of_one_le_right hKd0 hT1
    linarith
  have hKdE : c * R ^ d * E ≤ 1 / 2000 := by
    have : c * R ^ d * E ≤ c * R ^ d * R ^ (d * E) := mul_le_mul_of_nonneg_left hET hKd0
    linarith
  have hy' : y1 * R ^ d < 7 / 4 * (m * (c * R ^ d)) := by
    have := mul_lt_mul_of_pos_right hy hRd0
    linarith
  have hmK : m * (c * R ^ d) ≤ 1 / 8 * (c * R ^ d) := mul_le_mul_of_nonneg_right hm8 hKd0
  have hmKE : m * (c * R ^ d) * E ≤ 1 / 8 * (c * R ^ d) * E :=
    mul_le_mul_of_nonneg_right hmK (Nat.cast_nonneg E)
  refine ⟨by linarith, ?_⟩
  have h2 : y1 * R ^ d * E ≤ 7 / 4 * (m * (c * R ^ d)) * E :=
    mul_le_mul_of_nonneg_right hy'.le (Nat.cast_nonneg E)
  linarith

private lemma b_mem_invRoom {a b : ℂ} (ha : ‖a‖ < 1 / 64) (hb : ‖b‖ < 1 / 2) :
    ((1 : ℂ), a, 1 - b) ∈ inverseActionRoom := by
  show ‖a‖ < 1 / 64 ∧ ‖(1 : ℂ)‖ / 2 < ‖1 - b‖ ∧
    -(‖1 - b‖ * ‖(1 : ℂ)‖ / 2) < ((1 - b) * starRingEnd ℂ 1).re
  have h1 : 1 - ‖b‖ ≤ ‖1 - b‖ := by
    have := norm_sub_norm_le (1 : ℂ) b
    rwa [norm_one] at this
  have h2 := Complex.re_le_norm b
  have h3 : 0 ≤ ‖1 - b‖ := norm_nonneg _
  simp only [norm_one, map_one, mul_one, Complex.sub_re, Complex.one_re]
  exact ⟨ha, by linarith, by linarith⟩

private lemma b_inv_unit_bound {a b : ℂ} {u : ℝ} (ha : ‖a‖ ≤ u) (hb : ‖b‖ ≤ u)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16) (hmem : ((1 : ℂ), a, 1 - b) ∈ inverseActionRoom) :
    ‖inverseAction ((1 : ℂ), a, 1 - b) - 1‖ ≤ 18 * u := by
  have hspec : ‖inverseAction ((1 : ℂ), a, 1 - b) - (1 - b)‖ ≤ 16 * ‖a‖ * ‖1 - b‖ :=
    (inverseAction_spec.2 _ hmem).2.1
  have hb1 : ‖1 - b‖ ≤ 1 + u := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have h2 : 16 * ‖a‖ * ‖1 - b‖ ≤ 16 * u * (1 + u) :=
    mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb1 (norm_nonneg _) (by linarith)
  have hsplit : inverseAction ((1 : ℂ), a, 1 - b) - 1 =
      (inverseAction ((1 : ℂ), a, 1 - b) - (1 - b)) - b := by ring
  rw [hsplit]
  calc ‖(inverseAction ((1 : ℂ), a, 1 - b) - (1 - b)) - b‖
      ≤ ‖inverseAction ((1 : ℂ), a, 1 - b) - (1 - b)‖ + ‖b‖ := norm_sub_le _ _
    _ ≤ 16 * u * (1 + u) + u := add_le_add (hspec.trans h2) hb
    _ ≤ 18 * u := by nlinarith [mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ 1 / 16 - u)]

private lemma b_norm_cpow_le {z : ℂ} {x E e : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (h1 : 1 - x ≤ ‖z‖) (h2 : ‖z‖ ≤ 1 + x) (he : |e| ≤ E) :
    ‖z ^ (e : ℂ)‖ ≤ Real.exp (2 * x * E) := by
  have htpos : 0 < ‖z‖ := by linarith
  rw [Complex.norm_cpow_real, Real.rpow_def_of_pos htpos]
  apply Real.exp_le_exp.2
  have hup : Real.log ‖z‖ ≤ x := by linarith [Real.log_le_sub_one_of_pos htpos]
  have hlow : 1 - ‖z‖⁻¹ ≤ Real.log ‖z‖ := Real.one_sub_inv_le_log_of_pos htpos
  have hinvpos : 0 < ‖z‖⁻¹ := inv_pos.2 htpos
  have hinv : ‖z‖⁻¹ ≤ 1 + 2 * x := by
    have hmul : ‖z‖⁻¹ * ‖z‖ = 1 := inv_mul_cancel₀ htpos.ne'
    nlinarith [mul_nonneg hinvpos.le (sub_nonneg.2 h1),
      mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  have hlog : |Real.log ‖z‖| ≤ 2 * x := abs_le.mpr ⟨by linarith, by linarith⟩
  calc Real.log ‖z‖ * e ≤ |Real.log ‖z‖ * e| := le_abs_self _
    _ = |Real.log ‖z‖| * |e| := abs_mul _ _
    _ ≤ 2 * x * E := mul_le_mul hlog he (abs_nonneg _) (by linarith)

private lemma b_exp_le_two {t : ℝ} (ht : t ≤ 1 / 2) : Real.exp t ≤ 2 := by
  have hE : 0 < Real.exp t := Real.exp_pos t
  have h1 : -t + 1 ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp t * (-t + 1) ≤ Real.exp t * Real.exp (-t) :=
    mul_le_mul_of_nonneg_left h1 hE.le
  have h4 : Real.exp t * (1 / 2) ≤ Real.exp t * (-t + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hE.le
  linarith

private lemma b_mem_slit {z : ℂ} {x : ℝ} (h : ‖z - 1‖ ≤ x) (hx : x < 1) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h2 := abs_le.1 ((Complex.abs_re_le_norm (z - 1)).trans h)
  simp only [Complex.sub_re, Complex.one_re] at h2
  linarith [h2.1]

/-- Analyticity and box bounds for `residualOuterUnit` and `residualOuterFormalArguments` on
`Metric.ball 0 (8 * r) ×ˢ room ×ˢ Metric.ball S.stateCenter (4 * P.ordinaryRadius)`. -/
theorem residualOuterArguments_analytic
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        residualOuterUnit S p.1 (additiveBComplexBounded C p.2))
      (Metric.ball 0 (8 * r) ×ˢ room) ∧
    AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a × ℂ =>
        residualOuterFormalArguments S p.1 (additiveBComplexBounded C p.2.1) p.2.2)
      (Metric.ball 0 (8 * r) ×ˢ room ×ˢ Metric.ball (S.stateCenter : ℂ) (4 * P.ordinaryRadius)) ∧
    ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room,
      ‖residualOuterUnit S ζ (additiveBComplexBounded C w) - 1‖ < 1 / 8 ∧
      residualOuterUnit S ζ (additiveBComplexBounded C w) ∈ Complex.slitPlane ∧
      ∀ v ∈ Metric.ball (S.stateCenter : ℂ) (4 * P.ordinaryRadius),
        ‖fun i : Fin (S.slow.count + 1) =>
          residualOuterFormalArguments S ζ (additiveBComplexBounded C w) v
            (Fin.castAdd (1 + S.ordinaryDimension) i)‖ < P.profileRadius ∧
        ‖(fun i : Fin (1 + S.ordinaryDimension) =>
          residualOuterFormalArguments S ζ (additiveBComplexBounded C w) v
            (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ < 4 * P.ordinaryRadius := by
  intro d r room
  have hd1 : 1 ≤ d := additiveBDenominator_pos S
  have hR : (2 : ℝ) ≤ 8 * r := by
    have := additiveBChargeRadius_ge_sixteen d
    linarith
  have hR0 : 0 < 8 * r := by linarith
  set E : ℕ := additiveBRoomExponentBound (additiveBRoomData S)
  set m : ℝ := min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
    (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)
  have hm8 : m ≤ 1 / 8 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans T.geometry.tilt_small.le
  have hmP : m ≤ P.profileRadius :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hPpos : 0 < P.profileRadius := P.profileRadius_positive
  have hOrdPos : 0 < P.ordinaryRadius := P.ordinaryRadius_positive
  have hcore : c' * (8 * r) ^ (d * (1 + E)) ≤ 1 / 2000 := by
    have hfrac : additiveBChargeRoomFraction (additiveBRoomData S) ≤ 1 / 4096 :=
      additiveBChargeRoomFraction_le_inv4096_pub _
    have hpos : 0 < (8 * r) ^ (d * (1 + E)) := pow_pos hR0 _
    have h1 : c' * (8 * r) ^ (d * (1 + E)) ≤ additiveBChargeRoomFraction (additiveBRoomData S) :=
      (le_div_iff₀ hpos).1 hcc
    linarith
  have hc1 : c' ≤ 1 / 2000 := by
    have h1 : (1 : ℝ) ≤ (8 * r) ^ (d * (1 + E)) := one_le_pow₀ (by linarith)
    linarith [le_mul_of_one_le_right hc'.le h1]
  have hKd : c' * (8 * r) ^ d ≤ 1 / 2000 := by
    have h1 : (1 : ℝ) ≤ (8 * r) ^ (d * E) := one_le_pow₀ (by linarith)
    have h2 : (8 * r) ^ (d * (1 + E)) = (8 * r) ^ d * (8 * r) ^ (d * E) := by
      rw [show d * (1 + E) = d + d * E by ring, pow_add]
    have h3 : c' * (8 * r) ^ d ≤ c' * (8 * r) ^ d * (8 * r) ^ (d * E) :=
      le_mul_of_one_le_right (mul_pos hc' (pow_pos hR0 d)).le h1
    have h4 : c' * (8 * r) ^ d * (8 * r) ^ (d * E) = c' * (8 * r) ^ (d * (1 + E)) := by
      rw [h2]; ring
    linarith
  have hEle : ∀ j : Fin S.slow.count, ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤ E := by
    intro j
    have hs : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤
        ∑ i : Fin S.slow.count, ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊ :=
      Finset.single_le_sum (f := fun i : Fin S.slow.count => ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    dsimp [E, additiveBRoomExponentBound, additiveBRoomData]
    omega
  have hEQR : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ) := fun j =>
    (Nat.le_ceil _).trans (by exact_mod_cast hEle j)
  have hEQ : ∀ j : Fin S.slow.count, -(S.slow.exponent j) ≤ (E : ℚ) := fun j => by
    have h2 : -((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := by
      linarith [neg_abs_le ((S.slow.exponent j : ℚ) : ℝ), hEQR j]
    exact_mod_cast h2
  have hkey : ∀ (ζ : Fin 5 → ℂ) (y : AdditiveBBoundedPoint S),
      ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) → ‖y.1‖ < 7 / 4 * (c' * m) →
      ((1 : ℂ), y.1 * ζ 0 ^ d, 1 - y.1 * ζ 0 ^ (d - 1) * ζ 1) ∈ inverseActionRoom ∧
      ‖residualOuterUnit S ζ y - 1‖ ≤ 18 * (‖y.1‖ * (8 * r) ^ d) ∧
      ‖y.1‖ * (8 * r) ^ d < 7 / 64000 ∧ ‖y.1‖ * (8 * r) ^ d * E ≤ 7 / 64000 := by
    intro ζ y hζ hy1
    have hζn : ‖ζ‖ < 8 * r := by simpa only [mem_ball_zero_iff] using hζ
    have hζ0 : ‖ζ 0‖ ≤ 8 * r := (norm_le_pi_norm ζ 0).trans hζn.le
    have hζ1 : ‖ζ 1‖ ≤ 8 * r := (norm_le_pi_norm ζ 1).trans hζn.le
    have hd_split : (8 * r) ^ (d - 1) * (8 * r) = (8 * r) ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd1]
    have ha_le : ‖y.1 * ζ 0 ^ d‖ ≤ ‖y.1‖ * (8 * r) ^ d := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ0 d) (norm_nonneg _)
    have hb_le : ‖y.1 * ζ 0 ^ (d - 1) * ζ 1‖ ≤ ‖y.1‖ * (8 * r) ^ d := by
      rw [norm_mul, norm_mul, norm_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖ζ 0‖ ^ (d - 1) * ‖ζ 1‖
          ≤ (8 * r) ^ (d - 1) * (8 * r) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hζ0 _) hζ1 (norm_nonneg _)
              (pow_nonneg (by linarith [additiveBChargeRadius_ge_sixteen d]) _)
        _ = (8 * r) ^ d := hd_split
    obtain ⟨hs1, hs2⟩ := b_unit_small c' m (8 * r) d E hc' hm8 hR hd1 hcore hy1
    have hmem : ((1 : ℂ), y.1 * ζ 0 ^ d, 1 - y.1 * ζ 0 ^ (d - 1) * ζ 1) ∈ inverseActionRoom :=
      b_mem_invRoom (ha_le.trans_lt (by linarith)) (hb_le.trans_lt (by linarith))
    refine ⟨hmem, ?_, hs1, hs2⟩
    exact b_inv_unit_bound ha_le hb_le (by positivity) (by linarith) hmem
  let clmB := additiveBComplexBoundedCLM C
  let projZ0 : (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let projZ1 : (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  have hU_an : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      residualOuterUnit S p.1 (additiveBComplexBounded C p.2))
      (Metric.ball 0 (8 * r) ×ˢ room) := by
    intro p hp
    rcases hp.2 with ⟨hy1, _, _, _, _, _⟩
    have hm := (hkey p.1 (additiveBComplexBounded C p.2) hp.1 hy1).1
    have hy1_an : AnalyticAt ℂ (fun x : (Fin 5 → ℂ) × ComplexSpace a => (clmB x.2).1) p :=
      analyticAt_fst.comp ((clmB.analyticAt p.2).comp analyticAt_snd)
    have hz0_an : AnalyticAt ℂ (fun x : (Fin 5 → ℂ) × ComplexSpace a => x.1 0) p :=
      (projZ0.analyticAt p.1).comp analyticAt_fst
    have hz1_an : AnalyticAt ℂ (fun x : (Fin 5 → ℂ) × ComplexSpace a => x.1 1) p :=
      (projZ1.analyticAt p.1).comp analyticAt_fst
    have htr : AnalyticAt ℂ (fun x : (Fin 5 → ℂ) × ComplexSpace a =>
        ((1 : ℂ), (clmB x.2).1 * x.1 0 ^ d,
          1 - (clmB x.2).1 * x.1 0 ^ (d - 1) * x.1 1)) p :=
      analyticAt_const.prod
        ((hy1_an.mul (hz0_an.pow d)).prod
          (analyticAt_const.sub ((hy1_an.mul (hz0_an.pow (d - 1))).mul hz1_an)))
    exact (inverseAction_spec.1 _ hm).comp
      (f := fun x : (Fin 5 → ℂ) × ComplexSpace a =>
        ((1 : ℂ), (clmB x.2).1 * x.1 0 ^ d,
          1 - (clmB x.2).1 * x.1 0 ^ (d - 1) * x.1 1)) htr
  have hU_bd_all : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room,
      ‖residualOuterUnit S ζ (additiveBComplexBounded C w) - 1‖ < 1 / 8 ∧
      residualOuterUnit S ζ (additiveBComplexBounded C w) ∈ Complex.slitPlane := by
    intro ζ hζ w hw
    rcases hw with ⟨hy1, _, _, _, _, _⟩
    obtain ⟨_, hUb, hs1, _⟩ := hkey ζ (additiveBComplexBounded C w) hζ hy1
    have hlt : ‖residualOuterUnit S ζ (additiveBComplexBounded C w) - 1‖ < 1 / 8 := by linarith
    exact ⟨hlt, b_mem_slit hlt.le (by norm_num)⟩
  have hX_an : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a × ℂ =>
      residualOuterFormalArguments S p.1 (additiveBComplexBounded C p.2.1) p.2.2)
      (Metric.ball 0 (8 * r) ×ˢ room ×ˢ Metric.ball (S.stateCenter : ℂ) (4 * P.ordinaryRadius)) := by
    intro p hp
    refine AnalyticAt.pi fun k => ?_
    let p_w_clm : ((Fin 5 → ℂ) × ComplexSpace a × ℂ) →L[ℂ] ComplexSpace a :=
      (ContinuousLinearMap.fst ℂ (ComplexSpace a) ℂ).comp
        (ContinuousLinearMap.snd ℂ (Fin 5 → ℂ) _)
    let p_v_clm : ((Fin 5 → ℂ) × ComplexSpace a × ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.snd ℂ (ComplexSpace a) ℂ).comp
        (ContinuousLinearMap.snd ℂ (Fin 5 → ℂ) _)
    let φ_zw : ((Fin 5 → ℂ) × ComplexSpace a × ℂ) →L[ℂ] ((Fin 5 → ℂ) × ComplexSpace a) :=
      (ContinuousLinearMap.fst ℂ (Fin 5 → ℂ) _).prod p_w_clm
    have hUp_an : AnalyticAt ℂ (fun x : (Fin 5 → ℂ) × ComplexSpace a × ℂ =>
        residualOuterUnit S x.1 (additiveBComplexBounded C x.2.1)) p :=
      (hU_an (p.1, p.2.1) ⟨hp.1, hp.2.1⟩).comp
        (f := fun x : (Fin 5 → ℂ) × ComplexSpace a × ℂ => (x.1, x.2.1))
        (φ_zw.analyticAt p)
    have hUp_slit : residualOuterUnit S p.1 (additiveBComplexBounded C p.2.1) ∈ Complex.slitPlane :=
      (hU_bd_all p.1 hp.1 p.2.1 hp.2.1).2
    have hUp_ne : residualOuterUnit S p.1 (additiveBComplexBounded C p.2.1) ≠ 0 := by
      intro h0
      rw [Complex.mem_slitPlane_iff, h0] at hUp_slit
      simp at hUp_slit
    have hz0_an : AnalyticAt ℂ (fun x : (Fin 5 → ℂ) × ComplexSpace a × ℂ => x.1 0) p :=
      ((projZ0.comp (ContinuousLinearMap.fst ℂ (Fin 5 → ℂ) _)).analyticAt p)
    let clmB_p : ((Fin 5 → ℂ) × ComplexSpace a × ℂ) →L[ℂ] AdditiveBBoundedPoint S :=
      clmB.comp p_w_clm
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [residualOuterFormalArguments, Fin.append_left]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
        let projChi : ComplexSpace S.slow.count →L[ℂ] ℂ := ContinuousLinearMap.proj j
        let chi_clm : ((Fin 5 → ℂ) × ComplexSpace a × ℂ) →L[ℂ] ℂ :=
          projChi.comp ((ContinuousLinearMap.fst ℂ _ _).comp
            ((ContinuousLinearMap.snd ℂ _ _).comp clmB_p))
        have hchi_an : AnalyticAt ℂ (fun x : (Fin 5 → ℂ) × ComplexSpace a × ℂ =>
            (clmB x.2.1).2.1 j) p := chi_clm.analyticAt p
        have hcpow_an : AnalyticAt ℂ (fun x : (Fin 5 → ℂ) × ComplexSpace a × ℂ =>
            residualOuterUnit S x.1 (additiveBComplexBounded C x.2.1) ^
              ((S.slow.exponent j : ℚ) : ℂ)) p :=
          hUp_an.cpow analyticAt_const hUp_slit
        by_cases hj_neg : S.slow.exponent j < 0
        · simp only [hj_neg, ↓reduceIte]
          exact (hchi_an.mul hcpow_an).mul (hz0_an.pow _)
        · simp only [hj_neg, ↓reduceIte, mul_one]
          exact hchi_an.mul hcpow_an
      · simp only [Fin.append_right]
        let δ_clm : ((Fin 5 → ℂ) × ComplexSpace a × ℂ) →L[ℂ] ℂ :=
          (ContinuousLinearMap.fst ℂ ℂ _).comp clmB_p
        exact ((δ_clm.analyticAt p).mul (hz0_an.pow d)).div hUp_an hUp_ne
    · simp only [residualOuterFormalArguments, Fin.append_right]
      refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
        exact p_v_clm.analyticAt p
      · simp only [Fin.append_right]
        let projEta : ComplexSpace S.ordinaryDimension →L[ℂ] ℂ := ContinuousLinearMap.proj j
        let eta_clm : ((Fin 5 → ℂ) × ComplexSpace a × ℂ) →L[ℂ] ℂ :=
          projEta.comp ((ContinuousLinearMap.snd ℂ _ _).comp
            ((ContinuousLinearMap.snd ℂ _ _).comp
              ((ContinuousLinearMap.snd ℂ _ _).comp
                ((ContinuousLinearMap.snd ℂ _ _).comp
                  ((ContinuousLinearMap.snd ℂ _ _).comp clmB_p)))))
        exact eta_clm.analyticAt p
  refine ⟨hU_an, hX_an, fun ζ hζ w hw => ?_⟩
  obtain ⟨hU_lt, hU_slit⟩ := hU_bd_all ζ hζ w hw
  refine ⟨hU_lt, hU_slit, fun v hv => ?_⟩
  rcases hw with ⟨hy1, hy2, _, _, _, hy_eta⟩
  obtain ⟨_, hUb, hs1, hs2⟩ := hkey ζ (additiveBComplexBounded C w) hζ hy1
  set y := additiveBComplexBounded C w
  set U := residualOuterUnit S ζ y
  have hζn : ‖ζ‖ < 8 * r := by simpa only [mem_ball_zero_iff] using hζ
  have hζ0 : ‖ζ 0‖ ≤ 8 * r := (norm_le_pi_norm ζ 0).trans hζn.le
  set x_u : ℝ := 18 * (‖y.1‖ * (8 * r) ^ d)
  have hxu0 : 0 ≤ x_u := by positivity
  have hxu_small : x_u < 1 / 8 := by linarith
  have hUn_bds : 1 - x_u ≤ ‖U‖ ∧ ‖U‖ ≤ 1 + x_u := by
    have h1 : |‖U‖ - ‖(1 : ℂ)‖| ≤ ‖U - 1‖ := abs_norm_sub_norm_le U 1
    rw [norm_one] at h1
    have h2 := abs_le.1 (h1.trans hUb)
    exact ⟨by linarith, by linarith⟩
  have hexp2 : Real.exp (2 * x_u * E) ≤ 2 := by
    apply b_exp_le_two
    have : 2 * x_u * (E : ℝ) = 36 * (‖y.1‖ * (8 * r) ^ d * E) := by dsimp [x_u]; ring
    linarith
  refine ⟨?_, ?_⟩
  · rw [pi_norm_lt_iff hPpos]
    intro i
    simp only [residualOuterFormalArguments, Fin.append_left]
    refine Fin.addCases (fun j => ?_) (fun _ => ?_) i
    · simp only [Fin.append_left]
      have hy2j : ‖y.2.1 j‖ < 7 / 4 * (c' * P.profileRadius) := by
        have h1 := (norm_le_pi_norm y.2.1 j).trans_lt hy2
        have h2 : c' * m ≤ c' * P.profileRadius := mul_le_mul_of_nonneg_left hmP hc'.le
        linarith
      have hUpow : ‖U ^ ((S.slow.exponent j : ℚ) : ℂ)‖ ≤ 2 :=
        (b_norm_cpow_le hxu0 (by linarith) hUn_bds.1 hUn_bds.2 (hEQR j)).trans hexp2
      by_cases hj_neg : S.slow.exponent j < 0
      · simp only [hj_neg, ↓reduceIte, norm_mul, norm_pow]
        have hn_le : residualNegativePower S j ≤ d * E :=
          b_neg_power_le (S.slow.exponent j) d E (additiveBDenominator_dvd_slow S j) (hEQ j)
        have hzpow : ‖ζ 0‖ ^ residualNegativePower S j ≤ (8 * r) ^ (d * (1 + E)) := by
          calc ‖ζ 0‖ ^ residualNegativePower S j
              ≤ (8 * r) ^ residualNegativePower S j := pow_le_pow_left₀ (norm_nonneg _) hζ0 _
            _ ≤ (8 * r) ^ (d * (1 + E)) := pow_le_pow_right₀ (by linarith)
                (hn_le.trans (Nat.mul_le_mul_left d (by omega)))
        calc ‖y.2.1 j‖ * ‖U ^ ((S.slow.exponent j : ℚ) : ℂ)‖ * ‖ζ 0‖ ^ residualNegativePower S j
            ≤ (7 / 4 * (c' * P.profileRadius)) * 2 * (8 * r) ^ (d * (1 + E)) :=
              mul_le_mul (mul_le_mul hy2j.le hUpow (norm_nonneg _) (by positivity)) hzpow
                (pow_nonneg (norm_nonneg _) _) (by positivity)
          _ = 7 / 2 * (c' * (8 * r) ^ (d * (1 + E))) * P.profileRadius := by ring
          _ ≤ 7 / 2 * (1 / 2000) * P.profileRadius :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcore (by norm_num)) hPpos.le
          _ < P.profileRadius := by linarith
      · simp only [hj_neg, ↓reduceIte, mul_one, norm_mul]
        calc ‖y.2.1 j‖ * ‖U ^ ((S.slow.exponent j : ℚ) : ℂ)‖
            ≤ (7 / 4 * (c' * P.profileRadius)) * 2 :=
              mul_le_mul hy2j.le hUpow (norm_nonneg _) (by positivity)
          _ ≤ (7 / 4 * ((1 / 2000) * P.profileRadius)) * 2 := by
              have : c' * P.profileRadius ≤ (1 / 2000) * P.profileRadius :=
                mul_le_mul_of_nonneg_right hc1 hPpos.le
              linarith
          _ < P.profileRadius := by linarith
    · simp only [Fin.append_right, norm_div, norm_mul, norm_pow]
      have hU_lo : 7 / 8 ≤ ‖U‖ := by linarith [hUn_bds.1]
      have hy1P : ‖y.1‖ < 7 / 4 * (c' * P.profileRadius) := by
        have h2 : c' * m ≤ c' * P.profileRadius := mul_le_mul_of_nonneg_left hmP hc'.le
        linarith
      have hnum : ‖y.1‖ * ‖ζ 0‖ ^ d ≤ 7 / 8000 * P.profileRadius := by
        calc ‖y.1‖ * ‖ζ 0‖ ^ d
            ≤ (7 / 4 * (c' * P.profileRadius)) * (8 * r) ^ d :=
              mul_le_mul hy1P.le (pow_le_pow_left₀ (norm_nonneg _) hζ0 d)
                (pow_nonneg (norm_nonneg _) d) (by positivity)
          _ = 7 / 4 * (c' * (8 * r) ^ d) * P.profileRadius := by ring
          _ ≤ 7 / 4 * (1 / 2000) * P.profileRadius :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKd (by norm_num)) hPpos.le
          _ = 7 / 8000 * P.profileRadius := by ring
      rw [div_lt_iff₀ (by linarith)]
      change ‖y.1‖ * ‖ζ 0‖ ^ d < P.profileRadius * ‖U‖
      nlinarith [P.profileRadius_positive, hU_lo, hnum]
  · rw [pi_norm_lt_iff (by positivity)]
    intro i
    simp only [residualOuterFormalArguments, additiveBSlowCenter, Pi.sub_apply, Fin.append_right]
    refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      simpa [Metric.mem_ball, dist_eq_norm] using hv
    · simp only [Fin.append_right]
      have hj_lt : ‖y.2.2.2.2.2 j - (complexify S.parameterCenter) j‖ <
          7 / 4 * (c' * P.ordinaryRadius) :=
        (norm_le_pi_norm (y.2.2.2.2.2 - complexify S.parameterCenter) j).trans_lt hy_eta
      have : c' * P.ordinaryRadius ≤ (1 / 2000) * P.ordinaryRadius :=
        mul_le_mul_of_nonneg_right hc1 hOrdPos.le
      linarith

/-- Left monomial numerator over `additiveBDenominator S` for `endpointPolynomial`. -/
private def leftMonomialNumB (S : AdditiveBSpec) (m : Fin S.left.count → ℕ) : ℤ :=
  ∑ i, ratDenomNum (S.leftPower i) (additiveBDenominator S) * (m i : ℤ)

private lemma leftMonomialNumB_div_eq (S : AdditiveBSpec) (m : Fin S.left.count → ℕ) :
    ((leftMonomialNumB S m : ℤ) : ℂ) / (additiveBDenominator S : ℂ) =
      ((∑ i, S.leftPower i * (m i : ℚ) : ℚ) : ℂ) := by
  have hd : 0 < additiveBDenominator S := additiveBDenominator_pos S
  unfold leftMonomialNumB
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_div_right_comm, ratDenomNum_div_eq hd (additiveBDenominator_dvd_left S i)]

/-- Discharges `hEndpoint` of `isAtomic_coeff_of_words`: every coefficient of `endpointPolynomial`
at the pure-left initial state `u_dummy R q Q y 0 0` is atomic. -/
theorem isAtomic_endpointPolynomial_coeff
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (n : ℕ)
    (u_dummy : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ) (T₁ : ℝ)
    (hflow : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
        (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper → T₁ < ‖Q‖ →
      ∀ w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
        IsDummyTruncatedFlow T n upper R q Q (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w)))
    (α : weightedIndices n) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      (endpointPolynomial T n upper R q Q (additiveBComplexBounded C w)
        (u_dummy R q Q (additiveBComplexBounded C w) 0 0)).coeff α.1) := by
  intro d r θ₀ s₀ α₀ room
  have hd : 0 < d := additiveBDenominator_pos S
  have hd_ne : d ≠ 0 := hd.ne'
  have hr : additiveAChargeRadius d ≤ r := le_of_eq rfl
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (additiveBChargeRadius_ge_sixteen d)
  have hθ1 : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  have hθ0 : 0 ≤ θ₀ := by linarith
  have hs0_nn : 0 ≤ s₀ := by
    have hsl := slope_le_additiveBChargeSlope0 Pc
    dsimp [s₀]
    linarith only [Pc.margin_positive, Pc.slope_large, hsl]
  have hroom : IsOpen room := additiveBChargeRoom_isOpen C _ _ _
  obtain ⟨I_H0, hI_mem, hI_mem0, hI_link⟩ :=
    exists_pureLeftFactor_ordinary P hc' hcc Pc C upper n u_dummy T₁ hflow
  obtain ⟨T_H0, hH0_act⟩ :=
    exists_u_dummy_zero_zero_state_le P hc' hcc Pc C upper n u_dummy T₁ hflow
  obtain ⟨hU_an, _, hU_bds⟩ := residualOuterArguments_analytic P hc' hcc C
  obtain ⟨ho_form, _, hp_form, _, _, hstate64, _⟩ := commonRadii_bounds P
  have hlead_at : IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      (if h : 0 < n then (MvPolynomial.X ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ : MvPolynomial (Fin n) ℂ)
        else MvPolynomial.C (u_dummy R q Q (additiveBComplexBounded C w) 0 0)).coeff α.1) := by
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte]
      exact isAtomic_const d r θ₀ s₀ α₀ room upper _
    · simp only [hn, ↓reduceDIte]
      by_cases hα0 : α.1 = 0
      · rw [hα0]
        simpa [MvPolynomial.coeff_C] using isAtomic_ofInner hr_pos I_H0 hI_link
      · have hzero : ∀ R q Q w,
            (MvPolynomial.C (u_dummy R q Q (additiveBComplexBounded C w) 0 0) :
              MvPolynomial (Fin n) ℂ).coeff α.1 = 0 := by
          intro R q Q w
          rw [MvPolynomial.coeff_C]
          have : (0 : Fin n →₀ ℕ) ≠ α.1 := Ne.symm hα0
          simp [this]
        simpa [hzero] using isAtomic_zero d r θ₀ s₀ α₀ room upper
  have hstc_at : ∀ j ∈ Finset.range (n + 1), ∀ l : ℕ,
      IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
        stateTaylorCoeff
          (outerChargeCoeff T n upper R q Q (additiveBComplexBounded C w))
          (u_dummy R q Q (additiveBComplexBounded C w) 0 0) j l) := by
    intro j hj l
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    let M_set := (dummyLeftIndices S n).filter (fun m => (∑ i, S.left.weight i * m i) = j)
    have hm_at : ∀ m ∈ M_set, IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
        let y := additiveBComplexBounded C w
        let W := inverseAction (q, y.1, Q)
        (iteratedDeriv l (fun v => T.leftTail true m upper ‖q‖ (16 * R)
            (passagePointB S q Q W y v) (outerRightProfilesB S Q W y.2.2.2.1))
          (u_dummy R q Q y 0 0) / (l.factorial : ℂ)) *
          fastMonomial (outerLeftProfilesB S q W y.2.2.1 1) m) := by
      intro m _
      obtain ⟨O_m, hOm_c, hOm_r, hOm_link⟩ :=
        exists_residualOuterSlot P hc' hcc Pc C upper true m
      let g_m : ℝ → ℂ → ℂ → ComplexSpace a → ℂ → ℂ := fun R q Q w v =>
        let y := additiveBComplexBounded C w
        let W := inverseAction (q, y.1, Q)
        T.leftTail true m upper ‖q‖ (16 * R)
          (passagePointB S q Q W y v) (outerRightProfilesB S Q W y.2.2.2.1)
      have hg_m_an : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper →
          passageCut S Pc < ‖Q‖ → ∀ w ∈ room, ∀ R : ℝ,
            ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
            AnalyticOnNhd ℂ (g_m R q Q w) (Metric.ball (O_m.center 0) O_m.radius) := by
        intro q Q hqQ hcut w hw R hR1 hR2 hqR v hv
        rw [hOm_c, hOm_r] at hv
        let y := additiveBComplexBounded C w
        set W := inverseAction (q, y.1, Q)
        have hy_full := chargeRoom_to_boundedBox_full P C hw
        obtain ⟨_, hw1, _, hpath⟩ :=
          passagePath_mem_passagePrincipalPolygon P hc' hcc Pc upper hqQ hcut hy_full hR1
        have hW_mem : W ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) := by
          have h1 := (hpath 1 ⟨zero_le_one, le_rfl⟩).1
          rwa [hw1] at h1
        have hqR4 : ‖q‖ < 4 * R := by linarith [norm_nonneg q]
        have hR8 : R ≤ 8 * ‖Q‖ := by linarith
        have hv_st : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius := by
          have hv' : ‖v - (S.stateCenter : ℂ)‖ < residualStateRadius A := by
            simpa [Metric.mem_ball, dist_eq_norm] using hv
          have hord_st : 8 * A.formal.ordinaryRadius < T.stateRadius :=
            (lt_min_iff.mp A.formal.ordinaryRoom).2
          unfold residualStateRadius at hv'
          linarith [A.formal.ordinaryRadius_positive]
        obtain ⟨hq_th, _, hdom_v⟩ :=
          passagePointB_mem_parameterDomain P hc' hcc Pc upper hqQ hqR4 hR8 hy_full hW_mem.1 hv_st
        have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
        have hq3 : 3 < ‖q‖ := (lt_of_le_of_lt hθ3 hqQ.1).trans_le (Complex.re_le_norm q)
        obtain ⟨hδ_64, _, _, _, _, he_fast, hd_fast, hd_out, _, _⟩ :=
          boundedPoint_radii_bounds P hc' hcc hw
        have hα0_pos : 0 < α₀ := lt_min (half_pos Pc.angle_positive) (by norm_num)
        have hα0_le : α₀ ≤ 1 / 8 := (min_le_right _ _).trans (by norm_num)
        have hy1_64 : ‖y.1‖ < 1 / 64 := hδ_64.trans (by norm_num)
        have hinv_mem : (q, y.1, Q) ∈ inverseActionRoom :=
          clockRoom_mem_inverseActionRoom hθ1 hs0_nn hα0_pos hα0_le hqQ hy1_64
        have hW_near : ‖W - Q‖ ≤ ‖Q‖ / 64 := by
          have hsp := (inverseAction_spec.2 _ hinv_mem).2.1
          have hc4096 : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeCoreFraction_le_inv4096 _)
          rcases hw with ⟨hy1_lt, _, _, _, _, _⟩
          have hm_t : min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ 1 / 8 :=
            ((min_le_left _ _).trans (min_le_right _ _)).trans T.geometry.tilt_small.le
          have hy1_sm : 16 * ‖y.1‖ ≤ 1 / 64 := by
            have h1 : ‖y.1‖ ≤ 7 / 4 * (c' * (1 / 8)) :=
              hy1_lt.le.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hm_t hc'.le) (by norm_num))
            have h2 : c' * (1 / 8) ≤ (1 / 4096) * (1 / 8) :=
              mul_le_mul_of_nonneg_right hc4096 (by norm_num)
            linarith only [h1, h2]
          exact hsp.trans (mul_le_mul_of_nonneg_right hy1_sm (norm_nonneg Q) |>.trans_eq (by ring))
        have hH_fast : ‖outerRightProfilesB S Q W y.2.2.2.1‖ < T.fastRadius :=
          (dummyFastProfiles_bounds_pub T n hq3 hqQ.2.1 hW_near he_fast hd_fast hd_out).1
        have h4qR : 4 * ‖q‖ < 16 * R := by linarith
        have hpt_an : AnalyticAt ℂ
            (fun z : ℂ => (passagePointB S q Q W y z, outerRightProfilesB S Q W y.2.2.2.1)) v := by
          unfold passagePointB
          exact (analyticAt_const.prod analyticAt_id).prod analyticAt_const
        exact (T.left_tail_analytic true m upper ‖q‖ (16 * R) hq_th h4qR _ ⟨hdom_v, hH_fast⟩).comp
          (f := fun z : ℂ => (passagePointB S q Q W y z, outerRightProfilesB S Q W y.2.2.2.1))
          hpt_an
      obtain ⟨O_der, hOd_c, hOd_r, hOd_link⟩ :=
        O_m.exists_slotDeriv hd rfl hθ1 hroom l g_m (passageCut S Pc) hg_m_an hOm_link
      have hrad_half : P.ordinaryRadius / 8 ≤ O_der.radius / 2 := by
        rw [hOd_r, hOm_r]
        unfold residualStateRadius
        linarith [P.ordinaryRadius_positive]
      have hder_at : IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
          chargePrefactor d (0, 0, 0, 0) q Q *
            iteratedDeriv l (g_m R q Q w)
              (u_dummy R q Q (additiveBComplexBounded C w) 0 0)) :=
        isAtomic_ofOneSlot hd hr_pos hθ0 (0, 0, 0, 0) O_der I_H0
          (fun R q Q w v => iteratedDeriv l (g_m R q Q w) v)
          (fun R q Q w => u_dummy R q Q (additiveBComplexBounded C w) 0 0)
          (fun R q z w hv hw => by
            rw [hOd_c, hOm_c]
            exact (hI_mem R q z w hv hw).trans hrad_half)
          (fun z w hz hw => by
            rw [hOd_c, hOm_c]
            exact (hI_mem0 z w (lt_of_lt_of_le hz (min_le_right _ _)) hw).trans hrad_half)
          hOd_link hI_link
      let κ_m : ℚ := ∑ i, S.leftPower i * (m i : ℚ)
      let f_sc : (Fin 5 → ℂ) → ComplexSpace a → ℂ := fun ζ w =>
        ((l.factorial : ℂ)⁻¹) *
          fastMonomial (additiveBComplexBounded C w).2.2.1 m *
          residualOuterUnit S ζ (additiveBComplexBounded C w) ^ ((κ_m : ℚ) : ℂ)
      have hf_sc_an : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => f_sc p.1 p.2)
          (Metric.ball 0 (8 * r) ×ˢ room) := by
        intro p hp
        let hL_clm : ComplexSpace a →L[ℂ] ComplexSpace S.left.count :=
          (ContinuousLinearMap.fst ℂ (ComplexSpace S.left.count) _).comp
            ((ContinuousLinearMap.snd ℂ _ _).comp
              ((ContinuousLinearMap.snd ℂ _ _).comp (additiveBComplexBoundedCLM C)))
        have hfm : AnalyticAt ℂ
            (fun x : (Fin 5 → ℂ) × ComplexSpace a =>
              fastMonomial (additiveBComplexBounded C x.2).2.2.1 m) p :=
          (fastMonomial_analyticOnNhd m Set.univ _ (mem_univ _)).comp
            (f := fun x : (Fin 5 → ℂ) × ComplexSpace a => hL_clm x.2)
            ((hL_clm.analyticAt p.2).comp analyticAt_snd)
        have hcp : AnalyticAt ℂ
            (fun x : (Fin 5 → ℂ) × ComplexSpace a =>
              residualOuterUnit S x.1 (additiveBComplexBounded C x.2) ^ ((κ_m : ℚ) : ℂ)) p :=
          (hU_an p hp).cpow analyticAt_const (hU_bds p.1 hp.1 p.2 hp.2).2.1
        exact (analyticAt_const.mul hfm).mul hcp
      have hf_sc_bd : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room,
          ‖f_sc ζ w‖ ≤ P.profileRadius ^ (∑ i, m i) * Real.exp (2 * |((κ_m : ℚ) : ℝ)|) := by
        intro ζ hζ w hw
        have hUl := (hU_bds ζ hζ w hw).1
        have hUn_bds : 1 - (1 / 8 : ℝ) ≤ ‖residualOuterUnit S ζ (additiveBComplexBounded C w)‖ ∧
            ‖residualOuterUnit S ζ (additiveBComplexBounded C w)‖ ≤ 1 + (1 / 8 : ℝ) := by
          have h1 : |‖residualOuterUnit S ζ (additiveBComplexBounded C w)‖ - ‖(1 : ℂ)‖| ≤
              ‖residualOuterUnit S ζ (additiveBComplexBounded C w) - 1‖ :=
            abs_norm_sub_norm_le _ (1 : ℂ)
          rw [norm_one] at h1
          have h2 := abs_le.1 (h1.trans hUl.le)
          exact ⟨by linarith, by linarith⟩
        have hcp_le : ‖residualOuterUnit S ζ (additiveBComplexBounded C w) ^ ((κ_m : ℚ) : ℂ)‖ ≤
            Real.exp (2 * |((κ_m : ℚ) : ℝ)|) := by
          have := b_norm_cpow_le (x := 1 / 8) (E := |((κ_m : ℚ) : ℝ)|) (e := ((κ_m : ℚ) : ℝ))
            (by norm_num) (by norm_num) hUn_bds.1 hUn_bds.2 le_rfl
          refine this.trans (Real.exp_le_exp.mpr ?_)
          nlinarith [abs_nonneg ((κ_m : ℚ) : ℝ)]
        rcases hw with ⟨_, _, hy_e, _, _, _⟩
        have hm_p : min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
            (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ P.profileRadius :=
          ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
        have hc4096 : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeCoreFraction_le_inv4096 _)
        have hy_e_prof : ‖(additiveBComplexBounded C w).2.2.1‖ ≤ P.profileRadius := by
          have h1 : ‖(additiveBComplexBounded C w).2.2.1‖ ≤ 7 / 4 * (c' * P.profileRadius) :=
            hy_e.le.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hm_p hc'.le) (by norm_num))
          have h2 : c' * P.profileRadius ≤ (1 / 4096) * P.profileRadius :=
            mul_le_mul_of_nonneg_right hc4096 P.profileRadius_positive.le
          linarith [P.profileRadius_positive]
        have hfac_le : ‖((l.factorial : ℂ)⁻¹)‖ ≤ 1 := by
          rw [norm_inv, Complex.norm_natCast]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
        dsimp only [f_sc]
        rw [norm_mul, norm_mul]
        calc ‖((l.factorial : ℂ)⁻¹)‖ *
              ‖fastMonomial (additiveBComplexBounded C w).2.2.1 m‖ *
              ‖residualOuterUnit S ζ (additiveBComplexBounded C w) ^ ((κ_m : ℚ) : ℂ)‖
            ≤ 1 * P.profileRadius ^ (∑ i, m i) * Real.exp (2 * |((κ_m : ℚ) : ℝ)|) :=
              mul_le_mul
                (mul_le_mul hfac_le
                  (fastMonomial_norm_le P.profileRadius_positive.le hy_e_prof m)
                  (norm_nonneg _) zero_le_one)
                hcp_le (norm_nonneg _) (mul_nonneg zero_le_one (pow_nonneg P.profileRadius_positive.le _))
          _ = P.profileRadius ^ (∑ i, m i) * Real.exp (2 * |((κ_m : ℚ) : ℝ)|) := by ring
      have hsc_at := isAtomic_prefactor_analytic_zeta (d := d) (r := r) (θ₀ := θ₀) (s₀ := s₀)
        (α₀ := α₀) hr_pos (room := room) (upper := upper)
        (-leftMonomialNumB S m, leftMonomialNumB S m, 0, 0) hf_sc_an hf_sc_bd
      refine isAtomic_congr (isAtomic_mul hd hr hθ1 hder_at hsc_at) 1 ?_
      intro q Q hqQ _ w hw R _ _ _
      obtain ⟨hq_ne, hQ_ne, _⟩ := wideClockRoom_clocks_ne_zero hθ1 hqQ
      have hq_re : 0 < q.re := lt_of_lt_of_le (by linarith) hqQ.1.le
      have hQ1 : 1 ≤ ‖Q‖ := by
        have := hq_re.le.trans (Complex.re_le_norm q)
        linarith [hqQ.2.1, hqQ.1]
      have hQ_re : 0 < Q.re := by
        have hsl := hqQ.2.2.1
        rw [Complex.sub_re] at hsl
        have hnn := mul_nonneg hs0_nn (Real.log_nonneg hQ1)
        linarith
      let y := additiveBComplexBounded C w
      obtain ⟨hδ_64, _, _, _, _, _, _, _, _, _⟩ := boundedPoint_radii_bounds P hc' hcc hw
      rcases hw with ⟨hy1_lt, _, _, _, _, _⟩
      have hm_t : min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ 1 / 8 :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans T.geometry.tilt_small.le
      have hc4096 : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeCoreFraction_le_inv4096 _)
      have hy1_2304 : ‖y.1‖ ≤ 1 / 2304 := by
        have h1 : ‖y.1‖ ≤ 7 / 4 * (c' * (1 / 8)) :=
          hy1_lt.le.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hm_t hc'.le) (by norm_num))
        have h2 : c' * (1 / 8) ≤ (1 / 4096) * (1 / 8) :=
          mul_le_mul_of_nonneg_right hc4096 (by norm_num)
        linarith only [h1, h2]
      have hα0_pos : 0 < α₀ := lt_min (half_pos Pc.angle_positive) (by norm_num)
      have hα0_le : α₀ ≤ 1 / 8 := (min_le_right _ _).trans (by norm_num)
      have hy1_64 : ‖y.1‖ < 1 / 64 := hδ_64.trans (by norm_num)
      have hinv_mem : (q, y.1, Q) ∈ inverseActionRoom :=
        clockRoom_mem_inverseActionRoom hθ1 hs0_nn hα0_pos hα0_le hqQ hy1_64
      obtain ⟨hU1, hUeq⟩ := oea_unit_bound hd_ne hq_ne hQ_re hq_re hqQ.2.1 hy1_2304
      set U' := residualOuterUnit S (chargeArguments d q Q) y
      have hU64 : ‖U' - 1‖ ≤ 1 / 64 := by
        have : ‖U' - 1‖ ≤ 36 * ‖y.1‖ := hU1
        linarith
      have hU_ne : U' ≠ 0 := by
        intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hU64; norm_num at hU64
      have hlogs := oea_log_facts hq_ne hQ_re hq_re hinv_mem.2.2 hU64
      have hWQ : inverseAction (q, y.1, Q) = Q * U' :=
        oea_W_eq hq_ne hQ_ne hinv_mem (by linarith) hlogs.2 hUeq
      have hlogW : Complex.log (inverseAction (q, y.1, Q)) = Complex.log Q + Complex.log U' := by
        rw [hWQ]; exact hlogs.1
      have hfm_eq : fastMonomial (outerLeftProfilesB S q (inverseAction (q, y.1, Q)) y.2.2.1 1) m =
          chargePrefactor d (-leftMonomialNumB S m, leftMonomialNumB S m, 0, 0) q Q *
            (fastMonomial y.2.2.1 m * U' ^ ((κ_m : ℚ) : ℂ)) := by
        unfold outerLeftProfilesB fastMonomial
        have hterm : ∀ i : Fin S.left.count,
            (y.2.2.1 i * Complex.exp (((S.leftPower i : ℚ) : ℂ) *
                (Complex.log (inverseAction (q, y.1, Q)) - Complex.log q)) *
              (1 : ℂ) ^ S.left.weight i) ^ m i =
            y.2.2.1 i ^ m i *
              Complex.exp ((((S.leftPower i * (m i : ℚ) : ℚ) : ℂ) *
                (Complex.log Q + Complex.log U' - Complex.log q))) := by
          intro i
          rw [one_pow, mul_one, mul_pow, ← Complex.exp_nat_mul, hlogW]
          congr 2; push_cast; ring
        simp_rw [hterm]
        rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
        have hsum_eq : (∑ x : Fin S.left.count,
            (((S.leftPower x * (m x : ℚ) : ℚ) : ℂ) *
              (Complex.log Q + Complex.log U' - Complex.log q))) =
            (-((κ_m : ℚ) : ℂ) * Complex.log q) + (((κ_m : ℚ) : ℂ) * Complex.log Q) +
              (((κ_m : ℚ) : ℂ) * Complex.log U') := by
          dsimp [κ_m]; push_cast; rw [← Finset.sum_mul]; ring
        rw [hsum_eq, Complex.exp_add, Complex.exp_add]
        have hcq : Complex.exp (-((κ_m : ℚ) : ℂ) * Complex.log q) =
            chargePower d (-leftMonomialNumB S m) q := by
          unfold chargePower
          rw [Complex.cpow_def_of_ne_zero hq_ne, Int.cast_neg, neg_div, leftMonomialNumB_div_eq,
            mul_comm]
        have hcQ : Complex.exp (((κ_m : ℚ) : ℂ) * Complex.log Q) =
            chargePower d (leftMonomialNumB S m) Q := by
          unfold chargePower
          rw [Complex.cpow_def_of_ne_zero hQ_ne, leftMonomialNumB_div_eq, mul_comm]
        have hcU : Complex.exp (((κ_m : ℚ) : ℂ) * Complex.log U') = U' ^ ((κ_m : ℚ) : ℂ) := by
          rw [Complex.cpow_def_of_ne_zero hU_ne, mul_comm]
        rw [hcq, hcQ, hcU]
        unfold chargePrefactor
        simp only [pow_zero, mul_one]
        ring
      rw [chargePrefactor_zero_eq_one, one_mul]
      dsimp only [g_m, f_sc, y]
      rw [hfm_eq, div_eq_mul_inv]
      ring
    refine isAtomic_congr (isAtomic_finset_sum M_set _ hm_at) (max T_H0 (passageCut S Pc)) ?_
    intro q Q hqQ hT w hw R hR1 hR2 hqR
    have hTH0 : T_H0 < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT
    have hcut : passageCut S Pc < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT
    let y := additiveBComplexBounded C w
    let H₀ := u_dummy R q Q y 0 0
    set W := inverseAction (q, y.1, Q)
    have hy_full := chargeRoom_to_boundedBox_full P C hw
    obtain ⟨_, hw1, _, hpath⟩ :=
      passagePath_mem_passagePrincipalPolygon P hc' hcc Pc upper hqQ hcut hy_full hR1
    have hW_mem : W ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) := by
      have h1 := (hpath 1 ⟨zero_le_one, le_rfl⟩).1
      rwa [hw1] at h1
    have hqR4 : ‖q‖ < 4 * R := by linarith [norm_nonneg q]
    have hR8 : R ≤ 8 * ‖Q‖ := by linarith
    have h4qR : 4 * ‖q‖ < 16 * R := by linarith
    have hH0_le := hH0_act q Q hqQ hTH0 w hw R hR1 hR2 hqR
    have hH0_st : ‖H₀ - (S.stateCenter : ℂ)‖ < T.stateRadius / 2 := by
      linarith [P.ordinaryRadius_positive, P.ordinary_inside, hstate64]
    obtain ⟨hq_th, _, _⟩ :=
      passagePointB_mem_parameterDomain P hc' hcc Pc upper hqQ hqR4 hR8 hy_full hW_mem.1
        (by linarith [T.stateRadius_positive])
    have hdom_nhd : ∀ᶠ v in nhds H₀,
        passagePointB S q Q W y v ∈ additiveBParameterDomain T.geometry S
          T.profileRadius T.parameterRadius T.stateRadius upper ‖q‖ (16 * R) := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds
        (by simpa [Metric.mem_ball, dist_eq_norm] using hH0_st :
          H₀ ∈ Metric.ball (S.stateCenter : ℂ) (T.stateRadius / 2))) ?_
      intro v hv
      have hv' : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius := by
        have : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hv
        linarith [T.stateRadius_positive]
      exact (passagePointB_mem_parameterDomain P hc' hcc Pc upper hqQ hqR4 hR8 hy_full
        hW_mem.1 hv').2.2
    have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
    have hq3 : 3 < ‖q‖ := (lt_of_le_of_lt hθ3 hqQ.1).trans_le (Complex.re_le_norm q)
    obtain ⟨hδ_64, _, _, _, _, he_fast, hd_fast, hd_out, _, _⟩ :=
      boundedPoint_radii_bounds P hc' hcc hw
    have hα0_pos : 0 < α₀ := lt_min (half_pos Pc.angle_positive) (by norm_num)
    have hα0_le : α₀ ≤ 1 / 8 := (min_le_right _ _).trans (by norm_num)
    have hy1_64 : ‖y.1‖ < 1 / 64 := hδ_64.trans (by norm_num)
    have hinv_mem : (q, y.1, Q) ∈ inverseActionRoom :=
      clockRoom_mem_inverseActionRoom hθ1 hs0_nn hα0_pos hα0_le hqQ hy1_64
    rcases hw with ⟨hy1_lt, _, _, _, _, _⟩
    have hm_t : min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ 1 / 8 :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans T.geometry.tilt_small.le
    have hc4096 : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeCoreFraction_le_inv4096 _)
    have hW_near : ‖W - Q‖ ≤ ‖Q‖ / 64 := by
      have hsp := (inverseAction_spec.2 _ hinv_mem).2.1
      have hy1_sm : 16 * ‖y.1‖ ≤ 1 / 64 := by
        have h1 : ‖y.1‖ ≤ 7 / 4 * (c' * (1 / 8)) :=
          hy1_lt.le.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hm_t hc'.le) (by norm_num))
        have h2 : c' * (1 / 8) ≤ (1 / 4096) * (1 / 8) :=
          mul_le_mul_of_nonneg_right hc4096 (by norm_num)
        linarith only [h1, h2]
      exact hsp.trans (mul_le_mul_of_nonneg_right hy1_sm (norm_nonneg Q) |>.trans_eq (by ring))
    obtain ⟨hH_fast, hEH_fast⟩ :=
      dummyFastProfiles_bounds_pub T n hq3 hqQ.2.1 hW_near he_fast hd_fast hd_out
    exact stateTaylorCoeff_outerChargeCoeff_eq T n upper hq_th h4qR hdom_nhd
      (fun P' hP' => (hEH_fast P' hP').2) hH_fast hj_le l
  have hcomp_at : IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      (compositionSum n
        (stateTaylorCoeff (outerChargeCoeff T n upper R q Q (additiveBComplexBounded C w))
          (u_dummy R q Q (additiveBComplexBounded C w) 0 0)) n).coeff α.1) := by
    have hfn : (fun R q Q w =>
        (compositionSum n
          (stateTaylorCoeff (outerChargeCoeff T n upper R q Q (additiveBComplexBounded C w))
            (u_dummy R q Q (additiveBComplexBounded C w) 0 0)) n).coeff α.1) =
        fun R q Q w =>
          ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - j + 1),
            (((flowSeries n) ^ l).coeff (n - j)).coeff α.1 *
              stateTaylorCoeff (outerChargeCoeff T n upper R q Q (additiveBComplexBounded C w))
                (u_dummy R q Q (additiveBComplexBounded C w) 0 0) j l := by
      ext R q Q w
      unfold compositionSum
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [hfn]
    refine isAtomic_finset_sum (Finset.range (n + 1)) _ fun j hj => ?_
    refine isAtomic_finset_sum (Finset.range (n - j + 1)) _ fun l _ => ?_
    exact isAtomic_const_mul hd hr hθ1 _ (hstc_at j hj l)
  have hep_eq : (fun R q Q w =>
      (endpointPolynomial T n upper R q Q (additiveBComplexBounded C w)
        (u_dummy R q Q (additiveBComplexBounded C w) 0 0)).coeff α.1) =
      fun R q Q w =>
        (if h : 0 < n then (MvPolynomial.X ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ : MvPolynomial (Fin n) ℂ)
          else MvPolynomial.C (u_dummy R q Q (additiveBComplexBounded C w) 0 0)).coeff α.1 +
        (compositionSum n
          (stateTaylorCoeff (outerChargeCoeff T n upper R q Q (additiveBComplexBounded C w))
            (u_dummy R q Q (additiveBComplexBounded C w) 0 0)) n).coeff α.1 := by
    ext R q Q w
    unfold endpointPolynomial
    let p1 : MvPolynomial (Fin n) ℂ :=
      if h : 0 < n then MvPolynomial.X ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩
      else MvPolynomial.C (u_dummy R q Q (additiveBComplexBounded C w) 0 0)
    let p2 : MvPolynomial (Fin n) ℂ :=
      compositionSum n
        (stateTaylorCoeff (outerChargeCoeff T n upper R q Q (additiveBComplexBounded C w))
          (u_dummy R q Q (additiveBComplexBounded C w) 0 0)) n
    have hpair : p1 + p2 = ∑ b : Bool, (if b then p2 else p1) := by
      simp [add_comm]
    change (p1 + p2).coeff α.1 = p1.coeff α.1 + p2.coeff α.1
    rw [hpair, MvPolynomial.coeff_sum]
    simp [add_comm]
  rw [hep_eq]
  exact isAtomic_add hlead_at hcomp_at

/-! ### 3. Outer segment `[R, W]` geometry and general subword truncation derivative -/

/-- Independent slow-argument vector decoding via `additiveBSlowPoint` to `passagePointB`. -/
def passageSlowArguments (S : AdditiveBSpec) (Q : ℂ) (y : AdditiveBBoundedPoint S) (v : ℂ) :
    AdditiveBSlowArguments S :=
  Fin.append
    (Fin.append
      (fun j : Fin S.slow.count =>
        if 0 < S.slow.exponent j then
          y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)
        else y.2.1 j)
      (fun _ : Fin 1 => y.1))
    (Fin.append (fun _ : Fin 1 => v) y.2.2.2.2.2)

theorem additiveBSlowPoint_passageSlowArguments (S : AdditiveBSpec) (q Q z : ℂ)
    (y : AdditiveBBoundedPoint S) (v : ℂ) :
    additiveBSlowPoint S q z (passageSlowArguments S Q y v) = passagePointB S q Q z y v := by
  unfold additiveBSlowPoint passageSlowArguments passagePointB
  refine Prod.ext ?_ ?_
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  · simp only [Fin.append_right, Fin.append_left]

private lemma b_padding_le_tilt (G : AdditiveLateralGeometry) (upper : Bool) {K R : ℝ}
    (hK : G.threshold < K) (hR : 4 * K < R) : G.padding ≤ G.tilt - G.obstacle := by
  by_contra hcon
  have hlt : G.tilt - G.obstacle < G.padding := not_le.mp hcon
  have hK1 : 1 < K := lt_trans G.threshold_large hK
  have hK0 : 0 < K := by linarith
  have hmem : K ∈ Icc K R := ⟨le_rfl, by linarith⟩
  have hball := (G.radial_room upper K R K hK hR hmem).2
  have hc0 : 0 < (G.tilt - G.obstacle) * K := by
    have : G.obstacle < G.tilt := lt_trans G.obstacle_small (by linarith [G.tilt_positive])
    exact mul_pos (by linarith) hK0
  set c := (G.tilt - G.obstacle) * K
  set z : ℂ := ⟨K, if upper then -c else c⟩
  have hdist : z ∈ Metric.ball ((K : ℝ) : ℂ) (G.padding * |K|) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hzK : z - ((K : ℝ) : ℂ) = (((if upper then -c else c) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z]
    rw [hzK, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hK0]
    have hcK : c < G.padding * K := mul_lt_mul_of_pos_right hlt hK0
    cases upper <;> simp [abs_neg, abs_of_pos hc0, hcK]
  have hz2 := hball hdist
  have hobs := hz2.2.2.2
  have hre : |z.re| = K := by simp [z, abs_of_pos hK0]
  have hσ : (if upper then z.im else -z.im) = -c := by cases upper <;> simp [z]
  rw [hre, hσ] at hobs
  have heq : -c = G.obstacle * K - G.tilt * K := by dsimp [c]; ring
  rw [heq] at hobs
  linarith

private lemma b_ball_polygon_segment (factor slope obstacle tilt ρ : ℝ) (upper : Bool)
    {K N : ℝ} {z0 : ℂ}
    (hfac : 8 < factor) (hslope : 2 < slope) (hN : 0 < N) (ht0 : 0 < tilt)
    (hzρ : ‖z0‖ + ρ ≤ 10 * N)
    (hmarg : (1 + tilt) * ρ ≤ (if upper then z0.im else -z0.im) + tilt * |z0.re| - obstacle * K) :
    Metric.ball z0 ρ ⊆ additivePolygon factor slope obstacle tilt K (2 * N) upper := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hzW : ‖z‖ ≤ ‖z0‖ + ‖z - z0‖ := by
    calc ‖z‖ = ‖z0 + (z - z0)‖ := by ring_nf
      _ ≤ ‖z0‖ + ‖z - z0‖ := norm_add_le _ _
  have hzN : ‖z‖ < 10 * N := by linarith
  have hre1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have him1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hσ := abs_le.mp (oea_sigma_sub_le upper z z0)
  have hWre : |z0.re| - |z.re| ≤ ‖z - z0‖ := by
    have h := abs_sub_abs_le_abs_sub z0.re z.re
    have h' := Complex.abs_re_le_norm (z - z0)
    rw [Complex.sub_re] at h'
    linarith [abs_sub_comm z0.re z.re]
  have h5 : tilt * |z0.re| - tilt * |z.re| ≤ tilt * ‖z - z0‖ := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hWre ht0.le
  have h6 : (1 + tilt) * ‖z - z0‖ < (1 + tilt) * ρ := mul_lt_mul_of_pos_left hz (by linarith)
  have hzre1 : -|z.re| ≤ z.re := neg_abs_le z.re
  have hzre2 : z.re ≤ |z.re| := le_abs_self z.re
  have hzim1 : -|z.im| ≤ z.im := neg_abs_le z.im
  have hzim2 : z.im ≤ |z.im| := le_abs_self z.im
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · have hD : 0 < factor * (2 * N) - |z.re| := by nlinarith
    have hD2 : 2 * (factor * (2 * N) - |z.re|) < slope * (factor * (2 * N) - |z.re|) := by
      nlinarith
    nlinarith
  · nlinarith

private lemma b_segment_margin {tilt obstacle padding R : ℝ} {q W : ℂ} {upper : Bool} (t : ℝ)
    (ht_icc : t ∈ Icc (0 : ℝ) 1) (ht0 : 0 < tilt) (ht : tilt < 1 / 8)
    (ho0 : 0 ≤ obstacle) (ho : obstacle ≤ tilt / 4) (hp0 : 0 ≤ padding) (hp : padding ≤ tilt - obstacle)
    (hR : 0 ≤ R) (hqR : ‖q‖ ≤ 2 * R)
    (hmargW : (1 + tilt) * (padding / 2 * ‖W‖) ≤
      (if upper then W.im else -W.im) + tilt * W.re - obstacle * ‖q‖) :
    let z := (R : ℂ) + (t : ℂ) * (W - R)
    (1 + tilt) * (padding / 2 * ‖z‖) ≤
      (if upper then z.im else -z.im) + tilt * |z.re| - obstacle * ‖q‖ := by
  intro z
  have hzre : z.re = (1 - t) * R + t * W.re := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.sub_im, sub_zero, Complex.sub_re]
    ring
  have hzim : z.im = t * W.im := by
    simp only [z, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.sub_re, Complex.sub_im]
    ring
  have hσz : (if upper then z.im else -z.im) = t * (if upper then W.im else -W.im) := by
    cases upper <;> simp [hzim]
  have hzre_le : (1 - t) * R + t * W.re ≤ |z.re| := by
    rw [← hzre]; exact le_abs_self _
  have hznorm : ‖z‖ ≤ (1 - t) * R + t * ‖W‖ := by
    have h1 : z = ((1 - t : ℝ) : ℂ) * (R : ℂ) + (t : ℂ) * W := by
      apply Complex.ext
      · simp [hzre]
      · simp [hzim]
    rw [h1]
    have h2 := norm_add_le (((1 - t : ℝ) : ℂ) * (R : ℂ)) ((t : ℂ) * W)
    have ht_norm : ‖((t : ℝ) : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_icc.1]
    have h1t_norm : ‖((1 - t : ℝ) : ℂ)‖ = 1 - t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht_icc.2])]
    have hR_norm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
    rw [norm_mul, norm_mul, ht_norm, h1t_norm, hR_norm] at h2
    exact h2
  have h_coeff : (1 + tilt) * ((tilt - obstacle) / 2) ≤ tilt - 2 * obstacle := by
    have h3t : (3 - tilt) * obstacle ≤ (3 - tilt) * (tilt / 4) :=
      mul_le_mul_of_nonneg_left ho (by linarith only [ht])
    have ht_sq : tilt * tilt ≤ (1 / 8) * tilt :=
      mul_le_mul_of_nonneg_right ht.le ht0.le
    linarith only [h3t, ht_sq, ht0, ho0]
  have hmargR : (1 + tilt) * (padding / 2 * R) ≤ tilt * R - obstacle * ‖q‖ := by
    have h1 : (1 + tilt) * (padding / 2 * R) ≤ (1 + tilt) * (((tilt - obstacle) / 2) * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hp]) hR)
        (by linarith only [ht0])
    have h2 : (1 + tilt) * ((tilt - obstacle) / 2) * R ≤ (tilt - 2 * obstacle) * R :=
      mul_le_mul_of_nonneg_right h_coeff hR
    have h3 : obstacle * ‖q‖ ≤ obstacle * (2 * R) :=
      mul_le_mul_of_nonneg_left hqR ho0
    linarith only [h1, h2, h3]
  set ρ0 := (1 + tilt) * (padding / 2 * R)
  set ρ1 := (1 + tilt) * (padding / 2 * ‖W‖)
  have hcomb1 : (1 + tilt) * (padding / 2 * ‖z‖) ≤ (1 - t) * ρ0 + t * ρ1 := by
    have hstep1 : padding / 2 * ‖z‖ ≤ padding / 2 * ((1 - t) * R + t * ‖W‖) :=
      mul_le_mul_of_nonneg_left hznorm (by linarith)
    have hstep2 : (1 + tilt) * (padding / 2 * ‖z‖) ≤
        (1 + tilt) * (padding / 2 * ((1 - t) * R + t * ‖W‖)) :=
      mul_le_mul_of_nonneg_left hstep1 (by linarith)
    have hstep3 : (1 + tilt) * (padding / 2 * ((1 - t) * R + t * ‖W‖)) = (1 - t) * ρ0 + t * ρ1 := by
      dsimp [ρ0, ρ1]; ring
    linarith
  have hcomb2 : (1 - t) * ρ0 + t * ρ1 ≤
      (if upper then z.im else -z.im) + tilt * |z.re| - obstacle * ‖q‖ := by
    have h1 := mul_le_mul_of_nonneg_left hmargR (sub_nonneg.mpr ht_icc.2)
    have h2 := mul_le_mul_of_nonneg_left hmargW ht_icc.1
    have hL : (1 - t) * ρ0 + t * ρ1 ≤
        t * (if upper then W.im else -W.im) + tilt * ((1 - t) * R + t * W.re) - obstacle * ‖q‖ := by
      linarith
    rw [hσz]
    have : tilt * ((1 - t) * R + t * W.re) ≤ tilt * |z.re| :=
      mul_le_mul_of_nonneg_left hzre_le ht0.le
    linarith
  exact hcomb1.trans hcomb2

private lemma b_z_side_and_norm {t R : ℝ} {Q W : ℂ} (upper : Bool) (tilt : ℝ)
    (ht_icc : t ∈ Icc (0 : ℝ) 1) (ht0 : 0 < tilt) (ht : tilt < 1 / 8)
    (hQre : 0 < Q.re) (hsecQ : -(tilt / 64 * Q.re) < (if upper then Q.im else -Q.im))
    (hXQ : Q.re ^ 2 + (if upper then Q.im else -Q.im) ^ 2 = ‖Q‖ ^ 2)
    (hQ0 : 0 < ‖Q‖) (hR : 0 < R) (hQR : ‖Q‖ ≤ 8 * R) (hR_up : R ≤ 8 * ‖Q‖)
    (hDbound : ‖W - Q‖ ≤ tilt * ‖Q‖ / 30) :
    let z := (R : ℂ) + (t : ℂ) * (W - R)
    (0 < z.re ∨ 0 < sideIm upper z) ∧ ‖Q‖ / 32 ≤ ‖z‖ ∧ ‖z‖ ≤ 10 * ‖Q‖ := by
  intro z
  have hzre : z.re = (1 - t) * R + t * W.re := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.sub_im, sub_zero, Complex.sub_re]
    ring
  have hzim : z.im = t * W.im := by
    simp only [z, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.sub_re, Complex.sub_im]
    ring
  have hσz : (if upper then z.im else -z.im) = t * (if upper then W.im else -W.im) := by
    cases upper <;> simp [hzim]
  have hside_eq : sideIm upper z = (if upper then z.im else -z.im) := by
    cases upper <;> rfl
  have hreW : |W.re - Q.re| ≤ ‖W - Q‖ := by
    have := Complex.abs_re_le_norm (W - Q)
    rwa [Complex.sub_re] at this
  have hσW := abs_le.mp (oea_sigma_sub_le upper W Q)
  have hside : 0 < z.re ∨ 0 < sideIm upper z := by
    rw [hside_eq]
    by_cases hσWpos : 0 < (if upper then W.im else -W.im)
    · rcases eq_or_lt_of_le ht_icc.1 with rfl | htpos
      · left; rw [hzre]; simp [hR]
      · right; rw [hσz]; exact mul_pos htpos hσWpos
    · have hσWle : (if upper then W.im else -W.im) ≤ 0 := not_lt.mp hσWpos
      have hWre_pos : 0 < W.re := by
        by_contra hWre_np
        have hWre_le : W.re ≤ 0 := not_lt.mp hWre_np
        have ha_le : Q.re ≤ tilt * ‖Q‖ / 30 := by
          have := (abs_le.mp hreW).1
          linarith
        have hs_big : ‖Q‖ / 2 ≤ (if upper then Q.im else -Q.im) :=
          oea_sigma_big hQre ha_le ht0 ht hQ0 hsecQ hXQ
        have : tilt * ‖Q‖ / 30 < ‖Q‖ / 2 := by
          have h1 : tilt * ‖Q‖ < (1 / 8) * ‖Q‖ := mul_lt_mul_of_pos_right ht hQ0
          linarith only [h1, hQ0]
        linarith only [hσW.1, hDbound, hs_big, hσWle, this]
      left
      rw [hzre]
      rcases eq_or_lt_of_le ht_icc.1 with rfl | htpos
      · simp [hR]
      · have h1 : 0 ≤ (1 - t) * R := mul_nonneg (sub_nonneg.mpr ht_icc.2) hR.le
        have h2 : 0 < t * W.re := mul_pos htpos hWre_pos
        linarith
  have hz_lo : ‖Q‖ / 32 ≤ ‖z‖ := by
    have hz_norm_re : z.re ≤ ‖z‖ := Complex.re_le_norm z
    have hz_norm_im : (if upper then z.im else -z.im) ≤ ‖z‖ := by
      cases upper
      · calc -z.im ≤ |-z.im| := le_abs_self _
          _ = |z.im| := abs_neg _
          _ ≤ ‖z‖ := Complex.abs_im_le_norm z
      · exact (le_abs_self _).trans (Complex.abs_im_le_norm z)
    have hD240 : ‖W - Q‖ ≤ ‖Q‖ / 240 := by
      have h1 : tilt * ‖Q‖ ≤ (1 / 8) * ‖Q‖ := mul_le_mul_of_nonneg_right ht.le hQ0.le
      linarith only [hDbound, h1]
    have hWre_low : -(‖Q‖ / 240) ≤ W.re := by linarith [(abs_le.mp hreW).1]
    by_cases ht_half : t ≤ 1 / 2
    · have h1t : 1 / 2 ≤ 1 - t := by linarith only [ht_half]
      have h1 : ‖Q‖ / 16 ≤ (1 - t) * R := by
        have hR8' : ‖Q‖ / 8 ≤ R := by linarith only [hQR]
        have hm : (1 / 2) * (‖Q‖ / 8) ≤ (1 - t) * R :=
          mul_le_mul h1t hR8' (by linarith only [hQ0]) (by linarith only [h1t])
        linarith only [hm]
      have h2 : -(‖Q‖ / 480) ≤ t * W.re := by
        by_cases hW0 : 0 ≤ W.re
        · have hm := mul_nonneg ht_icc.1 hW0
          linarith only [hm, hQ0]
        · have hm : t * (-W.re) ≤ (1 / 2) * (‖Q‖ / 240) :=
            mul_le_mul ht_half (by linarith only [hWre_low]) (by linarith only [hW0]) (by norm_num)
          linarith only [hm]
      exact (by rw [hzre]; linarith only [h1, h2, hQ0] : ‖Q‖ / 32 ≤ z.re).trans hz_norm_re
    · have ht_half' : 1 / 2 < t := not_le.mp ht_half
      by_cases hσW16 : ‖Q‖ / 16 ≤ (if upper then W.im else -W.im)
      · have : ‖Q‖ / 32 ≤ (if upper then z.im else -z.im) := by
          rw [hσz]
          have hm : (1 / 2) * (‖Q‖ / 16) ≤ t * (if upper then W.im else -W.im) :=
            mul_le_mul ht_half'.le hσW16 (by linarith only [hQ0]) ht_icc.1
          linarith only [hm]
        exact this.trans hz_norm_im
      · have hσW16' : (if upper then W.im else -W.im) < ‖Q‖ / 16 := not_le.mp hσW16
        have hσQ_up : (if upper then Q.im else -Q.im) ≤ ‖Q‖ / 15 := by
          linarith only [hσW.1, hσW16', hD240, hQ0]
        have hσQ_low : -(‖Q‖ / 15) ≤ (if upper then Q.im else -Q.im) := by
          have hre_le : Q.re ≤ ‖Q‖ := Complex.re_le_norm Q
          have hm : tilt * Q.re ≤ (1 / 8) * ‖Q‖ :=
            mul_le_mul ht.le hre_le hQre.le (by norm_num)
          linarith only [hsecQ, hm, hQ0]
        have hQre_big : (14 / 15) * ‖Q‖ ≤ Q.re := by
          by_contra hlt
          have hlt' : Q.re < (14 / 15) * ‖Q‖ := not_le.mp hlt
          have hre_sq : Q.re ^ 2 < ((14 / 15) * ‖Q‖) ^ 2 :=
            pow_lt_pow_left₀ hlt' hQre.le (by norm_num)
          have habs_σ : |if upper then Q.im else -Q.im| ≤ ‖Q‖ / 15 :=
            abs_le.mpr ⟨hσQ_low, hσQ_up⟩
          have hsq : (if upper then Q.im else -Q.im) ^ 2 ≤ (‖Q‖ / 15) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) habs_σ 2
          have hsq1 : ((14 / 15) * ‖Q‖) ^ 2 = (196 / 225) * ‖Q‖ ^ 2 := by ring
          have hsq2 : (‖Q‖ / 15) ^ 2 = (1 / 225) * ‖Q‖ ^ 2 := by ring
          have hQsq_pos : 0 < ‖Q‖ ^ 2 := pow_pos hQ0 2
          linarith only [hXQ, hre_sq, hsq, hsq1, hsq2, hQsq_pos]
        have hWre_big : ‖Q‖ / 8 ≤ W.re := by
          linarith only [(abs_le.mp hreW).1, hQre_big, hD240, hQ0]
        have : ‖Q‖ / 32 ≤ z.re := by
          rw [hzre]
          have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_icc.2
          have hm1 : (1 - t) * (‖Q‖ / 8) ≤ (1 - t) * R :=
            mul_le_mul_of_nonneg_left (by linarith only [hQR]) h1t
          have hm2 : t * (‖Q‖ / 8) ≤ t * W.re :=
            mul_le_mul_of_nonneg_left hWre_big ht_icc.1
          have hsum : (1 - t) * (‖Q‖ / 8) + t * (‖Q‖ / 8) = ‖Q‖ / 8 := by ring
          linarith only [hm1, hm2, hsum, hQ0]
        exact this.trans hz_norm_re
  have hz_hi : ‖z‖ ≤ 10 * ‖Q‖ := by
    have h1 : z = ((1 - t : ℝ) : ℂ) * (R : ℂ) + (t : ℂ) * W := by
      apply Complex.ext
      · simp [hzre]
      · simp [hzim]
    rw [h1]
    have h2 := norm_add_le (((1 - t : ℝ) : ℂ) * (R : ℂ)) ((t : ℂ) * W)
    have ht_norm : ‖((t : ℝ) : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_icc.1]
    have h1t_norm : ‖((1 - t : ℝ) : ℂ)‖ = 1 - t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht_icc.2])]
    have hR_norm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR.le]
    rw [norm_mul, norm_mul, ht_norm, h1t_norm, hR_norm] at h2
    have hW_norm : ‖W‖ ≤ 2 * ‖Q‖ := by
      have hsub := norm_sub_norm_le W Q
      have hm : tilt * ‖Q‖ ≤ (1 / 8) * ‖Q‖ := mul_le_mul_of_nonneg_right ht.le hQ0.le
      linarith only [hsub, hDbound, hm, hQ0]
    have hmR : (1 - t) * R ≤ (1 - t) * (8 * ‖Q‖) :=
      mul_le_mul_of_nonneg_left hR_up (sub_nonneg.mpr ht_icc.2)
    have hmW : t * ‖W‖ ≤ t * (2 * ‖Q‖) :=
      mul_le_mul_of_nonneg_left hW_norm ht_icc.1
    have hmR2 : (1 - t) * (8 * ‖Q‖) ≤ 1 * (8 * ‖Q‖) :=
      mul_le_mul_of_nonneg_right (by linarith only [ht_icc.1]) (by linarith only [hQ0])
    have hmW2 : t * (2 * ‖Q‖) ≤ 1 * (2 * ‖Q‖) :=
      mul_le_mul_of_nonneg_right ht_icc.2 (by linarith only [hQ0])
    linarith only [h2, hmR, hmW, hmR2, hmW2]
  exact ⟨hside, hz_lo, hz_hi⟩

private lemma b_rpow_le_charge_power (S : AdditiveBSpec) (j : Fin S.slow.count) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : b ≤ 16) :
    b ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤
      (8 * additiveBChargeRadius (additiveBRoomDenominator (additiveBRoomData S))) ^
        (additiveBRoomDenominator (additiveBRoomData S) *
          (1 + additiveBRoomExponentBound (additiveBRoomData S))) := by
  set E := additiveBRoomExponentBound (additiveBRoomData S)
  set d := additiveBRoomDenominator (additiveBRoomData S)
  have hd1 : 1 ≤ d := additiveBDenominator_pos S
  have hE : |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ) := by
    have hs : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤ E := by
      have h1 : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤
          ∑ i : Fin S.slow.count, ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊ :=
        Finset.single_le_sum (f := fun i : Fin S.slow.count => ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      dsimp [E, additiveBRoomExponentBound, additiveBRoomData]
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hs)
  have hr : (16 : ℝ) ≤ 8 * additiveBChargeRadius d := by
    have := additiveBChargeRadius_ge_sixteen d; linarith
  have hr1 : (1 : ℝ) ≤ 8 * additiveBChargeRadius d := by linarith
  have h1 : b ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤
      (8 * additiveBChargeRadius d) ^ |((S.slow.exponent j : ℚ) : ℝ)| := by
    rcases eq_or_lt_of_le hb0 with rfl | hb_pos
    · by_cases he0 : |((S.slow.exponent j : ℚ) : ℝ)| = 0
      · rw [he0, Real.rpow_zero, Real.rpow_zero]
      · rw [Real.zero_rpow he0]; positivity
    · exact Real.rpow_le_rpow hb_pos.le (by linarith) (abs_nonneg _)
  have h2 : (8 * additiveBChargeRadius d) ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤
      (8 * additiveBChargeRadius d) ^ (E : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr1 hE
  rw [Real.rpow_natCast] at h2
  have hk : E ≤ d * (1 + E) := by nlinarith
  exact h1.trans (h2.trans (pow_le_pow_right₀ hr1 hk))

private lemma b_norm_exp_mul_sub (e : ℚ) {z Q : ℂ} (hz : z ≠ 0) (hQ : Q ≠ 0) :
    ‖Complex.exp (((e : ℚ) : ℂ) * (Complex.log z - Complex.log Q))‖ =
      (‖z‖ / ‖Q‖) ^ (e : ℝ) := by
  rw [Complex.norm_exp]
  have hre : (((e : ℚ) : ℂ) * (Complex.log z - Complex.log Q)).re =
      (e : ℝ) * (Real.log ‖z‖ - Real.log ‖Q‖) := by
    simp [Complex.mul_re, Complex.log_re, Complex.sub_re, Complex.ratCast_re, Complex.ratCast_im]
  have hzQ : 0 < ‖z‖ / ‖Q‖ := div_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hQ)
  rw [hre, ← Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hQ), mul_comm]
  exact (Real.rpow_def_of_pos hzQ (e : ℝ)).symm

private lemma passageSlowArguments_mem_radialProfileBox
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {Q : ℂ} (hQ_pos : 0 < ‖Q‖)
    {w : ComplexSpace a}
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    {R : ℝ} (hR_pos : 0 < R) (hR8 : R ≤ 8 * ‖Q‖)
    {v : ℂ} (hv : ‖v - (S.stateCenter : ℂ)‖ < 4 * P.ordinaryRadius) :
    passageSlowArguments S Q (additiveBComplexBounded C w) v ∈
      radialProfileBox S.slow (additiveBSlowCenter S)
        A.formal.profileRadius A.formal.ordinaryRadius (16 * R) := by
  let y := additiveBComplexBounded C w
  obtain ⟨ho_form, _, hp_form, _, _, _, _⟩ := commonRadii_bounds P
  rcases hw with ⟨hy1_lt, hy2_lt, _, _, _, hy_eta⟩
  have hm_p : min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ P.profileRadius :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hc4096 : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeCoreFraction_le_inv4096 _)
  refine ⟨?_, ?_⟩
  · rw [pi_norm_lt_iff A.formal.profileRadius_positive]
    intro i
    simp only [passageSlowArguments, Fin.append_left]
    refine Fin.addCases (fun j => ?_) (fun k_fin => ?_) i
    · have hw_j : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        simp [additiveSlowWeight]
      simp only [Fin.append_left, hw_j]
      by_cases hj_pos : 0 < S.slow.exponent j
      · simp only [hj_pos, ↓reduceIte, norm_mul]
        have hexp_n : ‖Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)‖ =
            ‖Q‖ ^ (-((S.slow.exponent j : ℚ) : ℝ)) := by
          rw [Complex.norm_exp]
          have hre : (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q).re =
              -((S.slow.exponent j : ℚ) : ℝ) * Real.log ‖Q‖ := by
            simp [Complex.mul_re, Complex.log_re, Complex.ratCast_re, Complex.ratCast_im]
          rw [hre, Real.rpow_def_of_pos hQ_pos, mul_comm]
        have hr_n : ‖((Real.rpow (16 * R) ((S.slow.exponent j : ℚ) : ℝ) : ℝ) : ℂ)‖ =
            (16 * R) ^ ((S.slow.exponent j : ℚ) : ℝ) := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)
        rw [hexp_n, hr_n, mul_assoc]
        have hcomb : ‖Q‖ ^ (-((S.slow.exponent j : ℚ) : ℝ)) *
            (16 * R) ^ ((S.slow.exponent j : ℚ) : ℝ) ≤
            roomSlowAnchorFactor_pub (additiveBRoomData S) := by
          have he_pos : (0 : ℝ) < ((S.slow.exponent j : ℚ) : ℝ) := by exact_mod_cast hj_pos
          have hinv : ‖Q‖ ^ (-((S.slow.exponent j : ℚ) : ℝ)) =
              (‖Q‖ ^ ((S.slow.exponent j : ℚ) : ℝ))⁻¹ := Real.rpow_neg hQ_pos.le _
          rw [hinv, mul_comm, ← div_eq_mul_inv,
            ← Real.div_rpow (by positivity) hQ_pos.le]
          have h16R : 16 * R / ‖Q‖ ≤ 128 := by
            rw [div_le_iff₀ hQ_pos]; linarith only [hR8]
          have hrp : (16 * R / ‖Q‖) ^ ((S.slow.exponent j : ℚ) : ℝ) ≤
              (128 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| := by
            rw [abs_of_pos he_pos]
            exact Real.rpow_le_rpow (by positivity) h16R he_pos.le
          refine hrp.trans ?_
          unfold roomSlowAnchorFactor_pub additiveBRoomData
          dsimp only
          have hs : (128 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤
              ∑ l : Fin S.slow.count, Real.rpow 128 |((S.slow.exponent l : ℚ) : ℝ)| :=
            Finset.single_le_sum
              (f := fun l : Fin S.slow.count => Real.rpow 128 |((S.slow.exponent l : ℚ) : ℝ)|)
              (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ j)
          linarith only [hs]
        have hc_anch : c' * roomSlowAnchorFactor_pub (additiveBRoomData S) ≤ 1 / 2048 := by
          have hrf := additiveBChargeCoreFraction_le_roomFraction (additiveBRoomData S)
          have hrf2 : additiveBChargeRoomFraction (additiveBRoomData S) ≤
              1 / (2048 *
                (roomSlowPathFactor_pub (additiveBRoomData S) +
                  roomSlowAnchorFactor_pub (additiveBRoomData S) +
                  roomOuterRightFactor_pub (additiveBRoomData S) +
                  roomFastPathFactor_pub (additiveBRoomData S)) *
                (1 + max 0 (additiveBRoomData S).boundRatio)) := by
            rw [additiveBChargeRoomFraction_eq_pub]; exact min_le_right _ _
          have hfp := roomFactors_pos_pub (additiveBRoomData S)
          have hbr : 0 ≤ max 0 (additiveBRoomData S).boundRatio := le_max_left _ _
          have hsum_ge : roomSlowAnchorFactor_pub (additiveBRoomData S) ≤
              roomSlowPathFactor_pub (additiveBRoomData S) +
                roomSlowAnchorFactor_pub (additiveBRoomData S) +
                roomOuterRightFactor_pub (additiveBRoomData S) +
                roomFastPathFactor_pub (additiveBRoomData S) := by
            linarith only [hfp.1, hfp.2.2.1, hfp.2.2.2]
          have hden : 2048 * roomSlowAnchorFactor_pub (additiveBRoomData S) ≤
              2048 *
                (roomSlowPathFactor_pub (additiveBRoomData S) +
                  roomSlowAnchorFactor_pub (additiveBRoomData S) +
                  roomOuterRightFactor_pub (additiveBRoomData S) +
                  roomFastPathFactor_pub (additiveBRoomData S)) *
                (1 + max 0 (additiveBRoomData S).boundRatio) := by
            calc 2048 * roomSlowAnchorFactor_pub (additiveBRoomData S)
                = 2048 * roomSlowAnchorFactor_pub (additiveBRoomData S) * 1 := (mul_one _).symm
              _ ≤ 2048 *
                    (roomSlowPathFactor_pub (additiveBRoomData S) +
                      roomSlowAnchorFactor_pub (additiveBRoomData S) +
                      roomOuterRightFactor_pub (additiveBRoomData S) +
                      roomFastPathFactor_pub (additiveBRoomData S)) * 1 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hsum_ge (by norm_num)) zero_le_one
              _ ≤ 2048 *
                    (roomSlowPathFactor_pub (additiveBRoomData S) +
                      roomSlowAnchorFactor_pub (additiveBRoomData S) +
                      roomOuterRightFactor_pub (additiveBRoomData S) +
                      roomFastPathFactor_pub (additiveBRoomData S)) *
                    (1 + max 0 (additiveBRoomData S).boundRatio) :=
                  mul_le_mul_of_nonneg_left (by linarith only [hbr])
                    (mul_nonneg (by norm_num) (by linarith only [hfp.2.1, hsum_ge]))
          have hcle : c' ≤ 1 / (2048 * roomSlowAnchorFactor_pub (additiveBRoomData S)) :=
            (hcc.trans hrf).trans (hrf2.trans
              (one_div_le_one_div_of_le (by linarith only [hfp.2.1]) hden))
          have hpos_a : 0 < 2048 * roomSlowAnchorFactor_pub (additiveBRoomData S) := by
            linarith only [hfp.2.1]
          have hmul := (le_div_iff₀ hpos_a).mp hcle
          linarith only [hmul]
        have hy2j : ‖y.2.1 j‖ ≤ 7 / 4 * (c' * P.profileRadius) :=
          ((norm_le_pi_norm y.2.1 j).trans hy2_lt.le).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_p hc'.le) (by norm_num))
        calc ‖y.2.1 j‖ * (‖Q‖ ^ (-((S.slow.exponent j : ℚ) : ℝ)) *
              (16 * R) ^ ((S.slow.exponent j : ℚ) : ℝ))
            ≤ (7 / 4 * (c' * P.profileRadius)) *
                roomSlowAnchorFactor_pub (additiveBRoomData S) :=
              mul_le_mul hy2j hcomb
                (mul_nonneg (Real.rpow_nonneg hQ_pos.le _) (Real.rpow_nonneg (by positivity) _))
                (mul_nonneg (by norm_num) (mul_nonneg hc'.le P.profileRadius_positive.le))
          _ = 7 / 4 * (c' * roomSlowAnchorFactor_pub (additiveBRoomData S)) *
                P.profileRadius := by ring
          _ ≤ 7 / 4 * (1 / 2048) * P.profileRadius :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_anch (by norm_num))
                P.profileRadius_positive.le
          _ < A.formal.profileRadius := by
              have hp_pos := P.profileRadius_positive
              linarith only [hp_pos, hp_form]
      · simp only [hj_pos, ↓reduceIte, mul_one]
        have hy2j : ‖y.2.1 j‖ ≤ 7 / 4 * (c' * P.profileRadius) :=
          ((norm_le_pi_norm y.2.1 j).trans hy2_lt.le).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_p hc'.le) (by norm_num))
        have hcp : c' * P.profileRadius ≤ (1 / 4096) * P.profileRadius :=
          mul_le_mul_of_nonneg_right hc4096 P.profileRadius_positive.le
        have hp_pos := P.profileRadius_positive
        linarith only [hp_pos, hp_form, hy2j, hcp]
    · have hw_l : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
        simp [additiveSlowWeight]
      have hnotpos : ¬ (0 < (-1 : ℚ)) := by norm_num
      have hk0 : k_fin = 0 := Subsingleton.elim k_fin 0
      subst hk0
      simp only [Fin.append_right, hw_l, hnotpos, ↓reduceIte, mul_one]
      have hy1p : ‖y.1‖ ≤ 7 / 4 * (c' * P.profileRadius) :=
        hy1_lt.le.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hm_p hc'.le) (by norm_num))
      have hcp : c' * P.profileRadius ≤ (1 / 4096) * P.profileRadius :=
        mul_le_mul_of_nonneg_right hc4096 P.profileRadius_positive.le
      have hp_pos := P.profileRadius_positive
      linarith only [hp_pos, hp_form, hy1p, hcp]
  · rw [pi_norm_lt_iff A.formal.ordinaryRadius_positive]
    intro i
    simp only [passageSlowArguments, additiveBSlowCenter, Pi.sub_apply, Fin.append_right]
    refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      have ho_pos := P.ordinaryRadius_positive
      linarith only [ho_pos, ho_form, hv]
    · simp only [Fin.append_right]
      have hj_lt := (norm_le_pi_norm (y.2.2.2.2.2 - complexify S.parameterCenter) j).trans_lt hy_eta
      rw [Pi.sub_apply] at hj_lt
      have hco : c' * P.ordinaryRadius ≤ (1 / 4096) * P.ordinaryRadius :=
        mul_le_mul_of_nonneg_right hc4096 P.ordinaryRadius_positive.le
      have ho_pos := P.ordinaryRadius_positive
      linarith only [ho_pos, ho_form, hj_lt, hco]

private lemma passagePointB_formal_box_bounds
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S) (upper : Bool)
    {q Q z : ℂ} (hq_ne : q ≠ 0) (hQ_ne : Q ≠ 0) (hz_pos : 0 < ‖z‖)
    (hqz16 : ‖q‖ / ‖z‖ ≤ 16) (hzQ16 : ‖z‖ / ‖Q‖ ≤ 16)
    {R : ℝ}
    (hlogq : T.geometry.logarithm upper ‖q‖ (16 * R) q = Complex.log q)
    (hlogz : T.geometry.logarithm upper ‖q‖ (16 * R) z = Complex.log z)
    {w : ComplexSpace a}
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    {v : ℂ} (hv : ‖v - (S.stateCenter : ℂ)‖ < 4 * P.ordinaryRadius) :
    ‖fun i : Fin (S.slow.count + 1) =>
      additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R)
        (passagePointB S q Q z (additiveBComplexBounded C w) v)
        (Fin.castAdd (1 + S.ordinaryDimension) i)‖ < P.profileRadius ∧
    ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R)
        (passagePointB S q Q z (additiveBComplexBounded C w) v)
        (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ < 4 * P.ordinaryRadius := by
  let y := additiveBComplexBounded C w
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
  have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ_ne
  rcases hw with ⟨hy1_lt, hy2_lt, _, _, _, hy_eta⟩
  have hm_p : min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ P.profileRadius :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hc4096 : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeCoreFraction_le_inv4096 _)
  have hM_pos : 0 < (8 * additiveBChargeRadius (additiveBRoomDenominator (additiveBRoomData S))) ^
      (additiveBRoomDenominator (additiveBRoomData S) *
        (1 + additiveBRoomExponentBound (additiveBRoomData S))) :=
    pow_pos (by linarith [additiveBChargeRadius_ge_sixteen (additiveBRoomDenominator (additiveBRoomData S))]) _
  have hcpow : c' * (8 * additiveBChargeRadius (additiveBRoomDenominator (additiveBRoomData S))) ^
      (additiveBRoomDenominator (additiveBRoomData S) *
        (1 + additiveBRoomExponentBound (additiveBRoomData S))) ≤ 1 / 4096 :=
    ((le_div_iff₀ hM_pos).mp hcc).trans (additiveBChargeRoomFraction_le_inv4096_pub _)
  have hprof_nn : 0 ≤ 7 / 4 * (c' * P.profileRadius) :=
    mul_nonneg (by norm_num) (mul_nonneg hc'.le P.profileRadius_positive.le)
  refine ⟨?_, ?_⟩
  · rw [pi_norm_lt_iff P.profileRadius_positive]
    intro i
    simp only [additiveBFormalArguments, Fin.append_left]
    refine Fin.addCases (fun j => ?_) (fun idx => ?_) i
    · have hw_j : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        simp [additiveSlowWeight]
      have hy2j : ‖y.2.1 j‖ ≤ 7 / 4 * (c' * P.profileRadius) :=
        ((norm_le_pi_norm y.2.1 j).trans hy2_lt.le).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_p hc'.le) (by norm_num))
      rcases lt_or_gt_of_ne (S.slow.nonzero j) with hj_neg | hj_pos
      · have hnotpos : ¬ (0 < S.slow.exponent j) := not_lt.mpr hj_neg.le
        have hslot : lateralSlowProfiles T.geometry S.slow upper ‖q‖ (16 * R)
            (passagePointB S q Q z y v).1 (Fin.castAdd 1 j) =
            y.2.1 j * Complex.exp (((-S.slow.exponent j : ℚ) : ℂ) *
              (Complex.log q - Complex.log z)) := by
          unfold lateralSlowProfiles passagePointB
          simp only [Fin.append_left, hw_j, hnotpos, ↓reduceIte, hlogz, hlogq]
          congr 2; push_cast; ring
        rw [hslot, norm_mul, b_norm_exp_mul_sub (-S.slow.exponent j) hq_ne hz_ne]
        have habs : ((-S.slow.exponent j : ℚ) : ℝ) = |((S.slow.exponent j : ℚ) : ℝ)| := by
          have : ((S.slow.exponent j : ℚ) : ℝ) < 0 := by exact_mod_cast hj_neg
          rw [abs_of_neg this]; push_cast; ring
        rw [habs]
        have hrp := b_rpow_le_charge_power S j (div_nonneg hq_pos.le hz_pos.le) hqz16
        calc ‖y.2.1 j‖ * (‖q‖ / ‖z‖) ^ |((S.slow.exponent j : ℚ) : ℝ)|
            ≤ (7 / 4 * (c' * P.profileRadius)) *
                (8 * additiveBChargeRadius (additiveBRoomDenominator (additiveBRoomData S))) ^
                  (additiveBRoomDenominator (additiveBRoomData S) *
                    (1 + additiveBRoomExponentBound (additiveBRoomData S))) :=
              mul_le_mul hy2j hrp (Real.rpow_nonneg (div_nonneg hq_pos.le hz_pos.le) _) hprof_nn
          _ = 7 / 4 * (c' *
                (8 * additiveBChargeRadius (additiveBRoomDenominator (additiveBRoomData S))) ^
                  (additiveBRoomDenominator (additiveBRoomData S) *
                    (1 + additiveBRoomExponentBound (additiveBRoomData S)))) *
                P.profileRadius := by ring
          _ ≤ 7 / 4 * (1 / 4096) * P.profileRadius :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcpow (by norm_num))
                P.profileRadius_positive.le
          _ < P.profileRadius := by
              have hp_pos := P.profileRadius_positive
              linarith only [hp_pos]
      · have hslot : lateralSlowProfiles T.geometry S.slow upper ‖q‖ (16 * R)
            (passagePointB S q Q z y v).1 (Fin.castAdd 1 j) =
            y.2.1 j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
              (Complex.log z - Complex.log Q)) := by
          unfold lateralSlowProfiles passagePointB
          simp only [Fin.append_left, hw_j, hj_pos, ↓reduceIte, hlogz]
          rw [mul_assoc, ← Complex.exp_add]
          congr 2; ring
        rw [hslot, norm_mul, b_norm_exp_mul_sub (S.slow.exponent j) hz_ne hQ_ne]
        have habs : ((S.slow.exponent j : ℚ) : ℝ) = |((S.slow.exponent j : ℚ) : ℝ)| :=
          (abs_of_pos (by exact_mod_cast hj_pos)).symm
        rw [habs]
        have hrp := b_rpow_le_charge_power S j (div_nonneg hz_pos.le hQ_pos.le) hzQ16
        calc ‖y.2.1 j‖ * (‖z‖ / ‖Q‖) ^ |((S.slow.exponent j : ℚ) : ℝ)|
            ≤ (7 / 4 * (c' * P.profileRadius)) *
                (8 * additiveBChargeRadius (additiveBRoomDenominator (additiveBRoomData S))) ^
                  (additiveBRoomDenominator (additiveBRoomData S) *
                    (1 + additiveBRoomExponentBound (additiveBRoomData S))) :=
              mul_le_mul hy2j hrp (Real.rpow_nonneg (div_nonneg hz_pos.le hQ_pos.le) _) hprof_nn
          _ = 7 / 4 * (c' *
                (8 * additiveBChargeRadius (additiveBRoomDenominator (additiveBRoomData S))) ^
                  (additiveBRoomDenominator (additiveBRoomData S) *
                    (1 + additiveBRoomExponentBound (additiveBRoomData S)))) *
                P.profileRadius := by ring
          _ ≤ 7 / 4 * (1 / 4096) * P.profileRadius :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcpow (by norm_num))
                P.profileRadius_positive.le
          _ < P.profileRadius := by
              have hp_pos := P.profileRadius_positive
              linarith only [hp_pos]
    · have hidx0 : idx = 0 := Fin.ext (by omega)
      subst hidx0
      have hw_l : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
        simp [additiveSlowWeight]
      have hnotpos : ¬ (0 < (-1 : ℚ)) := by norm_num
      have hslot : lateralSlowProfiles T.geometry S.slow upper ‖q‖ (16 * R)
          (passagePointB S q Q z y v).1 (Fin.natAdd S.slow.count 0) =
          y.1 * Complex.exp (((-1 : ℚ) : ℂ) * (Complex.log z - Complex.log q)) := by
        unfold lateralSlowProfiles passagePointB
        simp only [Fin.append_left, Fin.append_right, hw_l, hnotpos, ↓reduceIte, hlogz, hlogq]
      rw [hslot, norm_mul, b_norm_exp_mul_sub (-1) hz_ne hq_ne]
      have hrp1 : (‖z‖ / ‖q‖) ^ ((-1 : ℚ) : ℝ) = ‖q‖ / ‖z‖ := by
        have : ((-1 : ℚ) : ℝ) = -1 := by norm_num
        rw [this, Real.rpow_neg (div_nonneg hz_pos.le hq_pos.le), Real.rpow_one, inv_div]
      rw [hrp1]
      have hy1p : ‖y.1‖ ≤ 7 / 4 * (c' * P.profileRadius) :=
        hy1_lt.le.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hm_p hc'.le) (by norm_num))
      have hc_p : c' * P.profileRadius ≤ (1 / 4096) * P.profileRadius :=
        mul_le_mul_of_nonneg_right hc4096 P.profileRadius_positive.le
      calc ‖y.1‖ * (‖q‖ / ‖z‖)
          ≤ (7 / 4 * (c' * P.profileRadius)) * 16 :=
            mul_le_mul hy1p hqz16 (div_nonneg hq_pos.le hz_pos.le) hprof_nn
        _ = 28 * (c' * P.profileRadius) := by ring
        _ ≤ 28 * ((1 / 4096) * P.profileRadius) :=
            mul_le_mul_of_nonneg_left hc_p (by norm_num)
        _ < P.profileRadius := by
            have hp_pos := P.profileRadius_positive
            linarith only [hp_pos]
  · rw [pi_norm_lt_iff (mul_pos (by norm_num) P.ordinaryRadius_positive)]
    intro i
    simp only [additiveBFormalArguments, passagePointB, additiveBSlowCenter, Pi.sub_apply,
      Fin.append_right]
    refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; exact hv
    · simp only [Fin.append_right]
      have hj_lt := (norm_le_pi_norm (y.2.2.2.2.2 - complexify S.parameterCenter) j).trans_lt hy_eta
      rw [Pi.sub_apply] at hj_lt
      have hco : c' * P.ordinaryRadius ≤ (1 / 4096) * P.ordinaryRadius :=
        mul_le_mul_of_nonneg_right hc4096 P.ordinaryRadius_positive.le
      have ho_pos := P.ordinaryRadius_positive
      linarith only [ho_pos, hj_lt, hco]

/-- Full geometry, working-point, formal-box, and endpoint-agreement package along the straight
outer segment `z_t = (R : ℂ) + (t : ℂ) * (W - (R : ℂ))` for `t ∈ [0, 1]`. -/
theorem outerSegment_geometry
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool)
    {q Q : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
      (additiveBChargeAngle0 Pc) upper)
    (hQ_cut : max 32 (passageCut S Pc) < ‖Q‖)
    {w : ComplexSpace a}
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    {R : ℝ} (hR1 : ‖Q‖ ≤ 4 * 2 * R) (hR2 : R ≤ 4 * 2 * ‖Q‖) (hqR : ‖q‖ < 2 * R)
    {v : ℂ} (hv : ‖v - (S.stateCenter : ℂ)‖ < 4 * P.ordinaryRadius) :
    let d := additiveBDenominator S
    let y := additiveBComplexBounded C w
    let W := inverseAction (q, y.1, Q)
    let U' := residualOuterUnit S (chargeArguments d q Q) y
    W = Q * U' ∧
    Complex.log W = Complex.log Q + Complex.log U' ∧
    T.geometry.logarithm upper ‖q‖ (16 * R) q = Complex.log q ∧
    additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R) (passagePointB S q Q W y v) =
      residualOuterFormalArguments S (chargeArguments d q Q) y v ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      let z := (R : ℂ) + (t : ℂ) * (W - (R : ℂ))
      z ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) ∧
      ‖Q‖ / 32 ≤ ‖z‖ ∧
      ‖z‖ ≤ 10 * ‖Q‖ ∧
      T.geometry.logarithm upper ‖q‖ (16 * R) z = Complex.log z ∧
      additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius upper
        ‖q‖ (16 * R) q z (passageSlowArguments S Q y v) ∧
      ‖fun i : Fin (S.slow.count + 1) =>
        additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R) (passagePointB S q Q z y v)
          (Fin.castAdd (1 + S.ordinaryDimension) i)‖ < P.profileRadius ∧
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R) (passagePointB S q Q z y v)
          (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ < 4 * P.ordinaryRadius) := by
  intro d y W U'
  have hd : 0 < d := additiveBDenominator_pos S
  have hd_ne : d ≠ 0 := hd.ne'
  have hθ1 : 1 ≤ additiveBChargeTheta0 Pc := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  obtain ⟨hq_ne, hQ_ne, _⟩ := wideClockRoom_clocks_ne_zero hθ1 hqQ
  have hq_re : 0 < q.re := lt_of_lt_of_le (by linarith only [hθ1]) hqQ.1.le
  have hs0_nn : 0 ≤ additiveBChargeSlope0 S Pc := by
    have hsl := slope_le_additiveBChargeSlope0 Pc
    linarith only [Pc.margin_positive, Pc.slope_large, hsl]
  have hQ32 : 32 < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQ_cut
  have hQ1 : 1 ≤ ‖Q‖ := by linarith only [hQ32]
  have hQ_re : 0 < Q.re := by
    have hsl := hqQ.2.2.1
    rw [Complex.sub_re] at hsl
    have hnn := mul_nonneg hs0_nn (Real.log_nonneg hQ1)
    linarith only [hsl, hnn, hq_re]
  have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ_ne
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
  have hR_pos : 0 < R := by linarith only [hQ_pos, hR1]
  have h4qR : 4 * ‖q‖ < 16 * R := by linarith only [hqR, hR_pos]
  have hcut : passageCut S Pc < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hQ_cut
  have hy_full := chargeRoom_to_boundedBox_full P C hw
  obtain ⟨_, _, _, _, _, hstate64, _⟩ := commonRadii_bounds P
  have hv_st : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    have ho_pos := P.ordinaryRadius_positive
    linarith only [ho_pos, hv, hstate64]
  obtain ⟨hw0, _, _, hpath⟩ :=
    passagePath_mem_passagePrincipalPolygon P hc' hcc Pc upper hqQ hcut hy_full hR1
  have hq_mem : q ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) := by
    have h0 := (hpath 0 ⟨le_rfl, zero_le_one⟩).1
    rwa [hw0] at h0
  have hQR8 : ‖Q‖ ≤ 8 * R := by linarith only [hR1]
  have hqR4 : ‖q‖ < 4 * R := by linarith only [hqR, hR_pos]
  have hR8 : R ≤ 8 * ‖Q‖ := by linarith only [hR2]
  have hR_mem : (R : ℂ) ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) :=
    anchor_mem_passagePrincipalPolygon T.geometry upper hq_pos hqR4
  obtain ⟨hq_th, _, _⟩ :=
    passagePointB_mem_parameterDomain P hc' hcc Pc upper hqQ hqR4 hR8 hy_full hR_mem.1 hv_st
  have hlogq : T.geometry.logarithm upper ‖q‖ (16 * R) q = Complex.log q :=
    passagePrincipalPolygon_logarithm_eq_log T.geometry upper hq_th h4qR hq_mem
  obtain ⟨hδ_64, _, _, _, _, _, _, _, _, _⟩ := boundedPoint_radii_bounds P hc' hcc hw
  have hy1_lt := hw.1
  have hm_t : min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ T.geometry.tilt :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hc4096 : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeCoreFraction_le_inv4096 _)
  have ht0 : 0 < T.geometry.tilt := T.geometry.tilt_positive
  have ht_sm : T.geometry.tilt < 1 / 8 := T.geometry.tilt_small
  have hy1_tilt : ‖y.1‖ ≤ 7 / 16384 * T.geometry.tilt := by
    have h1 : ‖y.1‖ ≤ 7 / 4 * (c' * T.geometry.tilt) :=
      hy1_lt.le.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm_t hc'.le) (by norm_num))
    have h2 : c' * T.geometry.tilt ≤ (1 / 4096) * T.geometry.tilt :=
      mul_le_mul_of_nonneg_right hc4096 ht0.le
    linarith only [h1, h2]
  have hy1_2304 : ‖y.1‖ ≤ 1 / 2304 := by linarith only [hy1_tilt, ht_sm]
  have hα0_pos : 0 < additiveBChargeAngle0 Pc := lt_min (half_pos Pc.angle_positive) (by norm_num)
  have hα0_le : additiveBChargeAngle0 Pc ≤ 1 / 8 := (min_le_right _ _).trans (by norm_num)
  have hα0_t : additiveBChargeAngle0 Pc ≤ T.geometry.tilt / 64 :=
    (min_le_left _ _).trans ((half_le_self Pc.angle_positive.le).trans Pc.angle_small)
  have hy1_64 : ‖y.1‖ < 1 / 64 := hδ_64.trans (by norm_num)
  have hinv_mem : (q, y.1, Q) ∈ inverseActionRoom :=
    clockRoom_mem_inverseActionRoom hθ1 hs0_nn hα0_pos hα0_le hqQ hy1_64
  obtain ⟨hU1, hUeq⟩ := oea_unit_bound hd_ne hq_ne hQ_re hq_re hqQ.2.1 hy1_2304
  have hU1' : ‖U' - 1‖ ≤ 36 * ‖y.1‖ := hU1
  have hU64 : ‖U' - 1‖ ≤ 1 / 64 := by linarith only [hU1', hy1_2304]
  have hU_ne : U' ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hU64; norm_num at hU64
  have hlogs := oea_log_facts hq_ne hQ_re hq_re hinv_mem.2.2 hU64
  have hWQ : W = Q * U' := oea_W_eq hq_ne hQ_ne hinv_mem (by linarith only [hU64]) hlogs.2 hUeq
  have hlogW_split : Complex.log W = Complex.log Q + Complex.log U' := by
    rw [hWQ]; exact hlogs.1
  have hDbound : ‖W - Q‖ ≤ T.geometry.tilt * ‖Q‖ / 30 := by
    have hdiff : W - Q = Q * (U' - 1) := by rw [hWQ]; ring
    rw [hdiff, norm_mul]
    have h1 : 36 * ‖y.1‖ ≤ T.geometry.tilt / 30 := by linarith only [hy1_tilt, ht0]
    calc ‖Q‖ * ‖U' - 1‖ ≤ ‖Q‖ * (36 * ‖y.1‖) := mul_le_mul_of_nonneg_left hU1' (norm_nonneg Q)
      _ ≤ ‖Q‖ * (T.geometry.tilt / 30) := mul_le_mul_of_nonneg_left h1 (norm_nonneg Q)
      _ = T.geometry.tilt * ‖Q‖ / 30 := by ring
  have hrad_box := passageSlowArguments_mem_radialProfileBox P hc' hcc C hQ_pos hw hR_pos hR8 hv
  have hseg_all : ∀ t ∈ Icc (0 : ℝ) 1,
      let z := (R : ℂ) + (t : ℂ) * (W - (R : ℂ))
      z ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) ∧
      ‖Q‖ / 32 ≤ ‖z‖ ∧
      ‖z‖ ≤ 10 * ‖Q‖ ∧
      T.geometry.logarithm upper ‖q‖ (16 * R) z = Complex.log z ∧
      additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius upper
        ‖q‖ (16 * R) q z (passageSlowArguments S Q y v) ∧
      ‖fun i : Fin (S.slow.count + 1) =>
        additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R) (passagePointB S q Q z y v)
          (Fin.castAdd (1 + S.ordinaryDimension) i)‖ < P.profileRadius ∧
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R) (passagePointB S q Q z y v)
          (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ < 4 * P.ordinaryRadius := by
    intro t ht_icc z
    have hsQ : -((T.geometry.tilt / 64) * Q.re) < (if upper then Q.im else -Q.im) := by
      have hm := mul_le_mul_of_nonneg_right hα0_t hQ_re.le
      have hqQ4 := hqQ.2.2.2.2
      linarith only [hm, hqQ4]
    have hXQ := oea_sq_identity upper Q
    have hoK : T.geometry.obstacle * ‖q‖ ≤ T.geometry.tilt / 4 * ‖Q‖ := by
      have hobs := T.geometry.obstacle_small
      have hqQ21 : 3 * ‖q‖ < ‖Q‖ := hqQ.2.1
      have h1 := mul_le_mul_of_nonneg_right hobs.le hq_pos.le
      have h2 := mul_le_mul_of_nonneg_left (by linarith only [hqQ21, hq_pos] : ‖q‖ ≤ ‖Q‖)
        (by linarith only [ht0] : (0 : ℝ) ≤ T.geometry.tilt / 4)
      linarith only [h1, h2]
    have hmargQ := oea_margin_real hQ_re hsQ hXQ hQ_pos ht0 ht_sm hoK
    have hσW := abs_le.mp (oea_sigma_sub_le upper W Q)
    have hreW := abs_le.mp (by
      have := Complex.abs_re_le_norm (W - Q)
      rwa [Complex.sub_re] at this : |W.re - Q.re| ≤ ‖W - Q‖)
    have hbudget := oea_margin_budget ht0 ht_sm hQ_pos (norm_nonneg _) hDbound
    have hp_le := b_padding_le_tilt T.geometry upper hq_th h4qR
    have hobs_pos := T.geometry.obstacle_positive
    have hp_tilt : T.geometry.padding ≤ T.geometry.tilt := by linarith only [hp_le, hobs_pos]
    have hρ_le : T.geometry.padding / 2 * ‖W‖ ≤ T.geometry.tilt / 2 * (‖Q‖ + ‖W - Q‖) := by
      have h1 : T.geometry.padding / 2 * ‖W‖ ≤ T.geometry.tilt / 2 * ‖W‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [hp_tilt]) (norm_nonneg _)
      have hsub := norm_sub_norm_le W Q
      have h2 : ‖W‖ ≤ ‖Q‖ + ‖W - Q‖ := by linarith only [hsub]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith only [ht0]))
    have hmargW : (1 + T.geometry.tilt) * (T.geometry.padding / 2 * ‖W‖) ≤
        (if upper then W.im else -W.im) + T.geometry.tilt * W.re - T.geometry.obstacle * ‖q‖ := by
      have h1 : (1 + T.geometry.tilt) * (T.geometry.padding / 2 * ‖W‖) ≤
          (1 + T.geometry.tilt) * (T.geometry.tilt / 2 * (‖Q‖ + ‖W - Q‖)) :=
        mul_le_mul_of_nonneg_left hρ_le (by linarith only [ht0])
      have h2 : T.geometry.tilt * (Q.re - ‖W - Q‖) ≤ T.geometry.tilt * W.re :=
        mul_le_mul_of_nonneg_left (by linarith only [hreW.1]) ht0.le
      linarith only [h1, h2, hbudget, hmargQ, hσW.1]
    have hseg_m := b_segment_margin t ht_icc ht0 ht_sm T.geometry.obstacle_positive.le
      T.geometry.obstacle_small.le T.geometry.padding_positive.le hp_le hR_pos.le hqR.le hmargW
    obtain ⟨hz_side, hz_lo, hz_hi⟩ := b_z_side_and_norm upper T.geometry.tilt ht_icc ht0 ht_sm
      hQ_re hsQ hXQ hQ_pos hR_pos hQR8 hR8 hDbound
    have hz_pos : 0 < ‖z‖ := by linarith only [hz_lo, hQ_pos]
    have hz_R : ‖z‖ ≤ 16 * R := by
      have hzeq : z = ((1 - t : ℝ) : ℂ) * (R : ℂ) + (t : ℂ) * W := by
        dsimp only [z]; push_cast; ring
      have h2 := norm_add_le (((1 - t : ℝ) : ℂ) * (R : ℂ)) ((t : ℂ) * W)
      have ht_n : ‖((t : ℝ) : ℂ)‖ = t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_icc.1]
      have h1t_n : ‖((1 - t : ℝ) : ℂ)‖ = 1 - t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_icc.2)]
      have hR_n : ‖(R : ℂ)‖ = R := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR_pos.le]
      rw [← hzeq, norm_mul, norm_mul, ht_n, h1t_n, hR_n] at h2
      have hsub := norm_sub_norm_le W Q
      have hm : T.geometry.tilt * ‖Q‖ ≤ (1 / 8) * ‖Q‖ :=
        mul_le_mul_of_nonneg_right ht_sm.le hQ_pos.le
      have hW_n : ‖W‖ ≤ 16 * R := by linarith only [hsub, hDbound, hm, hQ_pos, hQR8]
      have hm1 : (1 - t) * R ≤ (1 - t) * (16 * R) :=
        mul_le_mul_of_nonneg_left (by linarith only [hR_pos]) (sub_nonneg.mpr ht_icc.2)
      have hm2 : t * ‖W‖ ≤ t * (16 * R) := mul_le_mul_of_nonneg_left hW_n ht_icc.1
      have hsum : (1 - t) * (16 * R) + t * (16 * R) = 16 * R := by ring
      linarith only [h2, hm1, hm2, hsum]
    have hz_N_bd : ‖z‖ + T.geometry.padding / 2 * ‖z‖ ≤ 10 * (8 * R) := by
      have h1 : T.geometry.padding / 2 ≤ 1 := by linarith only [hp_tilt, ht_sm]
      have h2 : T.geometry.padding / 2 * ‖z‖ ≤ 1 * ‖z‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg z)
      linarith only [h2, hz_R, hR_pos]
    have hball_z : Metric.ball z (T.geometry.padding / 2 * ‖z‖) ⊆
        additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
          T.geometry.tilt ‖q‖ (16 * R) upper := by
      simpa [show 2 * (8 * R) = 16 * R by ring] using
        b_ball_polygon_segment T.geometry.factor T.geometry.slope T.geometry.obstacle
          T.geometry.tilt (T.geometry.padding / 2 * ‖z‖) upper T.geometry.factor_large
          T.geometry.slope_large (by positivity : 0 < 8 * R) ht0 hz_N_bd hseg_m
    have hz_poly : z ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
        T.geometry.tilt ‖q‖ (16 * R) upper :=
      hball_z (Metric.mem_ball_self (mul_pos (half_pos T.geometry.padding_positive) hz_pos))
    have hz_mem : z ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) :=
      ⟨hz_poly, hz_side⟩
    have hlogz : T.geometry.logarithm upper ‖q‖ (16 * R) z = Complex.log z :=
      passagePrincipalPolygon_logarithm_eq_log T.geometry upper hq_th h4qR hz_mem
    have hdom_z : additiveBSlowPoint S q z (passageSlowArguments S Q y v) ∈
        additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
          upper ‖q‖ (16 * R) := by
      rw [additiveBSlowPoint_passageSlowArguments]
      exact (passagePointB_mem_parameterDomain P hc' hcc Pc upper hqQ hqR4 hR8 hy_full
        hz_poly hv_st).2.2
    have hwork : additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius upper
        ‖q‖ (16 * R) q z (passageSlowArguments S Q y v) :=
      ⟨hdom_z, hrad_box, hball_z⟩
    have hqz16 : ‖q‖ / ‖z‖ ≤ 16 := by
      rw [div_le_iff₀ hz_pos]
      have hqQ21 : 3 * ‖q‖ < ‖Q‖ := hqQ.2.1
      linarith only [hqQ21, hz_lo, hq_pos]
    have hzQ16 : ‖z‖ / ‖Q‖ ≤ 16 := by
      rw [div_le_iff₀ hQ_pos]
      linarith only [hz_hi, hQ_pos]
    obtain ⟨hprof_z, hord_z⟩ := passagePointB_formal_box_bounds P hc' hcc C upper hq_ne hQ_ne
      hz_pos hqz16 hzQ16 hlogq hlogz hw hv
    exact ⟨hz_mem, hz_lo, hz_hi, hlogz, hwork, hprof_z, hord_z⟩
  -- Agreement of formal arguments at t = 1 (z = W)
  have hlogW_lat : T.geometry.logarithm upper ‖q‖ (16 * R) W = Complex.log W := by
    have h1 := (hseg_all 1 ⟨zero_le_one, le_rfl⟩).2.2.2.1
    simpa using h1
  have hformal_W : additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R)
      (passagePointB S q Q W y v) =
      residualOuterFormalArguments S (chargeArguments d q Q) y v := by
    have hζ0 : chargeArguments d q Q 0 ^ d = q / Q := oea_zeta0_pow hd_ne hq_ne hQ_ne
    have hexpU : ∀ e : ℂ, Complex.exp (e * Complex.log U') = U' ^ e := fun e => by
      rw [Complex.cpow_def_of_ne_zero hU_ne, mul_comm]
    have hqlog : Complex.exp (Complex.log q - Complex.log Q) = q / Q := by
      rw [Complex.exp_sub, Complex.exp_log hq_ne, Complex.exp_log hQ_ne]
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [additiveBFormalArguments, residualOuterFormalArguments, Fin.append_left]
      refine Fin.addCases (fun j => ?_) (fun idx => ?_) i
      · have hw_j : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
          simp [additiveSlowWeight]
        simp only [Fin.append_left, lateralSlowProfiles, passagePointB, hw_j, hlogW_lat,
          hlogW_split]
        rcases lt_or_gt_of_ne (S.slow.nonzero j) with hj_neg | hj_pos
        · have hn := b_negPower_cast S j hj_neg
          have hz := oea_zeta0_negpow hq_ne hQ_ne hd_ne hn
          have hpos' : ¬ (0 < S.slow.exponent j) := not_lt.mpr hj_neg.le
          simp only [hj_neg, hpos', ↓reduceIte, hlogq]
          have h1 : Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
              (Complex.log Q + Complex.log U' - Complex.log q)) =
              Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log Q - Complex.log q)) *
                Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * Complex.log U') := by
            rw [← Complex.exp_add]; congr 1; ring
          rw [h1, hz, hexpU]; ring
        · have hneg' : ¬ (S.slow.exponent j < 0) := not_lt.mpr hj_pos.le
          simp only [hj_pos, hneg', ↓reduceIte, mul_one]
          have h2 : Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q) *
              Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log Q + Complex.log U')) =
              Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * Complex.log U') := by
            rw [← Complex.exp_add]; congr 1; ring
          rw [← hexpU, mul_assoc, h2]
      · have hidx0 : idx = 0 := Fin.ext (by omega)
        subst hidx0
        have hw_l : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
          simp [additiveSlowWeight]
        have hnotpos : ¬ (0 < (-1 : ℚ)) := by norm_num
        simp only [Fin.append_right, lateralSlowProfiles, passagePointB, Fin.append_left, hw_l,
          hnotpos, ↓reduceIte, hlogW_lat, hlogq, hlogW_split]
        have h3 : Complex.exp (((-1 : ℚ) : ℂ) * (Complex.log Q + Complex.log U' - Complex.log q)) =
            q / Q / U' := by
          rw [show ((-1 : ℚ) : ℂ) * (Complex.log Q + Complex.log U' - Complex.log q) =
              (Complex.log q - Complex.log Q) + (-Complex.log U') by push_cast; ring,
            Complex.exp_add, Complex.exp_neg, Complex.exp_log hU_ne, hqlog]
          ring
        rw [h3, hζ0]; ring
    · simp only [additiveBFormalArguments, residualOuterFormalArguments, passagePointB,
        Fin.append_right]
  exact ⟨hWQ, hlogW_split, hlogq, hformal_W, hseg_all⟩

/-! ### 4. General subword truncation derivative and pure-quadrature truncation comparison -/

private lemma isOpen_formalSlowBallB {s p : ℕ} (c : ComplexSpace p) (r r' : ℝ) :
    IsOpen {y : ComplexSpace (s + p) | ‖fun a : Fin s => y (Fin.castAdd p a)‖ < r ∧
      ‖(fun a : Fin p => y (Fin.natAdd s a)) - c‖ < r'} := by
  rw [Set.ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)

private lemma fderiv_eq_eulerB {s p : ℕ} (r : Fin s → ℚ) (f : ComplexSpace (s + p) → ℂ)
    (x V : ComplexSpace (s + p)) (z : ℂ)
    (hV : ∀ i : Fin s, V (Fin.castAdd p i) = (r i : ℂ) * x (Fin.castAdd p i) * z⁻¹)
    (hV' : ∀ i : Fin p, V (Fin.natAdd s i) = 0) :
    fderiv ℂ f x V = z⁻¹ * slowProfileEuler r f x := by
  conv_lhs => rw [pi_eq_sum_univ' V]
  rw [map_sum, Fin.sum_univ_add, slowProfileEuler, Finset.mul_sum]
  simp only [map_smul, smul_eq_mul, hV, hV', zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

private lemma slowWordDegree_cons_step {L : ℕ} (d : Fin L → ℚ) (e : Fin L) {k : ℕ}
    (hek : e.val < k) :
    slowWordDegree d e.val k = d e + slowWordDegree d (e.val + 1) k := by
  unfold slowWordDegree
  have hsplit : ∀ r : Fin L,
      (if e.val ≤ r.val ∧ r.val < k then d r else 0) =
        (if r = e then d e else 0) +
          (if e.val + 1 ≤ r.val ∧ r.val < k then d r else 0) := by
    intro r
    by_cases hre : r = e
    · subst hre
      have hnot : ¬ (r.val + 1 ≤ r.val) := by omega
      simp [hek, hnot]
    · have hval_ne : r.val ≠ e.val := fun h => hre (Fin.ext h)
      by_cases hlt : r.val < k
      · by_cases hle : e.val ≤ r.val
        · have hle1 : e.val + 1 ≤ r.val := by omega
          simp [hle, hlt, hre, hle1]
        · have hle1 : ¬ (e.val + 1 ≤ r.val) := by omega
          simp [hle, hlt, hre, hle1]
      · simp [hlt, hre]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ e]
  simp

private lemma cauchy_truncation_product {J : ℕ} (z_inv : ℂ) (c P_val : ℕ → ℂ) :
    (∑ a ∈ Finset.range J, z_inv ^ a * c a) * (∑ b ∈ Finset.range J, z_inv ^ b * P_val b) =
      (∑ j ∈ Finset.range J, z_inv ^ j * ∑ a ∈ Finset.range (j + 1), c a * P_val (j - a)) +
        ∑ ab ∈ (Finset.range J ×ˢ Finset.range J).filter (fun ab => J ≤ ab.1 + ab.2),
          z_inv ^ (ab.1 + ab.2) * c ab.1 * P_val ab.2 := by
  let S_prod := Finset.range J ×ˢ Finset.range J
  let term : ℕ × ℕ → ℂ := fun ab => z_inv ^ (ab.1 + ab.2) * c ab.1 * P_val ab.2
  have hlhs : (∑ a ∈ Finset.range J, z_inv ^ a * c a) *
      (∑ b ∈ Finset.range J, z_inv ^ b * P_val b) = ∑ ab ∈ S_prod, term ab := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ab _ => ?_
    dsimp [term]
    rw [pow_add]
    ring
  rw [hlhs, ← Finset.sum_filter_add_sum_filter_not S_prod (fun ab => J ≤ ab.1 + ab.2), add_comm]
  congr 1
  have hnot : S_prod.filter (fun ab => ¬ J ≤ ab.1 + ab.2) =
      S_prod.filter (fun ab => ab.1 + ab.2 < J) :=
    Finset.filter_congr fun _ _ => not_le
  rw [hnot]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun ab _ => ⟨ab.1 + ab.2, ab.1⟩) ?_ ?_ ?_ ?_
  · intro ab hab
    rcases Finset.mem_filter.mp hab with ⟨_, hlt⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
    dsimp only
    exact Finset.mem_range.mpr (by omega)
  · intro ab₁ _ ab₂ _ heq
    have h1 : ab₁.1 + ab₁.2 = ab₂.1 + ab₂.2 := congrArg Sigma.fst heq
    have h2 : ab₁.1 = ab₂.1 := by
      have := ( Sigma.mk.inj_iff.mp heq ).2
      exact heq_iff_eq.mp this
    exact Prod.ext h2 (by omega)
  · intro ja hja
    rcases Finset.mem_sigma.mp hja with ⟨hj, ha⟩
    have hj_lt : ja.1 < J := Finset.mem_range.mp hj
    have ha_le : ja.2 ≤ ja.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    refine ⟨(ja.2, ja.1 - ja.2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, by omega⟩
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (by omega)
    · refine Sigma.ext ?_ (heq_of_eq rfl)
      dsimp only
      omega
  · intro ab _
    dsimp [term]
    have hsub : ab.1 + ab.2 - ab.1 = ab.2 := Nat.add_sub_cancel_left ab.1 ab.2
    rw [hsub]
    ring

/-- Derivative of `FormalSlowPrimitives.truncation` along `z` for any consecutive subword
`e.val < k ≤ L` and any constant reference logarithm `ℓq : ℂ`. Public so `WordInner.lean` can reuse
it directly. -/
theorem wordTruncation_hasDerivAt
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (upper : Bool)
    {q₀ R₀ : ℝ} (hq₀ : T.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀)
    (qArg z0 : ℂ) (amp : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (v ℓq : ℂ)
    (hz0 : z0 ∈ T.geometry.domain upper q₀ R₀)
    (hprof : ‖fun i : Fin (S.slow.count + 1) =>
      additiveBFormalArguments T.geometry S upper q₀ R₀ ((qArg, z0, amp), v)
        (Fin.castAdd (1 + S.ordinaryDimension) i)‖ <
      (P.formal L (wordEntries w_word) (wordDegrees w_word)).profileRadius)
    (hord : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      additiveBFormalArguments T.geometry S upper q₀ R₀ ((qArg, z0, amp), v)
        (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ <
      (P.formal L (wordEntries w_word) (wordDegrees w_word)).parameterRadius)
    (e : Fin L) {k : ℕ} (hek : e.val < k) (hkL : k ≤ L) (J : ℕ) :
    let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
    let X : ℂ → AdditiveBSlowArguments S := fun z =>
      additiveBFormalArguments T.geometry S upper q₀ R₀ ((qArg, z, amp), v)
    let ℓ : ℂ → ℂ := T.geometry.logarithm upper q₀ R₀
    let z_inv : ℂ := Complex.exp (-ℓ z0)
    let Δ : ℂ := ℓ z0 - ℓq
    HasDerivAt (fun z => B.truncation e.val k J (X z) (ℓ z) ℓq)
      (z0⁻¹ * Complex.exp ((wordDegrees w_word e : ℂ) * ℓ z0) *
        additiveBSlowPartial T A.formal.coefficient (letterEntry (w_word e)) J upper q₀ R₀
          ((qArg, z0, amp), v) *
        B.truncation (e.val + 1) k J (X z0) (ℓ z0) ℓq -
      z0⁻¹ * Complex.exp ((slowWordDegree (wordDegrees w_word) e.val k : ℂ) * ℓ z0) *
        ∑ ab ∈ (Finset.range J ×ˢ Finset.range J).filter (fun ab => J ≤ ab.1 + ab.2),
          z_inv ^ (ab.1 + ab.2) *
            additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) ab.1 (X z0) *
            (B.polynomial (e.val + 1) k ab.2 (X z0)).eval Δ) z0 := by
  intro B X ℓ z_inv Δ
  let Ser := A.formal.series (wordEntries w_word) (wordDegrees w_word)
  let U : Set (AdditiveBSlowArguments S) :=
    {y | ‖fun a : Fin (S.slow.count + 1) => y (Fin.castAdd (1 + S.ordinaryDimension) a)‖ <
        B.profileRadius ∧
      ‖(fun a : Fin (1 + S.ordinaryDimension) => y (Fin.natAdd (S.slow.count + 1) a)) -
        additiveBSlowCenter S‖ < B.parameterRadius}
  have hUo : IsOpen U := isOpen_formalSlowBallB _ _ _
  let x0 : AdditiveBSlowArguments S := X z0
  have hx0U : x0 ∈ U := ⟨hprof, hord⟩
  have hℓ : HasDerivAt ℓ z0⁻¹ z0 := T.geometry.derivative upper q₀ R₀ z0 hq₀ hR₀ hz0
  let V : AdditiveBSlowArguments S :=
    Fin.append
      (fun i : Fin (S.slow.count + 1) =>
        (additiveSlowWeight S.slow i : ℂ) *
          lateralSlowProfiles T.geometry S.slow upper q₀ R₀ (qArg, z0, amp) i * z0⁻¹)
      (fun _ : Fin (1 + S.ordinaryDimension) => (0 : ℂ))
  have hXd : HasDerivAt X V z0 := by
    rw [hasDerivAt_pi]
    intro m
    refine Fin.addCases (fun i => ?_) (fun i => ?_) m
    · simp only [X, additiveBFormalArguments, Fin.append_left, V]
      by_cases hr0 : (0 : ℚ) < additiveSlowWeight S.slow i
      · have hd := ((hℓ.const_mul ((additiveSlowWeight S.slow i : ℚ) : ℂ)).cexp).const_mul
          (amp (Fin.castAdd _ i))
        simp only [lateralSlowProfiles, hr0, ↓reduceIte]
        exact hd.congr_deriv (by ring)
      · have hd := (((hℓ.sub_const (ℓ qArg)).const_mul
          ((additiveSlowWeight S.slow i : ℚ) : ℂ)).cexp).const_mul (amp (Fin.castAdd _ i))
        simp only [lateralSlowProfiles, hr0, ↓reduceIte]
        exact hd.congr_deriv (by ring)
    · simp only [X, additiveBFormalArguments, Fin.append_right, V]
      exact hasDerivAt_const _ _
  have hVeuler : ∀ f : AdditiveBSlowArguments S → ℂ,
      fderiv ℂ f x0 V = z0⁻¹ * slowProfileEuler (additiveSlowWeight S.slow) f x0 := by
    intro f
    refine fderiv_eq_eulerB (additiveSlowWeight S.slow) f x0 V z0 (fun i => ?_) (fun i => ?_)
    · simp [V, x0, X, additiveBFormalArguments, Fin.append_left]
    · simp [V, Fin.append_right]
  have hUev : ∀ᶠ z in nhds z0, X z ∈ U :=
    hXd.continuousAt.preimage_mem_nhds (hUo.mem_nhds hx0U)
  let D := k - e.val
  let deg_ek : ℂ := (slowWordDegree (wordDegrees w_word) e.val k : ℂ)
  have hterm : ∀ j : ℕ, HasDerivAt
      (fun z => Complex.exp (deg_ek * ℓ z) *
        (Complex.exp (-ℓ z) ^ j * (B.polynomial e.val k j (X z)).eval (ℓ z - ℓq)))
      (z0⁻¹ * Complex.exp (deg_ek * ℓ z0) *
        (z_inv ^ j * (slowWordForcing Ser B.polynomial e k j x0).eval Δ)) z0 := by
    intro j
    have hev : (fun z => Complex.exp (deg_ek * ℓ z) *
        (Complex.exp (-ℓ z) ^ j * (B.polynomial e.val k j (X z)).eval (ℓ z - ℓq))) =ᶠ[nhds z0]
        fun z => Complex.exp ((deg_ek - (j : ℂ)) * ℓ z) *
          ∑ l ∈ Finset.range (D + 1),
            (B.polynomial e.val k j (X z)).coeff l * (ℓ z - ℓq) ^ l := by
      filter_upwards [hUev] with z hz
      have hdeg_z : (B.polynomial e.val k j (X z)).natDegree < D + 1 :=
        Nat.lt_succ_of_le (B.log_degree e.val k j (X z) (le_of_lt hek) hkL hz.1 hz.2)
      rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add,
        Polynomial.eval_eq_sum_range' hdeg_z]
      congr 2
      ring
    have hc_der : ∀ l : ℕ, HasDerivAt (fun z => (B.polynomial e.val k j (X z)).coeff l)
        (z0⁻¹ * slowProfileEuler (additiveSlowWeight S.slow)
          (fun y => (B.polynomial e.val k j y).coeff l) x0) z0 := by
      intro l
      have han := B.analytic e.val k j l (le_of_lt hek) hkL x0 hx0U
      rw [← hVeuler]
      exact han.differentiableAt.hasFDerivAt.comp_hasDerivAt z0 hXd
    have hE_der : HasDerivAt (fun z => Complex.exp ((deg_ek - (j : ℂ)) * ℓ z))
        (Complex.exp ((deg_ek - (j : ℂ)) * ℓ z0) * ((deg_ek - (j : ℂ)) * z0⁻¹)) z0 :=
      (hℓ.const_mul (deg_ek - (j : ℂ))).cexp
    have hT_der : HasDerivAt (fun z => ℓ z - ℓq) z0⁻¹ z0 := hℓ.sub_const ℓq
    have hpoly_der : HasDerivAt
        (fun z => ∑ l ∈ Finset.range (D + 1),
          (B.polynomial e.val k j (X z)).coeff l * (ℓ z - ℓq) ^ l)
        (∑ l ∈ Finset.range (D + 1),
          (z0⁻¹ * slowProfileEuler (additiveSlowWeight S.slow)
              (fun y => (B.polynomial e.val k j y).coeff l) x0 * Δ ^ l +
            z0⁻¹ * (((l + 1 : ℕ) : ℂ) * (B.polynomial e.val k j x0).coeff (l + 1) * Δ ^ l)))
        z0 := by
      have hl_term : ∀ l : ℕ, HasDerivAt
          (fun z => (B.polynomial e.val k j (X z)).coeff l * (ℓ z - ℓq) ^ l)
          (z0⁻¹ * slowProfileEuler (additiveSlowWeight S.slow)
              (fun y => (B.polynomial e.val k j y).coeff l) x0 * Δ ^ l +
            (B.polynomial e.val k j x0).coeff l *
              (if l = 0 then 0 else (l : ℂ) * Δ ^ (l - 1) * z0⁻¹)) z0 := by
        intro l
        rcases l with _ | m
        · simp only [pow_zero, mul_one, ↓reduceIte, mul_zero, add_zero]
          exact hc_der 0
        · have hp := hT_der.pow (m + 1)
          have hm := (hc_der (m + 1)).mul hp
          simpa only [Pi.mul_def, Pi.pow_def, Nat.succ_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel] using hm
      refine (HasDerivAt.fun_sum fun l _ => hl_term l).congr_deriv ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ _ D]
      have hc_top : (B.polynomial e.val k j x0).coeff (D + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (Nat.lt_succ_of_le (B.log_degree e.val k j x0 (le_of_lt hek) hkL hprof hord))
      rw [hc_top, mul_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast; ring
    refine ((hE_der.mul hpoly_der).congr_of_eventuallyEq hev).congr_deriv ?_
    have heq_l : ∀ l ∈ Finset.range (D + 1),
        (deg_ek - (j : ℂ)) * (B.polynomial e.val k j x0).coeff l +
          slowProfileEuler (additiveSlowWeight S.slow)
            (fun y => (B.polynomial e.val k j y).coeff l) x0 +
          ((l + 1 : ℕ) : ℂ) * (B.polynomial e.val k j x0).coeff (l + 1) =
        (slowWordForcing Ser B.polynomial e k j x0).coeff l :=
      fun l _ => B.equation e k j l x0 hek hkL hprof hord
    have hforc_deg : (slowWordForcing Ser B.polynomial e k j x0).natDegree < D + 1 := by
      unfold slowWordForcing
      refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le _ _ |>.trans ?_)
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun a _ => ?_⟩
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((B.log_degree (e.val + 1) k (j - a) x0 hek hkL hprof hord).trans (by omega))
    have hexp_split : Complex.exp ((deg_ek - (j : ℂ)) * ℓ z0) =
        Complex.exp (deg_ek * ℓ z0) * z_inv ^ j := by
      dsimp [z_inv]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; ring
    rw [Polynomial.eval_eq_sum_range' hforc_deg, hexp_split]
    have hcomb : Complex.exp (deg_ek * ℓ z0) * z_inv ^ j * ((deg_ek - (j : ℂ)) * z0⁻¹) *
          (∑ l ∈ Finset.range (D + 1), (B.polynomial e.val k j x0).coeff l * Δ ^ l) +
        Complex.exp (deg_ek * ℓ z0) * z_inv ^ j *
          (∑ l ∈ Finset.range (D + 1),
            (z0⁻¹ * slowProfileEuler (additiveSlowWeight S.slow)
                (fun y => (B.polynomial e.val k j y).coeff l) x0 * Δ ^ l +
              z0⁻¹ * (((l + 1 : ℕ) : ℂ) * (B.polynomial e.val k j x0).coeff (l + 1) * Δ ^ l))) =
        z0⁻¹ * Complex.exp (deg_ek * ℓ z0) *
          (z_inv ^ j * ∑ l ∈ Finset.range (D + 1),
            ((deg_ek - (j : ℂ)) * (B.polynomial e.val k j x0).coeff l +
              slowProfileEuler (additiveSlowWeight S.slow)
                (fun y => (B.polynomial e.val k j y).coeff l) x0 +
              ((l + 1 : ℕ) : ℂ) * (B.polynomial e.val k j x0).coeff (l + 1)) * Δ ^ l) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    change Complex.exp (deg_ek * ℓ z0) * z_inv ^ j * ((deg_ek - (j : ℂ)) * z0⁻¹) *
          (∑ l ∈ Finset.range (D + 1), (B.polynomial e.val k j x0).coeff l * Δ ^ l) +
        Complex.exp (deg_ek * ℓ z0) * z_inv ^ j *
          (∑ l ∈ Finset.range (D + 1),
            (z0⁻¹ * slowProfileEuler (additiveSlowWeight S.slow)
                (fun y => (B.polynomial e.val k j y).coeff l) x0 * Δ ^ l +
              z0⁻¹ * (((l + 1 : ℕ) : ℂ) * (B.polynomial e.val k j x0).coeff (l + 1) * Δ ^ l))) = _
    rw [hcomb]
    congr 2
    exact Finset.sum_congr rfl fun l hl => by rw [heq_l l hl]
  have hsum := HasDerivAt.fun_sum (u := Finset.range J) (fun j _ => hterm j)
  have hfn_eq : (fun z => B.truncation e.val k J (X z) (ℓ z) ℓq) =
      fun z => ∑ j ∈ Finset.range J, Complex.exp (deg_ek * ℓ z) *
        (Complex.exp (-ℓ z) ^ j * (B.polynomial e.val k j (X z)).eval (ℓ z - ℓq)) := by
    ext z
    unfold FormalSlowPrimitives.truncation
    rw [Finset.mul_sum]
    rfl
  rw [hfn_eq]
  refine hsum.congr_deriv ?_
  rw [← Finset.mul_sum]
  have hforc_eval : ∀ j : ℕ, (slowWordForcing Ser B.polynomial e k j x0).eval Δ =
      ∑ a ∈ Finset.range (j + 1),
        additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) a x0 *
          (B.polynomial (e.val + 1) k (j - a) x0).eval Δ := by
    intro j
    unfold slowWordForcing
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Ser, AdditiveBFormalCoefficients.series, wordEntries]
  simp_rw [hforc_eval]
  have hcau := cauchy_truncation_product (J := J) z_inv
    (fun a => additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) a x0)
    (fun b => (B.polynomial (e.val + 1) k b x0).eval Δ)
  have hdeg_step := slowWordDegree_cons_step (wordDegrees w_word) e hek
  have hexp_deg : Complex.exp (deg_ek * ℓ z0) =
      Complex.exp ((wordDegrees w_word e : ℂ) * ℓ z0) *
        Complex.exp ((slowWordDegree (wordDegrees w_word) (e.val + 1) k : ℂ) * ℓ z0) := by
    dsimp [deg_ek]
    rw [hdeg_step]
    push_cast
    rw [add_mul, Complex.exp_add]
  have hpart : additiveBSlowPartial T A.formal.coefficient (letterEntry (w_word e)) J
      upper q₀ R₀ ((qArg, z0, amp), v) =
      ∑ a ∈ Finset.range J,
        z_inv ^ a * additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) a x0 := rfl
  have htrunc_next : B.truncation (e.val + 1) k J x0 (ℓ z0) ℓq =
      Complex.exp ((slowWordDegree (wordDegrees w_word) (e.val + 1) k : ℂ) * ℓ z0) *
        ∑ b ∈ Finset.range J, z_inv ^ b * (B.polynomial (e.val + 1) k b x0).eval Δ := rfl
  rw [hpart, htrunc_next]
  have hlin : ∑ j ∈ Finset.range J,
      z_inv ^ j * ∑ a ∈ Finset.range (j + 1),
        additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) a x0 *
          (B.polynomial (e.val + 1) k (j - a) x0).eval Δ =
      (∑ a ∈ Finset.range J,
          z_inv ^ a * additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) a x0) *
        (∑ b ∈ Finset.range J, z_inv ^ b * (B.polynomial (e.val + 1) k b x0).eval Δ) -
      ∑ ab ∈ (Finset.range J ×ˢ Finset.range J).filter (fun ab => J ≤ ab.1 + ab.2),
        z_inv ^ (ab.1 + ab.2) *
          additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) ab.1 x0 *
          (B.polynomial (e.val + 1) k ab.2 x0).eval Δ := eq_sub_of_add_eq hcau.symm
  rw [hlin, mul_sub]
  congr 1
  rw [hexp_deg]
  ring

/-- Polynomial-times-exponential absorption: `x ^ N * exp (-δ * x) ≤ N! * (2 / δ) ^ N * exp (-δ / 2 * x)`
for all `0 ≤ x` and `0 < δ`. -/
theorem pow_mul_exp_neg_le {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (N : ℕ) :
    x ^ N * Real.exp (-(δ * x)) ≤
      (N.factorial : ℝ) * (2 / δ) ^ N * Real.exp (-(δ / 2 * x)) := by
  have hy0 : 0 ≤ δ / 2 * x := by positivity
  have hterm : (δ / 2 * x) ^ N / (N.factorial : ℝ) ≤ Real.exp (δ / 2 * x) := by
    have hs := Real.sum_le_exp_of_nonneg hy0 (N + 1)
    have hle := Finset.single_le_sum (f := fun i => (δ / 2 * x) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))
    exact hle.trans hs
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have h1 : (δ / 2) ^ N * x ^ N ≤ (N.factorial : ℝ) * Real.exp (δ / 2 * x) := by
    rw [← mul_pow]
    exact ((div_le_iff₀ hfac_pos).mp hterm).trans_eq (mul_comm _ _)
  have h2 : x ^ N ≤ (N.factorial : ℝ) * (2 / δ) ^ N * Real.exp (δ / 2 * x) := by
    have hd_pos : 0 < (δ / 2) ^ N := pow_pos (half_pos hδ) N
    have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (by positivity : 0 ≤ 2 / δ) N)
    have hcancel : (2 / δ) ^ N * ((δ / 2) ^ N * x ^ N) = x ^ N := by
      rw [← mul_assoc, ← mul_pow, show (2 / δ) * (δ / 2) = 1 by field_simp, one_pow, one_mul]
    rw [hcancel] at hmul
    linarith
  calc x ^ N * Real.exp (-(δ * x))
      ≤ ((N.factorial : ℝ) * (2 / δ) ^ N * Real.exp (δ / 2 * x)) * Real.exp (-(δ * x)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (N.factorial : ℝ) * (2 / δ) ^ N * (Real.exp (δ / 2 * x) * Real.exp (-(δ * x))) := by ring
    _ = (N.factorial : ℝ) * (2 / δ) ^ N * Real.exp (-(δ / 2 * x)) := by
        rw [← Real.exp_add]
        congr 2; ring

/-- Factorial-power Gevrey step: when `0 < w`, `1 ≤ K`, `(J : ℝ) ≤ p * w`, and `2 * K * p ≤ 1 / 8`,
for every `n` with `J ≤ n` and `n < 2 * J`,
`K ^ n * n! * w ^ (-n) ≤ (1 / 8) ^ J`. -/
theorem gevrey_conv_term_le {K p w : ℝ} {J n : ℕ} (hw : 0 < w) (hK : 1 ≤ K) (hp : 0 < p)
    (hpK : 2 * K * p ≤ 1 / 8) (hJ : (J : ℝ) ≤ p * w) (hn1 : J ≤ n) (hn2 : n < 2 * J) :
    K ^ n * (n.factorial : ℝ) * (w ^ n)⁻¹ ≤ (1 / 8 : ℝ) ^ J := by
  have hn_le : (n : ℝ) ≤ 2 * p * w := by
    have h1 : (n : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hn2.le
    nlinarith
  have hnw : (n : ℝ) / w ≤ 2 * p := (div_le_iff₀ hw).mpr hn_le
  have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc K ^ n * (n.factorial : ℝ) * (w ^ n)⁻¹
      ≤ K ^ n * (n : ℝ) ^ n * (w ^ n)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac (pow_nonneg (zero_le_one.trans hK) n))
          (inv_nonneg.mpr (pow_nonneg hw.le n))
    _ = (K * ((n : ℝ) / w)) ^ n := by rw [div_eq_mul_inv, mul_pow, mul_pow, inv_pow]; ring
    _ ≤ (2 * K * p) ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        have := mul_le_mul_of_nonneg_left hnw (zero_le_one.trans hK)
        linarith
    _ ≤ (1 / 8 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hpK n
    _ ≤ (1 / 8 : ℝ) ^ J := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn1

/-- Uniform mean-value quadrature bound along the whole segment `[z₀, z₁]`. -/
theorem segment_quadrature_bound_on_segment {z₀ z₁ : ℂ} {E E' : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt E (E' (z₀ + (t : ℂ) * (z₁ - z₀))) (z₀ + (t : ℂ) * (z₁ - z₀)))
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖E' (z₀ + (t : ℂ) * (z₁ - z₀))‖ ≤ M) :
    ∀ s ∈ Icc (0 : ℝ) 1, ‖E (z₀ + (s : ℂ) * (z₁ - z₀))‖ ≤ ‖E z₀‖ + M * ‖z₁ - z₀‖ := by
  intro s hs
  let g : ℝ → ℂ := fun t => E (z₀ + (t : ℂ) * (z₁ - z₀))
  have hg_der : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g ((z₁ - z₀) * E' (z₀ + (t : ℂ) * (z₁ - z₀))) (Icc 0 1) t := by
    intro t ht
    have ht_c : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hseg : HasDerivAt (fun u : ℝ => z₀ + (u : ℂ) * (z₁ - z₀)) (z₁ - z₀) t := by
      simpa using (ht_c.mul_const (z₁ - z₀)).const_add z₀
    exact (((hder t ht).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hseg).hasDerivWithinAt
  have hg_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(z₁ - z₀) * E' (z₀ + (t : ℂ) * (z₁ - z₀))‖ ≤ M * ‖z₁ - z₀‖ := by
    intro t ht
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd t ht) (norm_nonneg _)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_der hg_bd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) hs
  have hg0 : g 0 = E z₀ := by simp [g]
  rw [hg0, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmvt
  have hle : M * ‖z₁ - z₀‖ * s ≤ M * ‖z₁ - z₀‖ := by
    calc M * ‖z₁ - z₀‖ * s ≤ M * ‖z₁ - z₀‖ * 1 :=
          mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hM (norm_nonneg _))
      _ = M * ‖z₁ - z₀‖ := mul_one _
  calc ‖E (z₀ + (s : ℂ) * (z₁ - z₀))‖
      = ‖E z₀ + (g s - E z₀)‖ := by dsimp [g]; congr 1; ring
    _ ≤ ‖E z₀‖ + ‖g s - E z₀‖ := norm_add_le _ _
    _ ≤ ‖E z₀‖ + M * ‖z₁ - z₀‖ := add_le_add le_rfl (hmvt.trans hle)

/-- Mean-value quadrature bound along `[z₀, z₁]` for a holomorphic error function `E : ℂ → ℂ`. -/
theorem segment_quadrature_bound {z₀ z₁ : ℂ} {E E' : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt E (E' (z₀ + (t : ℂ) * (z₁ - z₀))) (z₀ + (t : ℂ) * (z₁ - z₀)))
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖E' (z₀ + (t : ℂ) * (z₁ - z₀))‖ ≤ M) :
    ‖E z₁‖ ≤ ‖E z₀‖ + M * ‖z₁ - z₀‖ := by
  have h1 := segment_quadrature_bound_on_segment hM hder hbd 1 ⟨zero_le_one, le_rfl⟩
  simpa using h1

/-- Evaluation bound for a polynomial of degree `≤ D` from a coefficient-sum bound. -/
theorem eval_norm_le_sum_coeff_mul_pow (P : ℂ[X]) (D : ℕ) (hdeg : P.natDegree ≤ D) (Δ : ℂ) :
    ‖P.eval Δ‖ ≤ (∑ l ∈ Finset.range (D + 1), ‖P.coeff l‖) * (1 + ‖Δ‖) ^ D := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  calc ‖∑ l ∈ Finset.range (D + 1), P.coeff l * Δ ^ l‖
      ≤ ∑ l ∈ Finset.range (D + 1), ‖P.coeff l * Δ ^ l‖ := norm_sum_le _ _
    _ = ∑ l ∈ Finset.range (D + 1), ‖P.coeff l‖ * ‖Δ‖ ^ l := by
        refine Finset.sum_congr rfl fun l _ => by rw [norm_mul, norm_pow]
    _ ≤ ∑ l ∈ Finset.range (D + 1), ‖P.coeff l‖ * (1 + ‖Δ‖) ^ D := by
        refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hl_le : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        calc ‖Δ‖ ^ l ≤ (1 + ‖Δ‖) ^ l := pow_le_pow_left₀ (norm_nonneg _) (by linarith) l
          _ ≤ (1 + ‖Δ‖) ^ D := pow_le_pow_right₀ (by linarith [norm_nonneg Δ]) hl_le
    _ = (∑ l ∈ Finset.range (D + 1), ‖P.coeff l‖) * (1 + ‖Δ‖) ^ D := (Finset.sum_mul _ _ _).symm

/-- Natural-exponent norm bound for `Complex.exp ((c : ℂ) * Complex.log z)` when `1 ≤ ‖z‖ ≤ M`. -/
theorem norm_exp_rat_log_le_pow (c : ℚ) {z : ℂ} {M : ℝ} (hz1 : 1 ≤ ‖z‖) (hzM : ‖z‖ ≤ M) :
    ‖Complex.exp (((c : ℚ) : ℂ) * Complex.log z)‖ ≤ M ^ ⌈|((c : ℚ) : ℝ)|⌉₊ := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
  have hM1 : 1 ≤ M := hz1.trans hzM
  rw [Complex.norm_exp]
  have hre : (((c : ℚ) : ℂ) * Complex.log z).re = ((c : ℚ) : ℝ) * Real.log ‖z‖ := by
    simp [Complex.mul_re, Complex.log_re, Complex.ratCast_re, Complex.ratCast_im]
  rw [hre]
  have hlog0 : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz1
  have hlogM : Real.log ‖z‖ ≤ Real.log M := Real.log_le_log hz_pos hzM
  have hprod : ((c : ℚ) : ℝ) * Real.log ‖z‖ ≤ (⌈|((c : ℚ) : ℝ)|⌉₊ : ℝ) * Real.log M := by
    calc ((c : ℚ) : ℝ) * Real.log ‖z‖
        ≤ |((c : ℚ) : ℝ)| * Real.log ‖z‖ := mul_le_mul_of_nonneg_right (le_abs_self _) hlog0
      _ ≤ (⌈|((c : ℚ) : ℝ)|⌉₊ : ℝ) * Real.log M :=
          mul_le_mul (Nat.le_ceil _) hlogM hlog0 (Nat.cast_nonneg _)
  calc Real.exp (((c : ℚ) : ℝ) * Real.log ‖z‖)
      ≤ Real.exp ((⌈|((c : ℚ) : ℝ)|⌉₊ : ℝ) * Real.log M) := Real.exp_le_exp.mpr hprod
    _ = M ^ ⌈|((c : ℚ) : ℝ)|⌉₊ := by
        rw [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le zero_lt_one hM1)]


/-! ### 5. Anchor tail comparison, backward quadrature induction, and `isAtomic_wordFundamental_outer` -/

/-- Diagonal evaluation of `FormalSlowPrimitives.truncation` for `1 ≤ J` and `i ≤ length`. -/
theorem truncation_diag_eq_one {S_list : SlowProfileList} {p length : ℕ}
    {Ser : AdditiveSlowSeries S_list p length} (B : FormalSlowPrimitives Ser)
    {i J : ℕ} (hi : i ≤ length) (hJ : 1 ≤ J)
    (x : ComplexSpace (S_list.count + 1 + p)) (logW logQ : ℂ) :
    B.truncation i i J x logW logQ = 1 := by
  unfold FormalSlowPrimitives.truncation
  have hdeg0 : slowWordDegree Ser.degree i i = 0 := by
    unfold slowWordDegree
    refine Finset.sum_eq_zero fun r _ => ?_
    have : ¬ (i ≤ r.val ∧ r.val < i) := by omega
    simp [this]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
  rw [hdeg0, Rat.cast_zero, zero_mul, Complex.exp_zero, one_mul, Finset.sum_range_succ']
  have h0 : B.polynomial i i 0 x = 1 := by simpa using B.empty_word i 0 x hi
  have htail : ∑ s ∈ Finset.range m,
      Complex.exp (-logW) ^ (s + 1) * (B.polynomial i i (s + 1) x).eval (logW - logQ) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    have hs : B.polynomial i i (s + 1) x = 0 := by
      simpa [Nat.succ_ne_zero] using B.empty_word i (s + 1) x hi
    simp [hs]
  rw [htail, h0]
  simp

/-- Superdiagonal matrix-product extraction for `i < k`. -/
theorem superdiagMatrix_mul_apply_of_lt {L : ℕ} (a : Fin L → ℂ → ℂ) (z : ℂ)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) {i k : Fin (L + 1)} (hik : i < k) :
    (superdiagMatrix a z * M) i k =
      a ⟨i.val, by omega⟩ z * M ⟨i.val + 1, by omega⟩ k := by
  let e : Fin L := ⟨i.val, by omega⟩
  let i' : Fin (L + 1) := ⟨i.val + 1, by omega⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i']
  · have hi_eq : i = Fin.castSucc e := Fin.ext rfl
    have hi'_eq : i' = Fin.succ e := Fin.ext rfl
    have h_eq : superdiagMatrix a z i i' = a e z := by
      rw [hi_eq, hi'_eq]
      exact superdiagMatrix_apply_eq a z e
    rw [h_eq]
  · intro m _ hm
    have hne : i.val + 1 ≠ m.val := fun h => hm (Fin.ext h.symm)
    rw [superdiagMatrix_eq_zero_of_ne a z hne, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ i') hmem

/-- Base-`1/2` power bounded by `Real.exp (-((m : ℝ) / 2))`. -/
theorem half_pow_le_exp_neg (m : ℕ) :
    (1 / 2 : ℝ) ^ m ≤ Real.exp (-((m : ℝ) / 2)) := by
  have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := b_exp_le_two (by norm_num)
  have h12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left hexp2 (inv_nonneg.mpr hpos.le)
    rwa [inv_mul_cancel₀ hpos.ne'] at this
  calc (1 / 2 : ℝ) ^ m
      ≤ (Real.exp (-(1 / 2 : ℝ))) ^ m := pow_le_pow_left₀ (by norm_num) h12 m
    _ = Real.exp (-((m : ℝ) / 2)) := by
        rw [← Real.exp_nat_mul]
        congr 1; ring

theorem sq_mul_inv_eight_pow_le_half_pow (J : ℕ) :
    (J : ℝ) * (J : ℝ) * (1 / 8 : ℝ) ^ J ≤ (1 / 2 : ℝ) ^ J := by
  have hJ2 : (J : ℝ) ≤ (2 : ℝ) ^ J := (by exact_mod_cast Nat.lt_two_pow_self : (J : ℝ) < 2 ^ J).le
  calc (J : ℝ) * (J : ℝ) * (1 / 8 : ℝ) ^ J
      ≤ (2 : ℝ) ^ J * (2 : ℝ) ^ J * (1 / 8 : ℝ) ^ J := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hJ2 hJ2 (Nat.cast_nonneg J) (by positivity)
    _ = ((2 : ℝ) * 2 * (1 / 8)) ^ J := by rw [← mul_pow, ← mul_pow]
    _ = (1 / 2 : ℝ) ^ J := by norm_num

theorem factorial_mul_le_factorial_add (a b : ℕ) :
    (a.factorial : ℝ) * (b.factorial : ℝ) ≤ ((a + b).factorial : ℝ) := by
  have hnat : a.factorial * b.factorial ≤ (a + b).factorial := by
    induction b with
    | zero => simp
    | succ b ih =>
        rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ]
        calc a.factorial * ((b + 1) * b.factorial)
            = (b + 1) * (a.factorial * b.factorial) := by ring
          _ ≤ (a + b + 1) * (a + b).factorial := Nat.mul_le_mul (by omega) ih
  exact_mod_cast hnat

theorem factorial_add_le_pow_mul_fact_mul_fact (m b : ℕ) :
    ((m + b).factorial : ℝ) ≤ ((2 ^ b : ℝ) ^ (m + 1)) * (m.factorial : ℝ) * (b.factorial : ℝ) := by
  have hnat : (m + b).factorial ≤ (m + 1) ^ b * m.factorial * b.factorial := by
    induction b with
    | zero => simp
    | succ b ih =>
        rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
        have hstep : m + b + 1 ≤ (m + 1) * (b + 1) := by nlinarith
        calc (m + b + 1) * (m + b).factorial
            ≤ ((m + 1) * (b + 1)) * ((m + 1) ^ b * m.factorial * b.factorial) :=
              Nat.mul_le_mul hstep ih
          _ = (m + 1) ^ b * (m + 1) * m.factorial * ((b + 1) * b.factorial) := by ring
  have hm2 : (m + 1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    have : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    exact_mod_cast this.le
  have hpow : ((m + 1 : ℝ) ^ b) ≤ ((2 ^ b : ℝ) ^ (m + 1)) := by
    calc (m + 1 : ℝ) ^ b
        ≤ ((2 : ℝ) ^ (m + 1)) ^ b := pow_le_pow_left₀ (by positivity) hm2 b
      _ = (2 : ℝ) ^ ((m + 1) * b) := (pow_mul 2 (m + 1) b).symm
      _ = (2 : ℝ) ^ (b * (m + 1)) := by rw [mul_comm]
      _ = ((2 : ℝ) ^ b) ^ (m + 1) := pow_mul 2 b (m + 1)
  have hreal : ((m + b).factorial : ℝ) ≤ (m + 1 : ℝ) ^ b * (m.factorial : ℝ) * (b.factorial : ℝ) := by
    exact_mod_cast hnat
  exact hreal.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

private lemma norm_complex_log_le_abs_add_four (z : ℂ) :
    ‖Complex.log z‖ ≤ |Real.log ‖z‖| + 4 := by
  calc ‖Complex.log z‖
      = ‖((Complex.log z).re : ℂ) + ((Complex.log z).im : ℂ) * Complex.I‖ := by
          rw [Complex.re_add_im]
    _ ≤ ‖((Complex.log z).re : ℂ)‖ + ‖((Complex.log z).im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.log ‖z‖| + |z.arg| := by
          rw [Complex.log_re, Complex.log_im, Complex.norm_real, Real.norm_eq_abs,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    _ ≤ |Real.log ‖z‖| + 4 := by linarith [Complex.abs_arg_le_pi z, Real.pi_le_four]

theorem one_add_norm_log_sub_le {z q Q : ℂ} (hz1 : 1 ≤ ‖z‖) (hzQ : ‖z‖ ≤ 10 * ‖Q‖)
    (hq1 : 1 ≤ ‖q‖) (hqQ : ‖q‖ ≤ ‖Q‖) :
    1 + ‖Complex.log z - Complex.log q‖ ≤ 20 * ‖Q‖ := by
  have hQ1 : 1 ≤ ‖Q‖ := hq1.trans hqQ
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
  have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le zero_lt_one hq1
  have hlogz : |Real.log ‖z‖| ≤ 10 * ‖Q‖ := by
    rw [abs_of_nonneg (Real.log_nonneg hz1)]
    linarith [Real.log_le_sub_one_of_pos hz_pos]
  have hlogq : |Real.log ‖q‖| ≤ ‖Q‖ := by
    rw [abs_of_nonneg (Real.log_nonneg hq1)]
    linarith [Real.log_le_sub_one_of_pos hq_pos]
  have h1 := norm_complex_log_le_abs_add_four z
  have h2 := norm_complex_log_le_abs_add_four q
  have htri : ‖Complex.log z - Complex.log q‖ ≤ ‖Complex.log z‖ + ‖Complex.log q‖ :=
    norm_sub_le _ _
  linarith

theorem norm_log_near_one_le_five {u : ℂ} (hu : ‖u - 1‖ < 1 / 8) :
    ‖Complex.log u‖ ≤ 5 := by
  have h1 : |‖u‖ - 1| ≤ ‖u - 1‖ := by simpa using abs_norm_sub_norm_le u (1 : ℂ)
  have hbds := abs_le.mp (h1.trans hu.le)
  have hu_pos : 0 < ‖u‖ := by linarith
  have hup : Real.log ‖u‖ ≤ 1 / 4 := by linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hlow_inv : 1 - ‖u‖⁻¹ ≤ Real.log ‖u‖ := Real.one_sub_inv_le_log_of_pos hu_pos
  have hinv_le : ‖u‖⁻¹ ≤ 8 / 7 := by
    rw [inv_le_comm₀ hu_pos (by norm_num : (0 : ℝ) < 8 / 7)]
    linarith
  have habs : |Real.log ‖u‖| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [norm_complex_log_le_abs_add_four u]

theorem norm_sum_range_sub_le_Ico {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (J₁ J₂ : ℕ) :
    ‖(∑ j ∈ Finset.range J₁, f j) - ∑ j ∈ Finset.range J₂, f j‖ ≤
      ∑ j ∈ Finset.Ico (min J₁ J₂) (max J₁ J₂), ‖f j‖ := by
  rcases le_total J₁ J₂ with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, ← Finset.sum_range_add_sum_Ico f hle]
    have hsub : (∑ j ∈ Finset.range J₁, f j) -
        ((∑ j ∈ Finset.range J₁, f j) + ∑ j ∈ Finset.Ico J₁ J₂, f j) =
        -(∑ j ∈ Finset.Ico J₁ J₂, f j) := by abel
    rw [hsub, norm_neg]
    exact norm_sum_le _ _
  · rw [min_eq_right hle, max_eq_left hle, ← Finset.sum_range_add_sum_Ico f hle]
    have hsub : ((∑ j ∈ Finset.range J₂, f j) + ∑ j ∈ Finset.Ico J₂ J₁, f j) -
        (∑ j ∈ Finset.range J₂, f j) =
        ∑ j ∈ Finset.Ico J₂ J₁, f j := by abel
    rw [hsub]
    exact norm_sum_le _ _

private lemma geom_sum_half_le_two_local (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h := geom_sum_mul (1 / 2 : ℝ) J
  have hn : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
  linarith

/-- Anchor tail discrepancy at `z = (R : ℂ)` between `wordAnchorMatrix` (truncated at
`max 1 ⌊ε * R⌋₊`) and `B.truncation` at order `J`. -/
theorem wordAnchor_truncation_diff_le
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {n L : ℕ}
    (upper : Bool) (w_word : Fin L → DriftLetter S n)
    {R : ℝ} {q Q : ℂ} {y : AdditiveBBoundedPoint S} {v : ℂ} {ε : ℝ}
    (hq1 : 1 ≤ ‖q‖) (hqQ : ‖q‖ ≤ ‖Q‖) (hQ32 : 32 < ‖Q‖)
    (hR1 : ‖Q‖ ≤ 4 * 2 * R) (hR2 : R ≤ 4 * 2 * ‖Q‖)
    (hprof : ‖fun a : Fin (S.slow.count + 1) =>
      additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R) (passagePointB S q Q (R : ℂ) y v)
        (Fin.castAdd (1 + S.ordinaryDimension) a)‖ <
      (P.formal L (wordEntries w_word) (wordDegrees w_word)).profileRadius)
    (hord : ‖(fun a : Fin (1 + S.ordinaryDimension) =>
      additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R) (passagePointB S q Q (R : ℂ) y v)
        (Fin.natAdd (S.slow.count + 1) a)) - additiveBSlowCenter S‖ <
      (P.formal L (wordEntries w_word) (wordDegrees w_word)).parameterRadius)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / (16 * max 1 (P.formal L (wordEntries w_word) (wordDegrees w_word)).constant))
    {prop : ℝ} (hprop_pos : 0 < prop)
    (hprop_le : prop ≤
      1 / (128 * max 1 (P.formal L (wordEntries w_word) (wordDegrees w_word)).constant))
    (hQ_big : max (16 / ε)
      (128 * max 1 (P.formal L (wordEntries w_word) (wordDegrees w_word)).constant) < ‖Q‖)
    {J : ℕ} (hJ1 : prop * ‖Q‖ ≤ 2 * (J : ℝ)) (hJ2 : (J : ℝ) ≤ prop * ‖Q‖)
    {i k : Fin (L + 1)} (hik : i ≤ k) :
    let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
    let X_R := additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R)
      (passagePointB S q Q (R : ℂ) y v)
    let M_deg := ⌈|((slowWordDegree (wordDegrees w_word) i.val k.val : ℚ) : ℝ)|⌉₊
    ‖wordAnchorMatrix P upper R q Q y v w_word ε i k -
        B.truncation i.val k.val J X_R (Complex.log (R : ℂ)) (Complex.log q)‖ ≤
      (8 * max 1 B.constant * 10 ^ M_deg * 20 ^ L) *
        ‖Q‖ ^ (M_deg + L + 1) * Real.exp (-((min (ε / 16) (prop / 2) / 2) * ‖Q‖)) := by
  intro B X_R M_deg
  let K_B : ℝ := max 1 B.constant
  have hKB1 : 1 ≤ K_B := le_max_left 1 _
  have hKB_pos : 0 < K_B := lt_of_lt_of_le zero_lt_one hKB1
  have hQ_pos : 0 < ‖Q‖ := by linarith
  have hQ1 : 1 ≤ ‖Q‖ := by linarith
  have hR_ge4 : 4 < R := by linarith
  have hR_pos : 0 < R := by linarith
  have hR_norm : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
  have hJ_pos : 1 ≤ J := by
    by_contra h0
    have hJ0 : J = 0 := by omega
    subst hJ0
    have : 0 < prop * ‖Q‖ := mul_pos hprop_pos hQ_pos
    simp only [Nat.cast_zero, mul_zero] at hJ1
    linarith
  rcases eq_or_lt_of_le hik with rfl | hik_lt
  · have hanc1 : wordAnchorMatrix P upper R q Q y v w_word ε i i = 1 :=
      (wordAnchorMatrix_unitUpperTriangular P upper R q Q y v w_word ε).1 i
    have htr1 : B.truncation i.val i.val J X_R (Complex.log (R : ℂ)) (Complex.log q) = 1 :=
      truncation_diag_eq_one B (Nat.le_of_lt_succ i.isLt) hJ_pos X_R _ _
    rw [hanc1, htr1, sub_self, norm_zero]
    positivity
  · have hne : i ≠ k := ne_of_lt hik_lt
    have hnotlt : ¬ (k < i) := not_lt.mpr hik
    let J_anch : ℕ := max 1 ⌊ε * R⌋₊
    have hanc_eq : wordAnchorMatrix P upper R q Q y v w_word ε i k =
        B.truncation i.val k.val J_anch X_R (Complex.log (R : ℂ)) (Complex.log q) := by
      simp [wordAnchorMatrix, hne, hnotlt, B, X_R, J_anch]
    rw [hanc_eq]
    unfold FormalSlowPrimitives.truncation
    rw [← mul_sub, norm_mul]
    have hR1_lo : 1 ≤ ‖(R : ℂ)‖ := by rw [hR_norm]; linarith
    have hR10_hi : ‖(R : ℂ)‖ ≤ 10 * ‖Q‖ := by rw [hR_norm]; linarith
    have hexp_deg : ‖Complex.exp ((slowWordDegree (wordDegrees w_word) i.val k.val : ℂ) *
        Complex.log (R : ℂ))‖ ≤ (10 * ‖Q‖) ^ M_deg :=
      norm_exp_rat_log_le_pow _ hR1_lo hR10_hi
    have hlog_bd : 1 + ‖Complex.log (R : ℂ) - Complex.log q‖ ≤ 20 * ‖Q‖ :=
      one_add_norm_log_sub_le hR1_lo hR10_hi hq1 hqQ
    have hQ_eps : 16 / ε < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQ_big
    have hQ_KB : 128 * K_B < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hQ_big
    have hR_KB : 16 * K_B ≤ R := by linarith
    have hεR_ge2 : 2 ≤ ε * R := by
      have h1 : 16 < ε * ‖Q‖ := by linarith [(div_lt_iff₀ hε_pos).mp hQ_eps]
      have h2 : ε * ‖Q‖ ≤ 8 * (ε * R) := by nlinarith
      linarith
    have hJanch_lo : (ε / 16) * ‖Q‖ ≤ (J_anch : ℝ) := by
      have hfl : ε * R - 1 ≤ (⌊ε * R⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (ε * R)]
      have hhalf : (ε / 2) * R ≤ ε * R - 1 := by linarith
      have hle_max : (⌊ε * R⌋₊ : ℝ) ≤ (J_anch : ℝ) := by exact_mod_cast le_max_right 1 ⌊ε * R⌋₊
      have hQR : (ε / 16) * ‖Q‖ ≤ (ε / 2) * R := by nlinarith
      linarith
    have hJanch_hi : (J_anch : ℝ) ≤ R / (16 * K_B) := by
      have h1 : (1 : ℝ) ≤ R / (16 * K_B) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have h2 : (⌊ε * R⌋₊ : ℝ) ≤ ε * R := Nat.floor_le (by positivity)
      have h3 : ε * R ≤ R / (16 * K_B) := by
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hε_le) hR_pos.le
        linarith
      have hcast : (J_anch : ℝ) = max (1 : ℝ) (⌊ε * R⌋₊ : ℝ) := by simp [J_anch]
      rw [hcast]
      exact max_le h1 (h2.trans h3)
    have hJ_lo : (prop / 2) * ‖Q‖ ≤ (J : ℝ) := by linarith
    have hJ_hi : (J : ℝ) ≤ R / (16 * K_B) := by
      have h1 : prop ≤ 1 / (128 * K_B) := hprop_le
      have h2 : prop * ‖Q‖ ≤ (1 / (128 * K_B)) * (8 * R) := by
        calc prop * ‖Q‖ ≤ (1 / (128 * K_B)) * ‖Q‖ := mul_le_mul_of_nonneg_right h1 hQ_pos.le
          _ ≤ (1 / (128 * K_B)) * (8 * R) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : (1 / (128 * K_B)) * (8 * R) = R / (16 * K_B) := by ring
      linarith
    let J_min := min J_anch J
    let J_max := max J_anch J
    have hJmax_hi : (J_max : ℝ) ≤ R / (16 * K_B) := by
      have hcast : (J_max : ℝ) = max (J_anch : ℝ) (J : ℝ) := by simp [J_max]
      rw [hcast]
      exact max_le hJanch_hi hJ_hi
    have hJmax_R : (J_max : ℝ) ≤ R :=
      hJmax_hi.trans ((div_le_self hR_pos.le (by linarith : 1 ≤ 16 * K_B)))
    have hJmin_lo : min (ε / 16) (prop / 2) * ‖Q‖ ≤ (J_min : ℝ) := by
      have hcast : (J_min : ℝ) = min (J_anch : ℝ) (J : ℝ) := by simp [J_min]
      rw [hcast]
      refine le_min ?_ ?_
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hQ_pos.le).trans hJanch_lo
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hQ_pos.le).trans hJ_lo
    let f_term : ℕ → ℂ := fun j =>
      Complex.exp (-Complex.log (R : ℂ)) ^ j *
        (B.polynomial i.val k.val j X_R).eval (Complex.log (R : ℂ) - Complex.log q)
    have hterm_bd : ∀ j ∈ Finset.Ico J_min J_max,
        ‖f_term j‖ ≤ K_B * (20 * ‖Q‖) ^ L * (1 / 2 : ℝ) ^ J_min := by
      intro j hj
      rcases Finset.mem_Ico.mp hj with ⟨hj_ge, hj_lt⟩
      have hj_hi : (j : ℝ) ≤ R / (16 * K_B) :=
        (by exact_mod_cast hj_lt.le : (j : ℝ) ≤ (J_max : ℝ)).trans hJmax_hi
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      have hexp_n : ‖Complex.exp (-Complex.log (R : ℂ)) ^ j‖ = (R ^ j)⁻¹ := by
        rw [norm_pow, Complex.exp_neg, Complex.exp_log hR_ne, norm_inv, hR_norm, inv_pow]
      have hdeg := B.log_degree i.val k.val j X_R hik (Nat.le_of_lt_succ k.isLt) hprof hord
      have hev := eval_norm_le_sum_coeff_mul_pow (B.polynomial i.val k.val j X_R)
        (k.val - i.val) hdeg (Complex.log (R : ℂ) - Complex.log q)
      have hgev := B.gevrey i.val k.val j X_R hik (Nat.le_of_lt_succ k.isLt) hprof hord
      have hpow_log : (1 + ‖Complex.log (R : ℂ) - Complex.log q‖) ^ (k.val - i.val) ≤
          (20 * ‖Q‖) ^ L := by
        calc (1 + ‖Complex.log (R : ℂ) - Complex.log q‖) ^ (k.val - i.val)
            ≤ (20 * ‖Q‖) ^ (k.val - i.val) :=
              pow_le_pow_left₀ (by positivity) hlog_bd _
          _ ≤ (20 * ‖Q‖) ^ L := pow_le_pow_right₀ (by linarith) (by omega)
      have hKB_j : B.constant ^ (j + 1) ≤ K_B * K_B ^ j := by
        rw [pow_succ']
        exact mul_le_mul (le_max_right 1 B.constant)
          (pow_le_pow_left₀ B.constant_positive.le (le_max_right 1 B.constant) j)
          (pow_nonneg B.constant_positive.le j) hKB_pos.le
      have hj_fac : K_B ^ j * (j.factorial : ℝ) * (R ^ j)⁻¹ ≤ (1 / 2 : ℝ) ^ J_min := by
        have hfac : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
        have h1 : K_B * ((j : ℝ) / R) ≤ 1 / 2 := by
          have hjR : (j : ℝ) / R ≤ 1 / (16 * K_B) :=
            (div_le_iff₀ hR_pos).mpr (hj_hi.trans_eq (by ring))
          have := mul_le_mul_of_nonneg_left hjR hKB_pos.le
          have hcanc : K_B * (1 / (16 * K_B)) = 1 / 16 := by field_simp
          linarith
        calc K_B ^ j * (j.factorial : ℝ) * (R ^ j)⁻¹
            ≤ K_B ^ j * (j : ℝ) ^ j * (R ^ j)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfac (pow_nonneg hKB_pos.le j)) (by positivity)
          _ = (K_B * ((j : ℝ) / R)) ^ j := by rw [div_eq_mul_inv, mul_pow, mul_pow, inv_pow]; ring
          _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) h1 j
          _ ≤ (1 / 2 : ℝ) ^ J_min := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj_ge
      dsimp [f_term]
      rw [norm_mul, hexp_n]
      calc (R ^ j)⁻¹ *
            ‖(B.polynomial i.val k.val j X_R).eval (Complex.log (R : ℂ) - Complex.log q)‖
          ≤ (R ^ j)⁻¹ * ((B.constant ^ (j + 1) * (j.factorial : ℝ)) * (20 * ‖Q‖) ^ L) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact hev.trans (mul_le_mul hgev hpow_log (by positivity)
              (mul_nonneg (pow_nonneg B.constant_positive.le _) (Nat.cast_nonneg _)))
        _ ≤ (R ^ j)⁻¹ * ((K_B * K_B ^ j * (j.factorial : ℝ)) * (20 * ‖Q‖) ^ L) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hKB_j (Nat.cast_nonneg _)) (by positivity))
              (by positivity)
        _ = K_B * (20 * ‖Q‖) ^ L * (K_B ^ j * (j.factorial : ℝ) * (R ^ j)⁻¹) := by ring
        _ ≤ K_B * (20 * ‖Q‖) ^ L * (1 / 2 : ℝ) ^ J_min :=
            mul_le_mul_of_nonneg_left hj_fac (by positivity)
    have hsum_bd : ‖(∑ j ∈ Finset.range J_anch, f_term j) - ∑ j ∈ Finset.range J, f_term j‖ ≤
        8 * ‖Q‖ * (K_B * (20 * ‖Q‖) ^ L * (1 / 2 : ℝ) ^ J_min) := by
      have hico := (norm_sum_range_sub_le_Ico f_term J_anch J).trans
        (Finset.sum_le_card_nsmul (Finset.Ico J_min J_max) _ _ hterm_bd)
      rw [nsmul_eq_mul] at hico
      have hcard : ((Finset.Ico J_min J_max).card : ℝ) ≤ 8 * ‖Q‖ := by
        rw [Nat.card_Ico]
        have hle1 : ((J_max - J_min : ℕ) : ℝ) ≤ (J_max : ℝ) := by exact_mod_cast Nat.sub_le J_max J_min
        linarith
      exact hico.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    have hexp_Jmin : (1 / 2 : ℝ) ^ J_min ≤
        Real.exp (-((min (ε / 16) (prop / 2) / 2) * ‖Q‖)) := by
      refine (half_pow_le_exp_neg J_min).trans (Real.exp_le_exp.mpr ?_)
      linarith
    calc ‖Complex.exp ((slowWordDegree (wordDegrees w_word) i.val k.val : ℂ) *
            Complex.log (R : ℂ))‖ *
          ‖(∑ j ∈ Finset.range J_anch, f_term j) - ∑ j ∈ Finset.range J, f_term j‖
        ≤ (10 * ‖Q‖) ^ M_deg * (8 * ‖Q‖ * (K_B * (20 * ‖Q‖) ^ L * (1 / 2 : ℝ) ^ J_min)) :=
          mul_le_mul hexp_deg hsum_bd (norm_nonneg _) (by positivity)
      _ ≤ (10 * ‖Q‖) ^ M_deg *
            (8 * ‖Q‖ * (K_B * (20 * ‖Q‖) ^ L *
              Real.exp (-((min (ε / 16) (prop / 2) / 2) * ‖Q‖)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_Jmin (by positivity)) (by positivity)) (by positivity)
      _ = (8 * K_B * 10 ^ M_deg * 20 ^ L) *
            ‖Q‖ ^ (M_deg + L + 1) * Real.exp (-((min (ε / 16) (prop / 2) / 2) * ‖Q‖)) := by
          rw [mul_pow, mul_pow, pow_add, pow_add, pow_one]
          ring

/-- Backward pure-quadrature induction along `[R, W]` comparing `wordFundamentalMatrix` at `W`
with `B.truncation 0 k.val J` at `W`, uniformly for `v ∈ Metric.ball S.stateCenter (4 * P.ordinaryRadius)`. -/
theorem outer_word_truncation_approx
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {n L : ℕ}
    (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1)) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / (16 * max 1 (P.formal L (wordEntries w_word) (wordDegrees w_word)).constant)) :
    let d := additiveBDenominator S
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
    ∃ prop₀ : ℝ, 0 < prop₀ ∧ ∀ prop : ℝ, 0 < prop → prop ≤ prop₀ →
      ∃ T₀ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T₀ < ‖Q‖ →
          ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ∀ v : ℂ, ‖v - (S.stateCenter : ℂ)‖ < 4 * P.ordinaryRadius →
          ∀ J : ℕ, prop * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ prop * ‖Q‖ →
            let y := additiveBComplexBounded C w
            let W := inverseAction (q, y.1, Q)
            ‖wordFundamentalMatrix P upper R q Q y v w_word ε W 0 k -
              B.truncation 0 k.val J
                (residualOuterFormalArguments S (chargeArguments d q Q) y v)
                (Complex.log W) (Complex.log q)‖ ≤
              constant * Real.exp (-(decay * ‖Q‖)) := by
  classical
  intro d θ₀ s₀ α₀ room B
  let K_A : ℝ := A.formal.constant L (wordEntries w_word)
  let K_AB : ℝ := max 1 (max K_A B.constant)
  have hKAB1 : 1 ≤ K_AB := le_max_left 1 _
  have hKB_le : max 1 B.constant ≤ K_AB :=
    max_le hKAB1 ((le_max_right K_A B.constant).trans (le_max_right 1 _))
  -- Extract uniform lateral_bound and lateral_remainder constants over all e : Fin L
  have hlb_ex : ∀ e : Fin L, ∃ C_e : ℝ, 0 < C_e ∧
      ∀ q₀ R₀ : ℝ, ∀ qArg z : ℂ, ∀ z_slow : AdditiveBSlowArguments S,
        T.geometry.threshold < q₀ → 4 * q₀ < R₀ →
        additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
          upper q₀ R₀ qArg z z_slow →
        ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow)‖ ≤ C_e := by
    intro e
    obtain ⟨K_lb, M_lb, hK_lb, hM_nn, _, _, hbd⟩ :=
      A.formal.lateral_bound false (.left (letterLeft (w_word e))) (letterL (w_word e)).val 0
    refine ⟨max 1 (M_lb (letterRight (w_word e))), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro q₀ R₀ qArg z z_slow hq₀ hR₀ hwork
    have hrhs : M_lb (letterRight (w_word e)) *
        ‖z‖ ^ (((radialJetWeight (p := 1 + S.ordinaryDimension) S.slow [] : ℚ) : ℝ)) =
        M_lb (letterRight (w_word e)) := by
      have hrw : radialJetWeight (p := 1 + S.ordinaryDimension) S.slow [] = 0 := rfl
      rw [hrw, Rat.cast_zero, Real.rpow_zero, mul_one]
    have h1 : ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow)‖ ≤
        M_lb (letterRight (w_word e)) :=
      (hbd upper q₀ R₀ qArg z z_slow [] (letterRight (w_word e)) hq₀ hR₀ le_rfl hwork).trans_eq hrhs
    exact h1.trans (le_max_right 1 _)
  have hlr_ex : ∀ e : Fin L, ∃ K_e c_e F_e : ℝ, 1 ≤ K_e ∧ 0 < c_e ∧ 0 < F_e ∧
      ∀ q₀ R₀ : ℝ, ∀ qArg z : ℂ, ∀ z_slow : AdditiveBSlowArguments S, ∀ J : ℕ,
        T.geometry.threshold < q₀ → 4 * q₀ < R₀ → 1 ≤ J → (J : ℝ) ≤ c_e * ‖z‖ →
        additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
          upper q₀ R₀ qArg z z_slow →
        ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow) -
          additiveBSlowPartial T A.formal.coefficient (letterEntry (w_word e)) J
            upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow)‖ ≤
          F_e * K_e ^ J * (J.factorial : ℝ) * (‖z‖ ^ J)⁻¹ := by
    intro e
    obtain ⟨K_lr, c_lr, M_lr, hK_lr, hc_lr, hM_nn, hM_sum, hM_tsum, hrem⟩ :=
      A.formal.lateral_remainder false (.left (letterLeft (w_word e))) (letterL (w_word e)).val 0
    let ν := letterRight (w_word e)
    let fpow := A.formal.fastRadius ^ additiveFastDegree ν
    have hfpow : 0 < fpow := pow_pos A.formal.fastRadius_positive _
    let K_e := max 1 K_lr
    refine ⟨K_e, c_lr, fpow⁻¹ * K_e, le_max_left 1 K_lr, hc_lr, by positivity, ?_⟩
    intro q₀ R₀ qArg z z_slow J hq₀ hR₀ hJ1 hJz hwork
    have hrhs : M_lr J ν *
        Real.rpow ‖z‖ ((radialJetWeight (p := 1 + S.ordinaryDimension) S.slow [] : ℝ) - (J : ℝ)) =
        M_lr J ν * (‖z‖ ^ J)⁻¹ := by
      have hrw : radialJetWeight (p := 1 + S.ordinaryDimension) S.slow [] = 0 := rfl
      rw [hrw, Rat.cast_zero, zero_sub]
      change M_lr J ν * ‖z‖ ^ (-(J : ℝ)) = M_lr J ν * (‖z‖ ^ J)⁻¹
      rw [Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]
    have h1 : ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow) -
        additiveBSlowPartial T A.formal.coefficient (letterEntry (w_word e)) J
          upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow)‖ ≤ M_lr J ν * (‖z‖ ^ J)⁻¹ :=
      (hrem upper q₀ R₀ qArg z z_slow [] J ν hq₀ hR₀ le_rfl hJ1 hJz hwork).trans_eq hrhs
    have hsingle : M_lr J ν * fpow ≤ K_lr ^ (J + 1) * (J.factorial : ℝ) :=
      ((hM_sum J).le_tsum ν fun μ _ =>
        mul_nonneg (hM_nn J μ) (pow_nonneg A.formal.fastRadius_positive.le _)).trans (hM_tsum J)
    have hM_le : M_lr J ν ≤ fpow⁻¹ * K_e ^ (J + 1) * (J.factorial : ℝ) := by
      have hK_le : K_lr ^ (J + 1) ≤ K_e ^ (J + 1) :=
        pow_le_pow_left₀ hK_lr.le (le_max_right 1 K_lr) (J + 1)
      have hmul := mul_le_mul_of_nonneg_left
        (hsingle.trans (mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg _)))
        (inv_nonneg.mpr hfpow.le)
      have hlhs : fpow⁻¹ * (M_lr J ν * fpow) = M_lr J ν := by
        rw [mul_comm (M_lr J ν) fpow, ← mul_assoc, inv_mul_cancel₀ hfpow.ne', one_mul]
      rw [hlhs] at hmul
      exact hmul.trans_eq (by ring)
    calc ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow) -
          additiveBSlowPartial T A.formal.coefficient (letterEntry (w_word e)) J
            upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow)‖
        ≤ M_lr J ν * (‖z‖ ^ J)⁻¹ := h1
      _ ≤ (fpow⁻¹ * K_e ^ (J + 1) * (J.factorial : ℝ)) * (‖z‖ ^ J)⁻¹ :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = (fpow⁻¹ * K_e) * K_e ^ J * (J.factorial : ℝ) * (‖z‖ ^ J)⁻¹ := by
          rw [pow_succ']; ring
  let C_lb : Fin L → ℝ := fun e => Classical.choose (hlb_ex e)
  let K_lr : Fin L → ℝ := fun e => Classical.choose (hlr_ex e)
  let c_lr : Fin L → ℝ := fun e => Classical.choose (Classical.choose_spec (hlr_ex e))
  let F_lr : Fin L → ℝ := fun e =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hlr_ex e)))
  have hClb_spec : ∀ e : Fin L, 0 < C_lb e ∧
      ∀ q₀ R₀ : ℝ, ∀ qArg z : ℂ, ∀ z_slow : AdditiveBSlowArguments S,
        T.geometry.threshold < q₀ → 4 * q₀ < R₀ →
        additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
          upper q₀ R₀ qArg z z_slow →
        ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow)‖ ≤ C_lb e :=
    fun e => Classical.choose_spec (hlb_ex e)
  have hFlr_spec : ∀ e : Fin L, 1 ≤ K_lr e ∧ 0 < c_lr e ∧ 0 < F_lr e ∧
      ∀ q₀ R₀ : ℝ, ∀ qArg z : ℂ, ∀ z_slow : AdditiveBSlowArguments S, ∀ J : ℕ,
        T.geometry.threshold < q₀ → 4 * q₀ < R₀ → 1 ≤ J → (J : ℝ) ≤ c_lr e * ‖z‖ →
        additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
          upper q₀ R₀ qArg z z_slow →
        ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow) -
          additiveBSlowPartial T A.formal.coefficient (letterEntry (w_word e)) J
            upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow)‖ ≤
          F_lr e * K_lr e ^ J * (J.factorial : ℝ) * (‖z‖ ^ J)⁻¹ :=
    fun e => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hlr_ex e)))
  let c_all : ℝ := (1 + ∑ e : Fin L, (c_lr e)⁻¹)⁻¹
  have hc_all_pos : 0 < c_all := by
    refine inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos ?_)
    exact Finset.sum_nonneg fun e _ => inv_nonneg.mpr (hFlr_spec e).2.1.le
  have hc_all_le : ∀ e : Fin L, c_all ≤ c_lr e := by
    intro e
    have hden_pos : 0 < 1 + ∑ e' : Fin L, (c_lr e')⁻¹ :=
      add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun e' _ => inv_nonneg.mpr (hFlr_spec e').2.1.le)
    have hsum_ge : (c_lr e)⁻¹ ≤ 1 + ∑ e' : Fin L, (c_lr e')⁻¹ := by
      have hs := Finset.single_le_sum (f := fun e' : Fin L => (c_lr e')⁻¹)
        (fun e' _ => inv_nonneg.mpr (hFlr_spec e').2.1.le) (Finset.mem_univ e)
      linarith
    exact (inv_le_comm₀ hden_pos (hFlr_spec e).2.1).mpr hsum_ge
  let K_tot : ℝ := K_AB + ∑ e : Fin L, K_lr e
  have hKtot_1 : 1 ≤ K_tot := by
    have hs : 0 ≤ ∑ e : Fin L, K_lr e :=
      Finset.sum_nonneg fun e _ => zero_le_one.trans (hFlr_spec e).1
    linarith
  have hKAB_tot : K_AB ≤ K_tot := by
    have hs : 0 ≤ ∑ e : Fin L, K_lr e :=
      Finset.sum_nonneg fun e _ => zero_le_one.trans (hFlr_spec e).1
    linarith
  have hKlr_tot : ∀ e : Fin L, K_lr e ≤ K_tot := by
    intro e
    have hs := Finset.single_le_sum (f := K_lr)
      (fun e' _ => zero_le_one.trans (hFlr_spec e').1) (Finset.mem_univ e)
    linarith
  let prop₀ : ℝ := min (c_all / 32) (1 / (512 * K_tot))
  have hprop₀_pos : 0 < prop₀ := lt_min (by positivity) (by positivity)
  refine ⟨prop₀, hprop₀_pos, fun prop hprop_pos hprop_le => ?_⟩
  have hprop_c : 32 * prop ≤ c_all := by
    have : prop ≤ c_all / 32 := hprop_le.trans (min_le_left _ _)
    linarith
  have hprop_Ktot : 2 * K_tot * (32 * prop) ≤ 1 / 8 := by
    have h1 : prop ≤ 1 / (512 * K_tot) := hprop_le.trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 64 * K_tot)
    have h3 : 64 * K_tot * (1 / (512 * K_tot)) = 1 / 8 := by field_simp; ring
    linarith
  have hprop_KB : prop ≤ 1 / (128 * max 1 B.constant) := by
    have h1 : prop ≤ 1 / (512 * K_tot) := hprop_le.trans (min_le_right _ _)
    have h2 : 128 * max 1 B.constant ≤ 512 * K_tot := by linarith [hKB_le, hKtot_1]
    exact h1.trans (one_div_le_one_div_of_le (by positivity) h2)
  let δ₀ : ℝ := min (ε / 16) (prop / 2) / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (lt_min (by positivity) (by positivity))
  let T_base : ℝ := max (max 32 (passageCut S Pc))
    (max (16 / ε) (128 * max 1 B.constant))
  -- Backward induction on m_gap = k.val - i.val along the whole segment s ∈ [0, 1]
  have hind : ∀ (m_gap : ℕ) (i : Fin (L + 1)), i ≤ k → k.val - i.val = m_gap →
      ∃ C_m : ℝ, ∃ N_m : ℕ, 0 < C_m ∧
        ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T_base < ‖Q‖ →
          ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ∀ v : ℂ, ‖v - (S.stateCenter : ℂ)‖ < 4 * P.ordinaryRadius →
          ∀ J : ℕ, prop * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ prop * ‖Q‖ →
          ∀ s ∈ Icc (0 : ℝ) 1,
            let y := additiveBComplexBounded C w
            let W := inverseAction (q, y.1, Q)
            let z_s := (R : ℂ) + (s : ℂ) * (W - (R : ℂ))
            ‖wordFundamentalMatrix P upper R q Q y v w_word ε z_s i k -
              B.truncation i.val k.val J
                (additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R)
                  (passagePointB S q Q z_s y v))
                (T.geometry.logarithm upper ‖q‖ (16 * R) z_s) (Complex.log q)‖ ≤
              C_m * ‖Q‖ ^ N_m * Real.exp (-(δ₀ * ‖Q‖)) := by
    intro m_gap
    induction m_gap with
    | zero =>
        intro i hik hgap
        have hik_eq : i = k := Fin.ext (by omega)
        subst hik_eq
        refine ⟨1, 0, one_pos, ?_⟩
        intro q Q hqQ hT w hw R hR1 hR2 hqR v hv J hJ1 _ s hs y W z_s
        have hQ_cut : max 32 (passageCut S Pc) < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT
        have hQ_pos : 0 < ‖Q‖ := lt_of_le_of_lt (by norm_num : (0 : ℝ) ≤ 32)
          ((le_max_left 32 _).trans_lt hQ_cut)
        have hJ_pos : 1 ≤ J := by
          by_contra h0
          have hJ0 : J = 0 := by omega
          subst hJ0
          have : 0 < prop * ‖Q‖ := mul_pos hprop_pos hQ_pos
          simp only [Nat.cast_zero, mul_zero] at hJ1
          linarith
        obtain ⟨_, _, _, _, hseg⟩ :=
          outerSegment_geometry P hc' hcc Pc C upper hqQ hQ_cut hw hR1 hR2 hqR hv
        have hz_mem : z_s ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) :=
          (hseg s hs).1
        have hR_mem : (R : ℂ) ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) := by
          simpa using (hseg 0 ⟨le_rfl, zero_le_one⟩).1
        have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
        have hq_pos : 0 < ‖q‖ := (lt_of_lt_of_le zero_lt_three hθ3).trans
          (hqQ.1.trans_le (Complex.re_le_norm q))
        have h4qR : 4 * ‖q‖ < 16 * R := by linarith
        obtain ⟨hU, hs_star, hstar, _, _⟩ :=
          passagePrincipalPolygon_facts T.geometry upper hq_pos h4qR
        obtain ⟨_, _, _, _, _, hstate64, _⟩ := commonRadii_bounds P
        have hv_st : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius := by
          linarith [P.ordinaryRadius_positive, P.ordinary_inside, hstate64]
        have hy_full := chargeRoom_to_boundedBox_full P C hw
        have ha_w : ∀ r : Fin L, AnalyticOnNhd ℂ
            (letterKernel T upper R q Q y v (w_word r))
            (passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R)) :=
          fun r => letterKernel_analytic P hc' hcc Pc upper hqQ (by linarith) (by linarith)
            hy_full hv_st (w_word r)
        obtain ⟨hanc_diag, hanc_low⟩ :=
          wordAnchorMatrix_unitUpperTriangular P upper R q Q y v w_word ε
        obtain ⟨hΨ_diag, _, _, _⟩ :=
          superdiagODESolve_unitUpperTriangular hU hs_star hstar hR_mem ha_w
            hanc_diag hanc_low hz_mem
        have h1 : wordFundamentalMatrix P upper R q Q y v w_word ε z_s i i = 1 := hΨ_diag i
        have h2 : B.truncation i.val i.val J
            (additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R)
              (passagePointB S q Q z_s y v))
            (T.geometry.logarithm upper ‖q‖ (16 * R) z_s) (Complex.log q) = 1 :=
          truncation_diag_eq_one B (Nat.le_of_lt_succ i.isLt) hJ_pos _ _ _
        rw [h1, h2, sub_self, norm_zero]
        positivity
    | succ m_gap ih =>
        intro i hik hgap
        have hik_lt : i < k := Fin.lt_def.mpr (by omega)
        let e : Fin L := ⟨i.val, by omega⟩
        let i' : Fin (L + 1) := ⟨i.val + 1, by omega⟩
        have hi'_val : i'.val = i.val + 1 := rfl
        have hi'k : i' ≤ k := Fin.le_def.mpr (by rw [hi'_val]; omega)
        obtain ⟨C_next, N_next, hC_next, hnext⟩ := ih i' hi'k (by rw [hi'_val]; omega)
        let M_anch := ⌈|((slowWordDegree (wordDegrees w_word) i.val k.val : ℚ) : ℝ)|⌉₊
        let M_pow := ⌈|((letterFastPower S (w_word e) : ℚ) : ℝ)|⌉₊
        let M_next := ⌈|((slowWordDegree (wordDegrees w_word) i'.val k.val : ℚ) : ℝ)|⌉₊
        let C_anch : ℝ := 8 * max 1 B.constant * 10 ^ M_anch * 20 ^ L
        let N_anch : ℕ := M_anch + L + 1
        let C_hom : ℝ := C_lb e * 10 ^ M_pow * C_next
        let N_hom : ℕ := M_pow + N_next
        let C_rem : ℝ := 10 ^ M_pow * F_lr e * (2 * max 1 B.constant * 10 ^ M_next * 20 ^ L)
        let N_rem : ℕ := M_pow + M_next + L
        let C_conv : ℝ := 10 ^ M_anch * K_tot ^ 2 * 20 ^ L
        let N_conv : ℕ := M_anch + L
        let N_der : ℕ := max N_hom (max N_rem N_conv)
        let C_der : ℝ := C_hom + C_rem + C_conv
        let N_tot : ℕ := max N_anch (N_der + 1)
        let C_tot : ℝ := C_anch + 10 * C_der
        have hC_tot : 0 < C_tot := by
          have : 0 < C_anch := by positivity
          have : 0 ≤ C_der := by
            dsimp [C_der, C_hom, C_rem, C_conv]
            have := (hClb_spec e).1
            have := (hFlr_spec e).2.2.1
            positivity
          linarith
        refine ⟨C_tot, N_tot, hC_tot, ?_⟩
        intro q Q hqQ hT w hw R hR1 hR2 hqR v hv J hJ1 hJ2 s hs y W z_s
        have hQ_cut : max 32 (passageCut S Pc) < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT
        have hQ32 : 32 < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQ_cut
        have hQ_big : max (16 / ε) (128 * max 1 B.constant) < ‖Q‖ :=
          lt_of_le_of_lt (le_max_right _ _) hT
        have hQ_pos : 0 < ‖Q‖ := by linarith
        have hQ1 : 1 ≤ ‖Q‖ := by linarith
        have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
        have hq3 : 3 < ‖q‖ := (lt_of_le_of_lt hθ3 hqQ.1).trans_le (Complex.re_le_norm q)
        have hq1 : 1 ≤ ‖q‖ := by linarith
        have hq_pos : 0 < ‖q‖ := by linarith
        have h4qR : 4 * ‖q‖ < 16 * R := by linarith
        have hJ_pos : 1 ≤ J := by
          by_contra h0
          have hJ0 : J = 0 := by omega
          subst hJ0
          have : 0 < prop * ‖Q‖ := mul_pos hprop_pos hQ_pos
          simp only [Nat.cast_zero, mul_zero] at hJ1
          linarith
        obtain ⟨_, _, _, _, hseg⟩ :=
          outerSegment_geometry P hc' hcc Pc C upper hqQ hQ_cut hw hR1 hR2 hqR hv
        obtain ⟨ho_form, _, hp_form, _, _, hstate64, _⟩ := commonRadii_bounds P
        have hv_st : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius := by
          linarith [P.ordinaryRadius_positive, P.ordinary_inside, hstate64]
        have hy_full := chargeRoom_to_boundedBox_full P C hw
        have hR_mem : (R : ℂ) ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) := by
          simpa using (hseg 0 ⟨le_rfl, zero_le_one⟩).1
        obtain ⟨hq_th, _, _⟩ :=
          passagePointB_mem_parameterDomain P hc' hcc Pc upper hqQ (by linarith) (by linarith)
            hy_full hR_mem.1 hv_st
        obtain ⟨hU, hs_star, hstar, _, _⟩ :=
          passagePrincipalPolygon_facts T.geometry upper hq_pos h4qR
        have ha_w : ∀ r : Fin L, AnalyticOnNhd ℂ
            (letterKernel T upper R q Q y v (w_word r))
            (passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R)) :=
          fun r => letterKernel_analytic P hc' hcc Pc upper hqQ (by linarith) (by linarith)
            hy_full hv_st (w_word r)
        have hprof_B : ∀ t ∈ Icc (0 : ℝ) 1,
            let z := (R : ℂ) + (t : ℂ) * (W - (R : ℂ))
            ‖fun a_idx : Fin (S.slow.count + 1) =>
              additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R) (passagePointB S q Q z y v)
                (Fin.castAdd (1 + S.ordinaryDimension) a_idx)‖ < B.profileRadius := by
          intro t ht z
          have h1 := (hseg t ht).2.2.2.2.2.1
          have h2 := P.formal_profile L (wordEntries w_word) (wordDegrees w_word)
          linarith [P.profileRadius_positive]
        have hord_B : ∀ t ∈ Icc (0 : ℝ) 1,
            let z := (R : ℂ) + (t : ℂ) * (W - (R : ℂ))
            ‖(fun a_idx : Fin (1 + S.ordinaryDimension) =>
              additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R) (passagePointB S q Q z y v)
                (Fin.natAdd (S.slow.count + 1) a_idx)) - additiveBSlowCenter S‖ <
              B.parameterRadius := by
          intro t ht z
          have h1 := (hseg t ht).2.2.2.2.2.2
          have h2 := P.formal_ordinary L (wordEntries w_word) (wordDegrees w_word)
          linarith [P.ordinaryRadius_positive]
        -- Anchor bound at t = 0
        have hq_le_Q : ‖q‖ ≤ ‖Q‖ := by linarith [hqQ.2.1, norm_nonneg q]
        have hR_log : T.geometry.logarithm upper ‖q‖ (16 * R) (R : ℂ) = Complex.log (R : ℂ) := by
          simpa using (hseg 0 ⟨le_rfl, zero_le_one⟩).2.2.2.1
        have hR_eval : wordFundamentalMatrix P upper R q Q y v w_word ε (R : ℂ) i k =
            wordAnchorMatrix P upper R q Q y v w_word ε i k := by
          unfold wordFundamentalMatrix
          rw [superdiagODESolve_eval_base]
        have hE0_le : ‖wordFundamentalMatrix P upper R q Q y v w_word ε (R : ℂ) i k -
            B.truncation i.val k.val J
              (additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R)
                (passagePointB S q Q (R : ℂ) y v))
              (T.geometry.logarithm upper ‖q‖ (16 * R) (R : ℂ)) (Complex.log q)‖ ≤
            C_anch * ‖Q‖ ^ N_anch * Real.exp (-(δ₀ * ‖Q‖)) := by
          rw [hR_eval, hR_log]
          exact wordAnchor_truncation_diff_le P upper w_word hq1 hq_le_Q hQ32 hR1 hR2
            (by simpa using hprof_B 0 ⟨le_rfl, zero_le_one⟩)
            (by simpa using hord_B 0 ⟨le_rfl, zero_le_one⟩)
            hε_pos hε_le hprop_pos hprop_KB hQ_big hJ1 hJ2 hik
        -- Define E_fn and E'_fn along z
        let X_fn : ℂ → AdditiveBSlowArguments S := fun z =>
          additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R) (passagePointB S q Q z y v)
        let ℓ_fn : ℂ → ℂ := T.geometry.logarithm upper ‖q‖ (16 * R)
        let E_fn : ℂ → ℂ := fun z =>
          wordFundamentalMatrix P upper R q Q y v w_word ε z i k -
            B.truncation i.val k.val J (X_fn z) (ℓ_fn z) (Complex.log q)
        let R_conv : ℂ → ℂ := fun z =>
          z⁻¹ * Complex.exp ((slowWordDegree (wordDegrees w_word) e.val k.val : ℂ) * ℓ_fn z) *
            ∑ ab ∈ (Finset.range J ×ˢ Finset.range J).filter (fun ab => J ≤ ab.1 + ab.2),
              Complex.exp (-ℓ_fn z) ^ (ab.1 + ab.2) *
                additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) ab.1 (X_fn z) *
                (B.polynomial (e.val + 1) k.val ab.2 (X_fn z)).eval (ℓ_fn z - Complex.log q)
        let E'_fn : ℂ → ℂ := fun z =>
          letterKernel T upper R q Q y v (w_word e) z *
            wordFundamentalMatrix P upper R q Q y v w_word ε z i' k -
          (z⁻¹ * Complex.exp ((wordDegrees w_word e : ℂ) * ℓ_fn z) *
            additiveBSlowPartial T A.formal.coefficient (letterEntry (w_word e)) J
              upper ‖q‖ (16 * R) (passagePointB S q Q z y v) *
            B.truncation (e.val + 1) k.val J (X_fn z) (ℓ_fn z) (Complex.log q) - R_conv z)
        have hE_der : ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivAt E_fn (E'_fn ((R : ℂ) + (t : ℂ) * (W - (R : ℂ))))
              ((R : ℂ) + (t : ℂ) * (W - (R : ℂ))) := by
          intro t ht
          set z0 := (R : ℂ) + (t : ℂ) * (W - (R : ℂ))
          have hz_mem : z0 ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) :=
            (hseg t ht).1
          have hd_Ψ := (superdiagODESolve_hasDerivAt hU hs_star hstar hR_mem ha_w
            (wordAnchorMatrix P upper R q Q y v w_word ε) hz_mem i k).congr_deriv
            (superdiagMatrix_mul_apply_of_lt _ z0 _ hik_lt)
          have hz_dom : z0 ∈ T.geometry.domain upper ‖q‖ (16 * R) := Or.inl (Or.inl hz_mem.1)
          have hd_tr := wordTruncation_hasDerivAt P w_word upper hq_th h4qR q z0
            (passagePointB S q Q z0 y v).1.2.2 v (Complex.log q) hz_dom
            (hprof_B t ht) (hord_B t ht) e hik_lt (Nat.le_of_lt_succ k.isLt) J
          exact hd_Ψ.sub hd_tr
        have hJ_exp : (1 / 2 : ℝ) ^ J ≤ Real.exp (-(δ₀ * ‖Q‖)) := by
          refine (half_pow_le_exp_neg J).trans (Real.exp_le_exp.mpr ?_)
          have h1 : (prop / 2) * ‖Q‖ ≤ (J : ℝ) := by linarith
          have h2 : min (ε / 16) (prop / 2) * ‖Q‖ ≤ (prop / 2) * ‖Q‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hQ_pos.le
          dsimp [δ₀]
          linarith
        have hE'_bd : ∀ t ∈ Icc (0 : ℝ) 1,
            ‖E'_fn ((R : ℂ) + (t : ℂ) * (W - (R : ℂ)))‖ ≤
              C_der * ‖Q‖ ^ N_der * Real.exp (-(δ₀ * ‖Q‖)) := by
          intro t ht
          set z0 := (R : ℂ) + (t : ℂ) * (W - (R : ℂ))
          obtain ⟨hz_mem, hz_lo, hz_hi, hlogz, hwork, hprof_z, hord_z⟩ := hseg t ht
          change T.geometry.logarithm upper ‖q‖ (16 * R) z0 = Complex.log z0 at hlogz
          have hz1 : 1 ≤ ‖z0‖ := by linarith
          have hz_pos : 0 < ‖z0‖ := by linarith
          have hz_ne : z0 ≠ 0 := norm_pos_iff.mp hz_pos
          have hJz0_32 : (J : ℝ) ≤ (32 * prop) * ‖z0‖ := by
            have := mul_le_mul_of_nonneg_left hz_lo hprop_pos.le
            linarith [hJ2]
          have hPpow_eq : z0⁻¹ * Complex.exp ((wordDegrees w_word e : ℂ) * ℓ_fn z0) =
              Complex.exp (((letterFastPower S (w_word e) : ℚ) : ℂ) * Complex.log z0) := by
            dsimp [ℓ_fn]
            rw [hlogz]
            unfold wordDegrees letterDegree
            push_cast
            rw [add_mul, one_mul, Complex.exp_add, Complex.exp_log hz_ne]
            field_simp
          let E_next : ℂ :=
            wordFundamentalMatrix P upper R q Q y v w_word ε z0 i' k -
              B.truncation i'.val k.val J (X_fn z0) (ℓ_fn z0) (Complex.log q)
          let P_pow : ℂ := Complex.exp (((letterFastPower S (w_word e) : ℚ) : ℂ) * Complex.log z0)
          let A_act : ℂ := T.entry (letterEntry (w_word e)) upper ‖q‖ (16 * R)
            (passagePointB S q Q z0 y v)
          let A_part : ℂ := additiveBSlowPartial T A.formal.coefficient (letterEntry (w_word e)) J
            upper ‖q‖ (16 * R) (passagePointB S q Q z0 y v)
          let T_next : ℂ := B.truncation i'.val k.val J (X_fn z0) (ℓ_fn z0) (Complex.log q)
          have hE'_decomp : E'_fn z0 =
              (A_act * P_pow) * E_next + P_pow * (A_act - A_part) * T_next + R_conv z0 := by
            dsimp only [E'_fn, E_next, T_next, A_act, A_part, P_pow, i']
            rw [hPpow_eq]
            unfold letterKernel
            ring
          -- Bound 1: homogeneous term
          have hPpow_bd : ‖P_pow‖ ≤ (10 * ‖Q‖) ^ M_pow :=
            norm_exp_rat_log_le_pow _ hz1 hz_hi
          have hAact_bd : ‖A_act‖ ≤ C_lb e := by
            have := (hClb_spec e).2 ‖q‖ (16 * R) q z0 (passageSlowArguments S Q y v)
              hq_th h4qR hwork
            rwa [additiveBSlowPoint_passageSlowArguments] at this
          have hEnext_bd : ‖E_next‖ ≤ C_next * ‖Q‖ ^ N_next * Real.exp (-(δ₀ * ‖Q‖)) :=
            hnext q Q hqQ hT w hw R hR1 hR2 hqR v hv J hJ1 hJ2 t ht
          have hterm1 : ‖(A_act * P_pow) * E_next‖ ≤
              C_hom * ‖Q‖ ^ N_hom * Real.exp (-(δ₀ * ‖Q‖)) := by
            rw [norm_mul, norm_mul]
            calc ‖A_act‖ * ‖P_pow‖ * ‖E_next‖
                ≤ C_lb e * (10 * ‖Q‖) ^ M_pow *
                    (C_next * ‖Q‖ ^ N_next * Real.exp (-(δ₀ * ‖Q‖))) :=
                  mul_le_mul (mul_le_mul hAact_bd hPpow_bd (norm_nonneg _)
                    (le_of_lt (hClb_spec e).1)) hEnext_bd (norm_nonneg _)
                    (mul_nonneg (hClb_spec e).1.le (by positivity))
              _ = C_hom * ‖Q‖ ^ N_hom * Real.exp (-(δ₀ * ‖Q‖)) := by
                  dsimp [C_hom, N_hom]
                  rw [mul_pow, pow_add]; ring
          -- Bound 2: lateral remainder * T_next
          have hJz_lr : (J : ℝ) ≤ c_lr e * ‖z0‖ :=
            hJz0_32.trans (mul_le_mul_of_nonneg_right
              (hprop_c.trans (hc_all_le e)) hz_pos.le)
          have hArem_bd : ‖A_act - A_part‖ ≤ F_lr e * (1 / 2 : ℝ) ^ J := by
            have h1 := (hFlr_spec e).2.2.2 ‖q‖ (16 * R) q z0 (passageSlowArguments S Q y v) J
              hq_th h4qR hJ_pos hJz_lr hwork
            rw [additiveBSlowPoint_passageSlowArguments] at h1
            have hKpow : K_lr e ^ J ≤ K_tot ^ J :=
              pow_le_pow_left₀ (zero_le_one.trans (hFlr_spec e).1) (hKlr_tot e) J
            have hgev_J : K_tot ^ J * (J.factorial : ℝ) * (‖z0‖ ^ J)⁻¹ ≤ (1 / 8 : ℝ) ^ J :=
              gevrey_conv_term_le hz_pos hKtot_1 (by positivity : 0 < 32 * prop) hprop_Ktot
                hJz0_32 le_rfl (by omega)
            have h82 : (1 / 8 : ℝ) ^ J ≤ (1 / 2 : ℝ) ^ J :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) J
            calc ‖A_act - A_part‖
                ≤ F_lr e * K_lr e ^ J * (J.factorial : ℝ) * (‖z0‖ ^ J)⁻¹ := h1
              _ = F_lr e * (K_lr e ^ J * ((J.factorial : ℝ) * (‖z0‖ ^ J)⁻¹)) := by ring
              _ ≤ F_lr e * (K_tot ^ J * ((J.factorial : ℝ) * (‖z0‖ ^ J)⁻¹)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hKpow (by positivity))
                    (hFlr_spec e).2.2.1.le
              _ = F_lr e * (K_tot ^ J * (J.factorial : ℝ) * (‖z0‖ ^ J)⁻¹) := by ring
              _ ≤ F_lr e * (1 / 2 : ℝ) ^ J :=
                  mul_le_mul_of_nonneg_left (hgev_J.trans h82) (hFlr_spec e).2.2.1.le
          have hlog_bd : 1 + ‖Complex.log z0 - Complex.log q‖ ≤ 20 * ‖Q‖ :=
            one_add_norm_log_sub_le hz1 hz_hi hq1 hq_le_Q
          have hTnext_bd : ‖T_next‖ ≤
              (2 * max 1 B.constant * 10 ^ M_next * 20 ^ L) * ‖Q‖ ^ (M_next + L) := by
            dsimp [T_next, ℓ_fn]
            rw [hlogz]
            unfold FormalSlowPrimitives.truncation
            rw [norm_mul]
            have hexp_d : ‖Complex.exp ((slowWordDegree (wordDegrees w_word) i'.val k.val : ℂ) *
                Complex.log z0)‖ ≤ (10 * ‖Q‖) ^ M_next :=
              norm_exp_rat_log_le_pow _ hz1 hz_hi
            have hsum_j : ‖∑ j ∈ Finset.range J, Complex.exp (-Complex.log z0) ^ j *
                (B.polynomial i'.val k.val j (X_fn z0)).eval (Complex.log z0 - Complex.log q)‖ ≤
                2 * max 1 B.constant * (20 * ‖Q‖) ^ L := by
              refine (norm_sum_le _ _).trans ?_
              have hterm_j : ∀ j ∈ Finset.range J,
                  ‖Complex.exp (-Complex.log z0) ^ j *
                    (B.polynomial i'.val k.val j (X_fn z0)).eval
                      (Complex.log z0 - Complex.log q)‖ ≤
                  max 1 B.constant * (20 * ‖Q‖) ^ L * (1 / 2 : ℝ) ^ j := by
                intro j hj
                have hj_lt : j < J := Finset.mem_range.mp hj
                have hexp_n : ‖Complex.exp (-Complex.log z0) ^ j‖ = (‖z0‖ ^ j)⁻¹ := by
                  rw [norm_pow, Complex.exp_neg, Complex.exp_log hz_ne, norm_inv, inv_pow]
                have hdeg := B.log_degree i'.val k.val j (X_fn z0) hi'k
                  (Nat.le_of_lt_succ k.isLt) (hprof_B t ht) (hord_B t ht)
                have hev := eval_norm_le_sum_coeff_mul_pow (B.polynomial i'.val k.val j (X_fn z0))
                  (k.val - i'.val) hdeg (Complex.log z0 - Complex.log q)
                have hgev := B.gevrey i'.val k.val j (X_fn z0) hi'k
                  (Nat.le_of_lt_succ k.isLt) (hprof_B t ht) (hord_B t ht)
                have hpl : (1 + ‖Complex.log z0 - Complex.log q‖) ^ (k.val - i'.val) ≤
                    (20 * ‖Q‖) ^ L :=
                  (pow_le_pow_left₀ (by positivity) hlog_bd _).trans
                    (pow_le_pow_right₀ (by linarith) (by omega))
                let K_B := max 1 B.constant
                have hKB_j : B.constant ^ (j + 1) ≤ K_B * K_B ^ j := by
                  rw [pow_succ']
                  exact mul_le_mul (le_max_right 1 _)
                    (pow_le_pow_left₀ B.constant_positive.le (le_max_right 1 _) j)
                    (pow_nonneg B.constant_positive.le j) (zero_le_one.trans (le_max_left 1 _))
                have hj_fac : K_B ^ j * (j.factorial : ℝ) * (‖z0‖ ^ j)⁻¹ ≤ (1 / 2 : ℝ) ^ j := by
                  have hfac : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
                  have h1 : K_B * ((j : ℝ) / ‖z0‖) ≤ 1 / 2 := by
                    have hjz : (j : ℝ) / ‖z0‖ ≤ 32 * prop := by
                      rw [div_le_iff₀ hz_pos]
                      have hjJ : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj_lt.le
                      linarith [hjJ, hJz0_32]
                    have hKB_tot : K_B ≤ K_tot := hKB_le.trans hKAB_tot
                    have := mul_le_mul hKB_tot hjz (by positivity) (zero_le_one.trans hKtot_1)
                    linarith [hprop_Ktot]
                  calc K_B ^ j * (j.factorial : ℝ) * (‖z0‖ ^ j)⁻¹
                      ≤ K_B ^ j * (j : ℝ) ^ j * (‖z0‖ ^ j)⁻¹ :=
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left hfac
                            (pow_nonneg (zero_le_one.trans (le_max_left 1 _)) j)) (by positivity)
                    _ = (K_B * ((j : ℝ) / ‖z0‖)) ^ j := by
                        rw [div_eq_mul_inv, mul_pow, mul_pow, inv_pow]; ring
                    _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) h1 j
                rw [norm_mul, hexp_n]
                calc (‖z0‖ ^ j)⁻¹ *
                      ‖(B.polynomial i'.val k.val j (X_fn z0)).eval
                        (Complex.log z0 - Complex.log q)‖
                    ≤ (‖z0‖ ^ j)⁻¹ * ((B.constant ^ (j + 1) * (j.factorial : ℝ)) * (20 * ‖Q‖) ^ L) :=
                      mul_le_mul_of_nonneg_left
                        (hev.trans (mul_le_mul hgev hpl (by positivity)
                          (mul_nonneg (pow_nonneg B.constant_positive.le _) (Nat.cast_nonneg _))))
                        (by positivity)
                  _ ≤ (‖z0‖ ^ j)⁻¹ * ((K_B * K_B ^ j * (j.factorial : ℝ)) * (20 * ‖Q‖) ^ L) := by
                      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right hKB_j (Nat.cast_nonneg _)) (by positivity))
                        (by positivity)
                  _ = K_B * (20 * ‖Q‖) ^ L * (K_B ^ j * (j.factorial : ℝ) * (‖z0‖ ^ j)⁻¹) := by ring
                  _ ≤ K_B * (20 * ‖Q‖) ^ L * (1 / 2 : ℝ) ^ j :=
                      mul_le_mul_of_nonneg_left hj_fac (by positivity)
              calc ∑ j ∈ Finset.range J, ‖Complex.exp (-Complex.log z0) ^ j *
                      (B.polynomial i'.val k.val j (X_fn z0)).eval
                        (Complex.log z0 - Complex.log q)‖
                  ≤ ∑ j ∈ Finset.range J, max 1 B.constant * (20 * ‖Q‖) ^ L * (1 / 2 : ℝ) ^ j :=
                    Finset.sum_le_sum hterm_j
                _ = max 1 B.constant * (20 * ‖Q‖) ^ L * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j :=
                    (Finset.mul_sum _ _ _).symm
                _ ≤ max 1 B.constant * (20 * ‖Q‖) ^ L * 2 :=
                    mul_le_mul_of_nonneg_left (geom_sum_half_le_two_local J) (by positivity)
                _ = 2 * max 1 B.constant * (20 * ‖Q‖) ^ L := by ring
            calc ‖Complex.exp ((slowWordDegree (wordDegrees w_word) i'.val k.val : ℂ) *
                    Complex.log z0)‖ *
                  ‖∑ j ∈ Finset.range J, Complex.exp (-Complex.log z0) ^ j *
                    (B.polynomial i'.val k.val j (X_fn z0)).eval (Complex.log z0 - Complex.log q)‖
                ≤ (10 * ‖Q‖) ^ M_next * (2 * max 1 B.constant * (20 * ‖Q‖) ^ L) :=
                  mul_le_mul hexp_d hsum_j (norm_nonneg _) (by positivity)
              _ = (2 * max 1 B.constant * 10 ^ M_next * 20 ^ L) * ‖Q‖ ^ (M_next + L) := by
                  rw [mul_pow, mul_pow, pow_add]; ring
          have hterm2 : ‖P_pow * (A_act - A_part) * T_next‖ ≤
              C_rem * ‖Q‖ ^ N_rem * Real.exp (-(δ₀ * ‖Q‖)) := by
            rw [norm_mul, norm_mul]
            calc ‖P_pow‖ * ‖A_act - A_part‖ * ‖T_next‖
                ≤ (10 * ‖Q‖) ^ M_pow * (F_lr e * Real.exp (-(δ₀ * ‖Q‖))) *
                    ((2 * max 1 B.constant * 10 ^ M_next * 20 ^ L) * ‖Q‖ ^ (M_next + L)) := by
                  refine mul_le_mul (mul_le_mul hPpow_bd
                    (hArem_bd.trans (mul_le_mul_of_nonneg_left hJ_exp (hFlr_spec e).2.2.1.le))
                    (norm_nonneg _) (by positivity)) hTnext_bd (norm_nonneg _)
                    (mul_nonneg (by positivity)
                      (mul_nonneg (hFlr_spec e).2.2.1.le (Real.exp_pos _).le))
              _ = C_rem * ‖Q‖ ^ N_rem * Real.exp (-(δ₀ * ‖Q‖)) := by
                  dsimp [C_rem, N_rem]
                  rw [mul_pow, pow_add, pow_add]; ring
          -- Bound 3: convolution remainder R_conv z0
          have hterm3 : ‖R_conv z0‖ ≤ C_conv * ‖Q‖ ^ N_conv * Real.exp (-(δ₀ * ‖Q‖)) := by
            dsimp [R_conv, ℓ_fn]
            rw [hlogz, norm_mul, norm_mul]
            have hz_inv1 : ‖z0⁻¹‖ ≤ 1 := by
              rw [norm_inv]
              exact inv_le_one_of_one_le₀ hz1
            have hexp_d : ‖Complex.exp ((slowWordDegree (wordDegrees w_word) e.val k.val : ℂ) *
                Complex.log z0)‖ ≤ (10 * ‖Q‖) ^ M_anch :=
              norm_exp_rat_log_le_pow _ hz1 hz_hi
            let S_ab := (Finset.range J ×ˢ Finset.range J).filter (fun ab => J ≤ ab.1 + ab.2)
            have hx_box : X_fn z0 ∈
                additiveBFormalBox S (4 * A.formal.profileRadius) (4 * A.formal.ordinaryRadius) :=
              ⟨hprof_z.trans (by linarith [P.profileRadius_positive]),
               hord_z.trans (by linarith [P.ordinaryRadius_positive])⟩
            have hab_bd : ∀ ab ∈ S_ab,
                ‖Complex.exp (-Complex.log z0) ^ (ab.1 + ab.2) *
                  additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) ab.1 (X_fn z0) *
                  (B.polynomial (e.val + 1) k.val ab.2 (X_fn z0)).eval
                    (Complex.log z0 - Complex.log q)‖ ≤
                K_tot ^ 2 * (20 * ‖Q‖) ^ L * (1 / 8 : ℝ) ^ J := by
              intro ab hab
              rcases Finset.mem_filter.mp hab with ⟨hprod_ab, hJ_ab⟩
              rcases Finset.mem_product.mp hprod_ab with ⟨ha_lt, hb_lt⟩
              have haJ : ab.1 < J := Finset.mem_range.mp ha_lt
              have hbJ : ab.2 < J := Finset.mem_range.mp hb_lt
              have hexp_n : ‖Complex.exp (-Complex.log z0) ^ (ab.1 + ab.2)‖ =
                  (‖z0‖ ^ (ab.1 + ab.2))⁻¹ := by
                rw [norm_pow, Complex.exp_neg, Complex.exp_log hz_ne, norm_inv, inv_pow]
              have hA_gev := A.formal.gevrey L (wordEntries w_word) e ab.1 (X_fn z0) hx_box
              have hdeg := B.log_degree (e.val + 1) k.val ab.2 (X_fn z0) hi'k
                (Nat.le_of_lt_succ k.isLt) (hprof_B t ht) (hord_B t ht)
              have hev := eval_norm_le_sum_coeff_mul_pow
                (B.polynomial (e.val + 1) k.val ab.2 (X_fn z0)) (k.val - (e.val + 1)) hdeg
                (Complex.log z0 - Complex.log q)
              have hB_gev := B.gevrey (e.val + 1) k.val ab.2 (X_fn z0) hi'k
                (Nat.le_of_lt_succ k.isLt) (hprof_B t ht) (hord_B t ht)
              have hpl : (1 + ‖Complex.log z0 - Complex.log q‖) ^ (k.val - (e.val + 1)) ≤
                  (20 * ‖Q‖) ^ L :=
                (pow_le_pow_left₀ (by positivity) hlog_bd _).trans
                  (pow_le_pow_right₀ (by linarith) (by omega))
              have hKA_tot : K_A ≤ K_tot :=
                ((le_max_left K_A B.constant).trans (le_max_right 1 _)).trans hKAB_tot
              have hKB_tot : B.constant ≤ K_tot :=
                ((le_max_right K_A B.constant).trans (le_max_right 1 _)).trans hKAB_tot
              have hKA_pow : K_A ^ (ab.1 + 1) ≤ K_tot * K_tot ^ ab.1 := by
                rw [pow_succ']
                exact mul_le_mul hKA_tot
                  (pow_le_pow_left₀ (A.formal.constant_positive L _).le hKA_tot ab.1)
                  (pow_nonneg (A.formal.constant_positive L _).le ab.1) (zero_le_one.trans hKtot_1)
              have hKB_pow : B.constant ^ (ab.2 + 1) ≤ K_tot * K_tot ^ ab.2 := by
                rw [pow_succ']
                exact mul_le_mul hKB_tot
                  (pow_le_pow_left₀ B.constant_positive.le hKB_tot ab.2)
                  (pow_nonneg B.constant_positive.le ab.2) (zero_le_one.trans hKtot_1)
              have hfac_ab := factorial_mul_le_factorial_add ab.1 ab.2
              have hgev_ab : K_tot ^ (ab.1 + ab.2) * ((ab.1 + ab.2).factorial : ℝ) *
                  (‖z0‖ ^ (ab.1 + ab.2))⁻¹ ≤ (1 / 8 : ℝ) ^ J :=
                gevrey_conv_term_le hz_pos hKtot_1 (by positivity : 0 < 32 * prop) hprop_Ktot
                  hJz0_32 hJ_ab (by omega)
              rw [norm_mul, norm_mul, hexp_n]
              calc (‖z0‖ ^ (ab.1 + ab.2))⁻¹ *
                    ‖additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) ab.1 (X_fn z0)‖ *
                    ‖(B.polynomial (e.val + 1) k.val ab.2 (X_fn z0)).eval
                      (Complex.log z0 - Complex.log q)‖
                  ≤ (‖z0‖ ^ (ab.1 + ab.2))⁻¹ * (K_A ^ (ab.1 + 1) * (ab.1.factorial : ℝ)) *
                      ((B.constant ^ (ab.2 + 1) * (ab.2.factorial : ℝ)) * (20 * ‖Q‖) ^ L) := by
                    refine mul_le_mul
                      (mul_le_mul_of_nonneg_left hA_gev (by positivity))
                      (hev.trans (mul_le_mul hB_gev hpl (by positivity)
                        (mul_nonneg (pow_nonneg B.constant_positive.le _) (Nat.cast_nonneg _))))
                      (norm_nonneg _)
                      (mul_nonneg (by positivity)
                        (mul_nonneg (pow_nonneg (A.formal.constant_positive L _).le _)
                          (Nat.cast_nonneg _)))
                _ ≤ (‖z0‖ ^ (ab.1 + ab.2))⁻¹ * ((K_tot * K_tot ^ ab.1) * (ab.1.factorial : ℝ)) *
                      (((K_tot * K_tot ^ ab.2) * (ab.2.factorial : ℝ)) * (20 * ‖Q‖) ^ L) := by
                    have hKt0 : 0 ≤ K_tot := zero_le_one.trans hKtot_1
                    refine mul_le_mul
                      (mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_right hKA_pow (Nat.cast_nonneg _)) (by positivity))
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right hKB_pow (Nat.cast_nonneg _)) (by positivity))
                      (mul_nonneg (mul_nonneg (pow_nonneg B.constant_positive.le _) (Nat.cast_nonneg _))
                        (by positivity))
                      (mul_nonneg (by positivity)
                        (mul_nonneg (mul_nonneg hKt0 (pow_nonneg hKt0 _)) (Nat.cast_nonneg _)))
                _ = K_tot ^ 2 * (20 * ‖Q‖) ^ L *
                      (K_tot ^ (ab.1 + ab.2) * ((ab.1.factorial : ℝ) * (ab.2.factorial : ℝ)) *
                        (‖z0‖ ^ (ab.1 + ab.2))⁻¹) := by
                    rw [pow_add]; ring
                _ ≤ K_tot ^ 2 * (20 * ‖Q‖) ^ L *
                      (K_tot ^ (ab.1 + ab.2) * ((ab.1 + ab.2).factorial : ℝ) *
                        (‖z0‖ ^ (ab.1 + ab.2))⁻¹) := by
                    refine mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hfac_ab (by positivity)) (by positivity))
                      (by positivity)
                _ ≤ K_tot ^ 2 * (20 * ‖Q‖) ^ L * (1 / 8 : ℝ) ^ J :=
                    mul_le_mul_of_nonneg_left hgev_ab (by positivity)
            have hsum_ab : ‖∑ ab ∈ S_ab,
                Complex.exp (-Complex.log z0) ^ (ab.1 + ab.2) *
                  additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) ab.1 (X_fn z0) *
                  (B.polynomial (e.val + 1) k.val ab.2 (X_fn z0)).eval
                    (Complex.log z0 - Complex.log q)‖ ≤
                K_tot ^ 2 * (20 * ‖Q‖) ^ L * Real.exp (-(δ₀ * ‖Q‖)) := by
              have h1 := (norm_sum_le S_ab _).trans (Finset.sum_le_card_nsmul S_ab _ _ hab_bd)
              rw [nsmul_eq_mul] at h1
              have hcard : (S_ab.card : ℝ) ≤ (J : ℝ) * (J : ℝ) := by
                have hle : S_ab.card ≤ (Finset.range J ×ˢ Finset.range J).card :=
                  Finset.card_filter_le _ _
                rw [Finset.card_product, Finset.card_range] at hle
                exact_mod_cast hle
              calc ‖∑ ab ∈ S_ab, _‖
                  ≤ (S_ab.card : ℝ) * (K_tot ^ 2 * (20 * ‖Q‖) ^ L * (1 / 8 : ℝ) ^ J) := h1
                _ ≤ ((J : ℝ) * (J : ℝ)) * (K_tot ^ 2 * (20 * ‖Q‖) ^ L * (1 / 8 : ℝ) ^ J) :=
                    mul_le_mul_of_nonneg_right hcard (by positivity)
                _ = K_tot ^ 2 * (20 * ‖Q‖) ^ L * ((J : ℝ) * (J : ℝ) * (1 / 8 : ℝ) ^ J) := by ring
                _ ≤ K_tot ^ 2 * (20 * ‖Q‖) ^ L * (1 / 2 : ℝ) ^ J :=
                    mul_le_mul_of_nonneg_left (sq_mul_inv_eight_pow_le_half_pow J) (by positivity)
                _ ≤ K_tot ^ 2 * (20 * ‖Q‖) ^ L * Real.exp (-(δ₀ * ‖Q‖)) :=
                    mul_le_mul_of_nonneg_left hJ_exp (by positivity)
            calc ‖z0⁻¹‖ * ‖Complex.exp ((slowWordDegree (wordDegrees w_word) e.val k.val : ℂ) *
                    Complex.log z0)‖ * ‖∑ ab ∈ S_ab, _‖
                ≤ 1 * (10 * ‖Q‖) ^ M_anch *
                    (K_tot ^ 2 * (20 * ‖Q‖) ^ L * Real.exp (-(δ₀ * ‖Q‖))) :=
                  mul_le_mul (mul_le_mul hz_inv1 hexp_d (norm_nonneg _) zero_le_one)
                    hsum_ab (norm_nonneg _) (by positivity)
              _ = C_conv * ‖Q‖ ^ N_conv * Real.exp (-(δ₀ * ‖Q‖)) := by
                  dsimp [C_conv, N_conv]
                  rw [mul_pow, mul_pow, pow_add]; ring
          -- Combine the three derivative pieces
          have hpow1 : ‖Q‖ ^ N_hom ≤ ‖Q‖ ^ N_der :=
            pow_le_pow_right₀ hQ1 (le_max_left _ _)
          have hpow2 : ‖Q‖ ^ N_rem ≤ ‖Q‖ ^ N_der :=
            pow_le_pow_right₀ hQ1 ((le_max_left _ _).trans (le_max_right _ _))
          have hpow3 : ‖Q‖ ^ N_conv ≤ ‖Q‖ ^ N_der :=
            pow_le_pow_right₀ hQ1 ((le_max_right _ _).trans (le_max_right _ _))
          have hChom_nn : 0 ≤ C_hom := by
            dsimp [C_hom]; have := (hClb_spec e).1; positivity
          have hCrem_nn : 0 ≤ C_rem := by
            dsimp [C_rem]; have := (hFlr_spec e).2.2.1; positivity
          have hCconv_nn : 0 ≤ C_conv := by dsimp [C_conv]; positivity
          rw [hE'_decomp]
          calc ‖(A_act * P_pow) * E_next + P_pow * (A_act - A_part) * T_next + R_conv z0‖
              ≤ ‖(A_act * P_pow) * E_next‖ + ‖P_pow * (A_act - A_part) * T_next‖ + ‖R_conv z0‖ := by
                linarith [norm_add_le ((A_act * P_pow) * E_next + P_pow * (A_act - A_part) * T_next)
                  (R_conv z0), norm_add_le ((A_act * P_pow) * E_next)
                  (P_pow * (A_act - A_part) * T_next)]
            _ ≤ C_hom * ‖Q‖ ^ N_hom * Real.exp (-(δ₀ * ‖Q‖)) +
                  C_rem * ‖Q‖ ^ N_rem * Real.exp (-(δ₀ * ‖Q‖)) +
                  C_conv * ‖Q‖ ^ N_conv * Real.exp (-(δ₀ * ‖Q‖)) :=
                add_le_add (add_le_add hterm1 hterm2) hterm3
            _ ≤ C_hom * ‖Q‖ ^ N_der * Real.exp (-(δ₀ * ‖Q‖)) +
                  C_rem * ‖Q‖ ^ N_der * Real.exp (-(δ₀ * ‖Q‖)) +
                  C_conv * ‖Q‖ ^ N_der * Real.exp (-(δ₀ * ‖Q‖)) := by
                refine add_le_add (add_le_add ?_ ?_) ?_
                · exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow1 hChom_nn) (Real.exp_pos _).le
                · exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow2 hCrem_nn) (Real.exp_pos _).le
                · exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow3 hCconv_nn) (Real.exp_pos _).le
            _ = C_der * ‖Q‖ ^ N_der * Real.exp (-(δ₀ * ‖Q‖)) := by dsimp [C_der]; ring
        -- Quadrature bound along [R, W]
        have hCder_nn : 0 ≤ C_der * ‖Q‖ ^ N_der * Real.exp (-(δ₀ * ‖Q‖)) := by
          dsimp [C_der, C_hom, C_rem, C_conv]
          have := (hClb_spec e).1
          have := (hFlr_spec e).2.2.1
          positivity
        have hquad := segment_quadrature_bound_on_segment hCder_nn hE_der hE'_bd s hs
        have hW2 : ‖W‖ ≤ 2 * ‖Q‖ := by
          obtain ⟨hWQ_eq, _, _, _, _⟩ :=
            outerSegment_geometry P hc' hcc Pc C upper hqQ hQ_cut hw hR1 hR2 hqR hv
          obtain ⟨_, _, hU_bds⟩ := residualOuterArguments_analytic P hc' hcc C
          have hζ_in : chargeArguments d q Q ∈ Metric.ball 0 (8 * additiveBChargeRadius d) := by
            have hθ1 : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
            have hζ2 : chargeArguments d q Q ∈ Metric.ball 0 (2 * additiveBChargeRadius d) :=
              (chargeArguments_wide (additiveBDenominator_pos S) hθ1 upper hqQ hR2).1
            exact Metric.ball_subset_ball
              (by linarith [additiveBChargeRadius_ge_sixteen d]) hζ2
          have hU_lt := (hU_bds _ hζ_in w hw).1
          set U' := residualOuterUnit S (chargeArguments d q Q) y
          have hW_eq' : W = Q * U' := hWQ_eq
          have hUn : ‖U'‖ ≤ 2 := by
            have h1 : |‖U'‖ - 1| ≤ 1 / 8 := by
              simpa only [norm_one] using (abs_norm_sub_norm_le U' (1 : ℂ)).trans hU_lt.le
            linarith only [ (abs_le.mp h1).2 ]
          rw [hW_eq', norm_mul]
          calc ‖Q‖ * ‖U'‖ ≤ ‖Q‖ * 2 := mul_le_mul_of_nonneg_left hUn hQ_pos.le
            _ = 2 * ‖Q‖ := by ring
        have hWR_10 : ‖W - (R : ℂ)‖ ≤ 10 * ‖Q‖ := by
          have hR_pos : 0 < R := by linarith
          have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
          calc ‖W - (R : ℂ)‖ ≤ ‖W‖ + ‖(R : ℂ)‖ := norm_sub_le _ _
            _ ≤ 2 * ‖Q‖ + 8 * ‖Q‖ := by rw [hRn]; linarith
            _ = 10 * ‖Q‖ := by ring
        have hp_anch : ‖Q‖ ^ N_anch ≤ ‖Q‖ ^ N_tot := pow_le_pow_right₀ hQ1 (le_max_left _ _)
        have hp_der : ‖Q‖ ^ (N_der + 1) ≤ ‖Q‖ ^ N_tot := pow_le_pow_right₀ hQ1 (le_max_right _ _)
        have hCder0 : 0 ≤ C_der := by
          dsimp [C_der, C_hom, C_rem, C_conv]
          have := (hClb_spec e).1
          have := (hFlr_spec e).2.2.1
          positivity
        calc ‖E_fn z_s‖
            ≤ ‖E_fn (R : ℂ)‖ + (C_der * ‖Q‖ ^ N_der * Real.exp (-(δ₀ * ‖Q‖))) * ‖W - (R : ℂ)‖ :=
              hquad
          _ ≤ C_anch * ‖Q‖ ^ N_anch * Real.exp (-(δ₀ * ‖Q‖)) +
                (C_der * ‖Q‖ ^ N_der * Real.exp (-(δ₀ * ‖Q‖))) * (10 * ‖Q‖) :=
              add_le_add hE0_le (mul_le_mul_of_nonneg_left hWR_10 hCder_nn)
          _ = C_anch * ‖Q‖ ^ N_anch * Real.exp (-(δ₀ * ‖Q‖)) +
                (10 * C_der) * ‖Q‖ ^ (N_der + 1) * Real.exp (-(δ₀ * ‖Q‖)) := by
              rw [pow_succ]; ring
          _ ≤ C_anch * ‖Q‖ ^ N_tot * Real.exp (-(δ₀ * ‖Q‖)) +
                (10 * C_der) * ‖Q‖ ^ N_tot * Real.exp (-(δ₀ * ‖Q‖)) :=
              add_le_add
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hp_anch (by positivity)) (Real.exp_pos _).le)
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hp_der (by positivity)) (Real.exp_pos _).le)
          _ = C_tot * ‖Q‖ ^ N_tot * Real.exp (-(δ₀ * ‖Q‖)) := by dsimp [C_tot]; ring
  -- Evaluate hind at i = 0, s = 1 (z_1 = W) and absorb ‖Q‖ ^ N_0 into exp(-(δ₀/2) * ‖Q‖)
  obtain ⟨C_0, N_0, hC_0, h0_bd⟩ := hind k.val 0 (Nat.zero_le _) (Nat.sub_zero k.val)
  refine ⟨T_base, δ₀ / 2, C_0 * (N_0.factorial : ℝ) * (2 / δ₀) ^ N_0,
    half_pos hδ₀_pos, by positivity, ?_⟩
  intro q Q hqQ hT w hw R hR1 hR2 hqR v hv J hJ1 hJ2 y W
  have hQ_cut : max 32 (passageCut S Pc) < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT
  obtain ⟨_, _, _, hformal_W, hseg⟩ :=
    outerSegment_geometry P hc' hcc Pc C upper hqQ hQ_cut hw hR1 hR2 hqR hv
  have hlogW : T.geometry.logarithm upper ‖q‖ (16 * R) W = Complex.log W := by
    simpa using (hseg 1 ⟨zero_le_one, le_rfl⟩).2.2.2.1
  have hs1 := h0_bd q Q hqQ hT w hw R hR1 hR2 hqR v hv J hJ1 hJ2 1 ⟨zero_le_one, le_rfl⟩
  have hz1_eq : (R : ℂ) + ((1 : ℝ) : ℂ) * (W - (R : ℂ)) = W := by simp
  dsimp only at hs1
  rw [hz1_eq, hformal_W, hlogW] at hs1
  change ‖wordFundamentalMatrix P upper R q Q y v w_word ε W 0 k -
      B.truncation 0 k.val J
        (residualOuterFormalArguments S (chargeArguments d q Q) y v)
        (Complex.log W) (Complex.log q)‖ ≤
      C_0 * ‖Q‖ ^ N_0 * Real.exp (-(δ₀ * ‖Q‖)) at hs1
  have habs := pow_mul_exp_neg_le hδ₀_pos (norm_nonneg Q) N_0
  calc ‖wordFundamentalMatrix P upper R q Q y v w_word ε W 0 k -
        B.truncation 0 k.val J
          (residualOuterFormalArguments S (chargeArguments d q Q) y v)
          (Complex.log W) (Complex.log q)‖
      ≤ C_0 * (‖Q‖ ^ N_0 * Real.exp (-(δ₀ * ‖Q‖))) := hs1.trans_eq (by ring)
    _ ≤ C_0 * ((N_0.factorial : ℝ) * (2 / δ₀) ^ N_0 * Real.exp (-(δ₀ / 2 * ‖Q‖))) :=
        mul_le_mul_of_nonneg_left habs hC_0.le
    _ = C_0 * (N_0.factorial : ℝ) * (2 / δ₀) ^ N_0 * Real.exp (-(δ₀ / 2 * ‖Q‖)) := by ring

private lemma sum_range_Ico_swap {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → M) :
    (∑ a ∈ Finset.range (N + 1), ∑ l ∈ Finset.Ico a (N + 1), f l a) =
      ∑ l ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (l + 1), f l a := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun al _ => ⟨al.2, al.1⟩) ?_ ?_ ?_ ?_
  · intro al hal
    rcases Finset.mem_sigma.mp hal with ⟨_, hl⟩
    rcases Finset.mem_Ico.mp hl with ⟨hal_le, hl_lt⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hl_lt,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hal_le)⟩
  · intro al₁ _ al₂ _ heq
    have h1 : al₁.2 = al₂.2 := congrArg Sigma.fst heq
    have h2 : al₁.1 = al₂.1 := heq_iff_eq.mp (Sigma.mk.inj_iff.mp heq).2
    exact Sigma.ext h2 (heq_of_eq h1)
  · intro la hla
    rcases Finset.mem_sigma.mp hla with ⟨hl, ha⟩
    have hl_lt : la.1 < N + 1 := Finset.mem_range.mp hl
    have ha_le : la.2 ≤ la.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    refine ⟨⟨la.2, la.1⟩, ?_, rfl⟩
    refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_Ico.mpr ⟨ha_le, hl_lt⟩⟩
    dsimp only
    exact Finset.mem_range.mpr (by omega)
  · intro _ _; rfl

private lemma isAtomic_formalPolyCoeff_at_H0
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (n : ℕ)
    (u_dummy : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ) (T₁ : ℝ)
    (hflow : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
        (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper → T₁ < ‖Q‖ →
      ∀ w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
        IsDummyTruncatedFlow T n upper R q Q (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w)))
    {L : ℕ} (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1)) (j l : ℕ) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
    IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      (B.polynomial 0 k.val j
        (residualOuterFormalArguments S (chargeArguments d q Q)
          (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w) 0 0))).coeff l) := by
  intro d r θ₀ s₀ α₀ room B
  have hd : 0 < d := additiveBDenominator_pos S
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (additiveBChargeRadius_ge_sixteen d)
  have hθ1 : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  have hθ0 : 0 ≤ θ₀ := by linarith
  obtain ⟨I_H0, hI_mem, hI_mem0, hI_link⟩ :=
    exists_pureLeftFactor_ordinary P hc' hcc Pc C upper n u_dummy T₁ hflow
  obtain ⟨_, hX_an, hU_bds⟩ := residualOuterArguments_analytic P hc' hcc C
  let ρ_c : ℝ := 4 * P.ordinaryRadius
  have hρc_pos : 0 < ρ_c := by positivity [P.ordinaryRadius_positive]
  let c0 : ComplexSpace 1 := fun _ => (S.stateCenter : ℂ)
  let proj0 : ComplexSpace 1 →L[ℂ] ℂ := ContinuousLinearMap.proj (0 : Fin 1)
  let G_c : ℝ := max 1 (B.constant ^ (j + 1) * (j.factorial : ℝ))
  have hGc1 : 1 ≤ G_c := le_max_left 1 _
  have hGc_le : B.constant ^ (j + 1) * (j.factorial : ℝ) ≤ G_c := le_max_right 1 _
  let val_fn : (Fin 5 → ℂ) → ComplexSpace a → ComplexSpace 1 → ℂ := fun ζ w u =>
    (B.polynomial 0 k.val j
      (residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0))).coeff l
  have hval_an : AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => val_fn p.1 p.2.1 p.2.2)
      (Metric.ball 0 (8 * r) ×ˢ room ×ˢ Metric.ball c0 ρ_c) := by
    intro p hp
    have hu0 : p.2.2 0 ∈ Metric.ball (S.stateCenter : ℂ) ρ_c :=
      (mem_ball_fin1_iff hρc_pos).mp hp.2.2
    let p_rest_clm : ((Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1) →L[ℂ]
        ComplexSpace a × ComplexSpace 1 :=
      ContinuousLinearMap.snd ℂ (Fin 5 → ℂ) _
    let φX_clm : ((Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1) →L[ℂ]
        ((Fin 5 → ℂ) × ComplexSpace a × ℂ) :=
      (ContinuousLinearMap.fst ℂ (Fin 5 → ℂ) _).prod
        (((ContinuousLinearMap.fst ℂ (ComplexSpace a) _).comp p_rest_clm).prod
          (proj0.comp ((ContinuousLinearMap.snd ℂ (ComplexSpace a) _).comp p_rest_clm)))
    have hXp_an : AnalyticAt ℂ
        (fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
          residualOuterFormalArguments S x.1 (additiveBComplexBounded C x.2.1) (proj0 x.2.2)) p :=
      (hX_an (p.1, p.2.1, p.2.2 0) ⟨hp.1, hp.2.1, hu0⟩).comp
        (f := fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
          (x.1, x.2.1, proj0 x.2.2))
        (φX_clm.analyticAt p)
    obtain ⟨hp_sl, hp_or⟩ := (hU_bds p.1 hp.1 p.2.1 hp.2.1).2.2 (p.2.2 0) hu0
    have hp_B1 : ‖fun a_i : Fin (S.slow.count + 1) =>
        residualOuterFormalArguments S p.1 (additiveBComplexBounded C p.2.1) (p.2.2 0)
          (Fin.castAdd (1 + S.ordinaryDimension) a_i)‖ < B.profileRadius :=
      hp_sl.trans_le ((by linarith [P.profileRadius_positive] : P.profileRadius ≤ 8 * P.profileRadius).trans
        (P.formal_profile L (wordEntries w_word) (wordDegrees w_word)))
    have hp_B2 : ‖(fun a_i : Fin (1 + S.ordinaryDimension) =>
        residualOuterFormalArguments S p.1 (additiveBComplexBounded C p.2.1) (p.2.2 0)
          (Fin.natAdd (S.slow.count + 1) a_i)) - additiveBSlowCenter S‖ < B.parameterRadius :=
      hp_or.trans_le ((by linarith [P.ordinaryRadius_positive] : 4 * P.ordinaryRadius ≤ 8 * P.ordinaryRadius).trans
        (P.formal_ordinary L (wordEntries w_word) (wordDegrees w_word)))
    exact (B.analytic 0 k.val j l (Nat.zero_le _) (Nat.le_of_lt_succ k.isLt) _
      ⟨hp_B1, hp_B2⟩).comp
      (f := fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
        residualOuterFormalArguments S x.1 (additiveBComplexBounded C x.2.1) (proj0 x.2.2)) hXp_an
  have hval_bd : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room,
      ∀ u ∈ Metric.ball c0 ρ_c, ‖val_fn ζ w u‖ ≤ G_c := by
    intro ζ hζ w hw u hu
    have hu0 : u 0 ∈ Metric.ball (S.stateCenter : ℂ) ρ_c := (mem_ball_fin1_iff hρc_pos).mp hu
    obtain ⟨hp_sl, hp_or⟩ := (hU_bds ζ hζ w hw).2.2 (u 0) hu0
    have hp_B1 : ‖fun a_i : Fin (S.slow.count + 1) =>
        residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0)
          (Fin.castAdd (1 + S.ordinaryDimension) a_i)‖ < B.profileRadius :=
      hp_sl.trans_le ((by linarith [P.profileRadius_positive] : P.profileRadius ≤ 8 * P.profileRadius).trans
        (P.formal_profile L (wordEntries w_word) (wordDegrees w_word)))
    have hp_B2 : ‖(fun a_i : Fin (1 + S.ordinaryDimension) =>
        residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0)
          (Fin.natAdd (S.slow.count + 1) a_i)) - additiveBSlowCenter S‖ < B.parameterRadius :=
      hp_or.trans_le ((by linarith [P.ordinaryRadius_positive] : 4 * P.ordinaryRadius ≤ 8 * P.ordinaryRadius).trans
        (P.formal_ordinary L (wordEntries w_word) (wordDegrees w_word)))
    by_cases hlk : l ≤ k.val
    · have hsingle : ‖val_fn ζ w u‖ ≤
          ∑ l' ∈ Finset.range (k.val - 0 + 1),
            ‖(B.polynomial 0 k.val j
              (residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0))).coeff l'‖ :=
        Finset.single_le_sum
          (f := fun l' => ‖(B.polynomial 0 k.val j
            (residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0))).coeff l'‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
      exact (hsingle.trans (B.gevrey 0 k.val j _ (Nat.zero_le _)
        (Nat.le_of_lt_succ k.isLt) hp_B1 hp_B2)).trans hGc_le
    · have hdeg := B.log_degree 0 k.val j _ (Nat.zero_le _) (Nat.le_of_lt_succ k.isLt) hp_B1 hp_B2
      have h0 : val_fn ζ w u = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, norm_zero]
      positivity
  let O_c : SlowChargeOuterSlots 1 r θ₀ α₀ room upper :=
    { center := c0
      radius := ρ_c
      radius_pos := hρc_pos
      outer := fun m _ ζ w u => if m = 0 then val_fn ζ w u else 0
      outerFormal := fun m n_q ζ w u => if m = 0 ∧ n_q = 0 then val_fn ζ w u else 0
      formalRadius := 8 * r
      formalRadius_gt := by linarith
      gevrey := G_c
      one_le_gevrey := hGc1
      outer_analytic := by
        intro m
        by_cases hm : m = 0
        · subst hm
          have hfn : (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
              if (0 : ℕ) = 0 then val_fn p.2.1 p.2.2.1 p.2.2.2 else 0) =
              fun p => val_fn p.2.1 p.2.2.1 p.2.2.2 := by ext p; rfl
          rw [hfn]
          exact hval_an.comp (analyticOnNhd_snd.mono (Set.subset_univ _)) fun _ hp =>
            ⟨Metric.ball_subset_ball (by linarith) hp.2.1, hp.2.2.1, hp.2.2.2⟩
        · have hfn : (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
              if m = 0 then val_fn p.2.1 p.2.2.1 p.2.2.2 else 0) = fun _ => 0 := by
            ext p; simp [hm]
          rw [hfn]; exact analyticOnNhd_const
      outer_bound := by
        intro m _ ζ w u _ hζ hw hu
        by_cases hm : m = 0
        · subst hm
          simp only [ite_true, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one]
          exact hval_bd ζ (Metric.ball_subset_ball (by linarith) hζ) w hw u hu
        · simp only [hm, ite_false, norm_zero]; positivity
      outerFormal_analytic := by
        intro m n_q
        by_cases hmn : m = 0 ∧ n_q = 0
        · rcases hmn with ⟨rfl, rfl⟩
          have hfn : (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
              if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then val_fn p.1 p.2.1 p.2.2 else 0) =
              fun p => val_fn p.1 p.2.1 p.2.2 := by ext p; rfl
          rw [hfn]; exact hval_an
        · have hfn : (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
              if m = 0 ∧ n_q = 0 then val_fn p.1 p.2.1 p.2.2 else 0) = fun _ => 0 := by
            ext p; simp [hmn]
          rw [hfn]; exact analyticOnNhd_const
      outerFormal_bound := by
        intro m n_q ζ w u hζ hw hu
        by_cases hmn : m = 0 ∧ n_q = 0
        · rcases hmn with ⟨rfl, rfl⟩
          simp only [and_self, ite_true, add_zero, zero_add, pow_one, Nat.factorial_zero,
            Nat.cast_one, mul_one]
          exact hval_bd ζ hζ w hw u hu
        · simp only [hmn, ite_false, norm_zero]; positivity
      outer_formal := by
        refine ⟨1, one_pos, fun prop hprop_pos _ => ⟨1, 1, one_pos, one_pos, ?_⟩⟩
        intro m q ζ w u hq _ _ _ J hJ1 _
        have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr (additiveInnerRoom_ne_zero_pub hq)
        have hJ_pos : 0 < J := by
          by_contra h0
          have hJ0 : J = 0 := by omega
          subst hJ0
          have : 0 < prop * ‖q‖ := mul_pos hprop_pos hq_pos
          simp only [Nat.cast_zero, mul_zero] at hJ1; linarith
        obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ_pos.ne'
        by_cases hm : m = 0
        · subst hm
          rw [Finset.sum_range_succ']
          have htail : ∑ i ∈ Finset.range s,
              (if (0 : ℕ) = 0 ∧ i + 1 = 0 then val_fn ζ w u else 0) * q⁻¹ ^ (i + 1) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp
          rw [htail]
          simp only [and_self, ite_true, pow_zero, mul_one, zero_add, sub_self, norm_zero]
          positivity
        · have hsum : ∑ n_q ∈ Finset.range (s + 1),
              (if m = 0 ∧ n_q = 0 then val_fn ζ w u else 0) * q⁻¹ ^ n_q = 0 :=
            Finset.sum_eq_zero fun n_q _ => by simp [hm]
          rw [hsum]
          simp only [hm, ite_false, sub_zero, norm_zero]; positivity }
  have hlink_c : ∃ prop₀ : ℝ, 0 < prop₀ ∧
      ∀ prop : ℝ, 0 < prop → prop ≤ prop₀ →
      ∃ T₀ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T₀ < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ v ∈ Metric.ball O_c.center O_c.radius,
        ∀ J : ℕ, prop * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ prop * ‖Q‖ →
          ‖val_fn (chargeArguments d q Q) w v -
            ∑ m ∈ Finset.range J, O_c.outer m q (chargeArguments d q Q) w v * Q⁻¹ ^ m‖ ≤
            constant * Real.exp (-(decay * ‖Q‖)) := by
    refine ⟨1, one_pos, fun prop hprop_pos _ => ⟨1, 1, 1, one_pos, one_pos, ?_⟩⟩
    intro q Q _ hQ w _ _ _ _ _ v _ J hJ1 _
    have hQ_pos : 0 < ‖Q‖ := by linarith
    have hJ_pos : 0 < J := by
      by_contra h0
      have hJ0 : J = 0 := by omega
      subst hJ0
      have : 0 < prop * ‖Q‖ := mul_pos hprop_pos hQ_pos
      simp only [Nat.cast_zero, mul_zero] at hJ1; linarith
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ_pos.ne'
    change ‖val_fn (chargeArguments d q Q) w v -
        ∑ m ∈ Finset.range (s + 1),
          (if m = 0 then val_fn (chargeArguments d q Q) w v else 0) * Q⁻¹ ^ m‖ ≤
      1 * Real.exp (-(1 * ‖Q‖))
    rw [Finset.sum_range_succ']
    have htail : ∑ i ∈ Finset.range s,
        (if i + 1 = 0 then val_fn (chargeArguments d q Q) w v else 0) * Q⁻¹ ^ (i + 1) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp
    rw [htail]
    simp only [ite_true, pow_zero, mul_one, zero_add, sub_self, norm_zero]
    positivity
  have hrad_half : P.ordinaryRadius / 8 ≤ O_c.radius / 2 := by
    change P.ordinaryRadius / 8 ≤ (4 * P.ordinaryRadius) / 2
    linarith [P.ordinaryRadius_positive]
  have hat := isAtomic_ofOneSlot hd hr_pos hθ0 (0, 0, 0, 0) O_c I_H0
    (fun _ q Q w u_0 => val_fn (chargeArguments d q Q) w (fun _ => u_0))
    (fun R q Q w => u_dummy R q Q (additiveBComplexBounded C w) 0 0)
    (fun R q z w hv hw => (hI_mem R q z w hv hw).trans hrad_half)
    (fun z w hz hw => (hI_mem0 z w (lt_of_lt_of_le hz (min_le_right _ _)) hw).trans hrad_half)
    hlink_c hI_link
  refine isAtomic_congr hat 0 fun _ _ _ _ _ _ _ _ _ _ => ?_
  rw [chargePrefactor_zero_eq_one, one_mul]

private def wordOuterHead
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A)
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1))
    (q Q : ℂ) (w : ComplexSpace a) (u_0 : ℂ) : ℂ :=
  let d := additiveBDenominator S
  let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
  let y := additiveBComplexBounded C w
  let ζ := chargeArguments d q Q
  let U' := residualOuterUnit S ζ y
  let X' := residualOuterFormalArguments S ζ y u_0
  ∑ l ∈ Finset.range (k.val + 1), ∑ a_i ∈ Finset.range (l + 1), ∑ j ∈ Finset.range a_i,
    (l.choose a_i : ℂ) * Q⁻¹ ^ j * (Complex.log Q - Complex.log q) ^ a_i *
      U'⁻¹ ^ j * (Complex.log U') ^ (l - a_i) * (B.polynomial 0 k.val j X').coeff l

private lemma isAtomic_wordOuterHead
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (n : ℕ)
    (u_dummy : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ) (T₁ : ℝ)
    (hflow : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
        (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper → T₁ < ‖Q‖ →
      ∀ w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
        IsDummyTruncatedFlow T n upper R q Q (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w)))
    {L : ℕ} (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1)) :
    IsAtomic (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S))
      (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc)
      (additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
      upper
      (fun R q Q w =>
        wordOuterHead P C w_word k q Q w (u_dummy R q Q (additiveBComplexBounded C w) 0 0)) := by
  let d := additiveBDenominator S
  let r := additiveBChargeRadius d
  let θ₀ := additiveBChargeTheta0 Pc
  let s₀ := additiveBChargeSlope0 S Pc
  let α₀ := additiveBChargeAngle0 Pc
  let room := additiveBChargeRoom C
    (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
    (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
  let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
  have hd : 0 < d := additiveBDenominator_pos S
  have hd_ne : d ≠ 0 := hd.ne'
  have hr : additiveAChargeRadius d ≤ r := le_of_eq rfl
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (additiveBChargeRadius_ge_sixteen d)
  have hθ1 : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  obtain ⟨hU_an, _, hU_bds⟩ := residualOuterArguments_analytic P hc' hcc C
  unfold wordOuterHead
  refine isAtomic_finset_sum (Finset.range (k.val + 1)) _ fun l _ => ?_
  refine isAtomic_finset_sum (Finset.range (l + 1)) _ fun a_i _ => ?_
  refine isAtomic_finset_sum (Finset.range a_i) _ fun j _ => ?_
  have hcoeff_at := isAtomic_formalPolyCoeff_at_H0 P hc' hcc Pc C upper n u_dummy T₁ hflow
    w_word k j l
  have hpref_sum_at : IsAtomic d r θ₀ s₀ α₀ room upper (fun _ q Q w =>
      ∑ b ∈ Finset.range (a_i + 1),
        chargePrefactor d (0, -(j : ℤ) * (d : ℤ), a_i - b, b) q Q *
          ((l.choose a_i : ℂ) * (a_i.choose b : ℂ) * (-1 : ℂ) ^ (a_i - b) *
            (residualOuterUnit S (chargeArguments d q Q) (additiveBComplexBounded C w))⁻¹ ^ j *
            (Complex.log (residualOuterUnit S (chargeArguments d q Q)
              (additiveBComplexBounded C w))) ^ (l - a_i))) := by
    refine isAtomic_finset_sum (Finset.range (a_i + 1)) _ fun b _ => ?_
    let g_b : (Fin 5 → ℂ) → ComplexSpace a → ℂ := fun ζ w =>
      (l.choose a_i : ℂ) * (a_i.choose b : ℂ) * (-1 : ℂ) ^ (a_i - b) *
        (residualOuterUnit S ζ (additiveBComplexBounded C w))⁻¹ ^ j *
        (Complex.log (residualOuterUnit S ζ (additiveBComplexBounded C w))) ^ (l - a_i)
    have hgb_an : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => g_b p.1 p.2)
        (Metric.ball 0 (8 * r) ×ˢ room) := by
      intro p hp
      obtain ⟨hUl, hUs, _⟩ := hU_bds p.1 hp.1 p.2 hp.2
      have hUne : residualOuterUnit S p.1 (additiveBComplexBounded C p.2) ≠ 0 := by
        intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hUl; norm_num at hUl
      have hUa := hU_an p hp
      exact (analyticAt_const.mul ((hUa.inv hUne).pow j)).mul ((hUa.clog hUs).pow (l - a_i))
    have hgb_bd : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room,
        ‖g_b ζ w‖ ≤ (2 : ℝ) ^ l * (2 : ℝ) ^ a_i * (2 : ℝ) ^ j * (5 : ℝ) ^ (l - a_i) := by
      intro ζ hζ w hw
      obtain ⟨hUl, _, _⟩ := hU_bds ζ hζ w hw
      have hch1 : ‖(l.choose a_i : ℂ)‖ ≤ (2 : ℝ) ^ l := by
        rw [Complex.norm_natCast]
        exact_mod_cast Nat.choose_le_two_pow l a_i
      have hch2 : ‖(a_i.choose b : ℂ)‖ ≤ (2 : ℝ) ^ a_i := by
        rw [Complex.norm_natCast]
        exact_mod_cast Nat.choose_le_two_pow a_i b
      have hUinv : ‖(residualOuterUnit S ζ (additiveBComplexBounded C w))⁻¹‖ ≤ 2 := by
        rw [norm_inv]
        have h1 : |‖residualOuterUnit S ζ (additiveBComplexBounded C w)‖ - 1| ≤ 1 / 8 := by
          simpa only [norm_one] using
            (abs_norm_sub_norm_le (residualOuterUnit S ζ (additiveBComplexBounded C w)) (1 : ℂ)).trans hUl.le
        have hpos : 0 < ‖residualOuterUnit S ζ (additiveBComplexBounded C w)‖ := by
          linarith [(abs_le.mp h1).1]
        rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]
        linarith [(abs_le.mp h1).1]
      have hlog5 : ‖Complex.log (residualOuterUnit S ζ (additiveBComplexBounded C w))‖ ≤ 5 :=
        norm_log_near_one_le_five hUl
      dsimp only [g_b]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
        norm_pow, norm_pow]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul hch1 hch2 (norm_nonneg _) (by positivity))
          (pow_le_pow_left₀ (norm_nonneg _) hUinv j) (by positivity) (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) hlog5 _) (by positivity) (by positivity)
    exact isAtomic_prefactor_analytic_zeta hr_pos
      (0, -(j : ℤ) * (d : ℤ), a_i - b, b) hgb_an hgb_bd
  refine isAtomic_congr (isAtomic_mul hd hr hθ1 hpref_sum_at hcoeff_at) 1 ?_
  intro q Q hqQ _ w _ R _ _ _
  obtain ⟨_, hQ_ne, _⟩ := wideClockRoom_clocks_ne_zero hθ1 hqQ
  have hQinv_pow : Q⁻¹ ^ j = chargePower d (-(j : ℤ) * (d : ℤ)) Q := by
    unfold chargePower
    have hd_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
    rw [Complex.cpow_def_of_ne_zero hQ_ne]
    have hexp_eq : Complex.log Q * (((-(j : ℤ) * (d : ℤ) : ℤ) : ℂ) / (d : ℂ)) =
        (j : ℂ) * (-Complex.log Q) := by
      push_cast; field_simp
    rw [hexp_eq, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_log hQ_ne]
  have hbinom : (Complex.log Q - Complex.log q) ^ a_i =
      ∑ b ∈ Finset.range (a_i + 1),
        (a_i.choose b : ℂ) * (-1 : ℂ) ^ (a_i - b) *
          (Complex.log q) ^ (a_i - b) * (Complex.log Q) ^ b := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [neg_eq_neg_one_mul (Complex.log q), mul_pow]
    ring
  rw [Finset.sum_mul]
  rw [hQinv_pow, hbinom]
  have hlhs : (l.choose a_i : ℂ) * chargePower d (-(j : ℤ) * (d : ℤ)) Q *
      (∑ b ∈ Finset.range (a_i + 1),
        (a_i.choose b : ℂ) * (-1 : ℂ) ^ (a_i - b) *
          Complex.log q ^ (a_i - b) * Complex.log Q ^ b) *
      (residualOuterUnit S (chargeArguments d q Q) (additiveBComplexBounded C w))⁻¹ ^ j *
      Complex.log (residualOuterUnit S (chargeArguments d q Q)
        (additiveBComplexBounded C w)) ^ (l - a_i) *
      (B.polynomial 0 k.val j
        (residualOuterFormalArguments S (chargeArguments d q Q)
          (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w) 0 0))).coeff l =
      ∑ b ∈ Finset.range (a_i + 1),
        (chargePrefactor d (0, -(j : ℤ) * (d : ℤ), a_i - b, b) q Q *
          ((l.choose a_i : ℂ) * (a_i.choose b : ℂ) * (-1 : ℂ) ^ (a_i - b) *
            (residualOuterUnit S (chargeArguments d q Q)
              (additiveBComplexBounded C w))⁻¹ ^ j *
            Complex.log (residualOuterUnit S (chargeArguments d q Q)
              (additiveBComplexBounded C w)) ^ (l - a_i))) *
        (B.polynomial 0 k.val j
          (residualOuterFormalArguments S (chargeArguments d q Q)
            (additiveBComplexBounded C w)
            (u_dummy R q Q (additiveBComplexBounded C w) 0 0))).coeff l := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold chargePrefactor
    rw [chargePower_zero_exp, one_mul]
    ring
  exact hlhs

private def wordOuterTailFormal
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A)
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1))
    (m n_q : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (u : ComplexSpace 1) : ℂ :=
  let d := additiveBDenominator S
  let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
  if n_q ≤ k.val then
    ∑ l ∈ Finset.Ico n_q (k.val + 1),
      (l.choose n_q : ℂ) * (ζ 0 ^ (d - 1) * ζ 1) ^ n_q *
        (residualOuterUnit S ζ (additiveBComplexBounded C w))⁻¹ ^ (m + n_q) *
        (Complex.log (residualOuterUnit S ζ (additiveBComplexBounded C w))) ^ (l - n_q) *
        (B.polynomial 0 k.val (m + n_q)
          (residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0))).coeff l
  else 0

private def wordOuterTailOuter
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A)
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1))
    (m : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (u : ComplexSpace 1) : ℂ :=
  ∑ n_q ∈ Finset.range (k.val + 1), wordOuterTailFormal P C w_word k m n_q ζ w u * q⁻¹ ^ n_q

private def wordOuterG0
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1)) : ℝ :=
  let d := additiveBDenominator S
  let r := additiveBChargeRadius d
  let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
  let K_B1 : ℝ := max 1 B.constant
  let C_f0 : ℝ := ((k.val + 1 : ℝ) * (2 : ℝ) ^ k.val * ((8 * r) ^ d) ^ k.val * (5 : ℝ) ^ k.val)
  max 1 (C_f0 * (2 * K_B1) * (2 ^ k.val : ℝ))

private lemma wordOuterTailFormal_analytic
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1)) (m n_q : ℕ) :
    AnalyticOnNhd ℂ
      (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
        wordOuterTailFormal P C w_word k m n_q p.1 p.2.1 p.2.2)
      (Metric.ball 0 (8 * additiveBChargeRadius (additiveBDenominator S)) ×ˢ
        additiveBChargeRoom C
          (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
            (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
          (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) ×ˢ
        Metric.ball (fun _ : Fin 1 => (S.stateCenter : ℂ)) (4 * P.ordinaryRadius)) := by
  let d := additiveBDenominator S
  let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
  let ρ_t : ℝ := 4 * P.ordinaryRadius
  have hρt_pos : 0 < ρ_t := by positivity [P.ordinaryRadius_positive]
  obtain ⟨hU_an, hX_an, hU_bds⟩ := residualOuterArguments_analytic P hc' hcc C
  by_cases hnq : n_q ≤ k.val
  · have hfn : (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
        wordOuterTailFormal P C w_word k m n_q p.1 p.2.1 p.2.2) =
        fun p => ∑ l ∈ Finset.Ico n_q (k.val + 1),
          (l.choose n_q : ℂ) * (p.1 0 ^ (d - 1) * p.1 1) ^ n_q *
            (residualOuterUnit S p.1 (additiveBComplexBounded C p.2.1))⁻¹ ^ (m + n_q) *
            (Complex.log (residualOuterUnit S p.1 (additiveBComplexBounded C p.2.1))) ^ (l - n_q) *
            (B.polynomial 0 k.val (m + n_q)
              (residualOuterFormalArguments S p.1 (additiveBComplexBounded C p.2.1)
                (p.2.2 0))).coeff l := by
      ext p; simp [wordOuterTailFormal, d, B, hnq]
    rw [hfn]
    let pz0 : (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
    let pz1 : (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
    let proj0 : ComplexSpace 1 →L[ℂ] ℂ := ContinuousLinearMap.proj (0 : Fin 1)
    have hpz0 : AnalyticOnNhd ℂ (fun z : Fin 5 → ℂ => z 0) Set.univ :=
      fun z _ => pz0.analyticAt z
    have hpz1 : AnalyticOnNhd ℂ (fun z : Fin 5 → ℂ => z 1) Set.univ :=
      fun z _ => pz1.analyticAt z
    have hp0 : AnalyticOnNhd ℂ (fun u : ComplexSpace 1 => u 0) Set.univ :=
      fun u _ => proj0.analyticAt u
    have hp1 : AnalyticOnNhd ℂ
        (fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => x.1) Set.univ :=
      analyticOnNhd_fst
    have hp2 : AnalyticOnNhd ℂ
        (fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => x.2) Set.univ :=
      analyticOnNhd_snd
    have hp21 : AnalyticOnNhd ℂ
        (fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => x.2.1) Set.univ :=
      analyticOnNhd_fst.comp hp2 (Set.mapsTo_univ _ _)
    have hp22 : AnalyticOnNhd ℂ
        (fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => x.2.2) Set.univ :=
      analyticOnNhd_snd.comp hp2 (Set.mapsTo_univ _ _)
    have hp220 : AnalyticOnNhd ℂ
        (fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => x.2.2 0) Set.univ :=
      hp0.comp hp22 (Set.mapsTo_univ _ _)
    have hz0_an : AnalyticOnNhd ℂ
        (fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => x.1 0) Set.univ :=
      hpz0.comp hp1 (Set.mapsTo_univ _ _)
    have hz1_an : AnalyticOnNhd ℂ
        (fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => x.1 1) Set.univ :=
      hpz1.comp hp1 (Set.mapsTo_univ _ _)
    intro p hp
    obtain ⟨hUl, hUs, hX_b⟩ := hU_bds p.1 hp.1 p.2.1 hp.2.1
    have hUne : residualOuterUnit S p.1 (additiveBComplexBounded C p.2.1) ≠ 0 := by
      intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hUl; norm_num at hUl
    have hu0 : p.2.2 0 ∈ Metric.ball (S.stateCenter : ℂ) ρ_t :=
      (mem_ball_fin1_iff hρt_pos).mp hp.2.2
    obtain ⟨hp_sl, hp_or⟩ := hX_b (p.2.2 0) hu0
    have hp_B1 : ‖fun a_i : Fin (S.slow.count + 1) =>
        residualOuterFormalArguments S p.1 (additiveBComplexBounded C p.2.1) (p.2.2 0)
          (Fin.castAdd (1 + S.ordinaryDimension) a_i)‖ < B.profileRadius :=
      hp_sl.trans_le ((by linarith [P.profileRadius_positive] : P.profileRadius ≤ 8 * P.profileRadius).trans
        (P.formal_profile L (wordEntries w_word) (wordDegrees w_word)))
    have hp_B2 : ‖(fun a_i : Fin (1 + S.ordinaryDimension) =>
        residualOuterFormalArguments S p.1 (additiveBComplexBounded C p.2.1) (p.2.2 0)
          (Fin.natAdd (S.slow.count + 1) a_i)) - additiveBSlowCenter S‖ < B.parameterRadius :=
      hp_or.trans_le ((by linarith [P.ordinaryRadius_positive] : 4 * P.ordinaryRadius ≤ 8 * P.ordinaryRadius).trans
        (P.formal_ordinary L (wordEntries w_word) (wordDegrees w_word)))
    have hz0_a := hz0_an p (Set.mem_univ p)
    have hz1_a := hz1_an p (Set.mem_univ p)
    have hφU : AnalyticAt ℂ
        (fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => (x.1, x.2.1)) p :=
      (hp1 p (Set.mem_univ p)).prod (hp21 p (Set.mem_univ p))
    have hUp_a : AnalyticAt ℂ
        (fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
          residualOuterUnit S x.1 (additiveBComplexBounded C x.2.1)) p :=
      (hU_an (p.1, p.2.1) ⟨hp.1, hp.2.1⟩).comp
        (f := fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => (x.1, x.2.1)) hφU
    have hφX : AnalyticAt ℂ
        (fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => (x.1, x.2.1, x.2.2 0)) p :=
      (hp1 p (Set.mem_univ p)).prod ((hp21 p (Set.mem_univ p)).prod (hp220 p (Set.mem_univ p)))
    have hXp_a : AnalyticAt ℂ
        (fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
          residualOuterFormalArguments S x.1 (additiveBComplexBounded C x.2.1) (x.2.2 0)) p :=
      (hX_an (p.1, p.2.1, p.2.2 0) ⟨hp.1, hp.2.1, hu0⟩).comp
        (f := fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => (x.1, x.2.1, x.2.2 0)) hφX
    refine Finset.analyticAt_fun_sum _ fun l _ => ?_
    have hc_a := (B.analytic 0 k.val (m + n_q) l (Nat.zero_le _) (Nat.le_of_lt_succ k.isLt) _
      ⟨hp_B1, hp_B2⟩).comp
      (f := fun x : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
        residualOuterFormalArguments S x.1 (additiveBComplexBounded C x.2.1) (x.2.2 0)) hXp_a
    exact (((analyticAt_const.mul ((hz0_a.pow (d - 1)).mul hz1_a |>.pow n_q)).mul
      ((hUp_a.inv hUne).pow (m + n_q))).mul ((hUp_a.clog hUs).pow (l - n_q))).mul hc_a
  · have hfn : (fun p : (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
        wordOuterTailFormal P C w_word k m n_q p.1 p.2.1 p.2.2) = fun _ => 0 := by
      ext p; simp [wordOuterTailFormal, hnq]
    rw [hfn]; exact analyticOnNhd_const

private lemma wordOuterTailFormal_bound
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1)) (m n_q : ℕ)
    {ζ : Fin 5 → ℂ}
    (hζ : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * additiveBChargeRadius (additiveBDenominator S)))
    {w : ComplexSpace a}
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    {u : ComplexSpace 1}
    (hu : u ∈ Metric.ball (fun _ : Fin 1 => (S.stateCenter : ℂ)) (4 * P.ordinaryRadius)) :
    ‖wordOuterTailFormal P C w_word k m n_q ζ w u‖ ≤
      (wordOuterG0 P w_word k) ^ (m + n_q + 1) * (m.factorial : ℝ) * (n_q.factorial : ℝ) := by
  let d := additiveBDenominator S
  let r := additiveBChargeRadius d
  let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
  let ρ_t : ℝ := 4 * P.ordinaryRadius
  have hρt_pos : 0 < ρ_t := by positivity [P.ordinaryRadius_positive]
  have hd : 0 < d := additiveBDenominator_pos S
  let K_B1 : ℝ := max 1 B.constant
  let C_f0 : ℝ := ((k.val + 1 : ℝ) * (2 : ℝ) ^ k.val * ((8 * r) ^ d) ^ k.val * (5 : ℝ) ^ k.val)
  let G_0 : ℝ := wordOuterG0 P w_word k
  obtain ⟨_, _, hU_bds⟩ := residualOuterArguments_analytic P hc' hcc C
  by_cases hnq : n_q ≤ k.val
  · unfold wordOuterTailFormal
    simp only [hnq, ↓reduceIte]
    obtain ⟨hUl, _, hX_b⟩ := hU_bds ζ hζ w hw
    have hu0 : u 0 ∈ Metric.ball (S.stateCenter : ℂ) ρ_t := (mem_ball_fin1_iff hρt_pos).mp hu
    obtain ⟨hp_sl, hp_or⟩ := hX_b (u 0) hu0
    have hp_B1 : ‖fun a_i : Fin (S.slow.count + 1) =>
        residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0)
          (Fin.castAdd (1 + S.ordinaryDimension) a_i)‖ < B.profileRadius :=
      hp_sl.trans_le ((by linarith [P.profileRadius_positive] : P.profileRadius ≤ 8 * P.profileRadius).trans
        (P.formal_profile L (wordEntries w_word) (wordDegrees w_word)))
    have hp_B2 : ‖(fun a_i : Fin (1 + S.ordinaryDimension) =>
        residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0)
          (Fin.natAdd (S.slow.count + 1) a_i)) - additiveBSlowCenter S‖ < B.parameterRadius :=
      hp_or.trans_le ((by linarith [P.ordinaryRadius_positive] : 4 * P.ordinaryRadius ≤ 8 * P.ordinaryRadius).trans
        (P.formal_ordinary L (wordEntries w_word) (wordDegrees w_word)))
    have hgev := B.gevrey 0 k.val (m + n_q) _ (Nat.zero_le _) (Nat.le_of_lt_succ k.isLt)
      hp_B1 hp_B2
    have hζn : ‖ζ‖ < 8 * r := by simpa only [mem_ball_zero_iff] using hζ
    have hζ0 : ‖ζ 0‖ ≤ 8 * r := (norm_le_pi_norm ζ 0).trans hζn.le
    have hζ1 : ‖ζ 1‖ ≤ 8 * r := (norm_le_pi_norm ζ 1).trans hζn.le
    have h8r1 : 1 ≤ (8 * r) ^ d := one_le_pow₀ (by linarith [additiveBChargeRadius_ge_sixteen d])
    have hz_prod : ‖ζ 0 ^ (d - 1) * ζ 1‖ ≤ (8 * r) ^ d := by
      rw [norm_mul, norm_pow]
      calc ‖ζ 0‖ ^ (d - 1) * ‖ζ 1‖
          ≤ (8 * r) ^ (d - 1) * (8 * r) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hζ0 _) hζ1 (norm_nonneg _)
              (pow_nonneg (by linarith [additiveBChargeRadius_ge_sixteen d]) _)
        _ = (8 * r) ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]
    have hz_pow : ‖(ζ 0 ^ (d - 1) * ζ 1) ^ n_q‖ ≤ ((8 * r) ^ d) ^ k.val := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hz_prod n_q).trans (pow_le_pow_right₀ h8r1 hnq)
    have hUinv : ‖(residualOuterUnit S ζ (additiveBComplexBounded C w))⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have h1 : |‖residualOuterUnit S ζ (additiveBComplexBounded C w)‖ - 1| ≤ 1 / 8 := by
        simpa only [norm_one] using
          (abs_norm_sub_norm_le (residualOuterUnit S ζ (additiveBComplexBounded C w)) (1 : ℂ)).trans hUl.le
      have hpos : 0 < ‖residualOuterUnit S ζ (additiveBComplexBounded C w)‖ := by
        linarith [(abs_le.mp h1).1]
      rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]
      linarith [(abs_le.mp h1).1]
    have hlog5 : ‖Complex.log (residualOuterUnit S ζ (additiveBComplexBounded C w))‖ ≤ 5 :=
      norm_log_near_one_le_five hUl
    have hl_bd : ∀ l ∈ Finset.Ico n_q (k.val + 1),
        ‖(l.choose n_q : ℂ) * (ζ 0 ^ (d - 1) * ζ 1) ^ n_q *
          (residualOuterUnit S ζ (additiveBComplexBounded C w))⁻¹ ^ (m + n_q) *
          (Complex.log (residualOuterUnit S ζ (additiveBComplexBounded C w))) ^ (l - n_q) *
          (B.polynomial 0 k.val (m + n_q)
            (residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0))).coeff l‖ ≤
        ((2 : ℝ) ^ k.val * ((8 * r) ^ d) ^ k.val * (5 : ℝ) ^ k.val) *
          ((2 * K_B1) ^ (m + n_q + 1) * ((m + n_q).factorial : ℝ)) := by
      intro l hl
      have hl_lt : l < k.val + 1 := (Finset.mem_Ico.mp hl).2
      have hl_le : l ≤ k.val := Nat.lt_succ_iff.mp hl_lt
      have hch : ‖(l.choose n_q : ℂ)‖ ≤ (2 : ℝ) ^ k.val := by
        rw [Complex.norm_natCast]
        have h1 : l.choose n_q ≤ 2 ^ l := Nat.choose_le_two_pow l n_q
        have h2 : 2 ^ l ≤ 2 ^ k.val := Nat.pow_le_pow_right (by norm_num) hl_le
        exact_mod_cast h1.trans h2
      have hU_mn : ‖(residualOuterUnit S ζ (additiveBComplexBounded C w))⁻¹ ^ (m + n_q)‖ ≤
          (2 : ℝ) ^ (m + n_q + 1) := by
        rw [norm_pow]
        calc ‖(residualOuterUnit S ζ (additiveBComplexBounded C w))⁻¹‖ ^ (m + n_q)
            ≤ (2 : ℝ) ^ (m + n_q) := pow_le_pow_left₀ (norm_nonneg _) hUinv _
          _ ≤ (2 : ℝ) ^ (m + n_q + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
      have hlog_l : ‖(Complex.log (residualOuterUnit S ζ (additiveBComplexBounded C w))) ^
          (l - n_q)‖ ≤ (5 : ℝ) ^ k.val := by
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) hlog5 _).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have hc_le : ‖(B.polynomial 0 k.val (m + n_q)
          (residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0))).coeff l‖ ≤
          K_B1 ^ (m + n_q + 1) * ((m + n_q).factorial : ℝ) := by
        have hsingle : ‖(B.polynomial 0 k.val (m + n_q)
            (residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0))).coeff l‖ ≤
            ∑ l' ∈ Finset.range (k.val - 0 + 1),
              ‖(B.polynomial 0 k.val (m + n_q)
                (residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0))).coeff l'‖ :=
          Finset.single_le_sum
            (f := fun l' => ‖(B.polynomial 0 k.val (m + n_q)
              (residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0))).coeff l'‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
        exact (hsingle.trans hgev).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ B.constant_positive.le (le_max_right 1 _) _) (Nat.cast_nonneg _))
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      calc ‖(l.choose n_q : ℂ)‖ * ‖(ζ 0 ^ (d - 1) * ζ 1) ^ n_q‖ *
            ‖(residualOuterUnit S ζ (additiveBComplexBounded C w))⁻¹ ^ (m + n_q)‖ *
            ‖Complex.log (residualOuterUnit S ζ (additiveBComplexBounded C w)) ^ (l - n_q)‖ *
            ‖(B.polynomial 0 k.val (m + n_q)
              (residualOuterFormalArguments S ζ (additiveBComplexBounded C w) (u 0))).coeff l‖
          ≤ (2 : ℝ) ^ k.val * ((8 * r) ^ d) ^ k.val * (2 : ℝ) ^ (m + n_q + 1) *
              (5 : ℝ) ^ k.val * (K_B1 ^ (m + n_q + 1) * ((m + n_q).factorial : ℝ)) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hch hz_pow
              (norm_nonneg _) (by positivity)) hU_mn (norm_nonneg _) (by positivity))
              hlog_l (norm_nonneg _) (by positivity)) hc_le (norm_nonneg _) (by positivity)
        _ = ((2 : ℝ) ^ k.val * ((8 * r) ^ d) ^ k.val * (5 : ℝ) ^ k.val) *
              ((2 * K_B1) ^ (m + n_q + 1) * ((m + n_q).factorial : ℝ)) := by
            rw [mul_pow]; ring
    have hcard_le : ((Finset.Ico n_q (k.val + 1)).card : ℝ) ≤ (k.val + 1 : ℝ) := by
      rw [Nat.card_Ico]
      exact_mod_cast Nat.sub_le (k.val + 1) n_q
    have hsum := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hl_bd)
    rw [nsmul_eq_mul] at hsum
    have hfac_split := factorial_add_le_pow_mul_fact_mul_fact m n_q
    have h2pow_nq : ((2 ^ n_q : ℝ) ^ (m + 1)) ≤ ((2 ^ k.val : ℝ) ^ (m + n_q + 1)) := by
      have h1 : (2 : ℝ) ^ n_q ≤ (2 : ℝ) ^ k.val := pow_le_pow_right₀ (by norm_num) hnq
      calc ((2 ^ n_q : ℝ) ^ (m + 1))
          ≤ ((2 ^ k.val : ℝ) ^ (m + 1)) := pow_le_pow_left₀ (by positivity) h1 (m + 1)
        _ ≤ ((2 ^ k.val : ℝ) ^ (m + n_q + 1)) :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
    have hCf0_ge : 1 ≤ C_f0 := by
      dsimp [C_f0]
      have hk1 : (1 : ℝ) ≤ (k.val + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k.val
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k.val := one_le_pow₀ (by norm_num)
      have h5k : (1 : ℝ) ≤ (5 : ℝ) ^ k.val := one_le_pow₀ (by norm_num)
      have h8rk : (1 : ℝ) ≤ ((8 * r) ^ d) ^ k.val := one_le_pow₀ h8r1
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk1 h2k) h8rk) h5k
    have hG0_base : C_f0 * (2 * K_B1) * (2 ^ k.val : ℝ) ≤ G_0 := le_max_right 1 _
    have hbase_pow : C_f0 * (2 * K_B1) ^ (m + n_q + 1) * ((2 ^ k.val : ℝ) ^ (m + n_q + 1)) ≤
        G_0 ^ (m + n_q + 1) := by
      calc C_f0 * (2 * K_B1) ^ (m + n_q + 1) * ((2 ^ k.val : ℝ) ^ (m + n_q + 1))
          ≤ C_f0 ^ (m + n_q + 1) * (2 * K_B1) ^ (m + n_q + 1) *
              ((2 ^ k.val : ℝ) ^ (m + n_q + 1)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (by positivity)
            exact le_self_pow₀ hCf0_ge (Nat.succ_ne_zero _)
        _ = (C_f0 * (2 * K_B1) * (2 ^ k.val : ℝ)) ^ (m + n_q + 1) := by
            rw [← mul_pow, ← mul_pow]
        _ ≤ G_0 ^ (m + n_q + 1) := pow_le_pow_left₀ (by positivity) hG0_base _
    calc ‖∑ l ∈ Finset.Ico n_q (k.val + 1), _‖
        ≤ (k.val + 1 : ℝ) * (((2 : ℝ) ^ k.val * ((8 * r) ^ d) ^ k.val * (5 : ℝ) ^ k.val) *
            ((2 * K_B1) ^ (m + n_q + 1) * ((m + n_q).factorial : ℝ))) :=
          hsum.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      _ = C_f0 * (2 * K_B1) ^ (m + n_q + 1) * ((m + n_q).factorial : ℝ) := by dsimp [C_f0]; ring
      _ ≤ C_f0 * (2 * K_B1) ^ (m + n_q + 1) *
            (((2 ^ k.val : ℝ) ^ (m + n_q + 1)) * (m.factorial : ℝ) * (n_q.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hfac_split.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2pow_nq (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      _ = (C_f0 * (2 * K_B1) ^ (m + n_q + 1) * ((2 ^ k.val : ℝ) ^ (m + n_q + 1))) *
            (m.factorial : ℝ) * (n_q.factorial : ℝ) := by ring
      _ ≤ G_0 ^ (m + n_q + 1) * (m.factorial : ℝ) * (n_q.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbase_pow (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · unfold wordOuterTailFormal
    simp only [hnq, ↓reduceIte, norm_zero]
    have hG0_1 : 1 ≤ G_0 := le_max_left 1 _
    positivity

private def wordOuterTailSlot
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1)) :
    SlowChargeOuterSlots 1 (additiveBChargeRadius (additiveBDenominator S))
      (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc)
      (additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
      upper :=
  let d := additiveBDenominator S
  let r := additiveBChargeRadius d
  let θ₀ := additiveBChargeTheta0 Pc
  let room := additiveBChargeRoom C
    (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
    (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
  let ρ_t : ℝ := 4 * P.ordinaryRadius
  let c0 : ComplexSpace 1 := fun _ => (S.stateCenter : ℂ)
  let G_0 : ℝ := wordOuterG0 P w_word k
  let G_tail : ℝ := ((k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1) * G_0
  { center := c0
    radius := ρ_t
    radius_pos := by positivity [P.ordinaryRadius_positive]
    outer := wordOuterTailOuter P C w_word k
    outerFormal := wordOuterTailFormal P C w_word k
    formalRadius := 8 * r
    formalRadius_gt := by
      have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (additiveBChargeRadius_ge_sixteen d)
      linarith only [hr_pos]
    gevrey := G_tail
    one_le_gevrey := by
      have hG0_1 : 1 ≤ G_0 := le_max_left 1 _
      have hGtail_c1 : 1 ≤ (k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1 := by
        have : 0 ≤ (k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) := by positivity
        linarith
      exact one_le_mul_of_one_le_of_one_le hGtail_c1 hG0_1
    outer_analytic := by
      intro m p hp
      have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (additiveBChargeRadius_ge_sixteen d)
      have hq_ne : p.1 ≠ 0 := additiveInnerRoom_ne_zero_pub hp.1
      have hp_sub : (p.2.1, p.2.2.1, p.2.2.2) ∈
          Metric.ball (0 : Fin 5 → ℂ) (8 * r) ×ˢ room ×ˢ Metric.ball c0 ρ_t :=
        ⟨Metric.ball_subset_ball (by linarith only [hr_pos]) hp.2.1, hp.2.2.1, hp.2.2.2⟩
      refine Finset.analyticAt_fun_sum _ fun n_q _ => ?_
      have h1 : AnalyticAt ℂ
          (fun x : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 =>
            wordOuterTailFormal P C w_word k m n_q x.2.1 x.2.2.1 x.2.2.2) p :=
        (wordOuterTailFormal_analytic P hc' hcc C w_word k m n_q
          (p.2.1, p.2.2.1, p.2.2.2) hp_sub).comp
          (f := fun x : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => x.2)
          ((ContinuousLinearMap.snd ℂ ℂ _).analyticAt p)
      have h2 : AnalyticAt ℂ
          (fun x : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace 1 => x.1⁻¹ ^ n_q) p :=
        (((ContinuousLinearMap.fst ℂ ℂ _).analyticAt p).inv hq_ne).pow n_q
      exact h1.mul h2
    outer_bound := by
      intro m q ζ w u hq hζ hw hu
      have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (additiveBChargeRadius_ge_sixteen d)
      have hθ1 : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
      have hG0_1 : 1 ≤ G_0 := le_max_left 1 _
      have hGtail_c1 : 1 ≤ (k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1 := by
        have : 0 ≤ (k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) := by positivity
        linarith
      have hG0_le_Gtail : G_0 ≤ G_tail := by
        calc G_0 = 1 * G_0 := (one_mul _).symm
          _ ≤ ((k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1) * G_0 :=
              mul_le_mul_of_nonneg_right hGtail_c1 (zero_le_one.trans hG0_1)
      have hq1 : 1 ≤ ‖q‖ := hθ1.trans (hq.1.trans_le (Complex.re_le_norm q)).le
      have hqinv : ‖q⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hq1
      have hζ8 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) :=
        Metric.ball_subset_ball (by linarith only [hr_pos]) hζ
      have hterm : ∀ n_q ∈ Finset.range (k.val + 1),
          ‖wordOuterTailFormal P C w_word k m n_q ζ w u * q⁻¹ ^ n_q‖ ≤
            (G_0 ^ k.val * (k.val.factorial : ℝ)) * (G_0 ^ (m + 1) * (m.factorial : ℝ)) := by
        intro n_q hnq
        have hnq_le : n_q ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnq)
        have h1 := wordOuterTailFormal_bound P hc' hcc C w_word k m n_q hζ8 hw hu
        have hqn : ‖q⁻¹ ^ n_q‖ ≤ 1 := by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hqinv
        have hGpow : G_0 ^ (m + n_q + 1) ≤ G_0 ^ k.val * G_0 ^ (m + 1) := by
          calc G_0 ^ (m + n_q + 1) = G_0 ^ n_q * G_0 ^ (m + 1) := by
                rw [← pow_add]; congr 1; omega
            _ ≤ G_0 ^ k.val * G_0 ^ (m + 1) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG0_1 hnq_le) (by positivity)
        have hfac_nq : (n_q.factorial : ℝ) ≤ (k.val.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le hnq_le
        rw [norm_mul]
        calc ‖wordOuterTailFormal P C w_word k m n_q ζ w u‖ * ‖q⁻¹ ^ n_q‖
            ≤ (G_0 ^ (m + n_q + 1) * (m.factorial : ℝ) * (n_q.factorial : ℝ)) * 1 :=
              mul_le_mul h1 hqn (norm_nonneg _) (by positivity)
          _ ≤ ((G_0 ^ k.val * G_0 ^ (m + 1)) * (m.factorial : ℝ) * (k.val.factorial : ℝ)) := by
              rw [mul_one]
              exact mul_le_mul (mul_le_mul_of_nonneg_right hGpow (Nat.cast_nonneg _))
                hfac_nq (Nat.cast_nonneg _) (by positivity)
          _ = (G_0 ^ k.val * (k.val.factorial : ℝ)) * (G_0 ^ (m + 1) * (m.factorial : ℝ)) := by
              ring
      have hsum := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hterm)
      rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
      have hGtail_pow : ((k.val + 1 : ℝ) * (G_0 ^ k.val * (k.val.factorial : ℝ))) * G_0 ^ (m + 1) ≤
          G_tail ^ (m + 1) := by
        have hc1 : (k.val + 1 : ℝ) * (G_0 ^ k.val * (k.val.factorial : ℝ)) ≤
            (k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1 := by linarith
        have hc_pow : ((k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1) ≤
            ((k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1) ^ (m + 1) :=
          le_self_pow₀ hGtail_c1 (Nat.succ_ne_zero m)
        calc ((k.val + 1 : ℝ) * (G_0 ^ k.val * (k.val.factorial : ℝ))) * G_0 ^ (m + 1)
            ≤ ((k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1) ^ (m + 1) *
                G_0 ^ (m + 1) :=
              mul_le_mul_of_nonneg_right (hc1.trans hc_pow) (by positivity)
          _ = G_tail ^ (m + 1) := (mul_pow _ _ _).symm
      calc ‖wordOuterTailOuter P C w_word k m q ζ w u‖
          ≤ (k.val + 1 : ℝ) *
              ((G_0 ^ k.val * (k.val.factorial : ℝ)) * (G_0 ^ (m + 1) * (m.factorial : ℝ))) :=
            hsum
        _ = (((k.val + 1 : ℝ) * (G_0 ^ k.val * (k.val.factorial : ℝ))) * G_0 ^ (m + 1)) *
              (m.factorial : ℝ) := by ring
        _ ≤ G_tail ^ (m + 1) * (m.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hGtail_pow (Nat.cast_nonneg _)
    outerFormal_analytic := wordOuterTailFormal_analytic P hc' hcc C w_word k
    outerFormal_bound := by
      intro m n_q ζ w u hζ hw hu
      have hG0_1 : 1 ≤ G_0 := le_max_left 1 _
      have hGtail_c1 : 1 ≤ (k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1 := by
        have : 0 ≤ (k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) := by positivity
        linarith
      have hG0_le_Gtail : G_0 ≤ G_tail := by
        calc G_0 = 1 * G_0 := (one_mul _).symm
          _ ≤ ((k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1) * G_0 :=
              mul_le_mul_of_nonneg_right hGtail_c1 (zero_le_one.trans hG0_1)
      exact (wordOuterTailFormal_bound P hc' hcc C w_word k m n_q hζ hw hu).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (zero_le_one.trans hG0_1) hG0_le_Gtail _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _))
    outer_formal := by
      refine ⟨1, one_pos, fun prop hprop_pos _ => ?_⟩
      have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (additiveBChargeRadius_ge_sixteen d)
      have hθ1 : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
      have hG0_1 : 1 ≤ G_0 := le_max_left 1 _
      have hGtail_c1 : 1 ≤ (k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1 := by
        have : 0 ≤ (k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) := by positivity
        linarith
      let C_of : ℝ := Real.exp (2 * (k.val + 1 : ℝ) / prop)
      refine ⟨1, C_of, one_pos, Real.exp_pos _, ?_⟩
      intro m q ζ w u hq hζ hw hu J hJ1 _
      by_cases hJk : k.val + 1 ≤ J
      · have hsplit := (Finset.sum_range_add_sum_Ico
          (fun n_q => wordOuterTailFormal P C w_word k m n_q ζ w u * q⁻¹ ^ n_q) hJk).symm
        have hzero : ∑ n_q ∈ Finset.Ico (k.val + 1) J,
            wordOuterTailFormal P C w_word k m n_q ζ w u * q⁻¹ ^ n_q = 0 := by
          refine Finset.sum_eq_zero fun n_q hnq => ?_
          have hgt : ¬ (n_q ≤ k.val) := by
            have := (Finset.mem_Ico.mp hnq).1; omega
          simp [wordOuterTailFormal, hgt]
        unfold wordOuterTailOuter
        rw [hsplit, hzero, add_zero, sub_self, norm_zero]
        positivity
      · have hJ_le : J ≤ k.val + 1 := by omega
        have hq_hi : ‖q‖ ≤ 2 * (k.val + 1 : ℝ) / prop := by
          rw [le_div_iff₀ hprop_pos]
          have : (J : ℝ) ≤ (k.val + 1 : ℝ) := by exact_mod_cast hJ_le
          linarith only [this, hJ1]
        have hexp_ge : 1 ≤ C_of * Real.exp (-(1 * ‖q‖)) := by
          dsimp [C_of]
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith only [hq_hi])
        have hq1 : 1 ≤ ‖q‖ := hθ1.trans (hq.1.trans_le (Complex.re_le_norm q)).le
        have hqinv : ‖q⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hq1
        have hζ8 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) :=
          Metric.ball_subset_ball (by linarith only [hr_pos]) hζ
        have hsplit := (Finset.sum_range_add_sum_Ico
          (fun n_q => wordOuterTailFormal P C w_word k m n_q ζ w u * q⁻¹ ^ n_q) hJ_le).symm
        unfold wordOuterTailOuter
        rw [hsplit, add_sub_cancel_left]
        have hterm : ∀ n_q ∈ Finset.Ico J (k.val + 1),
            ‖wordOuterTailFormal P C w_word k m n_q ζ w u * q⁻¹ ^ n_q‖ ≤
              (G_0 ^ k.val * (k.val.factorial : ℝ)) * (G_0 ^ (m + 1) * (m.factorial : ℝ)) := by
          intro n_q hnq
          have hnq_le : n_q ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hnq).2
          have h1 := wordOuterTailFormal_bound P hc' hcc C w_word k m n_q hζ8 hw hu
          have hqn : ‖q⁻¹ ^ n_q‖ ≤ 1 := by
            rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hqinv
          have hGpow : G_0 ^ (m + n_q + 1) ≤ G_0 ^ k.val * G_0 ^ (m + 1) := by
            calc G_0 ^ (m + n_q + 1) = G_0 ^ n_q * G_0 ^ (m + 1) := by
                  rw [← pow_add]; congr 1; omega
              _ ≤ G_0 ^ k.val * G_0 ^ (m + 1) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG0_1 hnq_le) (by positivity)
          have hfac_nq : (n_q.factorial : ℝ) ≤ (k.val.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le hnq_le
          rw [norm_mul]
          calc ‖wordOuterTailFormal P C w_word k m n_q ζ w u‖ * ‖q⁻¹ ^ n_q‖
              ≤ (G_0 ^ (m + n_q + 1) * (m.factorial : ℝ) * (n_q.factorial : ℝ)) * 1 :=
                mul_le_mul h1 hqn (norm_nonneg _) (by positivity)
            _ ≤ ((G_0 ^ k.val * G_0 ^ (m + 1)) * (m.factorial : ℝ) * (k.val.factorial : ℝ)) := by
                rw [mul_one]
                exact mul_le_mul (mul_le_mul_of_nonneg_right hGpow (Nat.cast_nonneg _))
                  hfac_nq (Nat.cast_nonneg _) (by positivity)
            _ = (G_0 ^ k.val * (k.val.factorial : ℝ)) * (G_0 ^ (m + 1) * (m.factorial : ℝ)) := by
                ring
        have hsum := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hterm)
        rw [Nat.card_Ico, nsmul_eq_mul] at hsum
        have hcard : ((k.val + 1 - J : ℕ) : ℝ) ≤ (k.val + 1 : ℝ) := by
          exact_mod_cast Nat.sub_le (k.val + 1) J
        have hGtail_pow :
            ((k.val + 1 : ℝ) * (G_0 ^ k.val * (k.val.factorial : ℝ))) * G_0 ^ (m + 1) ≤
              G_tail ^ (m + 1) := by
          have hc1 : (k.val + 1 : ℝ) * (G_0 ^ k.val * (k.val.factorial : ℝ)) ≤
              (k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1 := by linarith
          have hc_pow : ((k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1) ≤
              ((k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1) ^ (m + 1) :=
            le_self_pow₀ hGtail_c1 (Nat.succ_ne_zero m)
          calc ((k.val + 1 : ℝ) * (G_0 ^ k.val * (k.val.factorial : ℝ))) * G_0 ^ (m + 1)
              ≤ ((k.val + 1 : ℝ) * G_0 ^ k.val * (k.val.factorial : ℝ) + 1) ^ (m + 1) *
                  G_0 ^ (m + 1) :=
                mul_le_mul_of_nonneg_right (hc1.trans hc_pow) (by positivity)
            _ = G_tail ^ (m + 1) := (mul_pow _ _ _).symm
        have hbd1 : ‖∑ n_q ∈ Finset.Ico J (k.val + 1),
            wordOuterTailFormal P C w_word k m n_q ζ w u * q⁻¹ ^ n_q‖ ≤
            G_tail ^ (m + 1) * (m.factorial : ℝ) := by
          calc ‖∑ n_q ∈ Finset.Ico J (k.val + 1), _‖
              ≤ (k.val + 1 : ℝ) *
                  ((G_0 ^ k.val * (k.val.factorial : ℝ)) *
                    (G_0 ^ (m + 1) * (m.factorial : ℝ))) :=
                hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
            _ = (((k.val + 1 : ℝ) * (G_0 ^ k.val * (k.val.factorial : ℝ))) * G_0 ^ (m + 1)) *
                  (m.factorial : ℝ) := by ring
            _ ≤ G_tail ^ (m + 1) * (m.factorial : ℝ) :=
                mul_le_mul_of_nonneg_right hGtail_pow (Nat.cast_nonneg _)
        calc ‖∑ n_q ∈ Finset.Ico J (k.val + 1),
              wordOuterTailFormal P C w_word k m n_q ζ w u * q⁻¹ ^ n_q‖
            ≤ (G_tail ^ (m + 1) * (m.factorial : ℝ)) * 1 := by
              rw [mul_one]; exact hbd1
          _ ≤ (G_tail ^ (m + 1) * (m.factorial : ℝ)) * (C_of * Real.exp (-(1 * ‖q‖))) :=
              mul_le_mul_of_nonneg_left hexp_ge (by positivity)
          _ = C_of * G_tail ^ (m + 1) * (m.factorial : ℝ) * Real.exp (-(1 * ‖q‖)) := by ring }
private def wordOuterTail
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A)
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S) (upper : Bool)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1)) (ε : ℝ)
    (R : ℝ) (q Q : ℂ) (w : ComplexSpace a) (u_0 : ℂ) : ℂ :=
  let deg_0k : ℚ := slowWordDegree (wordDegrees w_word) 0 k.val
  let y := additiveBComplexBounded C w
  let W := inverseAction (q, y.1, Q)
  Complex.exp (-((deg_0k : ℚ) : ℂ) * Complex.log W) *
    wordFundamentalMatrix P upper R q Q y u_0 w_word ε W 0 k -
    wordOuterHead P C w_word k q Q w u_0

private lemma wordOuterTail_bdry_bound
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A)
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1))
    {prop : ℝ} (hprop_pos : 0 < prop)
    (hprop_KB : 2 * max 1 (P.formal L (wordEntries w_word) (wordDegrees w_word)).constant *
      (2 * prop) ≤ 1 / 8)
    {q Q : ℂ} (hq_ne : q ≠ 0) (hQ_ne : Q ≠ 0) (hq1 : 1 ≤ ‖q‖) (hQ32 : 32 < ‖Q‖)
    (hq_le_Q : ‖q‖ ≤ ‖Q‖) {w : ComplexSpace a} {v : ComplexSpace 1}
    (hWQ : inverseAction (q, (additiveBComplexBounded C w).1, Q) =
      Q * residualOuterUnit S (chargeArguments (additiveBDenominator S) q Q)
        (additiveBComplexBounded C w))
    (hlogW_split : Complex.log (inverseAction (q, (additiveBComplexBounded C w).1, Q)) =
      Complex.log Q + Complex.log (residualOuterUnit S
        (chargeArguments (additiveBDenominator S) q Q) (additiveBComplexBounded C w)))
    (hUl : ‖residualOuterUnit S (chargeArguments (additiveBDenominator S) q Q)
      (additiveBComplexBounded C w) - 1‖ < 1 / 8)
    (hp_B1 : ‖fun a_i : Fin (S.slow.count + 1) =>
      residualOuterFormalArguments S (chargeArguments (additiveBDenominator S) q Q)
        (additiveBComplexBounded C w) (v 0) (Fin.castAdd (1 + S.ordinaryDimension) a_i)‖ <
      (P.formal L (wordEntries w_word) (wordDegrees w_word)).profileRadius)
    (hp_B2 : ‖(fun a_i : Fin (1 + S.ordinaryDimension) =>
      residualOuterFormalArguments S (chargeArguments (additiveBDenominator S) q Q)
        (additiveBComplexBounded C w) (v 0) (Fin.natAdd (S.slow.count + 1) a_i)) -
      additiveBSlowCenter S‖ <
      (P.formal L (wordEntries w_word) (wordDegrees w_word)).parameterRadius)
    {J : ℕ} (hk_lt_J : k.val < J) (hJ1 : prop * ‖Q‖ ≤ 2 * (J : ℝ))
    (hJ2 : (J : ℝ) ≤ prop * ‖Q‖) :
    let d := additiveBDenominator S
    let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
    let K_B1 : ℝ := max 1 B.constant
    let y := additiveBComplexBounded C w
    let W := inverseAction (q, y.1, Q)
    let ζ := chargeArguments d q Q
    let X' := residualOuterFormalArguments S ζ y (v 0)
    let dec_bdry : ℝ := prop / 4
    let C_bdry0 : ℝ := ((k.val + 1 : ℝ) ^ 3 + 1) *
      ((2 : ℝ) ^ k.val * (20 : ℝ) ^ k.val * (5 : ℝ) ^ k.val * K_B1)
    let C_part2 : ℝ := C_bdry0 * (k.val.factorial : ℝ) * (2 / dec_bdry) ^ k.val
    ‖(∑ j ∈ Finset.range J, Complex.exp (-Complex.log W) ^ j *
        (B.polynomial 0 k.val j X').eval (Complex.log W - Complex.log q)) -
      wordOuterHead P C w_word k q Q w (v 0) -
      (∑ m ∈ Finset.range J, wordOuterTailOuter P C w_word k m q ζ w v * Q⁻¹ ^ m)‖ ≤
      C_part2 * Real.exp (-(dec_bdry / 2 * ‖Q‖)) := by
  intro d B K_B1 y W ζ X' dec_bdry C_bdry0 C_part2
  have hd : 0 < d := additiveBDenominator_pos S
  have hd_ne : d ≠ 0 := hd.ne'
  have hQ_pos : 0 < ‖Q‖ := by linarith only [hQ32]
  have hdec_bdry_pos : 0 < dec_bdry := by positivity
  set U' := residualOuterUnit S ζ y
  change W = Q * U' at hWQ
  change Complex.log W = Complex.log Q + Complex.log U' at hlogW_split
  change ‖U' - 1‖ < 1 / 8 at hUl
  have hW_half : ‖Q‖ / 2 ≤ ‖W‖ := by
    have h1 : |‖U'‖ - 1| ≤ 1 / 8 := by
      simpa only [norm_one] using (abs_norm_sub_norm_le U' (1 : ℂ)).trans hUl.le
    have hU78 : 7 / 8 ≤ ‖U'‖ := by linarith only [(abs_le.mp h1).1]
    rw [hWQ, norm_mul]
    have hm := mul_le_mul_of_nonneg_left hU78 hQ_pos.le
    linarith only [hm, hQ_pos]
  have hW_pos : 0 < ‖W‖ := by linarith only [hW_half, hQ_pos]
  have hW_ne : W ≠ 0 := norm_pos_iff.mp hW_pos
  have hqζ_eq : q⁻¹ * (ζ 0 ^ (d - 1) * ζ 1) = Q⁻¹ * (Complex.log Q - Complex.log q) := by
    have hz1 := oea_zeta1 d q Q
    have hp_m := oea_pow_pred_mul hd_ne (ζ 0) (Complex.log Q - Complex.log q)
    have hz0 := oea_zeta0_pow hd_ne hq_ne hQ_ne
    dsimp [ζ] at hz1 hp_m hz0 ⊢
    rw [hz1, hp_m, hz0]
    field_simp
  let term_jla : ℕ → ℕ → ℕ → ℂ := fun j l a_i =>
    (l.choose a_i : ℂ) * Q⁻¹ ^ j * (Complex.log Q - Complex.log q) ^ a_i *
      U'⁻¹ ^ j * (Complex.log U') ^ (l - a_i) * (B.polynomial 0 k.val j X').coeff l
  have htr_sum : (∑ j ∈ Finset.range J, Complex.exp (-Complex.log W) ^ j *
        (B.polynomial 0 k.val j X').eval (Complex.log W - Complex.log q)) =
      ∑ l ∈ Finset.range (k.val + 1), ∑ a_i ∈ Finset.range (l + 1),
        ∑ j ∈ Finset.range J, term_jla j l a_i := by
    have hj_rw : ∀ j : ℕ, Complex.exp (-Complex.log W) ^ j *
          (B.polynomial 0 k.val j X').eval (Complex.log W - Complex.log q) =
        ∑ l ∈ Finset.range (k.val + 1), ∑ a_i ∈ Finset.range (l + 1), term_jla j l a_i := by
      intro j
      have hdeg_j : (B.polynomial 0 k.val j X').natDegree < k.val + 1 :=
        Nat.lt_succ_of_le (B.log_degree 0 k.val j X' (Nat.zero_le _)
          (Nat.le_of_lt_succ k.isLt) hp_B1 hp_B2)
      have hexp_W : Complex.exp (-Complex.log W) ^ j = Q⁻¹ ^ j * U'⁻¹ ^ j := by
        rw [Complex.exp_neg, Complex.exp_log hW_ne, hWQ, mul_inv, mul_pow]
      have hlog_Wq : Complex.log W - Complex.log q =
          (Complex.log Q - Complex.log q) + Complex.log U' := by
        rw [hlogW_split]; ring
      rw [hexp_W, Polynomial.eval_eq_sum_range' hdeg_j, hlog_Wq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [add_pow, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a_i _ => ?_
      dsimp [term_jla]; ring
    simp_rw [hj_rw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
  have hOtail_sum : (∑ m ∈ Finset.range J, wordOuterTailOuter P C w_word k m q ζ w v * Q⁻¹ ^ m) =
      ∑ l ∈ Finset.range (k.val + 1), ∑ a_i ∈ Finset.range (l + 1),
        ∑ m ∈ Finset.range J, term_jla (m + a_i) l a_i := by
    have hm_rw : ∀ m : ℕ, wordOuterTailOuter P C w_word k m q ζ w v * Q⁻¹ ^ m =
        ∑ l ∈ Finset.range (k.val + 1), ∑ a_i ∈ Finset.range (l + 1),
          term_jla (m + a_i) l a_i := by
      intro m
      unfold wordOuterTailOuter
      rw [Finset.sum_mul]
      have h1 : (∑ n_q ∈ Finset.range (k.val + 1),
            wordOuterTailFormal P C w_word k m n_q ζ w v * q⁻¹ ^ n_q * Q⁻¹ ^ m) =
          ∑ n_q ∈ Finset.range (k.val + 1), ∑ l ∈ Finset.Ico n_q (k.val + 1),
            term_jla (m + n_q) l n_q := by
        refine Finset.sum_congr rfl fun n_q hnq => ?_
        have hnq_le : n_q ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnq)
        unfold wordOuterTailFormal
        simp only [hnq_le, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hpow_qQ : (ζ 0 ^ (d - 1) * ζ 1) ^ n_q * q⁻¹ ^ n_q * Q⁻¹ ^ m =
            Q⁻¹ ^ (m + n_q) * (Complex.log Q - Complex.log q) ^ n_q := by
          calc (ζ 0 ^ (d - 1) * ζ 1) ^ n_q * q⁻¹ ^ n_q * Q⁻¹ ^ m
              = (q⁻¹ * (ζ 0 ^ (d - 1) * ζ 1)) ^ n_q * Q⁻¹ ^ m := by
                rw [mul_pow]; ring
            _ = (Q⁻¹ * (Complex.log Q - Complex.log q)) ^ n_q * Q⁻¹ ^ m := by rw [hqζ_eq]
            _ = Q⁻¹ ^ (m + n_q) * (Complex.log Q - Complex.log q) ^ n_q := by
                rw [mul_pow, pow_add]; ring
        dsimp [term_jla, U', X', y, d, B]
        linear_combination (l.choose n_q : ℂ) * U'⁻¹ ^ (m + n_q) *
          Complex.log U' ^ (l - n_q) * (B.polynomial 0 k.val (m + n_q) X').coeff l * hpow_qQ
      rw [h1, sum_range_Ico_swap]
    simp_rw [hm_rw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
  have hbdry_id : (∑ j ∈ Finset.range J, Complex.exp (-Complex.log W) ^ j *
        (B.polynomial 0 k.val j X').eval (Complex.log W - Complex.log q)) -
      wordOuterHead P C w_word k q Q w (v 0) -
      (∑ m ∈ Finset.range J, wordOuterTailOuter P C w_word k m q ζ w v * Q⁻¹ ^ m) =
      -(∑ l ∈ Finset.range (k.val + 1), ∑ a_i ∈ Finset.range (l + 1),
        ∑ m ∈ Finset.Ico (J - a_i) J, term_jla (m + a_i) l a_i) := by
    rw [htr_sum, hOtail_sum]
    unfold wordOuterHead
    dsimp [term_jla, ζ, y, U', X', d, B]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl_le : l ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a_i ha_i => ?_
    have ha_le : a_i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_i)
    have ha_J : a_i ≤ J := by omega
    have hja := (Finset.sum_range_add_sum_Ico (fun j => term_jla j l a_i) ha_J).symm
    have hico_sh : ∑ j ∈ Finset.Ico a_i J, term_jla j l a_i =
        ∑ m ∈ Finset.range (J - a_i), term_jla (m + a_i) l a_i := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => by rw [add_comm]
    have hm_sp := (Finset.sum_range_add_sum_Ico
      (fun m => term_jla (m + a_i) l a_i) (Nat.sub_le J a_i)).symm
    dsimp [term_jla] at hja hico_sh hm_sp
    rw [hja, hico_sh, hm_sp]
    abel
  rw [hbdry_id, norm_neg]
  have hlog_Qq : ‖Complex.log Q - Complex.log q‖ ≤ 20 * ‖Q‖ := by
    have hlog1 := one_add_norm_log_sub_le (by linarith only [hQ32] : 1 ≤ ‖Q‖)
      (by linarith only [hQ_pos] : ‖Q‖ ≤ 10 * ‖Q‖) hq1 hq_le_Q
    linarith only [hlog1]
  have hlog_U5 : ‖Complex.log U'‖ ≤ 5 := norm_log_near_one_le_five hUl
  have hJ_exp : (1 / 8 : ℝ) ^ J ≤ Real.exp (-(dec_bdry * ‖Q‖)) := by
    have h82 : (1 / 8 : ℝ) ^ J ≤ (1 / 2 : ℝ) ^ J :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) J
    refine h82.trans ((half_pow_le_exp_neg J).trans (Real.exp_le_exp.mpr ?_))
    dsimp [dec_bdry]; linarith only [hJ1]
  have hterm_m : ∀ l ∈ Finset.range (k.val + 1), ∀ a_i ∈ Finset.range (l + 1),
      ∀ m ∈ Finset.Ico (J - a_i) J,
        ‖term_jla (m + a_i) l a_i‖ ≤
          ((2 : ℝ) ^ k.val * (20 : ℝ) ^ k.val * (5 : ℝ) ^ k.val * K_B1) *
            ‖Q‖ ^ k.val * Real.exp (-(dec_bdry * ‖Q‖)) := by
    intro l hl a_i ha_i m hm
    have hl_le : l ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have ha_le : a_i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_i)
    rcases Finset.mem_Ico.mp hm with ⟨hm_ge, hm_lt⟩
    have hch : ‖(l.choose a_i : ℂ)‖ ≤ (2 : ℝ) ^ k.val := by
      rw [Complex.norm_natCast]
      have h1 : l.choose a_i ≤ 2 ^ l := Nat.choose_le_two_pow l a_i
      exact_mod_cast h1.trans (Nat.pow_le_pow_right (by norm_num) hl_le)
    have hQq_a : ‖(Complex.log Q - Complex.log q) ^ a_i‖ ≤ (20 * ‖Q‖) ^ k.val := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hlog_Qq a_i).trans
        (pow_le_pow_right₀ (by linarith only [hQ32]) (by omega))
    have hU_la : ‖(Complex.log U') ^ (l - a_i)‖ ≤ (5 : ℝ) ^ k.val := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hlog_U5 _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hW_inv_pow : ‖Q⁻¹ ^ (m + a_i) * U'⁻¹ ^ (m + a_i)‖ = (‖W‖ ^ (m + a_i))⁻¹ := by
      rw [← mul_pow, ← mul_inv, ← hWQ, norm_pow, norm_inv, inv_pow]
    have hc_bd : ‖(B.polynomial 0 k.val (m + a_i) X').coeff l‖ ≤
        K_B1 * K_B1 ^ (m + a_i) * ((m + a_i).factorial : ℝ) := by
      have hgev := B.gevrey 0 k.val (m + a_i) X' (Nat.zero_le _)
        (Nat.le_of_lt_succ k.isLt) hp_B1 hp_B2
      have hsingle : ‖(B.polynomial 0 k.val (m + a_i) X').coeff l‖ ≤
          ∑ l' ∈ Finset.range (k.val - 0 + 1),
            ‖(B.polynomial 0 k.val (m + a_i) X').coeff l'‖ :=
        Finset.single_le_sum
          (f := fun l' => ‖(B.polynomial 0 k.val (m + a_i) X').coeff l'‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
      have hK_le : B.constant ^ (m + a_i + 1) ≤ K_B1 * K_B1 ^ (m + a_i) := by
        rw [pow_succ']
        exact mul_le_mul (le_max_right 1 _)
          (pow_le_pow_left₀ B.constant_positive.le (le_max_right 1 _) _)
          (pow_nonneg B.constant_positive.le _) (zero_le_one.trans (le_max_left 1 _))
      exact (hsingle.trans hgev).trans
        (mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg _))
    have hJW : (J : ℝ) ≤ (2 * prop) * ‖W‖ := by
      have hm := mul_le_mul_of_nonneg_left hW_half hprop_pos.le
      linarith only [hm, hJ2]
    have hgev_ma : K_B1 ^ (m + a_i) * ((m + a_i).factorial : ℝ) * (‖W‖ ^ (m + a_i))⁻¹ ≤
        (1 / 8 : ℝ) ^ J :=
      gevrey_conv_term_le hW_pos (le_max_left 1 _)
        (by positivity : 0 < 2 * prop) hprop_KB hJW (by omega) (by omega)
    have hrew : term_jla (m + a_i) l a_i =
        (l.choose a_i : ℂ) * (Complex.log Q - Complex.log q) ^ a_i *
          (Complex.log U') ^ (l - a_i) *
          (Q⁻¹ ^ (m + a_i) * U'⁻¹ ^ (m + a_i)) *
          (B.polynomial 0 k.val (m + a_i) X').coeff l := by
      dsimp [term_jla]; ring
    rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul, hW_inv_pow]
    calc ‖(l.choose a_i : ℂ)‖ * ‖(Complex.log Q - Complex.log q) ^ a_i‖ *
          ‖Complex.log U' ^ (l - a_i)‖ * (‖W‖ ^ (m + a_i))⁻¹ *
          ‖(B.polynomial 0 k.val (m + a_i) X').coeff l‖
        ≤ (2 : ℝ) ^ k.val * (20 * ‖Q‖) ^ k.val * (5 : ℝ) ^ k.val * (‖W‖ ^ (m + a_i))⁻¹ *
            (K_B1 * K_B1 ^ (m + a_i) * ((m + a_i).factorial : ℝ)) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul hch hQq_a (norm_nonneg _) (by positivity))
                hU_la (norm_nonneg _) (by positivity)) (by positivity))
            hc_bd (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ k.val * (20 : ℝ) ^ k.val * (5 : ℝ) ^ k.val * K_B1) * ‖Q‖ ^ k.val *
            (K_B1 ^ (m + a_i) * ((m + a_i).factorial : ℝ) * (‖W‖ ^ (m + a_i))⁻¹) := by
          rw [mul_pow]; ring
      _ ≤ ((2 : ℝ) ^ k.val * (20 : ℝ) ^ k.val * (5 : ℝ) ^ k.val * K_B1) * ‖Q‖ ^ k.val *
            Real.exp (-(dec_bdry * ‖Q‖)) :=
          mul_le_mul_of_nonneg_left (hgev_ma.trans hJ_exp) (by positivity)
  let B_one := ((2 : ℝ) ^ k.val * (20 : ℝ) ^ k.val * (5 : ℝ) ^ k.val * K_B1) *
    ‖Q‖ ^ k.val * Real.exp (-(dec_bdry * ‖Q‖))
  have hB_one_nn : 0 ≤ B_one := by dsimp [B_one]; positivity
  have hsum_3 : ‖∑ l ∈ Finset.range (k.val + 1), ∑ a_i ∈ Finset.range (l + 1),
        ∑ m ∈ Finset.Ico (J - a_i) J, term_jla (m + a_i) l a_i‖ ≤
      (k.val + 1 : ℝ) ^ 3 * B_one := by
    refine (norm_sum_le _ _).trans ?_
    have hl_s : ∀ l ∈ Finset.range (k.val + 1),
        ‖∑ a_i ∈ Finset.range (l + 1),
          ∑ m ∈ Finset.Ico (J - a_i) J, term_jla (m + a_i) l a_i‖ ≤
        (k.val + 1 : ℝ) ^ 2 * B_one := by
      intro l hl
      have hl_le : l ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      refine (norm_sum_le _ _).trans ?_
      have ha_s : ∀ a_i ∈ Finset.range (l + 1),
          ‖∑ m ∈ Finset.Ico (J - a_i) J, term_jla (m + a_i) l a_i‖ ≤
          (k.val + 1 : ℝ) * B_one := by
        intro a_i ha_i
        have ha_le : a_i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_i)
        have hs_m := (norm_sum_le _ _).trans
          (Finset.sum_le_card_nsmul _ _ _ (hterm_m l hl a_i ha_i))
        rw [Nat.card_Ico, nsmul_eq_mul] at hs_m
        have hcard_m : ((J - (J - a_i) : ℕ) : ℝ) ≤ (k.val + 1 : ℝ) := by
          have : J - (J - a_i) ≤ k.val + 1 := by omega
          exact_mod_cast this
        exact hs_m.trans (mul_le_mul_of_nonneg_right hcard_m hB_one_nn)
      have hs_a := Finset.sum_le_card_nsmul _ _ _ ha_s
      rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs_a
      have hcard_a : (l + 1 : ℝ) ≤ (k.val + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hl_le
      calc ∑ a_i ∈ Finset.range (l + 1), _
          ≤ (l + 1 : ℝ) * ((k.val + 1 : ℝ) * B_one) := hs_a
        _ ≤ (k.val + 1 : ℝ) * ((k.val + 1 : ℝ) * B_one) :=
            mul_le_mul_of_nonneg_right hcard_a (by positivity)
        _ = (k.val + 1 : ℝ) ^ 2 * B_one := by ring
    have hs_l := Finset.sum_le_card_nsmul _ _ _ hl_s
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs_l
    exact hs_l.trans_eq (by ring)
  have habs2 := pow_mul_exp_neg_le hdec_bdry_pos hQ_pos.le k.val
  calc ‖∑ l ∈ Finset.range (k.val + 1), ∑ a_i ∈ Finset.range (l + 1),
          ∑ m ∈ Finset.Ico (J - a_i) J, term_jla (m + a_i) l a_i‖
      ≤ ((k.val + 1 : ℝ) ^ 3 + 1) * B_one :=
        hsum_3.trans (mul_le_mul_of_nonneg_right (by linarith) hB_one_nn)
    _ = C_bdry0 * (‖Q‖ ^ k.val * Real.exp (-(dec_bdry * ‖Q‖))) := by
        dsimp [C_bdry0, B_one]; ring
    _ ≤ C_bdry0 *
          ((k.val.factorial : ℝ) * (2 / dec_bdry) ^ k.val *
            Real.exp (-(dec_bdry / 2 * ‖Q‖))) :=
        mul_le_mul_of_nonneg_left habs2 (by dsimp [C_bdry0]; positivity)
    _ = C_part2 * Real.exp (-(dec_bdry / 2 * ‖Q‖)) := by dsimp [C_part2]; ring

private lemma wordOuterTailSlot_link
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1)) {ε : ℝ}
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / (16 * max 1 (P.formal L (wordEntries w_word) (wordDegrees w_word)).constant)) :
    let d := additiveBDenominator S
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    let O_tail := wordOuterTailSlot P hc' hcc Pc C upper w_word k
    ∃ prop₀ : ℝ, 0 < prop₀ ∧
      ∀ prop : ℝ, 0 < prop → prop ≤ prop₀ →
      ∃ T₀ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T₀ < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ v ∈ Metric.ball O_tail.center O_tail.radius,
        ∀ J : ℕ, prop * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ prop * ‖Q‖ →
          ‖wordOuterTail P C upper w_word k ε R q Q w (v 0) -
            ∑ m ∈ Finset.range J, O_tail.outer m q (chargeArguments d q Q) w v * Q⁻¹ ^ m‖ ≤
            constant * Real.exp (-(decay * ‖Q‖)) := by
  intro d θ₀ s₀ α₀ room O_tail
  let r := additiveBChargeRadius d
  let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
  let K_B1 : ℝ := max 1 B.constant
  have hKB1_1 : 1 ≤ K_B1 := le_max_left 1 _
  have hd : 0 < d := additiveBDenominator_pos S
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (additiveBChargeRadius_ge_sixteen d)
  have hθ1 : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  have hρt_pos : 0 < 4 * P.ordinaryRadius := by positivity [P.ordinaryRadius_positive]
  obtain ⟨_, _, hU_bds⟩ := residualOuterArguments_analytic P hc' hcc C
  obtain ⟨prop_ap, hprop_ap, hap_spec⟩ :=
    outer_word_truncation_approx P hc' hcc Pc C upper w_word k hε_pos hε_le
  let prop_tail : ℝ := min prop_ap (1 / (32 * K_B1))
  have hprop_tail_pos : 0 < prop_tail := lt_min hprop_ap (by positivity)
  refine ⟨prop_tail, hprop_tail_pos, fun prop hprop_pos hprop_le => ?_⟩
  obtain ⟨T_ap, dec_ap, C_ap, hdec_ap, hC_ap, hbd_ap⟩ :=
    hap_spec prop hprop_pos (hprop_le.trans (min_le_left _ _))
  have hprop_KB : 2 * K_B1 * (2 * prop) ≤ 1 / 8 := by
    have h1 : prop ≤ 1 / (32 * K_B1) := hprop_le.trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * K_B1)
    have hKB1_ne : K_B1 ≠ 0 := (lt_of_lt_of_le zero_lt_one hKB1_1).ne'
    have h3 : 4 * K_B1 * (1 / (32 * K_B1)) = 1 / 8 := by field_simp; ring
    linarith only [h2, h3]
  let deg_0k : ℚ := slowWordDegree (wordDegrees w_word) 0 k.val
  let M_neg := ⌈|((-deg_0k : ℚ) : ℝ)|⌉₊
  let dec_bdry : ℝ := prop / 4
  have hdec_bdry_pos : 0 < dec_bdry := by positivity
  let dec_tot : ℝ := min (dec_ap / 2) (dec_bdry / 2)
  have hdec_tot_pos : 0 < dec_tot := lt_min (half_pos hdec_ap) (half_pos hdec_bdry_pos)
  let C_part1 : ℝ := 10 ^ M_neg * C_ap * (M_neg.factorial : ℝ) * (2 / dec_ap) ^ M_neg
  let C_bdry0 : ℝ := ((k.val + 1 : ℝ) ^ 3 + 1) *
    ((2 : ℝ) ^ k.val * (20 : ℝ) ^ k.val * (5 : ℝ) ^ k.val * K_B1)
  let C_part2 : ℝ := C_bdry0 * (k.val.factorial : ℝ) * (2 / dec_bdry) ^ k.val
  let T_tot : ℝ := max (max T_ap (max 32 (passageCut S Pc))) (2 * (k.val + 1 : ℝ) / prop)
  refine ⟨T_tot, dec_tot, C_part1 + C_part2, hdec_tot_pos, by positivity, ?_⟩
  intro q Q hqQ hT w hw R hR1 hR2 hqR v hv J hJ1 hJ2
  have hT_ap : T_ap < ‖Q‖ :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hT
  have hQ_cut : max 32 (passageCut S Pc) < ‖Q‖ :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hT
  have hQ_J : 2 * (k.val + 1 : ℝ) / prop < ‖Q‖ :=
    lt_of_le_of_lt (le_max_right _ _) hT
  have hQ32 : 32 < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQ_cut
  have hQ_pos : 0 < ‖Q‖ := by linarith only [hQ32]
  have hk_lt_J : k.val < J := by
    have h1 : 2 * (k.val + 1 : ℝ) < prop * ‖Q‖ := by
      have hdiv := (div_lt_iff₀ hprop_pos).mp hQ_J
      linarith only [hdiv]
    have h2 : ((k.val + 1 : ℕ) : ℝ) < (J : ℝ) := by push_cast; linarith only [h1, hJ1]
    have hk1_lt : k.val + 1 < J := Nat.cast_lt.mp h2
    omega
  have hv0 : ‖v 0 - (S.stateCenter : ℂ)‖ < 4 * P.ordinaryRadius := by
    change v ∈ Metric.ball (fun _ : Fin 1 => (S.stateCenter : ℂ)) (4 * P.ordinaryRadius) at hv
    simpa [Metric.mem_ball, dist_eq_norm] using (mem_ball_fin1_iff hρt_pos).mp hv
  obtain ⟨hq_ne, hQ_ne, _⟩ := wideClockRoom_clocks_ne_zero hθ1 hqQ
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hq1 : 1 ≤ ‖q‖ := (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hθ3).le.trans
    (hqQ.1.trans_le (Complex.re_le_norm q)).le
  have hq_le_Q : ‖q‖ ≤ ‖Q‖ := by
    have hq_nn := norm_nonneg q
    linarith only [hqQ.2.1, hq_nn]
  let y := additiveBComplexBounded C w
  set W := inverseAction (q, y.1, Q)
  let ζ := chargeArguments d q Q
  set U' := residualOuterUnit S ζ y
  let X' := residualOuterFormalArguments S ζ y (v 0)
  obtain ⟨hWQ, hlogW_split, _, _, hseg⟩ :=
    outerSegment_geometry P hc' hcc Pc C upper hqQ hQ_cut hw hR1 hR2 hqR hv0
  have hW_lo : ‖Q‖ / 32 ≤ ‖W‖ := by simpa [W] using (hseg 1 ⟨zero_le_one, le_rfl⟩).2.1
  have hW_hi : ‖W‖ ≤ 10 * ‖Q‖ := by simpa [W] using (hseg 1 ⟨zero_le_one, le_rfl⟩).2.2.1
  have hW1 : 1 ≤ ‖W‖ := by linarith only [hW_lo, hQ32]
  have hζ8 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) := by
    have hζ2 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) :=
      (chargeArguments_wide hd hθ1 upper hqQ hR2).1
    exact Metric.ball_subset_ball (by linarith only [hr_pos]) hζ2
  obtain ⟨hUl, _, hX_b⟩ := hU_bds ζ hζ8 w hw
  obtain ⟨hp_sl, hp_or⟩ := hX_b (v 0) (by simpa [Metric.mem_ball, dist_eq_norm] using hv0)
  have hp_B1 : ‖fun a_i : Fin (S.slow.count + 1) =>
      X' (Fin.castAdd (1 + S.ordinaryDimension) a_i)‖ < B.profileRadius :=
    hp_sl.trans_le ((by linarith [P.profileRadius_positive] : P.profileRadius ≤ 8 * P.profileRadius).trans
      (P.formal_profile L (wordEntries w_word) (wordDegrees w_word)))
  have hp_B2 : ‖(fun a_i : Fin (1 + S.ordinaryDimension) =>
      X' (Fin.natAdd (S.slow.count + 1) a_i)) - additiveBSlowCenter S‖ < B.parameterRadius :=
    hp_or.trans_le ((by linarith [P.ordinaryRadius_positive] : 4 * P.ordinaryRadius ≤ 8 * P.ordinaryRadius).trans
      (P.formal_ordinary L (wordEntries w_word) (wordDegrees w_word)))
  let D_pow := Complex.exp (-((deg_0k : ℚ) : ℂ) * Complex.log W)
  have hDpow_tr : D_pow * B.truncation 0 k.val J X' (Complex.log W) (Complex.log q) =
      ∑ j ∈ Finset.range J, Complex.exp (-Complex.log W) ^ j *
        (B.polynomial 0 k.val j X').eval (Complex.log W - Complex.log q) := by
    unfold FormalSlowPrimitives.truncation
    dsimp [D_pow, deg_0k, B]
    have hdeg_eq : (A.formal.series (wordEntries w_word) (wordDegrees w_word)).degree =
        wordDegrees w_word := rfl
    rw [hdeg_eq, ← mul_assoc, ← Complex.exp_add]
    have : -((slowWordDegree (wordDegrees w_word) 0 k.val : ℚ) : ℂ) * Complex.log W +
        ((slowWordDegree (wordDegrees w_word) 0 k.val : ℚ) : ℂ) * Complex.log W = 0 := by ring
    rw [this, Complex.exp_zero, one_mul]
  have hDpow_norm : ‖D_pow‖ ≤ (10 * ‖Q‖) ^ M_neg := by
    have : D_pow = Complex.exp (((-deg_0k : ℚ) : ℂ) * Complex.log W) := by
      dsimp [D_pow]; push_cast; rfl
    rw [this]
    exact norm_exp_rat_log_le_pow (-deg_0k) hW1 hW_hi
  have hap_v := hbd_ap q Q hqQ hT_ap w hw R hR1 hR2 hqR (v 0) hv0 J hJ1 hJ2
  have hpart1_bd : ‖D_pow * (wordFundamentalMatrix P upper R q Q y (v 0) w_word ε W 0 k -
      B.truncation 0 k.val J X' (Complex.log W) (Complex.log q))‖ ≤
      C_part1 * Real.exp (-(dec_tot * ‖Q‖)) := by
    rw [norm_mul]
    have habs := pow_mul_exp_neg_le hdec_ap hQ_pos.le M_neg
    have hexp_le : Real.exp (-(dec_ap / 2 * ‖Q‖)) ≤ Real.exp (-(dec_tot * ‖Q‖)) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_right (min_le_left (dec_ap / 2) (dec_bdry / 2)) hQ_pos.le
      linarith only [hm]
    calc ‖D_pow‖ * ‖wordFundamentalMatrix P upper R q Q y (v 0) w_word ε W 0 k -
            B.truncation 0 k.val J X' (Complex.log W) (Complex.log q)‖
        ≤ (10 * ‖Q‖) ^ M_neg * (C_ap * Real.exp (-(dec_ap * ‖Q‖))) :=
          mul_le_mul hDpow_norm hap_v (norm_nonneg _) (by positivity)
      _ = 10 ^ M_neg * C_ap * (‖Q‖ ^ M_neg * Real.exp (-(dec_ap * ‖Q‖))) := by
          rw [mul_pow]; ring
      _ ≤ 10 ^ M_neg * C_ap *
            ((M_neg.factorial : ℝ) * (2 / dec_ap) ^ M_neg * Real.exp (-(dec_ap / 2 * ‖Q‖))) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ ≤ 10 ^ M_neg * C_ap *
            ((M_neg.factorial : ℝ) * (2 / dec_ap) ^ M_neg * Real.exp (-(dec_tot * ‖Q‖))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
      _ = C_part1 * Real.exp (-(dec_tot * ‖Q‖)) := by dsimp [C_part1]; ring
  have hbdry_raw := wordOuterTail_bdry_bound P C w_word k hprop_pos hprop_KB
    hq_ne hQ_ne hq1 hQ32 hq_le_Q hWQ hlogW_split hUl hp_B1 hp_B2 hk_lt_J hJ1 hJ2
  have hexp2 : Real.exp (-(dec_bdry / 2 * ‖Q‖)) ≤ Real.exp (-(dec_tot * ‖Q‖)) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right (min_le_right (dec_ap / 2) (dec_bdry / 2)) hQ_pos.le
    linarith only [hm]
  have hpart2_bd : ‖(∑ j ∈ Finset.range J, Complex.exp (-Complex.log W) ^ j *
        (B.polynomial 0 k.val j X').eval (Complex.log W - Complex.log q)) -
      wordOuterHead P C w_word k q Q w (v 0) -
      (∑ m ∈ Finset.range J, wordOuterTailOuter P C w_word k m q ζ w v * Q⁻¹ ^ m)‖ ≤
      C_part2 * Real.exp (-(dec_tot * ‖Q‖)) :=
    hbdry_raw.trans (mul_le_mul_of_nonneg_left hexp2 (by positivity))
  have hsplit_tot : wordOuterTail P C upper w_word k ε R q Q w (v 0) -
        (∑ m ∈ Finset.range J, O_tail.outer m q ζ w v * Q⁻¹ ^ m) =
      D_pow * (wordFundamentalMatrix P upper R q Q y (v 0) w_word ε W 0 k -
        B.truncation 0 k.val J X' (Complex.log W) (Complex.log q)) +
      ((∑ j ∈ Finset.range J, Complex.exp (-Complex.log W) ^ j *
          (B.polynomial 0 k.val j X').eval (Complex.log W - Complex.log q)) -
        wordOuterHead P C w_word k q Q w (v 0) -
        (∑ m ∈ Finset.range J, wordOuterTailOuter P C w_word k m q ζ w v * Q⁻¹ ^ m)) := by
    change (D_pow * wordFundamentalMatrix P upper R q Q y (v 0) w_word ε W 0 k -
        wordOuterHead P C w_word k q Q w (v 0)) -
      (∑ m ∈ Finset.range J, wordOuterTailOuter P C w_word k m q ζ w v * Q⁻¹ ^ m) = _
    rw [← hDpow_tr]
    ring
  rw [hsplit_tot]
  calc ‖D_pow * (wordFundamentalMatrix P upper R q Q y (v 0) w_word ε W 0 k -
          B.truncation 0 k.val J X' (Complex.log W) (Complex.log q)) +
        ((∑ j ∈ Finset.range J, Complex.exp (-Complex.log W) ^ j *
            (B.polynomial 0 k.val j X').eval (Complex.log W - Complex.log q)) -
          wordOuterHead P C w_word k q Q w (v 0) -
          (∑ m ∈ Finset.range J, wordOuterTailOuter P C w_word k m q ζ w v * Q⁻¹ ^ m))‖
      ≤ ‖D_pow * (wordFundamentalMatrix P upper R q Q y (v 0) w_word ε W 0 k -
          B.truncation 0 k.val J X' (Complex.log W) (Complex.log q))‖ +
        ‖(∑ j ∈ Finset.range J, Complex.exp (-Complex.log W) ^ j *
            (B.polynomial 0 k.val j X').eval (Complex.log W - Complex.log q)) -
          wordOuterHead P C w_word k q Q w (v 0) -
          (∑ m ∈ Finset.range J, wordOuterTailOuter P C w_word k m q ζ w v * Q⁻¹ ^ m)‖ :=
        norm_add_le _ _
    _ ≤ C_part1 * Real.exp (-(dec_tot * ‖Q‖)) + C_part2 * Real.exp (-(dec_tot * ‖Q‖)) :=
        add_le_add hpart1_bd hpart2_bd
    _ = (C_part1 + C_part2) * Real.exp (-(dec_tot * ‖Q‖)) := by ring

/-- Discharges `hOuter` of `isAtomic_coeff_of_words`: for every word `w_word : Fin L → DriftLetter S n`
and column `k : Fin (L + 1)`, there exists `ε_out > 0` such that for all `0 < ε ≤ ε_out`,
`wordFundamentalMatrix ... ε W 0 k` is atomic on the wide clock room. -/
theorem isAtomic_wordFundamental_outer
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (n : ℕ)
    (u_dummy : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ) (T₁ : ℝ)
    (hflow : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
        (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper → T₁ < ‖Q‖ →
      ∀ w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
        IsDummyTruncatedFlow T n upper R q Q (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w)))
    {L : ℕ} (_hL : L ≤ n) (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1)) :
    ∃ ε_out : ℝ, 0 < ε_out ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε_out →
      IsAtomic (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S))
        (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc)
        (additiveBChargeRoom C
          (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
            (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
          (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
        upper
        (fun R q Q w =>
          wordFundamentalMatrix P upper R q Q (additiveBComplexBounded C w)
            (u_dummy R q Q (additiveBComplexBounded C w) 0 0) w_word ε
            (inverseAction (q, (additiveBComplexBounded C w).1, Q)) 0 k) := by
  let d := additiveBDenominator S
  let r := additiveBChargeRadius d
  let θ₀ := additiveBChargeTheta0 Pc
  let s₀ := additiveBChargeSlope0 S Pc
  let α₀ := additiveBChargeAngle0 Pc
  let room := additiveBChargeRoom C
    (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
    (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
  let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
  let ε_out : ℝ := 1 / (16 * max 1 B.constant)
  have hε_out_pos : 0 < ε_out := by positivity
  refine ⟨ε_out, hε_out_pos, fun ε hε_pos hε_le => ?_⟩
  have hd : 0 < d := additiveBDenominator_pos S
  have hr : additiveAChargeRadius d ≤ r := le_of_eq rfl
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (additiveBChargeRadius_ge_sixteen d)
  have hθ1 : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  have hθ0 : 0 ≤ θ₀ := by linarith only [hθ1]
  obtain ⟨I_H0, hI_mem, hI_mem0, hI_link⟩ :=
    exists_pureLeftFactor_ordinary P hc' hcc Pc C upper n u_dummy T₁ hflow
  obtain ⟨T_H0, hH0_act⟩ :=
    exists_u_dummy_zero_zero_state_le P hc' hcc Pc C upper n u_dummy T₁ hflow
  obtain ⟨hU_an, _, hU_bds⟩ := residualOuterArguments_analytic P hc' hcc C
  have hHead_at := isAtomic_wordOuterHead P hc' hcc Pc C upper n u_dummy T₁ hflow w_word k
  let O_tail := wordOuterTailSlot P hc' hcc Pc C upper w_word k
  have hlink_tail := wordOuterTailSlot_link P hc' hcc Pc C upper w_word k hε_pos hε_le
  have hrad_half : P.ordinaryRadius / 8 ≤ O_tail.radius / 2 := by
    change P.ordinaryRadius / 8 ≤ (4 * P.ordinaryRadius) / 2
    linarith [P.ordinaryRadius_positive]
  have hg_tail_at : IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      wordOuterTail P C upper w_word k ε R q Q w
        (u_dummy R q Q (additiveBComplexBounded C w) 0 0)) := by
    have hat := isAtomic_ofOneSlot hd hr_pos hθ0 (0, 0, 0, 0) O_tail I_H0
      (wordOuterTail P C upper w_word k ε)
      (fun R q Q w => u_dummy R q Q (additiveBComplexBounded C w) 0 0)
      (fun R q z w hv hw => (hI_mem R q z w hv hw).trans hrad_half)
      (fun z w hz hw => (hI_mem0 z w (lt_of_lt_of_le hz (min_le_right _ _)) hw).trans hrad_half)
      hlink_tail hI_link
    refine isAtomic_congr hat 0 fun _ _ _ _ _ _ _ _ _ _ => ?_
    rw [chargePrefactor_zero_eq_one, one_mul]
  let deg_0k : ℚ := slowWordDegree (wordDegrees w_word) 0 k.val
  let g_deg : (Fin 5 → ℂ) → ComplexSpace a → ℂ := fun ζ w =>
    residualOuterUnit S ζ (additiveBComplexBounded C w) ^ ((deg_0k : ℚ) : ℂ)
  have hg_deg_an : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => g_deg p.1 p.2)
      (Metric.ball 0 (8 * r) ×ˢ room) := by
    intro p hp
    exact (hU_an p hp).cpow analyticAt_const (hU_bds p.1 hp.1 p.2 hp.2).2.1
  have hg_deg_bd : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room,
      ‖g_deg ζ w‖ ≤ Real.exp (2 * |((deg_0k : ℚ) : ℝ)|) := by
    intro ζ hζ w hw
    have hUl := (hU_bds ζ hζ w hw).1
    have h1 : |‖residualOuterUnit S ζ (additiveBComplexBounded C w)‖ - 1| ≤ 1 / 8 := by
      simpa only [norm_one] using
        (abs_norm_sub_norm_le (residualOuterUnit S ζ (additiveBComplexBounded C w)) (1 : ℂ)).trans hUl.le
    have h1_bds := abs_le.mp h1
    have hU_lo : 1 - (1 / 8 : ℝ) ≤ ‖residualOuterUnit S ζ (additiveBComplexBounded C w)‖ := by
      linarith only [h1_bds.1]
    have hU_hi : ‖residualOuterUnit S ζ (additiveBComplexBounded C w)‖ ≤ 1 + (1 / 8 : ℝ) := by
      linarith only [h1_bds.2]
    have hcp := b_norm_cpow_le (x := 1 / 8) (E := |((deg_0k : ℚ) : ℝ)|) (e := ((deg_0k : ℚ) : ℝ))
      (by norm_num) (by norm_num) hU_lo hU_hi le_rfl
    exact hcp.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by norm_num : (2 * (1 / 8) : ℝ) ≤ 2)
        (abs_nonneg ((deg_0k : ℚ) : ℝ))))
  have hpow_at := isAtomic_prefactor_analytic_zeta (d := d) (r := r) (θ₀ := θ₀) (s₀ := s₀)
    (α₀ := α₀) hr_pos (room := room) (upper := upper)
    (0, wordDegreeNum S w_word 0 k.val, 0, 0) hg_deg_an hg_deg_bd
  have hprod_at := isAtomic_mul hd hr hθ1 hpow_at (isAtomic_add hHead_at hg_tail_at)
  refine isAtomic_congr hprod_at (max T_H0 (max 32 (passageCut S Pc))) ?_
  intro q Q hqQ hT w hw R hR1 hR2 hqR
  have hTH0 : T_H0 < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT
  have hQ_cut : max 32 (passageCut S Pc) < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT
  obtain ⟨_, hQ_ne, _⟩ := wideClockRoom_clocks_ne_zero hθ1 hqQ
  let y := additiveBComplexBounded C w
  let H₀ := u_dummy R q Q y 0 0
  set W := inverseAction (q, y.1, Q)
  set U' := residualOuterUnit S (chargeArguments d q Q) y
  have hH0_le := hH0_act q Q hqQ hTH0 w hw R hR1 hR2 hqR
  have hρ_ord_pos : 0 < P.ordinaryRadius := P.ordinaryRadius_positive
  have hH0_4 : ‖H₀ - (S.stateCenter : ℂ)‖ < 4 * P.ordinaryRadius := by
    linarith only [hH0_le, hρ_ord_pos]
  obtain ⟨hWQ, hlogW_split, _, _, _⟩ :=
    outerSegment_geometry P hc' hcc Pc C upper hqQ hQ_cut hw hR1 hR2 hqR hH0_4
  change W = Q * U' at hWQ
  change Complex.log W = Complex.log Q + Complex.log U' at hlogW_split
  have hζ8 : chargeArguments d q Q ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) := by
    have hζ2 : chargeArguments d q Q ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) :=
      (chargeArguments_wide hd hθ1 upper hqQ hR2).1
    exact Metric.ball_subset_ball (by linarith only [hr_pos]) hζ2
  have hUl := (hU_bds (chargeArguments d q Q) hζ8 w hw).1
  change ‖U' - 1‖ < 1 / 8 at hUl
  have hU_ne : U' ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hUl; norm_num at hUl
  have hexp_W_split :
      chargePrefactor d (0, wordDegreeNum S w_word 0 k.val, 0, 0) q Q *
        g_deg (chargeArguments d q Q) w =
      Complex.exp (((deg_0k : ℚ) : ℂ) * Complex.log W) := by
    unfold chargePrefactor
    dsimp only
    simp only [chargePower_zero_exp, pow_zero, one_mul, mul_one]
    rw [← exp_wordDegree_mul_log_eq_chargePower S w_word 0 k.val hQ_ne]
    dsimp [g_deg, y]
    change Complex.exp (((deg_0k : ℚ) : ℂ) * Complex.log Q) * U' ^ ((deg_0k : ℚ) : ℂ) = _
    rw [Complex.cpow_def_of_ne_zero hU_ne, mul_comm (Complex.log U'), ← Complex.exp_add,
      hlogW_split]
    congr 1; ring
  have hsum_cancel : wordOuterHead P C w_word k q Q w H₀ +
        wordOuterTail P C upper w_word k ε R q Q w H₀ =
      Complex.exp (-((deg_0k : ℚ) : ℂ) * Complex.log W) *
        wordFundamentalMatrix P upper R q Q y H₀ w_word ε W 0 k := by
    unfold wordOuterTail
    dsimp [deg_0k, y, H₀]
    change wordOuterHead P C w_word k q Q w H₀ +
        (Complex.exp (-((deg_0k : ℚ) : ℂ) * Complex.log W) *
          wordFundamentalMatrix P upper R q Q y H₀ w_word ε W 0 k -
          wordOuterHead P C w_word k q Q w H₀) = _
    ring
  change wordFundamentalMatrix P upper R q Q y H₀ w_word ε W 0 k =
    (chargePrefactor d (0, wordDegreeNum S w_word 0 k.val, 0, 0) q Q *
      g_deg (chargeArguments d q Q) w) *
    (wordOuterHead P C w_word k q Q w H₀ + wordOuterTail P C upper w_word k ε R q Q w H₀)
  rw [hexp_W_split, hsum_cancel, ← mul_assoc, ← Complex.exp_add]
  have hzero : ((deg_0k : ℚ) : ℂ) * Complex.log W +
      (-((deg_0k : ℚ) : ℂ) * Complex.log W) = 0 := by ring
  rw [hzero, Complex.exp_zero, one_mul]

end Hilbert16.AdditiveB
