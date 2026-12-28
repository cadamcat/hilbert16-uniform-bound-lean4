import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackgroundImaginarySlope
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.ComparisonNonvacuity
import Hilbert16.CleanRoom.Calculus.GraphPacketSamples
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundWitness
import Hilbert16.CleanRoom.Calculus.SingleFreeControlledWitness
import Hilbert16.CleanRoom.Calculus.SingleFreeSourceRooms
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.RequestRooms.AngularRooms
/-!
# Real reference backgrounds in gaps of the old source

The chart has one free exponential logarithm and no independent ordinary coordinates.
The real and lifted old backgrounds vanish. The free inputs in the old real source lie
within quarter-unit intervals centered at integer scale values from three on. The chart
supplies its comparison predicate. The reference family's smooth bumps in cofinally many
gaps, its angular realization, its admission and a ready target of the served test inside a
gap are constructed below.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,675–687,795–812,1068–1076`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Acceptance

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

private theorem compact_realJet {f : ℝ → ℂ} (compact : HasCompactSupport f) (a : ℕ) :
    HasCompactSupport (realJet a f) := by
  induction a generalizing f with
  | zero => exact compact
  | succ a ih =>
    rw [realJet, Function.iterate_succ_apply]
    exact ih compact.deriv

private theorem compact_realJet_bound {f : ℝ → ℂ} (smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (compact : HasCompactSupport f) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ≤ M, ∀ t, ‖realJet a f t‖ ≤ C := by
  have each (a : Fin (M + 1)) : ∃ C : ℝ, ∀ t, ‖realJet a f t‖ ≤ C :=
    (compact_realJet compact a).exists_bound_of_continuous (smooth.iterate_deriv a).continuous
  choose B hB using each
  refine ⟨1 + ∑ a, max 0 (B a), by positivity, ?_⟩
  intro a ha t
  let j : Fin (M + 1) := ⟨a, Nat.lt_succ_of_le ha⟩
  calc
    ‖realJet a f t‖ ≤ B j := hB j t
    _ ≤ max 0 (B j) := le_max_right _ _
    _ ≤ ∑ i, max 0 (B i) :=
      Finset.single_le_sum (fun i _ => le_max_left 0 (B i)) (Finset.mem_univ j)
    _ ≤ 1 + ∑ i, max 0 (B i) := by linarith

private theorem taylor_lift_smooth (N : ℕ) {f : ℝ → ℂ} (smooth : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => realTaylor N f z.re z.im) := by
  unfold realTaylor
  apply ContDiff.sum
  intro j _
  exact (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff)).pow j).div_const _).mul
    ((smooth.iterate_deriv j).comp Complex.reCLM.contDiff)


private def boundedTaylorBackground (N : ℕ) (f : ℝ → ℂ) (smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (C : ℝ) (positive : 0 < C) (bound : ∀ a ≤ N + 1, ∀ t, ‖realJet a f t‖ ≤ C) :
    ControlledBackground N where
  domain := univ
  domain_open := isOpen_univ
  reference := f
  value := fun z => realTaylor N f z.re z.im
  smooth := ((taylor_lift_smooth N smooth).of_le (by simp)).contDiffOn
  reference_smooth := smooth.of_le (by simp)
  constant := C
  constant_positive := positive
  comparison := by
    intro a ha u v _
    have restriction : (fun w : ℝ =>
        realTaylor N f ((u : ℂ) + Complex.I * (w : ℂ)).re
          ((u : ℂ) + Complex.I * (w : ℂ)).im) = realTaylor N f u := by
      funext w
      simp
    rw [restriction, sub_self, norm_zero]
    exact mul_nonneg positive.le (pow_nonneg (abs_nonneg v) _)
  real_jet_bound := fun a ha t _ => bound a ha t

private def seriesPath (f : ℝ → ℝ) (smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (P : FreePath singleFreeSignature) : FreePath singleFreeSignature :=
  { P with
    referenceBackground := fun u _ => f u
    referenceBackground_smooth := contDiff_pi.mpr fun _ => smooth
    dependent_agreement := fun i _ _ absent => (absent ⟨i, rfl⟩).elim }

private theorem eval_seriesPath (f : ℝ → ℝ) (smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (P : FreePath singleFreeSignature) (e : RateExpression 1) :
    e.eval (seriesPath f smooth P) = e.eval P := by
  induction e <;> first | rfl | simp only [RateExpression.eval, *]

private theorem complex_smooth {f : ℝ → ℝ} (smooth : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u => (f u : ℂ)) := Complex.ofRealCLM.contDiff.comp smooth

private def seriesGeometry (f : ℝ → ℝ) (smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    {P : FreePath singleFreeSignature} (G : AngularGeometry P) (N : ℕ) :
    AngularGeometry (seriesPath f smooth P) :=
  let D (sign : Bool) (j : Fin 1) : BandDetermination (seriesPath f smooth P) :=
    { G.determination sign j with
      background := fun z _ => realTaylor N (fun u => (f u : ℂ)) z.re z.im
      background_smooth := (contDiff_pi.mpr fun _ =>
        taylor_lift_smooth N (complex_smooth smooth)).contDiffOn
      dependency_identity := fun _ _ i absent => (absent ⟨i, rfl⟩).elim }
  { G with determination := D }

variable {b : Space 0} {W : PacketRequest 1 0 1 b}

private def seriesFamily (A : ControlledPacketTests singleFreeSignature b W Unit)
    (f : ℝ → ℝ) (smooth : ContDiff ℝ (⊤ : ℕ∞) f) (C : ℝ) (positive : 0 < C)
    (bound : ∀ a ≤ W.taylorOrder + 1, ∀ t, ‖realJet a (fun u => (f u : ℂ)) t‖ ≤ C) :
    ControlledPacketTests singleFreeSignature b W Unit :=
  let control := boundedTaylorBackground W.taylorOrder (fun u => (f u : ℂ)) (complex_smooth smooth)
    C positive bound
  { A with
    test := fun i => { A.test i with
      path := seriesPath f smooth (A.test i).path
      geometry := seriesGeometry f smooth (A.test i).geometry W.taylorOrder }
    commonBound := max A.commonBound control.constant
    commonBound_positive := A.commonBound_positive.trans_le (le_max_left _ _)
    ordinary_jet_bound := fun i j a ha t ht hf => (A.ordinary_jet_bound i j a ha t ht hf).trans (le_max_left _ _)
    backgroundControl := fun _ _ _ _ => control
    background_domain := fun _ _ _ _ _ _ => mem_univ _
    background_value := fun _ _ _ _ _ _ => rfl
    background_reference := fun _ _ _ _ _ => rfl
    background_bound := fun _ _ _ _ => le_max_right _ _
    geometry_bound := fun i => (A.geometry_bound i).trans (le_max_left _ _)
    comparisons_diverge := fun i e he => by
      change Tendsto (e.1.eval (seriesPath f smooth (A.test i).path)) atTop atTop
      rw [eval_seriesPath]
      exact A.comparisons_diverge i e he
    ordinary_room_growth := by
      obtain ⟨K, hK⟩ := A.ordinary_room_growth
      refine ⟨K, fun i sign j z hz hf ready => ?_⟩
      have ordinaryReady : A.threshold.Ready (A.test i).path z.re := fun e he => by
        have h := ready e he
        change e.2 ≤ e.1.eval (seriesPath f smooth (A.test i).path) z.re at h
        rwa [eval_seriesPath] at h
      exact hK i sign j z hz hf ordinaryReady }

private def gapBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Nonnegative bumps in the given windows, with heights that shrink with the windows. The
sum is smooth, its first `N + 1` real jets are uniformly bounded, it vanishes off the windows
and it is positive at every center. -/
private theorem bump_series (N : ℕ) (c ρ : ℕ → ℝ) (positive : ∀ j, 0 < ρ j)
    (small : ∀ j, ρ j ≤ 1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∃ C : ℝ, 0 < C ∧ ∀ a ≤ N + 1, ∀ t, ‖realJet a (fun u => (f u : ℂ)) t‖ ≤ C) ∧
      (∀ t, f t ≠ 0 → ∃ j, dist t (c j) < ρ j) ∧ ∀ j, 0 < f (c j) := by
  let φ := gapBump
  let φc : ℝ → ℂ := fun s => (φ s : ℂ)
  have φsmooth : ContDiff ℝ (⊤ : ℕ∞) φc := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have φcompact : HasCompactSupport φc := by
    apply φ.hasCompactSupport.mono'
    intro t ht
    apply subset_closure
    change (φ t : ℂ) ≠ 0 at ht
    exact fun zero => ht (by simp [zero])
  choose Ck Ckpos Ckbound using fun k => compact_realJet_bound φsmooth φcompact k
  let h : ℕ → ℝ := fun j => (1 / 2) ^ j * ρ j ^ (j + N + 1)
  have hnonneg (j : ℕ) : 0 ≤ h j :=
    mul_nonneg (pow_nonneg (by norm_num) j) (pow_nonneg (positive j).le _)
  have hpos (j : ℕ) : 0 < h j := mul_pos (pow_pos (by norm_num) j) (pow_pos (positive j) _)
  have invNonneg (j k : ℕ) : 0 ≤ (ρ j)⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr (positive j).le) k
  have key (j k : ℕ) (hk : k ≤ j + N + 1) : h j * (ρ j)⁻¹ ^ k ≤ (1 / 2) ^ j := by
    have p1 : ρ j ^ (j + N + 1) ≤ ρ j ^ k := pow_le_pow_of_le_one (positive j).le (small j) hk
    have p2 : ρ j ^ k * (ρ j)⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (positive j).ne', one_pow]
    calc h j * (ρ j)⁻¹ ^ k = (1 / 2) ^ j * (ρ j ^ (j + N + 1) * (ρ j)⁻¹ ^ k) := by
          show (1 / 2) ^ j * ρ j ^ (j + N + 1) * (ρ j)⁻¹ ^ k = _
          ring
      _ ≤ (1 / 2) ^ j * (ρ j ^ k * (ρ j)⁻¹ ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p1 (invNonneg j k))
            (pow_nonneg (by norm_num) j)
      _ = (1 / 2) ^ j := by rw [p2, mul_one]
  let g : ℕ → ℝ → ℂ := fun j t => (h j : ℂ) * φc ((ρ j)⁻¹ * (t - c j))
  have gsmooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (g j) :=
    contDiff_const.mul (φsmooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have gderiv (j k : ℕ) (t : ℝ) : iteratedDeriv k (g j) t =
      (h j : ℂ) * ((ρ j)⁻¹ ^ k • iteratedDeriv k φc ((ρ j)⁻¹ * (t - c j))) := by
    have inner : ContDiff ℝ k φc := contDiff_infty.mp φsmooth k
    have shifted : ContDiffAt ℝ k (fun t : ℝ => φc ((ρ j)⁻¹ * (t - c j))) t :=
      (contDiff_infty.mp (φsmooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))) k).contDiffAt
    change iteratedDeriv k (fun t => (h j : ℂ) * φc ((ρ j)⁻¹ * (t - c j))) t = _
    rw [iteratedDeriv_const_mul _ shifted,
      iteratedDeriv_comp_sub_const (f := fun s : ℝ => φc ((ρ j)⁻¹ * s)) (s := c j),
      iteratedDeriv_comp_const_smul inner]
  have gbound (j k : ℕ) (M : ℝ) (hM : ∀ s, ‖iteratedDeriv k φc s‖ ≤ M) (t : ℝ) :
      ‖iteratedDeriv k (g j) t‖ ≤ h j * (ρ j)⁻¹ ^ k * M := by
    rw [gderiv, norm_mul, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hnonneg j),
      Real.norm_of_nonneg (inv_nonneg.mpr (positive j).le)]
    calc h j * ((ρ j)⁻¹ ^ k * ‖iteratedDeriv k φc ((ρ j)⁻¹ * (t - c j))‖)
        ≤ h j * ((ρ j)⁻¹ ^ k * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM _) (invNonneg j k)) (hnonneg j)
      _ = h j * (ρ j)⁻¹ ^ k * M := (mul_assoc _ _ _).symm
  have jet (k a : ℕ) (ha : a ≤ k) (s : ℝ) : ‖iteratedDeriv a φc s‖ ≤ Ck k := by
    rw [iteratedDeriv_eq_iterate]
    exact Ckbound k a ha s
  have summable (k : ℕ) : Summable (fun j => h j * (ρ j)⁻¹ ^ k * Ck k) := by
    apply Summable.of_norm_bounded_eventually_nat (summable_geometric_two.mul_right (Ck k))
    filter_upwards [eventually_ge_atTop k] with j hj
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hnonneg j) (invNonneg j k)) (Ckpos k).le)]
    exact mul_le_mul_of_nonneg_right (key j k (by omega)) (Ckpos k).le
  have termBound (k : ℕ) (j : ℕ) (x : ℝ) :
      ‖iteratedFDeriv ℝ k (g j) x‖ ≤ h j * (ρ j)⁻¹ ^ k * Ck k := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact gbound j k (Ck k) (jet k k le_rfl) x
  have sumSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun t => ∑' j, g j t) :=
    contDiff_tsum gsmooth (fun k _ => summable k) (fun k j x _ => termBound k j x)
  let f : ℝ → ℝ := fun t => ∑' j, h j * φ ((ρ j)⁻¹ * (t - c j))
  have cast (t : ℝ) : (f t : ℂ) = ∑' j, g j t := by
    change ((∑' j, h j * φ ((ρ j)⁻¹ * (t - c j)) : ℝ) : ℂ) = _
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun j => Complex.ofReal_mul _ _
  have castFun : (fun u => (f u : ℂ)) = fun t => ∑' j, g j t := funext cast
  have smooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    have eq : f = fun t => Complex.reCLM (∑' j, g j t) := funext fun t => by
      rw [Complex.reCLM_apply, ← cast, Complex.ofReal_re]
    rw [eq]
    exact Complex.reCLM.contDiff.comp sumSmooth
  refine ⟨f, smooth, ⟨Ck (N + 1) * 2, mul_pos (Ckpos (N + 1)) two_pos, ?_⟩, ?_, ?_⟩
  · intro a ha t
    rw [castFun]
    change ‖((fun g : ℝ → ℂ => deriv g)^[a]) (fun t => ∑' j, g j t) t‖ ≤ _
    rw [show ((fun g : ℝ → ℂ => deriv g)^[a]) = deriv^[a] from rfl, ← iteratedDeriv_eq_iterate,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedFDeriv_tsum gsmooth (fun k _ => summable k) (fun k j x _ => termBound k j x)
        (by exact_mod_cast le_top)]
    apply tsum_of_norm_bounded (hasSum_geometric_two.mul_left (Ck (N + 1)))
    intro j
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    calc ‖iteratedDeriv a (g j) t‖ ≤ h j * (ρ j)⁻¹ ^ a * Ck (N + 1) :=
          gbound j a (Ck (N + 1)) (jet (N + 1) a ha) t
      _ ≤ (1 / 2) ^ j * Ck (N + 1) :=
          mul_le_mul_of_nonneg_right (key j a (by omega)) (Ckpos (N + 1)).le
      _ = Ck (N + 1) * (1 / 2) ^ j := mul_comm _ _
  · intro t nonzero
    by_contra none
    push Not at none
    apply nonzero
    have each (j : ℕ) : h j * φ ((ρ j)⁻¹ * (t - c j)) = 0 := by
      have far : φ.rOut ≤ dist ((ρ j)⁻¹ * (t - c j)) 0 := by
        have away := none j
        rw [Real.dist_eq] at away
        change (1 : ℝ) ≤ dist ((ρ j)⁻¹ * (t - c j)) 0
        rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos (positive j), inv_mul_eq_div,
          le_div_iff₀ (positive j), one_mul]
        exact away
      rw [φ.zero_of_le_dist far, mul_zero]
    change ∑' j, h j * φ ((ρ j)⁻¹ * (t - c j)) = 0
    simp only [each, tsum_zero]
  · intro j
    have bounded (i : ℕ) : h i * φ ((ρ i)⁻¹ * (c j - c i)) ≤ (1 / 2) ^ i := by
      have hi : h i ≤ (1 / 2) ^ i := by simpa using key i 0 (Nat.zero_le _)
      calc h i * φ ((ρ i)⁻¹ * (c j - c i)) ≤ h i * 1 :=
            mul_le_mul_of_nonneg_left φ.le_one (hnonneg i)
        _ ≤ (1 / 2) ^ i := by rw [mul_one]; exact hi
    have summ : Summable (fun i => h i * φ ((ρ i)⁻¹ * (c j - c i))) :=
      Summable.of_nonneg_of_le (fun i => mul_nonneg (hnonneg i) φ.nonneg) bounded summable_geometric_two
    have first := summ.le_tsum j (fun i _ => mul_nonneg (hnonneg i) φ.nonneg)
    have center : φ ((ρ j)⁻¹ * (c j - c j)) = 1 := by
      rw [sub_self, mul_zero]
      exact φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
    calc (0 : ℝ) < h j := hpos j
      _ = h j * φ ((ρ j)⁻¹ * (c j - c j)) := by rw [center, mul_one]
      _ ≤ f (c j) := first

variable {Tag : Type} {q : ℕ} {root : Space q}
  {P : OrdinaryImplicitProblem Tag singleFreeSignature 0 q b root}
  {system : RealSquarePacketSystem P} {room : PacketRealImplicitRoom system}
  {branch : RealOrdinaryBranch room.problem}

/-- Source windows of radius one quarter centered at integer scale values pull back
to a region with a late open gap on the literal free path. Source:
`02-flags.tex:288–301`; `04-calculus.tex:675–687,795–811`. -/
theorem integer_anchor_windows_have_gaps (V : Set (Space (0 + 1)))
    (windows : ∀ s : ℝ, (fun _ : Fin 1 => s) ∈ packetFreeInput (n := 0) '' V →
      ∃ j : ℕ, 3 ≤ j ∧ s ∈ Metric.ball (j : ℝ) (1 / 4)) :
    ∀ T : ℝ, ∃ c r : ℝ, T ≤ c ∧ 0 < r ∧ ∀ t ∈ Metric.ball c r,
      (fun _ : Fin 1 => Real.exp (Real.exp t)) ∉ packetFreeInput (n := 0) '' V := by
  intro T
  let scale (t : ℝ) := Real.exp (Real.exp t)
  obtain ⟨N, hN⟩ := exists_nat_ge (scale T)
  let s : ℝ := (N : ℝ) + 1 / 2
  let c := Real.log (Real.log s)
  have size : 1 < s := by
    have gt : 1 < scale T := Real.one_lt_exp_iff.mpr (Real.exp_pos T)
    dsimp [s]
    linarith
  have center : scale c = s := by
    dsimp [scale, c]
    rw [Real.exp_log (Real.log_pos size), Real.exp_log (zero_lt_one.trans size)]
  have late : T ≤ c := by
    have order : scale T ≤ scale c := by
      rw [center]
      exact hN.trans (le_add_of_nonneg_right (by norm_num))
    exact Real.exp_le_exp.mp (Real.exp_le_exp.mp order)
  have atCenter : Metric.ball s (1 / 8) ∈ 𝓝 (scale c) := by
    rw [center]
    exact Metric.ball_mem_nhds _ (by norm_num)
  have continuous : Continuous scale := Real.continuous_exp.comp Real.continuous_exp
  obtain ⟨r, hr, room⟩ := Metric.mem_nhds_iff.mp (continuous.continuousAt.eventually atCenter)
  refine ⟨c, r, late, hr, ?_⟩
  intro t inGap inside
  obtain ⟨j, _, inWindow⟩ := windows (scale t) inside
  have image : scale t ∈ Metric.ball s (1 / 8) := room inGap
  have hg : |scale t - ((N : ℝ) + 1 / 2)| < 1 / 8 := by simpa [s, Metric.mem_ball, Real.dist_eq] using image
  have hw : |scale t - (j : ℝ)| < 1 / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using inWindow
  by_cases before : j ≤ N
  · have ordered : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast before
    linarith [(abs_lt.mp hg).1, (abs_lt.mp hw).2]
  · have after : N + 1 ≤ j := by omega
    have ordered : (N : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast after
    linarith [(abs_lt.mp hg).2, (abs_lt.mp hw).1]

private theorem seriesFamily_admitted (A : ControlledPacketTests singleFreeSignature b W Unit)
    (f : ℝ → ℝ) (smooth : ContDiff ℝ (⊤ : ℕ∞) f) (C : ℝ) (positive : 0 < C)
    (bound : ∀ a ≤ W.taylorOrder + 1, ∀ t, ‖realJet a (fun u => (f u : ℂ)) t‖ ≤ C)
    (gap : ∀ t, f t ≠ 0 → packetRealSourcePath (A.test ()) t ∉ room.problem.sourceDomain)
    (realZero : ∀ y ∈ system.context.realDomain, system.context.realBackgroundFunction y = 0)
    (angular : A.InAngularRooms) (paths : OldFreePaths (system := system) A)
    (tuned : ∀ i, TunedFreeRules (seriesPath f smooth (A.test i).path))
    (explicit : ∀ i, ExplicitPath (seriesPath f smooth (A.test i).path) ((A.test i).workingAnchor - W.backstep)) :
    AdmittedFamily branch (seriesFamily A f smooth C positive bound) := by
  obtain ⟨weight, hweight, rooms⟩ := angular
  refine ⟨⟨weight, hweight, fun i => rooms i⟩, ?_, emptyOrdinary_controls W _, ?_, paths, tuned,
    slowForward_of_empty _, explicit, floorAfterStarts_of_le_one le_rfl _⟩
  · exact (seriesFamily A f smooth C positive bound).cap_control
  · intro i t late inside
    cases i
    change packetRealSourcePath (A.test ()) t ∈ room.problem.sourceDomain at inside
    change (fun _ : Fin 1 => f t) = system.context.realBackgroundFunction
      (realOrdinaryGraphInput (packetRealSourcePath (A.test ()) t)
        (branch.value (packetRealSourcePath (A.test ()) t)))
    have zero := realZero _ (room.context_room _ inside _ (room.root_room branch inside))
    rw [zero]
    funext l
    change f t = 0
    by_contra nonzero
    exact gap t nonzero inside

private theorem taylor_at_real (N : ℕ) (f : ℝ → ℂ) (t : ℝ) : realTaylor N f t 0 = f t := by
  rw [realTaylor, Finset.sum_eq_single 0]
  · simp [realJet]
  · intro j _ hj
    simp [zero_pow hj]
  · simp

private theorem background_real_reference {N : ℕ} (C : ControlledBackground N) (t : ℝ)
    (inside : (t : ℂ) ∈ C.domain) : C.value t = C.reference t := by
  have controlled := C.comparison 0 (Nat.zero_le N) t 0 (by simpa using inside)
  have normBound : ‖C.value t - C.reference t‖ ≤ 0 := by
    simpa [realJet, taylor_at_real, pow_succ] using controlled
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm normBound (norm_nonneg _)))

/-- At a ready target of the served test on its real ray, the zero old lifted background
gives a zero actual real reference. Source: `04-calculus.tex:46–77,1006–1011,1068–1076`. -/
private theorem target_background_zero (graph : LiftedImplicitGraph system room branch)
    {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}
    {library : OldImplicitTailLibrary system tails basis} {atlas : ImplicitTailAtlases library graph}
    (packet : ImplicitGraphPacketAtlases atlas) {A : ControlledPacketTests singleFreeSignature b W Unit}
    {far : RateThreshold 1} {marks : Unit → Bool → Fin 1 → graph.Lift} {terminal : Unit → Bool → graph.Lift}
    (samples : GraphPacketSamples graph packet A far marks terminal) {t : ℝ}
    (target : ChartTarget system.context.freeDomain samples.family.actual far () (t : ℂ))
    (past : (samples.family.actual.test ()).workingAnchor - W.backstep < t)
    (zero : ∀ sign j l r y, y ∈ (system.context.background sign j l).domain r →
      (system.context.background sign j l).value r y = 0) :
    (samples.family.actual.test ()).path.referenceBackground t 0 = 0 := by
  let T := samples.family.actual.test ()
  have started : (T.geometry.room true 0).start < t :=
    (T.geometry.common_start true 0).trans_lt (T.geometry_backstep.trans_lt past)
  have hz : (t : ℂ) ∈ (T.geometry.room true 0).domain := T.geometry.root_ray 0 rfl true t started
  have height : 0 ≤ signedHeight true (t : ℂ) := by simp [signedHeight]
  have band : (t : ℂ) ∈ usablePacketBand T true 0 := by
    refine ⟨hz, ?_⟩
    have good := ((T.geometry.room true 0).collar_small t started).1
    have order := ((T.geometry.room true 0).ordered t started).2.1
    have collar := (T.geometry.room true 0).collar_positive t started
    have width := (T.geometry.room true 0).side_positive t started
    have nonneg : 0 ≤ (T.geometry.room true 0).side t := by linarith
    simpa [signedHeight] using nonneg
  let E := samples.frame.evaluation ()
  have evaluated : (E.background true 0 0).jet [] t = 0 :=
    GraphPacketSamples.background_zero graph samples band height target (zero true 0 0)
  let A' := samples.family.actual
  let control := A'.backgroundControl () true 0 0
  have agrees := background_real_reference control t (A'.room_subset_background_domain () true 0 0 hz)
  have actualValue : (control.value t : ℂ) = 0 :=
    (A'.background_value () true 0 0 hz).trans ((E.background_identity true 0 0 t hz).symm.trans evaluated)
  exact Complex.ofReal_injective ((A'.background_reference () true 0 0 t).symm.trans
    (agrees.symm.trans actualValue))

/-- A one-free-scale comparison may change the real reference background before
the worked ray, while retaining every forward target and reference identity on
that ray. Source: `02-flags.tex:288–301,352–364`; `04-calculus.tex:40–77,795–811`. -/
theorem reference_gap_before_cut (A : ControlledPacketTests singleFreeSignature b W Unit)
    (zero : ∀ t l, (A.test ()).path.referenceBackground t l = 0)
    (oldSource : Set (Space (0 + 1))) (oldFree : Set (Space 1)) (far : RateThreshold 1) :
    ∃ B : GraphEvaluationFamily oldSource oldFree A far, ∃ t,
      t < (A.test ()).workingAnchor - W.backstep ∧
      (A.test ()).path.referenceBackground t ≠ (B.actual.test ()).path.referenceBackground t := by
  let cut := (A.test ()).workingAnchor - W.backstep
  let c := cut - 2
  obtain ⟨f, smooth, ⟨C, positive, bound⟩, support, height⟩ :=
    bump_series W.taylorOrder (fun _ => c) (fun _ => 1) (fun _ => one_pos) (fun _ => le_rfl)
  have vanish (t : ℝ) (after : cut ≤ t) : f t = 0 := by
    by_contra nonzero
    obtain ⟨j, hit⟩ := support t nonzero
    change dist t c < 1 at hit
    have nonnegative : 0 ≤ t - c := by dsimp [c]; linarith
    rw [Real.dist_eq, abs_of_nonneg nonnegative] at hit
    dsimp [c] at hit
    linarith
  let B : GraphEvaluationFamily oldSource oldFree A far := {
    actual := seriesFamily A f smooth C positive bound
    free_log_eq := fun _ _ _ => rfl
    ordinary_eq := fun _ => rfl
    free_anchor_eq := fun _ => rfl
    uncapped_anchor_eq := fun _ => rfl
    anchor_le := fun _ => le_rfl
    real_background_eq := by
      intro i t after _
      cases i
      funext l
      change f t = (A.test ()).path.referenceBackground t l
      rw [zero, vanish t after]
    ready := by
      intro i z target
      refine ⟨target.1.1, ?_, ?_⟩
      · intro e he rate
        change e.2 ≤ e.1.eval (seriesPath f smooth (A.test i).path) z.re
        rw [eval_seriesPath]
        exact target.1.2.1 e he rate
      · intro e he
        change e.2 ≤ e.1.eval (seriesPath f smooth (A.test i).path) z.re
        rw [eval_seriesPath]
        exact target.1.2.2 e he }
  refine ⟨B, c, by dsimp [c, cut]; linarith, ?_⟩
  intro eq
  have gap := congrFun eq 0
  change (A.test ()).path.referenceBackground c 0 = f c at gap
  rw [zero] at gap
  exact (height 0).ne' gap.symm

/-- The real source room of the old branch meets the scale ray only in windows about
integer scales, while the old free room contains the whole scale ray. The comparison
serves a reference with positive real bumps in cofinally many gaps of the source room on
that old free path. Some bump center is a ready target of the served test, and the
returned frame there gives a zero actual real reference. Source:
`02-flags.tex:288–301,352–364`; `04-calculus.tex:36–57,66–77,675–687,795–812,1068–1076`. -/
theorem reference_bumps_in_source_gaps (graph : LiftedImplicitGraph system room branch)
    {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}
    {library : OldImplicitTailLibrary system tails basis} {atlas : ImplicitTailAtlases library graph}
    (packet : ImplicitGraphPacketAtlases atlas) {broadOrder identify : ℕ}
    (marking : ComparisonMarking singleFreeSignature b graph.Lift)
    (compare : ComparisonPacketRequests graph broadOrder identify marking packet)
    (box : OrdinaryRoom 0 b) (accuracy d : ℕ)
    (realZero : ∀ y ∈ system.context.realDomain, system.context.realBackgroundFunction y = 0)
    (liftedZero : ∀ sign j l rep y, y ∈ (system.context.background sign j l).domain rep →
      (system.context.background sign j l).value rep y = 0)
    (windows : ∀ s : ℝ, (fun _ : Fin 1 => s) ∈ packetFreeInput (n := 0) '' room.problem.sourceDomain →
      ∃ j : ℕ, 3 ≤ j ∧ s ∈ Metric.ball (j : ℝ) (1 / 4))
    (old : ∀ t : ℝ, (fun _ : Fin 1 => Real.exp (Real.exp t)) ∈ system.context.freeDomain) :
    ∃ (W : PacketRequest 1 0 1 b) (A : ControlledPacketTests singleFreeSignature b W Unit)
      (far : RateThreshold 1) (samples : GraphPacketSamples graph packet A far
        (fun i => marking.band (A.test i)) (fun i => marking.terminal (A.test i))) (c : ℝ),
      AdmittedFamily branch A ∧
      ChartTarget system.context.freeDomain samples.family.actual far () (c : ℂ) ∧
      packetRealSourcePath (A.test ()) c ∉ room.problem.sourceDomain ∧
      0 < (A.test ()).path.referenceBackground c 0 ∧
      (samples.family.actual.test ()).path.referenceBackground c 0 = 0 := by
  let demand : PacketRequest 1 0 1 b :=
    { PacketRequest.empty box with
      maximumJoinEpsilon := fun _ => 1 / 2
      maximumJoinEpsilon_positive := fun _ => by norm_num }
  have domains : OrdinaryRequirementsAtGerm demand := by
    simp [OrdinaryRequirementsAtGerm, demand, PacketRequest.empty]
  obtain ⟨W, N, prepared, serve⟩ := compare demand accuracy d domains
  have joins (j : Fin 1) : W.maximumJoinEpsilon j ≤ 1 / 2 := prepared.1.1.1.2.2.2.2.2.1 j
  obtain ⟨i, G, order, weight, join, angular, background, width⟩ := singleFreeSourceRooms W joins
  let base := singleFreeConstantFamily W G order weight join background width
  choose center radius late radiusPos excludes using
    integer_anchor_windows_have_gaps room.problem.sourceDomain windows
  let c : ℕ → ℝ := fun j => center j
  let ρ : ℕ → ℝ := fun j => min (radius j) 1
  obtain ⟨f, smooth, ⟨C, Cpos, bound⟩, support, positive⟩ :=
    bump_series W.taylorOrder c ρ (fun j => lt_min (radiusPos j) one_pos) (fun j => min_le_right _ _)
  have gap (t : ℝ) (nonzero : f t ≠ 0) :
      packetRealSourcePath (base.test ()) t ∉ room.problem.sourceDomain := by
    obtain ⟨j, near⟩ := support t nonzero
    intro inside
    apply excludes j t (Metric.mem_ball.mpr (near.trans_le (min_le_left _ _)))
    exact ⟨_, inside, singleFree_family_realInput W G order weight join background width t⟩
  let A := seriesFamily base f smooth C Cpos bound
  have admitted : AdmittedFamily branch A := seriesFamily_admitted base f smooth C Cpos bound
    gap realZero ⟨⟨G.sideWeight, G.epsilon⟩, weight, fun _ => angular⟩ (fun i t _ => by
      rw [singleFree_family_realInput W G order weight join background width t]
      exact old t)
    (fun _ => .of_last singleFreeSequence (fun l => by rw [Subsingleton.elim l 0]; rfl)
      (fun _ _ => rfl) (fun _ => rfl))
    (fun _ => .of_last singleFreeSequence (fun l => by rw [Subsingleton.elim l 0]; rfl)
      (fun _ _ => rfl) (fun _ => rfl) (by
        change (i : ℝ) + 1 < max (singleFreePath i).anchor G.commonStart + W.backstep + 1 - W.backstep
        have anchor : (singleFreePath i).anchor = (i : ℝ) + 3 := rfl
        linarith [le_max_left (singleFreePath i).anchor G.commonStart]))
  obtain ⟨far, _, _, _, _, samples, common, _⟩ := serve Unit A admitted
  obtain ⟨T, targets⟩ := eventually_atTop.mp
    (ChartTarget.eventually_real common () system.context.freeDomain)
  let start := (samples.family.actual.test ()).workingAnchor - W.backstep
  obtain ⟨j, hj⟩ := exists_nat_ge (max T (start + 1))
  have after : T ≤ c j := (le_max_left _ _).trans (hj.trans (late j))
  have past : start < c j := (lt_add_one _).trans_le ((le_max_right _ _).trans (hj.trans (late j)))
  have oldFree : packetFreeInput (packetRealSourcePath (A.test ()) (c j)) ∈ system.context.freeDomain := by
    change packetFreeInput (packetRealSourcePath (base.test ()) (c j)) ∈ system.context.freeDomain
    rw [singleFree_family_realInput W G order weight join background width (c j)]
    exact old (c j)
  have actualReady := samples.family.target (targets (c j) after oldFree)
  exact ⟨W, A, far, samples, c j, admitted, actualReady, gap (c j) (positive j).ne', positive j,
    target_background_zero graph packet samples actualReady past liftedZero⟩

#print axioms reference_bumps_in_source_gaps
#print axioms reference_gap_before_cut
#print axioms integer_anchor_windows_have_gaps

end Hilbert16.CleanRoom.Acceptance
