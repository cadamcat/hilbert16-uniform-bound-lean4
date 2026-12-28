import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Pending.ControlledBackgroundDrift
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.RealAnchors
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/- Proof sketch. Side weight: `X.plan` is `fitPlanRoom … (X.sideWeight P.working)`, whose working request has
`minimumSideWeight = max _ (X.sideWeight P.working)`; `X.sideWeight` is a product of factors at least one times
`2 + X.extraWeight + ∑ labelWeight`, and every `labelWeight` is nonnegative (`labelWeight_nonneg`). Box: the
ordinary values of the rooms of a test lie in the ordinary room of its request, and the plan's ordinary room lies in
`X.planRoom`, inside `X.boxRoom` (`bounded_refinement_within`). Backgrounds: `chartBackground_of_evaluation`
(`X.extension` is `X.baseExtension.restrict X.radius X.radius_pos` by definition). Constants: the family's common
constant, buffer and polylog power bounds (take `pw` the larger power bound). Imaginary slope (conjunct 3, on the
ordinary strip): `background_domain`, `background_value` and the order-0 comparison of `ControlledBackground` against
its real Taylor polynomial, with the real jets bounded by `commonBound` at every real part read
(`real_jet_bound` in its strengthened form; until that Blueprint field is strengthened this conjunct is not provable):
for `|v| ≤ 1`, `|Im B(u + i v)| ≤ e · commonBound · |v| ≤ 3 · commonBound · |v|`, and include the ordinary room drift constant in `M`.
Ordinary jets (conjunct 4): `ordinary_jet_bound` for `a ≤ 2 ≤ jetOrder` (`X.plan_jetOrder`) at real `u` in the
ordinary domain past the common start, at most `commonBound ≤ M`; `εm` := the family's error modulus, which bounds the
geometric error from the common start (`geometry_error_bound`). Background first jets (conjunct 5): `Hilbert16.Separation.abs_deriv_referenceBackground_le`
(`Separation/RealAnchors.lean:176`) bounds `|deriv (referenceBackground · l) u|` by `T.commonBound` after the common
start, and `T.commonBound ≤ M`. -/

private lemma factorial_two_pow_pred_le (h : ℕ) (hh : 1 ≤ h) :
    2 ^ (h - 1) ≤ h.factorial := by
  have hfac := Nat.factorial_mul_pow_le_factorial (m := 1) (n := h - 1)
  have heq : 1 + (h - 1) = h := by omega
  rw [heq, Nat.factorial_one] at hfac
  simpa using hfac

private lemma sum_geometric_two_positive_le_one (N : ℕ) :
    (∑ h ∈ (Finset.range (N + 1)).filter (fun h => 1 ≤ h),
      (1 / (2 : ℝ)) ^ h) ≤ 1 := by
  let s := Finset.range (N + 1)
  have hnot : s.filter (fun h => ¬ 1 ≤ h) = {0} := by
    ext h
    simp only [s, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  have hsplit :
      (∑ h ∈ s.filter (fun h => 1 ≤ h), (1 / (2 : ℝ)) ^ h) + 1 =
        ∑ h ∈ s, (1 / (2 : ℝ)) ^ h := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun h => 1 ≤ h), hnot]
    simp [s]
  have hfull : (∑ h ∈ s, (1 / (2 : ℝ)) ^ h) ≤ 2 := by
    simpa [s] using sum_geometric_two_le (N + 1)
  linarith

private lemma abs_im_realTaylor_sub_real_le {N : ℕ} {reference : ℝ → ℂ}
    {u v C : ℝ} (hv : |v| ≤ 1) (hC : 0 ≤ C)
    (hreal : (reference u).im = 0)
    (hjet : ∀ h, h ≤ N → ‖realJet h reference u‖ ≤ C) :
    |(realTaylor N reference u v).im| ≤ 2 * C * |v| := by
  let term : ℕ → ℂ := fun h =>
    (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference u
  let s := (Finset.range (N + 1)).filter (fun h => 1 ≤ h)
  have hnot : (Finset.range (N + 1)).filter (fun h => ¬ 1 ≤ h) = {0} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  have hpoly : realTaylor N reference u v = (∑ h ∈ s, term h) + reference u := by
    unfold realTaylor
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun h => 1 ≤ h), hnot]
    simp [s, term, realJet]
  have hgeom := sum_geometric_two_positive_le_one N
  have hterm : ∀ h ∈ s, ‖term h‖ ≤ 2 * C * |v| * (1 / (2 : ℝ)) ^ h := by
    intro h hh
    have hh' : 1 ≤ h := (Finset.mem_filter.mp hh).2
    have hfac : (2 : ℝ) ^ (h - 1) ≤ (h.factorial : ℝ) := by
      exact_mod_cast factorial_two_pow_pred_le h hh'
    have hinv : (1 : ℝ) / (h.factorial : ℝ) ≤ 2 * (1 / (2 : ℝ)) ^ h := by
      calc
        1 / (h.factorial : ℝ) ≤ 1 / (2 : ℝ) ^ (h - 1) :=
          one_div_le_one_div_of_le (by positivity) hfac
        _ = 2 * (1 / (2 : ℝ)) ^ h := by
          have hiden (q : ℕ) : (1 : ℝ) / (2 : ℝ) ^ q =
              2 * (1 / (2 : ℝ)) ^ (q + 1) := by
            rw [one_div_pow, pow_succ]
            norm_num
            ring
          calc
            1 / (2 : ℝ) ^ (h - 1) = 2 * (1 / (2 : ℝ)) ^ ((h - 1) + 1) := hiden _
            _ = 2 * (1 / (2 : ℝ)) ^ h := by rw [Nat.sub_add_cancel hh']
    have hvpow : |v| ^ h ≤ |v| := by
      rw [show h = h - 1 + 1 by omega, pow_succ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (pow_le_one₀ (abs_nonneg v) hv (n := h - 1)) (abs_nonneg v)
    have hcoeff : |v| ^ h / (h.factorial : ℝ) ≤
        |v| * (2 * (1 / (2 : ℝ)) ^ h) := by
      calc
        |v| ^ h / (h.factorial : ℝ) ≤ |v| / (h.factorial : ℝ) :=
          div_le_div_of_nonneg_right hvpow (by positivity)
        _ = |v| * (1 / (h.factorial : ℝ)) := by ring
        _ ≤ |v| * (2 * (1 / (2 : ℝ)) ^ h) :=
          mul_le_mul_of_nonneg_left hinv (abs_nonneg v)
    have hnorm : ‖term h‖ =
        (|v| ^ h / (h.factorial : ℝ)) * ‖realJet h reference u‖ := by
      simp [term, norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
    have hj := hjet h (by
      have hhmem := Finset.mem_filter.mp hh
      have hhN := Finset.mem_range.mp hhmem.1
      omega)
    calc
      ‖term h‖ = (|v| ^ h / (h.factorial : ℝ)) * ‖realJet h reference u‖ := hnorm
      _ ≤ (|v| * (2 * (1 / (2 : ℝ)) ^ h)) * C :=
        mul_le_mul hcoeff hj (norm_nonneg _) (by positivity)
      _ = 2 * C * |v| * (1 / (2 : ℝ)) ^ h := by ring
  calc
    |(realTaylor N reference u v).im| = |(∑ h ∈ s, term h).im| := by
      rw [hpoly, Complex.add_im, hreal, add_zero]
    _ ≤ ‖∑ h ∈ s, term h‖ := Complex.abs_im_le_norm _
    _ ≤ ∑ h ∈ s, ‖term h‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ s, 2 * C * |v| * (1 / (2 : ℝ)) ^ h :=
      Finset.sum_le_sum fun h hh => hterm h hh
    _ = (2 * C * |v|) * ∑ h ∈ s, (1 / (2 : ℝ)) ^ h := by
      rw [← Finset.mul_sum]
    _ ≤ (2 * C * |v|) * 1 :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * C * |v| := by ring

/-- The imaginary parts of the band backgrounds of a controlled family are at most linear in the height at heights
at most one. Source: `04-calculus.tex:46–70`. -/
theorem controlled_background_imaginary_slope
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (i : ι) (sign : Bool) (band : Fin m)
    (z : ℂ) (room : z ∈ ((T.test i).geometry.room sign band).domain)
    (height : |z.im| ≤ 1) (l : Fin m) :
    |(((T.test i).geometry.determination sign band).background z l).im| ≤
      3 * T.commonBound * |z.im| := by
  let B := T.backgroundControl i sign band l
  have hdomain : z ∈ B.domain :=
    T.background_domain i sign band l ⟨room, (T.test i).cut_le_re_of_mem_room room⟩
  have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm]
    exact Complex.re_add_im z
  have hline : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ B.domain := by
    simpa [hz] using hdomain
  have hjet : ∀ h, h ≤ R.taylorOrder → ‖realJet h B.reference z.re‖ ≤ T.commonBound := by
    intro h hh
    exact (B.real_jet_bound h (by omega) z.re ⟨z.im, by simpa [hz] using hdomain⟩).trans
      (T.background_bound i sign band l)
  have hreal : (B.reference z.re).im = 0 := by
    rw [T.background_reference i sign band l z.re]
    simp
  have hcomparison :
      ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
        B.constant * |z.im| ^ (R.taylorOrder + 1) := by
    simpa [realJet, hz] using B.comparison 0 (by omega) z.re z.im hline
  have himErr : |(B.value z - realTaylor R.taylorOrder B.reference z.re z.im).im| ≤
      B.constant * |z.im| ^ (R.taylorOrder + 1) :=
    (Complex.abs_im_le_norm _).trans hcomparison
  have himTaylor := abs_im_realTaylor_sub_real_le height T.commonBound_positive.le hreal hjet
  have hpow : |z.im| ^ (R.taylorOrder + 1) ≤ |z.im| := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (pow_le_one₀ (abs_nonneg z.im) height (n := R.taylorOrder)) (abs_nonneg z.im)
  have hconstant : B.constant ≤ T.commonBound := T.background_bound i sign band l
  have hvalue : B.value z = ((T.test i).geometry.determination sign band).background z l :=
    T.background_value i sign band l room
  rw [← hvalue]
  calc
    |(B.value z).im| ≤
        |(B.value z - realTaylor R.taylorOrder B.reference z.re z.im).im| +
          |(realTaylor R.taylorOrder B.reference z.re z.im).im| := by
      have hsum : (B.value z).im =
          (B.value z - realTaylor R.taylorOrder B.reference z.re z.im).im +
            (realTaylor R.taylorOrder B.reference z.re z.im).im := by
        rw [Complex.sub_im]
        ring
      rw [hsum]
      exact abs_add_le _ _
    _ ≤ B.constant * |z.im| ^ (R.taylorOrder + 1) + 2 * T.commonBound * |z.im| :=
      add_le_add himErr himTaylor
    _ ≤ T.commonBound * |z.im| + 2 * T.commonBound * |z.im| := by
      calc
        _ = (2 * T.commonBound * |z.im|) +
              B.constant * |z.im| ^ (R.taylorOrder + 1) := by ring
        _ ≤ (2 * T.commonBound * |z.im|) +
              T.commonBound * |z.im| ^ (R.taylorOrder + 1) := by
          have hm := mul_le_mul_of_nonneg_right hconstant
            (pow_nonneg (abs_nonneg z.im) (R.taylorOrder + 1))
          calc
            (2 * T.commonBound * |z.im|) +
                B.constant * |z.im| ^ (R.taylorOrder + 1) =
                B.constant * |z.im| ^ (R.taylorOrder + 1) +
                  (2 * T.commonBound * |z.im|) := by ring
            _ ≤ T.commonBound * |z.im| ^ (R.taylorOrder + 1) +
                (2 * T.commonBound * |z.im|) := add_le_add_left hm _
            _ = (2 * T.commonBound * |z.im|) +
                T.commonBound * |z.im| ^ (R.taylorOrder + 1) := by ring
        _ ≤ (2 * T.commonBound * |z.im|) +
              T.commonBound * |z.im| := by
          have hm := mul_le_mul_of_nonneg_left hpow T.commonBound_positive.le
          calc
            (2 * T.commonBound * |z.im|) +
                T.commonBound * |z.im| ^ (R.taylorOrder + 1) =
                T.commonBound * |z.im| ^ (R.taylorOrder + 1) +
                  (2 * T.commonBound * |z.im|) := by ring
            _ ≤ T.commonBound * |z.im| + (2 * T.commonBound * |z.im|) :=
              add_le_add_left hm _
            _ = (2 * T.commonBound * |z.im|) +
                T.commonBound * |z.im| := by ring
        _ = T.commonBound * |z.im| + 2 * T.commonBound * |z.im| := by ring
    _ = 3 * T.commonBound * |z.im| := by ring

/-- Common controls of plan families from their chart background identities, before a packet
has been evaluated. Source: `08-mixed.tex:1138–1155,1285–1297`; `04-calculus.tex:46–70`. -/
theorem MixedWeightedChart.plan_chartControlled_of_background (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type} (T : ControlledPacketTests F b (X.plan array R').working ι)
    (hbackground : ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain → ∀ l,
      ((T.test i).geometry.determination sign j).background z l =
        X.extension.background ((T.test i).ordinary.value z) l) :
    2 + X.extraWeight ≤ (X.plan array R').working.minimumSideWeight ∧
      ∃ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∀ i,
        ChartControlledTest X.extension X.boxRoom M pw εm (T.test i) := by
  let εm : VanishingModulus := T.geometry_error
  let pw := max T.polylogBound T.bufferBound
  obtain ⟨C, hC⟩ := T.ordinary_room_drift
  let M := max (3 * T.commonBound) C
  refine ⟨X.extra_sideWeight array R', M, pw, εm, ?_⟩
  intro i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sign j z hz
    let P := raisePlanJetOrder
      ((buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest) 2
    have hrange := (T.test i).room_ordinary_range hz
    have hinside :
        (X.plan array R').working.ordinary.larger ⊆ X.planRoom array P.working := by
      exact fitPlanRoom_inside P (X.planRoom array P.working)
        (X.isOpen_planRoom array P.working) (X.germ_mem_planRoom array P.working)
    have hroom : (T.test i).ordinary.value z ∈ X.planRoom array P.working :=
      hinside hrange.2
    change (T.test i).ordinary.value z ∈
      X.boxRoom ∩ (leafComponentRoom (X.jet array).toPacketAtlas P.working X.boxRoom ∩ X.innerBox) at hroom
    exact hroom.1
  · exact hbackground i
  · intro sign j z hz hstart hwidth hheight l
    exact (controlled_background_imaginary_slope T i sign j z hz hheight l).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg z.im))
  · intro j a ha₀ ha₂ u hu hdomain
    exact (T.ordinary_jet_bound i j a (ha₂.trans (X.plan_jetOrder array R')) u hdomain
      ((T.test i).cut_lt_of_commonStart_lt hu).le).trans (by
        dsimp [M]
        nlinarith [T.commonBound_positive, le_max_left (3 * T.commonBound) C])
  · intro l u hu
    exact (Hilbert16.Separation.abs_deriv_referenceBackground_le (A := T) i l hu).trans (by
      dsimp [M]
      nlinarith [T.commonBound_positive, le_max_left (3 * T.commonBound) C])
  · intro sign j z hz hheight l
    have hbg' : ((T.test i).geometry.determination sign j).background z l =
        X.extension.background ((T.test i).ordinary.value z) l :=
      hbackground i sign j z hz l
    rw [← hbg']
    exact (controlled_background_drift T i sign j z hz ((T.test i).cut_le_re_of_mem_room hz) hheight l).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg z.im))
  · exact T.free_rules i
  · exact (T.geometry_bound i).trans (by dsimp [M]; nlinarith [T.commonBound_positive, le_max_left (3 * T.commonBound) C])
  · exact (T.buffer_bound i).trans (le_max_right _ _)
  · exact (T.polylog_bound i).trans (le_max_left _ _)
  · intro u hu
    exact T.geometry_error_bound i u (by rw [← (T.test i).geometry_backstep]; exact hu)
  · intro u l hu
    have hjet := Hilbert16.Separation.controlled_background_reference_jet_bound
      T i true l l (a := 0) (by omega) hu
    have href := T.background_reference i true l l u
    have hbound : |(T.test i).path.referenceBackground u l| ≤ T.commonBound := by
      simpa [realJet, href] using hjet
    exact hbound.trans (by
      dsimp [M]
      nlinarith [T.commonBound_positive, le_max_left (3 * T.commonBound) C])
  · intro sign j z hz hheight
    exact (hC i sign j z hz
      (lt_of_eq_of_lt (T.test i).geometry_backstep.symm
        ((T.test i).geometry.commonStart_lt_of_mem_room hz)).le hheight).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg z.im))

/-- The tests of a controlled family of a weighted chart's plan are controlled chart tests, and the plan's side
weight dominates the extra weight. Source: `08-mixed.tex:1138–1155,1285–1297`; `04-calculus.tex:46–70`. -/
theorem MixedWeightedChart.plan_chartControlled (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type} (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i)) :
    2 + X.extraWeight ≤ (X.plan array R').working.minimumSideWeight ∧
      ∃ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∀ i,
        ChartControlledTest (X.baseExtension.restrict X.radius X.radius_pos) X.boxRoom M pw εm (T.test i) := by
  exact X.plan_chartControlled_of_background array R' T
    (fun i => chartBackground_of_evaluation (X.jet array) X.nodes_pos (E' i))

/-- The tests of a controlled family of jet order at least two with chart background evaluations are controlled chart
tests on the chart domain (port of `plan_chartControlled`: the rooms lie in the chart preimage, and the first two
ordinary jets are read from the family's own jet order). Source: `08-mixed.tex:1138–1155,1285–1297`;
`04-calculus.tex:46–70`. -/
theorem MixedWeightedChart.family_chartControlled (X : MixedWeightedChart word A) (array : PairedArray m n b)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι) (hjet : 2 ≤ R.jetOrder)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE' : ∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (E' i)) :
    ∃ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∀ i,
      ChartControlledTest (X.baseExtension.restrict X.radius X.radius_pos)
        (X.baseExtension.restrict X.radius X.radius_pos).domain M pw εm (T.test i) := by
  let εm : VanishingModulus := T.geometry_error
  let pw := max T.polylogBound T.bufferBound
  obtain ⟨C, hC⟩ := T.ordinary_room_drift
  let M := max (3 * T.commonBound) C
  refine ⟨M, pw, εm, ?_⟩
  intro i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sign j z hz
    exact ((hE' i).1 sign j hz).2
  · exact chartBackground_of_evaluation (X.jet array) X.nodes_pos (E' i)
  · intro sign j z hz hstart hwidth hheight l
    exact (controlled_background_imaginary_slope T i sign j z hz hheight l).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg z.im))
  · intro j a ha₀ ha₂ u hu hdomain
    exact (T.ordinary_jet_bound i j a (ha₂.trans hjet) u hdomain
      ((T.test i).cut_lt_of_commonStart_lt hu).le).trans (by
        dsimp [M]
        nlinarith [T.commonBound_positive, le_max_left (3 * T.commonBound) C])
  · intro l u hu
    exact (Hilbert16.Separation.abs_deriv_referenceBackground_le (A := T) i l hu).trans (by
      dsimp [M]
      nlinarith [T.commonBound_positive, le_max_left (3 * T.commonBound) C])
  · intro sign j z hz hheight l
    have hbg' : ((T.test i).geometry.determination sign j).background z l =
        (X.baseExtension.restrict X.radius X.radius_pos).background ((T.test i).ordinary.value z) l :=
      chartBackground_of_evaluation (X.jet array) X.nodes_pos (E' i) sign j z hz l
    rw [← hbg']
    exact (controlled_background_drift T i sign j z hz ((T.test i).cut_le_re_of_mem_room hz) hheight l).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg z.im))
  · exact T.free_rules i
  · exact (T.geometry_bound i).trans (by dsimp [M]; nlinarith [T.commonBound_positive, le_max_left (3 * T.commonBound) C])
  · exact (T.buffer_bound i).trans (le_max_right _ _)
  · exact (T.polylog_bound i).trans (le_max_left _ _)
  · intro u hu
    exact T.geometry_error_bound i u (by rw [← (T.test i).geometry_backstep]; exact hu)
  · intro u l hu
    have hjet := Hilbert16.Separation.controlled_background_reference_jet_bound
      T i true l l (a := 0) (by omega) hu
    have href := T.background_reference i true l l u
    have hbound : |(T.test i).path.referenceBackground u l| ≤ T.commonBound := by
      simpa [realJet, href] using hjet
    exact hbound.trans (by
      dsimp [M]
      nlinarith [T.commonBound_positive, le_max_left (3 * T.commonBound) C])
  · intro sign j z hz hheight
    exact (hC i sign j z hz
      (lt_of_eq_of_lt (T.test i).geometry_backstep.symm
        ((T.test i).geometry.commonStart_lt_of_mem_room hz)).le hheight).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg z.im))

end Hilbert16.MixedLayers
