import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.Weighted.Pending.ChartRealColumn
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-!
# Real-column scale, exponent and analytic curve helpers for weighted pole sweeps
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

theorem poleSlope_rate_le_of_le {W : PacketRequest m n k b} (T : PacketTest F n b W) (sign : Bool)
    {u : ℝ} (hu : T.geometry.commonStart < u) {j l : Fin m} (hjl : j ≤ l) :
    T.path.rate l u ≤ T.path.rate j u := by
  have hst : (T.geometry.room sign j).start < u := by
    rw [T.geometry.common_start]
    exact hu
  rcases hjl.lt_or_eq with hlt | heq
  · exact (T.geometry.real_rate_order sign j j l u hst hlt).le
  · subst heq
    exact le_rfl

theorem poleSlope_exp_le_rate {W : PacketRequest m n k b} (T : PacketTest F n b W) (sign : Bool)
    (j : Fin m) {u : ℝ} (hu : T.geometry.commonStart < u) :
    Real.exp u ≤ T.path.rate j u := by
  have hpu : T.path.start < u := lt_of_le_of_lt T.geometry.path_start hu
  have hsm : T.path.rate T.path.smallestNode u = Real.exp u := by
    unfold FreePath.rate
    have h : Filter.EventuallyEq (nhds u) (T.path.referenceLog T.path.smallestNode) Real.exp :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpu) (fun v hv => T.path.smallest_log v hv)
    rw [h.deriv_eq, Real.deriv_exp]
  have hjs : j ≤ T.path.smallestNode := by
    rw [Fin.le_def]
    have := T.path.smallest_last
    omega
  have hst : (T.geometry.room sign j).start < u := by
    rw [T.geometry.common_start]
    exact hu
  rcases hjs.lt_or_eq with hlt | heq
  · rw [← hsm]
    exact (T.geometry.real_rate_order sign j j T.path.smallestNode u hst hlt).le
  · rw [heq, hsm]

theorem poleSlope_one_le_rate {W : PacketRequest m n k b} (T : PacketTest F n b W) (sign : Bool)
    (j : Fin m) {u : ℝ} (hu : T.geometry.commonStart < u)
    (hlog : 1 ≤ T.path.referenceLog T.path.smallestNode u) :
    1 ≤ T.path.rate j u := by
  have hpu : T.path.start < u := lt_of_le_of_lt T.geometry.path_start hu
  have hexp : Real.exp u = T.path.referenceLog T.path.smallestNode u :=
    (T.path.smallest_log u hpu).symm
  have h1 : 1 ≤ Real.exp u := by
    rw [hexp]
    exact hlog
  exact h1.trans (poleSlope_exp_le_rate T sign j hu)

private theorem poleSlope_flagScaleVector_eq (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    (hfree : ∀ l, Z (F.freeNode l) = X l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i)) :
    flagScaleVector F B X = Z := by
  classical
  let T := flagScaleStep F B X
  have hiterate : ∀ r (i : Fin m), m ≤ r + i.val → (T^[r] 0) i = Z i := by
    intro r
    induction r with
    | zero =>
        intro i hi
        omega
    | succ r ih =>
        intro i hi
        by_cases hfreei : i ∈ Set.range F.freeNode
        · rw [Function.iterate_succ_apply']
          simp only [T, flagScaleStep, dif_pos hfreei]
          obtain ⟨l, hl⟩ := Set.mem_range.mp hfreei
          have hchoose : Classical.choose (Set.mem_range.mp hfreei) = l := by
            apply F.freeNode.injective
            calc
              F.freeNode (Classical.choose (Set.mem_range.mp hfreei)) = i :=
                Classical.choose_spec (Set.mem_range.mp hfreei)
              _ = F.freeNode l := hl.symm
          rw [hchoose, ← hl, hfree l]
        · rw [Function.iterate_succ_apply']
          simp only [T, flagScaleStep, dif_neg hfreei]
          have hsum : (∑ j, (F.coefficient i j : ℂ) * (T^[r] 0) j) =
              ∑ j, (F.coefficient i j : ℂ) * Z j := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hzero : F.coefficient i j = 0
            · simp [hzero]
            · have hij : i < j := by
                by_contra hnot
                exact hzero (F.triangular i j (le_of_not_gt hnot))
              rw [ih j (by omega)]
          rw [hsum]
          exact (hdep i hfreei).symm
  unfold flagScaleVector
  funext i
  exact hiterate m i (by omega)

theorem poleSlope_flagScales_real {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (E : FlagChartExtension D) {v : ℝ} (hstart : T.path.start < v)
    (hbg : ∀ l, E.background (T.ordinary.value (v : ℂ)) l = (T.path.referenceBackground v l : ℂ)) :
    flagScales E (T.input (v : ℂ)) = fun l => (Real.exp (T.path.referenceLog l v) : ℂ) := by
  classical
  have hord : complexOrdinaryPart (T.input (v : ℂ)) = T.ordinary.value (v : ℂ) := by
    funext j
    simp [complexOrdinaryPart, PacketTest.input]
  have hfree : complexFreePart (T.input (v : ℂ)) = fun l => Complex.exp (T.path.freeLog v l) := by
    funext l
    simp [complexFreePart, PacketTest.input]
  have hfreeLog : ∀ l, T.path.freeLog v l = ((T.path.freeLog v l).re : ℂ) := fun l =>
    Complex.ext (by simp) (by simp [T.path.freeLog_real v hstart l])
  unfold flagScales
  rw [hord, hfree]
  apply poleSlope_flagScaleVector_eq F _ _ _
  · intro l
    show (Real.exp (T.path.referenceLog (F.freeNode l) v) : ℂ) = Complex.exp (T.path.freeLog v l)
    rw [T.path.free_agreement l v hstart]
    conv_rhs => rw [hfreeLog l]
    rw [Complex.ofReal_exp]
  · intro i hi
    have hdep := T.path.dependent_agreement i v hstart hi
    show (Real.exp (T.path.referenceLog i v) : ℂ) = Complex.exp (∑ j, (F.coefficient i j : ℂ) *
      (Real.exp (T.path.referenceLog j v) : ℂ) + E.background (T.ordinary.value (v : ℂ)) i)
    rw [hbg i, hdep, Complex.ofReal_exp]
    push_cast
    rfl

private theorem poleSlope_exp_neg_of_leading {m : ℕ} {v : Space m} {j : Fin m}
    (hj : v j < 0) (hzero : ∀ l, l < j → v l = 0) : exponentOfCoordinates m v < 0 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [← exponentOfCoordinates_zero (m + 1)]
    change toLex (v 0, exponentOfCoordinates m (Fin.tail v)) <
      toLex (0, exponentOfCoordinates m 0)
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hj)
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := Fin.ext (by dsimp [j']; omega)
      refine Or.inr ⟨by simp [hzero 0 hjpos], ?_⟩
      rw [exponentOfCoordinates_zero m]
      exact ih (v := Fin.tail v) (j := j') (by simpa only [Fin.tail, hj'] using hj)
        (fun l hl => hzero l.succ (by rw [← hj']; exact Fin.succ_lt_succ_iff.mpr hl))

theorem poleSlope_firstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  have heq : flagFirstIndex ν = Nat.find hex := by simp [flagFirstIndex, dif_pos hex]
  rw [heq] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

theorem poleSlope_firstIndex_lt_of_pos {m : ℕ} {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ν = 0 := funext fun l => h l.val l.isLt
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have heq : flagFirstIndex ν = Nat.find hex := by simp [flagFirstIndex, dif_pos hex]
  rw [heq]
  exact (Nat.find_spec hex).1

theorem poleSlope_firstIndex_pos {m : ℕ} {ν : Space m} (hpos : 0 < exponentOfCoordinates m ν)
    {hf : flagFirstIndex ν < m} : 0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ν = 0 := funext fun l => h l.val l.isLt
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have heq : flagFirstIndex ν = Nat.find hex := by simp [flagFirstIndex, dif_pos hex]
  have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin m) = ⟨Nat.find hex, (Nat.find_spec hex).1⟩ :=
    Fin.ext heq
  have hnor : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
    intro hz
    exact (Nat.find_spec hex).2 (by rwa [hidx] at hz)
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq0 | hgt
  · exact absurd (poleSlope_exp_neg_of_leading hneg (fun l hl =>
      poleSlope_firstIndex_zero_of_lt l.isLt hl)) (not_lt.mpr hpos.le)
  · exact absurd heq0 hnor
  · exact hgt

theorem poleSlope_analytic_ball_bounds {U : Set (ComplexSpace n)} {f : ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {R : ℝ} (_hR : 0 < R)
    (hsub : Metric.closedBall (complexify b) (2 * R) ⊆ U) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      (∀ w ∈ Metric.closedBall (complexify b) (2 * R), ‖f w‖ ≤ K) ∧
      ∀ w ∈ Metric.closedBall (complexify b) (2 * R),
        ∀ w' ∈ Metric.closedBall (complexify b) (2 * R), ‖f w - f w'‖ ≤ L * ‖w - w'‖ := by
  let s := Metric.closedBall (complexify b) (2 * R)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hcont : ContinuousOn f s := hf.continuousOn.mono hsub
  obtain ⟨K₀, hK₀⟩ := hs.exists_bound_of_continuousOn hcont
  have hloc : LocallyLipschitzOn s f := by
    intro w hw
    obtain ⟨L₀, t, ht, hL⟩ := (hf w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    exact ⟨L₀, s ∩ t, inter_mem_nhdsWithin _ ht, hL.mono Set.inter_subset_right⟩
  obtain ⟨L₀, hL₀⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨max 0 K₀, (L₀ : ℝ) + 1, le_max_left _ _, by positivity, fun w hw => ?_, fun w hw w' hw' => ?_⟩
  · exact (hK₀ w hw).trans (le_max_right _ _)
  · have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hL₀) w hw w' hw'
    have hnorm : ‖f w - f w'‖ ≤ (L₀ : ℝ) * ‖w - w'‖ := by simpa only [dist_eq_norm] using hdist
    exact hnorm.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem poleSlope_ordinary_curve_deriv {W : PacketRequest m n k b} (T : PacketTest F n b W) {u : ℝ}
    (hu : (u : ℂ) ∈ T.ordinary.domain)
    {M : ℝ} (hε1 : ∀ i, ‖realJet 1 (fun v => (T.ordinary.real_reference v i : ℂ)) u‖ ≤ |M|)
    {U : Set (ComplexSpace n)} {f : ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {R K L : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hsub : Metric.closedBall (complexify b) (2 * R) ⊆ U)
    (hKb : ∀ w ∈ Metric.closedBall (complexify b) (2 * R), ‖f w‖ ≤ K)
    (hLb : ∀ w ∈ Metric.closedBall (complexify b) (2 * R),
      ∀ w' ∈ Metric.closedBall (complexify b) (2 * R), ‖f w - f w'‖ ≤ L * ‖w - w'‖)
    (hpu : T.ordinary.value (u : ℂ) ∈ Metric.ball (complexify b) R) :
    ∃ D : ℂ, HasDerivAt (fun v : ℝ => f (T.ordinary.value (v : ℂ))) D u ∧
      ‖f (T.ordinary.value (u : ℂ))‖ ≤ K ∧ ‖D‖ ≤ (|M| + 1) * L := by
  have hd : DifferentiableAt ℂ T.ordinary.value (u : ℂ) :=
    (T.ordinary.holomorphic (u : ℂ) hu).differentiableAt
  have hp : HasDerivAt (fun v : ℝ => T.ordinary.value (v : ℂ)) (deriv T.ordinary.value (u : ℂ)) u :=
    hasDerivAt_pi.mpr fun i => HasDerivAt.comp_ofReal ((hasDerivAt_pi.mp hd.hasDerivAt) i)
  have hp_norm : ‖deriv T.ordinary.value (u : ℂ)‖ ≤ |M| := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg M)).mpr
    intro i
    have hi : HasDerivAt (fun v : ℝ => T.ordinary.value (v : ℂ) i) (deriv T.ordinary.value (u : ℂ) i) u :=
      (hasDerivAt_pi.mp hp) i
    have hopen : ∀ᶠ v : ℝ in nhds u, (v : ℂ) ∈ T.ordinary.domain :=
      (T.ordinary.domain_open.preimage Complex.continuous_ofReal).mem_nhds hu
    have hev : (fun v : ℝ => T.ordinary.value (v : ℂ) i) =ᶠ[nhds u]
        (fun v : ℝ => (T.ordinary.real_reference v i : ℂ)) := by
      filter_upwards [hopen] with v hv
      exact congrFun (T.ordinary.real_agreement v hv) i
    have hreal : deriv (fun v : ℝ => (T.ordinary.real_reference v i : ℂ)) u =
        deriv T.ordinary.value (u : ℂ) i := (hi.congr_of_eventuallyEq hev.symm).deriv
    have hb := hε1 i
    unfold realJet at hb
    simp only [Function.iterate_one] at hb
    rwa [← hreal]
  have hballsub : Metric.ball (complexify b) R ⊆ Metric.closedBall (complexify b) (2 * R) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hfAt : DifferentiableAt ℂ f (T.ordinary.value (u : ℂ)) :=
    (hf _ (hsub (hballsub hpu))).differentiableAt
  let Dval : ℂ := ((fderiv ℂ f (T.ordinary.value (u : ℂ))).restrictScalars ℝ)
    (deriv T.ordinary.value (u : ℂ))
  have hcomp : HasDerivAt (fun v : ℝ => f (T.ordinary.value (v : ℂ))) Dval u :=
    (hfAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hp
  refine ⟨Dval, hcomp, hKb _ (hballsub hpu), ?_⟩
  have hlip : ∀ᶠ v : ℝ in nhds u,
      ‖f (T.ordinary.value (v : ℂ)) - f (T.ordinary.value (u : ℂ))‖ ≤
        L * ‖T.ordinary.value (v : ℂ) - T.ordinary.value (u : ℂ)‖ := by
    filter_upwards [hp.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hpu)] with v hv
    exact hLb _ (hballsub hv) _ (hballsub hpu)
  have hbound : ‖Dval‖ ≤ L * (‖deriv T.ordinary.value (u : ℂ)‖ + 1) := by
    apply hcomp.le_of_lip' (by positivity)
    filter_upwards [hlip, (hasDerivAt_iff_isLittleO.mp hp).def one_pos] with v hv1 hv2
    have hpv : ‖T.ordinary.value (v : ℂ) - T.ordinary.value (u : ℂ)‖ ≤
        (‖deriv T.ordinary.value (u : ℂ)‖ + 1) * ‖v - u‖ := by
      have hsm : ‖(v - u) • deriv T.ordinary.value (u : ℂ)‖ =
          ‖v - u‖ * ‖deriv T.ordinary.value (u : ℂ)‖ := norm_smul _ _
      have h1 := norm_add_le
        (T.ordinary.value (v : ℂ) - T.ordinary.value (u : ℂ) - (v - u) • deriv T.ordinary.value (u : ℂ))
        ((v - u) • deriv T.ordinary.value (u : ℂ))
      rw [sub_add_cancel] at h1
      have h2 : ‖T.ordinary.value (v : ℂ) - T.ordinary.value (u : ℂ) -
          (v - u) • deriv T.ordinary.value (u : ℂ)‖ ≤ 1 * ‖v - u‖ := by simpa using hv2
      nlinarith [norm_nonneg (v - u), norm_nonneg (deriv T.ordinary.value (u : ℂ))]
    calc ‖f (T.ordinary.value (v : ℂ)) - f (T.ordinary.value (u : ℂ))‖
        ≤ L * ‖T.ordinary.value (v : ℂ) - T.ordinary.value (u : ℂ)‖ := hv1
      _ ≤ L * ((‖deriv T.ordinary.value (u : ℂ)‖ + 1) * ‖v - u‖) := mul_le_mul_of_nonneg_left hpv hL
      _ = L * (‖deriv T.ordinary.value (u : ℂ)‖ + 1) * ‖v - u‖ := by ring
  nlinarith

end Hilbert16.MixedLayers
