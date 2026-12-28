import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DependentColumnJets
import Hilbert16.CleanRoom.Calculus.FreeColumnJets
import Hilbert16.CleanRoom.Calculus.PreparedColumnGapUpper
import Hilbert16.CleanRoom.Calculus.PreparedColumnRateLower
import Hilbert16.CleanRoom.Calculus.PreparedColumnRateUpper
import Hilbert16.CleanRoom.Calculus.PreparedNativeRealTransfer
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
/-! # The real column of a free path with a new background

At a column of a controlled family beyond a common threshold, every bounded change of the real
background keeps the ordered real estimates of the whole flag. The free nodes keep their
logarithms. Nothing is asked about the caps, the tunings or the marks of the path.
Source: `02-flags.tex:366–387,409–505`; `04-calculus.tex:46–77,795–812`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.PathEstimates (plog)
open scoped ContDiff Topology

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- The real estimates of a flag at one column, without its marks.
Source: `02-flags.tex:366–387,409–505`. -/
structure TrialColumn (P : FreePath F) (u floor K : ℝ) (p : ℕ) : Prop where
  column : RealColumn P u floor K p
  speed : ∀ i, floor ≤ P.rate i u
  rate_upper : ∀ i, P.rate i u ≤ K * P.referenceLog i u * plog p (P.referenceLog i u)
  gap_lower : ∀ i j, i < j → (P.referenceLog i u - P.referenceLog j u) / 2 ≤ P.rate i u - P.rate j u
  gap_upper : ∀ i j, i < j → P.rate i u - P.rate j u ≤
    K * (P.referenceLog i u - P.referenceLog j u) * plog p (P.referenceLog i u - P.referenceLog j u)
  adjacent_speed : ∀ (i : Fin m) (h : i.val + 1 < m),
    (P.rate i u - P.rate ⟨i.val + 1, h⟩ u) / (P.referenceLog i u - P.referenceLog ⟨i.val + 1, h⟩ u) ≤
      K * P.rate ⟨i.val + 1, h⟩ u
  source : ∀ i j, j.val = i.val + 1 → PreparedExceptionalRateSource P i j u

/-- Enlarge the constant and the exponent of a polylogarithmic bound. -/
theorem polylog_enlarge {x a a' : ℝ} {e e' : ℕ} (one : 1 ≤ x) (nonneg : 0 ≤ a) (le : a ≤ a') (exp : e ≤ e') :
    a * x * plog e x ≤ a' * x * plog e' x := by
  have base : 1 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg one]
  have xn : 0 ≤ x := zero_le_one.trans one
  exact mul_le_mul (mul_le_mul_of_nonneg_right le xn) (pow_le_pow_right₀ base exp)
    (pow_nonneg (zero_le_one.trans base) _) (mul_nonneg (nonneg.trans le) xn)

/-- A common threshold on every controlled family with a given common bound and polylog exponent gives the real column
of every path with the same free logarithms and a bounded real background; the constants of the column are fixed by the
bounds before the family.
Source: `02-flags.tex:366–387,409–505`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_trialColumn_uniform (anchors : PacketRegimeWitness C) {M : ℝ} (hM : 0 < M) (common : ℝ)
    (polylog : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ common ≤ K ∧ polylog ≤ p ∧
      ∀ {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
      2 ≤ R.jetOrder → A.commonBound ≤ common → A.polylogBound ≤ polylog →
      ∀ floor : ℝ, ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          TrialColumn (FreePath.withReferenceBackground (A.test a).path β smooth) t floor K p := by
  classical
  obtain ⟨Kr, pr, KrPositive, upperRatesAll⟩ :=
    controlledFamily_preparedRateUpper_uniform (F := F) anchors hM common polylog
  obtain ⟨Kg, pg, KgPositive, upperGapsAll⟩ :=
    controlledFamily_preparedGapUpper_uniform (F := F) anchors hM common polylog
  let K := max 1 (max Kr (max Kg (max 6 common)))
  let p := max polylog (max pr pg)
  have K1 : 1 ≤ K := le_max_left _ _
  have KKr : Kr ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have KKg : Kg ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have KKs' : max 6 common ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have KKc' : common ≤ K := (le_max_right _ _).trans KKs'
  have ppa' : polylog ≤ p := le_max_left _ _
  have ppr : pr ≤ p := (le_max_left _ _).trans (le_max_right _ _)
  have ppg : pg ≤ p := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, p, K1, KKc', ppa', fun {n b R ι} A order commonLe polylogLe floor => ?_⟩
  have KKs : max 6 A.commonBound ≤ K := (max_le_max le_rfl commonLe).trans KKs'
  have KKc : A.commonBound ≤ K := commonLe.trans KKc'
  have ppa : A.polylogBound ≤ p := polylogLe.trans ppa'
  obtain ⟨H₂, c₂, lowerRates⟩ := controlledFamily_preparedRateLower anchors A hM
  obtain ⟨H₃, c₃, upperRates⟩ := upperRatesAll A commonLe polylogLe
  obtain ⟨H₄, c₄, lowerGaps⟩ := controlledFamily_preparedGapLower anchors A hM
  obtain ⟨H₅, c₅, upperGaps⟩ := upperGapsAll A commonLe polylogLe
  obtain ⟨H₆, c₆, relative⟩ := controlledFamily_preparedRelativeSpeed anchors A hM
  obtain ⟨H₇, c₇, leading⟩ := controlledFamily_preparedLeadingValues anchors A hM
  obtain ⟨H₈, c₈, signed⟩ := controlledFamily_preparedAdjacentGapScales anchors A hM
  obtain ⟨H₉, c₉, source⟩ := controlledFamily_preparedExceptionalRateSources anchors A hM
  obtain ⟨U, small⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num)))
  let T := max floor (max 2 (Real.exp U))
  have Tfloor : floor ≤ T := le_max_left _ _
  have T2 : 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have TU : Real.exp U ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨H₁, c₁, floors⟩ := controlledFamily_preparedAllFloors anchors A hM (zero_lt_two.trans_le T2)
  let cuts := [H₁, H₂, H₃, H₄, H₅, H₆, H₇, H₈, H₉]
  let H : RateThreshold m := ⟨cuts.flatMap RateThreshold.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro comparison mem
    obtain ⟨threshold, inList, used⟩ := List.mem_flatMap.mp mem
    simp only [cuts, List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c₁ _ used
    · exact c₂ _ used
    · exact c₃ _ used
    · exact c₄ _ used
    · exact c₅ _ used
    · exact c₆ _ used
    · exact c₇ _ used
    · exact c₈ _ used
    · exact c₉ _ used
  intro a t late ready β smooth bg
  have use (threshold : RateThreshold m) (included : threshold ∈ cuts) : threshold.Ready (A.test a).path t := by
    intro comparison mem
    exact ready comparison (List.mem_flatMap.mpr ⟨threshold, included, mem⟩)
  let old := A.test a
  let P := FreePath.withReferenceBackground old.path β smooth
  have started : old.path.start < t := old.path_backstep.trans_lt late
  have room : (old.geometry.room true P.smallestNode).start < t :=
    ((old.geometry.common_start true P.smallestNode).trans old.geometry_backstep).trans_lt late
  have read : (∀ i, T ≤ P.referenceLog i t ∧ T ≤ P.rate i t) ∧ ∀ i j, i < j →
      T ≤ P.referenceLog i t - P.referenceLog j t ∧ T ≤ P.rate i t - P.rate j t :=
    floors a t late (use H₁ (by simp [cuts])) β smooth bg
  have low : ∀ i, P.referenceLog i t / 2 ≤ P.rate i t := lowerRates a t late (use H₂ (by simp [cuts])) β smooth bg
  have one (i : Fin m) : 1 ≤ P.referenceLog i t := by linarith only [T2, (read.1 i).1]
  have gapOne (i j : Fin m) (o : i < j) : 1 ≤ P.referenceLog i t - P.referenceLog j t := by
    linarith only [T2, (read.2 i j o).1]
  -- the free nodes keep their logarithms
  have sameLog (l : Fin k) : P.referenceLog (F.freeNode l) =ᶠ[𝓝 t] old.path.referenceLog (F.freeNode l) := by
    filter_upwards [Ioi_mem_nhds started] with v past
    rw [P.free_agreement l v past, old.path.free_agreement l v past]
    rfl
  have sameRate (l : Fin k) : P.rate (F.freeNode l) =ᶠ[𝓝 t] old.path.rate (F.freeNode l) := by
    filter_upwards [(sameLog l).eventually_nhds] with v same
    exact Filter.EventuallyEq.deriv_eq same
  have clock : Real.exp U ≤ Real.exp t := by
    rw [← P.smallest_log t started]
    exact TU.trans (read.1 _).1
  have error : old.geometry.error.value t ≤ 1 / 16 :=
    (A.geometry_error_bound a t late.le).trans (small t (Real.exp_le_exp.mp clock)).le
  have jets : 2 ≤ old.geometry.jetOrder := by
    have := old.geometry_order
    omega
  have ordered (i j : Fin m) (o : i ≤ j) : P.rate j t ≤ P.rate i t := by
    rcases o.lt_or_eq with strict | same
    · linarith only [T2, (read.2 i j strict).2]
    · rw [same]
  refine ⟨⟨⟨started, fun l => Tfloor.trans (read.1 _).1, fun l l' o => Tfloor.trans (read.2 _ _ o).1,
    fun l => low _, fun l l' o => ordered _ _ o, fun l => ?_, fun l l' step => ?_⟩,
    fun i => Tfloor.trans (read.1 i).1, fun i j o => Tfloor.trans (read.2 i j o).1, low, ordered,
    leading a t late (use H₇ (by simp [cuts])) β smooth bg, signed a t late (use H₈ (by simp [cuts])) β smooth bg⟩,
    fun i => Tfloor.trans (read.1 i).2, fun i => ?_, lowerGaps a t late (use H₄ (by simp [cuts])) β smooth bg,
    fun i j o => ?_, fun i h => ?_, source a t late (use H₉ (by simp [cuts])) β smooth bg⟩
  · rw [(sameRate l).deriv_eq, (sameRate l).eq_of_nhds]
    have h := old.geometry.second_rate_small true P.smallestNode (F.freeNode l) t room
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_right error (sq_nonneg (old.path.rate (F.freeNode l) t))
    linarith only [this]
  · have strict : F.freeNode l < F.freeNode l' := Fin.lt_def.mpr (by omega)
    intro g
    have g1 : 1 ≤ g := gapOne _ _ strict
    have sameGap : g = old.path.referenceLog (F.freeNode l) t - old.path.referenceLog (F.freeNode l') t :=
      congrArg₂ (· - ·) (sameLog l).eq_of_nhds (sameLog l').eq_of_nhds
    have const : 0 ≤ old.geometry.constant := old.geometry.constant_positive.le
    have enlarge : old.geometry.constant * g * plog old.geometry.polylogPower g ≤ K * g * plog p g :=
      polylog_enlarge g1 const ((A.geometry_bound a).trans KKc) ((A.polylog_bound a).trans ppa)
    have gapJet (r : ℕ) (pos : 0 < r) (le : r ≤ 2) :
        ‖realJet r (fun v => ((old.path.referenceLog (F.freeNode l) v -
          old.path.referenceLog (F.freeNode l') v : ℝ) : ℂ)) t‖ ≤ K * g * plog p g := by
      have h := old.geometry.gap_jet_bounds true P.smallestNode (F.freeNode l) (F.freeNode l') r t strict pos
        (le.trans jets) room
      rw [← sameGap] at h
      exact h.trans enlarge
    have diff (i : Fin m) : ContDiff ℝ (⊤ : ℕ∞) (old.path.referenceLog i) := old.path.referenceLog_smooth i
    have real (r : ℕ) : realJet r (fun v => ((old.path.referenceLog (F.freeNode l) v -
        old.path.referenceLog (F.freeNode l') v : ℝ) : ℂ)) t = ((iteratedDeriv r (fun v =>
          old.path.referenceLog (F.freeNode l) v - old.path.referenceLog (F.freeNode l') v) t : ℝ) : ℂ) :=
      congrFun (Hilbert16.ImplicitRoots.realJet_ofReal r _) t
    have first : deriv (fun v => old.path.referenceLog (F.freeNode l) v - old.path.referenceLog (F.freeNode l') v) =
        fun v => old.path.rate (F.freeNode l) v - old.path.rate (F.freeNode l') v := by
      funext v
      exact deriv_fun_sub ((diff _).differentiable (by simp) v) ((diff _).differentiable (by simp) v)
    constructor
    · have h := gapJet 1 one_pos (by norm_num)
      rw [real 1, iteratedDeriv_one, Complex.norm_real, Real.norm_eq_abs, first] at h
      rw [(sameRate l).eq_of_nhds, (sameRate l').eq_of_nhds]
      exact h
    · have h := gapJet 2 two_pos le_rfl
      rw [real 2, iteratedDeriv_succ, iteratedDeriv_one, Complex.norm_real, Real.norm_eq_abs, first] at h
      have rateDiff (i : Fin m) : DifferentiableAt ℝ (old.path.rate i) t :=
        ((contDiff_infty_iff_deriv.mp (diff i)).2.differentiable (by simp)) t
      rw [deriv_fun_sub (rateDiff _) (rateDiff _)] at h
      rw [(sameRate l).deriv_eq, (sameRate l').deriv_eq]
      exact h
  · exact (upperRates a t late (use H₃ (by simp [cuts])) β smooth bg i).trans (polylog_enlarge (one i) KrPositive.le KKr ppr)
  · exact (upperGaps a t late (use H₅ (by simp [cuts])) β smooth bg i j o).trans
      (polylog_enlarge (gapOne i j o) KgPositive.le KKg ppg)
  · exact (relative a t late (use H₆ (by simp [cuts])) β smooth bg i ⟨i.val + 1, h⟩ rfl).trans
      (mul_le_mul_of_nonneg_right KKs (by linarith only [T2, (read.1 ⟨i.val + 1, h⟩).2]))

/-- A common threshold on a controlled family gives the real column of every path with the same
free logarithms and a bounded real background.
Source: `02-flags.tex:366–387,409–505`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_trialColumn (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (order : 2 ≤ R.jetOrder) {M : ℝ} (hM : 0 < M) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ A.commonBound ≤ K ∧ A.polylogBound ≤ p ∧
      ∀ floor : ℝ, ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ (β : ℝ → Space m) (smooth : ContDiff ℝ (⊤ : ℕ∞) β),
          (∀ l, |β t l| ≤ M ∧ |deriv (fun u => β u l) t| ≤ M) →
          TrialColumn (FreePath.withReferenceBackground (A.test a).path β smooth) t floor K p := by
  obtain ⟨K, p, K1, KA, pA, columns⟩ :=
    controlledFamily_trialColumn_uniform (F := F) anchors hM A.commonBound A.polylogBound
  exact ⟨K, p, K1, KA, pA, columns A order le_rfl le_rfl⟩

#print axioms controlledFamily_trialColumn_uniform
#print axioms controlledFamily_trialColumn

end Hilbert16.CleanRoom
