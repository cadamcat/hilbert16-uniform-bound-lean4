import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackgroundImaginarySlope
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DependentColumnJets
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.PreparedNativeExceptionalRates
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.ServedBackgrounds
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TaylorReferenceBackground
import Hilbert16.CleanRoom.Calculus.TrialPathEstimates
import Hilbert16.CleanRoom.Calculus.TrialRealColumn
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.TunedPathEstimates
import Hilbert16.CleanRoom.Calculus.TunedTrialColumn
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.TaylorPoly
/-! # The path estimates of a member with its own real background

A member of a controlled tuned family keeps its free path, its marks and its real background. The Taylor
polynomials of the real background give a smooth determination over the whole forward ray, and beyond a common
threshold this determination has the estimates which the contour construction reads, in every jet order of the
member. Source: `02-flags.tex:338–364,366–407,495–552,793–835`; `04-calculus.tex:46–77,795–812`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.PathEstimates
open scoped ContDiff Topology

/-- The antiholomorphic defect of a Taylor extension is its last term.
Source: `02-flags.tex:338–364`; `04-calculus.tex:46–57,110–127`. -/
theorem realTaylor_defect {f : ℝ → ℂ} (smooth : ContDiff ℝ ∞ f) (z : ℂ) (N : ℕ) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z : ℂ => realTaylor N f z.re z.im) L z ∧
      L 1 + Complex.I * L Complex.I = (Complex.I * (z.im : ℂ)) ^ N / (N.factorial : ℂ) * realJet (N + 1) f z.re := by
  have jet (h : ℕ) : HasDerivAt (realJet h f) (realJet (h + 1) f z.re) z.re := by
    have c : ContDiff ℝ ∞ (realJet h f) := ContDiff.iterate_deriv h smooth
    have e : realJet (h + 1) f z.re = deriv (realJet h f) z.re := by
      simp only [realJet, Function.iterate_succ_apply']
    rw [e]
    exact (c.differentiable (by simp) z.re).hasDerivAt
  have real (h : ℕ) : HasFDerivAt (fun w : ℂ => realJet h f w.re)
      ((ContinuousLinearMap.toSpanSingleton ℝ (realJet (h + 1) f z.re)).comp Complex.reCLM) z :=
    HasFDerivAt.comp z (jet h).hasFDerivAt (Complex.reCLM.hasFDerivAt (x := z))
  have line : HasFDerivAt (fun w : ℂ => Complex.I * (w.im : ℂ)) (Complex.I • (Complex.ofRealCLM.comp Complex.imCLM)) z :=
    ((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt (x := z)).const_mul Complex.I
  induction N with
  | zero =>
    refine ⟨(ContinuousLinearMap.toSpanSingleton ℝ (realJet 1 f z.re)).comp Complex.reCLM, ?_, ?_⟩
    · have h := real 0
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp [realTaylor]
    · simp
  | succ N ih =>
    obtain ⟨L, der, defect⟩ := ih
    have power : HasFDerivAt (fun w : ℂ => (Complex.I * (w.im : ℂ)) ^ (N + 1) / ((N + 1).factorial : ℂ))
        (((Complex.I * (z.im : ℂ)) ^ N / (N.factorial : ℂ)) • (Complex.I • (Complex.ofRealCLM.comp Complex.imCLM))) z := by
      have h := (line.pow (N + 1)).mul_const (((N + 1).factorial : ℂ)⁻¹)
      simp only [← div_eq_mul_inv] at h
      convert h using 1
      ext w
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have a : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      have b : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      field_simp
      rw [nsmul_eq_mul]
      push_cast
      ring
    refine ⟨L + (((Complex.I * (z.im : ℂ)) ^ (N + 1) / ((N + 1).factorial : ℂ)) •
        ((ContinuousLinearMap.toSpanSingleton ℝ (realJet (N + 1 + 1) f z.re)).comp Complex.reCLM) +
        (realJet (N + 1) f z.re) • (((Complex.I * (z.im : ℂ)) ^ N / (N.factorial : ℂ)) •
          (Complex.I • (Complex.ofRealCLM.comp Complex.imCLM)))), ?_, ?_⟩
    · refine (der.add (power.mul (real (N + 1)))).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp only [realTaylor, Finset.sum_range_succ _ (N + 1)]
      rfl
    · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re,
        Complex.I_im, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_smul, zero_smul, Complex.ofReal_zero,
        Complex.ofReal_one, mul_zero, add_zero, zero_add, mul_one]
      have e : Complex.I * (L Complex.I + realJet (N + 1) f z.re *
          ((Complex.I * (z.im : ℂ)) ^ N / (N.factorial : ℂ) * Complex.I)) =
          Complex.I * L Complex.I - (Complex.I * (z.im : ℂ)) ^ N / (N.factorial : ℂ) * realJet (N + 1) f z.re := by
        linear_combination (realJet (N + 1) f z.re * ((Complex.I * (z.im : ℂ)) ^ N / (N.factorial : ℂ))) * Complex.I_sq
      rw [e]
      linear_combination defect

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- The real backgrounds of a member have bounded jets after its cut.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–57`. -/
theorem reference_jet_le (A : ControlledPacketTests F b R ι) (i : ι) {t : ℝ}
    (cut : (A.test i).workingAnchor - R.backstep < t) (l : Fin m) {a : ℕ} (small : a ≤ R.taylorOrder + 1) :
    ‖realJet a (fun u => ((A.test i).path.referenceBackground u l : ℂ)) t‖ ≤ A.commonBound := by
  let G := (A.test i).geometry
  let j := (A.test i).path.smallestNode
  have started : (G.room true j).start < t := by rw [G.common_start, (A.test i).geometry_backstep]; exact cut
  have hit : atHeight true t ((G.room true j).good t) ∈ (G.room true j).domain := by
    have order := (G.room true j).ordered t started
    have side := (G.room true j).side_positive t started
    have collar := (G.room true j).collar_positive t started
    change (G.room true j).start < (atHeight true t _).re ∧ _ < signedHeight true (atHeight true t _) ∧ _ < _
    have re : (atHeight true t ((G.room true j).good t)).re = t := by simp [atHeight]
    have height : signedHeight true (atHeight true t ((G.room true j).good t)) = (G.room true j).good t := by
      simp [atHeight, signedHeight, lateralSign]
    rw [re, height]
    exact ⟨started, by linarith [order.1], by linarith [order.2.1, order.2.2]⟩
  have inside := A.background_domain i true j l ⟨hit, by simpa [atHeight] using cut.le⟩
  have h := ((A.backgroundControl i true j l).real_jet_bound a small t ⟨lateralSign true * (G.room true j).good t, by
    simpa only [atHeight, Complex.ofReal_mul] using inside⟩).trans (A.background_bound i true j l)
  rwa [show (A.backgroundControl i true j l).reference = fun u => ((A.test i).path.referenceBackground u l : ℂ) from
    funext (A.background_reference i true j l)] at h

/-- The free path of a member on the whole plane. Source: `02-flags.tex:289–336,389–392`. -/
def wholePath (A : ControlledPacketTests F b R ι) (i : ι) : FreePath F :=
  FreePath.entireContinuation (A.test i).path (A.free_rules i)

/-- The determination of a member over the whole plane by the Taylor polynomials of its real background.
Source: `02-flags.tex:338–364`; `04-calculus.tex:46–57`. -/
def taylorDetermination (A : ControlledPacketTests F b R ι) (i : ι) :
    BandDetermination (wholePath A i) :=
  BandDetermination.ofReferenceTaylor (wholePath A i) R.taylorOrder isOpen_univ (fun _ _ => mem_univ _)

theorem taylorDetermination_background (A : ControlledPacketTests F b R ι) (i : ι) (z : ℂ) (l : Fin m) :
    (taylorDetermination A i).background z l =
      realTaylor R.taylorOrder (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re z.im := rfl

private theorem reference_smooth (P : FreePath F) (l : Fin m) :
    ContDiff ℝ ∞ (fun t => (P.referenceBackground t l : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp P.referenceBackground_smooth l)

/-- The Taylor determination of a member is regular at every real column after the cut.
Source: `02-flags.tex:338–364`; `04-calculus.tex:46–57,141–173`. -/
theorem taylorDetermination_trial (A : ControlledPacketTests F b R ι) (taylor : 1 ≤ R.taylorOrder)
    (i : ι) {t : ℝ} (cut : (A.test i).workingAnchor - R.backstep < t) :
    TrialBackground (wholePath A i) (taylorDetermination A i) t ((R.taylorOrder + 1) * A.commonBound) 1 := by
  have bound (l : Fin m) (h : ℕ) (small : h ≤ R.taylorOrder) :
      ‖realJet h (fun u => ((A.test i).path.referenceBackground u l : ℂ)) t‖ ≤ A.commonBound :=
    reference_jet_le A i cut l (small.trans (Nat.le_succ _))
  have vertical (l : Fin m) : (fun w : ℝ => (taylorDetermination A i).background ((t : ℂ) + Complex.I * (w : ℂ)) l) =
      realTaylor R.taylorOrder (fun u => ((A.test i).path.referenceBackground u l : ℂ)) t := by
    funext w
    rw [taylorDetermination_background A]
    simp
  refine ⟨fun _ _ => mem_univ _, fun l w hw r _ _ => ?_, fun l => ?_, fun l => ?_⟩
  · rw [vertical l]
    have h := norm_realJet_realTaylor_le R.taylorOrder (fun u => ((A.test i).path.referenceBackground u l : ℂ)) t r
      (abs_le.mpr ⟨hw.1.le, hw.2.le⟩) (fun h small => bound l h small)
    rwa [realJet, ← iteratedDeriv_eq_iterate] at h
  · rw [taylorDetermination_background A]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact realTaylor_zero _ _ _
  · rw [vertical l]
    have h := deriv_realTaylor_zero R.taylorOrder taylor (fun u => ((A.test i).path.referenceBackground u l : ℂ)) t
    simp only [realJet, Function.iterate_one] at h
    rw [h]
    congr 1
    have d : HasDerivAt (fun u => (wholePath A i).referenceBackground u l)
        (deriv (fun u => (wholePath A i).referenceBackground u l) t) t :=
      (((contDiff_pi.mp (wholePath A i).referenceBackground_smooth l).differentiable (by simp)) t).hasDerivAt
    exact d.ofReal_comp.deriv

/-- The defect of the Taylor determination vanishes on the real ray.
Source: `02-flags.tex:338–364`; `04-calculus.tex:46–57,110–127`. -/
theorem taylorDetermination_defect (A : ControlledPacketTests F b R ι) (taylor : 1 ≤ R.taylorOrder)
    (i : ι) (l : Fin m) : ∃ c : ℝ, ∀ z : ℂ, (A.test i).workingAnchor - R.backstep < z.re → |z.im| < 1 →
      ‖fderiv ℝ (fun w => (taylorDetermination A i).background w l) z 1 +
        Complex.I * fderiv ℝ (fun w => (taylorDetermination A i).background w l) z Complex.I‖ ≤ c * |z.im| := by
  refine ⟨A.commonBound, fun z cut thin => ?_⟩
  obtain ⟨L, der, defect⟩ := realTaylor_defect (reference_smooth (A.test i).path l) z R.taylorOrder
  have same : fderiv ℝ (fun w => (taylorDetermination A i).background w l) z = L := der.fderiv
  rw [same, defect, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast]
  have jet := reference_jet_le A i cut l (le_refl (R.taylorOrder + 1))
  have fact : (1 : ℝ) ≤ R.taylorOrder.factorial := by exact_mod_cast Nat.factorial_pos _
  have power : |z.im| ^ R.taylorOrder ≤ |z.im| := by
    calc |z.im| ^ R.taylorOrder ≤ |z.im| ^ 1 := pow_le_pow_of_le_one (abs_nonneg _) thin.le taylor
      _ = _ := pow_one _
  calc _ ≤ |z.im| ^ R.taylorOrder * A.commonBound :=
        mul_le_mul (div_le_self (by positivity) fact) jet (norm_nonneg _) (by positivity)
    _ ≤ |z.im| * A.commonBound := mul_le_mul_of_nonneg_right power A.commonBound_positive.le
    _ = _ := mul_comm _ _

/-- The own real data of a member at a column after its cut. -/
theorem wholePath_runsAt (A : ControlledPacketTests F b R ι) {M : ℝ} (large : A.commonBound ≤ M) (i : ι) {t : ℝ}
    (cut : (A.test i).workingAnchor - R.backstep < t) : RunsAt (A.test i).path M (wholePath A i) t := by
  refine ⟨rfl, rfl, rfl, fun _ => rfl, fun l => ⟨?_, ?_⟩⟩
  · have h := (reference_jet_le A i cut l (Nat.zero_le _)).trans large
    simp only [realJet, Function.iterate_zero, id_eq, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  · have h := (reference_jet_le A i cut l (show 1 ≤ R.taylorOrder + 1 by omega)).trans large
    rw [congrFun (Hilbert16.ImplicitRoots.realJet_ofReal 1 _) t, Complex.norm_real, Real.norm_eq_abs, iteratedDeriv_one] at h
    exact h

/-- One common threshold gives the path estimates of every member with the Taylor extension of its own real
background, from any later start on and in every jet order of the member.
Source: `02-flags.tex:338–364,366–407,495–552,793–835`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_ownPathEstimates (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (order : 2 ≤ R.jetOrder) (taylor : 1 ≤ R.taylorOrder)
    (tuned : ∀ a, TunedFreeRules (A.test a).path) (N : ℕ) (orders : max N 2 ≤ R.jetOrder + R.taylorOrder) :
    ∃ (H : RateThreshold m) (clock constant : ℝ) (power : ℕ) (error : VanishingModulus)
      (exceptional : ℕ → VanishingModulus), CommonFar A H ∧ 0 < constant ∧
      ∀ a (start : ℝ), (A.test a).workingAnchor - R.backstep ≤ start → clock ≤ start →
        (∀ u, start < u → H.Ready (A.test a).path u) →
        ∃ L : PathEstimates (wholePath A a) (fun _ _ => taylorDetermination A a) N 4 start,
          L.constant = constant ∧ L.polylogPower = power ∧ L.error = error ∧
            L.exceptional_error = exceptional := by
  have M0 := A.commonBound_positive
  obtain ⟨K, p, K1, KA, pA, columns⟩ := controlledFamily_runsAt_column anchors A order M0
  have K0 : 0 ≤ K := zero_le_one.trans K1
  obtain ⟨Kx, Ex, Kx2, marks⟩ := nativeExceptionalEstimates F K0 (le_max_left 0 A.anchorFloor) p
  have Kx0 : 0 < Kx := zero_lt_two.trans_le Kx2
  let M' := ((R.taylorOrder : ℝ) + 1) * A.commonBound
  have M'0 : 0 ≤ M' := by positivity
  obtain ⟨floor, clock, L, power, error, floor2, Lpos, assemble⟩ :=
    trialPathEstimates_of_jets F K1 M'0 K0 one_pos p p N
  obtain ⟨H, common, column⟩ := columns floor
  let Kd := max (2 * Kx) K
  have Kd0 : 0 < Kd := by have := le_max_left (2 * Kx) K; dsimp only [Kd]; linarith
  refine ⟨H, clock, max L Kd, power, error, Ex, common, Lpos.trans_le (le_max_left _ _), ?_⟩
  intro a start cut late ready
  let old := A.test a
  let Q := wholePath A a
  have cutAt (u : ℝ) (hu : start < u) : old.workingAnchor - R.backstep < u := cut.trans_lt hu
  have pastOld (u : ℝ) (hu : start < u) : old.path.start < u := (old.path_backstep.trans cut).trans_lt hu
  have col (u : ℝ) (hu : start < u) : TrialColumn Q u floor K p :=
    column a u (cutAt u hu) (ready u hu) Q (wholePath_runsAt A le_rfl a (cutAt u hu))
  have room (u : ℝ) (hu : start < u) : (old.geometry.room true old.path.smallestNode).start < u := by
    rw [old.geometry.common_start, old.geometry_backstep]
    exact cutAt u hu
  -- the costs of the marks of the free nodes, and of the arbitrary marks of the dependent ones
  let Q₀ := FreePath.freeMarked Q
  obtain ⟨seq, q, B, tuning, rules, small⟩ := FreePath.freeMarked_tuned (P := Q) (tuned a)
  have dependent (i : Fin m) (hi : i ∉ range F.freeNode) : Q₀.uncappedAnchor i = none := by
    change freeMarks Q i = none
    unfold freeMarks
    rw [if_neg hi]
  have source (u : ℝ) (hu : start < u) (i j : Fin m) (step : j.val = i.val + 1) : PreparedExceptionalRateSource Q₀ i j u := by
    have over : RunsAt old.path A.commonBound Q₀ u := by
      refine ⟨rfl, rfl, rfl, fun l => ?_, (wholePath_runsAt A le_rfl a (cutAt u hu)).value⟩
      change freeMarks Q (F.freeNode l) = _
      simp only [freeMarks, mem_range_self, if_true]
      rfl
    exact (column a u (cutAt u hu) (ready u hu) Q₀ over).source i j step
  have entering (u : ℝ) (hu : start < u) := by
    have c := col u hu
    have one : (1 : ℝ) ≤ floor := by linarith only [floor2]
    refine marks Q₀ seq q B tuning rules small dependent ?_ u (pastOld u hu)
      (fun i => ⟨one.trans (c.column.value i), one.trans (c.speed i)⟩) (fun i j o => ⟨?_, c.column.order i j o⟩)
      c.rate_upper (source u hu)
    · exact (neg_le_neg (le_max_right _ _)).trans (A.anchor_floor a)
    · rcases o.lt_or_eq with strict | equal
      · have g := c.column.gap i j strict
        change Q.referenceLog j u ≤ Q.referenceLog i u
        linarith only [g, floor2]
      · rw [equal]
  have enterLe (j : Fin m) (h : 0 < j.val) : Q₀.enteringExceptional j ≤ 2 * Q.enteringExceptional j := by
    unfold FreePath.enteringExceptional
    rw [dif_pos h, dif_pos h]
    have positive : 1 / 2 ≤ Q.exceptional ⟨j.val - 1, by omega⟩ := by
      unfold FreePath.exceptional
      split
      · norm_num
      · rename_i x mark
        have x0 := Q.uncapped_positive _ _ mark
        have h1 : Real.log 2 ≤ Real.log (2 + x) := Real.log_le_log (by norm_num) (by linarith)
        have h2 := Real.log_two_gt_d9
        linarith
    by_cases free : (⟨j.val - 1, by omega⟩ : Fin m) ∈ range F.freeNode
    · have same : Q₀.exceptional ⟨j.val - 1, by omega⟩ = Q.exceptional ⟨j.val - 1, by omega⟩ := by
        unfold FreePath.exceptional
        rw [show Q₀.uncappedAnchor ⟨j.val - 1, by omega⟩ = Q.uncappedAnchor ⟨j.val - 1, by omega⟩ from if_pos free]
      rw [same]
      linarith
    · have same : Q₀.exceptional ⟨j.val - 1, by omega⟩ = 1 := by
        unfold FreePath.exceptional
        rw [dependent _ free]
      rw [same]
      linarith
  have enterNonneg (j : Fin m) : 0 ≤ Q.enteringExceptional j := by
    unfold FreePath.enteringExceptional
    split
    · unfold FreePath.exceptional
      split
      · norm_num
      · rename_i x mark
        exact Real.log_nonneg (by linarith only [Q.uncapped_positive _ _ mark])
    · exact le_rfl
  obtain ⟨E, c1, c2, c3, c4⟩ := assemble Q (taylorDetermination A a) start Kd Ex (old.path_backstep.trans cut) late
    (tuned a).follows rfl old.geometry.reference_diverges old.geometry.rate_diverges old.geometry.gap_diverges
    col
    (fun u hu => ⟨fun l r hr hrN => by
        have h := old.geometry.reference_jet_bounds true old.path.smallestNode l r u hr
          (hrN.trans (orders.trans old.geometry_order)) (room u hu)
        rw [congrFun (Hilbert16.ImplicitRoots.realJet_ofReal r _) u, Complex.norm_real, Real.norm_eq_abs] at h
        exact h.trans (polylog_enlarge (old.geometry.reference_positive true old.path.smallestNode l u (room u hu)).le
          old.geometry.constant_positive.le ((A.geometry_bound a).trans KA) ((A.polylog_bound a).trans pA)),
      fun l l' o r hr hrN => by
        have h := old.geometry.gap_jet_bounds true old.path.smallestNode l l' r u o hr
          (hrN.trans (orders.trans old.geometry_order)) (room u hu)
        rw [congrFun (Hilbert16.ImplicitRoots.realJet_ofReal r _) u, Complex.norm_real, Real.norm_eq_abs] at h
        have c : floor ≤ old.path.referenceLog l u - old.path.referenceLog l' u := (col u hu).column.gap l l' o
        exact h.trans (polylog_enlarge (by linarith only [c, floor2]) old.geometry.constant_positive.le
          ((A.geometry_bound a).trans KA) ((A.polylog_bound a).trans pA))⟩)
    (fun u hu => taylorDetermination_trial A taylor a (cutAt u hu))
    (fun l => by
      obtain ⟨c, defect⟩ := taylorDetermination_defect A taylor a l
      exact ⟨c, fun z hz thin => defect z (cutAt z.re hz) thin⟩)
    (fun j h loss u hu => by
      refine ((entering u hu j h).1 loss).trans (add_le_add ?_ le_rfl)
      calc Kx * Q₀.enteringExceptional j ≤ Kx * (2 * Q.enteringExceptional j) :=
            mul_le_mul_of_nonneg_left (enterLe j h) Kx0.le
        _ = 2 * Kx * Q.enteringExceptional j := by ring
        _ ≤ Kd * Q.enteringExceptional j := mul_le_mul_of_nonneg_right (le_max_left _ _) (enterNonneg j))
    (fun _ j h u hu large => by
      have constant : old.geometry.constant ≤ Kd := ((A.geometry_bound a).trans KA).trans (le_max_right _ _)
      have g := old.geometry.exceptional_large_speed true j h u
        (by rw [old.geometry.common_start, old.geometry_backstep]; exact cutAt u hu) (constant.trans_lt large)
      exact (div_le_div_of_nonneg_left (by positivity) old.geometry.constant_positive constant).trans g) Kd0
  exact ⟨E, c1, c2, c3, c4⟩

#print axioms controlledFamily_ownPathEstimates
#print axioms realTaylor_defect
#print axioms taylorDetermination_trial
#print axioms taylorDetermination_defect

end Hilbert16.CleanRoom
