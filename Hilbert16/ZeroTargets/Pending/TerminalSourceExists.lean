import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Domains
import Hilbert16.PackageProofs.TerminalIsolation.PreparedData
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.Retest.FormalArray
import Hilbert16.RootTargets.RootThreshold
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.ComplexCorrectionPackage
import Hilbert16.Separation.CoupledGrowthPropagation
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrierAngle
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.InnerMaximum
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.CoupledRealValue
import Hilbert16.Separation.Pending.InnerBarrierMaximum
import Hilbert16.Separation.Pending.InnerGoodImBound
import Hilbert16.Separation.Pending.InnerGoodSlab
import Hilbert16.Separation.Pending.OuterCoupledGrowth
import Hilbert16.Separation.Pending.ReferenceBackstep
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.Separation.TerminalBarrier
import Hilbert16.ZeroTargets.AnalyticDepth
import Hilbert16.ZeroTargets.TerminalIsolation
/-!
Zero subtrees: the terminal source data of a prefix whose request already has the
terminal room, the terminal collar uses and the terminal transition.
Source: 03-separation.tex:435–500,1065–1147,1226–1238.
-/

noncomputable section

namespace Hilbert16.ZeroTargets

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}


theorem terminalNormalizer_analytic {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (lf : Fin k) (a : ℝ) :
    AnalyticOnNhd ℂ
      (fun z => Complex.exp ((a : ℂ) * Complex.exp (P.freeLog z lf))) P.domain := by
  intro z hz
  exact analyticAt_cexp.comp (analyticAt_const.mul
    (analyticAt_cexp.comp (analyticAt_pi_iff.mp (P.freeLog_analytic z hz) lf)))

def terminalCollarLowerBound {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m) (u : ℝ) : ℝ :=
  geometry.epsilon p /
    (geometry.constant * (max (1 / geometry.constant) (P.rate p u)) ^ 2)

private theorem continuous_terminalCollarLowerBound {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m) :
    Continuous (terminalCollarLowerBound geometry p) := by
  unfold terminalCollarLowerBound
  have hrate : Continuous (P.rate p) := (P.referenceLog_smooth p).continuous_deriv (by simp)
  have hmax : Continuous (fun u => max (1 / geometry.constant) (P.rate p u)) :=
    continuous_const.max hrate
  refine continuous_const.div (continuous_const.mul (hmax.pow 2)) ?_
  intro u
  have hconstant : 0 < geometry.constant := geometry.constant_positive
  have hinv : 0 < 1 / geometry.constant := one_div_pos.mpr hconstant
  have hmax_pos : 0 < max (1 / geometry.constant) (P.rate p u) :=
    lt_of_lt_of_le hinv (le_max_left _ _)
  exact ne_of_gt (mul_pos hconstant (sq_pos_of_pos hmax_pos))

theorem terminalCollarLowerBound_eq {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u : ℝ} (hu : (geometry.room sign p).start < u) :
    terminalCollarLowerBound geometry p u =
      geometry.epsilon p / (geometry.constant * (P.rate p u) ^ 2) := by
  unfold terminalCollarLowerBound
  have href := geometry.reference_positive sign p p u hu
  have hrate := geometry.real_rate_bounds sign p p u hu
  have hinv : 1 / geometry.constant ≤ P.rate p u := by
    calc
      1 / geometry.constant ≤ P.referenceLog p u / geometry.constant :=
        div_le_div_of_nonneg_right (le_of_lt href) (le_of_lt geometry.constant_positive)
      _ ≤ P.rate p u := hrate.1
  rw [max_eq_right hinv]

theorem terminalCollarLowerBound_pos {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m) (u : ℝ) :
    0 < terminalCollarLowerBound geometry p u := by
  unfold terminalCollarLowerBound
  have hc : 0 < geometry.constant := geometry.constant_positive
  have hinv : 0 < 1 / geometry.constant := one_div_pos.mpr hc
  have hmax : 0 < max (1 / geometry.constant) (P.rate p u) :=
    lt_of_lt_of_le hinv (le_max_left _ _)
  exact div_pos (geometry.epsilon_positive p) (mul_pos hc (sq_pos_of_pos hmax))

theorem terminalCollarLowerBound_le {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u : ℝ} (hu : (geometry.room sign p).start < u) :
    terminalCollarLowerBound geometry p u ≤ (geometry.room sign p).collarWidth u := by
  rw [terminalCollarLowerBound_eq geometry sign p hu]
  exact geometry.collar_width_lower sign p u hu

def terminalNarrowRoom {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) : BandRoom sign :=
  if hjp : j = p then
    { geometry.room sign j with
      collarWidth := terminalCollarLowerBound geometry j
      collar_positive := fun u _ => terminalCollarLowerBound_pos geometry j u
      collar_small := fun u hu => by
        obtain ⟨hgood, hsmall⟩ := (geometry.room sign j).collar_small u hu
        exact ⟨hgood, (terminalCollarLowerBound_le geometry sign j hu).trans_lt hsmall⟩
      ordered := fun u hu => by
        obtain ⟨h1, h2, h3⟩ := (geometry.room sign j).ordered u hu
        have hle := terminalCollarLowerBound_le geometry sign j hu
        exact ⟨by linarith, by linarith, h3⟩ }
  else geometry.room sign j

theorem terminalNarrowRoom_domain {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).domain = (geometry.room sign j).domain := by
  ext z
  unfold terminalNarrowRoom
  split_ifs <;> rfl

theorem terminalNarrowRoom_start {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).start = (geometry.room sign j).start := by
  unfold terminalNarrowRoom
  split_ifs <;> rfl

theorem terminalNarrowRoom_lower {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).lower = (geometry.room sign j).lower := by
  unfold terminalNarrowRoom
  split_ifs <;> rfl

theorem terminalNarrowRoom_good {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).good = (geometry.room sign j).good := by
  unfold terminalNarrowRoom
  split_ifs <;> rfl

theorem terminalNarrowRoom_side {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).side = (geometry.room sign j).side := by
  unfold terminalNarrowRoom
  split_ifs <;> rfl

private theorem terminalNarrowRoom_upper {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).upper = (geometry.room sign j).upper := by
  unfold terminalNarrowRoom
  split_ifs <;> rfl

theorem terminalNarrowRoom_sideWidth {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).sideWidth = (geometry.room sign j).sideWidth := by
  unfold terminalNarrowRoom
  split_ifs <;> rfl

theorem terminalNarrowRoom_collarWidth_le {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : (geometry.room sign j).start < u) :
    (terminalNarrowRoom geometry p sign j).collarWidth u ≤
      (geometry.room sign j).collarWidth u := by
  unfold terminalNarrowRoom
  split_ifs with hjp
  · change terminalCollarLowerBound geometry j u ≤ (geometry.room sign j).collarWidth u
    exact terminalCollarLowerBound_le geometry sign j hu
  · exact le_rfl

theorem terminalNarrowRoom_collar_subset {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).collar ⊆ (geometry.room sign j).collar := by
  intro z hz
  refine ⟨(terminalNarrowRoom_domain geometry p sign j).subset hz.1, ?_⟩
  have hu : (geometry.room sign j).start < z.re := by
    simpa only [terminalNarrowRoom_start] using hz.1.1
  have hle := terminalNarrowRoom_collarWidth_le geometry p sign j hu
  simpa only [terminalNarrowRoom_good] using hz.2.trans_le hle

theorem terminalNarrowRoom_fringe_subset {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).fringe ⊆ (geometry.room sign j).fringe := by
  intro z hz
  refine ⟨(terminalNarrowRoom_domain geometry p sign j).subset hz.1, ?_⟩
  have hu : (geometry.room sign j).start < z.re := by
    simpa only [terminalNarrowRoom_start] using hz.1.1
  have hle := terminalNarrowRoom_collarWidth_le geometry p sign j hu
  have hgood : (geometry.room sign j).good z.re -
      (terminalNarrowRoom geometry p sign j).collarWidth z.re < signedHeight sign z := by
    simpa only [terminalNarrowRoom_good] using hz.2.1
  refine ⟨?_, ?_⟩
  · linarith
  · simpa only [terminalNarrowRoom_side] using hz.2.2

theorem goodContour_mem_room {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u : ℝ} (hu : (geometry.room sign p).start < u) :
    atHeight sign u ((geometry.room sign p).good u) ∈ (geometry.room sign p).domain ∧
      signedHeight sign (atHeight sign u ((geometry.room sign p).good u)) =
        (geometry.room sign p).good u ∧
      (geometry.room sign p).good u < (geometry.room sign p).side u := by
  let B := geometry.room sign p
  obtain ⟨hlo, hside, hupper⟩ := B.ordered u hu
  have hcw : 0 < B.collarWidth u := B.collar_positive u hu
  have hsw : 0 < B.sideWidth u := B.side_positive u hu
  have hgoodSide : B.good u < B.side u := by linarith
  have hsideUpper : B.side u < B.upper u := by linarith
  have hgoodLower : B.lower u < B.good u := by linarith
  have hre : (atHeight sign u (B.good u)).re = u := by simp [atHeight]
  have him : signedHeight sign (atHeight sign u (B.good u)) = B.good u := by
    cases sign <;> simp [signedHeight, atHeight, lateralSign]
  refine ⟨?_, him, hgoodSide⟩
  unfold BandRoom.domain
  simp only [Set.mem_setOf_eq]
  rw [hre, him]
  exact ⟨hu, hgoodLower, lt_trans hgoodSide hsideUpper⟩

theorem goodContour_mem_terminalInterior {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u : ℝ} (hu : (geometry.room sign p).start < u) :
    atHeight sign u ((geometry.room sign p).good u) ∈ coupledInterior geometry sign p p := by
  obtain ⟨hroom, hheight, _⟩ := goodContour_mem_room geometry sign p hu
  refine ⟨hroom, ?_, ?_⟩
  · intro hp
    let prev : Fin m := ⟨p.val - 1, by omega⟩
    have hprevval : prev.val = p.val - 1 := rfl
    have hnextval : prev.val + 1 = p.val := by omega
    have hnext : prev.val + 1 < m := by rw [hnextval]; exact p.isLt
    have hsucc : (⟨prev.val + 1, hnext⟩ : Fin m) = p := by
      apply Fin.ext
      exact hnextval
    have huCommon : geometry.commonStart < u := by
      rw [← geometry.common_start sign p]
      exact hu
    have hstartPrev : (geometry.room sign prev).start < u := by
      rw [geometry.common_start]
      exact huCommon
    have hstartP : (geometry.room sign p).start < u := by
      rw [geometry.common_start]
      exact huCommon
    have hprevOrdered := (geometry.room sign prev).ordered u hstartPrev
    have hprevSideWidth := (geometry.room sign prev).side_positive u hstartPrev
    have hprevGoodSide : (geometry.room sign prev).good u +
        (geometry.room sign prev).collarWidth u < (geometry.room sign prev).side u := by
      linarith [hprevOrdered.2.1, hprevSideWidth]
    have hcont := geometry.contours_nested sign prev hnext u huCommon
    rw [hsucc] at hcont
    have hcwP := (geometry.room sign p).collar_positive u hstartP
    have hprevTop : (geometry.room sign prev).good u +
        (geometry.room sign prev).collarWidth u < (geometry.room sign p).good u := by
      linarith
    rw [hheight]
    simpa [atHeight, prev] using hprevTop
  · intro hp
    exact (lt_irrefl p hp).elim

theorem terminalRoom_collar_subset_fringe {sign : Bool} (B : BandRoom sign) :
    B.collar ⊆ B.fringe := by
  intro z hz
  refine ⟨hz.1, ?_, ?_⟩
  · have hleft : -(B.collarWidth z.re) < signedHeight sign z - B.good z.re :=
      (abs_lt.mp hz.2).1
    linarith
  · have hstart : B.start < z.re := hz.1.1
    have hright : signedHeight sign z - B.good z.re < B.collarWidth z.re :=
      (abs_lt.mp hz.2).2
    have hside : B.good z.re + B.collarWidth z.re < B.side z.re := by
      have hord := B.ordered z.re hstart
      have hwidth : 0 < B.sideWidth z.re := B.side_positive z.re hstart
      linarith
    linarith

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

theorem terminalScaledRemainderConst (budget exponent margin join K : ℝ)
    (Z tail : ℂ) (hbudget : exponent ≤ budget)
    (hRe : margin * join ≤ Z.re) (hK : 0 ≤ K)
    (htail : ‖tail‖ ≤ K * Real.exp (-budget * Z.re)) :
    ‖Complex.exp ((exponent : ℂ) * Z) * tail‖ ≤
      K * Real.exp (-(budget - exponent) * margin * join) := by
  have hcoef : exponent - budget ≤ 0 := by linarith
  have hRe' : (exponent - budget) * Z.re ≤ (exponent - budget) * (margin * join) :=
    mul_le_mul_of_nonpos_left hRe hcoef
  have hprod : Real.exp (exponent * Z.re) * (K * Real.exp (-budget * Z.re)) =
      K * Real.exp ((exponent - budget) * Z.re) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 1
    ring
  calc
    ‖Complex.exp ((exponent : ℂ) * Z) * tail‖ ≤
        ‖Complex.exp ((exponent : ℂ) * Z)‖ * ‖tail‖ := norm_mul_le _ _
    _ ≤ Real.exp (exponent * Z.re) * (K * Real.exp (-budget * Z.re)) := by
      rw [Complex.norm_exp, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
    _ = K * Real.exp ((exponent - budget) * Z.re) := hprod
    _ ≤ K * Real.exp ((exponent - budget) * (margin * join)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hRe') hK
    _ = K * Real.exp (-(budget - exponent) * margin * join) := by
      congr 1
      ring

private theorem terminalPacketSource_mulFactor {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H : RateThreshold m} (s : PacketSource E sign j H) (f : ℂ → ℂ)
    (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re → s.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * s.precision * s.cost z + c) :
    ∃ s' : PacketSource E sign j H, s'.mechanism = s.mechanism ∧
      s'.value = (fun z => f z * s.value z) ∧ s'.cost = s.cost ∧
      s'.costLower = s.costLower ∧ s'.precision = lam * s.precision ∧
      s'.prefactor = s.prefactor * Real.exp c := by
  refine ⟨{
    mechanism := s.mechanism
    value := fun z => f z * s.value z
    support := ?_
    cost := s.cost
    costLower := s.costLower
    costLower_positive := s.costLower_positive
    cost_comparison := ?_
    cost_positive := ?_
    prefactor := s.prefactor * Real.exp c
    prefactor_positive := mul_pos s.prefactor_positive (Real.exp_pos c)
    precision := lam * s.precision
    precision_positive := mul_pos hlam s.precision_positive
    estimate := ?_ }, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z hz
    apply s.support
    change f z * s.value z ≠ 0 at hz
    intro hzero
    exact hz (by simp [hzero])
  · intro z hz hready hnz
    apply s.cost_comparison z hz hready
    intro hzero
    exact hnz (by simp [hzero])
  · intro z hz hready hnz
    apply s.cost_positive z hz hready
    intro hzero
    exact hnz (by simp [hzero])
  · intro z hz hready
    by_cases hs : s.value z = 0
    · have hnonneg : 0 ≤ s.prefactor * Real.exp c *
          Real.exp (-(lam * s.precision) * s.cost z) :=
        mul_nonneg (mul_nonneg s.prefactor_positive.le (Real.exp_pos c).le)
          (Real.exp_pos _).le
      simpa [hs] using hnonneg
    · have hnorm : ‖f z‖ ≤ Real.exp (logPlusNorm (f z)) := by
        unfold logPlusNorm
        have hpos : 0 < max 1 ‖f z‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        calc
          ‖f z‖ ≤ max 1 ‖f z‖ := le_max_right _ _
          _ = Real.exp (Real.log (max 1 ‖f z‖)) := (Real.exp_log hpos).symm
      have hlog := hf z hz hready hs
      have hold := s.estimate z hz hready
      let A := (1 - lam) * s.precision * s.cost z
      have hAB : Real.exp A * Real.exp (-s.precision * s.cost z) =
          Real.exp (-(lam * s.precision) * s.cost z) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [A]
        ring
      calc
        ‖f z * s.value z‖ ≤ ‖f z‖ * ‖s.value z‖ := norm_mul_le _ _
        _ ≤ Real.exp (logPlusNorm (f z)) *
              (s.prefactor * Real.exp (-s.precision * s.cost z)) :=
          mul_le_mul hnorm hold (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ Real.exp (A + c) *
              (s.prefactor * Real.exp (-s.precision * s.cost z)) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlog)
            (mul_nonneg s.prefactor_positive.le (Real.exp_pos _).le)
        _ = s.prefactor * Real.exp c *
              Real.exp (-(lam * s.precision) * s.cost z) := by
          rw [Real.exp_add]
          calc
            Real.exp A * Real.exp c *
                (s.prefactor * Real.exp (-s.precision * s.cost z)) =
              s.prefactor * Real.exp c *
                (Real.exp A * Real.exp (-s.precision * s.cost z)) := by ring
            _ = s.prefactor * Real.exp c *
                Real.exp (-(lam * s.precision) * s.cost z) := by rw [hAB]

private theorem terminalPacketSource_retainPrecision {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) (f : ℂ → ℂ) (precision : ℝ)
    (hprecision : 0 < precision) (hbelow : precision ≤ s.precision)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re → s.value z ≠ 0 →
      logPlusNorm (f z) ≤ (s.precision - precision) * s.cost z) :
    ∃ s' : PacketSource E sign j H, s'.mechanism = s.mechanism ∧
      s'.value = (fun z => f z * s.value z) ∧ s'.cost = s.cost ∧
      s'.costLower = s.costLower ∧ s'.precision = precision ∧ s'.prefactor = s.prefactor := by
  let lam := precision / s.precision
  have hlam : 0 < lam := div_pos hprecision s.precision_positive
  have hlam1 : lam ≤ 1 := (div_le_one s.precision_positive).2 hbelow
  have hlamEq : lam * s.precision = precision := by
    dsimp [lam]
    field_simp [s.precision_positive.ne']
  have hcoeff : (1 - lam) * s.precision = s.precision - precision := by
    rw [← hlamEq]
    ring
  have hgap : ∀ z, (1 - lam) * s.precision * s.cost z =
      (s.precision - precision) * s.cost z := by
    intro z
    rw [hcoeff]
  obtain ⟨s', hmech, hvalue, hcost, hcostLower, hprec, hprefactor⟩ :=
    terminalPacketSource_mulFactor s f lam hlam hlam1 0
      (by
        intro z hz hready hnz
        rw [hgap]
        simpa using hf z hz hready hnz)
  refine ⟨s', hmech, hvalue, hcost, hcostLower, ?_, ?_⟩
  · calc
      s'.precision = lam * s.precision := hprec
      _ = precision := hlamEq
  · simpa using hprefactor

theorem terminalPacketSource_retainPrecision_addConstant
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) (f : ℂ → ℂ) (precision c : ℝ)
    (hprecision : 0 < precision) (hbelow : precision ≤ s.precision)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, H.Ready T.path z.re →
      s.value z ≠ 0 →
        logPlusNorm (f z) ≤ (s.precision - precision) * s.cost z + c) :
    ∃ s' : PacketSource E sign j H,
      s'.mechanism = s.mechanism ∧
        s'.value = (fun z => f z * s.value z) ∧ s'.cost = s.cost ∧
          s'.costLower = s.costLower ∧ s'.precision = precision ∧
            s'.prefactor = s.prefactor * Real.exp c := by
  let lam := precision / s.precision
  have hlam : 0 < lam := div_pos hprecision s.precision_positive
  have hlam1 : lam ≤ 1 := (div_le_one s.precision_positive).2 hbelow
  have hlamEq : lam * s.precision = precision := by
    dsimp [lam]
    field_simp [s.precision_positive.ne']
  have hcoeff : (1 - lam) * s.precision = s.precision - precision := by
    rw [← hlamEq]
    ring
  obtain ⟨s', hmech, hvalue, hcost, hcostLower, hprec, hprefactor⟩ :=
    terminalPacketSource_mulFactor s f lam hlam hlam1 c (by
      intro z hz hready hnz
      rw [hcoeff]
      exact hf z hz hready hnz)
  refine ⟨s', hmech, hvalue, hcost, hcostLower, ?_, hprefactor⟩
  calc
    s'.precision = lam * s.precision := hprec
    _ = precision := hlamEq

private def terminalFormulaEvaluation_subset {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {f : PacketFormula C} {D D' : Set ℂ}
    (S : FormulaEvaluation E f D) (hsub : D' ⊆ D) : FormulaEvaluation E f D' where
  atom_domains := fun atom ha => hsub.trans (S.atom_domains atom ha)
  jet := S.jet
  local_formula := fun z hz => S.local_formula z (hsub hz)

def terminalNarrowGeometry {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) : AngularGeometry P :=
  { geometry with
    room := terminalNarrowRoom geometry p
    common_start := fun sign j => by simp [terminalNarrowRoom_start, geometry.common_start]
    domain_inside := fun sign j => by
      simpa only [terminalNarrowRoom_domain] using geometry.domain_inside sign j
    path_domain := fun sign j => by
      simpa only [terminalNarrowRoom_domain] using geometry.path_domain sign j
    reference_positive := fun sign j i u hu => by
      apply geometry.reference_positive sign j i u
      simpa only [terminalNarrowRoom_start] using hu
    real_rate_bounds := fun sign j i u hu => by
      apply geometry.real_rate_bounds sign j i u
      simpa only [terminalNarrowRoom_start] using hu
    real_rate_order := fun sign j i l u hu hil => by
      apply geometry.real_rate_order sign j i l u
      · simpa only [terminalNarrowRoom_start] using hu
      · exact hil
    real_gap_bounds := fun sign j i l u hu hil => by
      apply geometry.real_gap_bounds sign j i l u
      · simpa only [terminalNarrowRoom_start] using hu
      · exact hil
    relative_gap_speed := fun sign j i h u hu => by
      apply geometry.relative_gap_speed sign j i h u
      simpa only [terminalNarrowRoom_start] using hu
    reference_jet_bounds := fun sign j i r u hr horder hu => by
      apply geometry.reference_jet_bounds sign j i r u hr horder
      simpa only [terminalNarrowRoom_start] using hu
    gap_jet_bounds := fun sign j i l r u hil hr horder hu => by
      apply geometry.gap_jet_bounds sign j i l r u hil hr horder
      simpa only [terminalNarrowRoom_start] using hu
    second_rate_small := fun sign j i u hu => by
      apply geometry.second_rate_small sign j i u
      simpa only [terminalNarrowRoom_start] using hu
    angular_width := fun sign j z hz => by
      apply geometry.angular_width sign j z
      simpa only [terminalNarrowRoom_domain] using hz
    angular_real := fun sign j i z hji hz => by
      apply geometry.angular_real sign j i z hji
      simpa only [terminalNarrowRoom_domain] using hz
    angular_imaginary := fun sign j i z hji hz => by
      apply geometry.angular_imaginary sign j i z hji
      simpa only [terminalNarrowRoom_domain] using hz
    angular_gap := fun sign j i l z hji hil hz => by
      apply geometry.angular_gap sign j i l z hji hil
      simpa only [terminalNarrowRoom_domain] using hz
    angular_speed := fun sign j i z hji hz => by
      apply geometry.angular_speed sign j i z hji
      simpa only [terminalNarrowRoom_domain] using hz
    vertical_real_speed := fun sign j i z hji hz => by
      apply geometry.vertical_real_speed sign j i z hji
      simpa only [terminalNarrowRoom_domain] using hz
    horizontal_phase := fun sign j => (geometry.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ h z hz hU => h z (by simpa only [terminalNarrowRoom_domain] using hz) hU
    free_path_jets := fun sign j l r z hji hr hz => by
      apply geometry.free_path_jets sign j l r z hji hr
      simpa only [terminalNarrowRoom_domain] using hz
    collar_width_lower := by
      intro sign j u hu
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      unfold terminalNarrowRoom
      split_ifs with hjp
      · change geometry.epsilon j / (geometry.constant * (P.rate j u) ^ 2) ≤
          terminalCollarLowerBound geometry j u
        rw [terminalCollarLowerBound_eq geometry sign j hu']
      · exact geometry.collar_width_lower sign j u hu'
    collar_width_upper := by
      intro sign j u hu
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      exact (terminalNarrowRoom_collarWidth_le geometry p sign j hu').trans
        (geometry.collar_width_upper sign j u hu')
    collar_width_quarter := by
      intro sign j u hu
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      exact (terminalNarrowRoom_collarWidth_le geometry p sign j hu').trans
        (geometry.collar_width_quarter sign j u hu')
    side_width_lower := fun sign j u hu => by
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      simpa only [terminalNarrowRoom_sideWidth] using geometry.side_width_lower sign j u hu'
    rates_positive := fun sign j u hu => by
      apply geometry.rates_positive sign j u
      simpa only [terminalNarrowRoom_start] using hu
    good_equation := fun sign j u hu => by
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      simpa only [terminalNarrowRoom_good] using geometry.good_equation sign j u hu'
    good_phase := fun sign j u hu => by
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      simpa only [terminalNarrowRoom_good] using geometry.good_phase sign j u hu'
    side_equation := fun sign j u hu => by
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      simpa only [terminalNarrowRoom_side] using geometry.side_equation sign j u hu'
    side_approximation := fun sign j z hz => by
      simpa only [terminalNarrowRoom_domain] using
        geometry.side_approximation sign j z (by simpa only [terminalNarrowRoom_domain] using hz)
    good_cost := fun sign j z hz =>
      geometry.good_cost sign j z (terminalNarrowRoom_collar_subset geometry p sign j hz)
    retained_buffer := fun sign j i z hji hz => by
      apply geometry.retained_buffer sign j i z hji
      simpa only [terminalNarrowRoom_domain] using hz
    side_buffer := by
      intro sign j z hz
      exact geometry.side_buffer sign j z
        (terminalNarrowRoom_fringe_subset geometry p sign j hz)
    later_ratio := by
      intro sign j i l z hji hil hz
      have hne : j ≠ p := by
        intro hjp
        change j.val < i.val at hji
        have hji' : p.val < i.val := by simpa [hjp] using hji
        have hi := i.isLt
        omega
      have hz' : z ∈ (geometry.room sign j).fringe := by
        simpa [terminalNarrowRoom, hne] using hz
      exact geometry.later_ratio sign j i l z hji hil hz'
    later_join_cost := by
      intro sign j i z hji hz
      have hne : j ≠ p := by
        intro hjp
        change j.val < i.val at hji
        have hji' : p.val < i.val := by simpa [hjp] using hji
        have hi := i.isLt
        omega
      have hz' : z ∈ (geometry.room sign j).collar := by
        simpa [terminalNarrowRoom, hne] using hz
      exact geometry.later_join_cost sign j i z hji hz'
    exceptional_speed_bound := fun sign j h z hz => by
      apply geometry.exceptional_speed_bound sign j h z
      simpa only [terminalNarrowRoom_domain] using hz
    exceptional_large_speed := fun sign j h u hu hlarge => by
      have hu' : (geometry.room sign j).start < u := by
        simpa only [terminalNarrowRoom_start] using hu
      exact geometry.exceptional_large_speed sign j h u hu' hlarge
    entering_boundary := by
      intro sign j h u hu
      have hne : (⟨j.val - 1, by omega⟩ : Fin m) ≠ p := by
        intro hprev
        have hpval := congrArg Fin.val hprev
        have hjlt := j.isLt
        have hjpos : 0 < j.val := h
        change j.val - 1 = p.val at hpval
        omega
      let q : Fin m := ⟨j.val - 1, by omega⟩
      have hq : terminalNarrowRoom geometry p sign q = geometry.room sign q := by
        simp [terminalNarrowRoom, q, hne]
      rw [terminalNarrowRoom_lower geometry p sign j]
      rw [hq]
      exact geometry.entering_boundary sign j h u hu
    contours_nested := by
      intro sign j h u hu
      have hnextStart : (geometry.room sign ⟨j.val + 1, h⟩).start < u := by
        rw [geometry.common_start]
        exact hu
      have hle := terminalNarrowRoom_collarWidth_le geometry p sign ⟨j.val + 1, h⟩ hnextStart
      have hnest := geometry.contours_nested sign j h u hu
      simp only [terminalNarrowRoom_side, terminalNarrowRoom_sideWidth,
        terminalNarrowRoom_good]
      linarith
    inward_positive := by
      intro sign j z hz hside
      have hz' : z ∈ (geometry.room sign j).domain := by
        simpa only [terminalNarrowRoom_domain] using hz
      have hside' : signedHeight sign z < (geometry.room sign j).side z.re := by
        simpa only [terminalNarrowRoom_side] using hside
      exact geometry.inward_positive sign j z hz' hside'
    inward_buffer := by
      intro sign j z hz hside
      have hz' : z ∈ (geometry.room sign j).domain := by
        simpa only [terminalNarrowRoom_domain] using hz
      have hside' : signedHeight sign z ≤ (geometry.room sign j).side z.re := by
        simpa only [terminalNarrowRoom_side] using hside
      exact geometry.inward_buffer sign j z hz' hside'
    entering_overlap := by
      intro sign j h
      have hne : (⟨j.val - 1, by omega⟩ : Fin m) ≠ p := by
        intro hprev
        have hpval := congrArg Fin.val hprev
        have hjlt := j.isLt
        have hjpos : 0 < j.val := h
        change j.val - 1 = p.val at hpval
        omega
      intro z hz
      have hz' : z ∈ (geometry.room sign ⟨j.val - 1, by omega⟩).collar :=
        terminalNarrowRoom_collar_subset geometry p sign _ hz
      have hout := geometry.entering_overlap sign j h hz'
      simpa only [terminalNarrowRoom_domain] using hout
    fringe_overlap := by
      intro sign j h z hz
      have hne : j ≠ p := by
        intro hjp
        have hjp' := congrArg Fin.val hjp
        have hj := h
        omega
      have hz' : z ∈ (geometry.room sign j).fringe :=
        terminalNarrowRoom_fringe_subset geometry p sign j hz
      have hout := geometry.fringe_overlap sign j h hz'
      simpa only [terminalNarrowRoom_domain] using hout
    root_ray := by
      intro j hj sign u hu
      have hout := geometry.root_ray j hj sign u (by simpa only [terminalNarrowRoom_start] using hu)
      simpa only [terminalNarrowRoom_domain] using hout
    first_lower := by
      intro j hj sign u hu
      simpa only [terminalNarrowRoom_start, terminalNarrowRoom_lower,
        terminalNarrowRoom_good] using geometry.first_lower j hj sign u hu }

theorem terminalNarrow_coupledDomain_eq {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) (sign : Bool) :
    coupledDomain (terminalNarrowGeometry geometry p last) sign p =
      coupledDomain geometry sign p := by
  ext z
  constructor
  · rintro ⟨j, hjp, hz, hheight⟩
    refine ⟨j, hjp, ?_, ?_⟩
    · simpa only [terminalNarrowGeometry, terminalNarrowRoom_domain] using hz
    · by_cases hj : j < p
      · simpa [terminalNarrowGeometry, terminalNarrowRoom, hj, ne_of_lt hj] using hheight
      · simpa [terminalNarrowGeometry, terminalNarrowRoom, hj,
          terminalNarrowRoom_side] using hheight
  · rintro ⟨j, hjp, hz, hheight⟩
    refine ⟨j, hjp, ?_, ?_⟩
    · simpa only [terminalNarrowGeometry, terminalNarrowRoom_domain] using hz
    · by_cases hj : j < p
      · simpa [terminalNarrowGeometry, terminalNarrowRoom, hj, ne_of_lt hj] using hheight
      · simpa [terminalNarrowGeometry, terminalNarrowRoom, hj,
          terminalNarrowRoom_side] using hheight

def terminalNarrowing {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) : AngularNarrowing geometry p where
  geometry := terminalNarrowGeometry geometry p last
  domains := by
    intro sign j z hz
    simpa only [terminalNarrowGeometry, terminalNarrowRoom_domain] using hz
  logarithms := fun _ _ => rfl
  backgrounds := fun _ _ => rfl
  weight := le_rfl
  power := le_rfl
  inner_epsilon := fun _ _ => rfl
  inner_joins := by
    intro sign j u hj hu hu'
    simpa only [terminalNarrowGeometry] using congrFun (terminalNarrowRoom_good geometry p sign j) u
  inner_rooms := by
    intro sign j u hj hu hu'
    have hne : j ≠ p := ne_of_lt hj
    exact ⟨by simp [terminalNarrowGeometry, terminalNarrowRoom, hne],
      by simp [terminalNarrowGeometry, terminalNarrowRoom, hne]⟩
  coupled_subset := by
    intro sign z hz
    rw [← terminalNarrow_coupledDomain_eq geometry p last sign]
    exact hz

theorem isOpen_terminalCoupledDomain_narrowing {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) (sign : Bool)
    (hc : IsOpen (coupledDomain geometry sign p)) :
    IsOpen (terminalCoupledDomain (terminalNarrowing geometry p last).geometry sign p) := by
  unfold terminalCoupledDomain
  change IsOpen (coupledDomain (terminalNarrowGeometry geometry p last) sign p ∩
    {z | signedHeight sign z <
      ((terminalNarrowGeometry geometry p last).room sign p).good z.re +
        ((terminalNarrowGeometry geometry p last).room sign p).collarWidth z.re})
  rw [terminalNarrow_coupledDomain_eq geometry p last sign]
  have hheight : Continuous (signedHeight sign) :=
    continuous_const.mul Complex.continuous_im
  have hterm : IsOpen {z : ℂ | signedHeight sign z <
      ((terminalNarrowGeometry geometry p last).room sign p).good z.re +
        ((terminalNarrowGeometry geometry p last).room sign p).collarWidth z.re} := by
    have hgood : ((terminalNarrowGeometry geometry p last).room sign p).good =
        (geometry.room sign p).good := by
      simpa only [terminalNarrowGeometry] using terminalNarrowRoom_good geometry p sign p
    have hwidth : ((terminalNarrowGeometry geometry p last).room sign p).collarWidth =
        terminalCollarLowerBound geometry p := by
      funext u
      simp [terminalNarrowGeometry, terminalNarrowRoom]
    rw [hgood, hwidth]
    exact isOpen_lt hheight
      (((geometry.room sign p).continuous_good.add
        (continuous_terminalCollarLowerBound geometry p)).comp Complex.continuous_re)
  exact hc.inter hterm

theorem terminalFormula_atom_cases {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (atom : PacketAtom C) (ha : atom ∈ (childIsolationFormula C sign p ell a).atoms) :
    atom = PacketAtom.logarithm sign p p ∨
      atom = PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∨
      atom = PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a) := by
  simpa [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms,
    List.mem_append, List.mem_cons, List.mem_singleton] using ha

theorem terminalFormula_regular {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (childIsolationFormula C sign p ell a).RegularAt v x := by
  simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.RegularAt]

noncomputable def terminalFormulaEvaluation {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    {D : Set ℂ}
    (hDlog : D ⊆ (T.geometry.room sign p).domain)
    (hDprefix : D ⊆ E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩)
    (hDchild : D ⊆ E.domain sign (PacketLabel.child p (prefixCoefficients ell p) a)) :
    FormulaEvaluation E (childIsolationFormula C sign p ell a) D := by
  classical
  have logSpec : ∀ z, z ∈ D → ∃ r : (C.logarithm sign p p).Representative,
      (C.logarithm sign p p).tag r = (E.logarithm sign p p).lift ∧
        T.input z ∈ (C.logarithm sign p p).domain r := by
    intro z hz
    obtain ⟨W, r, _, hzW, htag, hlocal⟩ :=
      (E.logarithm sign p p).locally_represented z (hDlog hz)
    exact ⟨r, htag, (hlocal z ⟨hzW, hDlog hz⟩).1⟩
  have prefixSpec : ∀ z, z ∈ D →
      ∃ r : (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).Representative,
      (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).tag r =
          (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).lift ∧
        T.input z ∈ (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).domain r := by
    intro z hz
    obtain ⟨W, r, _, hzW, htag, hlocal⟩ :=
      (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).locally_represented z
        (hDprefix hz)
    exact ⟨r, htag, (hlocal z ⟨hzW, hDprefix hz⟩).1⟩
  have childSpec : ∀ z, z ∈ D →
      ∃ r : (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).Representative,
      (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).tag r =
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).lift ∧
        T.input z ∈ (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).domain r := by
    intro z hz
    obtain ⟨W, r, _, hzW, htag, hlocal⟩ :=
      (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).locally_represented z
        (hDchild hz)
    exact ⟨r, htag, (hlocal z ⟨hzW, hDchild hz⟩).1⟩
  let rLog : ∀ z, z ∈ D → (C.logarithm sign p p).Representative :=
    fun z hz => Classical.choose (logSpec z hz)
  let rPrefix : ∀ z, z ∈ D →
      (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).Representative :=
    fun z hz => Classical.choose (prefixSpec z hz)
  let rChild : ∀ z, z ∈ D →
      (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).Representative :=
    fun z hz => Classical.choose (childSpec z hz)
  have htagLog : ∀ z (hz : z ∈ D),
      (C.logarithm sign p p).tag (rLog z hz) = (E.logarithm sign p p).lift :=
    fun z hz => (Classical.choose_spec (logSpec z hz)).1
  have hmemLog : ∀ z (hz : z ∈ D),
      T.input z ∈ (C.logarithm sign p p).domain (rLog z hz) :=
    fun z hz => (Classical.choose_spec (logSpec z hz)).2
  have htagPrefix : ∀ z (hz : z ∈ D),
      (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).tag (rPrefix z hz) =
        (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).lift :=
    fun z hz => (Classical.choose_spec (prefixSpec z hz)).1
  have hmemPrefix : ∀ z (hz : z ∈ D),
      T.input z ∈ (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).domain
        (rPrefix z hz) :=
    fun z hz => (Classical.choose_spec (prefixSpec z hz)).2
  have htagChild : ∀ z (hz : z ∈ D),
      (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).tag (rChild z hz) =
        (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).lift :=
    fun z hz => (Classical.choose_spec (childSpec z hz)).1
  have hmemChild : ∀ z (hz : z ∈ D),
      T.input z ∈ (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).domain
        (rChild z hz) :=
    fun z hz => (Classical.choose_spec (childSpec z hz)).2
  let v : ∀ z, z ∈ D → PacketAtom C → ComplexSpace (n + k) → ℂ := fun z hz atom =>
    match atom with
    | .logarithm s j l =>
        if s = sign ∧ j = p ∧ l = p then
          (C.logarithm sign p p).value (rLog z hz) else 0
    | .raw s label =>
        if s = sign ∧ label = ⟨p.castSucc, prefixCoefficients ell p⟩ then
          (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).value (rPrefix z hz)
        else if s = sign ∧ label = PacketLabel.child p (prefixCoefficients ell p) a then
          (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).value (rChild z hz)
        else 0
    | _ => 0
  refine {
    atom_domains := ?_
    jet := fun word z => if hz : z ∈ D then
      complexIndependentJet word ((childIsolationFormula C sign p ell a).eval (v z hz))
        (T.input z) else 0
    local_formula := ?_ }
  · intro atom ha
    rcases terminalFormula_atom_cases sign p ell a atom ha with rfl | rfl | rfl
    · simpa [PacketAtom.domain] using hDlog
    · simpa [PacketAtom.domain] using hDprefix
    · simpa [PacketAtom.domain] using hDchild
  · intro z hz
    let rL := rLog z hz
    let rP := rPrefix z hz
    let rC := rChild z hz
    let W : Set (ComplexSpace (n + k)) :=
      (C.logarithm sign p p).domain rL ∩
        (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).domain rP ∩
          (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).domain rC
    refine ⟨W, v z hz, ?_, ?_, ?_, ?_, ?_⟩
    · exact IsOpen.inter (IsOpen.inter ((C.logarithm sign p p).domain_open rL)
        ((C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).domain_open rP))
        ((C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).domain_open rC)
    · exact ⟨⟨hmemLog z hz, hmemPrefix z hz⟩, hmemChild z hz⟩
    · intro atom ha
      rcases terminalFormula_atom_cases sign p ell a atom ha with rfl | rfl | rfl
      · refine ⟨rL, ?_, ?_, ?_⟩
        · simpa [PacketAtom.function, PacketAtom.evaluation] using htagLog z hz
        · intro x hx
          exact hx.1.1
        · intro x _
          simp only [v, PacketAtom.function]
          rfl
      · refine ⟨rP, ?_, ?_, ?_⟩
        · simpa [PacketAtom.function, PacketAtom.evaluation] using htagPrefix z hz
        · intro x hx
          exact hx.1.2
        · intro x _
          simp only [v, PacketAtom.function]
          rfl
      · refine ⟨rC, ?_, ?_, ?_⟩
        · simpa [PacketAtom.function, PacketAtom.evaluation] using htagChild z hz
        · intro x hx
          exact hx.2
        · intro x _
          have hne : PacketLabel.child p (prefixCoefficients ell p) a ≠
              ⟨p.castSucc, prefixCoefficients ell p⟩ := by
            intro h
            have hval := congrArg (fun label : PacketLabel m => label.1.val) h
            simp [PacketLabel.child, Fin.val_castSucc] at hval
          simp only [v, PacketAtom.function, true_and, ite_true]
          rw [ite_eq_right hne]
    · intro x _
      exact terminalFormula_regular sign p ell a (v z hz) x
    · intro word
      rw [dite_eq_left hz]

private theorem terminalFormula_word_at_atoms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {f : PacketFormula C} {D : Set ℂ} (S : FormulaEvaluation E f D)
    {z : ℂ} (hz : z ∈ D) (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ v : PacketAtom C → ComplexSpace (n + k) → ℂ,
      S.jet word z = complexIndependentJet word (f.eval v) (T.input z) ∧
        ∀ atom ∈ f.atoms, ∀ w : List (ComplexDerivativeSlot (n + k)),
          complexIndependentJet w (v atom) (T.input z) =
            (atom.evaluation E).jet w z := by
  obtain ⟨W, v, hW, hzW, hatoms, _, hjet⟩ := S.local_formula z hz
  refine ⟨v, hjet word, ?_⟩
  intro atom hatom w
  obtain ⟨r, htag, hWdom, heq⟩ := hatoms atom hatom
  have hin : T.input z ∈ atom.function.domain r := hWdom hzW
  have hD := S.atom_domains atom hatom hz
  obtain ⟨W', r', _, hzW', htag', hrep⟩ :=
    (atom.evaluation E).locally_represented z hD
  obtain ⟨hin', hjets⟩ := hrep z ⟨hzW', hD⟩
  let U := W ∩ atom.function.domain r ∩ atom.function.domain r'
  have hU : IsOpen U := (hW.inter (atom.function.domain_open r)).inter
    (atom.function.domain_open r')
  have hxin : T.input z ∈ U := ⟨⟨hzW, hin⟩, hin'⟩
  have heqU : ∀ x ∈ U, v atom x = atom.function.value r' x := by
    intro x hx
    have hoverlap := atom.function.overlap r r' (htag.trans htag'.symm)
      ⟨hx.1.2, hx.2⟩
    exact (heq hx.1.1).trans hoverlap
  have hjetEq : ∀ w : List (ComplexDerivativeSlot (n + k)),
      Set.EqOn (complexIndependentJet w (v atom))
        (complexIndependentJet w (atom.function.value r')) U := by
    intro w
    induction w with
    | nil => exact heqU
    | cons slot rest ih =>
        intro x hx
        simp only [complexIndependentJet]
        have hrest : Set.EqOn (complexIndependentJet rest (v atom))
            (complexIndependentJet rest (atom.function.value r')) U := by
          intro y hy
          exact ih hy
        have hev := hrest.eventuallyEq_of_mem (hU.mem_nhds hx)
        rw [Filter.EventuallyEq.fderiv_eq hev]
  calc
    complexIndependentJet w (v atom) (T.input z) =
        complexIndependentJet w (atom.function.value r') (T.input z) := hjetEq w hxin
    _ = (atom.evaluation E).jet w z := (hjets w).symm

private theorem terminalFormula_readings_overlap {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {f g : PacketFormula C} {D₁ D₂ : Set ℂ}
    (S : FormulaEvaluation E f D₁) (Ueval : FormulaEvaluation E g D₂)
    {z : ℂ} (hzS : z ∈ D₁) (hzU : z ∈ D₂) :
    ∃ (vS vU : PacketAtom C → ComplexSpace (n + k) → ℂ)
      (W : Set (ComplexSpace (n + k))),
      IsOpen W ∧ T.input z ∈ W ∧
        (∀ atom, atom ∈ f.atoms → atom ∈ g.atoms →
          Set.EqOn (vS atom) (vU atom) W) ∧
        (∀ word, S.jet word z = complexIndependentJet word (f.eval vS) (T.input z)) ∧
        (∀ word, Ueval.jet word z = complexIndependentJet word (g.eval vU) (T.input z)) := by
  obtain ⟨W₁, vS, hW₁, hx₁, hatoms₁, _, hjet₁⟩ := S.local_formula z hzS
  obtain ⟨W₂, vU, hW₂, hx₂, hatoms₂, _, hjet₂⟩ := Ueval.local_formula z hzU
  let W := W₁ ∩ W₂
  have hW : IsOpen W := hW₁.inter hW₂
  have hxW : T.input z ∈ W := ⟨hx₁, hx₂⟩
  refine ⟨vS, vU, W, hW, hxW, ?_, hjet₁, hjet₂⟩
  intro atom hatom₁ hatom₂ x hx
  obtain ⟨r₁, htag₁, hdom₁, heq₁⟩ := hatoms₁ atom hatom₁
  obtain ⟨r₂, htag₂, hdom₂, heq₂⟩ := hatoms₂ atom hatom₂
  have hoverlap := atom.function.overlap r₁ r₂ (htag₁.trans htag₂.symm)
    ⟨hdom₁ hx.1, hdom₂ hx.2⟩
  calc
    vS atom x = atom.function.value r₁ x := heq₁ hx.1
    _ = atom.function.value r₂ x := hoverlap
    _ = vU atom x := (heq₂ hx.2).symm

private theorem terminalLogReading_exponential_coordinate {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {f : PacketFormula C} {D : Set ℂ} (z : ℂ) (sign : Bool) (p : Fin m) (lastFree : Fin k)
    (hlast : F.freeNode lastFree = p) (W : Set (ComplexSpace (n + k)))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (hW : IsOpen W) (hxW : T.input z ∈ W)
    (hatoms : ∀ atom ∈ f.atoms, ∃ r : atom.function.Representative,
      atom.function.tag r = (atom.evaluation E).lift ∧ W ⊆ atom.function.domain r ∧
        Set.EqOn (v atom) (atom.function.value r) W)
    (hlogAtom : PacketAtom.logarithm sign p p ∈ f.atoms)
    (hroomSign : z ∈ (T.geometry.room sign p).domain) :
    ∃ U : Set (ComplexSpace (n + k)), IsOpen U ∧ T.input z ∈ U ∧
      Set.EqOn (fun x => Complex.exp (v (.logarithm sign p p) x))
        (fun x => x (Fin.natAdd n lastFree)) U := by
  classical
  have hlogRep : ∀ i : Fin m, ∃ r : (C.logarithm sign p i).Representative,
      T.input z ∈ (C.logarithm sign p i).domain r ∧
        (C.logarithm sign p i).tag r = (E.logarithm sign p i).lift := by
    intro i
    obtain ⟨Wᵢ, r, _, hzWᵢ, htag, hrep⟩ :=
      (E.logarithm sign p i).locally_represented z hroomSign
    obtain ⟨hin, _⟩ := hrep z ⟨hzWᵢ, hroomSign⟩
    exact ⟨r, hin, htag⟩
  choose rlog hlogDomain hlogTag using hlogRep
  have hbackgroundRep : ∀ i : Fin m,
      ∃ r : (C.background sign p i).Representative,
        T.input z ∈ (C.background sign p i).domain r ∧
          (C.background sign p i).tag r = (E.background sign p i).lift := by
    intro i
    obtain ⟨Wᵢ, r, _, hzWᵢ, htag, hrep⟩ :=
      (E.background sign p i).locally_represented z hroomSign
    obtain ⟨hin, _⟩ := hrep z ⟨hzWᵢ, hroomSign⟩
    exact ⟨r, hin, htag⟩
  choose rbackground hbackgroundDomain hbackgroundTag using hbackgroundRep
  let U := (W ∩ (⋂ i : Fin m, (C.logarithm sign p i).domain (rlog i))) ∩
    (⋂ i : Fin m, (C.background sign p i).domain (rbackground i))
  have hlogOpen : IsOpen
      (⋂ i : Fin m, (C.logarithm sign p i).domain (rlog i)) :=
    isOpen_iInter_of_finite fun i => (C.logarithm sign p i).domain_open (rlog i)
  have hbackgroundOpen : IsOpen
      (⋂ i : Fin m, (C.background sign p i).domain (rbackground i)) :=
    isOpen_iInter_of_finite fun i => (C.background sign p i).domain_open (rbackground i)
  have hU : IsOpen U := (hW.inter hlogOpen).inter hbackgroundOpen
  have hxU : T.input z ∈ U := by
    refine ⟨⟨hxW, ?_⟩, ?_⟩
    · exact Set.mem_iInter.mpr hlogDomain
    · exact Set.mem_iInter.mpr hbackgroundDomain
  have hlogSelected := hatoms (.logarithm sign p p) hlogAtom
  obtain ⟨rSelected, htagSelected, hdomainSelected, heqSelected⟩ := hlogSelected
  have htagSelected' : (C.logarithm sign p p).tag rSelected =
      (E.logarithm sign p p).lift := by
    simpa [PacketAtom.function, PacketAtom.evaluation] using htagSelected
  have htagOverlap := (hlogTag p).trans htagSelected'.symm
  have hselectedDomain : T.input z ∈
      (C.logarithm sign p p).domain rSelected :=
    hdomainSelected hxW
  have hselectedValueEq : ∀ x ∈ U,
      v (.logarithm sign p p) x =
        (C.logarithm sign p p).value (rlog p) x := by
    intro x hx
    have hsame := (C.logarithm sign p p).overlap (rlog p) rSelected
      htagOverlap ⟨(mem_iInter.mp hx.1.2) p, hdomainSelected hx.1.1⟩
    exact (heqSelected hx.1.1).trans hsame.symm
  let logsAt (x : ComplexSpace (n + k)) (hx : x ∈ U) :
      ∀ i, RepresentativeAt (C.logarithm sign p i) (E.lift sign p) x :=
    fun i => ⟨rlog i, (mem_iInter.mp hx.1.2) i,
      (hlogTag i).trans (E.logarithm_lift sign p i)⟩
  let backgroundsAt (x : ComplexSpace (n + k)) (hx : x ∈ U) :
      ∀ i, RepresentativeAt (C.background sign p i) (E.lift sign p) x :=
    fun i => ⟨rbackground i, (mem_iInter.mp hx.2) i,
      (hbackgroundTag i).trans (E.background_lift sign p i)⟩
  refine ⟨U, hU, hxU, ?_⟩
  intro x hx
  have hflag := (C.flag_identity sign p (E.lift sign p) x
    (logsAt x hx) (backgroundsAt x hx)).1 lastFree
  have hflagP : Complex.exp ((C.logarithm sign p p).value (rlog p) x) =
      x (Fin.natAdd n lastFree) := by
    have hflag' := hflag
    rw [hlast] at hflag'
    simpa only [logsAt, RepresentativeAt.value] using hflag'
  calc
    Complex.exp (v (.logarithm sign p p) x) =
        Complex.exp ((C.logarithm sign p p).value (rlog p) x) :=
      congrArg Complex.exp (hselectedValueEq x hx)
    _ = x (Fin.natAdd n lastFree) := hflagP

private theorem terminalIndependentJet_smooth {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (word : List (ComplexDerivativeSlot d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet word f) U := by
  induction word with
  | nil => exact hf
  | cons slot rest ih =>
      exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem terminalSmooth_listSum {d : ℕ} {ι : Type}
    (L : List ι) (f : ι → ComplexSpace d → ℂ) (U : Set (ComplexSpace d))
    (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (L.map fun i => f i x).sum) U := by
  induction L with
  | nil => simpa only [List.map_nil, List.sum_nil] using
      (contDiffOn_const (c := (0 : ℂ)))
  | cons i L ih =>
      have ht := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
      simpa only [List.map_cons, List.sum_cons] using
        (hf i List.mem_cons_self).add ht

private theorem terminalFderiv_listSum_apply {d : ℕ} {ι : Type}
    (L : List ι) (f : ι → ComplexSpace d → ℂ) {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U)
    {x : ComplexSpace d} (hx : x ∈ U) (v : ComplexSpace d) :
    fderiv ℝ (fun y => (L.map fun i => f i y).sum) x v =
      (L.map fun i => fderiv ℝ (f i) x v).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
      have ht : ∀ j ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f j) U :=
        fun j hj => hf j (List.mem_cons_of_mem i hj)
      have hdi := ((hf i List.mem_cons_self).contDiffAt (hU.mem_nhds hx)).differentiableAt
        (by simp)
      have hdt := ((terminalSmooth_listSum L f U ht).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      change fderiv ℝ (fun y => f i y + (L.map fun j => f j y).sum) x v = _
      rw [fderiv_fun_add hdi hdt, add_apply, ih ht]
      rfl

theorem terminalIndependentJet_listSum {d : ℕ} {ι : Type}
    (L : List ι) (f : ι → ComplexSpace d → ℂ) {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => (L.map fun i => f i y).sum) x =
      (L.map fun i => complexIndependentJet word (f i) x).sum := by
  induction word generalizing x with
  | nil => simp [complexIndependentJet]
  | cons slot rest ih =>
      have hlocal : complexIndependentJet rest
          (fun y => (L.map fun i => f i y).sum) =ᶠ[𝓝 x]
          fun y => (L.map fun i => complexIndependentJet rest (f i) y).sum := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have hderiv : ∀ i ∈ L,
          ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet rest (f i)) U := by
        intro i hi
        exact terminalIndependentJet_smooth hU (hf i hi) rest
      change fderiv ℝ (complexIndependentJet rest
        (fun y => (L.map fun i => f i y).sum)) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
      rw [hlocal.fderiv_eq]
      rw [terminalFderiv_listSum_apply L
        (fun i => complexIndependentJet rest (f i)) hU hderiv hx
        (Pi.single slot.1 (if slot.2 then Complex.I else 1))]
      simp only [List.map_map, Function.comp_def, complexIndependentJet]

private def terminalDerivativePartitions {α : Type} :
    List α → List (List α × List α)
  | [] => [([], [])]
  | slot :: rest =>
      (terminalDerivativePartitions rest).map (fun q => (slot :: q.1, q.2)) ++
        (terminalDerivativePartitions rest).map (fun q => (q.1, slot :: q.2))

private theorem terminalDerivativePartitions_length {α : Type}
    (word : List α) :
    (terminalDerivativePartitions word).length = 2 ^ word.length := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
      simp [terminalDerivativePartitions, ih, pow_succ, Nat.mul_two]

private theorem terminalIndependentJet_mul {d : ℕ}
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => f y * g y) x =
      ((terminalDerivativePartitions word).map
        (fun q => complexIndependentJet q.1 f x * complexIndependentJet q.2 g x)).sum := by
  induction word generalizing x with
  | nil => simp [complexIndependentJet, terminalDerivativePartitions]
  | cons slot rest ih =>
      have hlocal : complexIndependentJet rest (fun y => f y * g y) =ᶠ[𝓝 x]
          fun y => ((terminalDerivativePartitions rest).map
            (fun q => complexIndependentJet q.1 f y * complexIndependentJet q.2 g y)).sum := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have htermSmooth (q : List (ComplexDerivativeSlot d) ×
          List (ComplexDerivativeSlot d)) :
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => complexIndependentJet q.1 f y * complexIndependentJet q.2 g y) U :=
        (terminalIndependentJet_smooth hU hf q.1).mul
          (terminalIndependentJet_smooth hU hg q.2)
      change fderiv ℝ (complexIndependentJet rest (fun y => f y * g y)) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
      rw [hlocal.fderiv_eq]
      rw [terminalFderiv_listSum_apply (terminalDerivativePartitions rest)
        (fun q => fun y => complexIndependentJet q.1 f y * complexIndependentJet q.2 g y)
        hU (fun q hq => htermSmooth q) hx
        (Pi.single slot.1 (if slot.2 then Complex.I else 1))]
      simp only [terminalDerivativePartitions, List.map_append, List.sum_append,
        List.map_map, Function.comp_def]
      rw [← List.sum_map_add]
      apply congrArg List.sum
      apply List.map_congr_left
      intro q hq
      have hdf := ((terminalIndependentJet_smooth hU hf q.1).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      have hdg := ((terminalIndependentJet_smooth hU hg q.2).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      rw [fderiv_fun_mul hdf hdg]
      simp only [Function.comp_def, complexIndependentJet, add_apply, smul_apply, smul_eq_mul]
      ring

theorem terminalIndependentJet_add {d : ℕ}
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => f y + g y) x =
      complexIndependentJet word f x + complexIndependentJet word g x := by
  induction word generalizing x with
  | nil => rfl
  | cons slot rest ih =>
      have hlocal : complexIndependentJet rest (fun y => f y + g y) =ᶠ[𝓝 x]
          fun y => complexIndependentJet rest f y + complexIndependentJet rest g y := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have hdf := ((terminalIndependentJet_smooth hU hf rest).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      have hdg := ((terminalIndependentJet_smooth hU hg rest).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      change fderiv ℝ (complexIndependentJet rest (fun y => f y + g y)) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
      rw [hlocal.fderiv_eq, fderiv_fun_add hdf hdg, add_apply]
      rfl

private theorem terminalIndependentJet_sub {d : ℕ}
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => f y - g y) x =
      complexIndependentJet word f x - complexIndependentJet word g x := by
  induction word generalizing x with
  | nil => rfl
  | cons slot rest ih =>
      have hlocal : complexIndependentJet rest (fun y => f y - g y) =ᶠ[𝓝 x]
          fun y => complexIndependentJet rest f y - complexIndependentJet rest g y := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have hdf := ((terminalIndependentJet_smooth hU hf rest).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      have hdg := ((terminalIndependentJet_smooth hU hg rest).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      change fderiv ℝ (complexIndependentJet rest (fun y => f y - g y)) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
      rw [hlocal.fderiv_eq, fderiv_fun_sub hdf hdg, sub_apply]
      rfl

private def terminalCoordinateExpFactor {d : ℕ} (j : Fin d) (c : ℂ)
    (slot : ComplexDerivativeSlot d) : ℂ :=
  if slot.1 = j then c * (if slot.2 then Complex.I else 1) else 0

private def terminalCoordinateExpCoefficient {d : ℕ} (j : Fin d) (c : ℂ) :
    List (ComplexDerivativeSlot d) → ℂ
  | [] => 1
  | slot :: rest => terminalCoordinateExpCoefficient j c rest *
      terminalCoordinateExpFactor j c slot

private theorem terminalCoordinateExponential_jet {d : ℕ} (j : Fin d) (c : ℂ)
    (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    complexIndependentJet word (fun y => Complex.exp (c * y j)) x =
      terminalCoordinateExpCoefficient j c word * Complex.exp (c * x j) := by
  induction word generalizing x with
  | nil => simp [complexIndependentJet, terminalCoordinateExpCoefficient]
  | cons slot rest ih =>
      obtain ⟨i, im⟩ := slot
      have hfun : complexIndependentJet rest (fun y => Complex.exp (c * y j)) =
          fun y => terminalCoordinateExpCoefficient j c rest *
            Complex.exp (c * y j) := by
        funext y
        exact ih y
      let proj : ComplexSpace d →L[ℝ] ℂ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) j
      have hproj : HasFDerivAt (fun y : ComplexSpace d => y j) proj x := by
        change HasFDerivAt ⇑proj proj x
        exact proj.hasFDerivAt
      have harg : HasFDerivAt (fun y : ComplexSpace d => c * y j) (c • proj) x := by
        simpa [mul_comm] using hproj.const_mul c
      have hexp := harg.cexp
      have hmul : fderiv ℝ
          (fun y => terminalCoordinateExpCoefficient j c rest * Complex.exp (c * y j)) x =
            terminalCoordinateExpCoefficient j c rest •
              fderiv ℝ (fun y => Complex.exp (c * y j)) x := by
        exact fderiv_const_mul hexp.differentiableAt _
      change fderiv ℝ
        (complexIndependentJet rest (fun y => Complex.exp (c * y j))) x
        (Pi.single i (if im then Complex.I else 1)) = _
      rw [hfun, hmul, hexp.fderiv]
      simp only [smul_apply, smul_eq_mul]
      simp [terminalCoordinateExpCoefficient, terminalCoordinateExpFactor,
        proj, ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]
      ring

private theorem terminalCoordinateExpCoefficient_norm_le {d : ℕ} (j : Fin d) (c : ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    ‖terminalCoordinateExpCoefficient j c word‖ ≤ max 1 ‖c‖ ^ word.length := by
  induction word with
  | nil => simp [terminalCoordinateExpCoefficient]
  | cons slot rest ih =>
      have hfactor : ‖terminalCoordinateExpFactor j c slot‖ ≤ max 1 ‖c‖ := by
        by_cases h : slot.1 = j
        · rw [terminalCoordinateExpFactor, if_pos h]
          cases slot.2 <;> simp [Complex.norm_I] <;> exact le_max_right _ _
        · simp [terminalCoordinateExpFactor, h]
      calc
        ‖terminalCoordinateExpCoefficient j c (slot :: rest)‖ ≤
            ‖terminalCoordinateExpCoefficient j c rest‖ *
              ‖terminalCoordinateExpFactor j c slot‖ := norm_mul_le _ _
        _ ≤ max 1 ‖c‖ ^ rest.length * max 1 ‖c‖ :=
          mul_le_mul ih hfactor (norm_nonneg _)
            (pow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1)
              (le_max_left (1 : ℝ) ‖c‖)) _)
        _ = max 1 ‖c‖ ^ (slot :: rest).length := by simp [pow_succ, mul_comm]

private theorem terminalCoordinateExponential_norm_le {d : ℕ} (j : Fin d) (c : ℂ)
    (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    ‖complexIndependentJet word (fun y => Complex.exp (c * y j)) x‖ ≤
      max 1 ‖c‖ ^ word.length * Real.exp ((c * x j).re) := by
  rw [terminalCoordinateExponential_jet]
  calc
    ‖terminalCoordinateExpCoefficient j c word * Complex.exp (c * x j)‖ ≤
        ‖terminalCoordinateExpCoefficient j c word‖ * ‖Complex.exp (c * x j)‖ :=
          norm_mul_le _ _
    _ ≤ max 1 ‖c‖ ^ word.length * Real.exp ((c * x j).re) := by
      rw [Complex.norm_exp]
      exact mul_le_mul_of_nonneg_right
        (terminalCoordinateExpCoefficient_norm_le j c word) (Real.exp_pos _).le

theorem terminalLogPlusNorm_expLinear (a : ℝ) (Z : ℂ) :
    logPlusNorm (Complex.exp ((a : ℂ) * Z)) ≤ |a| * |Z.re| := by
  unfold logPlusNorm
  rw [Complex.norm_exp, Complex.re_ofReal_mul]
  change Real.log (max 1 (Real.exp (a * Z.re))) ≤ _
  by_cases harg : 0 ≤ a * Z.re
  · have hge : 1 ≤ Real.exp (a * Z.re) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr harg
    rw [max_eq_right hge, Real.log_exp]
    calc
      a * Z.re ≤ |a * Z.re| := le_abs_self _
      _ = |a| * |Z.re| := abs_mul _ _
  · have hlt : Real.exp (a * Z.re) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (lt_of_not_ge harg)
    rw [max_eq_left hlt.le, Real.log_one]
    positivity

theorem terminalFormula_empty_at_atoms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {f : PacketFormula C} {D : Set ℂ} (S : FormulaEvaluation E f D)
    {z : ℂ} (hz : z ∈ D) :
    ∃ v : PacketAtom C → ComplexSpace (n + k) → ℂ,
      S.jet [] z = f.eval v (T.input z) ∧
        ∀ atom ∈ f.atoms, v atom (T.input z) = (atom.evaluation E).jet [] z := by
  obtain ⟨W, v, _, hzW, hatoms, _, hjet⟩ := S.local_formula z hz
  refine ⟨v, by simpa [complexIndependentJet] using hjet [], ?_⟩
  intro atom hatom
  obtain ⟨r, htag, hWdom, heq⟩ := hatoms atom hatom
  have hin : T.input z ∈ atom.function.domain r := hWdom hzW
  have hD := S.atom_domains atom hatom hz
  obtain ⟨W', r', _, hzW', htag', hrep⟩ :=
    (atom.evaluation E).locally_represented z hD
  obtain ⟨hin', hjets⟩ := hrep z ⟨hzW', hD⟩
  have hjet' : (atom.evaluation E).jet [] z = atom.function.value r' (T.input z) := by
    simpa only [complexIndependentJet] using hjets []
  have hsame := atom.function.overlap r r' (htag.trans htag'.symm)
    ⟨hin, hin'⟩
  calc
    v atom (T.input z) = atom.function.value r (T.input z) := heq hzW
    _ = atom.function.value r' (T.input z) := hsame
    _ = (atom.evaluation E).jet [] z := hjet'.symm

theorem terminalFormula_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ) (x : ComplexSpace (n + k)) :
    (childIsolationFormula C sign p ell a).eval v x =
      Complex.exp ((a : ℂ) * Complex.exp (v (.logarithm sign p p) x)) *
        v (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x -
        v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x := by
  simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.eval]
  ring

private theorem terminalEval_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
      simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
        List.map_cons, List.sum_cons]
      rw [← PacketFormula.sum, ih]

private def terminalTransitionTerm {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (p : Fin m)
    (α : Space p.val) (t : ℝ) : PacketFormula C :=
  .mul (.exp (.mul (.constant (-(t : ℂ)))
      (.exp (.atom (.logarithm sign p p)))))
    (.atom (.raw sign (PacketLabel.child p α t)))

private theorem terminalTransition_eq_term_sum {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (p : Fin m) (α : Space p.val) (terms : List ℝ) :
    PacketFormula.transition sign p α terms =
      (PacketFormula.sub (PacketFormula.atom (PacketAtom.raw (C := C) sign
        ⟨p.castSucc, α⟩))
        (PacketFormula.sum (terms.map (terminalTransitionTerm (C := C) sign p α))) :
          PacketFormula C) := by
  unfold PacketFormula.transition terminalTransitionTerm
  rfl

private theorem terminalFormulaSum_atom_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {fs : List (PacketFormula C)} {f : PacketFormula C} {atom : PacketAtom C}
    (hf : f ∈ fs) (ha : atom ∈ f.atoms) :
    atom ∈ (PacketFormula.sum fs).atoms := by
  induction fs with
  | nil => cases hf
  | cons g fs ih =>
      rcases List.mem_cons.mp hf with hfg | hgs
      · subst f
        simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
        exact List.mem_append_left _ ha
      · simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
        exact List.mem_append_right _ (ih hgs)

theorem terminalTransition_child_atom_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (p : Fin m) (α : Space p.val) (terms : List ℝ)
    {t : ℝ} (ht : t ∈ terms) :
    PacketAtom.raw (C := C) sign (PacketLabel.child p α t) ∈
      (PacketFormula.transition (C := C) sign p α terms).atoms := by
  have hterm : terminalTransitionTerm (C := C) sign p α t ∈
      terms.map (terminalTransitionTerm (C := C) sign p α) :=
    List.mem_map.mpr ⟨t, ht, rfl⟩
  have hchild : PacketAtom.raw (C := C) sign (PacketLabel.child p α t) ∈
      (terminalTransitionTerm (C := C) sign p α t).atoms := by
    simp [terminalTransitionTerm, PacketFormula.atoms]
  have hsum := terminalFormulaSum_atom_mem hterm hchild
  rw [terminalTransition_eq_term_sum]
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  simp only [List.nil_append]
  exact List.mem_append_right _ hsum

theorem terminalTransition_log_atom_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (p : Fin m) (α : Space p.val) (terms : List ℝ)
    {t : ℝ} (ht : t ∈ terms) :
    PacketAtom.logarithm (C := C) sign p p ∈
      (PacketFormula.transition (C := C) sign p α terms).atoms := by
  have hterm : terminalTransitionTerm (C := C) sign p α t ∈
      terms.map (terminalTransitionTerm (C := C) sign p α) :=
    List.mem_map.mpr ⟨t, ht, rfl⟩
  have hlog : PacketAtom.logarithm (C := C) sign p p ∈
      (terminalTransitionTerm (C := C) sign p α t).atoms := by
    simp [terminalTransitionTerm, PacketFormula.atoms]
  have hsum := terminalFormulaSum_atom_mem hterm hlog
  rw [terminalTransition_eq_term_sum]
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  simp only [List.nil_append]
  exact List.mem_append_right _ hsum

private theorem terminalReadListSum {α : Type} (xs : List α) (f g : α → ℂ)
    (hfg : ∀ x ∈ xs, f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hfg x List.mem_cons_self, ih (fun y hy => hfg y (List.mem_cons_of_mem x hy))]

theorem terminalTransition_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (α : Space p.val) (terms : List ℝ) (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign p α terms).eval v x =
      v (.raw sign ⟨p.castSucc, α⟩) x -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * Complex.exp (v (.logarithm sign p p) x)) *
            v (.raw sign (PacketLabel.child p α t)) x).sum := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, terminalEval_sum, List.map_map, Function.comp_def]
  ring
private theorem terminalScaledChildFactor {Z : ℂ} {a t : ℝ} :
    Complex.exp ((a : ℂ) * Z) * Complex.exp ((-(t : ℂ)) * Z) =
      Complex.exp (((a - t : ℝ) : ℂ) * Z) := by
  rw [← Complex.exp_add]
  congr 1
  have hsub : ((a - t : ℝ) : ℂ) = (a : ℂ) + -(t : ℂ) := by
    simp [sub_eq_add_neg]
  calc
    (a : ℂ) * Z + (-(t : ℂ)) * Z = ((a : ℂ) + -(t : ℂ)) * Z := by ring
    _ = ((a - t : ℝ) : ℂ) * Z := by rw [← hsub]

private theorem terminalList_mul_sum (c : ℂ) (xs : List ℂ) :
    c * xs.sum = (xs.map fun z => c * z).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]

theorem terminalFilter_ne_of_not_mem {a : ℝ} {l : List ℝ} (h : a ∉ l) :
    l.filter (· ≠ a) = l := by
  rw [List.filter_eq_self]
  intro c hc
  exact decide_eq_true (fun hca => h (hca ▸ hc))

private theorem terminalFilter_cons_ne {a t : ℝ} {ts : List ℝ} (ht : t ≠ a) :
    (t :: ts).filter (· ≠ a) = t :: ts.filter (· ≠ a) := by
  rw [List.filter_cons, decide_eq_true ht]
  rfl

private theorem terminalFilter_cons_eq {a : ℝ} {ts : List ℝ} :
    (a :: ts).filter (· ≠ a) = ts.filter (· ≠ a) := by
  rw [List.filter_cons, decide_eq_false (fun h => h rfl)]
  rfl

private theorem terminalSum_selected_split (f : ℝ → ℂ) (a : ℝ) (terms : List ℝ)
    (hnd : terms.Nodup) (ha : a ∈ terms) :
    (terms.map f).sum = f a + ((terms.filter (· ≠ a)).map f).sum := by
  induction terms with
  | nil => cases ha
  | cons t ts ih =>
      have hcons := List.nodup_cons.mp hnd
      by_cases ht : t = a
      · have hnot : a ∉ ts := fun ha' => hcons.1 (ht ▸ ha')
        rw [List.map_cons, List.sum_cons, show t = a from ht,
          terminalFilter_cons_eq, terminalFilter_ne_of_not_mem hnot]
      · have ha' : a ∈ ts := by
          rcases List.mem_cons.mp ha with h | h
          · exact absurd h.symm ht
          · exact h
        rw [List.map_cons, List.sum_cons, terminalFilter_cons_ne ht,
          List.map_cons, List.sum_cons, ih hcons.2 ha']
        ring

theorem terminalChildIsolation_sub_scaled_transition
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ) (terms : List ℝ) (hnd : terms.Nodup) (ha : a ∈ terms)
    (x : ComplexSpace (n + k)) :
    let Z := Complex.exp (v (.logarithm sign p p) x)
    (childIsolationFormula C sign p ell a).eval v x -
        Complex.exp ((a : ℂ) * Z) *
          (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval v x =
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * Z) *
          v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x).sum := by
  intro Z
  rw [terminalFormula_eval, terminalTransition_eval]
  set S := v (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x
  set raw := fun (t : ℝ) =>
    v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x
  set E := Complex.exp ((a : ℂ) * Z)
  set sumNeg := (terms.map fun (t : ℝ) =>
    Complex.exp ((-(t : ℂ)) * Z) * raw t).sum
  set factor := fun (t : ℝ) =>
    Complex.exp (((a - t : ℝ) : ℂ) * Z) * raw t
  have hscaled : E * sumNeg = (terms.map factor).sum := by
    unfold sumNeg factor
    rw [terminalList_mul_sum]
    simp only [List.map_map, Function.comp_def]
    refine congrArg List.sum ?_
    refine List.map_congr_left ?_
    intro t _
    rw [← mul_assoc, terminalScaledChildFactor]
  have hsplit := terminalSum_selected_split factor a terms hnd ha
  have hfactor : factor a = raw a := by
    simp [factor, sub_self, zero_mul, Complex.exp_zero]
  have hdiff : E * S - raw a - E * (S - sumNeg) = E * sumNeg - raw a := by ring
  rw [hdiff, hscaled, hsplit, hfactor]
  ring

theorem terminalChildIsolation_all_terms
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ) (terms : List ℝ) (x : ComplexSpace (n + k)) :
    let Z := Complex.exp (v (.logarithm sign p p) x)
    (childIsolationFormula C sign p ell a).eval v x -
        Complex.exp ((a : ℂ) * Z) *
          (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval v x =
      ((terms.map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * Z) *
          v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x).sum -
        v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x) := by
  intro Z
  rw [terminalFormula_eval, terminalTransition_eval]
  set S := v (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x
  set raw := fun (t : ℝ) =>
    v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x
  set E := Complex.exp ((a : ℂ) * Z)
  set sumNeg := (terms.map fun (t : ℝ) =>
    Complex.exp ((-(t : ℂ)) * Z) * raw t).sum
  set factor := fun (t : ℝ) =>
    Complex.exp (((a - t : ℝ) : ℂ) * Z) * raw t
  have hscaled : E * sumNeg = (terms.map factor).sum := by
    unfold sumNeg factor
    rw [terminalList_mul_sum]
    simp only [List.map_map, Function.comp_def]
    refine congrArg List.sum ?_
    refine List.map_congr_left ?_
    intro t _
    rw [← mul_assoc, terminalScaledChildFactor]
  change E * S - raw a - E * (S - sumNeg) = _
  rw [← hscaled]
  ring

theorem terminalExponentGap_bound {gap margin join δ : ℝ} {Z : ℂ}
    (hgap : 0 < gap) (hjoin : 0 ≤ join)
    (hscale : margin * join ≤ Z.re) (hδ : δ ≤ gap * margin) :
    ‖Complex.exp (((-gap : ℝ) : ℂ) * Z)‖ ≤ Real.exp (-δ * join) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul]
  apply Real.exp_le_exp.mpr
  have h1 : -gap * Z.re ≤ -(gap * margin) * join := by
    calc
      -gap * Z.re ≤ -gap * (margin * join) :=
        mul_le_mul_of_nonpos_left hscale (by linarith)
      _ = -(gap * margin) * join := by ring
  have h2 : -(gap * margin) * join ≤ -δ * join :=
    mul_le_mul_of_nonneg_right (by linarith) hjoin
  linarith

theorem terminalListNormSum_le (xs : List ℂ) :
    ‖xs.sum‖ ≤ (xs.map fun z => ‖z‖).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
      simp only [List.sum_cons, List.map_cons, List.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

theorem terminalFiniteGapTermSum_bound {Z : ℂ} {terms : List ℝ}
    (a margin join δ M : ℝ) (hjoin : 0 ≤ join)
    (hscale : margin * join ≤ Z.re) (hM : 0 ≤ M)
    (raw : ℝ → ℂ)
    (hgap : ∀ t ∈ terms, a < t → δ ≤ (t - a) * margin)
    (hzero : ∀ t ∈ terms, ¬ a < t → raw t = 0)
    (hraw : ∀ t ∈ terms, ‖raw t‖ ≤ M) :
    ‖(terms.map fun (t : ℝ) =>
      Complex.exp (((a - t : ℝ) : ℂ) * Z) * raw t).sum‖ ≤
        (terms.length : ℝ) * M * Real.exp (-δ * join) := by
  have hterm (t : ℝ) (ht : t ∈ terms) :
      ‖Complex.exp (((a - t : ℝ) : ℂ) * Z) * raw t‖ ≤
        M * Real.exp (-δ * join) := by
    by_cases hlt : a < t
    · have hscaled := terminalExponentGap_bound (gap := t - a) (margin := margin)
        (join := join) (δ := δ) (Z := Z) (sub_pos.mpr hlt)
        hjoin hscale (hgap t ht hlt)
      have hfactor :
          Complex.exp (((a - t : ℝ) : ℂ) * Z) =
            Complex.exp (((-(t - a : ℝ)) : ℂ) * Z) := by
        have hcast : ((a - t : ℝ) : ℂ) = -((t - a : ℝ) : ℂ) := by
          push_cast
          ring
        simpa only [Complex.ofReal_neg, hcast]
      rw [hfactor]
      calc
        ‖Complex.exp (((-(t - a : ℝ)) : ℂ) * Z) * raw t‖ ≤
            ‖Complex.exp (((-(t - a : ℝ)) : ℂ) * Z)‖ * ‖raw t‖ := norm_mul_le _ _
        _ ≤ Real.exp (-δ * join) * M := by
            have hscaled' : ‖Complex.exp (-((t - a : ℝ) : ℂ) * Z)‖ ≤
                Real.exp (-δ * join) := by
              simpa only [Complex.ofReal_neg] using hscaled
            exact mul_le_mul hscaled' (hraw t ht) (norm_nonneg _) (Real.exp_pos _).le
        _ = M * Real.exp (-δ * join) := by ring
    · rw [hzero t ht hlt]
      simp
      positivity
  have hsum := terminalListNormSum_le
    (terms.map fun (t : ℝ) => Complex.exp (((a - t : ℝ) : ℂ) * Z) * raw t)
  calc
    _ ≤ ((terms.map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * Z) * raw t).map fun w => ‖w‖).sum := hsum
    _ = (terms.map fun (t : ℝ) =>
          ‖Complex.exp (((a - t : ℝ) : ℂ) * Z) * raw t‖).sum := by
        simp only [List.map_map, Function.comp_def]
    _ ≤ (terms.map fun _ => M * Real.exp (-δ * join)).sum :=
        List.sum_le_sum hterm
    _ = (terms.length : ℝ) * M * Real.exp (-δ * join) := by
        simp [mul_assoc]

theorem terminalTransition_empty_jet_at_reading
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {D : Set ℂ}
    (sign : Bool) (p : Fin m) (ell : Space m) (terms : List ℝ)
    (S : FormulaEvaluation E
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms) D)
    {z : ℂ} (hz : z ∈ D) :
    S.jet [] z =
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
        (fun (atom : PacketAtom C) (_ : ComplexSpace (n + k)) =>
          (PacketAtom.evaluation E atom).jet [] z) (T.input z) := by
  obtain ⟨v, hv, hatom⟩ := terminalFormula_empty_at_atoms S hz
  let reading : PacketAtom C → ComplexSpace (n + k) → ℂ :=
    fun atom _ => (PacketAtom.evaluation E atom).jet [] z
  have hprefixMem : PacketAtom.raw (C := C) sign
      ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms).atoms := by
    simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, PacketFormula.sum]
  have hprefix :
      v (PacketAtom.raw (C := C) sign ⟨p.castSucc, prefixCoefficients ell p⟩)
          (T.input z) =
        reading
          (PacketAtom.raw (C := C) sign ⟨p.castSucc, prefixCoefficients ell p⟩)
          (T.input z) := by
    simpa [reading, PacketAtom.evaluation] using hatom _ hprefixMem
  have hsum :
      (terms.map fun (t : ℝ) =>
        Complex.exp ((-(t : ℂ)) * Complex.exp (v (.logarithm sign p p) (T.input z))) *
          v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) (T.input z)).sum =
      (terms.map fun (t : ℝ) =>
        Complex.exp ((-(t : ℂ)) * Complex.exp
          (reading (.logarithm sign p p) (T.input z))) *
          reading (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t))
            (T.input z)).sum := by
    apply terminalReadListSum
    intro t ht
    have hlog := terminalTransition_log_atom_mem (C := C) sign p
      (prefixCoefficients ell p) terms ht
    have hchild := terminalTransition_child_atom_mem (C := C) sign p
      (prefixCoefficients ell p) terms ht
    rw [hatom _ hlog, hatom _ hchild]
  calc
    S.jet [] z =
        (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
          v (T.input z) := hv
    _ = v (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) (T.input z) -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * Complex.exp (v (.logarithm sign p p) (T.input z))) *
            v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t))
              (T.input z)).sum :=
          terminalTransition_eval v sign p (prefixCoefficients ell p) terms (T.input z)
    _ = reading (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) (T.input z) -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * Complex.exp
            (reading (.logarithm sign p p) (T.input z))) *
            reading (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t))
              (T.input z)).sum := by rw [hprefix, hsum]
    _ = (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
          reading (T.input z) :=
          (terminalTransition_eval reading sign p (prefixCoefficients ell p) terms
            (T.input z)).symm

theorem terminalCoupledFormula_sameBand_eval {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (ell : Space m) (x : ComplexSpace (n + k)) :
    (coupledFormula sign p p ell).eval v x =
      v (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x := by
  unfold coupledFormula
  simp only [PacketFormula.eval]
  have hnorm :
      (PacketFormula.normalization sign p
        (fun i => if p ≤ i ∧ i < p then ell i else 0)).eval v x = 1 := by
    rw [Hilbert16.PacketCalculus.normalization_eval]
    have hsum : ∑ i : Fin m,
        (↑(if p ≤ i ∧ i < p then ell i else (0 : ℝ)) : ℂ) *
          Complex.exp (v (.logarithm sign p i) x) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hnot : ¬ (p ≤ i ∧ i < p) := by
        rintro ⟨hle, hlt⟩
        exact (not_lt_of_ge hle) hlt
      simp [hnot]
    rw [hsum, Complex.exp_zero]
  rw [hnorm]
  simp

theorem terminalChildLabel_eq_leaf {m : ℕ} (p : Fin m)
    (last : p.val + 1 = m) (ell : Space m) (a : ℝ) :
    PacketLabel.child p (prefixCoefficients ell p) a =
      PacketLabel.leaf m (Function.update ell p a) := by
  have hcoeff : Fin.snoc (prefixCoefficients ell p) a =
      fun i : Fin (p.val + 1) => Function.update ell p a (Fin.cast last i) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · have hplast : p = Fin.cast last (Fin.last p.val) := by
        apply Fin.ext
        simp [Fin.val_cast, Fin.val_last]
      simp [hplast, Function.update_self, Fin.snoc_last]
    · intro j
      have hne : Fin.cast last (Fin.castSucc j) ≠ p := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_cast, Fin.val_castSucc] at hv
        have hl := last
        omega
      rw [Fin.snoc_castSucc, Function.update_of_ne hne]
      have hindex : (⟨j.val, lt_trans j.isLt p.isLt⟩ : Fin m) =
          Fin.cast last (Fin.castSucc j) := by
        apply Fin.ext
        simp [Fin.val_cast, Fin.val_castSucc]
      rw [← hindex]
      rfl
  unfold PacketLabel.child PacketLabel.leaf
  have hindex : (⟨p.val + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext last
  refine Sigma.ext hindex ?_
  apply (Fin.heq_fun_iff last).2
  intro i
  simpa [Fin.cast] using congrFun hcoeff i

private def terminalRawPoint {Tag : Type} {d : ℕ}
    (f : LiftedFunction Tag d) (x : ComplexSpace d) : Type :=
  PSigma fun r : f.Representative =>
    PSigma fun h : x ∈ f.domain r =>
      PSigma fun v : ℂ => v = f.value r x

private theorem terminalRawPoint_rep {Tag : Type} {d : ℕ}
    {f g : LiftedFunction Tag d} (hfg : f = g) (x : ComplexSpace d)
    (r : f.Representative) (hr : x ∈ f.domain r) :
    (Eq.mp (congrArg (fun q => terminalRawPoint q x) hfg)
      ⟨r, ⟨hr, ⟨f.value r x, rfl⟩⟩⟩).1 =
      Eq.mp (congrArg (fun q => q.Representative) hfg) r := by
  cases hfg
  rfl

private theorem terminalRawFunction_value_transport {Tag : Type} {d : ℕ}
    {f g : LiftedFunction Tag d} (hfg : f = g) (r : f.Representative) :
    f.value r = g.value (Eq.mp (congrArg (fun q => q.Representative) hfg) r) := by
  cases hfg
  rfl

theorem terminalRawValue_eq_coefficient {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (sign : Bool) (c : ℝ)
    (last : p.val + 1 = m) {z : ℂ}
    (hzRoom : z ∈ (G.test.geometry.room sign p).domain)
    (hzRaw : z ∈ (G.evaluation ()).domain sign
      (PacketLabel.child p (prefixCoefficients ell p) c))
    (hcoeff : G.request.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell p c)).domain) :
    ((G.evaluation ()).raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] z =
        (C.coefficient sign (Function.update ell p c)).value
          (G.test.ordinary.value z) := by
  have hordinary := (G.test.room_ordinary_range hzRoom).2
  obtain ⟨W, r, _, hzW, htag, hrep⟩ :=
    ((G.evaluation ()).raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).locally_represented z hzRaw
  obtain ⟨hin, hjets⟩ := hrep z ⟨hzW, hzRaw⟩
  have hjet0 : ((G.evaluation ()).raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] z =
        (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).value
          r (G.test.input z) := by
    simpa only [complexIndependentJet] using hjets []
  have hlabel := terminalChildLabel_eq_leaf p last ell c
  have hrawEq : C.raw sign (PacketLabel.child p (prefixCoefficients ell p) c) =
      C.raw sign (PacketLabel.leaf m (Function.update ell p c)) :=
    congrArg (C.raw sign) hlabel
  let pointLeaf := Eq.mp (congrArg (fun f => terminalRawPoint f (G.test.input z)) hrawEq)
    ⟨r, ⟨by simpa [SelectedCoupledPrefix.test] using hin,
      ⟨(C.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).value r
        (G.test.input z), rfl⟩⟩⟩
  let rLeaf := pointLeaf.1
  have hrawDomain : G.test.input z ∈
      (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).domain rLeaf := by
    exact pointLeaf.2.1
  have hrepEq : rLeaf = Eq.mp (congrArg (fun f => f.Representative) hrawEq) r :=
    terminalRawPoint_rep hrawEq (G.test.input z) r hin
  have hrawFunctionEq : (C.raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).value r =
        (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).value rLeaf := by
    rw [hrepEq]
    exact terminalRawFunction_value_transport hrawEq r
  have hinputProj : (fun j => G.test.input z (Fin.castAdd k j)) =
      G.test.ordinary.value z := by
    funext j
    simp [PacketTest.input]
  have hcoeffDomain : (fun j => G.test.input z (Fin.castAdd k j)) ∈
      (C.coefficient sign (Function.update ell p c)).domain := by
    rw [hinputProj]
    exact hcoeff hordinary
  have hjetLeaf : ((G.evaluation ()).raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] z =
        (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).value
          rLeaf (G.test.input z) := by
    rw [hjet0, hrawFunctionEq]
  calc
    _ = (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).value
          rLeaf (G.test.input z) := hjetLeaf
    _ = (C.coefficient sign (Function.update ell p c)).value
          (fun j => G.test.input z (Fin.castAdd k j)) :=
            C.terminal_identity sign (Function.update ell p c) rLeaf (G.test.input z)
              hrawDomain hcoeffDomain
    _ = (C.coefficient sign (Function.update ell p c)).value
          (G.test.ordinary.value z) := by rw [← hinputProj]

private theorem terminalCoefficient_value_bounded {g : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b g) {K : Set (ComplexSpace n)}
    (hK : IsCompact K) (hKA : K ⊆ A.domain) :
    ∃ M : ℝ, ∀ x ∈ K, ‖A.value x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (A.analytic.continuousOn.mono hKA)
  exact ⟨M, hM⟩

theorem terminalFiniteCoefficient_value_majorant
    {g : ℝ → ComplexOrdinaryGerm b}
    (A : ∀ c, OrdinaryCoefficient n b (g c))
    {K : Set (ComplexSpace n)} (hK : IsCompact K) (J : Finset ℝ)
    (hDomain : ∀ c ∈ J, K ⊆ (A c).domain) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c ∈ J, ∀ x ∈ K, ‖(A c).value x‖ ≤ B := by
  classical
  induction J using Finset.induction_on with
  | empty =>
      refine ⟨0, le_rfl, ?_⟩
      intro c hc
      simp at hc
  | @insert c J hnot ih =>
      obtain ⟨B₀, hB₀, hB₀bound⟩ := ih (by
        intro d hd
        exact hDomain d (Finset.mem_insert_of_mem hd))
      obtain ⟨M, hM⟩ := terminalCoefficient_value_bounded (A c) hK
        (hDomain c (Finset.mem_insert_self _ _))
      let B := max (max 0 M) B₀
      refine ⟨B, ?_, ?_⟩
      · exact (le_max_left 0 M).trans (le_max_left _ _)
      · intro d hd x hx
        rcases Finset.mem_insert.mp hd with h | h
        · subst d
          exact (hM x hx).trans (le_trans (le_max_right 0 M) (le_max_left _ _))
        · exact (hB₀bound d h x hx).trans (le_max_right _ _)

def terminalOrdinaryProjectionCLM (n k : ℕ) :
    ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
      (Fin.castAdd k j)

def terminalOrdinaryProjectionRCLM (n k : ℕ) :
    ComplexSpace (n + k) →L[ℝ] ComplexSpace n :=
  (terminalOrdinaryProjectionCLM n k).restrictScalars ℝ

def terminalOrdinaryProjection {n k : ℕ}
    (x : ComplexSpace (n + k)) : ComplexSpace n :=
  terminalOrdinaryProjectionCLM n k x

private theorem terminalOrdinaryProjectionRCLM_apply {n k : ℕ}
    (x : ComplexSpace (n + k)) :
    terminalOrdinaryProjectionRCLM n k x = terminalOrdinaryProjection x := by
  ext j
  simp only [terminalOrdinaryProjectionRCLM, terminalOrdinaryProjection,
    ContinuousLinearMap.coe_restrictScalars', terminalOrdinaryProjectionCLM,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]

private theorem terminalOrdinaryProjectionRCLM_pi_single_castAdd {n k : ℕ}
    (i : Fin n) (c : ℂ) :
    terminalOrdinaryProjectionRCLM n k
        (Pi.single (Fin.castAdd k i) c : ComplexSpace (n + k)) =
      (Pi.single i c : ComplexSpace n) := by
  ext j
  simp only [terminalOrdinaryProjectionRCLM, terminalOrdinaryProjectionCLM,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · have hne : Fin.castAdd k j ≠ Fin.castAdd k i := by
      intro h
      exact hj (Fin.castAdd_inj.mp h)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]

private theorem terminalOrdinaryProjectionRCLM_pi_single_natAdd {n k : ℕ}
    (i : Fin k) (c : ℂ) :
    terminalOrdinaryProjectionRCLM n k
        (Pi.single (Fin.natAdd n i) c : ComplexSpace (n + k)) = 0 := by
  funext j
  simp only [terminalOrdinaryProjectionRCLM, terminalOrdinaryProjectionCLM,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, Pi.zero_apply]
  have hne : Fin.castAdd k j ≠ Fin.natAdd n i := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  rw [Pi.single_eq_of_ne hne]

private theorem terminalCoefficient_exists_factor_step {n k : ℕ}
    {U : Set (ComplexSpace n)} (hU : IsOpen U)
    {F : ComplexSpace (n + k) → ℂ} {G : ComplexSpace n → ℂ}
    (hG : AnalyticOnNhd ℝ G U)
    (hF : ∀ x : ComplexSpace (n + k), terminalOrdinaryProjection x ∈ U →
      F x = G (terminalOrdinaryProjection x))
    (j : Fin (n + k)) (im : Bool) :
    ∃ G' : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G' U ∧
      ∀ x : ComplexSpace (n + k), terminalOrdinaryProjection x ∈ U →
        fderiv ℝ F x (Pi.single j (if im then Complex.I else 1)) =
          G' (terminalOrdinaryProjection x) := by
  have hP : ∀ y : ComplexSpace (n + k),
      terminalOrdinaryProjectionRCLM n k y = terminalOrdinaryProjection y :=
    terminalOrdinaryProjectionRCLM_apply
  refine Fin.addCases (motive := fun j =>
      ∃ G' : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G' U ∧
        ∀ x : ComplexSpace (n + k), terminalOrdinaryProjection x ∈ U →
          fderiv ℝ F x (Pi.single j (if im then Complex.I else 1)) =
            G' (terminalOrdinaryProjection x)) ?_ ?_ j
  · intro i
    refine ⟨fun z => fderiv ℝ G z (Pi.single i (if im then Complex.I else 1)), ?_, ?_⟩
    · have hd : AnalyticOnNhd ℝ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℂ
          (Pi.single i (if im then Complex.I else 1))).comp_analyticOnNhd hd
    · intro x hx
      have hxU : terminalOrdinaryProjection ⁻¹' U ∈ 𝓝 x :=
        (hU.preimage (terminalOrdinaryProjectionRCLM n k).continuous).mem_nhds hx
      have heq : F =ᶠ[𝓝 x]
          fun y => G (terminalOrdinaryProjection y) :=
        Filter.eventually_of_mem hxU fun y hy => hF y hy
      have hchain : fderiv ℝ (fun y => G (terminalOrdinaryProjection y)) x =
          (fderiv ℝ G (terminalOrdinaryProjection x)).comp
            (terminalOrdinaryProjectionRCLM n k) := by
        have hgd : DifferentiableAt ℝ G (terminalOrdinaryProjection x) :=
          (hG (terminalOrdinaryProjection x) hx).differentiableAt
        have h1 : HasFDerivAt (fun y => G (terminalOrdinaryProjectionRCLM n k y))
            ((fderiv ℝ G (terminalOrdinaryProjectionRCLM n k x)).comp
              (terminalOrdinaryProjectionRCLM n k)) x :=
          hgd.hasFDerivAt.comp x (terminalOrdinaryProjectionRCLM n k).hasFDerivAt
        simpa only [hP] using h1.fderiv
      simp only [heq.fderiv_eq, hchain, ContinuousLinearMap.comp_apply,
        terminalOrdinaryProjectionRCLM_pi_single_castAdd]
  · intro i
    refine ⟨0, analyticOnNhd_const, ?_⟩
    intro x hx
    have hxU : terminalOrdinaryProjection ⁻¹' U ∈ 𝓝 x :=
      (hU.preimage (terminalOrdinaryProjectionRCLM n k).continuous).mem_nhds hx
    have heq : F =ᶠ[𝓝 x]
        fun y => G (terminalOrdinaryProjection y) :=
      Filter.eventually_of_mem hxU fun y hy => hF y hy
    have hchain : fderiv ℝ (fun y => G (terminalOrdinaryProjection y)) x =
        (fderiv ℝ G (terminalOrdinaryProjection x)).comp
          (terminalOrdinaryProjectionRCLM n k) := by
      have hgd : DifferentiableAt ℝ G (terminalOrdinaryProjection x) :=
        (hG (terminalOrdinaryProjection x) hx).differentiableAt
      have h1 : HasFDerivAt (fun y => G (terminalOrdinaryProjectionRCLM n k y))
          ((fderiv ℝ G (terminalOrdinaryProjectionRCLM n k x)).comp
            (terminalOrdinaryProjectionRCLM n k)) x :=
        hgd.hasFDerivAt.comp x (terminalOrdinaryProjectionRCLM n k).hasFDerivAt
      simpa only [hP] using h1.fderiv
    simp only [heq.fderiv_eq, hchain, ContinuousLinearMap.comp_apply,
      terminalOrdinaryProjectionRCLM_pi_single_natAdd, map_zero, Pi.zero_apply]

private theorem terminalCoefficient_jet_bounded {g : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b g) {K : Set (ComplexSpace n)}
    (hK : IsCompact K) (hKA : K ⊆ A.domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ M : ℝ, ∀ x : ComplexSpace (n + k), terminalOrdinaryProjection x ∈ K →
      ‖complexIndependentJet word
        (fun y => A.value (terminalOrdinaryProjection y)) x‖ ≤ M := by
  have hmain : ∀ word : List (ComplexDerivativeSlot (n + k)),
      ∃ G : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G A.domain ∧
        ∀ x : ComplexSpace (n + k), terminalOrdinaryProjection x ∈ A.domain →
          complexIndependentJet word
            (fun y => A.value (terminalOrdinaryProjection y)) x =
              G (terminalOrdinaryProjection x) := by
    intro word
    induction word with
    | nil =>
      exact ⟨A.value, AnalyticOnNhd.restrictScalars (𝕜 := ℝ) A.analytic,
        fun x _ => rfl⟩
    | cons s rest ih =>
      obtain ⟨j, im⟩ := s
      obtain ⟨G, hG, hGj⟩ := ih
      obtain ⟨G', hG', hG'j⟩ := terminalCoefficient_exists_factor_step
        (U := A.domain) A.domain_open hG
        (F := fun y => complexIndependentJet rest
          (fun z => A.value (terminalOrdinaryProjection z)) y) (G := G) hGj j im
      exact ⟨G', hG', fun x hx => by
        simpa only [complexIndependentJet] using hG'j x hx⟩
  obtain ⟨G, hG, hGj⟩ := hmain word
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hG.continuousOn.mono hKA)
  exact ⟨M, fun x hx => by rw [hGj x (hKA hx)]; exact hM _ hx⟩

theorem terminalFiniteCoefficient_jet_majorant
    {g : ℝ → ComplexOrdinaryGerm b}
    (A : ∀ c, OrdinaryCoefficient n b (g c))
    {K : Set (ComplexSpace n)} (hK : IsCompact K)
    (J : Finset ℝ) (W : Finset (List (ComplexDerivativeSlot (n + k))))
    (hDomain : ∀ c ∈ J, K ⊆ (A c).domain) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ c ∈ J, ∀ word ∈ W, ∀ x : ComplexSpace (n + k),
        terminalOrdinaryProjection x ∈ K →
        ‖complexIndependentJet word
          (fun y => (A c).value (terminalOrdinaryProjection y)) x‖ ≤ B := by
  classical
  have hpairs : ∀ pairs : Finset (ℝ × List (ComplexDerivativeSlot (n + k))),
      pairs ⊆ J.product W →
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ q ∈ pairs, ∀ x : ComplexSpace (n + k),
          terminalOrdinaryProjection x ∈ K →
          ‖complexIndependentJet q.2
            (fun y => (A q.1).value (terminalOrdinaryProjection y)) x‖ ≤ B := by
    intro pairs hpairs
    induction pairs using Finset.induction_on with
    | empty =>
        refine ⟨0, le_rfl, ?_⟩
        intro q hq
        simp at hq
    | @insert q pairs hqNot ih =>
        obtain ⟨B₀, hB₀, hB₀bound⟩ := ih (by
          intro r hr
          exact hpairs (Finset.mem_insert_of_mem hr))
        have hc := (Finset.mem_product.mp (hpairs (Finset.mem_insert_self _ _))).1
        obtain ⟨M, hM⟩ := terminalCoefficient_jet_bounded (A q.1) hK
          (hDomain q.1 hc) q.2
        let B := max (max 0 M) B₀
        refine ⟨B, ?_, ?_⟩
        · exact (le_max_left 0 M).trans (le_max_left _ _)
        · intro r hr x hxK
          rcases Finset.mem_insert.mp hr with heq | hrTail
          · subst r
            exact (hM x hxK).trans (le_trans (le_max_right 0 M) (le_max_left _ _))
          · exact (hB₀bound r hrTail x hxK).trans (le_max_right _ _)
  obtain ⟨B, hB, hBbound⟩ := hpairs (J.product W) subset_rfl
  refine ⟨B, hB, ?_⟩
  intro c hc word hw x hxK
  exact hBbound (c, word) (Finset.mem_product.mpr ⟨hc, hw⟩) x hxK

theorem terminalIndependentJet_eqOn_open {d : ℕ}
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hfg : ∀ x ∈ U, f x = g x)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word f x = complexIndependentJet word g x := by
  induction word generalizing x with
  | nil =>
      simpa only [complexIndependentJet] using hfg x hx
  | cons slot rest ih =>
      simp only [complexIndependentJet]
      have hrest : Set.EqOn (complexIndependentJet rest f)
          (complexIndependentJet rest g) U := by
        intro y hy
        exact ih hy
      have hev := hrest.eventuallyEq_of_mem (hU.mem_nhds hx)
      rw [Filter.EventuallyEq.fderiv_eq hev]

theorem terminalOrdinaryProjection_coordinates {n k : ℕ}
    (x : ComplexSpace (n + k)) :
    terminalOrdinaryProjection x = fun j => x (Fin.castAdd k j) := by
  ext j
  simp only [terminalOrdinaryProjection, terminalOrdinaryProjectionCLM,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]

theorem terminalRawJet_eq_coefficientJet {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (sign : Bool) (c : ℝ)
    (last : p.val + 1 = m) {z : ℂ}
    (hzRoom : z ∈ (G.test.geometry.room sign p).domain)
    (hzRaw : z ∈ (G.evaluation ()).domain sign
      (PacketLabel.child p (prefixCoefficients ell p) c))
    (hcoeff : G.request.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell p c)).domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((G.evaluation ()).raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).jet word z =
      complexIndependentJet word
        (fun x => (C.coefficient sign (Function.update ell p c)).value
          (terminalOrdinaryProjection x)) (G.test.input z) := by
  have hordinary := (G.test.room_ordinary_range hzRoom).2
  obtain ⟨W, r, _, hzW, _, hrep⟩ :=
    ((G.evaluation ()).raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).locally_represented z hzRaw
  obtain ⟨hin, hjets⟩ := hrep z ⟨hzW, hzRaw⟩
  have hlabel := terminalChildLabel_eq_leaf p last ell c
  have hrawEq : C.raw sign (PacketLabel.child p (prefixCoefficients ell p) c) =
      C.raw sign (PacketLabel.leaf m (Function.update ell p c)) :=
    congrArg (C.raw sign) hlabel
  let pointLeaf := Eq.mp (congrArg (fun f => terminalRawPoint f (G.test.input z)) hrawEq)
    ⟨r, ⟨by simpa [SelectedCoupledPrefix.test] using hin,
      ⟨(C.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).value r
        (G.test.input z), rfl⟩⟩⟩
  let rLeaf := pointLeaf.1
  have hrawDomain : G.test.input z ∈
      (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).domain rLeaf :=
    pointLeaf.2.1
  have hrepEq : rLeaf = Eq.mp (congrArg (fun f => f.Representative) hrawEq) r :=
    terminalRawPoint_rep hrawEq (G.test.input z) r hin
  have hrawFunctionEq : (C.raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).value r =
        (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).value rLeaf := by
    rw [hrepEq]
    exact terminalRawFunction_value_transport hrawEq r
  have hinputProj : (fun j => G.test.input z (Fin.castAdd k j)) =
      G.test.ordinary.value z := by
    funext j
    simp [PacketTest.input]
  have hcoeffDomain : terminalOrdinaryProjection (G.test.input z) ∈
      (C.coefficient sign (Function.update ell p c)).domain := by
    rw [terminalOrdinaryProjection_coordinates, hinputProj]
    exact hcoeff hordinary
  let U := (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).domain rLeaf ∩
    terminalOrdinaryProjection ⁻¹'
      (C.coefficient sign (Function.update ell p c)).domain
  have hUopen : IsOpen U :=
    (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).domain_open rLeaf |>.inter
      ((C.coefficient sign (Function.update ell p c)).domain_open.preimage
        (terminalOrdinaryProjectionRCLM n k).continuous)
  have hUmem : G.test.input z ∈ U := ⟨hrawDomain, hcoeffDomain⟩
  have hfg : ∀ x ∈ U,
      (C.raw sign (PacketLabel.leaf m (Function.update ell p c))).value rLeaf x =
        (C.coefficient sign (Function.update ell p c)).value
          (terminalOrdinaryProjection x) := by
    intro x hx
    have hxcoeff := hx.2
    change terminalOrdinaryProjection x ∈
      (C.coefficient sign (Function.update ell p c)).domain at hxcoeff
    rw [terminalOrdinaryProjection_coordinates x] at hxcoeff
    have hterminal := C.terminal_identity sign (Function.update ell p c) rLeaf x
      hx.1 hxcoeff
    rw [terminalOrdinaryProjection_coordinates x]
    exact hterminal
  calc
    _ = complexIndependentJet word
          ((C.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).value r)
          (G.test.input z) := by
            simpa [SelectedCoupledPrefix.test] using hjets word
    _ = complexIndependentJet word
          ((C.raw sign (PacketLabel.leaf m (Function.update ell p c))).value rLeaf)
          (G.test.input z) := by rw [hrawFunctionEq]
    _ = complexIndependentJet word
          (fun x => (C.coefficient sign (Function.update ell p c)).value
            (terminalOrdinaryProjection x)) (G.test.input z) :=
          terminalIndependentJet_eqOn_open hUopen hfg word hUmem

private theorem terminalDerivativePartitions_sublist {α : Type}
    (word : List α) :
    ∀ q ∈ terminalDerivativePartitions word, q.1.Sublist word ∧ q.2.Sublist word := by
  induction word with
  | nil =>
      intro q hq
      simp only [terminalDerivativePartitions, List.mem_singleton] at hq
      subst hq
      exact ⟨List.nil_sublist [], List.nil_sublist []⟩
  | cons slot rest ih =>
      intro q hq
      simp only [terminalDerivativePartitions, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨q0, hq0, rfl⟩ | ⟨q0, hq0, rfl⟩
      · obtain ⟨h1, h2⟩ := ih q0 hq0
        exact ⟨h1.cons_cons slot, h2.cons slot⟩
      · obtain ⟨h1, h2⟩ := ih q0 hq0
        exact ⟨h1.cons slot, h2.cons_cons slot⟩

theorem terminalMulJet_norm_le {d : ℕ}
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U)
    {Af Ag : ℝ}
    (hfB : ∀ q, q.Sublist word → ‖complexIndependentJet q f x‖ ≤ Af)
    (hgB : ∀ q, q.Sublist word → ‖complexIndependentJet q g x‖ ≤ Ag) :
    ‖complexIndependentJet word (fun y => f y * g y) x‖ ≤
      (2 : ℝ) ^ word.length * Af * Ag := by
  rw [terminalIndependentJet_mul hU hf hg word hx]
  have hAf : 0 ≤ Af := le_trans (norm_nonneg _) (hfB [] (List.nil_sublist word))
  have hterm : ∀ q ∈ terminalDerivativePartitions word,
      ‖complexIndependentJet q.1 f x * complexIndependentJet q.2 g x‖ ≤ Af * Ag := by
    intro q hq
    obtain ⟨h1, h2⟩ := terminalDerivativePartitions_sublist word q hq
    calc
      ‖complexIndependentJet q.1 f x * complexIndependentJet q.2 g x‖ ≤
          ‖complexIndependentJet q.1 f x‖ * ‖complexIndependentJet q.2 g x‖ :=
        norm_mul_le _ _
      _ ≤ Af * Ag :=
        mul_le_mul (hfB q.1 h1) (hgB q.2 h2) (norm_nonneg _) hAf
  calc
    ‖((terminalDerivativePartitions word).map fun q =>
        complexIndependentJet q.1 f x * complexIndependentJet q.2 g x).sum‖ ≤
        (((terminalDerivativePartitions word).map fun q =>
          complexIndependentJet q.1 f x * complexIndependentJet q.2 g x).map
          fun z => ‖z‖).sum :=
      terminalListNormSum_le _
    _ = ((terminalDerivativePartitions word).map fun q =>
        ‖complexIndependentJet q.1 f x * complexIndependentJet q.2 g x‖).sum := by
      simp only [List.map_map, Function.comp_def]
    _ ≤ ((terminalDerivativePartitions word).map fun q =>
          ‖complexIndependentJet q.1 f x * complexIndependentJet q.2 g x‖).length •
        (Af * Ag) := by
      apply List.sum_le_length_nsmul
      intro z hz
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
      exact hterm q hq
    _ = (terminalDerivativePartitions word).length • (Af * Ag) := by
      rw [List.length_map]
    _ = (2 : ℝ) ^ word.length * Af * Ag := by
      rw [nsmul_eq_mul, terminalDerivativePartitions_length, Nat.cast_pow]
      ring

theorem terminalExpCoord_contDiff {d : ℕ} (j : Fin d) (c : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ComplexSpace d => Complex.exp (c * y j)) := by
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun y : ComplexSpace d => y j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) j).contDiff
  exact ((contDiff_const.mul hproj).cexp)

theorem terminalExpSubword_norm_le {d : ℕ} (j : Fin d) (c : ℂ)
    (word q : List (ComplexDerivativeSlot d)) (hq : q.Sublist word)
    (x : ComplexSpace d) :
    ‖complexIndependentJet q (fun y => Complex.exp (c * y j)) x‖ ≤
      max 1 ‖c‖ ^ word.length * Real.exp ((c * x j).re) := by
  calc
    ‖complexIndependentJet q (fun y => Complex.exp (c * y j)) x‖ ≤
        max 1 ‖c‖ ^ q.length * Real.exp ((c * x j).re) :=
      terminalCoordinateExponential_norm_le j c q x
    _ ≤ max 1 ‖c‖ ^ word.length * Real.exp ((c * x j).re) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hbase : (1 : ℝ) ≤ max 1 ‖c‖ := le_max_left _ _
      have hone : ∀ n, (1 : ℝ) ≤ max 1 ‖c‖ ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [pow_succ]
            exact ih.trans (le_mul_of_one_le_right (le_trans (by norm_num) ih) hbase)
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hq.length_le
      rw [ht, pow_add]
      exact le_mul_of_one_le_right
        (pow_nonneg (le_trans (by norm_num) hbase) _) (hone t)

theorem terminalReading_contDiffOn {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {r : g.Representative}
    {U : Set (ComplexSpace d)} {v : ComplexSpace d → ℂ}
    (hUsub : U ⊆ g.domain r) (heq : ∀ x ∈ U, v x = g.value r x) :
    ContDiffOn ℝ (⊤ : ℕ∞) v U :=
  (g.smooth r).congr_mono heq hUsub

theorem terminalAtomReading_jet {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {f : PacketFormula C} {D : Set ℂ}
    (S : FormulaEvaluation E f D) {z : ℂ} (hz : z ∈ D)
    {W : Set (ComplexSpace (n + k))}
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    (hW : IsOpen W) (hxW : T.input z ∈ W)
    (hatoms : ∀ a ∈ f.atoms, ∃ r : a.function.Representative,
      a.function.tag r = (a.evaluation E).lift ∧ W ⊆ a.function.domain r ∧
        Set.EqOn (v a) (a.function.value r) W)
    {atom : PacketAtom C} (hatom : atom ∈ f.atoms)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word (v atom) (T.input z) =
      (atom.evaluation E).jet word z := by
  obtain ⟨r, htag, hWdom, heq⟩ := hatoms atom hatom
  have hin : T.input z ∈ atom.function.domain r := hWdom hxW
  have hD := S.atom_domains atom hatom hz
  obtain ⟨W', r', _, hzW', htag', hrep⟩ :=
    (atom.evaluation E).locally_represented z hD
  obtain ⟨hin', hjets⟩ := hrep z ⟨hzW', hD⟩
  let U := W ∩ atom.function.domain r ∩ atom.function.domain r'
  have hUopen : IsOpen U :=
    (hW.inter (atom.function.domain_open r)).inter (atom.function.domain_open r')
  have hxin : T.input z ∈ U := ⟨⟨hxW, hin⟩, hin'⟩
  have heqU : ∀ x ∈ U, v atom x = atom.function.value r' x := by
    intro x hx
    have hoverlap := atom.function.overlap r r' (htag.trans htag'.symm) ⟨hx.1.2, hx.2⟩
    exact (heq hx.1.1).trans hoverlap
  calc
    complexIndependentJet word (v atom) (T.input z) =
        complexIndependentJet word (atom.function.value r') (T.input z) :=
      terminalIndependentJet_eqOn_open hUopen heqU word hxin
    _ = (atom.evaluation E).jet word z := (hjets word).symm

private theorem terminalIndependentJet_zero {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) x = 0 := by
  induction word generalizing x with
  | nil => rfl
  | cons slot rest ih =>
      simp only [complexIndependentJet]
      rw [show complexIndependentJet rest (fun _ : ComplexSpace d => (0 : ℂ)) =
        fun _ => (0 : ℂ) from funext ih]
      rw [fderiv_const_apply (0 : ℂ)]
      simp

theorem terminalIndependentJet_eq_zero_of_eqOn {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ∀ x ∈ U, f x = 0)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word f x = 0 :=
  (terminalIndependentJet_eqOn_open (g := fun _ => (0 : ℂ)) hU hf word hx).trans
    (terminalIndependentJet_zero word x)

theorem terminalLogReading_coordinate_subset {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {f : PacketFormula C} (z : ℂ) (sign : Bool) (p : Fin m) (lastFree : Fin k)
    (hlast : F.freeNode lastFree = p) (W : Set (ComplexSpace (n + k)))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (hW : IsOpen W) (hxW : T.input z ∈ W)
    (hatoms : ∀ atom ∈ f.atoms, ∃ r : atom.function.Representative,
      atom.function.tag r = (atom.evaluation E).lift ∧ W ⊆ atom.function.domain r ∧
        Set.EqOn (v atom) (atom.function.value r) W)
    (hlogAtom : PacketAtom.logarithm sign p p ∈ f.atoms)
    (hroomSign : z ∈ (T.geometry.room sign p).domain) :
    ∃ U : Set (ComplexSpace (n + k)), IsOpen U ∧ T.input z ∈ U ∧ U ⊆ W ∧
      Set.EqOn (fun x => Complex.exp (v (.logarithm sign p p) x))
        (fun x => x (Fin.natAdd n lastFree)) U := by
  obtain ⟨U0, hU0, hxU0, hEq⟩ := terminalLogReading_exponential_coordinate (D := Set.univ)
    z sign p lastFree hlast W v hW hxW hatoms hlogAtom hroomSign
  refine ⟨U0 ∩ W, hU0.inter hW, ⟨hxU0, hxW⟩, Set.inter_subset_right, ?_⟩
  intro x hx
  exact hEq hx.1

theorem terminalIsolation_scaled_transition_identity
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (vS vU : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (terms : List ℝ) (hnd : terms.Nodup)
    (x : ComplexSpace (n + k)) (coord : ℂ)
    (hlogS : Complex.exp (vS (.logarithm sign p p) x) = coord)
    (hlogU : ∀ t ∈ terms, Complex.exp (vU (.logarithm sign p p) x) = coord)
    (hprefix : vS (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x =
      vU (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x)
    (hselected : a ∈ terms →
      vS (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x =
        vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x)
    (hselectedZero : a ∉ terms →
      vS (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x = 0) :
    (childIsolationFormula C sign p ell a).eval vS x =
      Complex.exp ((a : ℂ) * coord) *
        (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval vU x +
        ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
          Complex.exp (((a - t : ℝ) : ℂ) * coord) *
            vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x).sum := by
  rw [terminalFormula_eval, terminalTransition_eval]
  set prefixU := vU (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x
  set rawS := vS (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x
  set rawU := fun t : ℝ =>
    vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x
  set E := Complex.exp ((a : ℂ) * coord)
  have hsumNeg : (terms.map fun (t : ℝ) =>
      Complex.exp ((-(t : ℂ)) * Complex.exp (vU (.logarithm sign p p) x)) * rawU t).sum =
      (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * coord) * rawU t).sum := by
    apply terminalReadListSum
    intro t ht
    rw [hlogU t ht]
  have hscaled : E * (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * coord) * rawU t).sum =
      (terms.map fun (t : ℝ) => Complex.exp (((a - t : ℝ) : ℂ) * coord) * rawU t).sum := by
    rw [terminalList_mul_sum]
    simp only [List.map_map, Function.comp_def]
    refine congrArg List.sum ?_
    refine List.map_congr_left ?_
    intro t _
    rw [← mul_assoc, terminalScaledChildFactor]
  have hcancel : (terms.map fun (t : ℝ) =>
      Complex.exp (((a - t : ℝ) : ℂ) * coord) * rawU t).sum - rawS =
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * coord) * rawU t).sum := by
    by_cases ha : a ∈ terms
    · have hsplit := terminalSum_selected_split
        (fun t => Complex.exp (((a - t : ℝ) : ℂ) * coord) * rawU t) a terms hnd ha
      have hfactor : Complex.exp (((a - a : ℝ) : ℂ) * coord) * rawU a = rawU a := by
        have hzero : ((a - a : ℝ) : ℂ) = 0 := by simp
        rw [hzero, zero_mul, Complex.exp_zero, one_mul]
      rw [hsplit, hfactor, hselected ha]
      ring
    · rw [hselectedZero ha, terminalFilter_ne_of_not_mem ha, sub_zero]
  rw [hlogS, hprefix]
  calc
    E * prefixU - rawS =
        E * (prefixU - (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * coord) * rawU t).sum) +
          (E * (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * coord) * rawU t).sum -
            rawS) := by ring
    _ = E * (prefixU - (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * coord) * rawU t).sum) +
          ((terms.map fun (t : ℝ) => Complex.exp (((a - t : ℝ) : ℂ) * coord) * rawU t).sum -
            rawS) := by rw [hscaled]
    _ = E * (prefixU - (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * coord) * rawU t).sum) +
          ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
            Complex.exp (((a - t : ℝ) : ℂ) * coord) * rawU t).sum := by rw [hcancel]
    _ = E * (prefixU - (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) *
            Complex.exp (vU (.logarithm sign p p) x)) * rawU t).sum) +
          ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
            Complex.exp (((a - t : ℝ) : ℂ) * coord) * rawU t).sum := by rw [hsumNeg]

section TerminalCutoffEstimates

open scoped BigOperators

variable {R : PacketRequest m n k b} {ι : Type}
variable {A : ControlledPacketTests F b R ι}
variable {E : ∀ i, PacketEvaluation C (A.test i)}
variable {p : Fin m} {ell : Space m}
variable {G : CoupledFamily A E p ell}
variable {P : FreePath F}

private theorem atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

private theorem atHeight_im (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).im = lateralSign sign * v := by
  simp [atHeight]

private theorem signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private theorem atHeight_signedHeight (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [signedHeight, atHeight, lateralSign]

/-- A band slice consists of its full named open vertical interval. -/
private theorem atHeight_mem_band_iff {sign : Bool} (room : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ room.domain ↔
      room.start < u ∧ room.lower u < v ∧ v < room.upper u := by
  simp only [BandRoom.domain, mem_ofPred_eq, atHeight_re, signedHeight_atHeight]

/-- The selected good contour lies strictly inside the original room. -/
private theorem good_height_mem_band {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : atHeight sign u (room.good u) ∈ room.domain := by
  apply (atHeight_mem_band_iff room _ _).mpr
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  exact ⟨hu, by linarith, by linarith⟩

/-- Every nonroot band starts above a positive preceding good collar. -/
private theorem signedHeight_positive_of_nonroot (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} (hj : 0 < j.val) {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) : 0 < signedHeight sign z := by
  have hu : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hz.1
  let previous : Fin m := ⟨j.val - 1, by omega⟩
  have hpstart : (geometry.room sign previous).start < z.re := by
    rw [geometry.common_start]; exact hu
  have hsmall := (geometry.room sign previous).collar_small z.re hpstart
  have henter := geometry.entering_boundary sign j hj z.re hu
  have hlower := hz.2.1
  rw [henter] at hlower
  change (geometry.room sign previous).good z.re -
    (geometry.room sign previous).collarWidth z.re < signedHeight sign z at hlower
  linarith

/-- The phase uses the same signed height coordinate for both determinations. -/
private def signedPhase (geometry : AngularGeometry P) (sign : Bool) (j l : Fin m)
    (u v : ℝ) : ℝ :=
  lateralSign sign * ((geometry.determination sign j).logarithm l (atHeight sign u v)).im

/-- Differentiating the actual vertical phase cancels the two lateral signs. -/
private theorem hasDerivAt_signedPhase (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain) :
    HasDerivAt (signedPhase geometry sign j l u)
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
    (fun t => lateralSign sign * ((geometry.determination sign j).logarithm l (atHeight sign u t)).im)
    _ v
  cases sign <;> simpa [lateralSign, g, map_neg] using hphase

/-- Small angular error makes the actual phase strictly increasing along
the entire vertical slice of its owning band. -/
private theorem signedPhase_strictMonoOn (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u : ℝ} (hu : (geometry.room sign j).start < u)
    (hjl : j ≤ l) (herror : geometry.error.value u < 1) :
    StrictMonoOn (signedPhase geometry sign j l u)
      (Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u)) := by
  have hderiv (v : ℝ) (hv : v ∈ Ioo ((geometry.room sign j).lower u)
      ((geometry.room sign j).upper u)) :=
    hasDerivAt_signedPhase geometry (l := l) ((atHeight_mem_band_iff _ _ _).mpr ⟨hu, hv⟩)
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro v hv
    exact (hderiv v hv).continuousAt.continuousWithinAt
  · intro v hv
    have hv' := interior_subset hv
    rw [(hderiv v hv').deriv]
    have hspeed := geometry.angular_speed sign j l (atHeight sign u v) hjl
      ((atHeight_mem_band_iff _ _ _).mpr ⟨hu, hv'⟩)
    rw [atHeight_re] at hspeed
    have hpos := geometry.rates_positive sign l u (by rwa [geometry.common_start] at hu ⊢)
    have hpay := mul_lt_mul_of_pos_right herror hpos
    have hle := (abs_le.mp hspeed).1
    nlinarith

/-- Positive signed height gives a nonnegative signed phase whenever the
relative imaginary-part error is at most one. -/
private theorem signedPhase_nonnegative (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) (hvpos : 0 ≤ v) (herror : geometry.error.value u ≤ 1) :
    0 ≤ signedPhase geometry sign j l u v := by
  have him := geometry.angular_imaginary sign j l (atHeight sign u v) hjl hv
  have hstart : (geometry.room sign l).start < u := by
    have hu : (geometry.room sign j).start < u := by simpa only [atHeight_re] using hv.1
    rwa [geometry.common_start] at hu ⊢
  have hrate := geometry.rates_positive sign l u hstart
  have hpay := mul_le_mul_of_nonneg_right herror (mul_nonneg hvpos hrate.le)
  rw [atHeight_re, atHeight_im] at him
  cases sign <;>
    simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
      abs_neg, abs_of_nonneg hvpos] at him <;>
    simp only [signedPhase, lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
    have hle := (abs_le.mp him).1 <;> have hge := (abs_le.mp him).2 <;> nlinarith

/-- Every retained later phase is below the owning phase at positive
height, by the actual angular gap and ordered real rates. -/
private theorem signedPhase_le_owning (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) (hvpos : 0 ≤ v) (herror : geometry.error.value u ≤ 1) :
    signedPhase geometry sign j l u v ≤ signedPhase geometry sign j j u v := by
  rcases lt_or_eq_of_le hjl with hjl | rfl
  · have hgap := geometry.angular_gap sign j j l (atHeight sign u v) le_rfl hjl hv
    have hstart : (geometry.room sign j).start < u := by simpa only [atHeight_re] using hv.1
    have hrate := geometry.real_rate_order sign j j l u hstart hjl
    have hpay := mul_le_mul_of_nonneg_right herror
      (mul_nonneg hvpos (sub_nonneg.mpr hrate.le))
    rw [atHeight_re, atHeight_im] at hgap
    cases sign <;>
      simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, Complex.sub_im,
        one_mul, neg_one_mul, abs_neg, abs_of_nonneg hvpos] at hgap <;>
      simp only [signedPhase, lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
      have hle := (abs_le.mp hgap).1 <;> have hge := (abs_le.mp hgap).2 <;> nlinarith
  · exact le_rfl

/-- All retained later cosines have the owning good-contour lower bound
at positive height below that contour. -/
private theorem cosine_ge_good_of_below (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) (hjl : j ≤ l)
    (hheight : 0 ≤ signedHeight sign z)
    (hgood : signedHeight sign z ≤ (geometry.room sign j).good z.re)
    (herror : geometry.error.value z.re < 1) :
    geometry.epsilon j / P.rate j z.re ≤
      Real.cos (((geometry.determination sign j).logarithm l z).im) := by
  let v := signedHeight sign z
  have hv : atHeight sign z.re v ∈ (geometry.room sign j).domain := by
    simpa only [v, atHeight_signedHeight] using hz
  have hgoodmem := good_height_mem_band (geometry.room sign j) hz.1
  have hmono := (signedPhase_strictMonoOn geometry hz.1 (le_refl j) herror).monotoneOn
  have hphasegood := geometry.good_phase sign j z.re hz.1
  have hlow := signedPhase_nonnegative geometry hv hjl hheight herror.le
  have hown := signedPhase_le_owning geometry hv hjl hheight herror.le
  have htop := hmono ((atHeight_mem_band_iff _ _ _).mp hv).2
    ((atHeight_mem_band_iff _ _ _).mp hgoodmem).2 hgood
  have hbound : signedPhase geometry sign j l z.re v ≤
      signedPhase geometry sign j j z.re ((geometry.room sign j).good z.re) := hown.trans htop
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hlow
    (hphasegood.2.le.trans (by linarith [Real.pi_pos])) hbound
  have hgoodcos := geometry.good_equation sign j z.re hz.1
  cases sign <;> simpa [signedPhase, lateralSign, v, atHeight_signedHeight, hgoodcos] using hcos

theorem terminal_cutoff_leading_at_or_after_band {r j child : Fin m}
    (hchild : 0 < F.coefficient r child)
    (hbefore : ∀ l, l < j → F.coefficient r l = 0) : j ≤ child := by
  by_contra h
  have hz := hbefore child (lt_of_not_ge h)
  linarith

/-- A dependent equation retains its actual real background and every
coefficient after taking real parts. -/
private theorem dependent_real_equation {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) (hr : r ∉ Set.range F.freeNode) :
    ((geometry.determination sign j).logarithm r z).re =
      (∑ l, F.coefficient r l * ((geometry.determination sign j).scale l z).re) +
        ((geometry.determination sign j).background z r).re := by
  have heq := (geometry.determination sign j).dependency_identity z
    (geometry.domain_inside sign j hz) r hr
  simpa [BandDetermination.scale] using congrArg Complex.re heq

/-- The retained buffer pays for an actual secondary cosine by a fixed
polynomial, with the angular real-part error kept explicitly. -/
private theorem retained_cosine_lower_bound {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j l : Fin m} {z : ℂ}
    (hjl : j ≤ l) (hz : z ∈ (geometry.room sign j).domain) :
    Real.exp (-geometry.error.value z.re) / (1 + P.referenceLog l z.re) ^ geometry.bufferPower ≤
      Real.cos (((geometry.determination sign j).logarithm l z).im) := by
  let f := (geometry.determination sign j).logarithm l z
  let d := (1 + P.referenceLog l z.re) ^ geometry.bufferPower
  have hpositive := geometry.reference_positive sign j l z.re hz.1
  have hd : 0 < d := pow_pos (by linarith) _
  have hbuffer := geometry.retained_buffer sign j l z hjl hz
  change Real.exp (P.referenceLog l z.re) / d ≤ (Complex.exp f).re at hbuffer
  rw [Complex.exp_re] at hbuffer
  have hreal := (abs_le.mp (geometry.angular_real sign j l z hjl hz)).2
  have hexp : Real.exp (f.re - geometry.error.value z.re) ≤ Real.exp (P.referenceLog l z.re) :=
    Real.exp_le_exp.mpr (by dsimp only [f]; linarith)
  have hbound : Real.exp (f.re - geometry.error.value z.re) / d ≤
      Real.exp f.re * Real.cos f.im :=
    (div_le_div_of_nonneg_right hexp hd.le).trans hbuffer
  have hproduct : Real.exp f.re * (Real.exp (-geometry.error.value z.re) / d) ≤
      Real.exp f.re * Real.cos f.im := by
    rw [← mul_div_assoc, ← Real.exp_add]
    simpa only [sub_eq_add_neg] using hbound
  exact (mul_le_mul_iff_right₀ (Real.exp_pos f.re)).mp hproduct

/-- A finite imaginary Taylor polynomial is bounded by its common reference
jet bound times its number of terms on an angular interval of radius one. -/
private theorem norm_realTaylor_le {N : ℕ} {reference : ℝ → ℂ} {u v M : ℝ}
    (hv : |v| ≤ 1) (hjet : ∀ h, h ≤ N → ‖realJet h reference u‖ ≤ M) :
    ‖realTaylor N reference u v‖ ≤ (N + 1 : ℝ) * M := by
  unfold realTaylor
  calc
    ‖∑ h ∈ Finset.range (N + 1),
        (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference u‖ ≤
      ∑ h ∈ Finset.range (N + 1),
        ‖(Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference u‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _h ∈ Finset.range (N + 1), M := by
      apply Finset.sum_le_sum
      intro h hh
      have hfac : (1 : ℝ) ≤ h.factorial := by
        exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos h)
      have hpow : |v| ^ h ≤ 1 := pow_le_one₀ (abs_nonneg v) hv
      have hcoeff : |v| ^ h / (h.factorial : ℝ) ≤ 1 :=
        (div_le_one (zero_lt_one.trans_le hfac)).mpr (hpow.trans hfac)
      have hj := hjet h (by have := Finset.mem_range.mp hh; omega)
      simpa only [norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, norm_natCast, one_mul] using
        (mul_le_mul hcoeff hj (norm_nonneg _) zero_le_one)
    _ = (N + 1 : ℝ) * M := by simp

private theorem controlled_background_reference_jet_bound (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (j r : Fin m) {a : ℕ} (ha : a ≤ R.taylorOrder + 1)
    {u : ℝ} (hu : (A.test i).geometry.commonStart < u) :
    ‖realJet a (A.backgroundControl i sign j r).reference u‖ ≤ A.commonBound := by
  let root : Fin m := ⟨0, by have := j.isLt; omega⟩
  have hrootstart : ((A.test i).geometry.room sign root).start < u := by
    rw [(A.test i).geometry.common_start]; exact hu
  have hroot := (A.test i).geometry.root_ray root rfl sign u hrootstart
  have hdomain := A.background_domain i sign root r ⟨hroot, (A.test i).cut_le_re_of_mem_room hroot⟩
  have heq : (A.backgroundControl i sign j r).reference =
      (A.backgroundControl i sign root r).reference := by
    funext v
    rw [A.background_reference, A.background_reference]
  rw [heq]
  exact ((A.backgroundControl i sign root r).real_jet_bound a ha u ⟨0, by simpa using hdomain⟩).trans
    (A.background_bound i sign root r)

/-- The actual current background has a common bound on every band at
angular height at most one, including bands that omit the real ray. -/
private theorem controlled_background_norm_le (A : ControlledPacketTests F b R ι)
    {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (him : |z.im| ≤ 1) :
    ‖((A.test i).geometry.determination sign j).background z r‖ ≤
      (R.taylorOrder + 2 : ℝ) * A.commonBound := by
  let B := A.backgroundControl i sign j r
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hdom : z ∈ B.domain := A.background_domain i sign j r ⟨hz, (A.test i).cut_le_re_of_mem_room hz⟩
  have hsplit : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    apply Complex.ext <;> simp
  have hcomparison := B.comparison 0 (Nat.zero_le _) z.re z.im (by rwa [hsplit])
  have herror : ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
      B.constant * |z.im| ^ (R.taylorOrder + 1) := by
    simpa only [realJet, Function.iterate_zero, id_eq, Nat.sub_zero, hsplit] using hcomparison
  have hpow : |z.im| ^ (R.taylorOrder + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) him
  have herrbound : ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
      A.commonBound := by
    exact herror.trans ((mul_le_mul_of_nonneg_left hpow B.constant_positive.le).trans
      (by simpa only [mul_one] using A.background_bound i sign j r))
  have htaylor : ‖realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
      (R.taylorOrder + 1 : ℝ) * A.commonBound :=
    norm_realTaylor_le him (fun h hh => controlled_background_reference_jet_bound A
      i sign j r (by omega) hstart)
  have hvalue : B.value z = ((A.test i).geometry.determination sign j).background z r :=
    A.background_value i sign j r hz
  rw [← hvalue]
  change ‖B.value z‖ ≤ _
  calc
    ‖B.value z‖ ≤ ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ +
        ‖realTaylor R.taylorOrder B.reference z.re z.im‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (B.value z - realTaylor R.taylorOrder B.reference z.re z.im)
          (realTaylor R.taylorOrder B.reference z.re z.im)
    _ ≤ A.commonBound + (R.taylorOrder + 1 : ℝ) * A.commonBound :=
      add_le_add herrbound htaylor
    _ = (R.taylorOrder + 2 : ℝ) * A.commonBound := by ring

/-- A positive leading coefficient converts an inward buffer into a lower
bound for the whole signed affine sum. -/
private theorem affine_sum_ge_inward_buffer {m : ℕ} (a x : Fin m → ℝ) (j : Fin m)
    {W B : ℝ} (ha : 0 ≤ a j) (hbefore : ∀ l, l < j → a l = 0)
    (hx : ∀ l, j < l → 0 ≤ x l)
    (hlater : ∀ l, j < l → -(a j * W) ≤ a l)
    (hbuffer : W * (∑ l ∈ Finset.univ.filter (j < ·), x l) + B ≤ x j) :
    a j * B ≤ ∑ l, a l * x l := by
  classical
  have hsplit : (∑ l, a l * x l) =
      a j * x j + ∑ l ∈ Finset.univ.filter (j < ·), a l * x l := by
    have hpoint (l : Fin m) : a l * x l =
        (if l = j then a j * x j else 0) + (if j < l then a l * x l else 0) := by
      rcases lt_trichotomy l j with h | h | h
      · simp [hbefore l h, ne_of_lt h, not_lt_of_gt h]
      · simp [h]
      · simp [ne_of_gt h, h]
    calc
      (∑ l, a l * x l) = ∑ l,
          ((if l = j then a j * x j else 0) + (if j < l then a l * x l else 0)) :=
        Finset.sum_congr rfl (fun l _ => hpoint l)
      _ = a j * x j + ∑ l ∈ Finset.univ.filter (j < ·), a l * x l := by
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_filter]
  calc
    a j * B ≤ a j * (x j - W * ∑ l ∈ Finset.univ.filter (j < ·), x l) :=
      mul_le_mul_of_nonneg_left (by linarith) ha
    _ = a j * x j + ∑ l ∈ Finset.univ.filter (j < ·), -(a j * W) * x l := by
      rw [← Finset.mul_sum]; ring
    _ ≤ a j * x j + ∑ l ∈ Finset.univ.filter (j < ·), a l * x l := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro l hl
      exact mul_le_mul_of_nonneg_right (hlater l (Finset.mem_filter.mp hl).2)
        (hx l (Finset.mem_filter.mp hl).2)
    _ = ∑ l, a l * x l := hsplit.symm

private theorem dependent_log_ge_owning_buffer (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hside : signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re)
    (him : |z.im| ≤ 1) (hr : r ∉ Set.range F.freeNode) (hrj : r < j)
    (hpositive : 0 < F.coefficient r j)
    (hbefore : ∀ l, l < j → F.coefficient r l = 0) :
    F.coefficient r j *
        ((A.test i).path.scale j z.re /
          ((A.test i).geometry.constant * Real.rpow
            ((A.test i).path.referenceLog j z.re)
            ((A.test i).geometry.sidePower + 1))) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  classical
  let geometry := (A.test i).geometry
  let x : Fin m → ℝ := fun l => ((geometry.determination sign j).scale l z).re
  have hx (l : Fin m) (hjl : j ≤ l) : 0 ≤ x l := by
    have hbuf := geometry.retained_buffer sign j l z hjl hz
    have hf := geometry.reference_positive sign j l z.re hz.1
    have hnonneg : 0 ≤ (A.test i).path.scale l z.re /
        (1 + (A.test i).path.referenceLog l z.re) ^ geometry.bufferPower :=
      div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    exact hnonneg.trans hbuf
  have hweight := Q.leading_buffer i r j hr hrj hpositive hbefore
  have hlater (l : Fin m) (_hjl : j < l) :
      -(F.coefficient r j * geometry.sideWeight) ≤ F.coefficient r l := by
    have hsum : |F.coefficient r l| ≤ ∑ t, |F.coefficient r t| :=
      Finset.single_le_sum (fun t _ => abs_nonneg (F.coefficient r t)) (Finset.mem_univ l)
    have htotal : 0 ≤ ∑ t, |F.coefficient r t| := Finset.sum_nonneg fun t _ => abs_nonneg _
    have hneg := neg_abs_le (F.coefficient r l)
    dsimp only [geometry] at *
    nlinarith
  have hsum := affine_sum_ge_inward_buffer (F.coefficient r) x j hpositive.le hbefore
    (fun l hl => hx l hl.le) hlater (geometry.inward_buffer sign j z hz hside)
  have hbackground := controlled_background_norm_le A (r := r) hz him
  have hbound : -((R.taylorOrder + 2 : ℝ) * A.commonBound) ≤
      ((geometry.determination sign j).background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  rw [dependent_real_equation (A.test i).geometry hz hr]
  change _ ≤ ∑ l, F.coefficient r l * x l +
    ((geometry.determination sign j).background z r).re
  linarith

private theorem affine_sum_ge_half_leading {m : ℕ} (a x : Fin m → ℝ) (child : Fin m)
    {δ : ℝ} (hδ : 0 ≤ δ) (hbefore : ∀ l, l < child → a l = 0)
    (hx : ∀ l, child ≤ l → 0 ≤ x l)
    (hratio : ∀ l, child < l → x l ≤ δ * x child)
    (hsmall : δ * (∑ l, |a l|) ≤ a child / 2) :
    a child / 2 * x child ≤ ∑ l, a l * x l := by
  classical
  have hc := hx child le_rfl
  have hδx : 0 ≤ δ * x child := mul_nonneg hδ hc
  have hterm (l : Fin m) :
      -(δ * x child) * |a l| + (if l = child then a child * x child else 0) ≤
        a l * x l := by
    rcases lt_trichotomy l child with hl | hl | hl
    · simp [hbefore l hl, ne_of_lt hl]
    · subst l
      have hnonpos : -(δ * x child) * |a child| ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδx) (abs_nonneg _)
      simp only [ite_true]
      linarith
    · have hfirst := mul_le_mul_of_nonneg_right (neg_abs_le (a l)) (hx l hl.le)
      have hsecond := mul_le_mul_of_nonpos_left (hratio l hl)
        (neg_nonpos.mpr (abs_nonneg (a l)))
      simp only [ne_of_gt hl, ite_false, add_zero]
      nlinarith
  have hsum := Finset.sum_le_sum (fun l (_hl : l ∈ (Finset.univ : Finset (Fin m))) => hterm l)
  have hnormalized : a child * x child - δ * (∑ l, |a l|) * x child ≤
      ∑ l, a l * x l := by
    calc
      _ = -(δ * x child) * (∑ l, |a l|) + a child * x child := by ring
      _ ≤ _ := by
        simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true] using hsum
  have hpay := mul_le_mul_of_nonneg_right hsmall hc
  linarith

/-- A fixed finite coefficient array admits a positive common tail-error
tolerance for every one of its positive leading coefficients. -/
private theorem exists_coefficient_tail_tolerance {m : ℕ} (a : Fin m → Fin m → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r child, 0 < a r child →
      δ * (∑ l, |a r l|) ≤ a r child / 2 := by
  classical
  let f : Fin m × Fin m → ℝ := fun t =>
    if 0 < a t.1 t.2 then a t.1 t.2 / (2 * (1 + ∑ l, |a t.1 l|)) else 1
  have hf (t : Fin m × Fin m) : 0 < f t := by
    dsimp only [f]
    split_ifs with h
    · apply div_pos h
      positivity
    · exact zero_lt_one
  have hfinite (s : Finset (Fin m × Fin m)) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ s, δ ≤ f t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert t s _ ih =>
      obtain ⟨δ, hδ, hb⟩ := ih
      refine ⟨min (f t) δ, lt_min (hf t) hδ, ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hb v hv)
  obtain ⟨δ, hδ, hb⟩ := hfinite Finset.univ
  refine ⟨δ, hδ, ?_⟩
  intro r child hpositive
  have hbound := hb (r, child) (Finset.mem_univ _)
  simp only [f, hpositive, ite_true] at hbound
  have hsum : 0 ≤ ∑ l, |a r l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hden : 0 < 2 * (1 + ∑ l, |a r l|) := by positivity
  have hmul := (le_div_iff₀ hden).mp hbound
  nlinarith

private theorem cutoff_log_ge_later_fringe {i : ι} {sign : Bool} {j r child : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).fringe) (him : |z.im| ≤ 1)
    (hr : r ∉ Set.range F.freeNode) (hjchild : j < child)
    (hpositive : 0 < F.coefficient r child)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0)
    (hsmall : (A.test i).geometry.error.value z.re * (∑ l, |F.coefficient r l|) ≤
      F.coefficient r child / 2) :
    F.coefficient r child / 2 *
        ((A.test i).path.scale child z.re /
          (1 + (A.test i).path.referenceLog child z.re) ^ (A.test i).geometry.bufferPower) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  let geometry := (A.test i).geometry
  let x : Fin m → ℝ := fun l => ((geometry.determination sign j).scale l z).re
  have hx (l : Fin m) (hjl : j ≤ l) : 0 ≤ x l := by
    have hbuf := geometry.retained_buffer sign j l z hjl hz.1
    have hf := geometry.reference_positive sign j l z.re hz.1.1
    have hnonneg : 0 ≤ (A.test i).path.scale l z.re /
        (1 + (A.test i).path.referenceLog l z.re) ^ geometry.bufferPower :=
      div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    exact hnonneg.trans hbuf
  have hsum := affine_sum_ge_half_leading (F.coefficient r) x child
    (geometry.error.nonnegative _) hbefore (fun l hl => hx l (hjchild.le.trans hl))
    (fun l hl => geometry.later_ratio sign j child l z hjchild hl hz) hsmall
  have hbuffer := mul_le_mul_of_nonneg_left
    (geometry.retained_buffer sign j child z hjchild.le hz.1) (by positivity : 0 ≤ F.coefficient r child / 2)
  have hbackground := controlled_background_norm_le A (r := r) hz.1 him
  have hbound : -((R.taylorOrder + 2 : ℝ) * A.commonBound) ≤
      ((geometry.determination sign j).background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  rw [dependent_real_equation (A.test i).geometry hz.1 hr]
  change _ ≤ ∑ l, F.coefficient r l * x l + ((geometry.determination sign j).background z r).re
  linarith

private theorem cosine_le_add_gap_speed (geometry : AngularGeometry P) {sign : Bool}
    {j child l : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain)
    (hjchild : j ≤ child) (hchildl : child < l) (herror : geometry.error.value z.re ≤ 1) :
    Real.cos (((geometry.determination sign j).logarithm l z).im) ≤
      Real.cos (((geometry.determination sign j).logarithm child z).im) +
        2 * |z.im| * (P.rate child z.re - P.rate l z.re) := by
  let a := ((geometry.determination sign j).logarithm child z).im
  let b := ((geometry.determination sign j).logarithm l z).im
  let d := P.rate child z.re - P.rate l z.re
  have hd : 0 ≤ d := sub_nonneg.mpr (geometry.real_rate_order sign j child l z.re hz.1 hchildl).le
  have hgap := geometry.angular_gap sign j child l z hjchild hchildl hz
  change |a - b - z.im * d| ≤ geometry.error.value z.re * |z.im| * d at hgap
  have hpay := mul_le_mul_of_nonneg_right herror (mul_nonneg (abs_nonneg z.im) hd)
  have htriangle : |a - b| ≤ |a - b - z.im * d| + |z.im * d| := by
    simpa only [sub_add_cancel] using abs_add_le (a - b - z.im * d) (z.im * d)
  rw [abs_mul, abs_of_nonneg hd] at htriangle
  have hdiff : |b - a| ≤ 2 * |z.im| * d := by
    rw [abs_sub_comm]
    nlinarith
  have hcos := (le_abs_self (Real.cos b - Real.cos a)).trans
    ((Real.abs_cos_sub_cos_le b a).trans hdiff)
  change Real.cos b ≤ Real.cos a + 2 * |z.im| * d
  linarith

/-- Below good, angular width and the positive retained cosine turn the
cosine loss into a multiplicative gap-speed factor. -/
private theorem cosine_le_mul_gap_speed_of_below (geometry : AngularGeometry P) {sign : Bool}
    {j child l : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain)
    (hjchild : j ≤ child) (hchildl : child < l)
    (hheight : 0 ≤ signedHeight sign z)
    (hgood : signedHeight sign z ≤ (geometry.room sign j).good z.re)
    (herror : geometry.error.value z.re < 1) :
    Real.cos (((geometry.determination sign j).logarithm l z).im) ≤
      (1 + (2 * geometry.constant / geometry.epsilon j) *
        (P.rate child z.re - P.rate l z.re)) *
          Real.cos (((geometry.determination sign j).logarithm child z).im) := by
  let c := Real.cos (((geometry.determination sign j).logarithm child z).im)
  let d := P.rate child z.re - P.rate l z.re
  have hd : 0 ≤ d := sub_nonneg.mpr (geometry.real_rate_order sign j child l z.re hz.1 hchildl).le
  have heps := geometry.epsilon_positive j
  have hlower := cosine_ge_good_of_below geometry hz hjchild hheight hgood herror
  have hwidth := geometry.angular_width sign j z hz
  have hbase : |z.im| * geometry.epsilon j ≤ geometry.constant * c := by
    calc
      _ ≤ (geometry.constant / P.rate j z.re) * geometry.epsilon j :=
        mul_le_mul_of_nonneg_right hwidth heps.le
      _ = geometry.constant * (geometry.epsilon j / P.rate j z.re) := by ring
      _ ≤ geometry.constant * c := mul_le_mul_of_nonneg_left hlower geometry.constant_positive.le
  have hpaid : 2 * |z.im| * d ≤ (2 * geometry.constant / geometry.epsilon j * d) * c := by
    calc
      _ = |z.im| * (2 * d) := by ring
      _ ≤ (geometry.constant * c / geometry.epsilon j) * (2 * d) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ heps).mpr hbase) (by positivity)
      _ = _ := by ring
  have hcos := cosine_le_add_gap_speed geometry hz hjchild hchildl herror.le
  change _ ≤ (1 + 2 * geometry.constant / geometry.epsilon j * d) * c
  dsimp only [c, d] at hpaid ⊢
  nlinarith

/-- The actual later real part has an exponential real-gap factor and only
a polynomial gap-speed loss on the full region below good. -/
private theorem realPart_le_mul_gap_factor_of_below (geometry : AngularGeometry P) {sign : Bool}
    {j child l : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain)
    (hjchild : j ≤ child) (hchildl : child < l)
    (hheight : 0 ≤ signedHeight sign z)
    (hgood : signedHeight sign z ≤ (geometry.room sign j).good z.re)
    (herror : geometry.error.value z.re < 1) :
    ((geometry.determination sign j).scale l z).re ≤
      Real.exp (-(P.referenceLog child z.re - P.referenceLog l z.re) +
        2 * geometry.error.value z.re) *
      (1 + (2 * geometry.constant / geometry.epsilon j) *
        (P.rate child z.re - P.rate l z.re)) *
      ((geometry.determination sign j).scale child z).re := by
  let a := (geometry.determination sign j).logarithm l z
  let b := (geometry.determination sign j).logarithm child z
  let D := -(P.referenceLog child z.re - P.referenceLog l z.re) + 2 * geometry.error.value z.re
  let K := 1 + (2 * geometry.constant / geometry.epsilon j) *
    (P.rate child z.re - P.rate l z.re)
  have hl := abs_le.mp (geometry.angular_real sign j l z (hjchild.trans hchildl.le) hz)
  have hc := abs_le.mp (geometry.angular_real sign j child z hjchild hz)
  have hreal : a.re ≤ D + b.re := by dsimp only [a, b, D]; linarith
  have hexp : Real.exp a.re ≤ Real.exp D * Real.exp b.re := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hreal
  have hcos := cosine_le_mul_gap_speed_of_below geometry hz hjchild hchildl hheight hgood herror
  have hlow := cosine_ge_good_of_below geometry hz hjchild hheight hgood herror
  have hrate := geometry.rates_positive sign j z.re hz.1
  have hcospos : 0 ≤ Real.cos b.im :=
    (div_pos (geometry.epsilon_positive j) hrate).le.trans hlow
  have hgap := geometry.real_rate_order sign j child l z.re hz.1 hchildl
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact add_nonneg zero_le_one (mul_nonneg
      (div_nonneg (mul_nonneg (by norm_num) geometry.constant_positive.le)
        (geometry.epsilon_positive j).le) (sub_nonneg.mpr hgap.le))
  change (Complex.exp a).re ≤ Real.exp D * K * (Complex.exp b).re
  rw [Complex.exp_re, Complex.exp_re]
  calc
    Real.exp a.re * Real.cos a.im ≤ Real.exp a.re * (K * Real.cos b.im) :=
      mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
    _ ≤ (Real.exp D * Real.exp b.re) * (K * Real.cos b.im) :=
      mul_le_mul_of_nonneg_right hexp (mul_nonneg hK hcospos)
    _ = _ := by ring

private theorem exists_exp_gap_polynomial_small (D K : ℝ) (N : ℕ) {δ : ℝ}
    (hD : 0 < D) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ g r : ℝ, T ≤ g →
      r ≤ D * g * (1 + Real.log g) ^ N →
      Real.exp (-g + 2) * (1 + K * r) ≤ δ := by
  let M := Real.exp 2 * (1 + K * D)
  have hM : 0 < M := mul_pos (Real.exp_pos _) (by nlinarith)
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop (N + 1)
    (show (0 : ℝ) < 1 by norm_num)).const_mul_left M).bound hδ
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpoly
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro g r hg hrate
  have hg1 : 1 ≤ g := (le_max_left _ _).trans hg
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  have hlog0 := Real.log_nonneg hg1
  have hlogle := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hg1)
  have hpow : (1 + Real.log g) ^ N ≤ g ^ N :=
    pow_le_pow_left₀ (by linarith) (by linarith) N
  have hrate' : r ≤ D * g ^ (N + 1) := by
    calc
      _ ≤ D * g * (1 + Real.log g) ^ N := hrate
      _ ≤ D * g * g ^ N := mul_le_mul_of_nonneg_left hpow (mul_nonneg hD.le hg0)
      _ = _ := by rw [pow_succ]; ring
  have hpower : 1 ≤ g ^ (N + 1) := one_le_pow₀ hg1
  have hinside : 1 + K * r ≤ (1 + K * D) * g ^ (N + 1) := by
    have hpay := mul_le_mul_of_nonneg_left hrate' hK
    nlinarith
  have hnum : Real.exp 2 * (1 + K * r) ≤ M * g ^ (N + 1) := by
    simpa only [M, mul_assoc] using
      mul_le_mul_of_nonneg_left hinside (Real.exp_pos 2).le
  have hb := hT g ((le_max_right _ _).trans hg)
  rw [Real.norm_of_nonneg (mul_nonneg hM.le (pow_nonneg hg0 _)),
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hb
  calc
    Real.exp (-g + 2) * (1 + K * r) = (Real.exp 2 * (1 + K * r)) / Real.exp g := by
      rw [show -g + 2 = 2 - g by ring, Real.exp_sub]
      ring
    _ ≤ (M * g ^ (N + 1)) / Real.exp g := div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
    _ ≤ δ := (div_le_iff₀ (Real.exp_pos _)).mpr hb

private theorem dependent_log_ge_half_buffer_of_tail
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b R ι)
    {i : ι} {sign : Bool} {j r child : Fin m} {z : ℂ} {δ : ℝ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (him : |z.im| ≤ 1)
    (hr : r ∉ Set.range F.freeNode) (hjchild : j ≤ child)
    (hpositive : 0 < F.coefficient r child)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0) (hδ : 0 ≤ δ)
    (hsmall : δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (htail : ∀ l, child < l →
      (((A.test i).geometry.determination sign j).scale l z).re ≤
        δ * (((A.test i).geometry.determination sign j).scale child z).re) :
    F.coefficient r child / 2 *
        ((A.test i).path.scale child z.re /
          (1 + (A.test i).path.referenceLog child z.re) ^ (A.test i).geometry.bufferPower) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  let geometry := (A.test i).geometry
  let x : Fin m → ℝ := fun l => ((geometry.determination sign j).scale l z).re
  have hx (l : Fin m) (hjl : j ≤ l) : 0 ≤ x l := by
    have hbuf := geometry.retained_buffer sign j l z hjl hz
    have hf := geometry.reference_positive sign j l z.re hz.1
    have hnonneg : 0 ≤ (A.test i).path.scale l z.re /
        (1 + (A.test i).path.referenceLog l z.re) ^ geometry.bufferPower :=
      div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    exact hnonneg.trans hbuf
  have hsum := affine_sum_ge_half_leading (F.coefficient r) x child hδ hbefore
    (fun l hl => hx l (hjchild.trans hl)) htail hsmall
  have hbuffer := mul_le_mul_of_nonneg_left (geometry.retained_buffer sign j child z hjchild hz)
    (by positivity : 0 ≤ F.coefficient r child / 2)
  have hbackground := controlled_background_norm_le A (r := r) hz him
  have hbound : -((R.taylorOrder + 2 : ℝ) * A.commonBound) ≤
      ((geometry.determination sign j).background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  rw [dependent_real_equation (A.test i).geometry hz hr]
  change _ ≤ ∑ l, F.coefficient r l * x l + ((geometry.determination sign j).background z r).re
  linarith

/-- The inward-side buffer dominates one common polynomial denominator. -/
private theorem common_buffer_le_owning {a f C D K : ℝ} (N : ℕ)
    (ha : 0 ≤ a) (hf : 1 ≤ f) (hC : 0 < C) (hD : 0 < D) (hCD : C ≤ D) (hK : K ≤ 4) :
    (a * Real.exp f) / (2 * (D + 1) * (1 + f) ^ (N + 5)) ≤
      a * (Real.exp f / (C * Real.rpow f (K + 1))) := by
  have hf0 : 0 < f := zero_lt_one.trans_le hf
  have hpower : Real.rpow f (K + 1) ≤ (1 + f) ^ (N + 5) := by
    calc
      _ ≤ Real.rpow f (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hf (by linarith)
      _ = f ^ 5 := by norm_num
      _ ≤ (1 + f) ^ 5 := pow_le_pow_left₀ hf0.le (by linarith) _
      _ ≤ (1 + f) ^ (N + 5) := pow_le_pow_right₀ (by linarith) (by omega)
  have hden : C * Real.rpow f (K + 1) ≤ 2 * (D + 1) * (1 + f) ^ (N + 5) :=
    mul_le_mul (by linarith) hpower (Real.rpow_pos_of_pos hf0 _).le (by linarith)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg ha (Real.exp_pos _).le)
    (mul_pos hC (Real.rpow_pos_of_pos hf0 _)) hden

/-- The later-child buffer dominates the same common denominator. -/
private theorem common_buffer_le_later {a f D : ℝ} {B N : ℕ}
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hD : 0 < D) (hB : B ≤ N) :
    (a * Real.exp f) / (2 * (D + 1) * (1 + f) ^ (N + 5)) ≤
      a / 2 * (Real.exp f / (1 + f) ^ B) := by
  have hpow : (1 + f) ^ B ≤ (1 + f) ^ (N + 5) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hden : 2 * (1 + f) ^ B ≤ 2 * (D + 1) * (1 + f) ^ (N + 5) :=
    mul_le_mul (by linarith) hpow (pow_nonneg (by linarith) _) (by linarith)
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_left (mul_nonneg ha (Real.exp_pos _).le)
    (mul_pos (by norm_num) (pow_pos (by linarith) _)) hden

private theorem controlled_referenceBackground_abs_le (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (j r : Fin m) {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) :
    |(A.test i).path.referenceBackground u r| ≤ A.commonBound := by
  have h := controlled_background_reference_jet_bound A i sign j r
    (a := 0) (Nat.zero_le _) hu
  simpa only [realJet, Function.iterate_zero, id_eq, A.background_reference,
    Complex.norm_real, Real.norm_eq_abs] using h

/-- A real dependent logarithm is bounded above by the absolute coefficient
sum times its leading exponential, plus the common reference background. -/
private theorem dependent_referenceLog_le_exp_leading (A : ControlledPacketTests F b R ι)
    {i : ι} {sign : Bool} {j r child : Fin m} {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u)
    (hr : r ∉ Set.range F.freeNode)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0)
    (horder : Antitone (fun l => (A.test i).path.referenceLog l u)) :
    (A.test i).path.referenceLog r u ≤
      (∑ l, |F.coefficient r l|) * Real.exp ((A.test i).path.referenceLog child u) +
        A.commonBound := by
  have hstart := (A.test i).geometry.path_start.trans_lt hu
  have hbackground := controlled_referenceBackground_abs_le A i sign j r hu
  have hsum : (∑ l, F.coefficient r l * Real.exp ((A.test i).path.referenceLog l u)) ≤
      (∑ l, |F.coefficient r l|) * Real.exp ((A.test i).path.referenceLog child u) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    by_cases hl : l < child
    · rw [hbefore l hl]
      simp
    · calc
        _ ≤ |F.coefficient r l| * Real.exp ((A.test i).path.referenceLog l u) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |F.coefficient r l| * Real.exp ((A.test i).path.referenceLog child u) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (horder (le_of_not_gt hl)))
            (abs_nonneg _)
  rw [(A.test i).path.dependent_agreement r u hstart hr]
  exact add_le_add hsum ((le_abs_self _).trans hbackground)

/-- One constant from the fixed coefficient array and background bound pays
for every later reference logarithm, even before the leading child. -/
private theorem exists_secondary_reference_log_bound (A : ControlledPacketTests F b R ι) :
    ∃ K : ℝ, 1 < K ∧ ∀ (i : ι) (r child l : Fin m) (u : ℝ),
      (A.test i).geometry.commonStart < u → r ∉ Set.range F.freeNode → r ≤ l →
      (∀ t, t < child → F.coefficient r t = 0) →
      Antitone (fun t => (A.test i).path.referenceLog t u) →
      Real.log (1 + (A.test i).path.referenceLog l u) ≤
        (A.test i).path.referenceLog child u + Real.log K := by
  let S : ℝ := ∑ r, ∑ t, |F.coefficient r t|
  have hS : 0 ≤ S := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun t _ => abs_nonneg _
  let K := 1 + S + A.commonBound
  have hK : 1 < K := by dsimp only [K]; linarith [A.commonBound_positive]
  refine ⟨K, hK, ?_⟩
  intro i r child l u hu hr hrl hbefore horder
  have hroom : ((A.test i).geometry.room true l).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hchild := (A.test i).geometry.reference_positive true l child u hroom
  have hl := (A.test i).geometry.reference_positive true l l u hroom
  have hexp : 1 ≤ Real.exp ((A.test i).path.referenceLog child u) :=
    Real.one_le_exp (by linarith)
  have hrow : (∑ t, |F.coefficient r t|) ≤ S :=
    Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun t _ =>
      abs_nonneg (F.coefficient s t)) (Finset.mem_univ r)
  have hreference := dependent_referenceLog_le_exp_leading A (j := l) (sign := true)
    hu hr hbefore horder
  have hupper : 1 + (A.test i).path.referenceLog l u ≤
      K * Real.exp ((A.test i).path.referenceLog child u) := by
    have hcoeff := mul_le_mul_of_nonneg_right hrow (Real.exp_pos
      ((A.test i).path.referenceLog child u)).le
    have hconstant := mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ 1 + A.commonBound by linarith [A.commonBound_positive])
    have hlr := horder hrl
    dsimp only [K]
    nlinarith
  calc
    _ ≤ Real.log (K * Real.exp ((A.test i).path.referenceLog child u)) :=
      Real.log_le_log (by linarith) hupper
    _ = (A.test i).path.referenceLog child u + Real.log K := by
      rw [Real.log_mul (by linarith : K ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
      ring

private theorem retained_cosine_ge_exp_leading (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {j child l : Fin m} {z : ℂ} {K : ℝ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hjl : j ≤ l)
    (herr : (A.test i).geometry.error.value z.re ≤ 1)
    (hlog : Real.log (1 + (A.test i).path.referenceLog l z.re) ≤
      (A.test i).path.referenceLog child z.re + Real.log K) :
    Real.exp (-1 - (Q.bufferPower : ℝ) *
        ((A.test i).path.referenceLog child z.re + Real.log K)) ≤
      Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) := by
  have hl := (A.test i).geometry.reference_positive sign j l z.re hz.1
  have hbase : 0 < 1 + (A.test i).path.referenceLog l z.re := by linarith
  have hpower : ((A.test i).geometry.bufferPower : ℝ) *
      Real.log (1 + (A.test i).path.referenceLog l z.re) ≤
      (Q.bufferPower : ℝ) * ((A.test i).path.referenceLog child z.re + Real.log K) :=
    mul_le_mul (by exact_mod_cast Q.buffer_bound i) hlog
      (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _)
  calc
    _ ≤ Real.exp (-(A.test i).geometry.error.value z.re -
        ((A.test i).geometry.bufferPower : ℝ) *
          Real.log (1 + (A.test i).path.referenceLog l z.re)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-(A.test i).geometry.error.value z.re) /
        (1 + (A.test i).path.referenceLog l z.re) ^ (A.test i).geometry.bufferPower := by
      rw [Real.exp_sub, ← Real.log_pow, Real.exp_log (pow_pos hbase _)]
    _ ≤ _ := retained_cosine_lower_bound (A.test i).geometry hjl hz

theorem terminalStopsBelowSide (geometry : AngularGeometry P) {sign : Bool}
    {j : Fin m} {z : ℂ} (hstart : (geometry.room sign j).start < z.re)
    (hstop : signedHeight sign z ≤ (geometry.room sign j).good z.re +
      (geometry.room sign j).collarWidth z.re) :
    signedHeight sign z ≤ (geometry.room sign j).side z.re := by
  have hordered := (geometry.room sign j).ordered z.re hstart
  have hwidth := (geometry.room sign j).side_positive z.re hstart
  linarith

private theorem terminalLogGeSingleChild {i : ι} {sign : Bool} {j r child : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (him : |z.im| ≤ 1)
    (hr : r ∉ Set.range F.freeNode) (hjchild : j ≤ child)
    (hpositive : 0 < F.coefficient r child)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0) (hlater : ∀ l, ¬ child < l) :
    F.coefficient r child * ((A.test i).path.scale child z.re /
        (1 + (A.test i).path.referenceLog child z.re) ^ (A.test i).geometry.bufferPower) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  classical
  let geometry := (A.test i).geometry
  let x : Fin m → ℝ := fun l => ((geometry.determination sign j).scale l z).re
  have hsum : (∑ l, F.coefficient r l * x l) = F.coefficient r child * x child := by
    refine Finset.sum_eq_single_of_mem child (Finset.mem_univ _) ?_
    intro l _hl hne
    rcases lt_trichotomy l child with hlt | heq | hgt
    · rw [hbefore l hlt]
      simp
    · exact absurd heq hne
    · exact absurd hgt (hlater l)
  have hbuffer := mul_le_mul_of_nonneg_left
    (geometry.retained_buffer sign j child z hjchild hz) hpositive.le
  have hbackground := controlled_background_norm_le A (r := r) hz him
  have hbound : -((R.taylorOrder + 2 : ℝ) * A.commonBound) ≤
      ((geometry.determination sign j).background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  rw [dependent_real_equation geometry hz hr]
  change _ ≤ ∑ l, F.coefficient r l * x l +
    ((geometry.determination sign j).background z r).re
  linarith

private theorem terminalLaterRealLe (Q : CoupledQuantitativeControl G) {i : ι} {sign : Bool}
    {j child l : Fin m} {z : ℂ} {δ T eMin : ℝ} (hδ : 0 < δ) (hT1 : 1 ≤ T)
    (heMin : 0 < eMin) (heps : ∀ j, eMin ≤ (A.test i).geometry.epsilon j)
    (hscalar : ∀ g rate : ℝ, T ≤ g →
      rate ≤ A.commonBound * g * (1 + Real.log g) ^ Q.polylogPower →
      Real.exp (-g + 2) * (1 + (2 * A.commonBound / eMin) * rate) ≤ δ)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hjchild : j ≤ child)
    (hchildl : child < l) (hheight : 0 ≤ signedHeight sign z)
    (hgood : signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re)
    (herror : (A.test i).geometry.error.value z.re ≤ 1 / 2)
    (hgap : T ≤ (A.test i).path.referenceLog child z.re -
      (A.test i).path.referenceLog l z.re) :
    (((A.test i).geometry.determination sign j).scale l z).re ≤
      δ * (((A.test i).geometry.determination sign j).scale child z).re := by
  let P := (A.test i).path
  let geometry := (A.test i).geometry
  let g := P.referenceLog child z.re - P.referenceLog l z.re
  let rateGap := P.rate child z.re - P.rate l z.re
  have hg : T ≤ g := hgap
  have hg1 : 1 ≤ g := hT1.trans hg
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  have hlog := Real.log_nonneg hg1
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log g by linarith) (Q.polylog_bound i)
  have hrate := (geometry.real_gap_bounds sign j child l z.re hz.1 hchildl).2
  have hrate' : rateGap ≤ A.commonBound * g * (1 + Real.log g) ^ Q.polylogPower := by
    calc
      _ ≤ geometry.constant * g * (1 + Real.log g) ^ geometry.polylogPower := hrate
      _ ≤ A.commonBound * g * (1 + Real.log g) ^ geometry.polylogPower :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (A.geometry_bound i) hg0)
          (pow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hg0)
  have hscalar := hscalar g rateGap hg hrate'
  have hr0 : 0 ≤ rateGap :=
    sub_nonneg.mpr (geometry.real_rate_order sign j child l z.re hz.1 hchildl).le
  have hej : eMin ≤ geometry.epsilon j := heps j
  have hfactor : 2 * geometry.constant / geometry.epsilon j ≤ 2 * A.commonBound / eMin := by
    calc
      _ ≤ 2 * A.commonBound / geometry.epsilon j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (A.geometry_bound i) (by norm_num))
          (geometry.epsilon_positive j).le
      _ ≤ 2 * A.commonBound / eMin :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) A.commonBound_positive.le) heMin hej
  have herror1 : geometry.error.value z.re < 1 := lt_of_le_of_lt herror (by norm_num)
  have hraw := realPart_le_mul_gap_factor_of_below geometry hz hjchild hchildl hheight hgood herror1
  have hcost : Real.exp (-g + 2 * geometry.error.value z.re) *
      (1 + (2 * geometry.constant / geometry.epsilon j) * rateGap) ≤ δ := by
    calc
      _ ≤ Real.exp (-g + 2) * (1 + (2 * A.commonBound / eMin) * rateGap) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfactor hr0))
          (add_nonneg zero_le_one (mul_nonneg
            (div_nonneg (mul_nonneg (by norm_num) geometry.constant_positive.le)
              (geometry.epsilon_positive j).le) hr0)) (Real.exp_pos _).le
      _ ≤ δ := hscalar
  have hretained := geometry.retained_buffer sign j child z hjchild hz
  have hf := geometry.reference_positive sign j child z.re hz.1
  have hx : 0 ≤ ((geometry.determination sign j).scale child z).re :=
    (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)).trans hretained
  exact hraw.trans (mul_le_mul_of_nonneg_right hcost hx)

theorem terminalCutoffLogLower (Q : CoupledQuantitativeControl G) {δ T coeffMin : ℝ}
    (hδ : 0 < δ) (hcoeffMin : 0 < coeffMin)
    (hcoeffMinLe : ∀ r child, 0 < F.coefficient r child → coeffMin ≤ F.coefficient r child)
    (hcoeff : ∀ r child, 0 < F.coefficient r child →
      δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (htail : ∀ (i : ι) (sign : Bool) (j child l : Fin m) (z : ℂ),
      z ∈ ((A.test i).geometry.room sign j).domain → j ≤ child → child < l →
      0 ≤ signedHeight sign z →
      signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re →
      (A.test i).geometry.error.value z.re ≤ 1 / 2 →
      T ≤ (A.test i).path.referenceLog child z.re - (A.test i).path.referenceLog l z.re →
      (((A.test i).geometry.determination sign j).scale l z).re ≤
        δ * (((A.test i).geometry.determination sign j).scale child z).re)
    {i : ι} {sign : Bool} {j r child : Fin m} {z : ℂ}
    (hband : z ∈ ((A.test i).geometry.room sign j).domain)
    (hsideOr : signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re ∨
      ∀ l, ¬ child < l)
    (him : |z.im| ≤ 1)
    (herror : (A.test i).geometry.error.value z.re ≤ min δ (1 / 2))
    (hgaps : ∀ l, child < l →
      T ≤ (A.test i).path.referenceLog child z.re - (A.test i).path.referenceLog l z.re)
    (hr : r ∉ Set.range F.freeNode) (hrj : r < j) (hjchild : j ≤ child)
    (hpositive : 0 < F.coefficient r child)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0) :
    (coeffMin * (A.test i).path.scale child z.re) /
        (2 * (A.commonBound + 1) *
          (1 + (A.test i).path.referenceLog child z.re) ^ (Q.bufferPower + 5)) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  let geometry := (A.test i).geometry
  have hf := geometry.reference_positive sign j child z.re hband.1
  have hactual : (F.coefficient r child * (A.test i).path.scale child z.re) /
        (2 * (A.commonBound + 1) *
          (1 + (A.test i).path.referenceLog child z.re) ^ (Q.bufferPower + 5)) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      ((geometry.determination sign j).logarithm r z).re := by
    rcases hsideOr with hside | hlater
    · have hnormalize := common_buffer_le_later hpositive.le (zero_le_one.trans hf.le)
        A.commonBound_positive (Q.buffer_bound i)
      rcases lt_or_eq_of_le hjchild with hjchild | rfl
      · have hlog : F.coefficient r child / 2 *
            ((A.test i).path.scale child z.re /
              (1 + (A.test i).path.referenceLog child z.re) ^ geometry.bufferPower) -
            (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
            ((geometry.determination sign j).logarithm r z).re := by
          by_cases hfringe : (geometry.room sign j).good z.re -
              (geometry.room sign j).collarWidth z.re < signedHeight sign z
          · have hs : z ∈ (geometry.room sign j).fringe := ⟨hband, hfringe, hside⟩
            apply cutoff_log_ge_later_fringe hs him hr hjchild hpositive hbefore
            exact (mul_le_mul_of_nonneg_right (herror.trans (min_le_left _ _))
              (Finset.sum_nonneg fun l _ => abs_nonneg (F.coefficient r l))).trans
                (hcoeff r child hpositive)
          · have hcollar := (geometry.room sign j).collar_positive z.re hband.1
            have hbelow : signedHeight sign z ≤ (geometry.room sign j).good z.re := by
              have hlt := le_of_not_gt hfringe
              linarith
            have hnonroot : 0 < j.val := by
              have := r.isLt
              rw [Fin.lt_def] at hrj
              omega
            have hpositiveHeight := signedHeight_positive_of_nonroot geometry hnonroot hband
            apply dependent_log_ge_half_buffer_of_tail A hband him hr hjchild.le hpositive hbefore
              hδ.le (hcoeff r child hpositive)
            intro l hchildl
            exact htail i sign j child l z hband hjchild.le hchildl hpositiveHeight.le hbelow
              (herror.trans (min_le_right _ _)) (hgaps l hchildl)
        exact (sub_le_sub_right hnormalize _).trans hlog
      · have hown := dependent_log_ge_owning_buffer Q hband hside him hr hrj hpositive hbefore
        have hnormalized := common_buffer_le_owning Q.bufferPower hpositive.le hf.le
          geometry.constant_positive A.commonBound_positive (A.geometry_bound i)
          geometry.sidePower_upper
        exact (sub_le_sub_right hnormalized _).trans hown
    · have hfull := terminalLogGeSingleChild hband him hr hjchild hpositive hbefore hlater
      have hnormalize := common_buffer_le_later hpositive.le (zero_le_one.trans hf.le)
        A.commonBound_positive (Q.buffer_bound i)
      have hhalf : F.coefficient r child / 2 *
          ((A.test i).path.scale child z.re /
            (1 + (A.test i).path.referenceLog child z.re) ^ geometry.bufferPower) ≤
          F.coefficient r child * ((A.test i).path.scale child z.re /
            (1 + (A.test i).path.referenceLog child z.re) ^ geometry.bufferPower) := by
        refine mul_le_mul_of_nonneg_right (half_le_self hpositive.le) ?_
        exact div_nonneg (Real.exp_pos _).le
          (pow_nonneg (add_nonneg zero_le_one (zero_le_one.trans hf.le)) _)
      exact (sub_le_sub_right (hnormalize.trans hhalf) _).trans hfull
  have hnum : coeffMin * (A.test i).path.scale child z.re ≤
      F.coefficient r child * (A.test i).path.scale child z.re :=
    mul_le_mul_of_nonneg_right (hcoeffMinLe r child hpositive) (Real.exp_pos _).le
  have hden : 0 ≤ 2 * (A.commonBound + 1) *
      (1 + (A.test i).path.referenceLog child z.re) ^ (Q.bufferPower + 5) :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg A.commonBound_positive.le zero_le_one))
      (pow_nonneg (add_nonneg zero_le_one (zero_le_one.trans hf.le)) _)
  exact (sub_le_sub_right (div_le_div_of_nonneg_right hnum hden) _).trans hactual

theorem terminalCutoffBaselineGe (Q : CoupledQuantitativeControl G) {i : ι}
    {sign : Bool} {j r child : Fin m} {z : ℂ} {K lower : ℝ} {cosine : Option (Fin m)}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hlower : lower ≤ (((A.test i).geometry.determination sign j).logarithm r z).re)
    (herr : (A.test i).geometry.error.value z.re ≤ 1) (hK : 1 < K)
    (hchild : 0 ≤ (A.test i).path.referenceLog child z.re)
    (hlater : ∀ l, cosine = some l → j ≤ l)
    (hsec : ∀ l, cosine = some l →
      Real.log (1 + (A.test i).path.referenceLog l z.re) ≤
        (A.test i).path.referenceLog child z.re + Real.log K) :
    Real.exp (lower - (1 + (Q.bufferPower : ℝ) *
        ((A.test i).path.referenceLog child z.re + Real.log K))) ≤
      match cosine with
      | none => Real.exp (((A.test i).geometry.determination sign j).logarithm r z).re
      | some l =>
          Real.exp (((A.test i).geometry.determination sign j).logarithm r z).re *
            Real.cos (((A.test i).geometry.determination sign j).logarithm l z).im := by
  set loss := 1 + (Q.bufferPower : ℝ) *
    ((A.test i).path.referenceLog child z.re + Real.log K) with hlossDef
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK.le
  have hloss0 : 0 ≤ loss := by
    rw [hlossDef]
    exact add_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hchild hlogK))
  have hexpRe : Real.exp lower ≤
      Real.exp (((A.test i).geometry.determination sign j).logarithm r z).re :=
    Real.exp_le_exp.mpr hlower
  cases cosine with
  | none =>
      calc
        Real.exp (lower - loss) ≤ Real.exp lower :=
          Real.exp_le_exp.mpr (sub_le_self _ hloss0)
        _ ≤ _ := hexpRe
  | some l =>
      have hjl := hlater l rfl
      have hlog := hsec l rfl
      have hcos := retained_cosine_ge_exp_leading Q hz hjl herr hlog
      have hneg : -1 - (Q.bufferPower : ℝ) *
          ((A.test i).path.referenceLog child z.re + Real.log K) = -loss := by
        rw [hlossDef]
        ring
      rw [hneg] at hcos
      calc
        Real.exp (lower - loss) = Real.exp lower * Real.exp (-loss) := by
          rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
        _ ≤ Real.exp (((A.test i).geometry.determination sign j).logarithm r z).re *
            Real.cos (((A.test i).geometry.determination sign j).logarithm l z).im :=
          mul_le_mul hexpRe hcos (Real.exp_pos _).le (Real.exp_pos _).le

end TerminalCutoffEstimates

private theorem terminalFinBound {n : ℕ} (f : Fin n → ℝ) : ∃ U : ℝ, ∀ j, f j ≤ U := by
  induction n with
  | zero =>
      exact ⟨0, fun j => Fin.elim0 j⟩
  | succ n ih =>
      obtain ⟨U, hU⟩ := ih (fun j : Fin n => f j.castSucc)
      refine ⟨max U (f (Fin.last n)), ?_⟩
      intro j
      by_cases hlast : j.val = n
      · have hj : j = Fin.last n := Fin.ext (by simp [Fin.val_last, hlast])
        rw [hj]
        exact le_max_right _ _
      · have hlt : j.val < n := by
          have := j.isLt
          omega
        let i : Fin n := ⟨j.val, hlt⟩
        have hj : j = i.castSucc := Fin.ext (by simp [Fin.val_castSucc, i])
        rw [hj]
        exact (hU i).trans (le_max_left _ _)

private theorem terminalPairBound {n : ℕ} (f : Fin n → Fin n → ℝ) :
    ∃ U : ℝ, ∀ i l, f i l ≤ U := by
  classical
  choose row hrow using fun i => terminalFinBound (f i)
  obtain ⟨U, hU⟩ := terminalFinBound row
  refine ⟨U, ?_⟩
  intro i l
  exact (hrow i l).trans (hU i)

theorem terminalIndexLeLast {p : Fin m} (last : p.val + 1 = m) (j : Fin m) : j ≤ p := by
  rw [Fin.le_iff_val_le_val]
  have := j.isLt
  omega

private theorem terminalLinearLeExpOverPoly {M : ℕ} {c D A0 B0 : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hB0 : 0 ≤ B0) :
    ∀ᶠ t in atTop, A0 + B0 * t ≤ c * Real.exp t / (D * (1 + t) ^ M) := by
  have hone : (0 : ℝ) < 1 := by norm_num
  let Kcoef : ℝ := 1 + |A0| + B0
  have hKcoef : 0 < Kcoef := by
    dsimp [Kcoef]
    linarith [abs_nonneg A0]
  let factor : ℝ := c / (D * (2 : ℝ) ^ M)
  have hfactor : 0 < factor := by
    dsimp [factor]
    exact div_pos hc (mul_pos hD (pow_pos (by norm_num : (0 : ℝ) < 2) _))
  have hpoly :=
    ((isLittleO_pow_exp_pos_mul_atTop (M + 1) hone).const_mul_left Kcoef).bound hfactor
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hpoly
  refine Filter.eventually_atTop.mpr ⟨max T 1, ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hb := hT t ((le_max_left _ _).trans ht)
  rw [Real.norm_of_nonneg (mul_nonneg hKcoef.le (pow_nonneg ht0 _)),
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hb
  have hspan : (1 + t) ^ M ≤ (2 * t) ^ M :=
    pow_le_pow_left₀ (add_nonneg zero_le_one ht0) (by linarith) _
  have htwo : (2 * t) ^ M = (2 : ℝ) ^ M * t ^ M := by rw [mul_pow]
  have hA : A0 + B0 * t ≤ Kcoef * t := by
    have hA0 : A0 ≤ |A0| * t := by
      have habs : A0 ≤ |A0| := le_abs_self _
      have hmul : |A0| * 1 ≤ |A0| * t :=
        mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)
      exact habs.trans (by simpa using hmul)
    calc
      A0 + B0 * t ≤ |A0| * t + B0 * t := add_le_add_left hA0 _
      _ = (|A0| + B0) * t := by ring
      _ ≤ Kcoef * t := by
        refine mul_le_mul_of_nonneg_right ?_ ht0
        dsimp [Kcoef]
        linarith
  have hleft : (A0 + B0 * t) * (1 + t) ^ M ≤ (c / D) * Real.exp t := by
    calc
      (A0 + B0 * t) * (1 + t) ^ M ≤ (Kcoef * t) * (1 + t) ^ M :=
        mul_le_mul_of_nonneg_right hA (pow_nonneg (add_nonneg zero_le_one ht0) _)
      _ ≤ (Kcoef * t) * (2 * t) ^ M :=
        mul_le_mul_of_nonneg_left hspan (mul_nonneg hKcoef.le ht0)
      _ = (Kcoef * t) * ((2 : ℝ) ^ M * t ^ M) := by rw [htwo]
      _ = (2 : ℝ) ^ M * (Kcoef * t ^ (M + 1)) := by
        rw [pow_succ]
        ring
      _ ≤ (2 : ℝ) ^ M * (factor * Real.exp t) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      _ = (c / D) * Real.exp t := by
        have hpow : (2 : ℝ) ^ M ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne'
        calc
          (2 : ℝ) ^ M * (factor * Real.exp t) =
              (2 : ℝ) ^ M * ((c / (D * (2 : ℝ) ^ M)) * Real.exp t) := by
                rw [show factor = c / (D * (2 : ℝ) ^ M) by rfl]
          _ = ((2 : ℝ) ^ M * (c / (D * (2 : ℝ) ^ M))) * Real.exp t := by
                rw [← mul_assoc]
          _ = ((2 : ℝ) ^ M * c / (D * (2 : ℝ) ^ M)) * Real.exp t := by
                rw [mul_div]
          _ = (c * (2 : ℝ) ^ M / (D * (2 : ℝ) ^ M)) * Real.exp t := by
                rw [mul_comm ((2 : ℝ) ^ M) c]
          _ = (c / D) * Real.exp t := by
                rw [mul_div_mul_right _ _ hpow]
  have hden : 0 < D * (1 + t) ^ M :=
    mul_pos hD (pow_pos (add_pos zero_lt_one (lt_of_lt_of_le zero_lt_one ht1)) _)
  have hscaled : (A0 + B0 * t) * (D * (1 + t) ^ M) ≤ c * Real.exp t := by
    have hmul := mul_le_mul_of_nonneg_left hleft hD.le
    have hrewrite : D * ((A0 + B0 * t) * (1 + t) ^ M) =
        (A0 + B0 * t) * (D * (1 + t) ^ M) := by ring
    have hpay : D * ((c / D) * Real.exp t) = c * Real.exp t := by
      calc
        D * ((c / D) * Real.exp t) = (D * (c / D)) * Real.exp t := by rw [← mul_assoc]
        _ = c * Real.exp t := by rw [mul_div_cancel₀ _ hD.ne']
    rw [hrewrite] at hmul
    rw [hpay] at hmul
    exact hmul
  exact (le_div_iff₀ hden).mpr hscaled

private theorem terminalTwoBoundPos {D : ℝ} (hD : 0 < D) : 0 < 2 * (D + 1) := by
  linarith

theorem terminalNormalizerFarBound (a : ℝ) {Z : ℂ} {bound : ℝ} (hZ : ‖Z‖ ≤ bound) :
    logPlusNorm (Complex.exp ((a : ℂ) * Z)) ≤ |a| * bound := by
  calc
    logPlusNorm (Complex.exp ((a : ℂ) * Z)) ≤ |a| * |Z.re| :=
      terminalLogPlusNorm_expLinear a Z
    _ ≤ |a| * ‖Z‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm Z) (abs_nonneg a)
    _ ≤ |a| * bound :=
      mul_le_mul_of_nonneg_left hZ (abs_nonneg a)

theorem terminalDominationExp {aAbs expCLp loss Mbg numer denom sf : ℝ}
    (hstore : (1 + aAbs) * expCLp * Real.exp (loss + Mbg) ≤
      (sf ^ 2 / 2) * Real.exp (numer / denom)) :
    (1 + aAbs) * expCLp * Real.exp (-(numer / denom - Mbg - loss)) ≤ sf ^ 2 / 2 := by
  have hneg : -(numer / denom - Mbg - loss) = loss + Mbg - numer / denom := by ring
  rw [hneg, Real.exp_sub]
  have hdiv : (1 + aAbs) * expCLp * (Real.exp (loss + Mbg) / Real.exp (numer / denom)) =
      ((1 + aAbs) * expCLp * Real.exp (loss + Mbg)) / Real.exp (numer / denom) := by ring
  rw [hdiv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hstore

theorem terminalFactorFromDomination {logNorm precDiff costLower cost baseline aAbs
    expCLp target sf : ℝ}
    (hlog : logNorm ≤ aAbs * expCLp) (ha : aAbs ≤ 1 + aAbs) (hCLp : 0 ≤ expCLp)
    (hsf0 : 0 ≤ sf)
    (hdom : (1 + aAbs) * expCLp * Real.exp (-target) ≤ sf ^ 2 / 2)
    (hbase : Real.exp target ≤ baseline) (hprec : sf / 2 ≤ precDiff) (hcostL : sf ≤ costLower)
    (hprec0 : 0 ≤ precDiff) (hbase0 : 0 ≤ baseline) (hcost : costLower * baseline ≤ cost) :
    logNorm ≤ precDiff * cost := by
  have hone : Real.exp (-target) * Real.exp target = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hprod : (sf ^ 2 / 2) * baseline = (sf / 2) * (sf * baseline) := by ring
  have hmid : (1 + aAbs) * expCLp = ((1 + aAbs) * expCLp * Real.exp (-target)) *
      Real.exp target := by
    rw [mul_assoc, hone, mul_one]
  calc
    logNorm ≤ aAbs * expCLp := hlog
    _ ≤ (1 + aAbs) * expCLp := mul_le_mul_of_nonneg_right ha hCLp
    _ = ((1 + aAbs) * expCLp * Real.exp (-target)) * Real.exp target := hmid
    _ ≤ (sf ^ 2 / 2) * Real.exp target :=
      mul_le_mul_of_nonneg_right hdom (Real.exp_pos _).le
    _ ≤ (sf ^ 2 / 2) * baseline :=
      mul_le_mul_of_nonneg_left hbase (div_nonneg (sq_nonneg _) (by norm_num))
    _ = (sf / 2) * (sf * baseline) := hprod
    _ ≤ precDiff * (costLower * baseline) := by
      have hright : sf * baseline ≤ costLower * baseline :=
        mul_le_mul_of_nonneg_right hcostL hbase0
      exact mul_le_mul hprec hright (mul_nonneg hsf0 hbase0) hprec0
    _ ≤ precDiff * cost := mul_le_mul_of_nonneg_left hcost hprec0

private theorem terminalStoredAt {a C B Mbg K sf c t Lp D A0 B0 : ℝ} {N : ℕ}
    (hA0 : A0 = Real.log (1 + |a|) - Real.log (sf ^ 2 / 2) + 1 + B * Real.log K + Mbg)
    (hB0 : B0 = C + B) (hC : 0 ≤ C) (hK : 1 < K) (hLp : Lp ≤ t) (hsf : 0 < sf)
    (hlin : A0 + B0 * t ≤ c * Real.exp t / (D * (1 + t) ^ N)) :
    (1 + |a|) * Real.exp (C * Lp) * Real.exp (1 + B * (t + Real.log K) + Mbg) ≤
      (sf ^ 2 / 2) * Real.exp (c * Real.exp t / (D * (1 + t) ^ N)) := by
  have hpos1 : (0 : ℝ) < 1 + |a| := by linarith [abs_nonneg a]
  have hsfpos : 0 < sf ^ 2 / 2 := div_pos (sq_pos_of_pos hsf) (by norm_num)
  have hlin' := hlin
  rw [hA0, hB0] at hlin'
  set L1 : ℝ := Real.log (1 + |a|)
  set Lsf : ℝ := Real.log (sf ^ 2 / 2)
  set rest : ℝ := 1 + B * (t + Real.log K) + Mbg
  set big : ℝ := L1 - Lsf + 1 + B * Real.log K + Mbg + (C + B) * t
  have hexp : L1 + C * t + rest = big + Lsf := by
    dsimp [L1, Lsf, rest, big]
    ring
  have hleft : (1 + |a|) * Real.exp (C * Lp) *
      Real.exp (1 + B * (t + Real.log K) + Mbg) ≤
      (1 + |a|) * Real.exp (C * t) *
        Real.exp (1 + B * (t + Real.log K) + Mbg) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLp hC))
      hpos1.le
  have hid : (1 + |a|) * Real.exp (C * t) *
      Real.exp (1 + B * (t + Real.log K) + Mbg) =
      (sf ^ 2 / 2) * Real.exp (Real.log (1 + |a|) - Real.log (sf ^ 2 / 2) + 1 +
        B * Real.log K + Mbg + (C + B) * t) := by
    calc
      (1 + |a|) * Real.exp (C * t) * Real.exp rest =
          Real.exp L1 * Real.exp (C * t) * Real.exp rest := by
            rw [← Real.exp_log hpos1]
      _ = Real.exp (L1 + C * t + rest) := by
            rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp (big + Lsf) := by rw [hexp]
      _ = Real.exp big * Real.exp Lsf := by rw [Real.exp_add]
      _ = Real.exp Lsf * Real.exp big := mul_comm _ _
      _ = (sf ^ 2 / 2) * Real.exp big := by rw [Real.exp_log hsfpos]
  calc
    _ ≤ (1 + |a|) * Real.exp (C * t) *
        Real.exp (1 + B * (t + Real.log K) + Mbg) := hleft
    _ = (sf ^ 2 / 2) * Real.exp (Real.log (1 + |a|) - Real.log (sf ^ 2 / 2) + 1 +
        B * Real.log K + Mbg + (C + B) * t) := hid
    _ ≤ (sf ^ 2 / 2) * Real.exp (c * Real.exp t / (D * (1 + t) ^ N)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlin')
        (div_nonneg (sq_nonneg _) (by norm_num))

structure TerminalCutoffReady {R : PacketRequest m n k b}
    {A : ControlledPacketTests F b R Unit}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    (Gfam : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl Gfam)
    (a sourceFloor : ℝ) where
  start : ℝ
  delta : ℝ
  delta_pos : 0 < delta
  gapLevel : ℝ
  gapLevel_one : 1 ≤ gapLevel
  cosineK : ℝ
  cosineK_one : 1 < cosineK
  coeffMin : ℝ
  coeffMin_pos : 0 < coeffMin
  coeffMin_le : ∀ r child, 0 < F.coefficient r child → coeffMin ≤ F.coefficient r child
  coeff_tail : ∀ r child, 0 < F.coefficient r child →
    delta * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2
  tail : ∀ (sign : Bool) (j child l : Fin m) (z : ℂ),
    z ∈ ((A.test ()).geometry.room sign j).domain → j ≤ child → child < l →
    0 ≤ signedHeight sign z →
    signedHeight sign z ≤ ((A.test ()).geometry.room sign j).good z.re →
    (A.test ()).geometry.error.value z.re ≤ 1 / 2 →
    gapLevel ≤ (A.test ()).path.referenceLog child z.re -
      (A.test ()).path.referenceLog l z.re →
    (((A.test ()).geometry.determination sign j).scale l z).re ≤
      delta * (((A.test ()).geometry.determination sign j).scale child z).re
  cosine_log : ∀ (r child l : Fin m) (u : ℝ),
    (A.test ()).geometry.commonStart < u → r ∉ Set.range F.freeNode → r ≤ l →
    (∀ t, t < child → F.coefficient r t = 0) →
    Antitone (fun t => (A.test ()).path.referenceLog t u) →
    Real.log (1 + (A.test ()).path.referenceLog l u) ≤
      (A.test ()).path.referenceLog child u + Real.log cosineK
  after : ∀ u, start ≤ u →
    (A.test ()).geometry.error.value u ≤ min delta (1 / 2) ∧
    (∀ sign j z, z.re = u → z ∈ ((A.test ()).geometry.room sign j).domain → |z.im| ≤ 1) ∧
    (∀ i l, i < l → gapLevel ≤ (A.test ()).path.referenceLog i u -
      (A.test ()).path.referenceLog l u) ∧
    Antitone (fun t => (A.test ()).path.referenceLog t u) ∧
    ∀ child : Fin m,
      (1 + |a|) * Real.exp ((A.test ()).geometry.constant *
          (A.test ()).path.referenceLog p u) *
        Real.exp (1 + (Q.bufferPower : ℝ) *
          ((A.test ()).path.referenceLog child u + Real.log cosineK) +
          (R.taylorOrder + 2 : ℝ) * A.commonBound) ≤
        (sourceFloor ^ 2 / 2) * Real.exp (coeffMin *
          Real.exp ((A.test ()).path.referenceLog child u) /
            (2 * (A.commonBound + 1) *
              (1 + (A.test ()).path.referenceLog child u) ^ (Q.bufferPower + 5)))

theorem terminalReadyTail {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a sourceFloor : ℝ)
    (ready : TerminalCutoffReady G.coupled G.control a sourceFloor) :
    ∀ (i : Unit) (sign : Bool) (j child l : Fin m) (z : ℂ),
      z ∈ ((G.family.test i).geometry.room sign j).domain → j ≤ child → child < l →
      0 ≤ signedHeight sign z →
      signedHeight sign z ≤ ((G.family.test i).geometry.room sign j).good z.re →
      (G.family.test i).geometry.error.value z.re ≤ 1 / 2 →
      ready.gapLevel ≤ (G.family.test i).path.referenceLog child z.re -
        (G.family.test i).path.referenceLog l z.re →
      (((G.family.test i).geometry.determination sign j).scale l z).re ≤
        ready.delta * (((G.family.test i).geometry.determination sign j).scale child z).re := by
  intro i sign j child l z hz hjchild hchildl hheight hgood herr hgap
  cases i
  exact ready.tail sign j child l z hz hjchild hchildl hheight hgood herr hgap

theorem exists_terminalCutoffStart {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (last : p.val + 1 = m)
    (sourceFloor : ℝ) (hfloor : 0 < sourceFloor) :
    Nonempty (TerminalCutoffReady G.coupled G.control a sourceFloor) := by
  classical
  obtain ⟨δ, hδ, hcoeff⟩ := exists_coefficient_tail_tolerance F.coefficient
  let eValues := (Finset.univ : Finset (Fin m)).image G.control.epsilon
  have heValues : eValues.Nonempty :=
    ⟨G.control.epsilon p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
  let eMin := eValues.min' heValues
  have heMinPos : 0 < eMin := by
    have hmem := Finset.min'_mem eValues heValues
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    unfold eMin
    rw [← hj]
    exact G.control.epsilon_positive j
  have heMinLe : ∀ j, eMin ≤ G.control.epsilon j := by
    intro j
    exact Finset.min'_le eValues (G.control.epsilon j)
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  let positiveCoeff : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m)).filter fun t => 0 < F.coefficient t.1 t.2
  let coeffValues := positiveCoeff.image fun t => F.coefficient t.1 t.2
  let coeffMin : ℝ := if h : coeffValues.Nonempty then coeffValues.min' h else 1
  have hcoeffMinPos : 0 < coeffMin := by
    by_cases h : coeffValues.Nonempty
    · rw [show coeffMin = coeffValues.min' h by simp [coeffMin, h]]
      have hmem := Finset.min'_mem coeffValues h
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
      have ht' := (Finset.mem_filter.mp ht).2
      rw [← heq]
      exact ht'
    · rw [show coeffMin = 1 by simp [coeffMin, h]]
      exact zero_lt_one
  have hcoeffMinLe : ∀ r child, 0 < F.coefficient r child →
      coeffMin ≤ F.coefficient r child := by
    intro r child hpos
    have hmem : F.coefficient r child ∈ coeffValues :=
      Finset.mem_image.mpr ⟨(r, child), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, rfl⟩
    have hne : coeffValues.Nonempty := ⟨F.coefficient r child, hmem⟩
    rw [show coeffMin = coeffValues.min' hne by simp [coeffMin, hne]]
    exact Finset.min'_le _ _ hmem
  obtain ⟨K, hK, hsec⟩ := exists_secondary_reference_log_bound G.family
  have hKgap : 0 ≤ 2 * G.family.commonBound / eMin :=
    div_nonneg (mul_nonneg (by norm_num) G.family.commonBound_positive.le) heMinPos.le
  obtain ⟨T, hT1, hscalar⟩ := exists_exp_gap_polynomial_small G.family.commonBound
    (2 * G.family.commonBound / eMin) G.control.polylogPower G.family.commonBound_positive
    hKgap hδ
  let Mbg : ℝ := (G.request.taylorOrder + 2 : ℝ) * G.family.commonBound
  let Bpow : ℝ := (G.control.bufferPower : ℝ)
  let A0 : ℝ := Real.log (1 + |a|) - Real.log (sourceFloor ^ 2 / 2) + 1 + Bpow * Real.log K + Mbg
  let B0 : ℝ := G.test.geometry.constant + Bpow
  have hB0 : 0 ≤ B0 :=
    add_nonneg G.test.geometry.constant_positive.le (Nat.cast_nonneg _)
  have hD : 0 < 2 * (G.family.commonBound + 1) :=
    terminalTwoBoundPos G.family.commonBound_positive
  have hlin := terminalLinearLeExpOverPoly (M := G.control.bufferPower + 5) (c := coeffMin)
    (D := 2 * (G.family.commonBound + 1)) (A0 := A0) (B0 := B0) hcoeffMinPos hD hB0
  obtain ⟨Tlin, hTlin⟩ := Filter.eventually_atTop.mp hlin
  have hbandU : ∀ j : Fin m, ∃ U, ∀ u, U ≤ u →
      G.test.geometry.constant ≤ G.test.path.rate j u ∧
        max Tlin 1 ≤ G.test.path.referenceLog j u := by
    intro j
    obtain ⟨Urate, hrate⟩ := Filter.eventually_atTop.mp
      ((G.test.geometry.rate_diverges j).eventually
        (Filter.eventually_ge_atTop G.test.geometry.constant))
    obtain ⟨Uref, href⟩ := Filter.eventually_atTop.mp
      ((G.test.geometry.reference_diverges j).eventually
        (Filter.eventually_ge_atTop (max Tlin 1)))
    refine ⟨max Urate Uref, ?_⟩
    intro u hu
    exact ⟨hrate u ((le_max_left _ _).trans hu), href u ((le_max_right _ _).trans hu)⟩
  choose Uband hUband using hbandU
  obtain ⟨Ubands, hUbands⟩ := terminalFinBound Uband
  have hpairU : ∀ i l : Fin m, ∃ U, i < l → ∀ u, U ≤ u →
      T ≤ G.test.path.referenceLog i u - G.test.path.referenceLog l u := by
    intro i l
    by_cases hil : i < l
    · obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
        ((G.test.geometry.gap_diverges i l hil).eventually (Filter.eventually_ge_atTop T))
      exact ⟨U, fun _ u hu => hU u hu⟩
    · exact ⟨0, fun h => absurd h hil⟩
  choose Upair hUpair using hpairU
  obtain ⟨Upairs, hUpairs⟩ := terminalPairBound Upair
  obtain ⟨Uerr, hUerr⟩ := Filter.eventually_atTop.mp
    (G.test.geometry.error.tends_zero.eventually
      (ge_mem_nhds (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2))))
  refine ⟨{
    start := max (max Ubands Upairs) Uerr
    delta := δ
    delta_pos := hδ
    gapLevel := T
    gapLevel_one := hT1
    cosineK := K
    cosineK_one := hK
    coeffMin := coeffMin
    coeffMin_pos := hcoeffMinPos
    coeffMin_le := hcoeffMinLe
    coeff_tail := hcoeff
    tail := ?_
    cosine_log := ?_
    after := ?_ }⟩
  · intro sign j child l z hz hjchild hchildl hheight hgood herr hgap
    exact terminalLaterRealLe (Q := G.control) (i := ()) (δ := δ) (T := T) (eMin := eMin)
      hδ hT1 heMinPos (fun j => by
        rw [G.control.epsilon_fixed () j]
        exact heMinLe j) hscalar hz hjchild hchildl hheight hgood herr hgap
  · intro r child l u hu hr hrl hbefore hanti
    exact hsec () r child l u hu hr hrl hbefore hanti
  · intro u hu
    have hbandLe : Ubands ≤ u :=
      (le_max_left Ubands Upairs).trans ((le_max_left _ _).trans hu)
    have hpairLe : Upairs ≤ u :=
      (le_max_right Ubands Upairs).trans ((le_max_left _ _).trans hu)
    have herr : G.test.geometry.error.value u ≤ min δ (1 / 2) :=
      hUerr u ((le_max_right _ _).trans hu)
    have hgaps : ∀ i l, i < l → T ≤ G.test.path.referenceLog i u -
        G.test.path.referenceLog l u := by
      intro i l hil
      exact hUpair i l hil u ((hUpairs i l).trans hpairLe)
    have hanti : Antitone (fun t => G.test.path.referenceLog t u) := by
      intro i l hil
      rcases lt_or_eq_of_le hil with hlt | rfl
      · exact sub_nonneg.mp (zero_le_one.trans (hT1.trans (hgaps i l hlt)))
      · exact le_rfl
    refine ⟨herr, ?_, hgaps, hanti, ?_⟩
    · intro sign j z hzu hz
      have hju := hUband j u ((hUbands j).trans hbandLe)
      have hwidth := G.test.geometry.angular_width sign j z hz
      rw [hzu] at hwidth
      exact hwidth.trans
        ((div_le_one (lt_of_lt_of_le G.test.geometry.constant_positive hju.1)).mpr hju.1)
    · intro child
      have ht := (hUband child u ((hUbands child).trans hbandLe)).2
      have hLp : G.test.path.referenceLog p u ≤ G.test.path.referenceLog child u :=
        hanti (terminalIndexLeLast last child)
      exact terminalStoredAt (a := a) (C := G.test.geometry.constant) (B := Bpow)
        (Mbg := Mbg) (K := K) (sf := sourceFloor) (c := coeffMin)
        (t := G.test.path.referenceLog child u) (Lp := G.test.path.referenceLog p u)
        (D := 2 * (G.family.commonBound + 1)) (A0 := A0) (B0 := B0)
        (N := G.control.bufferPower + 5) rfl rfl G.test.geometry.constant_positive.le hK hLp
        hfloor (hTlin _ ((le_max_left _ _).trans ht))

private theorem terminal_good_le {P : FreePath F} (geometry : AngularGeometry P)
    {sign : Bool} {j q : Fin m} {u : ℝ} (hjq : j.val ≤ q.val)
    (hu : geometry.commonStart < u) :
    (geometry.room sign j).good u ≤ (geometry.room sign q).good u := by
  suffices ∀ (q' : Fin m) (n : ℕ), q'.val = j.val + n →
      (geometry.room sign j).good u ≤ (geometry.room sign q').good u from
    this q (q.val - j.val) (by omega)
  intro q' n hn
  induction n generalizing q' with
  | zero =>
      have hq : q' = j := Fin.ext (by omega)
      subst hq
      exact le_rfl
  | succ n ih =>
      let prev : Fin m := ⟨q'.val - 1, by omega⟩
      have hprev_val : prev.val = q'.val - 1 := rfl
      have hprev : prev.val = j.val + n := by
        rw [hprev_val, hn]
        omega
      have hstep := ih prev hprev
      have hlt : prev.val + 1 < m := by
        rw [hprev_val]
        omega
      have hsucc_val : prev.val + 1 = q'.val := by
        rw [hprev_val]
        omega
      have hqeq : (⟨prev.val + 1, hlt⟩ : Fin m) = q' := Fin.ext hsucc_val
      have hstartPrev : (geometry.room sign prev).start < u := by
        rw [geometry.common_start]
        exact hu
      have hord := (geometry.room sign prev).ordered u hstartPrev
      have hsw := (geometry.room sign prev).side_positive u hstartPrev
      have hcwPrev := (geometry.room sign prev).collar_positive u hstartPrev
      have hcont := geometry.contours_nested sign prev hlt u hu
      rw [hqeq] at hcont
      have hstartQ : (geometry.room sign q').start < u := by
        rw [geometry.common_start]
        exact hu
      have hcw := (geometry.room sign q').collar_positive u hstartQ
      have hgood : (geometry.room sign prev).good u < (geometry.room sign q').good u := by
        have hside : (geometry.room sign prev).good u < (geometry.room sign prev).side u := by
          linarith [hord.2.1, hsw, hcwPrev]
        have hsideGood : (geometry.room sign prev).side u < (geometry.room sign q').good u := by
          linarith [hcont, hcw, hsw]
        linarith
      exact hstep.trans hgood.le

private theorem terminal_scale_eq_exp_freeLog {P : FreePath F} (geometry : AngularGeometry P)
    {sign : Bool} {j p : Fin m} {z : ℂ}
    (hroom : z ∈ (geometry.room sign j).domain) (lastFree : Fin k)
    (hlast : F.freeNode lastFree = p) :
    (geometry.determination sign j).scale p z = Complex.exp (P.freeLog z lastFree) := by
  have hdom := geometry.domain_inside sign j hroom
  have hid := (geometry.determination sign j).free_identity z hdom lastFree
  rw [hlast] at hid
  simp only [BandDetermination.scale, hid]

/-- A point of the closed good-contour domain of the terminal band lies in one
band piece, on the nonnegative side, inside the coupled domain. -/
theorem terminalGood_band_piece {P : FreePath F} (geom : AngularGeometry P) (p : Fin m)
    {z : ℂ} (hstart : geom.commonStart < z.re)
    (hz : ∀ sign, signedHeight sign z ≤ (geom.room sign p).good z.re) :
    ∃ sign j, 0 ≤ signedHeight sign z ∧ j ≤ p ∧ z ∈ (geom.room sign j).domain ∧
      signedHeight sign z < (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re ∧
      z ∈ coupledDomain geom sign p := by
  obtain ⟨sign, hheight⟩ : ∃ sign, 0 ≤ signedHeight sign z := by
    by_cases him : 0 ≤ z.im
    · exact ⟨true, by simpa [signedHeight, lateralSign] using him⟩
    · exact ⟨false, by
        simpa [signedHeight, lateralSign] using (lt_of_not_ge him).le⟩
  classical
  let bands := Finset.univ.filter (fun j : Fin m =>
    j ≤ p ∧ signedHeight sign z <
      (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re)
  have hroomStart (j : Fin m) : (geom.room sign j).start < z.re := by
    rwa [geom.common_start]
  have hbands : bands.Nonempty := by
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩⟩
    have hcollar := (geom.room sign p).collar_positive z.re (hroomStart p)
    linarith [hz sign, hcollar]
  let j := bands.min' hbands
  have hjmem : j ∈ bands := Finset.min'_mem bands hbands
  obtain ⟨hjq, htop⟩ := (Finset.mem_filter.mp hjmem).2
  have hlower : (geom.room sign j).lower z.re < signedHeight sign z := by
    by_cases hjzero : j.val = 0
    · have hroot := geom.root_ray j hjzero sign z.re (hroomStart j)
      have hnegative : (geom.room sign j).lower z.re < 0 := by
        simpa only [signedHeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
          using hroot.2.1
      exact hnegative.trans_le hheight
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hjzero
      let previous : Fin m := ⟨j.val - 1, by omega⟩
      have hprevious : previous < j := by
        change j.val - 1 < j.val
        omega
      have hprevious_le : previous ≤ p := le_of_lt (hprevious.trans_le hjq)
      have hnot : ¬ signedHeight sign z <
          (geom.room sign previous).good z.re +
            (geom.room sign previous).collarWidth z.re := by
        intro hpreviousTop
        have hprevious_mem : previous ∈ bands := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hprevious_le, hpreviousTop⟩
        have hmin := Finset.min'_le bands previous hprevious_mem
        exact (not_le_of_gt hprevious) hmin
      have hprevious_top :
          (geom.room sign previous).good z.re +
            (geom.room sign previous).collarWidth z.re ≤ signedHeight sign z :=
        le_of_not_gt hnot
      rw [geom.entering_boundary sign j hjpos z.re hstart]
      change (geom.room sign previous).good z.re -
        (geom.room sign previous).collarWidth z.re < signedHeight sign z
      have hcollar := (geom.room sign previous).collar_positive z.re
        (hroomStart previous)
      linarith
  have horder := (geom.room sign j).ordered z.re (hroomStart j)
  have hside := (geom.room sign j).side_positive z.re (hroomStart j)
  have hupper : signedHeight sign z < (geom.room sign j).upper z.re := by
    linarith [htop, horder.2.1, horder.2.2, hside]
  have hroom : z ∈ (geom.room sign j).domain :=
    ⟨hroomStart j, hlower, hupper⟩
  have hcoupled : z ∈ coupledDomain geom sign p := by
    refine ⟨j, hjq, hroom, ?_⟩
    by_cases hlt : j < p
    · rw [if_pos hlt]
      exact htop
    · rw [if_neg hlt]
      have heq : j = p := le_antisymm hjq (not_lt.mp hlt)
      rw [← heq]
      linarith [htop, horder.2.1, hside]
  exact ⟨sign, j, hheight, hjq, hroom, htop, hcoupled⟩

/-- Off the terminal collar, an open terminal point lies under both good contours. -/
theorem terminal_noncollar_mem_innerGood {P : FreePath F}
    (geometry : AngularGeometry P) (p : Fin m) {sign : Bool} {z : ℂ}
    (hz : z ∈ terminalCoupledDomain geometry sign p)
    (hnot : z ∉ (geometry.room sign p).collar) :
    z ∈ Hilbert16.Separation.innerGoodDomain geometry p := by
  obtain ⟨hcoupled, hterm⟩ := hz
  obtain ⟨j, hj, hroom, hcut⟩ := hcoupled
  have hstart : geometry.commonStart < z.re := by
    rw [← geometry.common_start sign j]
    exact hroom.1
  have hsame : signedHeight sign z < (geometry.room sign p).good z.re := by
    by_cases hjp : j < p
    · have htop : signedHeight sign z < (geometry.room sign j).good z.re +
          (geometry.room sign j).collarWidth z.re := by
        rw [if_pos hjp] at hcut
        exact hcut
      have hnext_lt : j.val + 1 < m := by omega
      let next : Fin m := ⟨j.val + 1, hnext_lt⟩
      have hstartj : (geometry.room sign j).start < z.re := hroom.1
      have hord := (geometry.room sign j).ordered z.re hstartj
      have hsw := (geometry.room sign j).side_positive z.re hstartj
      have hcwj := (geometry.room sign j).collar_positive z.re hstartj
      have hcont := geometry.contours_nested sign j hnext_lt z.re hstart
      have hcw := (geometry.room sign next).collar_positive z.re
        (by rw [geometry.common_start]; exact hstart)
      have hgoodNext : (geometry.room sign j).good z.re < (geometry.room sign next).good z.re := by
        have hsideLt : (geometry.room sign j).good z.re < (geometry.room sign j).side z.re := by
          linarith [hord.2.1, hsw, hcwj]
        have hsideGood : (geometry.room sign j).side z.re <
            (geometry.room sign next).good z.re := by
          linarith [hcont, hcw, hsw]
        linarith
      have hnextVal : next.val = j.val + 1 := rfl
      have hle := terminal_good_le geometry (sign := sign) (j := next) (q := p)
        (u := z.re) (by rw [hnextVal]; exact Nat.succ_le_of_lt hjp) hstart
      linarith
    · have heq : j = p := le_antisymm hj (not_lt.mp hjp)
      have hroomp : z ∈ (geometry.room sign p).domain := by
        simpa only [heq] using hroom
      have hnotAbs : ¬ |signedHeight sign z - (geometry.room sign p).good z.re| <
          (geometry.room sign p).collarWidth z.re := by
        intro habs
        exact hnot ⟨hroomp, habs⟩
      have hge : (geometry.room sign p).collarWidth z.re ≤
          |signedHeight sign z - (geometry.room sign p).good z.re| := le_of_not_gt hnotAbs
      have hbelow : signedHeight sign z ≤ (geometry.room sign p).good z.re -
          (geometry.room sign p).collarWidth z.re := by
        by_contra hgt
        have hgt' : (geometry.room sign p).good z.re -
            (geometry.room sign p).collarWidth z.re < signedHeight sign z := not_le.mp hgt
        have htermLt : signedHeight sign z < (geometry.room sign p).good z.re +
            (geometry.room sign p).collarWidth z.re := by
          simpa only [mem_ofPred_eq] using hterm
        have habslt : |signedHeight sign z - (geometry.room sign p).good z.re| <
            (geometry.room sign p).collarWidth z.re := by
          rw [abs_lt]
          constructor
          · linarith
          · linarith
        exact (not_lt_of_ge hge) habslt
      have hcwpos := (geometry.room sign p).collar_positive z.re hroomp.1
      linarith
  refine ⟨hstart, ?_⟩
  intro s
  by_cases hs : s = sign
  · subst hs
    exact hsame
  · have hopp : s = !sign := by
      cases sign <;> cases s <;> first | rfl | exact (hs rfl).elim
    have hneg : signedHeight s z = -signedHeight sign z := by
      cases sign <;> cases s <;> first | exact (hs rfl).elim | simp [signedHeight, lateralSign]
    rw [hneg, hopp]
    by_cases hj0 : j.val = 0
    · let root : Fin m := ⟨0, lt_of_le_of_lt (Nat.zero_le p.val) p.isLt⟩
      have hrootVal : root.val = 0 := rfl
      have hroot : j = root := Fin.ext (by rw [hrootVal]; exact hj0)
      have hlow : (geometry.room sign j).lower z.re < signedHeight sign z := hroom.2.1
      have hfirst := geometry.first_lower j hj0 sign z.re hstart
      have hmono := terminal_good_le geometry (sign := !sign) (j := root) (q := p)
        (u := z.re) (by rw [hrootVal]; exact Nat.zero_le _) hstart
      rw [hroot] at hfirst hlow
      linarith
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      have hloweq := geometry.entering_boundary sign j hjpos z.re hstart
      let prev : Fin m := ⟨j.val - 1, by omega⟩
      have hstartPrev : (geometry.room sign prev).start < z.re := by
        rw [geometry.common_start]
        exact hstart
      have hsmall := (geometry.room sign prev).collar_small z.re hstartPrev
      have hlower_pos : 0 < (geometry.room sign j).lower z.re := by
        rw [hloweq]
        have hcw : (geometry.room sign prev).collarWidth z.re <
            (geometry.room sign prev).good z.re / 4 := hsmall.2
        linarith
      have hpos : 0 < signedHeight sign z := hlower_pos.trans hroom.2.1
      have hgoodpos := ((geometry.room (!sign) p).collar_small z.re
        (by rw [geometry.common_start]; exact hstart)).1
      linarith

/-- On the coupled domain the terminal rate is the free logarithm's exponential. -/
theorem terminal_rate_eq_exp_freeLog
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {sign : Bool} {p : Fin m} {ell : Space m} {H : RateThreshold m}
    (packet : CoupledPacket E sign p ell H) (last : p.val + 1 = m) (lastFree : Fin k)
    (hlast : F.freeNode lastFree = p) {z : ℂ}
    (hz : z ∈ coupledDomain T.geometry sign p) :
    packet.rate p z = Complex.exp (T.path.freeLog z lastFree) := by
  rcases packet.cover z hz with ⟨j, hj, hclosed⟩ | ⟨j, hj, hcollar⟩
  · have hloc := packet.closed_rate_local j hj p z le_rfl hclosed hz
    have heq : packet.rate p z = (T.geometry.determination sign j).scale p z :=
      hloc.eq_of_nhds
    have hroom : z ∈ (T.geometry.room sign j).domain := hclosed.1
    rw [heq, terminal_scale_eq_exp_freeLog T.geometry hroom lastFree hlast]
  · have hfringe := terminalRoom_collar_subset_fringe (T.geometry.room sign j) hcollar
    have hnext : j.val + 1 < m := by omega
    have hnextRoom : z ∈ (T.geometry.room sign ⟨j.val + 1, hnext⟩).domain :=
      T.geometry.fringe_overlap sign j hnext hfringe
    have hroom : z ∈ (T.geometry.room sign j).domain := hcollar.1
    have hs1 := terminal_scale_eq_exp_freeLog T.geometry hroom lastFree hlast
    have hs2 := terminal_scale_eq_exp_freeLog T.geometry hnextRoom lastFree hlast
    have hinter := packet.rate_interpolation j hj p z le_rfl hcollar hz
    rw [hinter, hs1, hs2]
    ring

set_option maxHeartbeats 1000000 in
/-- On the closed terminal good-contour domain, far to the right, the free
logarithm is a barrier coordinate: its imaginary part lies in `(-π/2, π/2)`,
its real part is within one of the reference logarithm, a small real tilt keeps
half of the scale, and the scale's real part is at least `2`. -/
theorem terminal_freeLog_barrier
    {R : PacketRequest m n k b} {ι : Type} [Finite ι]
    {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m}
    (Gfam : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl Gfam)
    (lastFree : Fin k) (hlast : F.freeNode lastFree = p) :
    ∃ (a₀ s : ℝ), 0 < a₀ ∧ 0 ≤ s ∧ ∀ i z,
      (A.test i).geometry.commonStart + s ≤ z.re →
      (∀ sign, signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re) →
      |((A.test i).path.freeLog z lastFree).im| < Real.pi / 2 ∧
      |((A.test i).path.freeLog z lastFree).re -
        (A.test i).path.referenceLog p z.re| ≤ 1 ∧
      Real.exp (a₀ * z.re) / 2 *
          (Complex.exp ((A.test i).path.freeLog z lastFree)).re ≤
        (Complex.exp ((A.test i).path.freeLog z lastFree) *
          Complex.exp ((a₀ : ℂ) * z)).re ∧
      2 ≤ (Complex.exp ((A.test i).path.freeLog z lastFree)).re := by
  classical
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = max A.commonBound 1 := ⟨_, rfl⟩
  have hCb1 : 1 ≤ Cb := hCbdef ▸ le_max_right _ _
  have hCbpos : 0 < Cb := by linarith
  have hε : 0 < Q.epsilon p := Q.epsilon_positive p
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ,
      K = 4 * Cb / Q.epsilon p + 48 * Cb ^ 2 / Real.pi + 6 := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀def⟩ : ∃ a₀ : ℝ, a₀ = min (Q.epsilon p / (4 * Real.pi))
      (min (Real.pi / (16 * Cb ^ 2)) (1 / (8 * Cb))) := ⟨_, rfl⟩
  have ha₀ : 0 < a₀ := by
    rw [ha₀def]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ha₀1 : a₀ ≤ Q.epsilon p / (4 * Real.pi) := ha₀def ▸ min_le_left _ _
  have ha₀2 : a₀ ≤ Real.pi / (16 * Cb ^ 2) :=
    ha₀def ▸ (min_le_right _ _).trans (min_le_left _ _)
  have ha₀3 : a₀ ≤ 1 / (8 * Cb) := ha₀def ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨yK, hyK⟩ := Filter.eventually_atTop.1
    (Hilbert16.Separation.eventually_mul_one_add_pow_le_exp K (Q.polylogPower + 1))
  obtain ⟨y2, hy2⟩ := Filter.eventually_atTop.1
    (Hilbert16.Separation.eventually_mul_one_add_pow_le_exp 2 Q.bufferPower)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    (A.geometry_error.tends_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ,
      D = max (max (max yK y2) 3) (Real.exp (max U 0)) := ⟨_, rfl⟩
  have hD3 : 3 ≤ D := hDdef ▸ ((le_max_right _ _).trans (le_max_left _ _))
  have hDyK : yK ≤ D := hDdef ▸
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hDy2 : y2 ≤ D := hDdef ▸
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hDU : Real.exp (max U 0) ≤ D := hDdef ▸ le_max_right _ _
  let H : RateThreshold m := ⟨A.threshold.comparisons.map (fun e => (e.1, max e.2 D))⟩
  have hmap : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact ⟨e₀, he₀, rfl⟩
  obtain ⟨s₀, hs₀, hready⟩ :=
    CoupledQuantitativeControl.forward_ready_of_finite A H hmap
  refine ⟨a₀, s₀ + 1, ha₀, add_nonneg hs₀ zero_le_one, ?_⟩
  intro i z hz hgood
  let P := (A.test i).path
  let geom := (A.test i).geometry
  have hstart : geom.commonStart < z.re := by
    show (A.test i).geometry.commonStart < z.re
    linarith [hs₀]
  have hstartPath : P.start < z.re := geom.path_start.trans_lt hstart
  have hreadyAt : H.Ready P z.re := hready i z.re <| by
    show (A.test i).geometry.commonStart + s₀ ≤ z.re
    linarith [hs₀]
  have hbase : ∀ e ∈ A.threshold.comparisons, max e.2 D ≤ e.1.eval P z.re := by
    intro e he
    exact hreadyAt (e.1, max e.2 D) (List.mem_map.mpr ⟨e, he, rfl⟩)
  have hlogD (l : Fin m) : D ≤ P.referenceLog l z.re := by
    obtain ⟨e, he, heq⟩ := A.logarithm_comparisons l
    have h := hbase e he
    rw [heq] at h
    exact (le_max_right _ _).trans h
  have hgapD (j l : Fin m) (hjl : j < l) :
      D ≤ P.referenceLog j z.re - P.referenceLog l z.re := by
    obtain ⟨e, he, heq⟩ := A.gap_comparisons j l hjl
    have h := hbase e he
    rw [heq] at h
    simp only [RateExpression.eval] at h
    have h' := (le_max_right e.2 D).trans h
    linarith
  have hUle : U ≤ z.re := by
    have hs := hlogD P.smallestNode
    rw [P.smallest_log z.re hstartPath] at hs
    exact (le_max_left U (0 : ℝ)).trans (Real.exp_le_exp.mp (hDU.trans hs))
  have herr : geom.error.value z.re ≤ 1 / 2 :=
    (A.geometry_error_bound i z.re ((A.test i).geometry_backstep.ge.trans hstart.le)).trans (hU z.re hUle).le
  have hC : geom.constant ≤ Cb := (A.geometry_bound i).trans (hCbdef ▸ le_max_left _ _)
  have hf3 : 3 ≤ P.referenceLog p z.re := hD3.trans (hlogD p)
  let f := P.referenceLog p z.re
  have hpoly := hyK f (hDyK.trans (hlogD p))
  obtain ⟨hE1, hE2, hE3⟩ :=
    Hilbert16.Separation.exp_neg_budget hCbpos hε (by linarith) hKdef hpoly
  obtain ⟨sign, j, hh, hjq, hroom, htopj, -⟩ :=
    terminalGood_band_piece geom p hstart hgood
  have hdom := geom.domain_inside sign j hroom
  have hid := (geom.determination sign j).free_identity z hdom lastFree
  rw [hlast] at hid
  have hreal0 := geom.angular_real sign j p z hjq hroom
  rw [hid] at hreal0
  have hreal : |(P.freeLog z lastFree).re - f| ≤ (1 : ℝ) / 2 := hreal0.trans herr
  have hzat := Hilbert16.Separation.atHeight_signedHeight sign z
  have hatroom : atHeight sign z.re (signedHeight sign z) ∈ (geom.room sign j).domain := by
    rw [hzat]
    exact hroom
  have hzim : |z.im| = signedHeight sign z :=
    Hilbert16.Separation.abs_im_eq_signedHeight hh
  have hhC : signedHeight sign z ≤ Cb ^ 2 := by
    rw [← hzim]
    have hb := Hilbert16.Separation.innerGood_im_bound geom p hstart hgood
    exact hb.trans (pow_le_pow_left₀ geom.constant_positive.le hC 2)
  let X : ℝ := Real.exp (-f)
  let B : ℝ := Cb * (1 + f) ^ (Q.polylogPower + 1)
  have hΛ : P.rate p z.re ≤ B := by
    have hrate := Hilbert16.Separation.rate_le_one_add_pow geom (sign := sign) (j := p)
      (l := p) (u := z.re) (by rw [geom.common_start]; exact hstart) hC
      (Q.polylog_bound i) (by linarith)
    simpa [B, f] using hrate
  obtain ⟨μ, -, hψμ, hμerr, hμtilt⟩ := Hilbert16.Separation.band_phase_margin geom hjq hstart
    hatroom hh htopj (hgood sign) herr
    (fun _ => geom.collar_width_quarter sign j z.re (by rw [geom.common_start]; exact hstart))
    (fun hjlt => by linarith [hgapD j p hjlt, hD3])
    hCb1 hC hhC hΛ (Real.exp_pos (-f)).le
    (by rw [Q.epsilon_fixed i p]; exact hE1) hE2 hE3 ha₀
    (by rw [Q.epsilon_fixed i p]; exact ha₀1) ha₀2 ha₀3
  have hψeq : Hilbert16.Separation.signedPhase geom sign j p z.re (signedHeight sign z) =
      lateralSign sign * (P.freeLog z lastFree).im := by
    rw [Hilbert16.Separation.signedPhase, Hilbert16.Separation.atHeight_signedHeight, hid]
  have hψ0 := Hilbert16.Separation.signedPhase_nonnegative geom hatroom hjq hh (herr.trans (by norm_num))
  have hangle := Hilbert16.Separation.proxy_angle_of_margin (Hilbert16.Separation.abs_lateralSign sign)
    (show Complex.exp (P.freeLog z lastFree) = Complex.exp (P.freeLog z lastFree) from rfl)
    (by
      rw [sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (Real.exp_pos (-f)).le)
    (by
      rw [sub_self, norm_zero]
      norm_num)
    hreal hψeq hψ0 hψμ hμerr (by rw [hzim]; exact hμtilt) ha₀
  have hpoly2 := hy2 f (hDy2.trans (hlogD p))
  have hbasePos : 0 < 1 + f := by linarith
  have hfloor : 2 ≤ Real.exp f / (1 + f) ^ Q.bufferPower :=
    (le_div_iff₀ (pow_pos hbasePos _)).2 hpoly2
  have hden : (1 + f) ^ geom.bufferPower ≤ (1 + f) ^ Q.bufferPower :=
    pow_le_pow_right₀ (by linarith) (Q.buffer_bound i)
  have hquot : Real.exp f / (1 + f) ^ Q.bufferPower ≤
      Real.exp f / (1 + f) ^ geom.bufferPower :=
    div_le_div_of_nonneg_left (Real.exp_pos f).le (pow_pos hbasePos _) hden
  have hret := geom.retained_buffer sign j p z hjq hroom
  have hret' : Real.exp f / (1 + f) ^ geom.bufferPower ≤
      ((geom.determination sign j).scale p z).re := by
    simpa [f, FreePath.scale] using hret
  have hscale := terminal_scale_eq_exp_freeLog geom hroom lastFree hlast
  have hre : 2 ≤ (Complex.exp (P.freeLog z lastFree)).re := by
    rw [← hscale]
    exact hfloor.trans (hquot.trans hret')
  exact ⟨hangle.1, hangle.2.1, hangle.2.2, hre⟩

set_option maxHeartbeats 0 in
theorem exists_terminalIsolationSource {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (last : p.val + 1 = m)
    (earlier : EarlierTerminalZero G a)
    (hroom : ∀ sign, G.request.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell p a)).domain)
    (hearlier : ∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ G.request.ordinary.larger →
      (C.coefficient sign (Function.update ell p c)).value t = 0)
    (huses : ∀ sign, (⟨sign, PacketLabel.child p (prefixCoefficients ell p) a, none, p, .collar⟩ :
        PacketDomainUse m) ∈
        G.request.domainUses)
    (htransition : ∀ sign, ∃ budget, a < budget ∧
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈
        G.request.transitions ∧
      ∃ K : Set (ComplexSpace n), IsCompact K ∧ G.request.ordinary.larger ⊆ K ∧
        ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
          c < max 0 budget + 1 →
            K ⊆ (C.coefficient sign (Function.update ell p c)).domain) :
    Nonempty (TerminalIsolationSource G a last earlier) := by
  classical
  obtain ⟨lastFree, hlastFree⟩ := terminalLevel_free F p last
  have heventually := Hilbert16.Separation.eventually_ready_coupledFarThreshold G.control.far ()
  obtain ⟨readyStart, hready⟩ := Filter.eventually_atTop.mp heventually
  have heventuallyError : ∀ᶠ u in atTop, G.test.geometry.error.value u ≤ (1 : ℝ) / 100 :=
    G.test.geometry.error.tends_zero.eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
  obtain ⟨errorStart, herror⟩ := Filter.eventually_atTop.mp heventuallyError
  let readyErrorStart := max readyStart errorStart
  let N := terminalNarrowing G.test.geometry p last
  let transitionBudget : Bool → ℝ := fun sign => Classical.choose (htransition sign)
  have htransitionSpec (sign : Bool) :
      a < transitionBudget sign ∧
        (⟨sign, p, prefixCoefficients ell p, transitionBudget sign⟩ : TransitionRequest m) ∈
          G.request.transitions ∧
        ∃ K : Set (ComplexSpace n), IsCompact K ∧ G.request.ordinary.larger ⊆ K ∧
          ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
            c < max 0 (transitionBudget sign) + 1 →
              K ⊆ (C.coefficient sign (Function.update ell p c)).domain := by
    exact Classical.choose_spec (htransition sign)
  have hbudgetPositive (sign : Bool) : a < transitionBudget sign :=
    (htransitionSpec sign).1
  let boundedChildSet : Bool → Set ℝ := fun sign =>
    C.tree.children sign p (prefixCoefficients ell p) ∩
      Set.Iio (max 0 (transitionBudget sign) + 1)
  have hboundedChildFinite (sign : Bool) : (boundedChildSet sign).Finite := by
    apply (C.tree.children_left_finite sign p (prefixCoefficients ell p)
      (max 0 (transitionBudget sign) + 1)).subset
    intro c hc
    change c ∈ C.tree.children sign p (prefixCoefficients ell p) ∩
      Set.Iio (max 0 (transitionBudget sign) + 1) at hc
    have hlt : c < max 0 (transitionBudget sign) + 1 := by
      simpa only [Set.mem_Iio] using hc.2
    exact ⟨hc.1, le_of_lt hlt⟩
  let boundedChildren : Bool → Finset ℝ := fun sign =>
    (hboundedChildFinite sign).toFinset
  let laterChildren : Bool → Finset ℝ := fun sign =>
    (boundedChildren sign).filter (fun c => decide (a < c))
  let laterGaps : Bool → Finset ℝ := fun sign =>
    (laterChildren sign).image (fun c => c - a)
  let positiveGaps : Bool → Finset ℝ := fun sign =>
    insert (transitionBudget sign - a) (laterGaps sign)
  have hpositiveGapsNonempty (sign : Bool) : (positiveGaps sign).Nonempty :=
    ⟨transitionBudget sign - a, Finset.mem_insert_self _ _⟩
  let minimumGap : Bool → ℝ := fun sign =>
    (positiveGaps sign).min' (hpositiveGapsNonempty sign)
  have hminimumGapPositive (sign : Bool) : 0 < minimumGap sign := by
    change 0 < (positiveGaps sign).min' (hpositiveGapsNonempty sign)
    have hmem := Finset.min'_mem (positiveGaps sign) (hpositiveGapsNonempty sign)
    rcases Finset.mem_insert.mp hmem with heq | hgap
    · rw [heq]
      linarith [hbudgetPositive sign]
    · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hgap
      rw [← heq]
      exact sub_pos.mpr (of_decide_eq_true (Finset.mem_filter.mp hc).2)
  let globalGap : ℝ := min (minimumGap true) (minimumGap false)
  have hglobalGapPositive : 0 < globalGap :=
    lt_min (hminimumGapPositive true) (hminimumGapPositive false)
  have hglobalGapLe (sign : Bool) : globalGap ≤ minimumGap sign := by
    cases sign <;> simp [globalGap]
  let marginLower : ℝ := Real.exp (-(1 / 100 : ℝ)) * G.test.geometry.epsilon p / 2
  have hmarginLowerPositive : 0 < marginLower := by
    dsimp [marginLower]
    exact div_pos (mul_pos (Real.exp_pos _) (G.test.geometry.epsilon_positive p))
      (by norm_num)
  let sourcePrecision : ℝ := min (G.coupled.sourcePrecision / 2)
    (globalGap * marginLower / 2)
  have hsourcePrecisionPositive : 0 < sourcePrecision := by
    dsimp [sourcePrecision]
    exact lt_min (div_pos G.coupled.sourcePrecision_positive (by norm_num))
      (div_pos (mul_pos hglobalGapPositive hmarginLowerPositive) (by norm_num))
  let sourceErrorTolerance := G.coupled.sourcePrecision ^ 2 / (2 * (1 + |a|))
  have hsourceErrorTolerancePositive : 0 < sourceErrorTolerance := by
    dsimp [sourceErrorTolerance]
    apply div_pos
    · exact sq_pos_of_pos G.coupled.sourcePrecision_positive
    · positivity
  have heventuallySourceError : ∀ᶠ u in atTop,
      G.test.geometry.error.value u ≤ sourceErrorTolerance :=
    G.test.geometry.error.tends_zero.eventually
      (ge_mem_nhds hsourceErrorTolerancePositive)
  obtain ⟨sourceErrorTailStart, hsourceError⟩ :=
    Filter.eventually_atTop.mp heventuallySourceError
  obtain ⟨cutoffReady⟩ := exists_terminalCutoffStart G a last
    G.coupled.sourcePrecision G.coupled.sourcePrecision_positive
  let sourceErrorStart := max
    (max G.test.geometry.commonStart sourceErrorTailStart) cutoffReady.start
  have hsourceErrorAfter : ∀ u, sourceErrorStart ≤ u →
      G.test.geometry.error.value u ≤ sourceErrorTolerance := by
    intro u hu
    exact hsourceError u
      ((le_max_right G.test.geometry.commonStart sourceErrorTailStart).trans
        ((le_max_left (max G.test.geometry.commonStart sourceErrorTailStart)
          cutoffReady.start).trans hu))
  have hsourceReferenceCompact : IsCompact
      (Set.Icc G.test.geometry.commonStart sourceErrorStart) := isCompact_Icc
  have hsourceReferenceContinuous : ContinuousOn (G.test.path.referenceLog p)
      (Set.Icc G.test.geometry.commonStart sourceErrorStart) :=
    (G.test.path.referenceLog_smooth p).continuous.continuousOn
  obtain ⟨sourceReferenceBound, hsourceReferenceBound⟩ :=
    hsourceReferenceCompact.exists_bound_of_continuousOn hsourceReferenceContinuous
  have hsourceReferenceBoundNonneg : 0 ≤ sourceReferenceBound := by
    have hpoint := hsourceReferenceBound G.test.geometry.commonStart
      ⟨le_rfl, (le_max_left G.test.geometry.commonStart sourceErrorTailStart).trans
        (le_max_left (max G.test.geometry.commonStart sourceErrorTailStart)
          cutoffReady.start)⟩
    exact (norm_nonneg _).trans hpoint
  let sourceFactorConstant := |a| *
    Real.exp (G.test.geometry.constant * sourceReferenceBound)
  have hsourceFactorConstantNonneg : 0 ≤ sourceFactorConstant := by
    dsimp [sourceFactorConstant]
    positivity
  let compactOrdinary : Bool → Set (ComplexSpace n) := fun sign =>
    Classical.choose ((htransitionSpec sign).2.2)
  have compactSpec (sign : Bool) :
      IsCompact (compactOrdinary sign) ∧ G.request.ordinary.larger ⊆ compactOrdinary sign ∧
        ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
          c < max 0 (transitionBudget sign) + 1 →
            compactOrdinary sign ⊆ (C.coefficient sign (Function.update ell p c)).domain :=
    Classical.choose_spec ((htransitionSpec sign).2.2)
  have hcoeffMajorant : ∀ sign, ∃ B : ℝ, 0 ≤ B ∧
      ∀ c ∈ boundedChildren sign, ∀ x ∈ compactOrdinary sign,
        ‖(C.coefficient sign (Function.update ell p c)).value x‖ ≤ B := by
    intro sign
    let germ : ℝ → ComplexOrdinaryGerm b := fun c =>
      (C.tree.array sign).coeff
        (exponentOfCoordinates m (Function.update ell p c))
    let coeff : ∀ c, OrdinaryCoefficient n b (germ c) := fun c =>
      C.coefficient sign (Function.update ell p c)
    have hdomains : ∀ c ∈ boundedChildren sign,
        compactOrdinary sign ⊆ (coeff c).domain := by
      intro c hc
      have hcset := (hboundedChildFinite sign).mem_toFinset.mp hc
      change c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧
        c < max 0 (transitionBudget sign) + 1 at hcset
      simpa [coeff] using
        (compactSpec sign).2.2 c (Or.inr hcset.1) hcset.2
    simpa [coeff] using terminalFiniteCoefficient_value_majorant (g := germ) coeff
      (compactSpec sign).1 (boundedChildren sign) hdomains
  obtain ⟨Btrue, hBtrue, hBtrueBound⟩ := hcoeffMajorant true
  obtain ⟨Bfalse, hBfalse, hBfalseBound⟩ := hcoeffMajorant false
  let coefficientBound : ℝ := max Btrue Bfalse
  let childCount : ℝ := max (boundedChildren true).card (boundedChildren false).card
  have hchildCountNonneg : 0 ≤ childCount := by
    dsimp [childCount]
    positivity
  have hcoefficientBoundNonneg : 0 ≤ coefficientBound := by
    dsimp [coefficientBound]
    exact le_trans hBtrue (le_max_left _ _)
  have hproductNonneg : 0 ≤ childCount * coefficientBound :=
    mul_nonneg hchildCountNonneg hcoefficientBoundNonneg
  have hjetMajorant : ∀ sign, ∃ B : ℝ, 0 ≤ B ∧
      ∀ c ∈ boundedChildren sign, ∀ word ∈ G.request.derivatives,
        ∀ x : ComplexSpace (n + k), terminalOrdinaryProjection x ∈ compactOrdinary sign →
          ‖complexIndependentJet word
            (fun y => (C.coefficient sign (Function.update ell p c)).value
              (terminalOrdinaryProjection y)) x‖ ≤ B := by
    intro sign
    let germ : ℝ → ComplexOrdinaryGerm b := fun c =>
      (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c))
    let coeff : ∀ c, OrdinaryCoefficient n b (germ c) := fun c =>
      C.coefficient sign (Function.update ell p c)
    have hdomains : ∀ c ∈ boundedChildren sign,
        compactOrdinary sign ⊆ (coeff c).domain := by
      intro c hc
      have hcset := (hboundedChildFinite sign).mem_toFinset.mp hc
      change c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧
        c < max 0 (transitionBudget sign) + 1 at hcset
      simpa [coeff] using (compactSpec sign).2.2 c (Or.inr hcset.1) hcset.2
    simpa [coeff] using terminalFiniteCoefficient_jet_majorant (g := germ) coeff
      (compactSpec sign).1 (boundedChildren sign) G.request.derivatives hdomains
  obtain ⟨jetBtrue, hjetBtrue, hjetBtrueBound⟩ := hjetMajorant true
  obtain ⟨jetBfalse, hjetBfalse, hjetBfalseBound⟩ := hjetMajorant false
  let jetBound : ℝ := max jetBtrue jetBfalse
  have hjetBoundNonneg : 0 ≤ jetBound := by
    dsimp [jetBound]
    exact le_trans hjetBtrue (le_max_left _ _)
  let childAbsSum : Bool → ℝ := fun sign =>
    Finset.sum (boundedChildren sign) (fun c => |a - c|)
  let scaleFactor : ℝ :=
    max (max 1 |a|) (max (childAbsSum true) (childAbsSum false))
  have hscaleFactorGe : 1 ≤ scaleFactor := by
    dsimp [scaleFactor]
    exact le_trans (le_max_left (1 : ℝ) |a|) (le_max_left _ _)
  let wordInflation : ℝ := Finset.sum G.request.derivatives
    (fun w => (2 : ℝ) ^ w.length * scaleFactor ^ w.length)
  have hwordInflationNonneg : 0 ≤ wordInflation := by
    dsimp [wordInflation]
    refine Finset.sum_nonneg ?_
    intro w _
    exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (pow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hscaleFactorGe) _)
  let jetInflation : ℝ :=
    wordInflation * (G.coupled.bounds.constant + childCount * jetBound)
  have hjetInflationNonneg : 0 ≤ jetInflation := by
    dsimp [jetInflation]
    exact mul_nonneg hwordInflationNonneg
      (add_nonneg G.coupled.bounds.constant_positive.le
        (mul_nonneg hchildCountNonneg hjetBoundNonneg))
  let terminalConstant : ℝ :=
    G.coupled.commonBound * Real.exp sourceFactorConstant +
      G.coupled.bounds.constant + childCount * coefficientBound + jetInflation + 1
  have hterminalConstantFormula : terminalConstant =
      G.coupled.commonBound * Real.exp sourceFactorConstant +
        G.coupled.bounds.constant + childCount * coefficientBound + jetInflation + 1 := rfl
  have hterminalConstantPositive : 0 < terminalConstant := by
    dsimp [terminalConstant]
    have hsourceTerm : 0 < G.coupled.commonBound * Real.exp sourceFactorConstant :=
      mul_pos G.coupled.commonBound_positive (Real.exp_pos _)
    have hstep1 : G.coupled.commonBound * Real.exp sourceFactorConstant ≤
        G.coupled.commonBound * Real.exp sourceFactorConstant +
          G.coupled.bounds.constant :=
      le_add_of_nonneg_right G.coupled.bounds.constant_positive.le
    have hstep2 : G.coupled.commonBound * Real.exp sourceFactorConstant +
        G.coupled.bounds.constant ≤
        G.coupled.commonBound * Real.exp sourceFactorConstant +
          G.coupled.bounds.constant + childCount * coefficientBound :=
      le_add_of_nonneg_right hproductNonneg
    have hstep3 : G.coupled.commonBound * Real.exp sourceFactorConstant +
        G.coupled.bounds.constant + childCount * coefficientBound ≤
        G.coupled.commonBound * Real.exp sourceFactorConstant +
          G.coupled.bounds.constant + childCount * coefficientBound + jetInflation :=
      le_add_of_nonneg_right hjetInflationNonneg
    have hstep4 : G.coupled.commonBound * Real.exp sourceFactorConstant +
        G.coupled.bounds.constant + childCount * coefficientBound + jetInflation ≤
        G.coupled.commonBound * Real.exp sourceFactorConstant +
          G.coupled.bounds.constant + childCount * coefficientBound + jetInflation + 1 :=
      le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)
    exact lt_of_lt_of_le hsourceTerm (hstep1.trans (hstep2.trans (hstep3.trans hstep4)))
  have hcommonBoundLe : G.coupled.commonBound * Real.exp sourceFactorConstant ≤
      terminalConstant := by
    dsimp [terminalConstant]
    have htailNonneg : 0 ≤ G.coupled.bounds.constant +
        childCount * coefficientBound + jetInflation + 1 :=
      add_nonneg
        (add_nonneg
          (add_nonneg G.coupled.bounds.constant_positive.le hproductNonneg)
          hjetInflationNonneg)
        (by norm_num : (0 : ℝ) ≤ 1)
    calc
      G.coupled.commonBound * Real.exp sourceFactorConstant ≤
          G.coupled.commonBound * Real.exp sourceFactorConstant +
            (G.coupled.bounds.constant + childCount * coefficientBound +
              jetInflation + 1) :=
        le_add_of_nonneg_right htailNonneg
      _ = G.coupled.commonBound * Real.exp sourceFactorConstant +
            G.coupled.bounds.constant + childCount * coefficientBound +
              jetInflation + 1 := by ring
  have hjetLe : jetInflation ≤ terminalConstant := by
    have hrestNonneg : 0 ≤ G.coupled.commonBound * Real.exp sourceFactorConstant +
        G.coupled.bounds.constant + childCount * coefficientBound + 1 := by
      have hsource : 0 ≤ G.coupled.commonBound * Real.exp sourceFactorConstant :=
        mul_nonneg G.coupled.commonBound_positive.le (Real.exp_pos _).le
      exact add_nonneg
        (add_nonneg (add_nonneg hsource G.coupled.bounds.constant_positive.le)
          hproductNonneg)
        (by norm_num : (0 : ℝ) ≤ 1)
    calc
      jetInflation ≤ jetInflation +
          (G.coupled.commonBound * Real.exp sourceFactorConstant +
            G.coupled.bounds.constant + childCount * coefficientBound + 1) :=
        le_add_of_nonneg_right hrestNonneg
      _ = terminalConstant := by
        rw [hterminalConstantFormula]
        ring
  let left := max (max (G.test.path.start + 1) G.test.geometry.commonStart)
    (max readyErrorStart (G.test.workingAnchor - G.request.backstep))
  let normalizer : ℂ → ℂ := fun z =>
    Complex.exp ((a : ℂ) * Complex.exp (G.test.path.freeLog z lastFree))
  let value : Bool → ℂ → ℂ := fun sign z =>
    (G.coupled.packet () sign).value z * normalizer z
  have hleftStart : G.test.path.start < left := by
    have hinner : G.test.path.start <
        max (G.test.path.start + 1) G.test.geometry.commonStart :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    exact lt_of_lt_of_le hinner (le_max_left _ _)
  have hleftCommon : G.test.geometry.commonStart ≤ left :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hreadyStart : readyStart ≤ left :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have herrorStart : errorStart ≤ left :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hwLeft : G.test.workingAnchor - G.request.backstep ≤ left :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hwindow (u : ℝ) (hu : left ≤ u) : G.test.InWindow G.coupled.bounds.threshold u :=
    ⟨hwLeft.trans hu, G.control.far.packet_ready () u (hready u (hreadyStart.trans hu))⟩
  let cutN := Hilbert16.PackageProofs.TerminalIsolation.terminalTailNarrowing N left hleftCommon
  have hcut (sign : Bool) : terminalCoupledDomain cutN.geometry sign p =
      terminalCoupledDomain N.geometry sign p ∩ {z | left < z.re} :=
    Hilbert16.PackageProofs.TerminalIsolation.terminalTail_domain N left hleftCommon sign
  have hcutCollar (sign : Bool) {z : ℂ} (hz : z ∈ (cutN.geometry.room sign p).collar) :
      z ∈ (N.geometry.room sign p).collar ∧ left < z.re :=
    Hilbert16.PackageProofs.TerminalIsolation.terminalTail_collar N left hleftCommon sign hz
  have hnormalizer : AnalyticOnNhd ℂ normalizer G.test.path.domain := by
    simpa only [normalizer] using terminalNormalizer_analytic lastFree a
  have hnormalizerSmooth : ContDiffOn ℝ 1 normalizer G.test.path.domain :=
    AnalyticOnNhd.contDiffOn_of_completeSpace (n := (1 : ℕ∞))
      (AnalyticOnNhd.restrictScalars (𝕜 := ℝ) hnormalizer)
  have hvalueSmooth : ∀ sign,
      ContDiffOn ℝ 1 (value sign) (terminalCoupledDomain cutN.geometry sign p) := by
    intro sign
    have hG : ContDiffOn ℝ 1 (G.coupled.packet () sign).value
        (terminalCoupledDomain cutN.geometry sign p) := fun z hz =>
      ((G.coupled.packet () sign).smooth z (cutN.coupled_subset sign hz.1)
        (hwindow _ ((hcut sign).subset hz).2.le)).contDiffWithinAt
    have hpath : terminalCoupledDomain cutN.geometry sign p ⊆ G.test.path.domain := by
      intro z hz
      obtain ⟨j, _, hroom, _⟩ := hz.1
      exact G.test.geometry.path_domain sign j (cutN.domains sign j hroom)
    exact hG.mul (hnormalizerSmooth.mono hpath)
  let Ω := fun sign => {z ∈ (N.geometry.room sign p).collar | left < z.re}
  have hprefix (sign : Bool) {z : ℂ} (hz : z ∈ Ω sign) :
      z ∈ (G.evaluation ()).domain sign ⟨p.castSucc, prefixCoefficients ell p⟩ := by
    have h := terminalNarrowRoom_collar_subset G.test.geometry p sign p hz.1
    exact (G.coupled.bounds.coverage () z (hwindow _ hz.2.le)).1 sign _
      (Or.inl ⟨p, prefixCoefficients ell p, rfl, G.control.raw_labels sign p le_rfl,
        BandRoom.fringe_subset_belowSide _ (terminalRoom_collar_subset_fringe _ h)⟩)
  have hchildDomain (sign : Bool) {z : ℂ} (hz : z ∈ Ω sign) :
      z ∈ (G.evaluation ()).domain sign (PacketLabel.child p (prefixCoefficients ell p) a) := by
    exact (G.coupled.bounds.coverage () z (hwindow _ hz.2.le)).1 sign _
      (Or.inr ⟨_, huses sign, rfl, rfl, rfl, Or.inr (Or.inr last),
        terminalNarrowRoom_collar_subset G.test.geometry p sign p hz.1⟩)
  have hEval : ∀ sign, FormulaEvaluation (G.evaluation ())
      (childIsolationFormula C sign p ell a) (Ω sign) := fun sign =>
    terminalFormulaEvaluation (G.evaluation ()) sign p ell a
      (fun z hz => N.domains sign p hz.1.1) (fun _ hz => hprefix sign hz)
      (fun _ hz => hchildDomain sign hz)
  have hIso : ∀ sign word, word ∈ G.request.derivatives → ∀ z,
      z ∈ (N.geometry.room sign p).collar → left < z.re →
        ‖(hEval sign).jet word z‖ ≤ terminalConstant *
          Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
    intro sign word hword z hz hzleft
    let budget : ℝ := transitionBudget sign
    have hab : a < budget := hbudgetPositive sign
    have hrequest := (htransitionSpec sign).2.1
    obtain ⟨K, hK, hordinary, hcoeff⟩ := (htransitionSpec sign).2.2
    let t : TransitionRequest m := ⟨sign, p, prefixCoefficients ell p, budget⟩
    have hrequest' : t ∈ G.request.transitions := by simpa [t] using hrequest
    let Tr := G.coupled.bounds.transition t hrequest'
    have hzold : z ∈ (G.test.geometry.room sign p).collar :=
      terminalNarrowRoom_collar_subset G.test.geometry p sign p hz
    have hzfringe : z ∈ (G.test.geometry.room sign p).fringe :=
      terminalRoom_collar_subset_fringe (G.test.geometry.room sign p) hzold
    have hreadyFar : G.control.far.threshold.Ready G.test.path z.re :=
      hready z.re (hreadyStart.trans hzleft.le)
    have hreadyBounds : G.coupled.bounds.threshold.Ready G.test.path z.re :=
      G.control.far.packet_ready () z.re hreadyFar
    have herrorZ : G.test.geometry.error.value z.re ≤ 1 / 100 :=
      herror z.re (herrorStart.trans hzleft.le)
    have hrate : 0 < G.test.path.rate p z.re :=
      G.test.geometry.rates_positive sign p z.re hzold.1.1
    have hwidth := G.test.geometry.collar_width_quarter sign p z.re hzold.1.1
    have hthin := terminalQuarterCollarThin (G.test.path.rate p z.re)
      (G.test.geometry.epsilon p) ((G.test.geometry.room sign p).collarWidth z.re)
      (G.test.geometry.error.value z.re) hrate (G.test.geometry.epsilon_positive p).le
      (G.test.geometry.error.nonnegative z.re) herrorZ hwidth
    have hscaleLower := terminalCollarScale_re_lower G.test.geometry sign p z hzold hthin
    have hadmitted : z ∈ G.test.admittedRegion G.coupled.bounds.threshold sign p .fringe :=
      ⟨hzfringe, hwindow _ hzleft.le⟩
    have htail := Tr.estimate () word hword z hadmitted
    let margin := Real.exp (-G.test.geometry.error.value z.re) * G.test.geometry.epsilon p / 2
    have hRe : margin * G.test.path.joinCost p z.re ≤
        ((G.test.geometry.determination sign p).scale p z).re := by
      simpa [margin, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaleLower
    have hscaledTail := terminalScaledRemainderConst budget a margin
      (G.test.path.joinCost p z.re) G.coupled.bounds.constant
      ((G.test.geometry.determination sign p).scale p z)
      ((Tr.evaluation ()).jet word z) hab.le hRe G.coupled.bounds.constant_positive.le htail
    have hmarginLowerLe : marginLower ≤ margin := by
      have hexp : Real.exp (-(1 / 100 : ℝ)) ≤
          Real.exp (-G.test.geometry.error.value z.re) := by
        apply Real.exp_le_exp.mpr
        linarith
      dsimp [marginLower, margin]
      calc
        Real.exp (-(1 / 100 : ℝ)) * G.test.geometry.epsilon p / 2 =
            Real.exp (-(1 / 100 : ℝ)) * (G.test.geometry.epsilon p / 2) := by ring
        _ ≤ Real.exp (-G.test.geometry.error.value z.re) *
              (G.test.geometry.epsilon p / 2) :=
            mul_le_mul_of_nonneg_right hexp
              (div_nonneg (G.test.geometry.epsilon_positive p).le (by norm_num))
        _ = Real.exp (-G.test.geometry.error.value z.re) *
              G.test.geometry.epsilon p / 2 := by ring
    have hminimumGapBudget : minimumGap sign ≤ budget - a := by
      dsimp [minimumGap]
      exact Finset.min'_le (positiveGaps sign) (budget - a)
        (Finset.mem_insert_self _ _)
    have hglobalGapBudget : globalGap ≤ budget - a :=
      (hglobalGapLe sign).trans (by simpa [budget, transitionBudget] using hminimumGapBudget)
    have hsourceBudgetMargin : sourcePrecision ≤ (budget - a) * margin := by
      have hsourceGap : sourcePrecision ≤ globalGap * marginLower / 2 := by
        dsimp [sourcePrecision]
        exact min_le_right _ _
      have hgapNonneg : 0 ≤ budget - a := sub_nonneg.mpr hab.le
      have hglobalMarginNonneg : 0 ≤ globalGap * marginLower :=
        mul_nonneg hglobalGapPositive.le hmarginLowerPositive.le
      calc
        sourcePrecision ≤ globalGap * marginLower / 2 := hsourceGap
        _ ≤ globalGap * marginLower := by
          exact div_le_self hglobalMarginNonneg (by norm_num : (1 : ℝ) ≤ 2)
        _ ≤ (budget - a) * marginLower :=
          mul_le_mul_of_nonneg_right hglobalGapBudget hmarginLowerPositive.le
        _ ≤ (budget - a) * margin := mul_le_mul_of_nonneg_left hmarginLowerLe hgapNonneg
    have hjoinNonneg : 0 ≤ G.test.path.joinCost p z.re :=
      div_nonneg (Real.exp_pos _).le hrate.le
    by_cases hwordZero : word = []
    · subst word
      have hscaledTailBound :
          ‖Complex.exp ((a : ℂ) * (G.test.geometry.determination sign p).scale p z) *
            (Tr.evaluation ()).jet [] z‖ ≤
              G.coupled.bounds.constant *
                Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
        calc
          _ ≤ G.coupled.bounds.constant *
              Real.exp (-(budget - a) * margin * G.test.path.joinCost p z.re) := hscaledTail
          _ ≤ G.coupled.bounds.constant *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
            apply mul_le_mul_of_nonneg_left _ G.coupled.bounds.constant_positive.le
            apply Real.exp_le_exp.mpr
            have hmul := mul_le_mul_of_nonneg_right hsourceBudgetMargin hjoinNonneg
            linarith
      let terms := Tr.truncation.terms.toList
      let remTerms := terms.filter (· ≠ a)
      have htermsNodup : terms.Nodup := by
        simpa [terms] using (Finset.nodup_toList Tr.truncation.terms)
      let reading : PacketAtom C → ComplexSpace (n + k) → ℂ :=
        fun atom _ => (PacketAtom.evaluation (G.evaluation ())) atom |>.jet [] z
      obtain ⟨vIso, hEvalJet, hEvalAtoms⟩ :=
        terminalFormula_empty_at_atoms (hEval sign) ⟨hz, hzleft⟩
      have hlogAtom : PacketAtom.logarithm (C := C) sign p p ∈
          (childIsolationFormula C sign p ell a).atoms := by
        simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg,
          PacketFormula.atoms]
      have hprefixAtom : PacketAtom.raw (C := C) sign
          ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
            (childIsolationFormula C sign p ell a).atoms := by
        simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg,
          PacketFormula.atoms]
      have hselectedAtom : PacketAtom.raw (C := C) sign
          (PacketLabel.child p (prefixCoefficients ell p) a) ∈
            (childIsolationFormula C sign p ell a).atoms := by
        simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg,
          PacketFormula.atoms]
      have hEvalFormula : (hEval sign).jet [] z =
          (childIsolationFormula C sign p ell a).eval reading (G.test.input z) := by
        calc
          _ = (childIsolationFormula C sign p ell a).eval vIso (G.test.input z) := hEvalJet
          _ = Complex.exp ((a : ℂ) * Complex.exp
                (vIso (.logarithm sign p p) (G.test.input z))) *
              vIso (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) (G.test.input z) -
              vIso (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a))
                (G.test.input z) := terminalFormula_eval vIso sign p ell a (G.test.input z)
          _ = Complex.exp ((a : ℂ) * Complex.exp
                (reading (.logarithm sign p p) (G.test.input z))) *
              reading (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) (G.test.input z) -
              reading (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a))
                (G.test.input z) := by
              rw [hEvalAtoms _ hlogAtom, hEvalAtoms _ hprefixAtom,
                hEvalAtoms _ hselectedAtom]
          _ = (childIsolationFormula C sign p ell a).eval reading (G.test.input z) :=
              (terminalFormula_eval reading sign p ell a (G.test.input z)).symm
      have hTrRead := terminalTransition_empty_jet_at_reading
        sign p ell terms (Tr.evaluation ()) hadmitted
      let Z : ℂ := (G.test.geometry.determination sign p).scale p z
      have hZRead : Complex.exp (reading (.logarithm sign p p) (G.test.input z)) = Z := by
        change Complex.exp (((G.evaluation ()).logarithm sign p p).jet [] z) = _
        rw [(G.evaluation ()).logarithm_identity sign p p z hzold.1]
        simpa [Z, BandDetermination.scale]
      have hEvalDiff : (hEval sign).jet [] z -
          Complex.exp ((a : ℂ) * Z) * (Tr.evaluation ()).jet [] z =
            (childIsolationFormula C sign p ell a).eval reading (G.test.input z) -
              Complex.exp ((a : ℂ) * Z) *
                (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
                  reading (G.test.input z) := by
        rw [hEvalFormula, hTrRead]
      let rawChildJet : ℝ → ℂ := fun c =>
        ((G.evaluation ()).raw sign
          (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] z
      have hAll :
          (childIsolationFormula C sign p ell a).eval reading (G.test.input z) -
              Complex.exp ((a : ℂ) * Z) *
                (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
                  reading (G.test.input z) =
            (terms.map fun (c : ℝ) =>
              Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum -
                rawChildJet a := by
        have h := terminalChildIsolation_all_terms reading sign p ell a terms
          (G.test.input z)
        dsimp only at h
        rw [hZRead] at h
        simpa [rawChildJet, reading, PacketAtom.evaluation] using h
      have hAllDiff : (hEval sign).jet [] z -
          Complex.exp ((a : ℂ) * Z) * (Tr.evaluation ()).jet [] z =
            (terms.map fun (c : ℝ) =>
              Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum -
                rawChildJet a := by
        calc
          _ = (childIsolationFormula C sign p ell a).eval reading (G.test.input z) -
                Complex.exp ((a : ℂ) * Z) *
                  (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
                    reading (G.test.input z) := hEvalDiff
          _ = _ := hAll
      have hordinaryRange := G.test.room_ordinary_range hzold.1
      have hordinaryK : G.test.ordinary.value z ∈ compactOrdinary sign :=
        (compactSpec sign).2.1 hordinaryRange.2
      have hchildData (c : ℝ) (hc : c ∈ terms) :
          c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧
            c < max 0 budget + 1 ∧ c ∈ boundedChildren sign := by
        have hcFin : c ∈ Tr.truncation.terms := by
          exact Finset.mem_toList.mp (by simpa [terms] using hc)
        have hExact := (Tr.truncation.exact_terms c).mp hcFin
        have hBudget := Tr.truncation_terms c hcFin
        have hBudget' : c < max 0 budget + 1 := by simpa [t, budget] using hBudget
        have hset : c ∈ boundedChildSet sign := ⟨hExact.1, hBudget'⟩
        exact ⟨hExact.1, hBudget', (hboundedChildFinite sign).mem_toFinset.mpr hset⟩
      have hcoeffRoom (c : ℝ) (hc : c ∈ terms) :
          G.request.ordinary.larger ⊆
            (C.coefficient sign (Function.update ell p c)).domain := by
        obtain ⟨hcChild, hcBudget, _⟩ := hchildData c hc
        calc
          _ ⊆ compactOrdinary sign := (compactSpec sign).2.1
          _ ⊆ (C.coefficient sign (Function.update ell p c)).domain :=
            (compactSpec sign).2.2 c (Or.inr hcChild) hcBudget
      have hrawEqValue (c : ℝ) (hc : c ∈ terms) :
          rawChildJet c =
            (C.coefficient sign (Function.update ell p c)).value
              (G.test.ordinary.value z) := by
        have hAtom := terminalTransition_child_atom_mem (C := C) sign p
          (prefixCoefficients ell p) terms hc
        have hzRaw := (Tr.evaluation ()).atom_domains
          (PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)) hAtom hadmitted
        exact terminalRawValue_eq_coefficient G sign c last hzold.1 hzRaw
          (hcoeffRoom c hc)
      have hrawBound : ∀ c ∈ terms, ‖rawChildJet c‖ ≤ coefficientBound := by
        intro c hc
        obtain ⟨_, _, hcBounded⟩ := hchildData c hc
        change ‖rawChildJet c‖ ≤ coefficientBound
        rw [hrawEqValue c hc]
        cases sign with
        | false =>
            exact (hBfalseBound c hcBounded (G.test.ordinary.value z) hordinaryK).trans
              (by dsimp [coefficientBound]; exact le_max_right _ _)
        | true =>
            exact (hBtrueBound c hcBounded (G.test.ordinary.value z) hordinaryK).trans
              (by dsimp [coefficientBound]; exact le_max_left _ _)
      have hgapRemainder : ∀ c ∈ remTerms, a < c →
          sourcePrecision ≤ (c - a) * margin := by
        intro c hc hca
        have hcTerms : c ∈ terms := (List.mem_filter.mp hc).1
        obtain ⟨_, _, hcBounded⟩ := hchildData c hcTerms
        have hLater : c ∈ laterChildren sign := by
          apply Finset.mem_filter.mpr
          exact ⟨hcBounded, by simp [hca]⟩
        have hGap : c - a ∈ laterGaps sign :=
          Finset.mem_image.mpr ⟨c, hLater, rfl⟩
        have hmin := Finset.min'_le (positiveGaps sign) (c - a)
          (Finset.mem_insert_of_mem hGap)
        have hglobal : globalGap ≤ c - a := (hglobalGapLe sign).trans hmin
        have hsourceHalf : sourcePrecision ≤ globalGap * marginLower / 2 := by
          dsimp [sourcePrecision]
          exact min_le_right _ _
        have hglobalProduct : globalGap * marginLower ≤ (c - a) * marginLower :=
          mul_le_mul_of_nonneg_right hglobal hmarginLowerPositive.le
        have hhalfLe : globalGap * marginLower / 2 ≤ globalGap * marginLower := by
          exact div_le_self
            (mul_nonneg hglobalGapPositive.le hmarginLowerPositive.le)
            (by norm_num : (1 : ℝ) ≤ 2)
        calc
          sourcePrecision ≤ globalGap * marginLower / 2 := hsourceHalf
          _ ≤ globalGap * marginLower := hhalfLe
          _ ≤ (c - a) * marginLower := hglobalProduct
          _ ≤ (c - a) * margin :=
            mul_le_mul_of_nonneg_left hmarginLowerLe (sub_nonneg.mpr hca.le)
      have hzeroRemainder : ∀ c ∈ remTerms, ¬ a < c → rawChildJet c = 0 := by
        intro c hc hnot
        have hcTerms : c ∈ terms := (List.mem_filter.mp hc).1
        have hne : c ≠ a := of_decide_eq_true (List.mem_filter.mp hc).2
        have hcle : c ≤ a := le_of_not_gt hnot
        have hca : c < a := by
          rcases lt_or_eq_of_le hcle with h | h
          · exact h
          · exact (hne h).elim
        obtain ⟨hcChild, _, _⟩ := hchildData c hcTerms
        have hEarlier : c ∈ earlierChildSet C p ell a := by
          change (c ∈ C.tree.children true p (prefixCoefficients ell p) ∨
            c ∈ C.tree.children false p (prefixCoefficients ell p)) ∧ c < a
          cases sign with
          | false => exact ⟨Or.inr hcChild, hca⟩
          | true => exact ⟨Or.inl hcChild, hca⟩
        have hzeroCoeff := hearlier c hEarlier sign (G.test.ordinary.value z)
          hordinaryRange.2
        rw [hrawEqValue c hcTerms]
        exact hzeroCoeff
      have hIsoRemainder : (hEval sign).jet [] z -
          Complex.exp ((a : ℂ) * Z) * (Tr.evaluation ()).jet [] z =
            (remTerms.map fun (c : ℝ) =>
              Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum := by
        by_cases haTerm : a ∈ Tr.truncation.terms
        · have haList : a ∈ terms := by
            simpa [terms] using (Finset.mem_toList.mpr haTerm)
          have hsplit := terminalChildIsolation_sub_scaled_transition reading sign p ell a
            terms htermsNodup haList (G.test.input z)
          calc
            _ = (childIsolationFormula C sign p ell a).eval reading (G.test.input z) -
                Complex.exp ((a : ℂ) * Z) *
                  (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
                    reading (G.test.input z) := hEvalDiff
            _ = _ := by
              dsimp only at hsplit
              rw [hZRead] at hsplit
              simpa [remTerms, rawChildJet, reading, PacketAtom.evaluation] using hsplit
        · have haNotTerms : a ∉ terms := by
            intro haList
            exact haTerm (Finset.mem_toList.mp (by simpa [terms] using haList))
          have hcutoff : a < Tr.truncation.cutoff :=
            hab.trans Tr.truncation.deeper
          have haNotChild : a ∉ C.tree.children sign p (prefixCoefficients ell p) := by
            intro haChild
            have haFin : a ∈ Tr.truncation.terms :=
              (Tr.truncation.exact_terms a).2 ⟨haChild, hcutoff⟩
            exact haNotTerms (by simpa [terms] using (Finset.mem_toList.mpr haFin))
          have hzSelected : z ∈ (G.evaluation ()).domain sign
              (PacketLabel.child p (prefixCoefficients ell p) a) :=
            (hEval sign).atom_domains
              (PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a))
              hselectedAtom ⟨hz, hzleft⟩
          obtain ⟨W, r, _, hzW, _, hlocal⟩ :=
            ((G.evaluation ()).raw sign
              (PacketLabel.child p (prefixCoefficients ell p) a)).locally_represented z hzSelected
          obtain ⟨hin, hjets⟩ := hlocal z ⟨hzW, hzSelected⟩
          have hselectedValueZero := C.absent_raw sign p (prefixCoefficients ell p) a
            haNotChild r (G.test.input z) hin
          have hselectedJetZero : rawChildJet a = 0 := by
            change ((G.evaluation ()).raw sign
              (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z = 0
            have hjet0 : ((G.evaluation ()).raw sign
                (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z =
                  (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).value
                    r (G.test.input z) := by
              simpa only [complexIndependentJet] using hjets []
            rw [hjet0]
            exact hselectedValueZero
          have hfilter : terms.filter (· ≠ a) = terms :=
            terminalFilter_ne_of_not_mem haNotTerms
          calc
            _ = (terms.map fun (c : ℝ) =>
                  Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum -
                    rawChildJet a := hAllDiff
            _ = (remTerms.map fun (c : ℝ) =>
                  Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum := by
                    rw [hselectedJetZero]
                    simp [remTerms, hfilter]
      have hTrSubset : Tr.truncation.terms ⊆ boundedChildren sign := by
        intro c hc
        have hcTerms : c ∈ terms := by
          simpa [terms] using (Finset.mem_toList.mpr hc)
        exact (hchildData c hcTerms).2.2
      have hremLengthNat : remTerms.length ≤ (boundedChildren sign).card := by
        calc
          remTerms.length ≤ terms.length := List.length_filter_le _ _
          _ = Tr.truncation.terms.card := by simp [terms]
          _ ≤ (boundedChildren sign).card := Finset.card_le_card hTrSubset
      have hremLength : (remTerms.length : ℝ) ≤ childCount := by
        have hlenCast : (remTerms.length : ℝ) ≤ (boundedChildren sign).card := by
          exact_mod_cast hremLengthNat
        have hcardCount : ((boundedChildren sign).card : ℝ) ≤ childCount := by
          change ((boundedChildren sign).card : ℝ) ≤
            max ((boundedChildren true).card : ℝ) ((boundedChildren false).card : ℝ)
          cases sign with
          | false => exact le_max_right _ _
          | true => exact le_max_left _ _
        exact hlenCast.trans hcardCount
      have hfiniteSumBound :
          ‖(remTerms.map fun (c : ℝ) =>
            Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum‖ ≤
              (remTerms.length : ℝ) * coefficientBound *
                Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
        exact terminalFiniteGapTermSum_bound (Z := Z) (terms := remTerms)
          a margin (G.test.path.joinCost p z.re) sourcePrecision coefficientBound
          hjoinNonneg hRe hcoefficientBoundNonneg rawChildJet hgapRemainder
          hzeroRemainder (fun c hc => hrawBound c (List.mem_filter.mp hc).1)
      have hremNorm :
          ‖(remTerms.map fun (c : ℝ) =>
            Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum‖ ≤
              childCount * coefficientBound *
                Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
        calc
          _ ≤ (remTerms.length : ℝ) * coefficientBound *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := hfiniteSumBound
          _ ≤ childCount * coefficientBound *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
                apply mul_le_mul_of_nonneg_right
                · exact mul_le_mul_of_nonneg_right hremLength hcoefficientBoundNonneg
                · exact (Real.exp_pos _).le
      have hconstBase : G.coupled.bounds.constant + childCount * coefficientBound ≤
          terminalConstant := by
        have hsourceTerm : 0 ≤
            G.coupled.commonBound * Real.exp sourceFactorConstant :=
          mul_nonneg G.coupled.commonBound_positive.le (Real.exp_pos _).le
        calc
          G.coupled.bounds.constant + childCount * coefficientBound ≤
              G.coupled.bounds.constant + childCount * coefficientBound +
                (G.coupled.commonBound * Real.exp sourceFactorConstant +
                  jetInflation + 1) :=
            le_add_of_nonneg_right
              (add_nonneg (add_nonneg hsourceTerm hjetInflationNonneg)
                (by norm_num : (0 : ℝ) ≤ 1))
          _ = terminalConstant := by
            rw [hterminalConstantFormula]
            ring
      have hvalueEq : (hEval sign).jet [] z =
          Complex.exp ((a : ℂ) * Z) * (Tr.evaluation ()).jet [] z +
            (remTerms.map fun (c : ℝ) =>
              Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum :=
        calc
          (hEval sign).jet [] z =
              (remTerms.map fun (c : ℝ) =>
                Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum +
                Complex.exp ((a : ℂ) * Z) * (Tr.evaluation ()).jet [] z :=
              (sub_eq_iff_eq_add).mp hIsoRemainder
          _ = _ := add_comm _ _
      calc
        ‖(hEval sign).jet [] z‖ =
            ‖Complex.exp ((a : ℂ) * Z) * (Tr.evaluation ()).jet [] z +
              (remTerms.map fun (c : ℝ) =>
                Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum‖ := by
                  rw [hvalueEq]
        _ ≤ ‖Complex.exp ((a : ℂ) * Z) * (Tr.evaluation ()).jet [] z‖ +
              ‖(remTerms.map fun (c : ℝ) =>
                Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum‖ :=
                  norm_add_le _ _
        _ ≤ G.coupled.bounds.constant *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) +
            childCount * coefficientBound *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) :=
                add_le_add hscaledTailBound hremNorm
        _ = (G.coupled.bounds.constant + childCount * coefficientBound) *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by ring
        _ ≤ terminalConstant * Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) :=
              mul_le_mul_of_nonneg_right hconstBase (Real.exp_pos _).le
    · have hwordSub : ∀ q, q.Sublist word → q ∈ G.request.derivatives :=
        fun q hq => G.request.derivatives_sublist word hword q hq
      let terms := Tr.truncation.terms.toList
      let remTerms := terms.filter (· ≠ a)
      have htermsNodup : terms.Nodup := by
        simpa [terms] using Finset.nodup_toList Tr.truncation.terms
      obtain ⟨WS, vS, hWS, hxWS, hatomsS, _, hjetS⟩ := (hEval sign).local_formula z ⟨hz, hzleft⟩
      obtain ⟨WU, vU, hWU, hxWU, hatomsU, _, hjetU⟩ :=
        (Tr.evaluation ()).local_formula z hadmitted
      have hlogAtom : PacketAtom.logarithm (C := C) sign p p ∈
          (childIsolationFormula C sign p ell a).atoms := by
        simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
      have hprefixAtomIso : PacketAtom.raw (C := C) sign
          ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
          (childIsolationFormula C sign p ell a).atoms := by
        simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
      have hselectedAtom : PacketAtom.raw (C := C) sign
          (PacketLabel.child p (prefixCoefficients ell p) a) ∈
          (childIsolationFormula C sign p ell a).atoms := by
        simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
      have hprefixAtomTr : PacketAtom.raw (C := C) sign
          ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
          (PacketFormula.transition sign p (prefixCoefficients ell p) terms).atoms := by
        simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
          PacketFormula.atoms, PacketFormula.sum]
      obtain ⟨U0, hU0, hxU0, hU0sub, hcoord⟩ := terminalLogReading_coordinate_subset z sign p
        lastFree hlastFree WS vS hWS hxWS hatomsS hlogAtom hzold.1
      let U := U0 ∩ WU
      have hU : IsOpen U := hU0.inter hWU
      have hxU : G.test.input z ∈ U := ⟨hxU0, hxWU⟩
      have hUWS : U ⊆ WS := fun x hx => hU0sub hx.1
      have hUWU : U ⊆ WU := fun x hx => hx.2
      let coordFun : ComplexSpace (n + k) → ℂ := fun x => x (Fin.natAdd n lastFree)
      let coordIndex : Fin (n + k) := Fin.natAdd n lastFree
      have hcoordU : ∀ x ∈ U, Complex.exp (vS (.logarithm sign p p) x) = coordFun x :=
        fun x hx => hcoord hx.1
      let Z : ℂ := (G.test.geometry.determination sign p).scale p z
      have hcoordZ : coordFun (G.test.input z) = Z := by
        have hdetDomain := G.test.geometry.domain_inside sign p hzold.1
        have hfree := (G.test.geometry.determination sign p).free_identity z hdetDomain lastFree
        have hfreeP : (G.test.geometry.determination sign p).logarithm p z =
            G.test.path.freeLog z lastFree := by simpa only [hlastFree] using hfree
        have hscale : Z = Complex.exp (G.test.path.freeLog z lastFree) := by
          simp [Z, BandDetermination.scale, hfreeP]
        have happend : coordFun (G.test.input z) =
            Complex.exp (G.test.path.freeLog z lastFree) := by
          simp [coordFun, PacketTest.input]
        exact happend.trans hscale.symm
      have hoverlap : ∀ atom, atom ∈ (childIsolationFormula C sign p ell a).atoms →
          atom ∈ (PacketFormula.transition sign p (prefixCoefficients ell p) terms).atoms →
          Set.EqOn (vS atom) (vU atom) (WS ∩ WU) := by
        intro atom h1 h2 x hx
        obtain ⟨r₁, htag₁, hdom₁, heq₁⟩ := hatomsS atom h1
        obtain ⟨r₂, htag₂, hdom₂, heq₂⟩ := hatomsU atom h2
        have hsame := atom.function.overlap r₁ r₂ (htag₁.trans htag₂.symm)
          ⟨hdom₁ hx.1, hdom₂ hx.2⟩
        calc
          vS atom x = atom.function.value r₁ x := heq₁ hx.1
          _ = atom.function.value r₂ x := hsame
          _ = vU atom x := (heq₂ hx.2).symm
      have hatomSmooth (atom : PacketAtom C)
          (hatom : atom ∈
            (PacketFormula.transition sign p (prefixCoefficients ell p) terms).atoms) :
          ContDiffOn ℝ (⊤ : ℕ∞) (vU atom) U := by
        obtain ⟨r, _, hdom, heq⟩ := hatomsU atom hatom
        exact terminalReading_contDiffOn (fun x hx => hdom (hUWU hx))
          (fun x hx => heq (hUWU hx))
      have hprefixEq : ∀ x ∈ U,
          vS (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x =
            vU (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x := by
        intro x hx
        exact hoverlap _ hprefixAtomIso hprefixAtomTr ⟨hUWS hx, hUWU hx⟩
      have hlogTerm : ∀ x ∈ U, ∀ t ∈ terms,
          Complex.exp (vU (.logarithm sign p p) x) = coordFun x := by
        intro x hx t ht
        have hlogTr := terminalTransition_log_atom_mem (C := C) sign p
          (prefixCoefficients ell p) terms ht
        have heq := hoverlap _ hlogAtom hlogTr ⟨hUWS hx, hUWU hx⟩
        rw [← heq]
        exact hcoordU x hx
      have hselectedEq : ∀ x ∈ U, a ∈ terms →
          vS (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x =
            vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x := by
        intro x hx ha
        have hchildTr := terminalTransition_child_atom_mem (C := C) sign p
          (prefixCoefficients ell p) terms ha
        exact hoverlap _ hselectedAtom hchildTr ⟨hUWS hx, hUWU hx⟩
      have hselectedZero : a ∉ terms → ∀ x ∈ U,
          vS (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x = 0 := by
        intro ha x hx
        have hcutoff : a < Tr.truncation.cutoff := hab.trans Tr.truncation.deeper
        have haNotChild : a ∉ C.tree.children sign p (prefixCoefficients ell p) := by
          intro haChild
          have haFin : a ∈ Tr.truncation.terms :=
            (Tr.truncation.exact_terms a).2 ⟨haChild, hcutoff⟩
          exact ha (by simpa [terms] using Finset.mem_toList.mpr haFin)
        obtain ⟨r, _, hdom, heq⟩ := hatomsS
          (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) hselectedAtom
        exact (heq (hUWS hx)).trans (C.absent_raw sign p (prefixCoefficients ell p) a
          haNotChild r x (hdom (hUWS hx)))
      have hpoint : ∀ x ∈ U,
          (childIsolationFormula C sign p ell a).eval vS x =
            Complex.exp ((a : ℂ) * coordFun x) *
              (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval vU x +
              (remTerms.map fun (t : ℝ) =>
                Complex.exp (((a - t : ℝ) : ℂ) * coordFun x) *
                  vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x).sum := by
        intro x hx
        exact terminalIsolation_scaled_transition_identity vS vU sign p ell a terms htermsNodup
          x (coordFun x) (hcoordU x hx) (fun t ht => hlogTerm x hx t ht) (hprefixEq x hx)
          (fun ha => hselectedEq x hx ha) (fun ha => hselectedZero ha x hx)
      let trFun : ComplexSpace (n + k) → ℂ :=
        (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval vU
      have htrSmooth : ContDiffOn ℝ (⊤ : ℕ∞) trFun U := by
        let closedFun : ComplexSpace (n + k) → ℂ := fun x =>
          vU (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x -
            (terms.map fun (t : ℝ) =>
              Complex.exp ((-(t : ℂ)) * Complex.exp (vU (.logarithm sign p p) x)) *
                vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x).sum
        have hprefixSmooth := hatomSmooth _ hprefixAtomTr
        have htermSmooth : ∀ t ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞)
            (fun x => Complex.exp ((-(t : ℂ)) * Complex.exp (vU (.logarithm sign p p) x)) *
              vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x) U := by
          intro t ht
          have hlogSmooth := hatomSmooth _
            (terminalTransition_log_atom_mem (C := C) sign p
              (prefixCoefficients ell p) terms ht)
          have hchildSmooth := hatomSmooth _
            (terminalTransition_child_atom_mem (C := C) sign p
              (prefixCoefficients ell p) terms ht)
          exact (((contDiffOn_const.mul hlogSmooth.cexp).cexp).mul hchildSmooth)
        have hsumSmooth := terminalSmooth_listSum terms
          (fun t x => Complex.exp ((-(t : ℂ)) * Complex.exp (vU (.logarithm sign p p) x)) *
            vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x)
          U htermSmooth
        have hclosedSmooth : ContDiffOn ℝ (⊤ : ℕ∞) closedFun U := by
          simpa [closedFun] using hprefixSmooth.sub hsumSmooth
        exact hclosedSmooth.congr fun x _ => by
          simpa [trFun, closedFun] using
            terminalTransition_eval vU sign p (prefixCoefficients ell p) terms x
      let scaledFun : ComplexSpace (n + k) → ℂ :=
        fun x => Complex.exp ((a : ℂ) * coordFun x) * trFun x
      have hscaledSmooth : ContDiffOn ℝ (⊤ : ℕ∞) scaledFun U :=
        (terminalExpCoord_contDiff coordIndex (a : ℂ)).contDiffOn.mul htrSmooth
      let gapFun : ℝ → ComplexSpace (n + k) → ℂ := fun t x =>
        Complex.exp (((a - t : ℝ) : ℂ) * coordFun x) *
          vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x
      have hgapSmooth : ∀ t ∈ remTerms, ContDiffOn ℝ (⊤ : ℕ∞) (gapFun t) U := by
        intro t ht
        have htTerms : t ∈ terms := (List.mem_filter.mp ht).1
        exact (terminalExpCoord_contDiff coordIndex (((a - t : ℝ) : ℂ))).contDiffOn.mul
          (hatomSmooth _ (terminalTransition_child_atom_mem (C := C) sign p
            (prefixCoefficients ell p) terms htTerms))
      let remFun : ComplexSpace (n + k) → ℂ :=
        fun x => (remTerms.map fun (t : ℝ) => gapFun t x).sum
      have hremSmooth : ContDiffOn ℝ (⊤ : ℕ∞) remFun U := by
        simpa [remFun] using terminalSmooth_listSum remTerms gapFun U hgapSmooth
      let isoFun : ComplexSpace (n + k) → ℂ :=
        (childIsolationFormula C sign p ell a).eval vS
      have hisoPoint : ∀ x ∈ U, isoFun x = scaledFun x + remFun x := by
        intro x hx
        simpa [isoFun, scaledFun, remFun, gapFun, trFun] using hpoint x hx
      have hjetSum : (hEval sign).jet word z =
          complexIndependentJet word scaledFun (G.test.input z) +
            complexIndependentJet word remFun (G.test.input z) := by
        rw [hjetS word, terminalIndependentJet_eqOn_open hU hisoPoint word hxU,
          terminalIndependentJet_add hU hscaledSmooth hremSmooth word hxU]
      let wordFactor : ℝ := (2 : ℝ) ^ word.length * scaleFactor ^ word.length
      have hwordFactorNonneg : 0 ≤ wordFactor := by
        dsimp [wordFactor]
        exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
          (pow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hscaleFactorGe) _)
      have hwordFactorLe : wordFactor ≤ wordInflation := by
        have hsingle := Finset.single_le_sum
          (f := fun w => (2 : ℝ) ^ w.length * scaleFactor ^ w.length)
          (fun w _ => mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
            (pow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hscaleFactorGe) _))
          hword
        simpa [wordFactor, wordInflation] using hsingle
      have htrSub : ∀ q, q.Sublist word →
          ‖complexIndependentJet q trFun (G.test.input z)‖ ≤
            G.coupled.bounds.constant * Real.exp (-budget * Z.re) := by
        intro q hq
        rw [show complexIndependentJet q trFun (G.test.input z) =
          (Tr.evaluation ()).jet q z from (hjetU q).symm]
        exact Tr.estimate () q (hwordSub q hq) z hadmitted
      have hfScaled : ∀ q, q.Sublist word →
          ‖complexIndependentJet q (fun y => Complex.exp ((a : ℂ) * coordFun y))
            (G.test.input z)‖ ≤
            max 1 ‖(a : ℂ)‖ ^ word.length * Real.exp (a * Z.re) := by
        intro q hq
        have hsub := terminalExpSubword_norm_le coordIndex (a : ℂ) word q hq
          (G.test.input z)
        have hfun : (fun y => Complex.exp ((a : ℂ) * y coordIndex)) =
            (fun y => Complex.exp ((a : ℂ) * coordFun y)) := by
          funext y
          simp [coordFun, coordIndex]
        have hre : (((a : ℂ) * (G.test.input z) coordIndex).re) = a * Z.re := by
          rw [show (G.test.input z) coordIndex = coordFun (G.test.input z) by
            simp [coordFun, coordIndex], hcoordZ, Complex.re_ofReal_mul]
        simpa [hfun, hre] using hsub
      have hnormA : ‖(a : ℂ)‖ = |a| := by simp
      have hbaseA : max 1 ‖(a : ℂ)‖ ^ word.length ≤ scaleFactor ^ word.length := by
        rw [hnormA]
        simpa [scaleFactor] using pow_le_pow_left₀
          (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left (1 : ℝ) |a|))
          (le_max_left (max (1 : ℝ) |a|) (max (childAbsSum true) (childAbsSum false)))
          word.length
      have htransDecay : Real.exp (a * Z.re) * Real.exp (-budget * Z.re) ≤
          Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
        have hcoef : a - budget ≤ 0 := by linarith
        have hRe' : (a - budget) * Z.re ≤
            (a - budget) * (margin * G.test.path.joinCost p z.re) :=
          mul_le_mul_of_nonpos_left hRe hcoef
        have hcmp : sourcePrecision * G.test.path.joinCost p z.re ≤
            (budget - a) * margin * G.test.path.joinCost p z.re := by
          calc
            sourcePrecision * G.test.path.joinCost p z.re ≤
                ((budget - a) * margin) * G.test.path.joinCost p z.re :=
              mul_le_mul_of_nonneg_right hsourceBudgetMargin hjoinNonneg
            _ = (budget - a) * margin * G.test.path.joinCost p z.re := by ring
        calc
          Real.exp (a * Z.re) * Real.exp (-budget * Z.re) =
              Real.exp ((a - budget) * Z.re) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((a - budget) * (margin * G.test.path.joinCost p z.re)) :=
            Real.exp_le_exp.mpr hRe'
          _ ≤ Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
            apply Real.exp_le_exp.mpr
            have hneg : (a - budget) * (margin * G.test.path.joinCost p z.re) =
                -((budget - a) * margin * G.test.path.joinCost p z.re) := by ring
            linarith
      have hscaledNorm : ‖complexIndependentJet word scaledFun (G.test.input z)‖ ≤
          wordInflation * G.coupled.bounds.constant *
            Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
        have hmul := terminalMulJet_norm_le hU
          (terminalExpCoord_contDiff coordIndex (a : ℂ)).contDiffOn htrSmooth word hxU
          hfScaled htrSub
        have hprefactor : (2 : ℝ) ^ word.length *
            (max 1 ‖(a : ℂ)‖ ^ word.length) * G.coupled.bounds.constant ≤
            wordInflation * G.coupled.bounds.constant := by
          apply mul_le_mul_of_nonneg_right _ G.coupled.bounds.constant_positive.le
          calc
            (2 : ℝ) ^ word.length * (max 1 ‖(a : ℂ)‖ ^ word.length) ≤
                (2 : ℝ) ^ word.length * scaleFactor ^ word.length :=
              mul_le_mul_of_nonneg_left hbaseA (pow_nonneg (by norm_num) _)
            _ = wordFactor := by simp [wordFactor]
            _ ≤ wordInflation := hwordFactorLe
        calc
          ‖complexIndependentJet word scaledFun (G.test.input z)‖ ≤
              (2 : ℝ) ^ word.length *
                (max 1 ‖(a : ℂ)‖ ^ word.length * Real.exp (a * Z.re)) *
                (G.coupled.bounds.constant * Real.exp (-budget * Z.re)) := by
            simpa [scaledFun] using hmul
          _ = ((2 : ℝ) ^ word.length * (max 1 ‖(a : ℂ)‖ ^ word.length) *
                G.coupled.bounds.constant) *
              (Real.exp (a * Z.re) * Real.exp (-budget * Z.re)) := by ring
          _ ≤ (wordInflation * G.coupled.bounds.constant) *
              (Real.exp (a * Z.re) * Real.exp (-budget * Z.re)) :=
            mul_le_mul_of_nonneg_right hprefactor
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          _ ≤ (wordInflation * G.coupled.bounds.constant) *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) :=
            mul_le_mul_of_nonneg_left htransDecay
              (mul_nonneg hwordInflationNonneg G.coupled.bounds.constant_positive.le)
          _ = wordInflation * G.coupled.bounds.constant *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by ring
      have hchildData (c : ℝ) (hc : c ∈ terms) :
          c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧
            c < max 0 budget + 1 ∧ c ∈ boundedChildren sign := by
        have hcFin : c ∈ Tr.truncation.terms :=
          Finset.mem_toList.mp (by simpa [terms] using hc)
        have hExact := (Tr.truncation.exact_terms c).mp hcFin
        have hBudget : c < max 0 budget + 1 := by simpa [t, budget] using Tr.truncation_terms c hcFin
        have hset : c ∈ boundedChildSet sign := ⟨hExact.1, hBudget⟩
        exact ⟨hExact.1, hBudget, (hboundedChildFinite sign).mem_toFinset.mpr hset⟩
      have hcoeffRoom (c : ℝ) (hc : c ∈ terms) :
          G.request.ordinary.larger ⊆
            (C.coefficient sign (Function.update ell p c)).domain := by
        obtain ⟨hcChild, hcBudget, _⟩ := hchildData c hc
        exact (compactSpec sign).2.1.trans
          ((compactSpec sign).2.2 c (Or.inr hcChild) hcBudget)
      have hordinaryRange := G.test.room_ordinary_range hzold.1
      have hinputProj : terminalOrdinaryProjection (G.test.input z) =
          G.test.ordinary.value z := by
        rw [terminalOrdinaryProjection_coordinates]
        funext j
        simp [PacketTest.input]
      have hinputLarger : terminalOrdinaryProjection (G.test.input z) ∈
          G.request.ordinary.larger := by
        rw [hinputProj]
        exact hordinaryRange.2
      have hprojCompact : terminalOrdinaryProjection (G.test.input z) ∈
          compactOrdinary sign := (compactSpec sign).2.1 hinputLarger
      have hpreOpen : IsOpen (terminalOrdinaryProjection ⁻¹' G.request.ordinary.larger) :=
        G.request.ordinary.larger_open.preimage
          (terminalOrdinaryProjectionRCLM n k).continuous
      have hzChild (c : ℝ) (hc : c ∈ terms) : z ∈ (G.evaluation ()).domain sign
          (PacketLabel.child p (prefixCoefficients ell p) c) :=
        (Tr.evaluation ()).atom_domains
          (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c))
          (terminalTransition_child_atom_mem (C := C) sign p (prefixCoefficients ell p) terms hc)
          hadmitted
      have hchildJetLe (c : ℝ) (hc : c ∈ terms) (q : List (ComplexDerivativeSlot (n + k)))
          (hq : q.Sublist word) :
          ‖complexIndependentJet q
            (vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)))
            (G.test.input z)‖ ≤ jetBound := by
        obtain ⟨_, _, hcB⟩ := hchildData c hc
        have hread := terminalAtomReading_jet (Tr.evaluation ()) hadmitted hWU hxWU hatomsU
          (terminalTransition_child_atom_mem (C := C) sign p (prefixCoefficients ell p) terms hc) q
        rw [hread]
        have hrawJet :
            (PacketAtom.evaluation (G.evaluation ())
              (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c))).jet q z =
              ((G.evaluation ()).raw sign
                (PacketLabel.child p (prefixCoefficients ell p) c)).jet q z := rfl
        rw [hrawJet, terminalRawJet_eq_coefficientJet G sign c last hzold.1 (hzChild c hc)
          (hcoeffRoom c hc) q]
        cases sign with
        | true =>
            exact (hjetBtrueBound c hcB q (hwordSub q hq) _ hprojCompact).trans (le_max_left _ _)
        | false =>
            exact (hjetBfalseBound c hcB q (hwordSub q hq) _ hprojCompact).trans (le_max_right _ _)
      have hchildScale (c : ℝ) (hc : c ∈ boundedChildren sign) :
          max 1 |a - c| ≤ scaleFactor := by
        have habs : |a - c| ≤ childAbsSum sign := by
          dsimp [childAbsSum]
          exact Finset.single_le_sum (f := fun c => |a - c|)
            (fun _ _ => abs_nonneg _) hc
        have hsum : childAbsSum sign ≤ max (childAbsSum true) (childAbsSum false) := by
          cases sign with
          | false => exact le_max_right _ _
          | true => exact le_max_left _ _
        exact max_le hscaleFactorGe (habs.trans (hsum.trans (by
          dsimp [scaleFactor]; exact le_max_right _ _)))
      have hchildJetZero (c : ℝ) (hc : c ∈ terms) (hlt : c < a)
          (q : List (ComplexDerivativeSlot (n + k))) :
          complexIndependentJet q
            (vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)))
            (G.test.input z) = 0 := by
        obtain ⟨hcChild, _, _⟩ := hchildData c hc
        have hEarlier : c ∈ earlierChildSet C p ell a := by
          change (c ∈ C.tree.children true p (prefixCoefficients ell p) ∨
            c ∈ C.tree.children false p (prefixCoefficients ell p)) ∧ c < a
          cases sign with
          | false => exact ⟨Or.inr hcChild, hlt⟩
          | true => exact ⟨Or.inl hcChild, hlt⟩
        have hread := terminalAtomReading_jet (Tr.evaluation ()) hadmitted hWU hxWU hatomsU
          (terminalTransition_child_atom_mem (C := C) sign p (prefixCoefficients ell p) terms hc) q
        rw [hread]
        have hrawJet :
            (PacketAtom.evaluation (G.evaluation ())
              (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c))).jet q z =
              ((G.evaluation ()).raw sign
                (PacketLabel.child p (prefixCoefficients ell p) c)).jet q z := rfl
        rw [hrawJet, terminalRawJet_eq_coefficientJet G sign c last hzold.1 (hzChild c hc)
          (hcoeffRoom c hc) q]
        exact terminalIndependentJet_eq_zero_of_eqOn hpreOpen
          (fun y hy => hearlier c hEarlier sign (terminalOrdinaryProjection y) hy) q hinputLarger
      have hdecay (c : ℝ) (hc : c ∈ remTerms) (hca : a < c) :
          Real.exp ((a - c) * Z.re) ≤
            Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
        have hcTerms : c ∈ terms := (List.mem_filter.mp hc).1
        obtain ⟨_, _, hcBounded⟩ := hchildData c hcTerms
        have hLater : c ∈ laterChildren sign :=
          Finset.mem_filter.mpr ⟨hcBounded, by simp [hca]⟩
        have hGap : c - a ∈ laterGaps sign := Finset.mem_image.mpr ⟨c, hLater, rfl⟩
        have hglobal : globalGap ≤ c - a :=
          (hglobalGapLe sign).trans (Finset.min'_le (positiveGaps sign) (c - a)
            (Finset.mem_insert_of_mem hGap))
        have hδ : sourcePrecision ≤ (c - a) * margin := by
          calc
            sourcePrecision ≤ globalGap * marginLower / 2 := by
              dsimp [sourcePrecision]; exact min_le_right _ _
            _ ≤ globalGap * marginLower :=
              div_le_self (mul_nonneg hglobalGapPositive.le hmarginLowerPositive.le)
                (by norm_num : (1 : ℝ) ≤ 2)
            _ ≤ (c - a) * marginLower :=
              mul_le_mul_of_nonneg_right hglobal hmarginLowerPositive.le
            _ ≤ (c - a) * margin :=
              mul_le_mul_of_nonneg_left hmarginLowerLe (sub_nonneg.mpr hca.le)
        have hbound := terminalExponentGap_bound (gap := c - a) (margin := margin)
          (join := G.test.path.joinCost p z.re) (δ := sourcePrecision) (Z := Z)
          (sub_pos.mpr hca) hjoinNonneg hRe hδ
        have hnorm : ‖Complex.exp (((-(c - a) : ℝ) : ℂ) * Z)‖ =
            Real.exp (-(c - a) * Z.re) := by
          rw [Complex.norm_exp, Complex.re_ofReal_mul]
        calc
          Real.exp ((a - c) * Z.re) = Real.exp (-(c - a) * Z.re) := by congr 1; ring
          _ = ‖Complex.exp (((-(c - a) : ℝ) : ℂ) * Z)‖ := hnorm.symm
          _ ≤ Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := hbound
      have hgapNorm : ∀ c ∈ remTerms,
          ‖complexIndependentJet word (gapFun c) (G.test.input z)‖ ≤
            wordFactor * jetBound *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
        intro c hc
        have hcTerms : c ∈ terms := (List.mem_filter.mp hc).1
        obtain ⟨_, _, hcBounded⟩ := hchildData c hcTerms
        by_cases hca : a < c
        · have hnormC : ‖((a - c : ℝ) : ℂ)‖ = |a - c| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
          have hfC : ∀ q, q.Sublist word →
              ‖complexIndependentJet q
                (fun y => Complex.exp (((a - c : ℝ) : ℂ) * coordFun y))
                (G.test.input z)‖ ≤
                max 1 ‖((a - c : ℝ) : ℂ)‖ ^ word.length *
                  Real.exp ((a - c) * Z.re) := by
            intro q hq
            have hsub := terminalExpSubword_norm_le coordIndex (((a - c : ℝ) : ℂ))
              word q hq (G.test.input z)
            have hfun : (fun y => Complex.exp (((a - c : ℝ) : ℂ) * y coordIndex)) =
                (fun y => Complex.exp (((a - c : ℝ) : ℂ) * coordFun y)) := by
              funext y
              simp [coordFun, coordIndex]
            have hre : ((((a - c : ℝ) : ℂ) * (G.test.input z) coordIndex).re) =
                (a - c) * Z.re := by
              rw [show (G.test.input z) coordIndex = coordFun (G.test.input z) by
                simp [coordFun, coordIndex], hcoordZ, Complex.re_ofReal_mul]
            rw [hfun, hre] at hsub
            exact hsub
          have hgC : ∀ q, q.Sublist word →
              ‖complexIndependentJet q
                (vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)))
                (G.test.input z)‖ ≤ jetBound :=
            fun q hq => hchildJetLe c hcTerms q hq
          have hmul := terminalMulJet_norm_le hU
            (terminalExpCoord_contDiff coordIndex (((a - c : ℝ) : ℂ))).contDiffOn
            (hatomSmooth _ (terminalTransition_child_atom_mem (C := C) sign p
              (prefixCoefficients ell p) terms hcTerms)) word hxU hfC hgC
          have hpow : max 1 ‖((a - c : ℝ) : ℂ)‖ ^ word.length ≤
              scaleFactor ^ word.length := by
            rw [hnormC]
            exact pow_le_pow_left₀
              (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 1 |a - c|))
              (hchildScale c hcBounded) word.length
          calc
            ‖complexIndependentJet word (gapFun c) (G.test.input z)‖ ≤
                (2 : ℝ) ^ word.length *
                  (max 1 ‖((a - c : ℝ) : ℂ)‖ ^ word.length *
                    Real.exp ((a - c) * Z.re)) * jetBound := by
              simpa [gapFun] using hmul
            _ ≤ (2 : ℝ) ^ word.length * (scaleFactor ^ word.length *
                  Real.exp (-sourcePrecision * G.test.path.joinCost p z.re)) *
                jetBound := by
              apply mul_le_mul_of_nonneg_right _ hjetBoundNonneg
              apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
              exact mul_le_mul hpow (hdecay c hc hca)
                (Real.exp_pos _).le (pow_nonneg (le_trans (by norm_num) hscaleFactorGe) _)
            _ = wordFactor * jetBound *
                Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
              simp [wordFactor]; ring
        · have hne : c ≠ a := of_decide_eq_true (List.mem_filter.mp hc).2
          have hlt : c < a := by
            rcases lt_or_eq_of_le (le_of_not_gt hca) with h | h
            · exact h
            · exact (hne h).elim
          have hzeroJet : ∀ q, q.Sublist word →
              ‖complexIndependentJet q
                (vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)))
                (G.test.input z)‖ ≤ 0 := by
            intro q hq
            rw [hchildJetZero c hcTerms hlt q]
            simp
          have hfC : ∀ q, q.Sublist word →
              ‖complexIndependentJet q
                (fun y => Complex.exp (((a - c : ℝ) : ℂ) * coordFun y))
                (G.test.input z)‖ ≤
                max 1 ‖((a - c : ℝ) : ℂ)‖ ^ word.length *
                  Real.exp ((a - c) * Z.re) := by
            intro q hq
            have hsub := terminalExpSubword_norm_le coordIndex (((a - c : ℝ) : ℂ))
              word q hq (G.test.input z)
            have hfun : (fun y => Complex.exp (((a - c : ℝ) : ℂ) * y coordIndex)) =
                (fun y => Complex.exp (((a - c : ℝ) : ℂ) * coordFun y)) := by
              funext y
              simp [coordFun, coordIndex]
            have hre : ((((a - c : ℝ) : ℂ) * (G.test.input z) coordIndex).re) =
                (a - c) * Z.re := by
              rw [show (G.test.input z) coordIndex = coordFun (G.test.input z) by
                simp [coordFun, coordIndex], hcoordZ, Complex.re_ofReal_mul]
            rw [hfun, hre] at hsub
            exact hsub
          have hmul := terminalMulJet_norm_le hU
            (terminalExpCoord_contDiff coordIndex (((a - c : ℝ) : ℂ))).contDiffOn
            (hatomSmooth _ (terminalTransition_child_atom_mem (C := C) sign p
              (prefixCoefficients ell p) terms hcTerms)) word hxU hfC hzeroJet
          have hzero : complexIndependentJet word (gapFun c) (G.test.input z) = 0 := by
            have hle : ‖complexIndependentJet word (gapFun c) (G.test.input z)‖ ≤ 0 := by
              simpa [gapFun] using hmul
            exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
          rw [hzero]
          simp [wordFactor]
          positivity
      have hremLength : (remTerms.length : ℝ) ≤ childCount := by
        have hTrSubset : Tr.truncation.terms ⊆ boundedChildren sign := by
          intro c hc
          exact (hchildData c (by simpa [terms] using Finset.mem_toList.mpr hc)).2.2
        have hnat : remTerms.length ≤ (boundedChildren sign).card := by
          calc
            remTerms.length ≤ terms.length := List.length_filter_le _ _
            _ = Tr.truncation.terms.card := by simp [terms]
            _ ≤ (boundedChildren sign).card := Finset.card_le_card hTrSubset
        have hcast : (remTerms.length : ℝ) ≤ ((boundedChildren sign).card : ℝ) := by
          exact_mod_cast hnat
        have hcard : ((boundedChildren sign).card : ℝ) ≤ childCount := by
          cases sign with
          | false => exact le_max_right _ _
          | true => exact le_max_left _ _
        exact hcast.trans hcard
      have hremNorm : ‖complexIndependentJet word remFun (G.test.input z)‖ ≤
          wordInflation * childCount * jetBound *
            Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
        rw [terminalIndependentJet_listSum remTerms gapFun hU hgapSmooth word hxU]
        calc
          ‖(remTerms.map fun c =>
              complexIndependentJet word (gapFun c) (G.test.input z)).sum‖ ≤
              ((remTerms.map fun c =>
                complexIndependentJet word (gapFun c) (G.test.input z)).map
                fun w => ‖w‖).sum := terminalListNormSum_le _
          _ = (remTerms.map fun c =>
              ‖complexIndependentJet word (gapFun c) (G.test.input z)‖).sum := by
            simp only [List.map_map, Function.comp_def]
          _ ≤ (remTerms.map fun _ => wordFactor * jetBound *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re)).sum :=
            List.sum_le_sum hgapNorm
          _ = (remTerms.length : ℝ) * (wordFactor * jetBound *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re)) := by
            simp [mul_assoc]
          _ ≤ childCount * (wordFactor * jetBound *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re)) := by
            apply mul_le_mul_of_nonneg_right hremLength
            exact mul_nonneg (mul_nonneg hwordFactorNonneg hjetBoundNonneg) (Real.exp_pos _).le
          _ ≤ wordInflation * childCount * jetBound *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
            have htailNonneg : 0 ≤ childCount * jetBound *
                Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) :=
              mul_nonneg (mul_nonneg hchildCountNonneg hjetBoundNonneg)
                (Real.exp_pos _).le
            calc
              childCount * (wordFactor * jetBound *
                  Real.exp (-sourcePrecision * G.test.path.joinCost p z.re)) =
                  wordFactor * (childCount * jetBound *
                    Real.exp (-sourcePrecision * G.test.path.joinCost p z.re)) := by ring
              _ ≤ wordInflation * (childCount * jetBound *
                  Real.exp (-sourcePrecision * G.test.path.joinCost p z.re)) :=
                mul_le_mul_of_nonneg_right hwordFactorLe htailNonneg
              _ = wordInflation * childCount * jetBound *
                  Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by ring
      have htotal : wordInflation * G.coupled.bounds.constant +
          wordInflation * childCount * jetBound ≤ jetInflation := by
        have hformula : jetInflation =
            wordInflation * (G.coupled.bounds.constant + childCount * jetBound) := rfl
        rw [hformula]
        apply le_of_eq
        ring
      calc
        ‖(hEval sign).jet word z‖ ≤
            ‖complexIndependentJet word scaledFun (G.test.input z)‖ +
              ‖complexIndependentJet word remFun (G.test.input z)‖ := by
          rw [hjetSum]
          exact norm_add_le _ _
        _ ≤ wordInflation * G.coupled.bounds.constant *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) +
            wordInflation * childCount * jetBound *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) :=
          add_le_add hscaledNorm hremNorm
        _ = (wordInflation * G.coupled.bounds.constant +
              wordInflation * childCount * jetBound) *
            Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by ring
        _ ≤ jetInflation *
            Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) :=
          mul_le_mul_of_nonneg_right htotal (Real.exp_pos _).le
        _ ≤ terminalConstant *
            Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) :=
          mul_le_mul_of_nonneg_right hjetLe (Real.exp_pos _).le
  let oldSource : ∀ (sign : Bool) (q : Fin (G.coupled.packet () sign).sourceCount),
      PacketSource (G.evaluation ()) sign ((G.coupled.packet () sign).sourceBand q)
        G.control.far.threshold := fun sign q =>
    Hilbert16.RootTargets.packetSource_of_stronger
      (fun u h => G.control.far.packet_ready () u h) ((G.coupled.packet () sign).source q)
  have hsourceBelow : ∀ sign q, sourcePrecision ≤ (oldSource sign q).precision := by
    intro sign q
    have hcommon := G.coupled.source_precision () sign q
    have hhalf : sourcePrecision ≤ G.coupled.sourcePrecision := by
      have hle : sourcePrecision ≤ G.coupled.sourcePrecision / 2 := by
        dsimp [sourcePrecision]
        exact min_le_left _ _
      linarith
    exact hhalf.trans (by
      simpa [oldSource, Hilbert16.RootTargets.packetSource_of_stronger] using hcommon)
  have hsourceFactorBound : ∀ sign q z,
      z ∈ (G.test.geometry.room sign ((G.coupled.packet () sign).sourceBand q)).domain →
      G.control.far.threshold.Ready G.test.path z.re →
      (oldSource sign q).value z ≠ 0 →
        logPlusNorm (normalizer z) ≤
          ((oldSource sign q).precision - sourcePrecision) * (oldSource sign q).cost z +
            sourceFactorConstant := by
    intro sign q z hz hready hnz
    let sourceBand := (G.coupled.packet () sign).sourceBand q
    have hsourceBandLe : sourceBand ≤ p :=
      (G.coupled.packet () sign).sourceBand_le q
    have hfreeNode : sourceBand ≤ F.freeNode lastFree := by
      rw [hlastFree]
      exact hsourceBandLe
    have hfreeJet := G.test.geometry.free_path_jets sign sourceBand lastFree 0 z
      hfreeNode (by omega) hz
    have hrealJetValue : realJet 0
        (fun u : ℝ => Complex.exp
          (G.test.path.freeLog ((u : ℂ) + Complex.I * (z.im : ℂ)) lastFree)) z.re =
          Complex.exp (G.test.path.freeLog z lastFree) := by
      simp only [realJet, Function.iterate_zero, id]
      have hzdecomp : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
        rw [mul_comm]
        exact Complex.re_add_im z
      rw [hzdecomp]
    have hfreeJetBound : ‖Complex.exp (G.test.path.freeLog z lastFree)‖ ≤
        Real.exp (G.test.geometry.constant * G.test.path.referenceLog p z.re) := by
      calc
        ‖Complex.exp (G.test.path.freeLog z lastFree)‖ =
            ‖realJet 0
              (fun u : ℝ => Complex.exp
                (G.test.path.freeLog ((u : ℂ) + Complex.I * (z.im : ℂ)) lastFree)) z.re‖ :=
          congrArg norm hrealJetValue.symm
        _ ≤ Real.exp (G.test.geometry.constant *
            G.test.path.referenceLog (F.freeNode lastFree) z.re) := hfreeJet
        _ = Real.exp (G.test.geometry.constant * G.test.path.referenceLog p z.re) := by
          rw [hlastFree]
    have hsourceStart : G.test.geometry.commonStart < z.re := by
      rw [← G.test.geometry.common_start sign sourceBand]
      exact hz.1
    have hsourcePrecisionCommon :
        G.coupled.sourcePrecision ≤ (oldSource sign q).precision := by
      simpa [oldSource, Hilbert16.RootTargets.packetSource_of_stronger] using
        G.coupled.source_precision () sign q
    have hcostLowerCommon :
        G.coupled.sourcePrecision ≤ (oldSource sign q).costLower := by
      simpa [oldSource, Hilbert16.RootTargets.packetSource_of_stronger] using
        G.coupled.source_cost () sign q
    have htargetHalf : sourcePrecision ≤ G.coupled.sourcePrecision / 2 := by
      dsimp [sourcePrecision]
      exact min_le_left _ _
    have hprecisionRemainder : G.coupled.sourcePrecision / 2 ≤
        (oldSource sign q).precision - sourcePrecision := by
      linarith
    have hprecisionRemainderNonneg :
        0 ≤ (oldSource sign q).precision - sourcePrecision := by
      linarith
    have hcostLowerNonneg : 0 ≤ (oldSource sign q).costLower :=
      (oldSource sign q).costLower_positive.le
    by_cases htail : sourceErrorStart ≤ z.re
    · have herr := hsourceErrorAfter z.re htail
      have habsRatio : |a| / (2 * (1 + |a|)) ≤ 1 / 2 := by
        have hden : 0 < 2 * (1 + |a|) :=
          mul_pos (by norm_num : (0 : ℝ) < 2)
            (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
              (le_add_of_nonneg_right (abs_nonneg a)))
        rw [div_le_iff₀ hden]
        have hhalf : (1 / 2) * (2 * (1 + |a|)) = 1 + |a| := by ring
        rw [hhalf]
        exact le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      have hsmallA : |a| * sourceErrorTolerance ≤
          G.coupled.sourcePrecision ^ 2 / 2 := by
        calc
          |a| * sourceErrorTolerance = G.coupled.sourcePrecision ^ 2 *
              (|a| / (2 * (1 + |a|))) := by
                dsimp [sourceErrorTolerance]
                rw [div_eq_mul_inv, mul_left_comm, ← div_eq_mul_inv]
          _ ≤ G.coupled.sourcePrecision ^ 2 * (1 / 2) :=
            mul_le_mul_of_nonneg_left habsRatio (sq_nonneg _)
          _ = G.coupled.sourcePrecision ^ 2 / 2 := by ring
      have hsmallFactor : |a| * G.test.geometry.error.value z.re ≤
          ((oldSource sign q).precision - sourcePrecision) *
            (oldSource sign q).costLower := by
        calc
          |a| * G.test.geometry.error.value z.re ≤ |a| * sourceErrorTolerance :=
            mul_le_mul_of_nonneg_left herr (abs_nonneg _)
          _ ≤ G.coupled.sourcePrecision ^ 2 / 2 := hsmallA
          _ = (G.coupled.sourcePrecision / 2) * G.coupled.sourcePrecision := by ring
          _ ≤ ((oldSource sign q).precision - sourcePrecision) *
                (oldSource sign q).costLower :=
              mul_le_mul hprecisionRemainder hcostLowerCommon
                G.coupled.sourcePrecision_positive.le hprecisionRemainderNonneg
      cases hmech : (oldSource sign q).mechanism with
      | join t ht =>
          have hsupport := (oldSource sign q).support hnz
          rw [hmech] at hsupport
          have hcollar : z ∈ (G.test.geometry.room sign t).collar := by
            simpa [SourceMechanism.region] using hsupport
          have htp : t < p := lt_of_lt_of_le ht hsourceBandLe
          have hdeterminationDomain := G.test.geometry.domain_inside sign t hcollar.1
          have hfree := (G.test.geometry.determination sign t).free_identity z
            hdeterminationDomain lastFree
          have hfreeP : (G.test.geometry.determination sign t).logarithm p z =
              G.test.path.freeLog z lastFree := by
            simpa only [hlastFree] using hfree
          have hscale : (G.test.geometry.determination sign t).scale p z =
              Complex.exp (G.test.path.freeLog z lastFree) := by
            rw [BandDetermination.scale, hfreeP]
          have hnormalizerScale : normalizer z =
              Complex.exp ((a : ℂ) *
                (G.test.geometry.determination sign t).scale p z) := by
            simp only [normalizer]
            rw [← hscale]
          have hlogNorm := terminalLogPlusNorm_expLinear a
            ((G.test.geometry.determination sign t).scale p z)
          have hscaleLater := G.test.geometry.later_join_cost sign t p z htp hcollar
          have hjoinCostNonneg : 0 ≤ G.test.path.joinCost t z.re :=
            div_nonneg (Real.exp_pos _).le
              (G.test.geometry.rates_positive sign t z.re hcollar.1.1).le
          have hcost := (oldSource sign q).cost_comparison z hz hready hnz
          have hcost' : (oldSource sign q).costLower * G.test.path.joinCost t z.re ≤
              (oldSource sign q).cost z := by
            simpa [SourceMechanism.baseline, hmech] using hcost
          -- The far region uses the direct join-cost comparison.
          have hhigh : logPlusNorm (normalizer z) ≤
              ((oldSource sign q).precision - sourcePrecision) *
                (oldSource sign q).cost z := by
            rw [hnormalizerScale]
            calc
              logPlusNorm (Complex.exp ((a : ℂ) *
                  (G.test.geometry.determination sign t).scale p z)) ≤
                  |a| * |((G.test.geometry.determination sign t).scale p z).re| := hlogNorm
              _ ≤ |a| * (G.test.geometry.error.value z.re *
                    G.test.path.joinCost t z.re) :=
                mul_le_mul_of_nonneg_left hscaleLater (abs_nonneg _)
              _ = (|a| * G.test.geometry.error.value z.re) *
                    G.test.path.joinCost t z.re := by ring
              _ ≤ ((oldSource sign q).precision - sourcePrecision) *
                    (oldSource sign q).costLower * G.test.path.joinCost t z.re :=
                mul_le_mul_of_nonneg_right hsmallFactor hjoinCostNonneg
              _ ≤ ((oldSource sign q).precision - sourcePrecision) *
                    (oldSource sign q).cost z := by
                calc
                  _ = ((oldSource sign q).precision - sourcePrecision) *
                      ((oldSource sign q).costLower * G.test.path.joinCost t z.re) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left hcost' hprecisionRemainderNonneg
          calc
            logPlusNorm (normalizer z) ≤
                ((oldSource sign q).precision - sourcePrecision) *
                  (oldSource sign q).cost z := hhigh
            _ ≤ ((oldSource sign q).precision - sourcePrecision) *
                (oldSource sign q).cost z + sourceFactorConstant :=
              le_add_of_nonneg_right hsourceFactorConstantNonneg
      | cutoff c r hrj hdep hzeros cosine hlater =>
          obtain ⟨child, _hchildGt, hchildPos, hchildBefore⟩ := F.leading r hdep
          have hchildAfter : sourceBand ≤ child :=
            terminal_cutoff_leading_at_or_after_band hchildPos hzeros
          have hchildLeP : child ≤ p := terminalIndexLeLast last child
          rcases cutoffReady.after z.re ((le_max_right _ _).trans htail) with
            ⟨herrCut, himCut, hgapCut, hantiCut, hdomCut⟩
          have him : |z.im| ≤ 1 := himCut sign sourceBand z rfl hz
          have hsideOr : signedHeight sign z ≤
              (G.test.geometry.room sign sourceBand).side z.re ∨ ∀ l, ¬ child < l := by
            rcases lt_or_eq_of_le hchildLeP with hlt | heq
            · refine Or.inl ?_
              have hsourceLt : sourceBand < p := hchildAfter.trans_lt hlt
              have hstop :=
                (G.coupled.packet () sign).source_stops_at_join q z hnz hsourceLt
              have hstartRoom : (G.test.geometry.room sign sourceBand).start < z.re := by
                rw [G.test.geometry.common_start]
                exact hsourceStart
              exact terminalStopsBelowSide G.test.geometry hstartRoom hstop
            · refine Or.inr ?_
              intro l hl
              rw [heq] at hl
              rw [Fin.lt_def] at hl
              have := l.isLt
              omega
          have hlower := terminalCutoffLogLower G.control cutoffReady.delta_pos
            cutoffReady.coeffMin_pos cutoffReady.coeffMin_le cutoffReady.coeff_tail
            (terminalReadyTail G a G.coupled.sourcePrecision cutoffReady)
            hz hsideOr him herrCut (fun l hl => hgapCut child l hl) hdep hrj hchildAfter
            hchildPos hchildBefore
          have hchildLog : 0 ≤ G.test.path.referenceLog child z.re :=
            le_trans zero_le_one
              (G.test.geometry.reference_positive sign sourceBand child z.re hz.1).le
          have hsec : ∀ l, cosine = some l →
              Real.log (1 + G.test.path.referenceLog l z.re) ≤
                G.test.path.referenceLog child z.re + Real.log cutoffReady.cosineK := by
            intro l hl
            exact cutoffReady.cosine_log r child l z.re hsourceStart hdep
              (le_trans hrj.le (hlater l hl)) hchildBefore hantiCut
          have herrOne : G.test.geometry.error.value z.re ≤ 1 :=
            le_trans (le_trans herrCut (min_le_right _ _)) (by norm_num)
          have hbaseExp := terminalCutoffBaselineGe G.control (cosine := cosine) hz hlower
            herrOne cutoffReady.cosineK_one hchildLog hlater hsec
          have hbaseMech : Real.exp
              ((cutoffReady.coeffMin * G.test.path.scale child z.re) /
                (2 * (G.family.commonBound + 1) *
                  (1 + G.test.path.referenceLog child z.re) ^ (G.control.bufferPower + 5)) -
                (G.request.taylorOrder + 2 : ℝ) * G.family.commonBound -
                (1 + (G.control.bufferPower : ℝ) *
                  (G.test.path.referenceLog child z.re + Real.log cutoffReady.cosineK))) ≤
              (SourceMechanism.baseline sign G.test (oldSource sign q).mechanism) z := by
            rw [hmech]
            cases cosine <;> simpa [SourceMechanism.baseline] using hbaseExp
          have hlogNorm : logPlusNorm (normalizer z) ≤
              |a| * Real.exp (G.test.geometry.constant *
                G.test.path.referenceLog p z.re) := by
            simpa only [normalizer] using terminalNormalizerFarBound a hfreeJetBound
          have hdomExp := terminalDominationExp (hdomCut child)
          have hcost' : (oldSource sign q).costLower *
              (SourceMechanism.baseline sign G.test (oldSource sign q).mechanism) z ≤
              (oldSource sign q).cost z :=
            (oldSource sign q).cost_comparison z hz hready hnz
          have hCLp : 0 ≤ Real.exp (G.test.geometry.constant *
              G.test.path.referenceLog p z.re) := (Real.exp_pos _).le
          have hfactor := terminalFactorFromDomination hlogNorm
            (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)) hCLp
            G.coupled.sourcePrecision_positive.le hdomExp hbaseMech hprecisionRemainder
            hcostLowerCommon hprecisionRemainderNonneg
            ((Real.exp_pos _).le.trans hbaseMech) hcost'
          exact hfactor.trans (le_add_of_nonneg_right hsourceFactorConstantNonneg)
    · have hcostPositive := (oldSource sign q).cost_positive z hz hready hnz
      have hnonneg : 0 ≤ ((oldSource sign q).precision - sourcePrecision) *
          (oldSource sign q).cost z :=
        mul_nonneg hprecisionRemainderNonneg hcostPositive.le
      have hsourceErrorInterval : z.re ∈
          Set.Icc G.test.geometry.commonStart sourceErrorStart := by
        exact ⟨hsourceStart.le, le_of_not_ge htail⟩
      have hreferenceBoundAtZ := hsourceReferenceBound z.re hsourceErrorInterval
      have hreferenceLe : G.test.path.referenceLog p z.re ≤ sourceReferenceBound := by
        have habs : |G.test.path.referenceLog p z.re| ≤ sourceReferenceBound := by
          simpa only [Real.norm_eq_abs] using hreferenceBoundAtZ
        exact (abs_le.mp habs).2
      have hfreeExpBound : ‖Complex.exp (G.test.path.freeLog z lastFree)‖ ≤
          Real.exp (G.test.geometry.constant * sourceReferenceBound) := by
        calc
          _ ≤ Real.exp (G.test.geometry.constant * G.test.path.referenceLog p z.re) :=
            hfreeJetBound
          _ ≤ Real.exp (G.test.geometry.constant * sourceReferenceBound) :=
            Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hreferenceLe G.test.geometry.constant_positive.le)
      have hnormalizerLow : logPlusNorm (normalizer z) ≤ sourceFactorConstant := by
        have hlog := terminalLogPlusNorm_expLinear a
          (Complex.exp (G.test.path.freeLog z lastFree))
        calc
          logPlusNorm (normalizer z) ≤ |a| *
              |(Complex.exp (G.test.path.freeLog z lastFree)).re| := by
            simpa only [normalizer] using hlog
          _ ≤ |a| * ‖Complex.exp (G.test.path.freeLog z lastFree)‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
          _ ≤ sourceFactorConstant := by
            dsimp [sourceFactorConstant]
            exact mul_le_mul_of_nonneg_left hfreeExpBound (abs_nonneg _)
      calc
        logPlusNorm (normalizer z) ≤ sourceFactorConstant := hnormalizerLow
        _ ≤ ((oldSource sign q).precision - sourcePrecision) *
              (oldSource sign q).cost z + sourceFactorConstant := by linarith
  let newSource : ∀ (sign : Bool) (q : Fin (G.coupled.packet () sign).sourceCount),
      PacketSource (G.evaluation ()) sign ((G.coupled.packet () sign).sourceBand q)
        G.control.far.threshold := fun sign q =>
    Classical.choose (terminalPacketSource_retainPrecision_addConstant (oldSource sign q) normalizer
      sourcePrecision sourceFactorConstant hsourcePrecisionPositive (hsourceBelow sign q)
      (hsourceFactorBound sign q))
  have hnewSource : ∀ sign q,
      (newSource sign q).mechanism = (oldSource sign q).mechanism ∧
        (newSource sign q).value = (fun z => normalizer z * (oldSource sign q).value z) ∧
        (newSource sign q).cost = (oldSource sign q).cost ∧
        (newSource sign q).costLower = (oldSource sign q).costLower ∧
        (newSource sign q).precision = sourcePrecision ∧
        (newSource sign q).prefactor =
          (oldSource sign q).prefactor * Real.exp sourceFactorConstant := by
    intro sign q
    exact Classical.choose_spec (terminalPacketSource_retainPrecision_addConstant
      (oldSource sign q) normalizer sourcePrecision sourceFactorConstant
      hsourcePrecisionPositive (hsourceBelow sign q) (hsourceFactorBound sign q))
  -- The terminal collar part of the `bounded` field: past the left edge the
  -- value is the terminal child's ordinary coefficient up to the isolation
  -- error, and both are bounded on the compact ordinary room.
  have hCollarBounded : ∀ sign z, z ∈ (N.geometry.room sign p).collar → left < z.re →
      ‖value sign z‖ ≤ terminalConstant + coefficientBound := by
    intro sign z hz hzleft
    have huCommon : G.test.geometry.commonStart < z.re := hleftCommon.trans_lt hzleft
    have huStart : (G.test.geometry.room sign p).start < z.re := by
      rw [G.test.geometry.common_start]
      exact huCommon
    have hzold : z ∈ (G.test.geometry.room sign p).collar :=
      terminalNarrowRoom_collar_subset G.test.geometry p sign p hz
    have hcontourRoom : z ∈ (G.test.geometry.room sign p).domain := hzold.1
    have hgoodEq : (N.geometry.room sign p).good z.re =
        (G.test.geometry.room sign p).good z.re := by
      change (terminalNarrowRoom G.test.geometry p sign p).good z.re = _
      exact congrFun (terminalNarrowRoom_good G.test.geometry p sign p) z.re
    have hwidthN : (N.geometry.room sign p).collarWidth z.re ≤
        (G.test.geometry.room sign p).collarWidth z.re :=
      terminalNarrowRoom_collarWidth_le G.test.geometry p sign p huStart
    have htop : signedHeight sign z < (G.test.geometry.room sign p).good z.re +
        (G.test.geometry.room sign p).collarWidth z.re := by
      have habs := hz.2
      rw [hgoodEq] at habs
      obtain ⟨_, hut⟩ := abs_lt.mp habs
      linarith
    have hbelowSide : signedHeight sign z < (G.test.geometry.room sign p).side z.re := by
      have hord := (G.test.geometry.room sign p).ordered z.re huStart
      have hgs := hord.2.1
      have hsw := (G.test.geometry.room sign p).side_positive z.re huStart
      linarith
    have hinterior : z ∈ coupledInterior G.test.geometry sign p p := by
      refine ⟨hcontourRoom, ?_, fun hcon => absurd hcon (lt_irrefl p)⟩
      intro hpos
      let prev : Fin m := ⟨p.val - 1, by omega⟩
      have hprevval : prev.val = p.val - 1 := rfl
      have hnextval : prev.val + 1 = p.val := by omega
      have hnext : prev.val + 1 < m := by rw [hnextval]; exact p.isLt
      have hsucc : (⟨prev.val + 1, hnext⟩ : Fin m) = p := Fin.ext hnextval
      have hstartPrev : (G.test.geometry.room sign prev).start < z.re := by
        rw [G.test.geometry.common_start]
        exact huCommon
      have hprevOrdered := (G.test.geometry.room sign prev).ordered z.re hstartPrev
      have hprevSideWidth := (G.test.geometry.room sign prev).side_positive z.re hstartPrev
      have hcont := G.test.geometry.contours_nested sign prev hnext z.re huCommon
      rw [hsucc] at hcont
      have hlow : (G.test.geometry.room sign p).good z.re -
          (G.test.geometry.room sign p).collarWidth z.re < signedHeight sign z := by
        have habs := hz.2
        rw [hgoodEq] at habs
        obtain ⟨hlo, _⟩ := abs_lt.mp habs
        linarith
      have hprevGS := hprevOrdered.2.1
      linarith
    have hcoupledOld : z ∈ coupledDomain G.test.geometry sign p := by
      refine ⟨p, le_rfl, hcontourRoom, ?_⟩
      have hnot : ¬ p < p := lt_irrefl p
      rwa [if_neg hnot]
    let piece := (G.coupled.packet () sign).piece p le_rfl
    obtain ⟨vPiece, hpiece, hatomPiece⟩ :=
      terminalFormula_empty_at_atoms piece ⟨hcontourRoom, hprefix sign ⟨hz, hzleft⟩⟩
    have hprefixAtom : PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
        (coupledFormula (C := C) sign p p ell).atoms := by
      simp [coupledFormula, PacketFormula.atoms]
    have hparent : (G.coupled.packet () sign).value z =
        ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
      calc
        (G.coupled.packet () sign).value z = piece.jet [] z :=
          (G.coupled.packet () sign).interior_identity p le_rfl z hinterior hcoupledOld (hwindow _ hzleft.le)
        _ = (coupledFormula (C := C) sign p p ell).eval vPiece (G.test.input z) := hpiece
        _ = vPiece (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) (G.test.input z) :=
          terminalCoupledFormula_sameBand_eval vPiece sign p ell (G.test.input z)
        _ = ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z :=
          hatomPiece _ hprefixAtom
    have hchildDomainChild : z ∈ (G.evaluation ()).domain sign
        (PacketLabel.child p (prefixCoefficients ell p) a) := by
      exact hchildDomain sign ⟨hz, hzleft⟩
    have hchildDomain : z ∈ (G.evaluation ()).domain sign
        (PacketLabel.leaf m (Function.update ell p a)) := by
      have hcopy := hchildDomainChild
      rw [terminalChildLabel_eq_leaf p last ell a] at hcopy
      exact hcopy
    obtain ⟨W, r, _, hzW, htag, hlocal⟩ :=
      ((G.evaluation ()).raw sign (PacketLabel.leaf m (Function.update ell p a))).locally_represented
        z hchildDomain
    have hlocalAt := hlocal z ⟨hzW, hchildDomain⟩
    have hrawDomain : G.test.input z ∈
        (C.raw sign (PacketLabel.leaf m (Function.update ell p a))).domain r :=
      hlocalAt.1
    have hrawJet : ((G.evaluation ()).raw sign
        (PacketLabel.leaf m (Function.update ell p a))).jet [] z =
        (C.raw sign (PacketLabel.leaf m (Function.update ell p a))).value r (G.test.input z) := by
      simpa only [complexIndependentJet] using hlocalAt.2 []
    have hchildBound : ‖((G.evaluation ()).raw sign
        (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z‖ ≤ coefficientBound := by
      by_cases hmem : a ∈ C.tree.children sign p (prefixCoefficients ell p)
      · rw [terminalChildLabel_eq_leaf p last ell a]
        have hmemB : a ∈ boundedChildren sign := by
          have hb := hbudgetPositive sign
          have hle : transitionBudget sign ≤ max 0 (transitionBudget sign) :=
            le_max_right _ _
          refine (hboundedChildFinite sign).mem_toFinset.mpr ⟨hmem, ?_⟩
          simp only [Set.mem_Iio]
          linarith
        have hordinary := (G.test.room_ordinary_range hcontourRoom).2
        have hK : G.test.ordinary.value z ∈ compactOrdinary sign :=
          (compactSpec sign).2.1 hordinary
        have hcoeffDomain : G.test.ordinary.value z ∈
            (C.coefficient sign (Function.update ell p a)).domain :=
          hroom sign hordinary
        have hcoeffInput : (fun j : Fin n => (G.test.input z) (Fin.castAdd k j)) ∈
            (C.coefficient sign (Function.update ell p a)).domain := by
          simpa [PacketTest.input] using hcoeffDomain
        have hterminal := C.terminal_identity sign (Function.update ell p a) r
          (G.test.input z) hrawDomain hcoeffInput
        have hterminal' : (C.raw sign (PacketLabel.leaf m (Function.update ell p a))).value r
            (G.test.input z) =
            (C.coefficient sign (Function.update ell p a)).value (G.test.ordinary.value z) := by
          simpa [PacketTest.input] using hterminal
        rw [hrawJet, hterminal']
        cases sign with
        | true => exact (hBtrueBound a hmemB _ hK).trans (le_max_left _ _)
        | false => exact (hBfalseBound a hmemB _ hK).trans (le_max_right _ _)
      · obtain ⟨W', r', _, hzW', _, hlocal'⟩ :=
          ((G.evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) a)).locally_represented z
            hchildDomainChild
        have hlocalAt' := hlocal' z ⟨hzW', hchildDomainChild⟩
        have hzero := C.absent_raw sign p (prefixCoefficients ell p) a hmem r'
          (G.test.input z) hlocalAt'.1
        have hjetChild : ((G.evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z =
            (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).value r'
            (G.test.input z) := by
          simpa only [complexIndependentJet] using hlocalAt'.2 []
        rw [hjetChild, hzero]
        simpa using hcoefficientBoundNonneg
    have hlogAtom : PacketAtom.logarithm sign p p ∈
        (childIsolationFormula C sign p ell a).atoms := by
      simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
    have hprefixAtom' : PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
        (childIsolationFormula C sign p ell a).atoms := by
      simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
    have hchildAtom : PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a) ∈
        (childIsolationFormula C sign p ell a).atoms := by
      simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
    obtain ⟨v, hEvalJet, hEvalAtoms⟩ := terminalFormula_empty_at_atoms (hEval sign) ⟨hz, hzleft⟩
    have hformula : (hEval sign).jet [] z =
        Complex.exp ((a : ℂ) *
          Complex.exp (((G.evaluation ()).logarithm sign p p).jet [] z)) *
          ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
        ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
      rw [hEvalJet, terminalFormula_eval]
      rw [hEvalAtoms _ hlogAtom, hEvalAtoms _ hprefixAtom', hEvalAtoms _ hchildAtom]
      simp [PacketAtom.evaluation]
    have hvalueSum : value sign z =
        (hEval sign).jet [] z +
        ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
      have hlogJet : ((G.evaluation ()).logarithm sign p p).jet [] z =
          (G.test.geometry.determination sign p).logarithm p z :=
        G.evaluation () |>.logarithm_identity sign p p z hcontourRoom
      have hfree := (G.test.geometry.determination sign p).free_identity z
        (G.test.geometry.domain_inside sign p hcontourRoom) lastFree
      have hdetFree : (G.test.geometry.determination sign p).logarithm p z =
          G.test.path.freeLog z lastFree := by
        simpa only [hlastFree] using hfree
      have hfreeEq : G.test.path.freeLog z lastFree =
          ((G.evaluation ()).logarithm sign p p).jet [] z :=
        hdetFree.symm.trans hlogJet.symm
      have hnormEq : normalizer z = Complex.exp ((a : ℂ) *
          Complex.exp (((G.evaluation ()).logarithm sign p p).jet [] z)) := by
        simp [normalizer, hfreeEq]
      simp only [value, hparent, hnormEq]
      rw [hformula]
      ring
    have hbound := hIso sign [] G.control.zeroth z hz hzleft
    have hjoinNonneg : 0 ≤ G.test.path.joinCost p z.re :=
      div_nonneg (Real.exp_pos _).le
        (G.test.geometry.rates_positive sign p z.re huStart).le
    have hexpLe : Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsourcePrecisionPositive.le)
        hjoinNonneg
    have hisoBound : ‖(hEval sign).jet [] z‖ ≤ terminalConstant := by
      calc
        ‖(hEval sign).jet [] z‖ ≤ terminalConstant *
            Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := hbound
        _ ≤ terminalConstant * 1 :=
          mul_le_mul_of_nonneg_left hexpLe hterminalConstantPositive.le
        _ = terminalConstant := by ring
    rw [hvalueSum]
    calc
      ‖(hEval sign).jet [] z +
          ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z‖ ≤
          ‖(hEval sign).jet [] z‖ +
          ‖((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z‖ :=
        norm_add_le _ _
      _ ≤ terminalConstant + coefficientBound := by gcongr

  obtain ⟨growth⟩ :=
    Hilbert16.Separation.exists_coupled_raw_growth G.coupled G.control
  obtain ⟨aBarrier, sAngle, haBarrier, hsAngle, hangle⟩ :=
    terminal_freeLog_barrier G.coupled G.control lastFree hlastFree
  obtain ⟨Senv⟩ :=
    Hilbert16.Blueprint.Packages.separation_source_envelope_proof G.coupled G.control
  obtain ⟨Ccorr, hCcorrPos, hcorr⟩ :=
    Hilbert16.Separation.exists_zeroExtendedPathDefect_correction_bound
  obtain ⟨sGrowth, hsGrowth, hreadyGrowth⟩ :=
    CoupledQuantitativeControl.forward_ready_of_finite G.family growth.threshold
      growth.threshold_expressions
  obtain ⟨sFar, hsFar, hreadyFarShift⟩ :=
    CoupledQuantitativeControl.forward_ready_of_finite G.family G.control.far.threshold
      G.control.far.expressions
  obtain ⟨sEnv, hsEnv, hreadyEnv⟩ :=
    CoupledQuantitativeControl.forward_ready_of_finite G.family Senv.far.threshold
      Senv.far.expressions
  obtain ⟨sBack, hsBack, hback⟩ :=
    Hilbert16.Separation.exists_reference_backstep G.family p 3 (by norm_num)
  set shiftBundle : ℝ :=
    max (max (max (max sGrowth sFar) sEnv) sAngle) growth.backstep with hshiftBundle
  set safeLength : ℝ := G.request.safeIntervalLength with hsafeLength
  set stripWidth : ℝ := G.test.geometry.constant ^ 2 with hstripWidth
  set sourceAmplitude : ℝ :=
    G.coupled.commonBound * Real.exp sourceFactorConstant *
      (sourcePrecision * Senv.costConstant)⁻¹ with hsourceAmplitude
  set defectAmplitude : ℝ :=
    (G.coupled.sourceCount : ℝ) * sourceAmplitude with hdefectAmplitude
  set correctionFloor : ℝ :=
    Real.log (max (Ccorr * (1 + 2 * stripWidth) * defectAmplitude) 1) with hcorrectionFloor
  set innerShift : ℝ :=
    max (max left G.test.geometry.commonStart) correctionFloor + shiftBundle + sBack +
      |safeLength| + 1 with hinnerShift
  set fieldLeft : ℝ := max left innerShift with hfieldLeft
  set growthSlope : ℝ := growth.constant + |a| with hgrowthSlope
  set safeCoefficient : ℝ := 4 * growthSlope + 1 with hsafeCoefficient
  set collarBound : ℝ := terminalConstant + coefficientBound with hcollarBound
  set barrierLevel : ℝ := collarBound + 1 with hbarrierLevel
  set innerBound : ℝ := Real.exp (barrierLevel + 8 * safeCoefficient) + 1 with hinnerBound
  set fieldConstant : ℝ := max terminalConstant innerBound with hfieldConstant
  have hgrowthSlopePos : 0 < growthSlope := by
    rw [hgrowthSlope]
    exact add_pos_of_pos_of_nonneg growth.constant_positive (abs_nonneg a)
  have hsafeCoefficientPos : 0 < safeCoefficient := by
    rw [hsafeCoefficient]
    linarith
  have hbarrierNonneg : 0 ≤ barrierLevel := by
    rw [hbarrierLevel, hcollarBound]
    linarith [hterminalConstantPositive.le, hcoefficientBoundNonneg]
  have hsourceAmplitudeNonneg : 0 ≤ sourceAmplitude := by
    rw [hsourceAmplitude]
    exact mul_nonneg
      (mul_nonneg G.coupled.commonBound_positive.le (Real.exp_pos _).le)
      (inv_nonneg.mpr (mul_nonneg hsourcePrecisionPositive.le Senv.costConstant_positive.le))
  have hdefectNonneg : 0 ≤ defectAmplitude := by
    rw [hdefectAmplitude]
    exact mul_nonneg (Nat.cast_nonneg _) hsourceAmplitudeNonneg
  have hstripNonneg : 0 ≤ stripWidth := by
    rw [hstripWidth]
    positivity
  have hleftLe : left ≤ fieldLeft := by
    rw [hfieldLeft]
    exact le_max_left _ _
  have hcollarConst : collarBound ≤ fieldConstant := by
    have hlevel : collarBound ≤ barrierLevel := by
      rw [hbarrierLevel]
      linarith
    have hexpLevel : barrierLevel ≤ Real.exp barrierLevel := by
      linarith [Real.add_one_le_exp barrierLevel]
    have hwide : Real.exp barrierLevel ≤ Real.exp (barrierLevel + 8 * safeCoefficient) :=
      Real.exp_le_exp.mpr <| by
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hsafeCoefficientPos.le]
    have hinner : Real.exp (barrierLevel + 8 * safeCoefficient) ≤ innerBound := by
      rw [hinnerBound]
      linarith [Real.exp_pos (barrierLevel + 8 * safeCoefficient)]
    exact (hlevel.trans (hexpLevel.trans (hwide.trans hinner))).trans
      (by rw [hfieldConstant]; exact le_max_right _ _)
  have hsGrowthLe : sGrowth ≤ shiftBundle := by
    rw [hshiftBundle]
    exact (le_max_left sGrowth sFar).trans
      ((le_max_left _ sEnv).trans ((le_max_left _ sAngle).trans (le_max_left _ _)))
  have hsFarLe : sFar ≤ shiftBundle := by
    rw [hshiftBundle]
    exact (le_max_right sGrowth sFar).trans
      ((le_max_left _ sEnv).trans ((le_max_left _ sAngle).trans (le_max_left _ _)))
  have hsEnvLe : sEnv ≤ shiftBundle := by
    rw [hshiftBundle]
    exact (le_max_right _ sEnv).trans ((le_max_left _ sAngle).trans (le_max_left _ _))
  have hsAngleLe : sAngle ≤ shiftBundle := by
    rw [hshiftBundle]
    exact (le_max_right _ sAngle).trans (le_max_left _ _)
  have hbackstepLe : growth.backstep ≤ shiftBundle := by
    rw [hshiftBundle]
    exact le_max_right _ _
  let normalized : ℂ → ℂ := fun w =>
    Hilbert16.Separation.fullCoupledValue G.coupled () w * normalizer w
  have hInnerBound : ∀ z₀, z₀ ∈ Hilbert16.Separation.innerGoodDomain G.test.geometry p →
      fieldLeft < z₀.re → ‖normalized z₀‖ ≤ innerBound := by
    intro z₀ hz₀ hz₀left
    let geom := G.test.geometry
    set columnStart : ℝ := z₀.re - sBack - |safeLength| - 1 with hcolumnStart
    have hz₀big : innerShift < z₀.re := (le_max_right left innerShift).trans_lt hz₀left
    have hcolumnFloor : max (max left geom.commonStart) correctionFloor + shiftBundle <
        columnStart := by
      rw [hcolumnStart]
      linarith [hz₀big, hinnerShift]
    have hcolumnCommon : geom.commonStart + shiftBundle < columnStart := by
      have hbase : geom.commonStart ≤ max (max left geom.commonStart) correctionFloor :=
        (le_max_right left geom.commonStart).trans (le_max_left _ _)
      linarith
    have hcolumnLeft : left < columnStart := by
      have hbase : left ≤ max (max left geom.commonStart) correctionFloor :=
        (le_max_left left geom.commonStart).trans (le_max_left _ _)
      linarith
    have hcolumnNeed : correctionFloor < columnStart := by
      have hbase : correctionFloor ≤ max (max left geom.commonStart) correctionFloor :=
        le_max_right _ _
      linarith
    have hcolumnGrowth : geom.commonStart + sGrowth ≤ columnStart := by
      linarith [hcolumnCommon, hsGrowthLe]
    have hcolumnFar : geom.commonStart + sFar ≤ columnStart := by
      linarith [hcolumnCommon, hsFarLe]
    have hcolumnEnv : geom.commonStart + sEnv ≤ columnStart := by
      linarith [hcolumnCommon, hsEnvLe]
    have hcolumnAngle : geom.commonStart + sAngle ≤ columnStart := by
      linarith [hcolumnCommon, hsAngleLe]
    have hcolumnBack : G.test.workingAnchor - G.request.backstep + growth.backstep ≤ columnStart := by
      have hbase : left ≤ max (max left geom.commonStart) correctionFloor :=
        (le_max_left _ _).trans (le_max_left _ _)
      linarith only [hbase, hwLeft, hcolumnFloor, hbackstepLe]
    have hcolumnStrict : geom.commonStart < columnStart := by
      linarith [hsGrowth, hcolumnGrowth]
    have hrooms : ∀ sign j, (geom.room sign j).start < columnStart := by
      intro sign j
      rw [geom.common_start]
      exact hcolumnStrict
    have hreadyColumn : ∀ u ∈ Set.Icc columnStart (columnStart + safeLength),
        growth.threshold.Ready G.test.path u := by
      intro u hu
      exact hreadyGrowth () u (hcolumnGrowth.trans hu.1)
    obtain ⟨ub, hub, hsafe⟩ := growth.safe_columns () columnStart hcolumnBack hrooms hreadyColumn
    have hubLeft : left < ub := lt_of_lt_of_le hcolumnLeft hub.1
    have hubStart : geom.commonStart < ub := lt_of_lt_of_le hcolumnStrict hub.1
    have hubNeed : correctionFloor ≤ ub := hcolumnNeed.le.trans hub.1
    have hubAngle : geom.commonStart + sAngle ≤ ub := hcolumnAngle.trans hub.1
    have hubGrowth : geom.commonStart + sGrowth ≤ ub := hcolumnGrowth.trans hub.1
    have hubFar : geom.commonStart + sFar ≤ ub := hcolumnFar.trans hub.1
    have hubEnv : geom.commonStart + sEnv ≤ ub := hcolumnEnv.trans hub.1
    have hubBack : G.test.workingAnchor - G.request.backstep + growth.backstep ≤ ub := hcolumnBack.trans hub.1
    have hubTarget : ub + sBack + 1 ≤ z₀.re := by
      have hubUpper := hub.2
      rw [hcolumnStart] at hubUpper
      have hlength : safeLength ≤ |safeLength| := le_abs_self _
      linarith
    have hubStep : ub + sBack ≤ z₀.re := by linarith
    let U := Hilbert16.Separation.innerGoodDomain geom p ∩ {w : ℂ | ub < w.re}
    obtain ⟨hclU, hfrU⟩ :=
      Hilbert16.Separation.innerGoodDomain_slab_closure geom p hubStart
    have hUopen : IsOpen U :=
      (Hilbert16.Separation.innerGoodDomain_isOpen geom p).inter
        (isOpen_lt continuous_const Complex.continuous_re)
    have hpack : ∀ w ∈ closure U,
        geom.commonStart < w.re ∧ ub ≤ w.re ∧
        (∀ sign, signedHeight sign w ≤ (geom.room sign p).good w.re) ∧
        ∃ sign, w ∈ coupledDomain geom sign p ∧ w ∈ G.test.path.domain ∧
          Hilbert16.Separation.fullCoupledValue G.coupled () w =
            (G.coupled.packet () sign).value w ∧
          (G.coupled.packet () sign).rate p w =
            Complex.exp (G.test.path.freeLog w lastFree) := by
      intro w hw
      obtain ⟨hwub, hwh⟩ := hclU w hw
      have hstart : geom.commonStart < w.re := lt_of_lt_of_le hubStart hwub
      obtain ⟨sign, j, -, -, hroom, -, hcoupled⟩ :=
        terminalGood_band_piece geom p hstart hwh
      refine ⟨hstart, hwub, hwh, sign, hcoupled, geom.path_domain sign j hroom, ?_, ?_⟩
      · exact (Hilbert16.Separation.fullCoupledValue_eqOn G.control () sign) hcoupled
      · exact terminal_rate_eq_exp_freeLog (G.coupled.packet () sign) last lastFree hlastFree
          hcoupled
    have hUpath : U ⊆ G.test.path.domain := by
      intro w hw
      exact (hpack w (subset_closure hw)).2.2.2.choose_spec.2.1
    have hUfull : U ⊆ fullCoupledDomain geom p := by
      intro w hw
      exact ⟨(hpack w (subset_closure hw)).2.2.2.choose,
        (hpack w (subset_closure hw)).2.2.2.choose_spec.1⟩
    have hclPath : closure U ⊆ G.test.path.domain := by
      intro w hw
      exact (hpack w hw).2.2.2.choose_spec.2.1
    have hclFull : closure U ⊆ fullCoupledDomain geom p := by
      intro w hw
      exact ⟨(hpack w hw).2.2.2.choose, (hpack w hw).2.2.2.choose_spec.1⟩
    have hnormAbs : ∀ w, ‖normalizer w‖ =
        Real.exp (a * (Complex.exp (G.test.path.freeLog w lastFree)).re) := by
      intro w
      simp only [normalizer, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    let Lfun : ℂ → ℂ := fun w => G.test.path.freeLog w lastFree
    let Zfun : ℂ → ℂ := fun w => Complex.exp (Lfun w)
    have hLat : ∀ w ∈ closure U, DifferentiableAt ℂ Lfun w := by
      intro w hw
      exact (analyticAt_pi_iff.mp (G.test.path.freeLog_analytic w
        ((hpack w hw).2.2.2.choose_spec.2.1)) lastFree).differentiableAt
    have hL : DiffContOnCl ℂ Lfun U := by
      refine ⟨fun w hw => (hLat w (subset_closure hw)).differentiableWithinAt, ?_⟩
      intro w hw
      exact (hLat w hw).continuousAt.continuousWithinAt
    have hZat : ∀ w ∈ closure U, DifferentiableAt ℂ Zfun w := by
      intro w hw
      simpa [Zfun, Lfun] using (hLat w hw).cexp
    have hZ : DiffContOnCl ℂ Zfun U := by
      refine ⟨fun w hw => (hZat w (subset_closure hw)).differentiableWithinAt, ?_⟩
      intro w hw
      exact (hZat w hw).continuousAt.continuousWithinAt
    have hnormCont : ContinuousOn normalizer (closure U) :=
      hnormalizerSmooth.continuousOn.mono hclPath
    have hfullAt (w : ℂ) (hw : w ∈ closure U) :
        ContDiffAt ℝ 1 (Hilbert16.Separation.fullCoupledValue G.coupled ()) w :=
      Hilbert16.Separation.contDiffOn_fullCoupledValue G.control () w (hclFull hw)
        (hwindow _ (hubLeft.le.trans (hpack w hw).2.1))
    have hfullCont : ContinuousOn (Hilbert16.Separation.fullCoupledValue G.coupled ())
        (closure U) :=
      fun w hw => (hfullAt w hw).continuousAt.continuousWithinAt
    have hfCont : ContinuousOn normalized (closure U) := hfullCont.mul hnormCont
    have hfC1 : ContDiffOn ℝ 1 normalized U := by
      have hfullSmooth : ContDiffOn ℝ 1 (Hilbert16.Separation.fullCoupledValue G.coupled ()) U :=
        fun w hw => (hfullAt w (subset_closure hw)).contDiffWithinAt
      have hnormSmooth := hnormalizerSmooth.mono hUpath
      simpa [normalized] using hfullSmooth.mul hnormSmooth
    have hreadyFarW : ∀ w ∈ closure U,
        G.control.far.threshold.Ready G.test.path w.re := by
      intro w hw
      exact hreadyFarShift () w.re (hubFar.trans (hpack w hw).2.1)
    have hreadyEnvW : ∀ w ∈ closure U, Senv.far.threshold.Ready G.test.path w.re := by
      intro w hw
      exact hreadyEnv () w.re (hubEnv.trans (hpack w hw).2.1)
    have hreadyGrowthW : ∀ w ∈ closure U, growth.threshold.Ready G.test.path w.re := by
      intro w hw
      exact hreadyGrowth () w.re (hubGrowth.trans (hpack w hw).2.1)
    have hspare : ∀ (cost u : ℝ),
        Real.exp (Senv.costConstant * Real.exp u) ≤ cost →
        Real.exp (-sourcePrecision * cost) ≤
          (sourcePrecision * Senv.costConstant)⁻¹ * Real.exp (-u) := by
      intro cost u hcost
      have ha : 0 < sourcePrecision := hsourcePrecisionPositive
      have hc : 0 < Senv.costConstant := Senv.costConstant_positive
      have hUc : Senv.costConstant * Real.exp u ≤ cost := by
        linarith [Real.add_one_le_exp (Senv.costConstant * Real.exp u)]
      have hExp : sourcePrecision * Senv.costConstant * Real.exp u ≤
          Real.exp (sourcePrecision * cost) := by
        calc
          _ = sourcePrecision * (Senv.costConstant * Real.exp u) := by ring
          _ ≤ sourcePrecision * cost := mul_le_mul_of_nonneg_left hUc ha.le
          _ ≤ Real.exp (sourcePrecision * cost) := by
            linarith [Real.add_one_le_exp (sourcePrecision * cost)]
      have hinv := inv_anti₀ (mul_pos (mul_pos ha hc) (Real.exp_pos u)) hExp
      have hleftEq : Real.exp (-sourcePrecision * cost) =
          (Real.exp (sourcePrecision * cost))⁻¹ := by
        rw [show -sourcePrecision * cost = -(sourcePrecision * cost) by ring, Real.exp_neg]
      rw [hleftEq, Real.exp_neg]
      simpa only [mul_inv_rev, mul_comm] using hinv
    have honeLe : ∀ w ∈ U, ‖Hilbert16.Separation.pathDefect normalized w‖ ≤
        defectAmplitude * Real.exp (-w.re) := by
      intro w hw
      obtain ⟨-, -, -, sign, hcoupled, hpath, hvalueEq, -⟩ := hpack w (subset_closure hw)
      have hfar : G.control.far.threshold.Ready G.test.path w.re :=
        hreadyFarW w (subset_closure hw)
      have henvReady : Senv.far.threshold.Ready G.test.path w.re :=
        hreadyEnvW w (subset_closure hw)
      have hbounds : G.coupled.bounds.threshold.Ready G.test.path w.re :=
        G.control.far.packet_ready () w.re hfar
      have hfullDiff : DifferentiableAt ℝ
          (Hilbert16.Separation.fullCoupledValue G.coupled ()) w :=
        (hfullAt w (subset_closure hw)).differentiableAt (by norm_num)
      have hnormDiff : DifferentiableAt ℝ normalizer w :=
        ((hnormalizer w hpath).differentiableAt).restrictScalars ℝ
      have hnormHol : DifferentiableAt ℂ normalizer w :=
        (hnormalizer w hpath).differentiableAt
      have hdefectEq : Hilbert16.Separation.pathDefect normalized w =
          normalizer w * ∑ q, ((G.coupled.packet () sign).source q).value w := by
        have hmul := Hilbert16.Separation.pathDefect_mul hfullDiff hnormDiff
        have hzero := Hilbert16.Separation.pathDefect_eq_zero_of_differentiableAt hnormHol
        have hraw : Hilbert16.Separation.pathDefect
            (Hilbert16.Separation.fullCoupledValue G.coupled ()) w =
            ∑ q, ((G.coupled.packet () sign).source q).value w := by
          simpa [Hilbert16.Separation.pathDefect] using
            Hilbert16.Separation.fullCoupledValue_exact_defect G.control hcoupled
              (hwindow _ (hubLeft.le.trans (hpack w (subset_closure hw)).2.1))
        simpa [normalized, hzero, hraw, mul_zero, zero_add] using hmul
      have hterm : ∀ q, ‖normalizer w * ((G.coupled.packet () sign).source q).value w‖ ≤
          sourceAmplitude * Real.exp (-w.re) := by
        intro q
        by_cases hzero : ((G.coupled.packet () sign).source q).value w = 0
        · rw [hzero, mul_zero, norm_zero]
          exact mul_nonneg hsourceAmplitudeNonneg (Real.exp_pos _).le
        · have hroom := (G.coupled.packet () sign).source_in_band q hzero
          have hest := (newSource sign q).estimate w hroom hfar
          have hvalueNew : (newSource sign q).value w =
              normalizer w * ((G.coupled.packet () sign).source q).value w := by
            rw [(hnewSource sign q).2.1]
            simp [oldSource, Hilbert16.RootTargets.packetSource_of_stronger]
          have hpref : (newSource sign q).prefactor ≤
              G.coupled.commonBound * Real.exp sourceFactorConstant := by
            rw [(hnewSource sign q).2.2.2.2.2]
            exact mul_le_mul_of_nonneg_right
              (by simpa [oldSource, Hilbert16.RootTargets.packetSource_of_stronger] using
                G.coupled.source_prefactor () sign q)
              (Real.exp_pos _).le
          have hprecEq : (newSource sign q).precision = sourcePrecision :=
            (hnewSource sign q).2.2.2.2.1
          have hcostEq : (newSource sign q).cost w =
              ((G.coupled.packet () sign).source q).cost w := by
            rw [(hnewSource sign q).2.2.1]
            simp [oldSource, Hilbert16.RootTargets.packetSource_of_stronger]
          have hdouble := Senv.double_exponential () sign q w hcoupled henvReady hzero
          have htail := hspare _ w.re hdouble
          have hpreNonneg : 0 ≤ (newSource sign q).prefactor :=
            (newSource sign q).prefactor_positive.le
          calc
            ‖normalizer w * ((G.coupled.packet () sign).source q).value w‖ =
                ‖(newSource sign q).value w‖ := by rw [hvalueNew]
            _ ≤ (newSource sign q).prefactor *
                Real.exp (-(newSource sign q).precision * (newSource sign q).cost w) := hest
            _ ≤ (G.coupled.commonBound * Real.exp sourceFactorConstant) *
                Real.exp (-(newSource sign q).precision * (newSource sign q).cost w) :=
              mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
            _ ≤ (G.coupled.commonBound * Real.exp sourceFactorConstant) *
                ((sourcePrecision * Senv.costConstant)⁻¹ * Real.exp (-w.re)) := by
              rw [hprecEq, hcostEq]
              exact mul_le_mul_of_nonneg_left htail
                (mul_nonneg G.coupled.commonBound_positive.le (Real.exp_pos _).le)
            _ = sourceAmplitude * Real.exp (-w.re) := by
              rw [hsourceAmplitude]
              ring
      have hcount : ((G.coupled.packet () sign).sourceCount : ℝ) ≤ G.coupled.sourceCount :=
        Nat.cast_le.mpr (G.coupled.source_count () sign)
      calc
        ‖Hilbert16.Separation.pathDefect normalized w‖ =
            ‖normalizer w * ∑ q, ((G.coupled.packet () sign).source q).value w‖ := by
          rw [hdefectEq]
        _ = ‖∑ q, normalizer w * ((G.coupled.packet () sign).source q).value w‖ := by
          rw [Finset.mul_sum]
        _ ≤ ∑ q, ‖normalizer w * ((G.coupled.packet () sign).source q).value w‖ :=
          norm_sum_le _ _
        _ ≤ ∑ q, sourceAmplitude * Real.exp (-w.re) := Finset.sum_le_sum (fun q _ => hterm q)
        _ = ((G.coupled.packet () sign).sourceCount : ℝ) * sourceAmplitude *
            Real.exp (-w.re) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
        _ ≤ defectAmplitude * Real.exp (-w.re) := by
          rw [hdefectAmplitude]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcount hsourceAmplitudeNonneg) (Real.exp_pos _).le
    have hstripW : ∀ w ∈ U, ub < w.re ∧ w.im ∈ Set.Icc (-stripWidth) stripWidth := by
      intro w hw
      obtain ⟨hgood, hre⟩ := hw
      have hpred : geom.commonStart < w.re ∧
          ∀ sign, signedHeight sign w < (geom.room sign p).good w.re := by
        simpa only [Hilbert16.Separation.innerGoodDomain, mem_ofPred_eq] using hgood
      have hre' : ub < w.re := by simpa only [mem_ofPred_eq] using hre
      have him := Hilbert16.Separation.innerGood_im_bound geom p hpred.1
        (fun sign => (hpred.2 sign).le)
      rw [← hstripWidth] at him
      exact ⟨hre', abs_le.mp him⟩
    have hcorrApply := hcorr U normalized (-stripWidth) stripWidth ub defectAmplitude
      hUopen hfC1 (neg_le_self hstripNonneg) hdefectNonneg hstripW honeLe
    obtain ⟨-, hhol, hTcont, hTbound, -⟩ := hcorrApply
    let T : ℂ → ℂ := fun w => (Complex.I / 2) *
      Hilbert16.Separation.areaCauchyTransform
        (Hilbert16.Separation.zeroExtendedPathDefect U normalized) w
    have hTle : ∀ w, ‖T w‖ ≤ 1 := by
      intro w
      have hbound := hTbound w
      have hwidth : stripWidth - (-stripWidth) = 2 * stripWidth := by ring
      rw [hwidth] at hbound
      have hcoef : Ccorr * (1 + 2 * stripWidth) * defectAmplitude * Real.exp (-ub) ≤ 1 := by
        have hpos : 0 < max (Ccorr * (1 + 2 * stripWidth) * defectAmplitude) 1 := by
          exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hexpFloor : Real.exp correctionFloor =
            max (Ccorr * (1 + 2 * stripWidth) * defectAmplitude) 1 := by
          rw [hcorrectionFloor, Real.exp_log hpos]
        have hprodLe : Ccorr * (1 + 2 * stripWidth) * defectAmplitude ≤
            Real.exp correctionFloor := by
          rw [hexpFloor]
          exact le_max_left _ _
        have hexpLe : Real.exp (-ub) ≤ Real.exp (-correctionFloor) :=
          Real.exp_le_exp.mpr (by linarith)
        calc
          Ccorr * (1 + 2 * stripWidth) * defectAmplitude * Real.exp (-ub) ≤
              Real.exp correctionFloor * Real.exp (-correctionFloor) := by
            exact mul_le_mul hprodLe hexpLe (Real.exp_pos _).le (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
      exact hbound.trans hcoef
    let hfun : ℂ → ℂ := fun w => normalized w - T w
    have hh : DiffContOnCl ℂ hfun U :=
      ⟨by simpa [hfun, T] using hhol, hfCont.sub hTcont.continuousOn⟩
    have hmonoReady : ∀ w ∈ closure U,
        ‖hfun w‖ ≤ Real.exp (growthSlope * (Zfun w).re +
          (growthSlope * G.test.path.enteringExceptional p + 1)) := by
      intro w hw
      obtain ⟨hstart, hwub, hgoods, sign, hcoupled, -, hvalueEq, hrateEq⟩ := hpack w hw
      have hgrow := growth.growth () sign w (hubBack.trans hwub) hcoupled
        (hreadyGrowthW w hw)
      rw [hrateEq] at hgrow
      have hlog : logPlusNorm ((G.coupled.packet () sign).value w) ≤
          growth.constant * (Zfun w).re +
            growth.constant * G.test.path.enteringExceptional p := by
        simpa [Zfun, Lfun] using hgrow
      have hvalueLe : ‖(G.coupled.packet () sign).value w‖ ≤
          Real.exp (growth.constant * (Zfun w).re +
            growth.constant * G.test.path.enteringExceptional p) :=
        Hilbert16.Separation.norm_le_exp_of_logPlusNorm_le hlog
      have hangleW := hangle () w (hubAngle.trans (hpack w hw).2.1) hgoods
      have hreNonneg : 0 ≤ (Zfun w).re := by linarith [hangleW.2.2.2]
      have hnormLe : ‖normalizer w‖ ≤ Real.exp (|a| * (Zfun w).re) := by
        rw [hnormAbs]
        unfold Zfun Lfun
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self a)
          (by simpa [Zfun, Lfun] using hreNonneg))
      have hsplit : ‖normalized w‖ ≤ Real.exp (growthSlope * (Zfun w).re +
          growth.constant * G.test.path.enteringExceptional p) := by
        have hprod : ‖normalized w‖ = ‖(G.coupled.packet () sign).value w‖ * ‖normalizer w‖ := by
          unfold normalized
          rw [hvalueEq, norm_mul]
        rw [hprod]
        calc
          ‖(G.coupled.packet () sign).value w‖ * ‖normalizer w‖ ≤
              Real.exp (growth.constant * (Zfun w).re +
                growth.constant * G.test.path.enteringExceptional p) *
              Real.exp (|a| * (Zfun w).re) :=
            mul_le_mul hvalueLe hnormLe (norm_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (growthSlope * (Zfun w).re +
              growth.constant * G.test.path.enteringExceptional p) := by
            rw [← Real.exp_add, hgrowthSlope]
            ring_nf
      have hE : 0 ≤ G.test.path.enteringExceptional p :=
        Hilbert16.Separation.enteringExceptional_nonneg G.test.path p
      have hnn : 0 ≤ growthSlope * (Zfun w).re +
          growth.constant * G.test.path.enteringExceptional p := by
        have hconstLe : 0 ≤ growth.constant := growth.constant_positive.le
        positivity
      calc
        ‖hfun w‖ ≤ ‖normalized w‖ + ‖T w‖ := by
          simpa [hfun] using norm_sub_le (normalized w) (T w)
        _ ≤ Real.exp (growthSlope * (Zfun w).re +
            growth.constant * G.test.path.enteringExceptional p) + 1 := by
          linarith [hsplit, hTle w]
        _ ≤ Real.exp (growthSlope * (Zfun w).re +
            growth.constant * G.test.path.enteringExceptional p + 1) :=
          Hilbert16.Separation.exp_add_one_le_exp_add_one hnn
        _ ≤ Real.exp (growthSlope * (Zfun w).re +
            (growthSlope * G.test.path.enteringExceptional p + 1)) := by
          apply Real.exp_le_exp.mpr
          have hconstLe : growth.constant ≤ growthSlope := by
            rw [hgrowthSlope]
            exact le_add_of_nonneg_right (abs_nonneg a)
          have hmul := mul_le_mul_of_nonneg_right hconstLe hE
          linarith
    let fref : ℝ → ℝ := G.test.path.referenceLog p
    set fb : ℝ := fref ub with hfb
    have hfbPos : 1 < fb := by
      rw [hfb]
      exact geom.reference_positive true p p ub (by rw [geom.common_start]; exact hubStart)
    have hfront : ∀ w ∈ frontier U, ‖hfun w‖ ≤ Real.exp barrierLevel ∨
        (w.re = ub ∧ ‖hfun w‖ ≤ Real.exp (safeCoefficient * Real.exp fb)) := by
      intro w hw
      have hwcl : w ∈ closure U := frontier_subset_closure hw
      by_cases hlatw : ∃ sign, signedHeight sign w = (geom.room sign p).good w.re
      · left
        obtain ⟨sign, hsign⟩ := hlatw
        obtain ⟨hstart, hwub, -, -⟩ := hpack w hwcl
        have hroomStart : (geom.room sign p).start < w.re := by
          rw [geom.common_start]
          exact hstart
        have hord := (geom.room sign p).ordered w.re hroomStart
        have hcw := (geom.room sign p).collar_positive w.re hroomStart
        have hsw := (geom.room sign p).side_positive w.re hroomStart
        have hgoodLower : (geom.room sign p).lower w.re < signedHeight sign w := by
          rw [hsign]
          linarith [hord.1, hcw]
        have hgoodSide : signedHeight sign w < (geom.room sign p).side w.re := by
          rw [hsign]
          linarith [hord.2.1, hcw, hsw]
        have hgoodUpper : signedHeight sign w < (geom.room sign p).upper w.re := by
          rw [hsign]
          linarith [hord.2.2, hsw, hgoodSide]
        have hroomp : w ∈ (geom.room sign p).domain := by
          unfold BandRoom.domain
          simpa only [mem_ofPred_eq] using ⟨hroomStart, hgoodLower, hgoodUpper⟩
        have hcoupledSign : w ∈ coupledDomain geom sign p := by
          refine ⟨p, le_rfl, hroomp, ?_⟩
          have hnot : ¬ p < p := lt_irrefl p
          rw [if_neg hnot]
          exact hgoodSide
        have hroomN : w ∈ (N.geometry.room sign p).domain := by
          change w ∈ (terminalNarrowRoom G.test.geometry p sign p).domain
          rw [terminalNarrowRoom_domain]
          exact hroomp
        have hgoodEq : (N.geometry.room sign p).good w.re = (geom.room sign p).good w.re := by
          change (terminalNarrowRoom G.test.geometry p sign p).good w.re = _
          exact congrFun (terminalNarrowRoom_good G.test.geometry p sign p) w.re
        have hwidthPos : 0 < (N.geometry.room sign p).collarWidth w.re :=
          (N.geometry.room sign p).collar_positive w.re (by
            change (terminalNarrowRoom G.test.geometry p sign p).start < w.re
            rw [terminalNarrowRoom_start, geom.common_start]
            exact hstart)
        have hcollarN : w ∈ (N.geometry.room sign p).collar := by
          refine ⟨hroomN, ?_⟩
          rw [hgoodEq, hsign, sub_self, abs_zero]
          exact hwidthPos
        have hvalueBound := hCollarBounded sign w hcollarN (hubLeft.trans_le hwub)
        have hnormValue : normalized w = value sign w := by
          unfold normalized value
          rw [Hilbert16.Separation.fullCoupledValue_eqOn G.control () sign hcoupledSign]
        calc
          ‖hfun w‖ ≤ ‖normalized w‖ + ‖T w‖ := by
            simpa [hfun] using norm_sub_le (normalized w) (T w)
          _ ≤ collarBound + 1 := by
            rw [hnormValue, hcollarBound]
            linarith [hvalueBound, hTle w]
          _ ≤ Real.exp barrierLevel := by
            rw [hbarrierLevel]
            calc
              collarBound + 1 ≤ Real.exp collarBound := Real.add_one_le_exp collarBound
              _ ≤ Real.exp (collarBound + 1) :=
                Real.exp_le_exp.mpr (by linarith)
      · right
        have hwre : w.re = ub := by
          rcases hfrU w hw with hre | ⟨sign, hsign⟩
          · exact hre
          · exact absurd ⟨sign, hsign⟩ hlatw
        refine ⟨hwre, ?_⟩
        obtain ⟨hstart, -, hgoods, sign, hcoupled, -, hvalueEq, hrateEq⟩ := hpack w hwcl
        have hsafeBound := hsafe sign w hcoupled hwre (hreadyGrowthW w hwcl)
        rw [hrateEq] at hsafeBound
        have hlog : logPlusNorm ((G.coupled.packet () sign).value w) ≤
            growth.constant * (Zfun w).re := by
          simpa [Zfun, Lfun] using hsafeBound
        have hvalueLe : ‖(G.coupled.packet () sign).value w‖ ≤
            Real.exp (growth.constant * (Zfun w).re) :=
          Hilbert16.Separation.norm_le_exp_of_logPlusNorm_le hlog
        have hangleW := hangle () w (hubAngle.trans (hpack w hwcl).2.1) hgoods
        have hreNonneg : 0 ≤ (Zfun w).re := by linarith [hangleW.2.2.2]
        have hnormLe : ‖normalizer w‖ ≤ Real.exp (|a| * (Zfun w).re) := by
          rw [hnormAbs]
          unfold Zfun Lfun
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self a)
            (by simpa [Zfun, Lfun] using hreNonneg))
        have hprod : ‖normalized w‖ ≤ Real.exp (growthSlope * (Zfun w).re) := by
          unfold normalized
          rw [hvalueEq, norm_mul]
          calc
            ‖(G.coupled.packet () sign).value w‖ * ‖normalizer w‖ ≤
                Real.exp (growth.constant * (Zfun w).re) *
                  Real.exp (|a| * (Zfun w).re) :=
              mul_le_mul hvalueLe hnormLe (norm_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (growthSlope * (Zfun w).re) := by
              rw [← Real.exp_add, hgrowthSlope]
              ring_nf
        have hnn : 0 ≤ growthSlope * (Zfun w).re := by
          have := hreNonneg
          have := hgrowthSlopePos.le
          positivity
        have hZle : (Zfun w).re ≤ Real.exp (fb + 1) := by
          have hRe : (Lfun w).re ≤ fref ub + 1 := by
            have hineq := (abs_le.mp hangleW.2.1).2
            rw [hwre] at hineq
            linarith
          calc
            (Zfun w).re ≤ ‖Zfun w‖ := Complex.re_le_norm _
            _ = Real.exp (Lfun w).re := by
              unfold Zfun
              rw [Complex.norm_exp]
            _ ≤ Real.exp (fref ub + 1) := Real.exp_le_exp.mpr hRe
            _ = Real.exp (fb + 1) := by rw [hfb]
        have heThree : Real.exp (fb + 1) ≤ 3 * Real.exp fb := by
          rw [Real.exp_add]
          have := Real.exp_one_lt_three
          have := Real.exp_pos fb
          nlinarith
        have honeExp : 1 ≤ Real.exp fb := Real.one_le_exp (by linarith)
        calc
          ‖hfun w‖ ≤ ‖normalized w‖ + ‖T w‖ := by
            simpa [hfun] using norm_sub_le (normalized w) (T w)
          _ ≤ Real.exp (growthSlope * (Zfun w).re) + 1 := by
            linarith [hprod, hTle w]
          _ ≤ Real.exp (growthSlope * (Zfun w).re + 1) :=
            Hilbert16.Separation.exp_add_one_le_exp_add_one hnn
          _ ≤ Real.exp (safeCoefficient * Real.exp fb) := by
            apply Real.exp_le_exp.mpr
            rw [hsafeCoefficient]
            nlinarith [hZle, heThree, honeExp, hgrowthSlopePos.le]
    have hz₀U : z₀ ∈ U := by
      refine ⟨hz₀, ?_⟩
      have : ub < z₀.re := by linarith
      simpa only [mem_ofPred_eq] using this
    have hmono : MonotoneOn fref (Set.Ici ub) :=
      (Hilbert16.Separation.referenceLog_strictMonoOn geom p).monotoneOn.mono
        (fun x hx => lt_of_lt_of_le hubStart hx)
    have hmax := Hilbert16.Separation.norm_le_of_two_barriers (f := fref) (fb := fb)
      (B := geom.constant ^ 2)
      (c := growthSlope * G.test.path.enteringExceptional p + 1)
      hh hZ hL hbarrierNonneg hsafeCoefficientPos.le hgrowthSlopePos.le haBarrier
      (fun w hw => (hpack w hw).2.1)
      (fun w _ => rfl)
      (fun w hw => (hangle () w (hubAngle.trans (hpack w hw).2.1) (hpack w hw).2.2.1).1)
      (fun w hw => (hangle () w (hubAngle.trans (hpack w hw).2.1) (hpack w hw).2.2.1).2.1)
      hmono rfl
      (fun w hw => (hangle () w (hubAngle.trans (hpack w hw).2.1) (hpack w hw).2.2.1).2.2.1)
      (fun w hw => by
        have hlow := (hangle () w (hubAngle.trans (hpack w hw).2.1) (hpack w hw).2.2.1).2.2.2
        linarith)
      (fun w hw => Hilbert16.Separation.innerGood_im_bound geom p
        (lt_of_lt_of_le hubStart (hpack w hw).2.1) (hpack w hw).2.2.1)
      hmonoReady hfront hz₀U
    have hz₀cl : z₀ ∈ closure U := subset_closure hz₀U
    have hgoods₀ := (hpack z₀ hz₀cl).2.2.1
    have hangle₀ := hangle () z₀ (hubAngle.trans (hpack z₀ hz₀cl).2.1) hgoods₀
    have hfz : 3 * fb ≤ fref z₀.re := by
      have hstep := hback () ub z₀.re hubStart hubStep
      simpa [fref, hfb] using hstep
    have hleftDrop : 4 * safeCoefficient * Real.exp (3 / 2 * fb) *
        Real.exp (-(Lfun z₀).re / 2) ≤ 8 * safeCoefficient := by
      have hReLow : fref z₀.re - 1 ≤ (Lfun z₀).re := by
        have hineq := (abs_le.mp hangle₀.2.1).1
        linarith
      have hsum : 3 / 2 * fb + -(Lfun z₀).re / 2 ≤ 1 / 2 := by linarith
      have hpair : Real.exp (3 / 2 * fb) * Real.exp (-(Lfun z₀).re / 2) ≤ 2 := by
        rw [← Real.exp_add]
        calc
          Real.exp (3 / 2 * fb + -(Lfun z₀).re / 2) ≤ Real.exp (1 / 2) :=
            Real.exp_le_exp.mpr hsum
          _ ≤ 2 := by
            have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
              rw [← Real.exp_add]
              norm_num
            have := Real.exp_one_lt_three
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc
        4 * safeCoefficient * Real.exp (3 / 2 * fb) * Real.exp (-(Lfun z₀).re / 2) =
            4 * safeCoefficient *
              (Real.exp (3 / 2 * fb) * Real.exp (-(Lfun z₀).re / 2)) := by ring
        _ ≤ 4 * safeCoefficient * 2 :=
          mul_le_mul_of_nonneg_left hpair (by linarith)
        _ = 8 * safeCoefficient := by ring
    have hhBound : ‖hfun z₀‖ ≤ Real.exp (barrierLevel + 8 * safeCoefficient) :=
      hmax.trans (Real.exp_le_exp.mpr (by linarith))
    calc
      ‖normalized z₀‖ = ‖hfun z₀ + T z₀‖ := by simp [hfun]
      _ ≤ ‖hfun z₀‖ + ‖T z₀‖ := norm_add_le _ _
      _ ≤ Real.exp (barrierLevel + 8 * safeCoefficient) + 1 := by
        linarith [hhBound, hTle z₀]
      _ = innerBound := by rw [hinnerBound]
  have hBounded : ∀ sign z, z ∈ terminalCoupledDomain N.geometry sign p →
      fieldLeft < z.re → ‖value sign z‖ ≤ fieldConstant := by
    intro sign z hz hzleft
    by_cases hcol : z ∈ (N.geometry.room sign p).collar
    · exact (hCollarBounded sign z hcol (hleftLe.trans_lt hzleft)).trans hcollarConst
    · have hmemN := terminal_noncollar_mem_innerGood N.geometry p hz hcol
      have hmem : z ∈ Hilbert16.Separation.innerGoodDomain G.test.geometry p := by
        refine ⟨?_, ?_⟩
        · simpa [N, terminalNarrowing, terminalNarrowGeometry] using hmemN.1
        · intro s
          have hgoodEq : (N.geometry.room s p).good z.re =
              (G.test.geometry.room s p).good z.re := by
            change (terminalNarrowRoom G.test.geometry p s p).good z.re = _
            exact congrFun (terminalNarrowRoom_good G.test.geometry p s p) z.re
          have hlt := hmemN.2 s
          rw [hgoodEq] at hlt
          simpa [Hilbert16.Separation.innerGoodDomain, mem_ofPred_eq] using hlt
      have hzc : z ∈ coupledDomain G.test.geometry sign p := N.coupled_subset sign hz.1
      have hval : value sign z = normalized z := by
        unfold value normalized
        rw [Hilbert16.Separation.fullCoupledValue_eqOn G.control () sign hzc]
      have hinner := hInnerBound z hmem hzleft
      rw [hval]
      exact hinner.trans (by rw [hfieldConstant]; exact le_max_right _ _)
  refine ⟨{
    lastFree := lastFree
    last_free := hlastFree
    narrowing := cutN
    domain_open := by
      intro sign
      rw [hcut]
      exact (isOpen_terminalCoupledDomain_narrowing G.test.geometry p last sign
        (G.control.domains_open () sign)).inter (isOpen_lt continuous_const Complex.continuous_re)
    normalizer := normalizer
    normalizer_formula := by intro z; rfl
    normalizer_holomorphic := hnormalizer
    value := value
    value_formula := by intro sign z; rfl
    smooth := hvalueSmooth
    left := fieldLeft
    left_after_start := hleftStart.trans_le hleftLe
    ready_forward := by
      intro u hu
      exact hready u ((hreadyStart.trans hleftLe).trans hu)
    ray_covered := fun sign u hu =>
      Hilbert16.PackageProofs.TerminalIsolation.terminal_ray_mem_inner cutN.geometry sign p
        (hleftLe.trans_lt hu)
    boundary_covered := fun sign u hu => subset_closure
      (Hilbert16.PackageProofs.TerminalIsolation.goodContour_mem_terminalDomain cutN.geometry sign p
        (hleftLe.trans_lt hu))
    coefficient_room := hroom
    earlier_room := hearlier
    constant := fieldConstant
    constant_positive := by
      rw [hfieldConstant]
      exact lt_of_lt_of_le hterminalConstantPositive (le_max_left _ _)
    precision := sourcePrecision
    precision_positive := hsourcePrecisionPositive
    bounded := fun sign z hz => hBounded sign z ((hcut sign).subset hz).1
    evaluation := fun sign => (hEval sign).restrict fun _ hz => hcutCollar sign hz
    isolation := by
      intro sign word hword z hz hzleft
      exact (hIso sign word hword z (hcutCollar sign hz).1 (hleftLe.trans_lt hzleft)).trans
        (mul_le_mul_of_nonneg_right (le_max_left terminalConstant innerBound)
          (Real.exp_pos _).le)
    boundary_error := by
      intro sign u hu
      have huCommon : G.test.geometry.commonStart < u :=
        (hleftCommon.trans hleftLe).trans_lt hu
      have huStart : (G.test.geometry.room sign p).start < u := by
        rw [G.test.geometry.common_start]
        exact huCommon
      obtain ⟨hcontourRoom, hheight, hgoodSide⟩ :=
        goodContour_mem_room G.test.geometry sign p huStart
      let z := atHeight sign u ((G.test.geometry.room sign p).good u)
      have hzre : z.re = u := by simp [z, atHeight]
      have hgoodEq : (N.geometry.room sign p).good u =
          (G.test.geometry.room sign p).good u := by
        change (terminalNarrowRoom G.test.geometry p sign p).good u = _
        exact congrFun (terminalNarrowRoom_good G.test.geometry p sign p) u
      have hroomN : z ∈ (N.geometry.room sign p).domain := by
        change z ∈ (terminalNarrowRoom G.test.geometry p sign p).domain
        rw [terminalNarrowRoom_domain]
        exact hcontourRoom
      have hNpStart : (N.geometry.room sign p).start < u := by
        change (terminalNarrowRoom G.test.geometry p sign p).start < u
        rw [terminalNarrowRoom_start, G.test.geometry.common_start]
        exact huCommon
      have hwidth := (N.geometry.room sign p).collar_positive u hNpStart
      have hcollar : z ∈ (N.geometry.room sign p).collar := by
        refine ⟨hroomN, ?_⟩
        change |signedHeight sign z - (N.geometry.room sign p).good z.re| <
          (N.geometry.room sign p).collarWidth z.re
        rw [hzre, hheight, hgoodEq]
        simpa using hwidth
      have hcoupledOld : z ∈ coupledDomain G.test.geometry sign p := by
        refine ⟨p, le_rfl, hcontourRoom, ?_⟩
        have hnot : ¬ p < p := lt_irrefl p
        rw [if_neg hnot]
        rw [hheight, hzre]
        exact hgoodSide
      have hinterior : z ∈ coupledInterior G.test.geometry sign p p :=
        goodContour_mem_terminalInterior G.test.geometry sign p huStart
      have hzleft : left < z.re := by rw [hzre]; exact hleftLe.trans_lt hu
      let piece := (G.coupled.packet () sign).piece p le_rfl
      obtain ⟨vPiece, hpiece, hatomPiece⟩ :=
        terminalFormula_empty_at_atoms piece ⟨hcontourRoom, hprefix sign ⟨hcollar, hzleft⟩⟩
      have hprefixAtom : PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
          (coupledFormula (C := C) sign p p ell).atoms := by
        simp [coupledFormula, PacketFormula.atoms]
      have hparent : (G.coupled.packet () sign).value z =
          ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
        calc
          (G.coupled.packet () sign).value z = piece.jet [] z :=
            (G.coupled.packet () sign).interior_identity p le_rfl z hinterior hcoupledOld (hwindow _ hzleft.le)
          _ = (coupledFormula (C := C) sign p p ell).eval vPiece (G.test.input z) := hpiece
          _ = vPiece (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) (G.test.input z) :=
            terminalCoupledFormula_sameBand_eval vPiece sign p ell (G.test.input z)
          _ = ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z :=
            hatomPiece _ hprefixAtom
      have hlogJet : ((G.evaluation ()).logarithm sign p p).jet [] z =
          (G.test.geometry.determination sign p).logarithm p z :=
        G.evaluation () |>.logarithm_identity sign p p z hcontourRoom
      have hfree := (G.test.geometry.determination sign p).free_identity z
        (G.test.geometry.domain_inside sign p hcontourRoom) lastFree
      have hdetFree : (G.test.geometry.determination sign p).logarithm p z =
          G.test.path.freeLog z lastFree := by
        simpa only [hlastFree] using hfree
      have hfreeEq : G.test.path.freeLog z lastFree =
          ((G.evaluation ()).logarithm sign p p).jet [] z :=
        hdetFree.symm.trans hlogJet.symm
      have hnormEq : normalizer z = Complex.exp ((a : ℂ) *
          Complex.exp (((G.evaluation ()).logarithm sign p p).jet [] z)) := by
        simp [normalizer, hfreeEq]
      have hlogAtom : PacketAtom.logarithm sign p p ∈
          (childIsolationFormula C sign p ell a).atoms := by
        simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
      have hprefixAtom' : PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
          (childIsolationFormula C sign p ell a).atoms := by
        simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
      have hchildAtom : PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a) ∈
          (childIsolationFormula C sign p ell a).atoms := by
        simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
      obtain ⟨v, hEvalJet, hEvalAtoms⟩ := terminalFormula_empty_at_atoms (hEval sign) ⟨hcollar, hzleft⟩
      have hformula : (hEval sign).jet [] z =
          Complex.exp ((a : ℂ) * Complex.exp (((G.evaluation ()).logarithm sign p p).jet [] z)) *
            ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
          ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
        rw [hEvalJet, terminalFormula_eval]
        rw [hEvalAtoms _ hlogAtom, hEvalAtoms _ hprefixAtom', hEvalAtoms _ hchildAtom]
        simp [PacketAtom.evaluation]
      let nu : Space m := Function.update ell p a
      have hchildDomain : z ∈
          (G.evaluation ()).domain sign (PacketLabel.leaf m nu) := by
        have h := (hEval sign).atom_domains
          (PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) hchildAtom ⟨hcollar, hzleft⟩
        have hchildDomain' : z ∈ (G.evaluation ()).domain sign
            (PacketLabel.child p (prefixCoefficients ell p) a) := by
          simpa only [PacketAtom.domain] using h
        simpa only [terminalChildLabel_eq_leaf p last ell a] using hchildDomain'
      obtain ⟨W, r, _, hzW, htag, hlocal⟩ :=
        ((G.evaluation ()).raw sign (PacketLabel.leaf m nu)).locally_represented z hchildDomain
      have hlocalAt := hlocal z ⟨hzW, hchildDomain⟩
      have hrawDomain : G.test.input z ∈ (C.raw sign (PacketLabel.leaf m nu)).domain r :=
        hlocalAt.1
      have hrawJet : ((G.evaluation ()).raw sign (PacketLabel.leaf m nu)).jet [] z =
          (C.raw sign (PacketLabel.leaf m nu)).value r (G.test.input z) := by
        simpa only [complexIndependentJet] using hlocalAt.2 []
      have hordinary := (G.test.room_ordinary_range hcontourRoom).2
      have hcoeffDomain : G.test.ordinary.value z ∈ (C.coefficient sign nu).domain :=
        hroom sign hordinary
      have hcoeffInput : (fun j : Fin n => (G.test.input z) (Fin.castAdd k j)) ∈
          (C.coefficient sign nu).domain := by
        simpa [PacketTest.input] using hcoeffDomain
      have hterminal := C.terminal_identity sign nu r (G.test.input z) hrawDomain hcoeffInput
      have hterminal' : (C.raw sign (PacketLabel.leaf m nu)).value r (G.test.input z) =
          (C.coefficient sign nu).value (G.test.ordinary.value z) := by
        simpa [PacketTest.input] using hterminal
      have hchildCoefficient :
          ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z =
            (C.coefficient sign nu).value (G.test.ordinary.value z) := by
        rw [terminalChildLabel_eq_leaf p last ell a]
        exact hrawJet.trans hterminal'
      have hvalueDifference : value sign z - (C.coefficient sign nu).value
          (G.test.ordinary.value z) = (hEval sign).jet [] z := by
        calc
          value sign z - (C.coefficient sign nu).value (G.test.ordinary.value z) =
              ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z *
                Complex.exp ((a : ℂ) * Complex.exp
                  (((G.evaluation ()).logarithm sign p p).jet [] z)) -
                ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
                  simp [value, hparent, hnormEq]
                  rw [hchildCoefficient]
          _ = (hEval sign).jet [] z := by
            rw [hformula]
            all_goals ring
      have hbound := hIso sign [] G.control.zeroth z hcollar
        (hleftLe.trans_lt (by rw [hzre]; exact hu))
      have hbound' : ‖(hEval sign).jet [] z‖ ≤
          terminalConstant *
            Real.exp (-sourcePrecision * G.test.path.joinCost p u) := by
        simpa [hzre] using hbound
      have hresult : ‖value sign z - (C.coefficient sign nu).value
          (G.test.ordinary.value z)‖ ≤ terminalConstant *
            Real.exp (-sourcePrecision * G.test.path.joinCost p u) := by
        rw [hvalueDifference]
        exact hbound'
      have hpoint : z = atHeight sign u ((N.geometry.room sign p).good u) := by
        simp [z, hgoodEq]
      have hresult' := hresult.trans (mul_le_mul_of_nonneg_right
        (le_max_left terminalConstant innerBound) (Real.exp_pos _).le)
      rw [hfieldConstant]
      rw [hpoint] at hresult'
      exact hresult'
    source := newSource
    source_value := by
      intro sign q z
      rw [(hnewSource sign q).2.1]
      simp [oldSource, Hilbert16.RootTargets.packetSource_of_stronger]
      ring
    source_mechanism := by
      intro sign q
      simpa [oldSource, Hilbert16.RootTargets.packetSource_of_stronger] using
        (hnewSource sign q).1
    source_cost := by
      intro sign q
      simpa [oldSource, Hilbert16.RootTargets.packetSource_of_stronger] using
        (hnewSource sign q).2.2.1
    source_precision := by
      intro sign q
      rw [(hnewSource sign q).2.2.2.2.1]
    source_prefactor := by
      intro sign q
      calc
        (newSource sign q).prefactor = (oldSource sign q).prefactor *
            Real.exp sourceFactorConstant :=
          (hnewSource sign q).2.2.2.2.2
        _ = ((G.coupled.packet () sign).source q).prefactor *
            Real.exp sourceFactorConstant := by
          simp [oldSource, Hilbert16.RootTargets.packetSource_of_stronger]
        _ ≤ G.coupled.commonBound * Real.exp sourceFactorConstant :=
          mul_le_mul_of_nonneg_right (G.coupled.source_prefactor () sign q)
            (Real.exp_pos _).le
        _ ≤ terminalConstant := hcommonBoundLe
        _ ≤ fieldConstant := by rw [hfieldConstant]; exact le_max_left _ _
    exact_defect := by
      intro sign z hz hleft
      have hzCoupledN : z ∈ coupledDomain N.geometry sign p := ((hcut sign).subset hz).1.1
      have hzCoupled : z ∈ coupledDomain G.test.geometry sign p :=
        N.coupled_subset sign hzCoupledN
      have ⟨j, hj, hroom, _⟩ := hzCoupled
      have hzpath : z ∈ G.test.path.domain :=
        G.test.geometry.path_domain sign j hroom
      have hreadyFar : G.control.far.threshold.Ready G.test.path z.re :=
        hready z.re ((hreadyStart.trans hleftLe).trans hleft.le)
      have hreadyBounds : G.coupled.bounds.threshold.Ready G.test.path z.re :=
        G.control.far.packet_ready () z.re hreadyFar
      let f : ℂ → ℂ := (G.coupled.packet () sign).value
      have hfd : DifferentiableAt ℝ f z :=
        ((G.coupled.packet () sign).smooth z hzCoupled
          (hwindow _ (hleftLe.trans hleft.le))).differentiableAt (by norm_num)
      have hnormAt : AnalyticAt ℂ normalizer z := hnormalizer z hzpath
      have hgd : DifferentiableAt ℝ normalizer z :=
        hnormAt.differentiableAt.restrictScalars ℝ
      have hnormalizerDefect :
          fderiv ℝ normalizer z Complex.I - Complex.I * fderiv ℝ normalizer z 1 = 0 := by
        have hcomplex := hnormAt.differentiableAt.hasFDerivAt.restrictScalars ℝ
        rw [hcomplex.fderiv]
        change (fderiv ℂ normalizer z) Complex.I -
          Complex.I * (fderiv ℂ normalizer z) 1 = 0
        have hlinear := (fderiv ℂ normalizer z).map_smul Complex.I (1 : ℂ)
        simpa only [smul_eq_mul, mul_one, sub_eq_zero] using hlinear
      have hproduct :
          fderiv ℝ (fun w => f w * normalizer w) z Complex.I -
              Complex.I * fderiv ℝ (fun w => f w * normalizer w) z 1 =
            normalizer z * (fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1) := by
        have hprodI := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I)
          (fderiv_mul hfd hgd)
        have hprod1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1)
          (fderiv_mul hfd hgd)
        have hprodI' :
            fderiv ℝ (fun w => f w * normalizer w) z Complex.I =
              f z * fderiv ℝ normalizer z Complex.I +
                normalizer z * fderiv ℝ f z Complex.I := by
          change fderiv ℝ (f * normalizer) z Complex.I = _
          simpa [smul_eq_mul, mul_comm] using hprodI
        have hprod1' :
            fderiv ℝ (fun w => f w * normalizer w) z 1 =
              f z * fderiv ℝ normalizer z 1 +
                normalizer z * fderiv ℝ f z 1 := by
          change fderiv ℝ (f * normalizer) z 1 = _
          simpa [smul_eq_mul, mul_comm] using hprod1
        have hnormRelation : fderiv ℝ normalizer z Complex.I =
            Complex.I * fderiv ℝ normalizer z 1 :=
          sub_eq_zero.mp hnormalizerDefect
        rw [hprodI', hprod1', hnormRelation]
        calc
          _ = f z * (Complex.I * fderiv ℝ normalizer z 1) +
                normalizer z * fderiv ℝ f z Complex.I -
                Complex.I * (f z * fderiv ℝ normalizer z 1 +
                  normalizer z * fderiv ℝ f z 1) := by ring
          _ = normalizer z * (fderiv ℝ f z Complex.I -
                Complex.I * fderiv ℝ f z 1) := by ring
      have hold := (G.coupled.packet () sign).exact_defect z hzCoupled (hwindow _ (hleftLe.trans hleft.le))
      change fderiv ℝ (value sign) z Complex.I -
          Complex.I * fderiv ℝ (value sign) z 1 = _
      rw [show value sign = fun w => f w * normalizer w from rfl, hproduct, hold]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rw [(hnewSource sign q).2.1]
      simp [oldSource, Hilbert16.RootTargets.packetSource_of_stronger]
  }⟩

end Hilbert16.ZeroTargets
