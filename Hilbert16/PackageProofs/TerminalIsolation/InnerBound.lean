import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.CorrectedGrowth
import Hilbert16.PackageProofs.TerminalIsolation.FreeLogBarrier
import Hilbert16.PackageProofs.TerminalIsolation.GoodCoordinates
import Hilbert16.PackageProofs.TerminalIsolation.GoodCorrection
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.GoodSlab
import Hilbert16.PackageProofs.TerminalIsolation.ReferenceBackstep
import Hilbert16.PackageProofs.TerminalIsolation.TwoBarrierMaximum
/-!
# Boundedness on the terminal good-contour domain

The actual corrected normalized function has a bounded lateral boundary.
A safe left column one fixed backstep before the target pays the left
barrier, while the tilted free scale controls infinity. The two-barrier
maximum principle then gives one bound on the entire far inner domain.
Source: 03-separation.tex:450–481,1065–1147.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

theorem exists_terminal_good_inner_bound [Finite ι] (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (raw : CoupledGrowth G) (i : ι)
    (lf : Fin k) (hlf : F.freeNode lf = p) (a C₀ left₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hcommon : (A.test i).geometry.commonStart < left₀)
    (hcollar : ∀ sign z, left₀ < z.re →
      signedHeight sign z = ((A.test i).geometry.room sign p).good z.re →
      ‖terminalNormalizedFullValue G i lf a z‖ ≤ C₀)
    (hcorrection : ∀ cut : ℝ, left₀ ≤ cut →
      DiffContOnCl ℂ (fun z => terminalNormalizedFullValue G i lf a z -
        terminalGoodCorrection G i lf a cut z) (terminalGoodSlab (A.test i).geometry p cut) ∧
      ∀ z, ‖terminalGoodCorrection G i lf a cut z‖ ≤ 1) :
    ∃ B left : ℝ, 0 < B ∧ left₀ ≤ left ∧
      ∀ z ∈ terminalGoodDomain (A.test i).geometry p, left < z.re →
        ‖terminalNormalizedFullValue G i lf a z‖ ≤ B := by
  let geom := (A.test i).geometry
  let P := (A.test i).path
  obtain ⟨tilt, angleLeft, htilt, _, _, hangle⟩ := exists_terminal_freeLog_barrier geom p lf hlf
  obtain ⟨shift, hshift, hready⟩ := CoupledQuantitativeControl.forward_ready_of_finite
    A raw.threshold raw.threshold_expressions
  obtain ⟨back, hback0, hback⟩ := exists_reference_backstep A p 3 (by norm_num)
  let base := max (max left₀ angleLeft)
    ((A.test i).workingAnchor - R.backstep + max shift raw.backstep)
  let left := base + back + |R.safeIntervalLength| + 2
  let slope := raw.constant + |a|
  let safe := 4 * slope + 1
  let level := C₀ + 1
  let B := Real.exp (level + 8 * safe) + 1
  have hslope : 0 < slope := add_pos_of_pos_of_nonneg raw.constant_positive (abs_nonneg a)
  have hsafe : 0 < safe := by dsimp [safe]; linarith
  have hleftBase : left₀ ≤ base := (le_max_left _ _).trans (le_max_left _ _)
  have hangleBase : angleLeft ≤ base := (le_max_right _ _).trans (le_max_left _ _)
  have hwindow : geom.commonStart = (A.test i).workingAnchor - R.backstep :=
    (A.test i).geometry_backstep
  have hshiftBase : geom.commonStart + shift ≤ base := by
    have hb : (A.test i).workingAnchor - R.backstep + max shift raw.backstep ≤ base :=
      le_max_right _ _
    linarith [le_max_left shift raw.backstep]
  have hbackBase : (A.test i).workingAnchor - R.backstep + raw.backstep ≤ base := by
    have hb : (A.test i).workingAnchor - R.backstep + max shift raw.backstep ≤ base :=
      le_max_right _ _
    linarith [le_max_right shift raw.backstep]
  refine ⟨B, left, by dsimp [B]; positivity, ?_, ?_⟩
  · dsimp [left]
    linarith [abs_nonneg R.safeIntervalLength]
  · intro z₀ hz₀ hz₀left
    let start := z₀.re - back - |R.safeIntervalLength| - 1
    have hbaseStart : base < start := by dsimp [start, left] at *; linarith
    have hstartCommon : geom.commonStart < start := hcommon.trans (hleftBase.trans_lt hbaseStart)
    have hstartBack : (A.test i).workingAnchor - R.backstep + raw.backstep ≤ start :=
      hbackBase.trans hbaseStart.le
    have hreadyStart : ∀ u, start ≤ u → raw.threshold.Ready P u := by
      intro u hu
      exact hready i u (hshiftBase.trans (hbaseStart.le.trans hu))
    obtain ⟨ub, hub, hsafeColumn⟩ := raw.safe_columns i start hstartBack
      (fun sign j => by rw [geom.common_start]; exact hstartCommon)
      (fun u hu => hreadyStart u hu.1)
    have hubCommon : geom.commonStart < ub := hstartCommon.trans_le hub.1
    have hubLeft : left₀ < ub := (hleftBase.trans_lt hbaseStart).trans_le hub.1
    have hubAngle : angleLeft ≤ ub := hangleBase.trans (hbaseStart.le.trans hub.1)
    have hubBack : (A.test i).workingAnchor - R.backstep + raw.backstep ≤ ub :=
      hstartBack.trans hub.1
    have hubTarget : ub + back + 1 ≤ z₀.re := by
      have hup := hub.2
      dsimp [start] at hup
      linarith [le_abs_self R.safeIntervalLength]
    let U := terminalGoodSlab geom p ub
    let L : ℂ → ℂ := fun z => P.freeLog z lf
    let Z : ℂ → ℂ := fun z => Complex.exp (L z)
    let T : ℂ → ℂ := terminalGoodCorrection G i lf a ub
    let h : ℂ → ℂ := fun z => terminalNormalizedFullValue G i lf a z - T z
    obtain ⟨hh, hT⟩ := hcorrection ub hubLeft.le
    obtain ⟨hL, hZ⟩ := terminalGoodSlab_freeLog_regular geom p lf hubCommon
    have hcl : ∀ z ∈ closure U, ub ≤ z.re ∧
        (∀ sign, signedHeight sign z ≤ (geom.room sign p).good z.re) ∧
        |z.im| ≤ geom.constant ^ 2 ∧ z ∈ P.domain ∧ z ∈ fullCoupledDomain geom p := by
      intro z hz
      exact terminalGoodSlab_closure_coverage geom p hubCommon hz
    have hangleCl (z : ℂ) (hz : z ∈ closure U) :=
      hangle z (hubAngle.trans (hcl z hz).1) (hcl z hz).2.1
    have hreadyCl : ∀ z ∈ closure U, raw.threshold.Ready P z.re := by
      intro z hz
      exact hreadyStart z.re (hub.1.trans (hcl z hz).1)
    have hglobal : ∀ z ∈ closure U, ‖h z‖ ≤
        Real.exp (slope * (Z z).re + (slope * P.enteringExceptional p + 1)) := by
      intro z hz
      obtain ⟨sign, hcoupled⟩ := (hcl z hz).2.2.2.2
      have hr := raw.growth i sign z (hubBack.trans (hcl z hz).1) hcoupled (hreadyCl z hz)
      rw [terminal_rate_eq_freeLog (G.packet i sign) lf hlf hcoupled] at hr
      have hRe : 0 ≤ (Complex.exp (P.freeLog z lf)).re := by
        linarith [(hangleCl z hz).2.2.2]
      have hE := terminal_enteringExceptional_nonneg P p
      have hb := terminalCorrected_norm_le G Q i sign lf a raw.constant
        (raw.constant * P.enteringExceptional p) raw.constant_positive.le
        (mul_nonneg raw.constant_positive.le hE) hcoupled hRe hr (T z) (hT z)
      refine hb.trans (Real.exp_le_exp.mpr ?_)
      dsimp [slope, Z, L, P]
      nlinarith [mul_nonneg (abs_nonneg a) hE]
    have hfront : ∀ z ∈ frontier U, ‖h z‖ ≤ Real.exp level ∨
        (z.re = ub ∧ ‖h z‖ ≤ Real.exp (safe * Real.exp (P.referenceLog p ub))) := by
      intro z hz
      have hzcl := frontier_subset_closure hz
      by_cases hlat : ∃ sign, signedHeight sign z = (geom.room sign p).good z.re
      · left
        obtain ⟨sign, hsign⟩ := hlat
        have hb := hcollar sign z (hubLeft.trans_le (hcl z hzcl).1) hsign
        have hn : ‖h z‖ ≤ C₀ + 1 := (norm_sub_le _ _).trans (add_le_add hb (hT z))
        exact hn.trans (by dsimp [level]; linarith [Real.add_one_le_exp (C₀ + 1)])
      · right
        have hre : z.re = ub := by
          rcases (terminalGoodSlab_closure_frontier geom p hubCommon).2 z hz with hr | hs
          · exact hr
          · exact (hlat hs).elim
        obtain ⟨sign, hcoupled⟩ := (hcl z hzcl).2.2.2.2
        have hr := hsafeColumn sign z hcoupled hre (hreadyCl z hzcl)
        rw [terminal_rate_eq_freeLog (G.packet i sign) lf hlf hcoupled] at hr
        have hRe : 0 ≤ (Complex.exp (P.freeLog z lf)).re := by
          linarith [(hangleCl z hzcl).2.2.2]
        have hfp : 0 ≤ P.referenceLog p z.re := by
          have hpos := geom.reference_positive true p p z.re
            (by rw [geom.common_start]; exact hubCommon.trans_le (hcl z hzcl).1)
          linarith
        refine ⟨hre, ?_⟩
        have hb := terminalCorrected_left_column_bound G Q i sign lf a raw.constant
          raw.constant_positive.le hcoupled hRe hr (hangleCl z hzcl).2.1 hfp (T z) (hT z)
        simpa only [hre] using hb
    have hzU : z₀ ∈ U := ⟨hz₀, by dsimp [start] at *; linarith⟩
    have hmono : MonotoneOn (P.referenceLog p) (Ici ub) :=
      (terminal_referenceLog_strictMonoOn geom p).monotoneOn.mono
        (fun u hu => hubCommon.trans_le hu)
    have hmax := norm_le_of_two_barriers (f := P.referenceLog p)
      (fb := P.referenceLog p ub) (B := geom.constant ^ 2)
      (c := slope * P.enteringExceptional p + 1)
      hh hZ hL (by dsimp [level]; linarith) hsafe.le hslope.le htilt
      (fun z hz => (hcl z hz).1) (fun z _ => rfl)
      (fun z hz => (hangleCl z hz).1) (fun z hz => (hangleCl z hz).2.1)
      hmono rfl (fun z hz => (hangleCl z hz).2.2.1)
      (fun z hz => by linarith [(hangleCl z hz).2.2.2])
      (fun z hz => (hcl z hz).2.2.1) hglobal hfront hzU
    have hzcl : z₀ ∈ closure U := subset_closure hzU
    have hstep := hback i ub z₀.re hubCommon (by linarith)
    have hXlow : P.referenceLog p z₀.re - 1 ≤ (L z₀).re := by
      have hX := (abs_le.mp (hangleCl z₀ hzcl).2.1).1
      dsimp [L]; linarith
    have hpair : Real.exp (3 / 2 * P.referenceLog p ub) * Real.exp (-(L z₀).re / 2) ≤ 2 := by
      rw [← Real.exp_add]
      calc
        _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 2 := by
          have hsquare : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2 : ℝ)]
    have hdrop : 4 * safe * Real.exp (3 / 2 * P.referenceLog p ub) *
        Real.exp (-(L z₀).re / 2) ≤ 8 * safe := by
      have hp := mul_le_mul_of_nonneg_left hpair (by linarith : 0 ≤ 4 * safe)
      nlinarith only [hp]
    have hsmall : ‖h z₀‖ ≤ Real.exp (level + 8 * safe) :=
      hmax.trans (Real.exp_le_exp.mpr (by linarith))
    calc
      ‖terminalNormalizedFullValue G i lf a z₀‖ = ‖h z₀ + T z₀‖ := by dsimp [h]; simp
      _ ≤ ‖h z₀‖ + ‖T z₀‖ := norm_add_le _ _
      _ ≤ Real.exp (level + 8 * safe) + 1 := add_le_add hsmall (hT z₀)
      _ = B := rfl

end Hilbert16.PackageProofs.TerminalIsolation
