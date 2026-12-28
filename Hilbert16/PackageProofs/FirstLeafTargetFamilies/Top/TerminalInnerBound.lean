import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.CorrectedGrowth
import Hilbert16.PackageProofs.TerminalIsolation.GoodCoordinates
import Hilbert16.PackageProofs.TerminalIsolation.GoodCorrection
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.GoodSlab
import Hilbert16.PackageProofs.TerminalIsolation.InnerBound
import Hilbert16.PackageProofs.TerminalIsolation.ReferenceBackstep
import Hilbert16.PackageProofs.TerminalIsolation.TwoBarrierMaximum
/-!
# A common bound on terminal good-contour interiors

The same raw-growth constant and one reference backstep serve every member.
Common readiness and a common tilt feed the two-barrier maximum principle
on the actual good slabs at individually selected safe columns.
Source: 03-separation.tex:450–481,1065–1147,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- One bound and one additional backstep precede all members. -/
theorem leaf_terminal_good_inner_bound (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (raw : CoupledGrowth G)
    (lf : Fin k) (hlf : F.freeNode lf = p) (a C₀ tilt : ℝ) (left₀ : ι → ℝ)
    (hC₀ : 0 ≤ C₀) (htilt : 0 < tilt)
    (hcommon : ∀ i, (A.test i).geometry.commonStart < left₀ i)
    (back_ready : ∀ i, (A.test i).workingAnchor - R.backstep + raw.backstep ≤ left₀ i)
    (ready : ∀ i u, left₀ i ≤ u → raw.threshold.Ready (A.test i).path u)
    (angle : ∀ i (z : ℂ), left₀ i ≤ z.re →
      (∀ sign, signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re) →
      |((A.test i).path.freeLog z lf).im| < Real.pi / 2 ∧
      |((A.test i).path.freeLog z lf).re - (A.test i).path.referenceLog p z.re| ≤ 1 ∧
      Real.exp (tilt * z.re) / 2 * (Complex.exp ((A.test i).path.freeLog z lf)).re ≤
        (Complex.exp ((A.test i).path.freeLog z lf) * Complex.exp ((tilt : ℂ) * z)).re ∧
      2 ≤ (Complex.exp ((A.test i).path.freeLog z lf)).re)
    (hcollar : ∀ i sign z, left₀ i < z.re →
      signedHeight sign z = ((A.test i).geometry.room sign p).good z.re →
      ‖terminalNormalizedFullValue G i lf a z‖ ≤ C₀)
    (hcorrection : ∀ i cut, left₀ i ≤ cut →
      DiffContOnCl ℂ (fun z => terminalNormalizedFullValue G i lf a z -
        terminalGoodCorrection G i lf a cut z) (terminalGoodSlab (A.test i).geometry p cut) ∧
      ∀ z, ‖terminalGoodCorrection G i lf a cut z‖ ≤ 1) :
    ∃ B shift : ℝ, 0 < B ∧ 0 ≤ shift ∧
      ∀ i, ∀ z ∈ terminalGoodDomain (A.test i).geometry p, left₀ i + shift < z.re →
        ‖terminalNormalizedFullValue G i lf a z‖ ≤ B := by
  obtain ⟨back, hback0, hback⟩ := exists_reference_backstep A p 3 (by norm_num)
  let shift := back + |R.safeIntervalLength| + 2
  let slope := raw.constant + |a|
  let safe := 4 * slope + 1
  let level := C₀ + 1
  let B := Real.exp (level + 8 * safe) + 1
  have hslope : 0 < slope := add_pos_of_pos_of_nonneg raw.constant_positive (abs_nonneg a)
  have hsafe : 0 < safe := by dsimp [safe]; linarith
  refine ⟨B, shift, by dsimp [B]; positivity,
    by dsimp [shift]; linarith [abs_nonneg R.safeIntervalLength], ?_⟩
  intro i z₀ hz₀ hz₀left
  let geom := (A.test i).geometry
  let P := (A.test i).path
  let start := z₀.re - back - |R.safeIntervalLength| - 1
  have hbaseStart : left₀ i < start := by dsimp [start, shift] at *; linarith
  have hstartCommon : geom.commonStart < start := (hcommon i).trans hbaseStart
  have hstartBack : (A.test i).workingAnchor - R.backstep + raw.backstep ≤ start :=
    (back_ready i).trans hbaseStart.le
  have hreadyStart : ∀ u, start ≤ u → raw.threshold.Ready P u := by
    intro u hu
    exact ready i u (hbaseStart.le.trans hu)
  obtain ⟨ub, hub, hsafeColumn⟩ := raw.safe_columns i start hstartBack
    (fun sign j => by rw [geom.common_start]; exact hstartCommon)
    (fun u hu => hreadyStart u hu.1)
  have hubCommon : geom.commonStart < ub := hstartCommon.trans_le hub.1
  have hubLeft : left₀ i < ub := hbaseStart.trans_le hub.1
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
  obtain ⟨hh, hT⟩ := hcorrection i ub hubLeft.le
  obtain ⟨hL, hZ⟩ := terminalGoodSlab_freeLog_regular geom p lf hubCommon
  have hcl : ∀ z ∈ closure U, ub ≤ z.re ∧
      (∀ sign, signedHeight sign z ≤ (geom.room sign p).good z.re) ∧
      |z.im| ≤ geom.constant ^ 2 ∧ z ∈ P.domain ∧ z ∈ fullCoupledDomain geom p := by
    intro z hz
    exact terminalGoodSlab_closure_coverage geom p hubCommon hz
  have hangleCl (z : ℂ) (hz : z ∈ closure U) :=
    angle i z (hubLeft.le.trans (hcl z hz).1) (hcl z hz).2.1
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
      have hb := hcollar i sign z (hubLeft.trans_le (hcl z hzcl).1) hsign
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

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
