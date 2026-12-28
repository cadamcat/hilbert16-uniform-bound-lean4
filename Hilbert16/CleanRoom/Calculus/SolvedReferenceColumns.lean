import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CurveLogJets
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.CurveColumns
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.SafeColumns.Columns
/-! # Safe points on the real references of solved tests

The carried ordinary tests themselves give the real curves for the
inherited sweeps. One old interval and its two flanking intervals fit
inside the new safe interval, so a ready new interval contains a
detuned column of the old length.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:101–127,1077–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.SafeColumns
open scoped ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- A carried real reference meets the curve controls of the inherited
sweeps from its cut. -/
theorem FrameReferences.realCurveAt (A : ControlledPacketTests F b R ι) (carried : FrameReferences C A)
    {N : ℕ} (jet : N ≤ R.jetOrder) (i : ι) (t : ℝ) (past : (A.test i).geometry.commonStart < t) :
    RealCurveAt C (A.test i).path (A.test i).ordinary.real_reference (closure R.ordinary.larger) N A.commonBound t := by
  let T := A.test i
  have cut : T.workingAnchor - R.backstep < t := T.geometry_backstep.symm.trans_lt past
  have range := T.room_ordinary_range (T.root_ray_of_cut_lt C.firstBand C.firstBand_zero true cut)
  have value : complexify (T.ordinary.real_reference t) ∈ R.ordinary.larger := by
    rw [T.ordinary.real_agreement t range.1] at range
    exact range.2
  have path := realTestPath_analyticAt_backstep T C.firstBand C.firstBand_zero cut
  have smooth : ContDiffAt ℝ N T.ordinary.real_reference t := by
    refine contDiffAt_pi.mpr fun j => ?_
    have coordinate : AnalyticAt ℝ (fun x => T.ordinary.real_reference x j) t := by
      simpa only [packetRealSourcePath, Fin.append_left] using (analyticAt_pi_iff.mp path) (Fin.castAdd k j)
    exact coordinate.contDiffAt
  have references := carried i t cut
  refine ⟨smooth, subset_closure value, fun a _ ha => ?_, references.1, references.2⟩
  refine (pi_norm_le_iff_of_nonneg A.commonBound_positive.le).mpr fun j => ?_
  rw [iteratedDeriv_coordinate (smooth.of_le (by exact_mod_cast ha)), Real.norm_eq_abs]
  have bound := A.ordinary_jet_bound i j a (ha.trans jet) t range.1 cut.le
  rwa [Hilbert16.ImplicitRoots.realJet_ofReal, Complex.norm_real, Real.norm_eq_abs] at bound

/-- A positive detuning depending only on the periods of the sweeps. -/
def CurveSweeps.columnDetuning {C : PacketCore Tag F n b} {σ : Type} [Finite σ] (S : CurveSweeps C σ) : ℝ :=
  letI := Fintype.ofFinite σ
  let e := (Fintype.equivFin σ).symm
  3 / 4 * detuning (fun c => S.period (e c))

theorem CurveSweeps.columnDetuning_positive {C : PacketCore Tag F n b} {σ : Type} [Finite σ]
    (S : CurveSweeps C σ) : 0 < S.columnDetuning := by
  letI := Fintype.ofFinite σ
  obtain ⟨positive, _, _⟩ := detuning_spec (fun c => S.period ((Fintype.equivFin σ).symm c))
    (fun c => S.period_positive _)
  unfold columnDetuning
  positivity

/-- The centre of a ready interval contains a column at the detuning
of the sweep periods. -/
theorem CurveSweeps.reference_columns_atDetuning {σ : Type} [Finite σ] (S : CurveSweeps C σ) :
    ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι} {δ : ℝ}, δ ≤ S.columnDetuning →
      S.order ≤ R.jetOrder → S.order ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      FrameReferences C A → closure R.ordinary.larger ⊆ S.near →
      ∀ len : ℝ, 0 < len → 3 * len ≤ R.safeIntervalLength →
      ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (a : ℝ), (A.test i).geometry.commonStart < a →
        (∀ t ∈ Icc a (a + R.safeIntervalLength), H.Ready (A.test i).path t) →
        ∃ u ∈ Icc (a + len) (a + 2 * len), packetRealSourcePath (A.test i) u ∈ S.SafeFor (fun _ => True) δ := by
  classical
  intro R ι A δ detuned jet taylor tuned references fit len len0 length
  letI := Fintype.ofFinite σ
  let e := (Fintype.equivFin σ).symm
  let period := fun c => S.period (e c)
  let offset := fun c => S.offset (e c)
  let owner := fun c => S.owner (e c)
  obtain ⟨K, K0, curve⟩ := S.far A jet taylor tuned (closure R.ordinary.larger)
    R.ordinary.larger_compact_closure fit A.commonBound
  obtain ⟨X, U, find⟩ := CurveColumns.exists_common_columns A offset period owner
    (fun c => S.period_positive (e c)) K K0 detuned len R.collarWindowConstant len0 R.collarWindowConstant_positive.le
  obtain ⟨H₁, common₁, sweep⟩ := curve X U
  obtain ⟨H, common, before, column⟩ := find H₁ common₁
  refine ⟨H, common, fun i a start ready => ?_⟩
  have curveReady (v : ℝ) (hv : v ∈ Icc a (a + 3 * len)) :
      H₁.Ready (A.test i).path v ∧ RealCurveAt C (A.test i).path (A.test i).ordinary.real_reference
        (closure R.ordinary.larger) S.order A.commonBound v :=
    ⟨before i v (ready v ⟨hv.1, hv.2.trans (add_le_add_right length a)⟩),
      references.realCurveAt A jet i v (start.trans_le hv.1)⟩
  choose y smooth smooth' reads using fun c => sweep i (A.test i).ordinary.real_reference a (3 * len) start curveReady
    (e c) (a + len / 2) (a + 5 * len / 2) (by linarith) (by linarith)
  have readyMid (v : ℝ) (hv : v ∈ Icc (a + len - len / 2) (a + len + 3 * len / 2)) : H.Ready (A.test i).path v :=
    ready v ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨u, whereU, good, _⟩ := column i (a + len) y (by linarith) readyMid smooth smooth'
    (fun c v hv => (reads c v ⟨by linarith [hv.1], by linarith [hv.2]⟩).2)
  refine ⟨u, ⟨whereU.1, by linarith [whereU.2]⟩, fun c _ q => ?_⟩
  have same := (reads (e.symm c) u ⟨by linarith [whereU.1], by linarith [whereU.2]⟩).1
  have safe := good (e.symm c) q
  rw [same] at safe
  simpa only [Equiv.apply_symm_apply, period, offset, packetRealSourcePath, freePathInput] using safe

/-- The centre of a ready interval of at least three old lengths
contains a column detuned for the old sweeps. -/
theorem CurveSweeps.exists_reference_columns {σ : Type} [Finite σ] (S : CurveSweeps C σ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι} {δ : ℝ}, δ ≤ δ₀ →
      S.order ≤ R.jetOrder → S.order ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
      FrameReferences C A → closure R.ordinary.larger ⊆ S.near →
      ∀ len : ℝ, 0 < len → 3 * len ≤ R.safeIntervalLength →
      ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (a : ℝ), (A.test i).geometry.commonStart < a →
        (∀ t ∈ Icc a (a + R.safeIntervalLength), H.Ready (A.test i).path t) →
        ∃ u ∈ Icc (a + len) (a + 2 * len), packetRealSourcePath (A.test i) u ∈ S.SafeFor (fun _ => True) δ :=
  ⟨S.columnDetuning, S.columnDetuning_positive, S.reference_columns_atDetuning⟩

#print axioms CurveSweeps.reference_columns_atDetuning
#print axioms FrameReferences.realCurveAt
#print axioms CurveSweeps.exists_reference_columns

end Hilbert16.CleanRoom
