import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.WeightedCurves.WeightedSafeInterval
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # The real curves of carried tests

The carried references give the chart input and its background along the
real ray. The ordinary Taylor control of that test bounds its real jets.
Source: `04-calculus.tex:46–57,101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Any carried test is a real curve of its served chart where the
working ordinary box fits the given box. -/
theorem ServedChart.realCurveAt (V : ServedChart C) (A : ControlledPacketTests F b R ι)
    (carried : V.carrier.Carries A) (control : OrdinaryTaylorControl A R.taylorOrder)
    {box : Set (ComplexSpace n)} (inside : R.ordinary.larger ⊆ box)
    {d : ℕ} (order : d ≤ R.taylorOrder) (i : ι) (u : ℝ)
    (after : (A.test i).workingAnchor - R.backstep < u) :
    RealCurveAt V.chart (A.test i).path (A.test i).ordinary.real_reference box d control.constant u := by
  let T := A.test i
  let j : Fin m := ⟨0, T.path.smallestNode.pos⟩
  have real := T.room_ordinary_range (T.root_ray_of_cut_lt j rfl true after)
  have path : ContDiffAt ℝ ⊤ (packetRealSourcePath T) u :=
    (realTestPath_analyticAt_backstep T j rfl after).contDiffAt
  have smooth : ContDiffAt ℝ ⊤ T.ordinary.real_reference u := by
    refine contDiffAt_pi.mpr fun l => ?_
    have h := (contDiffAt_pi.mp path) (Fin.castAdd k l)
    simpa only [packetRealSourcePath, Fin.append_left] using h
  have room := carried.references i u after
  refine ⟨smooth.of_le le_top, ?_, ?_, room.1, room.2⟩
  · change (fun j => (T.ordinary.real_reference u j : ℂ)) ∈ box
    rw [← T.ordinary.real_agreement u real.1]
    exact inside real.2
  · intro a _ ha
    apply (pi_norm_le_iff_of_nonneg control.constant_positive.le).2
    intro l
    have read : iteratedDeriv a (fun x => T.ordinary.real_reference x l) u =
        iteratedDeriv a T.ordinary.real_reference u l :=
      by
        let projection : Space n →L[ℝ] ℝ := ContinuousLinearMap.proj l
        change iteratedDeriv a (projection ∘ T.ordinary.real_reference) u =
          projection (iteratedDeriv a T.ordinary.real_reference u)
        rw [iteratedDeriv_eq_iteratedFDeriv, projection.iteratedFDeriv_comp_left (smooth.of_le le_top) le_rfl]
        rfl
    rw [← read]
    have jets := control.real_jet_bound i l a (ha.trans order) u real.1 after.le
    rwa [congrFun (Hilbert16.ImplicitRoots.realJet_ofReal a _) u, Complex.norm_real] at jets

/-- All sweeps of one answer use a common detuning and one column in
each ready interval. The entering-window reads stay in the middle-third
window used by the native bounds.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127`. -/
theorem ServedChart.sweptColumns (V : ServedChart C) (A : ControlledPacketTests F b R ι)
    (carried : V.carrier.Carries A) (sweeps : GoodSweeps V.chart)
    (fit : closure R.ordinary.larger ⊆ sweeps.sweeps.near)
    (jets : sweeps.sweeps.order ≤ R.jetOrder) (taylor : sweeps.sweeps.order ≤ R.taylorOrder) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, δ ≤ δ₀ →
      ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i a, (A.test i).geometry.commonStart < a →
        (∀ u ∈ Icc a (a + R.safeIntervalLength), H.Ready (A.test i).path u) →
        ∃ u ∈ Icc a (a + R.safeIntervalLength),
          GoodWindows (A.test i) R.collarWindowConstant
            (Icc (u - R.safeIntervalLength / 3) (u + R.safeIntervalLength / 3))
            (packetRealSourcePath (A.test i)) (sweeps.sets δ) u := by
  obtain ⟨control⟩ := carried.taylor
  obtain ⟨δ₀, positive, meet⟩ := sweeps.meetsCurves
  refine ⟨δ₀, positive, fun δ small => ?_⟩
  let box := closure R.ordinary.larger
  let L := R.safeIntervalLength
  have middle : MeetsCurves V.chart (fun _ => sweeps.sets δ) sweeps.sweeps.near
      sweeps.sweeps.order (L / 3) R.collarWindowConstant :=
    meet δ small sweeps.sweeps.near subset_rfl (L / 3) R.collarWindowConstant
      (div_pos R.safeIntervalLength_positive (by norm_num)) R.collarWindowConstant_positive.le
  obtain ⟨H, far, columns⟩ := middle.goodColumn_in_readyInterval R.safeIntervalLength_positive.le
    A jets taylor carried.tunedRules box R.ordinary.larger_compact_closure fit control.constant
  refine ⟨H, far, fun i a start ready => ?_⟩
  exact columns i (A.test i).ordinary.real_reference a start fun u hu =>
    ⟨ready u hu, V.realCurveAt A carried control subset_closure taylor i u
      ((A.test i).geometry_backstep.symm.trans_lt (start.trans_le hu.1))⟩

#print axioms ServedChart.realCurveAt
#print axioms ServedChart.sweptColumns

end Hilbert16.CleanRoom
