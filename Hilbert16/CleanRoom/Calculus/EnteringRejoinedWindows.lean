import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CurveLogJets
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringSweepWindows
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # The real sweeps of the rejoined frame trials

The ordinary strips and their original chart backgrounds give a real
curve throughout the rejoined ranges. Detuning at its matched real
column therefore pays the good sets on all its entering windows.
Source: `02-flags.tex:842–917`; `03-separation.tex:149–172`;
`04-calculus.tex:101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ContDiff

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b₁ R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {near : Set (ComplexSpace n)} {order : ℕ} {X : FrameTrials C near order A}

/-- A rejoined trial's real curve has one bound for all its finite jets,
throughout the range on which the old chart served its ordinary strip. -/
theorem RejoinedTrialData.real_curves {old : ControlledPacketTests F b W ι} (D : RejoinedTrialData old)
    (O : StripTests n b ι) {box : Set (ComplexSpace n)}
    (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (ordinary : ∀ i, (old.test i).ordinary = O.test W.jetOrder i)
    (references : FrameReferences C old) (d : ℕ) :
    ∃ M : ℝ, ∀ i (t : ℝ), (D.geometry i).commonStart < t →
      RealCurveAt C (D.family.test i).path (O.reference i) box d M t := by
  let M := ∑ e ∈ Finset.range (d + 1), |O.jetBound e|
  have M0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M, fun i t past => ?_⟩
  have cut : (old.test i).workingAnchor - W.backstep < t :=
    (sub_le_sub_right (D.later i) W.backstep).trans_lt ((D.start i).symm.trans_lt past)
  have read := references i t cut
  have input : packetRealSourcePath (old.test i) t =
      freePathInput (D.family.test i).path (O.reference i) t := by
    change Fin.append ((old.test i).ordinary.real_reference t)
      (fun j => (Complex.exp ((old.test i).path.freeLog t j)).re) =
        Fin.append (O.reference i t) (fun j => (Complex.exp ((old.test i).path.freeLog t j)).re)
    rw [ordinary, O.test_reference]
  have inBox := range i (O.onStrip t)
  rw [O.real_value i t] at inBox
  refine ⟨O.reference_contDiffAt i d t, inBox, ?_, input ▸ read.1, ?_⟩
  · intro a _ ha
    apply (pi_norm_le_iff_of_nonneg M0).mpr
    intro j
    rw [iteratedDeriv_coordinate (O.reference_contDiffAt i a t), Real.norm_eq_abs]
    have bound := O.jet_bound i j a t
    rw [Hilbert16.ImplicitRoots.realJet_ofReal, Complex.norm_real, Real.norm_eq_abs] at bound
    exact bound.trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun e _ => abs_nonneg (O.jetBound e)) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ha))))
  · change (old.test i).path.referenceBackground t = _
    rw [← input]
    exact read.2

/-- After a single numerical gate the old list's good windows hold on
the rejoined trials whenever their common real column is detuned. -/
theorem RejoinedTrialData.goodWindows {old : ControlledPacketTests F b W ι} (D : RejoinedTrialData old)
    (O : StripTests n b ι) {box : Set (ComplexSpace n)}
    (compact : IsCompact box) (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (ordinary : ∀ i, (old.test i).ordinary = O.test W.jetOrder i) (references : FrameReferences C old)
    (sweeps : GoodSweeps C) {δ : ℝ} (δ0 : 0 < δ)
    (jet : sweeps.sweeps.order ≤ W.jetOrder) (taylor : sweeps.sweeps.order ≤ W.taylorOrder)
    (tuned : ∀ i, TunedFreeRules (D.family.test i).path) (fit : box ⊆ sweeps.sweeps.near) :
    ∃ gate : RateThreshold m, CommonFar D.family gate ∧ ∀ i (u : ℝ),
      (D.geometry i).commonStart < u - 2 * W.safeIntervalLength →
      (∀ t ∈ Icc (u - 2 * W.safeIntervalLength) (u + 2 * W.safeIntervalLength), gate.Ready (D.family.test i).path t) →
      (∀ t ∈ Icc (u - W.safeIntervalLength) (u + W.safeIntervalLength), (D.geometry i).error.value t ≤ 1) →
      packetRealSourcePath (D.family.test i) u ∈ sweeps.sets δ none →
      GoodWindows (D.family.test i) W.collarWindowConstant (Icc (u - W.safeIntervalLength) (u + W.safeIntervalLength))
        (packetRealSourcePath (D.family.test i)) (sweeps.sets (δ / 2)) u := by
  obtain ⟨M, curves⟩ := D.real_curves O range ordinary references sweeps.sweeps.order
  obtain ⟨gate, common, prepare⟩ := GoodSweeps.goodWindows_of_column sweeps δ0 W.safeIntervalLength_positive
    W.collarWindowConstant_positive.le D.family jet taylor tuned box compact fit M
  refine ⟨gate, common, fun i u start ready err detuned => ?_⟩
  have input : packetRealSourcePath (D.family.test i) = freePathInput (D.family.test i).path (O.reference i) := by
    funext t
    change Fin.append ((old.test i).ordinary.real_reference t) _ = Fin.append (O.reference i t) _
    rw [ordinary, O.test_reference]
  rw [input] at detuned ⊢
  exact prepare i (O.reference i) u start (fun t ht => ⟨ready t ht, curves i t (start.trans_le ht.1)⟩) err detuned

#print axioms RejoinedTrialData.real_curves
#print axioms RejoinedTrialData.goodWindows

end Hilbert16.CleanRoom
