import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CurveLogJets
import Hilbert16.CleanRoom.Calculus.EarlierEnteringSweepWindows
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedWindows
import Hilbert16.CleanRoom.Calculus.EnteringSweepWindows
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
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

/-- After a single numerical gate the old list's good windows hold on
the rejoined trials whenever their common real column is detuned.
The earlier trial pays the order of the real sweep. -/
theorem RejoinedTrialData.goodWindows_withEarlier {old : ControlledPacketTests F b W ι} (D : RejoinedTrialData old)
    (O : StripTests n b ι) {box : Set (ComplexSpace n)}
    (compact : IsCompact box) (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (ordinary : ∀ i, (old.test i).ordinary = O.test W.jetOrder i) (references : FrameReferences C old)
    (sweeps : GoodSweeps C) {δ : ℝ} (δ0 : 0 < δ)
    {n₀ : ℕ} {b₀ : Space n₀} {Q : PacketRequest m n₀ k b₀} {κ : Type}
    (B : ControlledPacketTests F b₀ Q κ) (select : ι → κ)
    (paths : ∀ i, (B.test (select i)).path = (old.test i).path)
    (starts : ∀ i, (B.test (select i)).geometry.commonStart ≤ (old.test i).geometry.commonStart)
    (jet : sweeps.sweeps.order ≤ Q.jetOrder) (taylor : sweeps.sweeps.order ≤ Q.taylorOrder)
    (tuned : ∀ i, TunedFreeRules (B.test i).path) (fit : box ⊆ sweeps.sweeps.near) :
    ∃ gate : RateThreshold m, CommonFar D.family gate ∧ ∀ i (u : ℝ),
      (D.geometry i).commonStart < u - 2 * W.safeIntervalLength →
      (∀ t ∈ Icc (u - 2 * W.safeIntervalLength) (u + 2 * W.safeIntervalLength), gate.Ready (D.family.test i).path t) →
      (∀ t ∈ Icc (u - W.safeIntervalLength) (u + W.safeIntervalLength), (D.geometry i).error.value t ≤ 1) →
      packetRealSourcePath (D.family.test i) u ∈ sweeps.sets δ none →
      GoodWindows (D.family.test i) W.collarWindowConstant (Icc (u - W.safeIntervalLength) (u + W.safeIntervalLength))
        (packetRealSourcePath (D.family.test i)) (sweeps.sets (δ / 2)) u := by
  obtain ⟨M, curves⟩ := D.real_curves O range ordinary references sweeps.sweeps.order
  have early (i : ι) : (B.test (select i)).geometry.commonStart ≤ (D.family.test i).geometry.commonStart := by
    change (B.test (select i)).geometry.commonStart ≤ (D.geometry i).commonStart
    have h := starts i
    rw [D.start i]
    rw [(old.test i).geometry_backstep] at h
    exact h.trans (sub_le_sub_right (D.later i) W.backstep)
  obtain ⟨gate, common, prepare⟩ := GoodSweeps.goodWindows_of_column_withEarlier sweeps δ0 W.safeIntervalLength_positive
    W.collarWindowConstant_positive.le D.family B select paths early jet taylor tuned box compact fit M
  refine ⟨gate, common, fun i u start ready err detuned => ?_⟩
  have input : packetRealSourcePath (D.family.test i) = freePathInput (D.family.test i).path (O.reference i) := by
    funext t
    change Fin.append ((old.test i).ordinary.real_reference t) _ = Fin.append (O.reference i t) _
    rw [ordinary, O.test_reference]
  rw [input] at detuned ⊢
  exact prepare i (O.reference i) u start (fun t ht => ⟨ready t ht, curves i t (start.trans_le ht.1)⟩) err detuned


#print axioms RejoinedTrialData.goodWindows_withEarlier

end Hilbert16.CleanRoom
