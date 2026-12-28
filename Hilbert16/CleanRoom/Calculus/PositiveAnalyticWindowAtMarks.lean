import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSplitWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticTrialSeams
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticTrialWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The analytic window on the original list determinations

The operand estimates from the trial family are read at the marks of its free paths.
The list law identifies the zero-prefix germs at those marks with the original evaluations.
Source: `04-calculus.tex:95–109,197–205,569–605,623–640,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R : PacketRequest m n k b} {ι : Type}

/-- The window after joining the numerical thresholds of the trial estimates and the list's germ identities. -/
theorem zeroPrefixWindow_of_markReads (H : RegularOperation A B) (V : ServedChart C)
    (fam : ControlledPacketTests F b O ι) (angular : fam.InAngularRooms) (carried : V.carrier.Carries fam)
    (E₀ : ∀ i, PacketEvaluation C (fam.test i)) (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i))
    (aligned : ∀ i e, (Em i e).lift = (E₀ i).lift)
    (reads : ∀ e, ReadsAtMarks V.carrier V.mark (A.core e))
    (ordinary : O.ordinary.larger ⊆ closedBall (fun j => (b j : ℂ)) (admissionRadius H))
    (r : ℕ) (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r → w ∈ R.derivatives)
    (far : RateThreshold m) (common : CommonFar fam far) {M : ℝ}
    (read : ∀ i (e : Fin s) sign (j : Fin m) z, (fam.test i).InWindow far z.re →
      0 < signedHeight sign z → z ∈ ((fam.test i).geometry.room sign j).belowSide →
      WindowBandRead H (fam.test i) R e M (V.mark (fam.test i).path.freeLog) sign j z) :
    ∃ (Hc : RateThreshold m) (W : ZeroPrefixWindow H fam Em Hc r),
      (∀ d ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, d.1 = t.1) ∧
      W.center = ordinaryLimitTuple B (fun j => (b j : ℂ)) ∧ W.radius = admissionBall H := by
  classical
  choose H₀ common₀ germ using fun e =>
    reads e fam angular carried (fun i => (E₀ i).flagAtoms.toPacketFlagEvaluation)
  let thresholds := (List.finRange s).map H₀
  let together := listThreshold thresholds
  let Hc : RateThreshold m := ⟨together.comparisons ++ far.comparisons⟩
  have both (i : ι) (u : ℝ) (win : (fam.test i).InWindow Hc u) :=
    (RateThreshold.ready_append together far).mp win.2
  have germs (i : ι) (e : Fin s) (sign : Bool) (j : Fin m) (z : ℂ)
      (win : (fam.test i).InWindow Hc z.re) (room : z ∈ ((fam.test i).geometry.room sign j).domain) :
      SameGermAt ((A.core e).raw sign ⟨j.castSucc, 0⟩) ((Em i e).lift sign j)
        (V.mark (fam.test i).path.freeLog sign j) ((fam.test i).input z) := by
    have present : H₀ e ∈ thresholds := List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩
    have specific := germ e i sign j z room (ready_of_listThreshold present (both i z.re win).1)
    rw [aligned i e]
    exact specific.raw ⟨j.castSucc, 0⟩ rfl
  have root (i : ι) (sign : Bool) (j : Fin m) (first : j.val = 0) :
      V.mark (fam.test i).path.freeLog (!sign) j = V.mark (fam.test i).path.freeLog sign j := by
    have j₀ : j = V.chart.firstBand := Fin.ext (first.trans V.chart.firstBand_zero.symm)
    let t := (fam.test i).workingAnchor - O.backstep + 1
    have here := (carried.references i t (lt_add_one _)).1
    rw [j₀]
    exact (V.first_mark _ (!sign) _ here).trans (V.first_mark _ sign _ here).symm
  obtain ⟨W, center, radius⟩ := zeroPrefixWindow_of_trialReads H fam Em Hc r (M := M)
    (fun i => V.mark (fam.test i).path.freeLog) words
    (fun i sign j z _ room => mem_closedBall.mp (ordinary ((fam.test i).room_ordinary_range room).2))
    germs root (fun i e sign j z win => read i e sign j z ⟨win.1, (both i z.re win).2⟩)
  refine ⟨Hc, W, ?_, center, radius⟩
  intro d hd
  apply RateGapExpression.mem_threshold fam
  rcases List.mem_append.mp hd with earlier | later
  · obtain ⟨H', used, present⟩ := exists_of_mem_listThreshold earlier
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp used
    exact common₀ e d present
  · exact common d later

/-- Reads of each usable upward band, identified at the list marks, give the whole analytic window. -/
theorem zeroPrefixWindow_of_plainMarkReads (H : RegularOperation A B) (V : ServedChart C)
    (fam : ControlledPacketTests F b O ι) (angular : fam.InAngularRooms) (carried : V.carrier.Carries fam)
    (E₀ : ∀ i, PacketEvaluation C (fam.test i)) (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i))
    (aligned : ∀ i e, (Em i e).lift = (E₀ i).lift)
    (reads : ∀ e, ReadsAtMarks V.carrier V.mark (A.core e))
    (ordinary : O.ordinary.larger ⊆ closedBall (fun j => (b j : ℂ)) (admissionRadius H))
    (r : ℕ) (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r → w ∈ R.derivatives)
    (far : RateThreshold m) (common : CommonFar fam far) {M : ℝ}
    (read : ∀ i (e : Fin s) sign (j : Fin m) z, (fam.test i).InWindow far z.re →
      0 < signedHeight sign z → z ∈ usablePacketBand (fam.test i) sign j →
      ∃ rep : RepresentativeAt ((A.core e).raw sign ⟨j.castSucc, 0⟩)
          (V.mark (fam.test i).path.freeLog sign j) ((fam.test i).input z),
        BandRead (A.core e) R M 0 (min (admissionBall H / 8) 1 / 2)
          (fun q => (fam.test i).path.referenceLog (F.freeNode q) z.re) rep) :
    ∃ (Hc : RateThreshold m) (W : ZeroPrefixWindow H fam Em Hc r),
      (∀ d ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, d.1 = t.1) ∧
      W.center = ordinaryLimitTuple B (fun j => (b j : ℂ)) ∧ W.radius = admissionBall H :=
  zeroPrefixWindow_of_markReads H V fam angular carried E₀ Em aligned reads ordinary r words far common
    (M := M) fun i e sign j z win upward below =>
      windowBandRead_of_plainReads H e (fam.test i) below (fun l inside => read i e sign l z win upward inside)

#print axioms zeroPrefixWindow_of_markReads
#print axioms zeroPrefixWindow_of_plainMarkReads

end Hilbert16.CleanRoom.PositiveAnalytic
