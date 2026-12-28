import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.Tools.JointLawGrowth
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.FrameMaps.Pending.DisplayedMapScaleAssembly
import Hilbert16.FrameMaps.Pending.MapJoint
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Appending the displayed monomial to a joint frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.FrameMaps

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R O : PacketRequest m n k b} {ι : Type}

/-- The current monomial has the frame of the member that defines its scales. -/
def monomialAtom (X : FrameAtom C) (γ : Space m) : FrameAtom C where
  core := Calculation.currentCore X.core γ
  backgroundAtlas_frame := X.backgroundAtlas_frame
  background_frame := X.background_frame
  logarithm_frame := X.logarithm_frame
  realLift_frame := X.realLift_frame
  freeDomain_frame := X.freeDomain_frame

/-- The displayed evaluation map with its actual coefficient representatives. -/
def monomialMap (X : FrameAtom C) (γ : Space m) :
    PreparedPacketEvaluationMap X.core (monomialAtom X γ).core :=
  displayedPreparedEvaluationMap F X.core γ
    (fun sign _ i => Calculation.scaleGerm X.core sign i.val)
    (fun sign _ i => Calculation.scaleRepresentative X.core sign i.val)

/-- At the prepared request the same old frame pays all pairs with the appended monomial. -/
theorem monomial_append_frame {Y : Fin s → FrameAtom C} (source : Fin s) (γ : Space m)
    (G : PacketRequest m n k b → ℝ)
    (shape : ∀ L L', L.SameGrowthShape L' → G L = G L')
    (prepared : ((monomialMap (Y source) γ).prepare ((monomialMap (Y source) γ).raised G R)).Refines O)
    (hR : R.Refines O) (T : ControlledPacketTests F b O ι)
    (seed : ∀ e i, PacketEvaluation (Y e).core
      ((T.weaken (PacketRequest.frameOverlay_refines_right prepared) rfl).test i))
    (B : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right prepared) rfl)
      s Y seed (fun _ _ _ _ => True))
    (fixedGrowth : B.growthBound source = G) :
    let T' := T.weaken (PacketRequest.frameOverlay_refines_right hR) rfl
    let Z := Fin.snoc Y (monomialAtom (Y source) γ)
    let M := monomialMap (Y source) γ
    ∀ (seed' : ∀ e i, PacketEvaluation (Z e).core (T'.test i)),
      (∀ e i sign j, (seed' e.castSucc i).lift sign j = (seed e i).lift sign j) →
      (∀ i sign j, (seed' (Fin.last s) i).lift sign j = (seed source i).lift sign j) →
      ∃ B' : FrameEstimates T' (s + 1) Z seed' (fun _ _ _ _ => True),
        (∀ e : Fin s, B'.growthBound e.castSucc = B.growthBound e) ∧
        B'.growthBound (Fin.last s) = fun L => M.growthTransport L (G (M.prepare L)) := by
  intro T' Z M seed' oldLifts newLifts
  have transport : PreparedScaleLossTransport M :=
    displayedMap_scaleTransport (Y source).core γ
      (fun sign _ i => Calculation.scaleGerm (Y source).core sign i.val)
      (fun sign _ i => Calculation.scaleRepresentative (Y source).core sign i.val)
  let pick : Fin (s + 1) → Option (Fin s) := Fin.lastCases none some
  have old (e : Fin (s + 1)) (j : Fin s) (h : pick e = some j) : Z e = Y j := by
    induction e using Fin.lastCases with
    | last => simp [pick] at h
    | cast i =>
      have eq : i = j := by simpa [pick] using h
      simpa [Z, Fin.snoc_castSucc] using congrArg Y eq
  have new (e : Fin (s + 1)) (h : pick e = none) : Z e = monomialAtom (Y source) γ := by
    induction e using Fin.lastCases with
    | last => simp [Z, Fin.snoc_last]
    | cast i => simp [pick] at h
  have lifts (e : Fin (s + 1)) (i : ι) (sign : Bool) (j : Fin m) :
      (seed' e i).lift sign j = (seed (Option.elim (pick e) source id) i).lift sign j := by
    induction e using Fin.lastCases with
    | last =>
      have eq : pick (Fin.last s) = none := by simp [pick]
      rw [eq]
      exact newLifts i sign j
    | cast e =>
      have eq : pick e.castSucc = some e := by simp [pick]
      rw [eq]
      exact oldLifts e i sign j
  obtain ⟨B', oldGrowth, newGrowth, _⟩ :=
    frameMapJoint_exists (monomialAtom (Y source) γ) M transport M.growthControlInvariant G shape
      R O prepared hR T Y seed B source rfl fixedGrowth Z pick seed' old new lifts
  exact ⟨B', fun e => oldGrowth e.castSucc e (by simp [pick]), newGrowth (Fin.last s) (by simp [pick])⟩

#print axioms frameMapJoint_exists
#print axioms displayedMap_scaleTransport
#print axioms monomial_append_frame

end Hilbert16.CleanRoom.JointGrowth
