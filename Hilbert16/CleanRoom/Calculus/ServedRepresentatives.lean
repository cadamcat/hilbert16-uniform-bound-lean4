import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Representatives of a served chart at the inputs of trials

A chart which serves its frame has, at the input of every far trial, representatives of its backgrounds and of its
logarithms at the mark of the trial: those of the evaluation along the served test, whose input at the trial point is
the input of the trial. Their values are the backgrounds and the logarithms of the served test at the point.
Source: `02-flags.tex:305–364,659–697`; `04-calculus.tex:95–122,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- At the input of every trial served with a lead fixed with the request a served chart has representatives of its backgrounds and logarithms at the mark
of the trial, with the values of a served test at the trial point.
Source: `02-flags.tex:305–364,659–697`; `04-calculus.tex:95–122,795–855`. -/
theorem ServesFrame.representsAt {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} (serve : ServesFrame C mark order power) (T : ℕ) (W : PacketRequest m n k b)
    (jet : W.jetOrder ≤ T) (taylor : W.taylorOrder ≤ T) (below : ∀ j, W.maximumJoinEpsilon j ≤ serve.ceiling T j) :
    ∃ (near : Set (ComplexSpace n)) (side lead : ℝ) (jets : ℕ), IsOpen near ∧ complexify b ∈ near ∧ 0 ≤ lead ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger →
        ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i, X.ServedWith far lead i →
          ∃ T : PacketTest F n b W, T.path.freeLog = (A.test i).path.freeLog ∧ T.input (X.point i) = X.input i ∧
            X.point i ∈ usablePacketBand T (X.sign i) (X.band i) ∧
            ∀ l, (∃ r : RepresentativeAt (C.logarithm (X.sign i) (X.band i) l)
                (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
                r.value = (T.geometry.determination (X.sign i) (X.band i)).logarithm l (X.point i)) ∧
              ∃ r : RepresentativeAt (C.background (X.sign i) (X.band i) l)
                (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
                r.value = (T.geometry.determination (X.sign i) (X.band i)).background (X.point i) l := by
  obtain ⟨near, side, lead, jets, opened, inside, lead0, families⟩ := (serve.at T W jet taylor below).own
  refine ⟨near, side, lead, jets, opened, inside, lead0, fun {n₁ b₁ R₁ ι} A weight joins jet' taylor' back angular tuned inner less powers near' X held fit => ?_⟩
  obtain ⟨first, commonFirst, admits⟩ := families A weight joins jet' taylor' back angular tuned inner less powers X held fit
  refine ⟨first, commonFirst, fun i ready => ?_⟩
  let κ := {i // X.ServedWith first lead i}
  obtain ⟨S⟩ := admits κ Subtype.val fun a => a.property
  let a : κ := ⟨i, ready⟩
  let T := S.actual.test a
  have inside : X.point i ∈ (T.geometry.room (X.sign i) (X.band i)).domain := (S.usable a).1
  have place : T.input (X.point i) = X.input i := S.input_point a
  have lifts : (S.seed a).lift = mark (A.test i).path.freeLog := S.lifts a
  refine ⟨T, S.free_log a, place, S.usable a, fun l => ⟨?_, ?_⟩⟩
  · obtain ⟨V, r, openV, hz, tag, read⟩ :=
      ((S.seed a).logarithm (X.sign i) (X.band i) l).locally_represented (X.point i) inside
    obtain ⟨dom, jets⟩ := read (X.point i) ⟨hz, inside⟩
    refine ⟨⟨r, place ▸ dom, tag.trans (((S.seed a).logarithm_lift (X.sign i) (X.band i) l).trans
      (congrFun (congrFun lifts (X.sign i)) (X.band i)))⟩, ?_⟩
    have h := (jets []).symm.trans ((S.seed a).logarithm_identity (X.sign i) (X.band i) l (X.point i) inside)
    change (C.logarithm (X.sign i) (X.band i) l).value r (T.input (X.point i)) = _ at h
    rw [place] at h
    exact h
  · obtain ⟨V, r, openV, hz, tag, read⟩ :=
      ((S.seed a).background (X.sign i) (X.band i) l).locally_represented (X.point i) inside
    obtain ⟨dom, jets⟩ := read (X.point i) ⟨hz, inside⟩
    refine ⟨⟨r, place ▸ dom, tag.trans (((S.seed a).background_lift (X.sign i) (X.band i) l).trans
      (congrFun (congrFun lifts (X.sign i)) (X.band i)))⟩, ?_⟩
    have h := (jets []).symm.trans ((S.seed a).background_identity (X.sign i) (X.band i) l (X.point i) inside)
    change (C.background (X.sign i) (X.band i) l).value r (T.input (X.point i)) = _ at h
    rw [place] at h
    exact h

#print axioms ServesFrame.representsAt

end Hilbert16.CleanRoom
