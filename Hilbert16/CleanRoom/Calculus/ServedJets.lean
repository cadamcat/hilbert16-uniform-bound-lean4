import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TerminalOpenDomain
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ServedRepresentatives
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
import Hilbert16.RequestRooms.AngularRooms
/-! # The served determinations near the points of trials

A chart which serves its frame gives, at a far trial, a served test through the input of the trial whose ordinary test
is the strip test of the trial. Near the trial point its band backgrounds are those of one representative of the chart
at the mark of the trial, evaluated along the input of the served test. Their vertical jets at the trial point follow
the Taylor polynomial of the real reference backgrounds, which are those of the chart on the real input of the served
test; one constant serves all trials.
Source: `02-flags.tex:305–364,659–697`; `04-calculus.tex:95–122,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- At a given side weight and lead of the service. In one neighbourhood: At every trial served with a lead fixed with the request a served chart has a served test through the input of the trial with the strip test of the
trial; near the trial point its band backgrounds are one representative of the chart along the input, and their
vertical jets follow the Taylor polynomial of the real reference with one constant for all trials.
Source: `02-flags.tex:305–364,659–697`; `04-calculus.tex:95–122,795–855`. -/
theorem JointGrowth.ServesRequestAt.controlsAt {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {W : PacketRequest m n k b} {jets : ℕ}
    {side lead : ℝ} (lead0 : 0 ≤ lead)
    (families : JointGrowth.ServesRequestAt C mark order power near jets W side lead) :
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger →
        ∃ (far : RateThreshold m) (bound : ℝ), CommonFar A far ∧ ∀ i, X.ServedWith far lead i →
          ∃ T : PacketTest F n b W, T.path.freeLog = (A.test i).path.freeLog ∧ T.input (X.point i) = X.input i ∧
            T.ordinary = X.tests.test W.jetOrder i ∧ X.point i ∈ usablePacketBand T (X.sign i) (X.band i) ∧
            (∀ t : ℝ, T.workingAnchor - W.backstep < t → packetRealSourcePath T t ∈ C.realDomain ∧
              T.path.referenceBackground t = C.realBackgroundFunction (packetRealSourcePath T t)) ∧
            (∀ l, (∃ (V : Set ℂ) (r : (C.background (X.sign i) (X.band i) l).Representative), IsOpen V ∧
                X.point i ∈ V ∧
                (C.background (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) ∧
                ∀ w ∈ V ∩ (T.geometry.room (X.sign i) (X.band i)).domain,
                  T.input w ∈ (C.background (X.sign i) (X.band i) l).domain r ∧
                  (C.background (X.sign i) (X.band i) l).value r (T.input w) =
                    (T.geometry.determination (X.sign i) (X.band i)).background w l) ∧
              ∀ a ≤ W.taylorOrder,
                ‖realJet a (fun w : ℝ => (T.geometry.determination (X.sign i) (X.band i)).background
                    (((X.point i).re : ℂ) + Complex.I * w) l) (X.point i).im -
                  realJet a (realTaylor W.taylorOrder (fun t => (T.path.referenceBackground t l : ℂ)) (X.point i).re)
                    (X.point i).im‖ ≤ bound * |(X.point i).im| ^ (W.taylorOrder + 1 - a)) ∧
            ∀ l, ∃ (V : Set ℂ) (r : (C.logarithm (X.sign i) (X.band i) l).Representative), IsOpen V ∧
              X.point i ∈ V ∧
              (C.logarithm (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) ∧
              ∀ w ∈ V ∩ (T.geometry.room (X.sign i) (X.band i)).domain,
                T.input w ∈ (C.logarithm (X.sign i) (X.band i) l).domain r ∧
                (C.logarithm (X.sign i) (X.band i) l).value r (T.input w) =
                  (T.geometry.determination (X.sign i) (X.band i)).logarithm l w := by
  intro n₁ b₁ R₁ ι A weight joins jet taylor back angular tuned inner less powers near' X held fit
  obtain ⟨first, commonFirst, admits⟩ := families A weight joins jet taylor back angular tuned inner less powers X held fit
  let κ := {i // X.ServedWith first lead i}
  obtain ⟨S⟩ := admits κ Subtype.val fun a => a.property
  refine ⟨first, S.actual.commonBound, commonFirst, fun i ready => ?_⟩
  let a : κ := ⟨i, ready⟩
  let T := S.actual.test a
  have inside : X.point i ∈ (T.geometry.room (X.sign i) (X.band i)).domain := (S.usable a).1
  have place : T.input (X.point i) = X.input i := S.input_point a
  have lifts : (S.seed a).lift = mark (A.test i).path.freeLog := S.lifts a
  refine ⟨T, S.free_log a, place, S.ordinary a, S.usable a, fun t ht => S.references a t ht, fun l => ⟨?_, ?_⟩,
    fun l => ?_⟩
  rotate_left 2
  · obtain ⟨V, r, openV, hz, tag, read⟩ :=
      ((S.seed a).logarithm (X.sign i) (X.band i) l).locally_represented (X.point i) inside
    refine ⟨V, r, openV, hz, tag.trans (((S.seed a).logarithm_lift (X.sign i) (X.band i) l).trans
      (congrFun (congrFun lifts (X.sign i)) (X.band i))), fun w hw => ?_⟩
    obtain ⟨dom, jets⟩ := read w hw
    refine ⟨dom, ?_⟩
    have h := (jets []).symm.trans ((S.seed a).logarithm_identity (X.sign i) (X.band i) l w hw.2)
    change (C.logarithm (X.sign i) (X.band i) l).value r (T.input w) = _ at h
    exact h
  · obtain ⟨V, r, openV, hz, tag, read⟩ :=
      ((S.seed a).background (X.sign i) (X.band i) l).locally_represented (X.point i) inside
    refine ⟨V, r, openV, hz, tag.trans (((S.seed a).background_lift (X.sign i) (X.band i) l).trans
      (congrFun (congrFun lifts (X.sign i)) (X.band i))), fun w hw => ?_⟩
    obtain ⟨dom, jets⟩ := read w hw
    refine ⟨dom, ?_⟩
    have h := (jets []).symm.trans ((S.seed a).background_identity (X.sign i) (X.band i) l w hw.2)
    change (C.background (X.sign i) (X.band i) l).value r (T.input w) = _ at h
    exact h
  · intro p hp
    let B := S.actual.backgroundControl a (X.sign i) (X.band i) l
    have assemble : ((X.point i).re : ℂ) + Complex.I * (X.point i).im = X.point i := by
      rw [mul_comm Complex.I, Complex.re_add_im]
    have inB : ((X.point i).re : ℂ) + Complex.I * (X.point i).im ∈ B.domain := by
      rw [assemble]
      exact S.actual.background_domain a (X.sign i) (X.band i) l ⟨inside, T.cut_le_re_of_mem_room inside⟩
    have cmp := B.comparison p hp (X.point i).re (X.point i).im inB
    have ref : B.reference = fun t => (T.path.referenceBackground t l : ℂ) :=
      funext (S.actual.background_reference a (X.sign i) (X.band i) l)
    have line : Continuous fun w : ℝ => ((X.point i).re : ℂ) + Complex.I * w :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    have mem : ∀ᶠ w : ℝ in 𝓝 (X.point i).im,
        ((X.point i).re : ℂ) + Complex.I * (w : ℂ) ∈ (T.geometry.room (X.sign i) (X.band i)).domain := by
      refine line.continuousAt.preimage_mem_nhds ?_
      rw [assemble]
      exact (T.geometry.room (X.sign i) (X.band i)).isOpen_domain.mem_nhds inside
    have agree : (fun w : ℝ => B.value (((X.point i).re : ℂ) + Complex.I * w)) =ᶠ[𝓝 (X.point i).im]
        fun w : ℝ => (T.geometry.determination (X.sign i) (X.band i)).background
          (((X.point i).re : ℂ) + Complex.I * w) l :=
      mem.mono fun w hw => S.actual.background_value a (X.sign i) (X.band i) l hw
    rw [realJet_congr_nhds agree p, ref] at cmp
    exact cmp.trans (mul_le_mul_of_nonneg_right (S.actual.background_bound a (X.sign i) (X.band i) l)
      (by positivity))

/-- In one neighbourhood: At every trial served with a lead fixed with the request a served chart has a served test through the input of the trial with the strip test of the
trial; near the trial point its band backgrounds are one representative of the chart along the input, and their
vertical jets follow the Taylor polynomial of the real reference with one constant for all trials.
Source: `02-flags.tex:305–364,659–697`; `04-calculus.tex:95–122,795–855`. -/
theorem JointGrowth.ServesRequestIn.controlsAt {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {W : PacketRequest m n k b} {jets : ℕ}
    (serve : JointGrowth.ServesRequestWith C mark order power near jets W) :
    ∃ side lead : ℝ, 0 ≤ lead ∧ ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger →
        ∃ (far : RateThreshold m) (bound : ℝ), CommonFar A far ∧ ∀ i, X.ServedWith far lead i →
          ∃ T : PacketTest F n b W, T.path.freeLog = (A.test i).path.freeLog ∧ T.input (X.point i) = X.input i ∧
            T.ordinary = X.tests.test W.jetOrder i ∧ X.point i ∈ usablePacketBand T (X.sign i) (X.band i) ∧
            (∀ t : ℝ, T.workingAnchor - W.backstep < t → packetRealSourcePath T t ∈ C.realDomain ∧
              T.path.referenceBackground t = C.realBackgroundFunction (packetRealSourcePath T t)) ∧
            (∀ l, (∃ (V : Set ℂ) (r : (C.background (X.sign i) (X.band i) l).Representative), IsOpen V ∧
                X.point i ∈ V ∧
                (C.background (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) ∧
                ∀ w ∈ V ∩ (T.geometry.room (X.sign i) (X.band i)).domain,
                  T.input w ∈ (C.background (X.sign i) (X.band i) l).domain r ∧
                  (C.background (X.sign i) (X.band i) l).value r (T.input w) =
                    (T.geometry.determination (X.sign i) (X.band i)).background w l) ∧
              ∀ a ≤ W.taylorOrder,
                ‖realJet a (fun w : ℝ => (T.geometry.determination (X.sign i) (X.band i)).background
                    (((X.point i).re : ℂ) + Complex.I * w) l) (X.point i).im -
                  realJet a (realTaylor W.taylorOrder (fun t => (T.path.referenceBackground t l : ℂ)) (X.point i).re)
                    (X.point i).im‖ ≤ bound * |(X.point i).im| ^ (W.taylorOrder + 1 - a)) ∧
            ∀ l, ∃ (V : Set ℂ) (r : (C.logarithm (X.sign i) (X.band i) l).Representative), IsOpen V ∧
              X.point i ∈ V ∧
              (C.logarithm (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) ∧
              ∀ w ∈ V ∩ (T.geometry.room (X.sign i) (X.band i)).domain,
                T.input w ∈ (C.logarithm (X.sign i) (X.band i) l).domain r ∧
                (C.logarithm (X.sign i) (X.band i) l).value r (T.input w) =
                  (T.geometry.determination (X.sign i) (X.band i)).logarithm l w := by
  obtain ⟨side, lead, lead0, families⟩ := serve
  exact ⟨side, lead, lead0, JointGrowth.ServesRequestAt.controlsAt lead0 families⟩

/-- At every trial served with a lead fixed with the request a served chart has a served test through the input of the trial with the strip test of the
trial; near the trial point its band backgrounds are one representative of the chart along the input, and their
vertical jets follow the Taylor polynomial of the real reference with one constant for all trials.
Source: `02-flags.tex:305–364,659–697`; `04-calculus.tex:95–122,795–855`. -/
theorem ServesFrame.controlsAt {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} (serve : ServesFrame C mark order power) (T : ℕ) (W : PacketRequest m n k b)
    (jetW : W.jetOrder ≤ T) (taylorW : W.taylorOrder ≤ T) (below : ∀ j, W.maximumJoinEpsilon j ≤ serve.ceiling T j) :
    ∃ (near : Set (ComplexSpace n)) (side lead : ℝ) (jets : ℕ), IsOpen near ∧ complexify b ∈ near ∧ 0 ≤ lead ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger →
        ∃ (far : RateThreshold m) (bound : ℝ), CommonFar A far ∧ ∀ i, X.ServedWith far lead i →
          ∃ T : PacketTest F n b W, T.path.freeLog = (A.test i).path.freeLog ∧ T.input (X.point i) = X.input i ∧
            T.ordinary = X.tests.test W.jetOrder i ∧ X.point i ∈ usablePacketBand T (X.sign i) (X.band i) ∧
            (∀ t : ℝ, T.workingAnchor - W.backstep < t → packetRealSourcePath T t ∈ C.realDomain ∧
              T.path.referenceBackground t = C.realBackgroundFunction (packetRealSourcePath T t)) ∧
            (∀ l, (∃ (V : Set ℂ) (r : (C.background (X.sign i) (X.band i) l).Representative), IsOpen V ∧
                X.point i ∈ V ∧
                (C.background (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) ∧
                ∀ w ∈ V ∩ (T.geometry.room (X.sign i) (X.band i)).domain,
                  T.input w ∈ (C.background (X.sign i) (X.band i) l).domain r ∧
                  (C.background (X.sign i) (X.band i) l).value r (T.input w) =
                    (T.geometry.determination (X.sign i) (X.band i)).background w l) ∧
              ∀ a ≤ W.taylorOrder,
                ‖realJet a (fun w : ℝ => (T.geometry.determination (X.sign i) (X.band i)).background
                    (((X.point i).re : ℂ) + Complex.I * w) l) (X.point i).im -
                  realJet a (realTaylor W.taylorOrder (fun t => (T.path.referenceBackground t l : ℂ)) (X.point i).re)
                    (X.point i).im‖ ≤ bound * |(X.point i).im| ^ (W.taylorOrder + 1 - a)) ∧
            ∀ l, ∃ (V : Set ℂ) (r : (C.logarithm (X.sign i) (X.band i) l).Representative), IsOpen V ∧
              X.point i ∈ V ∧
              (C.logarithm (X.sign i) (X.band i) l).tag r = mark (A.test i).path.freeLog (X.sign i) (X.band i) ∧
              ∀ w ∈ V ∩ (T.geometry.room (X.sign i) (X.band i)).domain,
                T.input w ∈ (C.logarithm (X.sign i) (X.band i) l).domain r ∧
                (C.logarithm (X.sign i) (X.band i) l).value r (T.input w) =
                  (T.geometry.determination (X.sign i) (X.band i)).logarithm l w := by
  obtain ⟨near, side, lead, jets, opened, inside, lead0, families⟩ := (serve.at T W jetW taylorW below).own
  obtain ⟨side', lead', lead0', h⟩ := JointGrowth.ServesRequestIn.controlsAt
    (JointGrowth.ServesStartsWith.requestWith (jets := jets) ⟨side, lead, lead0, families⟩)
  exact ⟨near, side', lead', jets, opened, inside, lead0', h⟩
#print axioms JointGrowth.ServesRequestAt.controlsAt
#print axioms JointGrowth.ServesRequestIn.controlsAt
#print axioms ServesFrame.controlsAt

end Hilbert16.CleanRoom
