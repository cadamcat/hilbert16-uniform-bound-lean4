import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartGrowth
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowHigherJetTrials
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Chart growth at anchor-window trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology


variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

def WindowFrameGrowthLed (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (jets : ℕ) (W : PacketRequest m n k b) (side lead : ℝ) : Prop :=
  ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : WindowFrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger →
        ∃ (far : RateThreshold m) (K : ℝ), CommonFar A far ∧ 0 < K ∧
          ∀ i, X.ServedWith far lead i →
            ∀ r : RepresentativeAt (C.logarithm (X.sign i) (X.band i) (X.band i))
                (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
              GrowthAt F ((C.logarithm (X.sign i) (X.band i) (X.band i)).value r.representative) (X.input i)
                (X.band i) K ((A.test i).path.referenceLog (X.band i) (X.point i).re)

theorem JointGrowth.WindowServesRequestAt.frameGrowthLed {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {jets : ℕ} {side lead : ℝ}
    (families : JointGrowth.WindowServesRequestAt C mark order power near jets W side lead) :
    WindowFrameGrowthLed C mark order power near jets W side lead := by
  intro n₁ b₁ R₁ ι A weight joins jet taylor back angular tuned inner less powers near' X held fit
  obtain ⟨far, common, admits⟩ := families A weight joins jet taylor back angular tuned inner less powers X held fit
  obtain ⟨S⟩ := admits {i // X.ServedWith far lead i} Subtype.val fun a => a.2
  exact ⟨far, S.growth, common, S.growth_pos, fun i ready r => S.grows ⟨i, ready⟩ r⟩

theorem WindowFrameGrowthLed.targetGrowth_at {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near room : Set (ComplexSpace n)} {W : PacketRequest m n k b} {jets : ℕ}
    {side lead : ℝ} (lead0 : 0 ≤ lead)
    (grow : WindowFrameGrowthLed C mark order power near jets W side lead) (inside : room ⊆ W.ordinary.larger) {N : Set (Space n)}
    (trials : WindowHigherJetTrials C near room N) :
      ∀ (keep K : ℕ), order ≤ keep + 1 → ∀ M E : ℝ, 0 < M → 0 ≤ E → ∃ least : ℝ, 0 < least ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ (κ : Type) (T : TargetData C order (higherOrder keep K) M E N A κ), T.Slow →
        (∀ a, |(T.point a).im| ≤ least) → ∀ d : κ → ℕ → ComplexSpace n,
        (∀ a k, 0 < k → k ≤ K → ∀ j, ‖d a k j - realJet k (realTaylor (higherOrder keep K)
          (fun t => (T.curve a t j : ℂ)) (T.point a).re) (T.point a).im‖ ≤
            E * |(T.point a).im| ^ (higherPower keep K + 1)) →
        ∃ (far : RateThreshold m) (Kg : ℝ), CommonFar A far ∧ 0 < Kg ∧
          ∀ a, far.Ready (A.test (T.member a)).path (T.point a).re →
            (A.test (T.member a)).workingAnchor - R₁.backstep < T.lower a →
            far.Ready (A.test (T.member a)).path (T.lower a) → T.lower a + lead < (T.point a).re →
            ∀ r : RepresentativeAt (C.logarithm (T.sign a) (T.band a) (T.band a))
                (mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a))
                (Fin.append (T.target a) fun l => Complex.exp ((A.test (T.member a)).path.freeLog (T.point a) l)),
              GrowthAt F ((C.logarithm (T.sign a) (T.band a) (T.band a)).value r.representative)
                (Fin.append (T.target a) fun l => Complex.exp ((A.test (T.member a)).path.freeLog (T.point a) l))
                (T.band a) Kg ((A.test (T.member a)).path.referenceLog (T.band a) (T.point a).re) := by
  intro keep K orders M E M0 E0
  obtain ⟨least, least0, make⟩ := trials order keep K orders M E M0 E0
  refine ⟨least, least0, fun {n₁ b₁ R₁ ι} A weight joins jet tay back angular tuned inner less powers κ T slow low
    d close => ?_⟩
  obtain ⟨X, boxed₀, signs, bands, points, inputs, -, -, -, starts⟩ := make A κ T slow low d close
  have boxed : X.box ⊆ W.ordinary.larger := boxed₀.trans inside
  obtain ⟨p, side_, rooms⟩ := angular
  obtain ⟨far, Kg, common, Kg0, grows⟩ := grow (A.reindex T.member) weight joins jet tay back
    ⟨p, side_, fun a => rooms (T.member a)⟩ (fun a => tuned (T.member a)) inner less
    (fun a => powers (T.member a)) X X.box_near boxed
  refine ⟨far, Kg, common, Kg0, fun a ready cutA readyLower roomA r => ?_⟩
  have pt : X.point a = T.point a := congrFun points a
  have st : X.start a = T.lower a := congrFun starts a
  have sg : X.sign a = T.sign a := congrFun signs a
  have bd : X.band a = T.band a := congrFun bands a
  have input := inputs a
  have h := grows a (WindowFrameTrials.ServedWith.of_room (by rw [pt]; exact ready) (by rw [st]; exact cutA)
    (by rw [st]; exact readyLower) (by rw [st, pt]; exact roomA))
  revert h
  change (∀ r : RepresentativeAt (C.logarithm (X.sign a) (X.band a) (X.band a))
      (mark (A.test (T.member a)).path.freeLog (X.sign a) (X.band a)) (X.input a),
    GrowthAt F ((C.logarithm (X.sign a) (X.band a) (X.band a)).value r.representative) (X.input a)
      (X.band a) Kg ((A.test (T.member a)).path.referenceLog (X.band a) (X.point a).re)) → _
  rw [sg, bd, pt, input]
  intro h
  exact h r

#print axioms JointGrowth.WindowServesRequestAt.frameGrowthLed
#print axioms WindowFrameGrowthLed.targetGrowth_at

end Hilbert16.CleanRoom
