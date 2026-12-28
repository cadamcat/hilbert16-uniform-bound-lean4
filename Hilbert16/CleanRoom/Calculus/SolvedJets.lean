import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.HigherJetTargetTrials
import Hilbert16.CleanRoom.Calculus.RealColumnControls
import Hilbert16.CleanRoom.Calculus.RepresentedJets
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ServedJets
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
import Hilbert16.RequestRooms.AngularRooms
/-! # Vertical jets of the backgrounds of a served chart along smooth curves of inputs

Along a smooth curve of ordinary inputs over a free path, a background of a served chart is read at a point through
one representative at the mark of the path. Its vertical jets up to an order `K` at the point are those of the served
determination along an old trial whose input has the same vertical jets, and these follow the Taylor polynomial of the
real reference background, with one bound for all points. The curve only has to follow the Taylor polynomial of a real
curve along which the real backgrounds of the chart have the reference jets.
Source: `04-calculus.tex:46–77,95–127,663–709,729–786,795–855,940–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology ContDiff

/-- Two holomorphic curves of inputs give a holomorphic curve of the joined inputs. -/
theorem analyticAt_finAppend {p q : ℕ} {f : ℂ → ComplexSpace p} {g : ℂ → ComplexSpace q} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) : AnalyticAt ℂ (fun w => (Fin.append (f w) (g w) : ComplexSpace (p + q))) z := by
  refine analyticAt_pi_iff.mpr fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left] using analyticAt_pi_iff.mp hf i
  · simpa only [Fin.append_right] using analyticAt_pi_iff.mp hg i

/-- Two smooth curves of inputs give a smooth curve of the joined inputs. -/
theorem contDiffAt_finAppend {p q : ℕ} {f : ℝ → ComplexSpace p} {g : ℝ → ComplexSpace q} {t : ℝ} {r : WithTop ℕ∞}
    (hf : ContDiffAt ℝ r f t) (hg : ContDiffAt ℝ r g t) :
    ContDiffAt ℝ r (fun w => (Fin.append (f w) (g w) : ComplexSpace (p + q))) t := by
  refine contDiffAt_pi.mpr fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left] using contDiffAt_pi.mp hf i
  · simpa only [Fin.append_right] using contDiffAt_pi.mp hg i

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-- The exponentials of the free logarithms of a path are holomorphic on its domain. -/
theorem analyticAt_freeScales (P : FreePath F) {z : ℂ} (hz : z ∈ P.domain) :
    AnalyticAt ℂ (fun w => fun l => Complex.exp (P.freeLog w l)) z :=
  analyticAt_pi_iff.mpr fun l => (analyticAt_pi_iff.mp (P.freeLog_analytic z hz) l).cexp

/-- The input over a free path along a curve of ordinary inputs. -/
def pathInputAlong (P : FreePath F) (φ : ℂ → ComplexSpace n) (z : ℂ) : ComplexSpace (n + k) :=
  Fin.append (φ z) fun l => Complex.exp (P.freeLog z l)

variable {b : Space n} {C : PacketCore Tag F n b}

/-- At a given side weight and lead of the service. Along smooth curves of ordinary inputs which follow the Taylor polynomials of real curves with the reference
background jets, the backgrounds of a served chart have, at every far point, one representative at the mark of the
path whose vertical jets follow the Taylor polynomial of the reference background, with one bound for all points.
Source: `04-calculus.tex:46–77,95–127,663–709,729–786,795–855,940–1004`. -/
theorem JointGrowth.ServesRequestAt.solvedJets_at {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near room : Set (ComplexSpace n)} {W : PacketRequest m n k b} {jets : ℕ}
    {side lead : ℝ} (lead0 : 0 ≤ lead)
    (families : JointGrowth.ServesRequestAt C mark order power near jets W side lead) (taylor : W.taylorOrder ≤ order)
    (inside : room ⊆ W.ordinary.larger) {N : Set (Space n)} (trials : HigherJetTrials C (near ∩ near) room N) :
      ∀ (keep K : ℕ), order ≤ keep + 1 → ∀ M E : ℝ, 0 < M → 0 ≤ E → ∃ least : ℝ, 0 < least ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        max side side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ (κ : Type) (T : TargetData C order (higherOrder keep K) M E N A κ), T.SlowAll →
        (∀ a, |(T.point a).im| ≤ least) →
        ∀ Φ : κ → ℂ → ComplexSpace n,
        (∀ a, ContDiffAt ℝ K (fun w : ℝ => Φ a (((T.point a).re : ℂ) + Complex.I * w)) (T.point a).im) →
        (∀ a, Φ a (T.point a) = T.target a) →
        (∀ a k, 0 < k → k ≤ K → ∀ j, ‖realJet k (fun w : ℝ => Φ a (((T.point a).re : ℂ) + Complex.I * w) j)
            (T.point a).im - realJet k (realTaylor (higherOrder keep K) (fun t => (T.curve a t j : ℂ))
              (T.point a).re) (T.point a).im‖ ≤ E * |(T.point a).im| ^ (higherPower keep K + 1)) →
        ∃ (far : RateThreshold m) (bound : ℝ), CommonFar A far ∧
          ∀ a, far.Ready (A.test (T.member a)).path (T.point a).re →
            (A.test (T.member a)).workingAnchor - R₁.backstep < T.lower a →
            far.Ready (A.test (T.member a)).path (T.lower a) → T.lower a + max lead lead < (T.point a).re →
            ((T.band a).val = 0 → (∀ sign, mark (A.test (T.member a)).path.freeLog sign C.firstBand =
                C.realLift (freePathInput (A.test (T.member a)).path (T.curve a) (T.point a).re)) ∧
              (∀ l, ∃ r : (C.background (T.sign a) (T.band a) l).Representative,
                (C.background (T.sign a) (T.band a) l).tag r =
                  mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) ∧
                Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                    (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j)) ∈
                  (C.background (T.sign a) (T.band a) l).domain r) ∧
              ∃ (P' : FreePath F) (D : BandDetermination P'), P'.freeLog = (A.test (T.member a)).path.freeLog ∧
                ((T.point a).re : ℂ) ∈ D.domain ∧
                (∀ l (r : (C.background (T.sign a) (T.band a) l).Representative),
                  (C.background (T.sign a) (T.band a) l).tag r =
                    mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) →
                  Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                      (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j)) ∈
                    (C.background (T.sign a) (T.band a) l).domain r →
                  (C.background (T.sign a) (T.band a) l).value r
                    (Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                      (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j))) =
                    D.background ((T.point a).re : ℂ) l) ∧
                ∀ l, ∃ r : (C.logarithm (T.sign a) (T.band a) l).Representative,
                  (C.logarithm (T.sign a) (T.band a) l).tag r =
                    mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) ∧
                  Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                      (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j)) ∈
                    (C.logarithm (T.sign a) (T.band a) l).domain r ∧
                  (C.logarithm (T.sign a) (T.band a) l).value r
                    (Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                      (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j))) =
                    D.logarithm l ((T.point a).re : ℂ)) ∧
            (∀ l, ∃ r : (C.background (T.sign a) (T.band a) l).Representative,
              (C.background (T.sign a) (T.band a) l).tag r =
                mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) ∧
              pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a) ∈
                (C.background (T.sign a) (T.band a) l).domain r ∧
              ∀ p ≤ min K W.taylorOrder,
                ‖realJet p (fun w : ℝ => (C.background (T.sign a) (T.band a) l).value r
                    (pathInputAlong (A.test (T.member a)).path (Φ a) (((T.point a).re : ℂ) + Complex.I * w)))
                    (T.point a).im -
                  realJet p (realTaylor W.taylorOrder
                    (fun t => ((A.test (T.member a)).path.referenceBackground t l : ℂ)) (T.point a).re)
                    (T.point a).im‖ ≤ bound * |(T.point a).im| ^ (W.taylorOrder + 1 - p)) ∧
            ∃ (P' : FreePath F) (D : BandDetermination P'), P'.freeLog = (A.test (T.member a)).path.freeLog ∧
              T.point a ∈ D.domain ∧
              (∀ l (r : (C.background (T.sign a) (T.band a) l).Representative),
                (C.background (T.sign a) (T.band a) l).tag r =
                  mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) →
                pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a) ∈
                  (C.background (T.sign a) (T.band a) l).domain r →
                (C.background (T.sign a) (T.band a) l).value r
                  (pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a)) = D.background (T.point a) l) ∧
              ∀ l, ∃ r : (C.logarithm (T.sign a) (T.band a) l).Representative,
                (C.logarithm (T.sign a) (T.band a) l).tag r =
                  mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) ∧
                pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a) ∈
                  (C.logarithm (T.sign a) (T.band a) l).domain r ∧
                (C.logarithm (T.sign a) (T.band a) l).value r
                  (pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a)) = D.logarithm l (T.point a) := by
  intro keep K orders M E M0 E0
  obtain ⟨least, least0, make⟩ := trials order keep K orders M E M0 E0
  refine ⟨least, least0, fun {n₁ b₁ R₁ ι} A weight joins jet₀ tay₀ back angular tuned inner less powers κ T slow low
    Φ smoothΦ value close => ?_⟩
  have jet : max jets jets ≤ R₁.jetOrder := max_le jet₀ jet₀
  have tay : max jets jets ≤ R₁.taylorOrder := max_le tay₀ tay₀
  let d : κ → ℕ → ComplexSpace n := fun a k j =>
    realJet k (fun w : ℝ => Φ a (((T.point a).re : ℂ) + Complex.I * w) j) (T.point a).im
  obtain ⟨X, boxed₀, signs, bands, points, inputs, references, vertical, strip, starts⟩ := make A κ T slow low d close
  have boxed : X.box ⊆ W.ordinary.larger := boxed₀.trans inside
  obtain ⟨p, side_, rooms⟩ := angular
  obtain ⟨far, bound, common, served⟩ := (JointGrowth.ServesRequestAt.controlsAt lead0 families) (A.reindex T.member) ((le_max_left _ _).trans weight) joins
    ((le_max_left _ _).trans jet) ((le_max_left _ _).trans tay) back
    ⟨p, side_, fun a => rooms (T.member a)⟩ (fun a => tuned (T.member a)) inner less
    (fun a => powers (T.member a)) X (X.box_near.trans inter_subset_left) boxed
  obtain ⟨far₂, common₂, column⟩ := (JointGrowth.ServesRequestAt.realColumnAt lead0 families) (A.reindex T.member) ((le_max_right _ _).trans weight) joins
    ((le_max_right _ _).trans jet) ((le_max_right _ _).trans tay) back
    ⟨p, side_, fun a => rooms (T.member a)⟩ (fun a => tuned (T.member a)) inner less
    (fun a => powers (T.member a)) X (X.box_near.trans inter_subset_right) boxed
  refine ⟨⟨far.comparisons ++ far₂.comparisons⟩, bound, common.append common₂,
    fun a ready₀ cutA readyLower₀ roomA => ?_⟩
  obtain ⟨ready, ready₂⟩ := (RateThreshold.ready_append far far₂).mp ready₀
  obtain ⟨readyLower, readyLower₂⟩ := (RateThreshold.ready_append far far₂).mp readyLower₀
  have pt : X.point a = T.point a := congrFun points a
  have st : X.start a = T.lower a := congrFun starts a
  -- the trial starts at the lower end, past the cut, with room before the point
  have served₁ : X.ServedWith far lead a :=
    (FrameTrials.ServedWith.of_room (lead := max lead lead) (by rw [pt]; exact ready) (by rw [st]; exact cutA)
      (by rw [st]; exact readyLower) (by rw [st, pt]; exact roomA)).lead_le (le_max_left _ _)
  have served₂ : X.ServedWith far₂ lead a :=
    (FrameTrials.ServedWith.of_room (lead := max lead lead) (by rw [pt]; exact ready₂) (by rw [st]; exact cutA)
      (by rw [st]; exact readyLower₂) (by rw [st, pt]; exact roomA)).lead_le (le_max_right _ _)
  have sg : X.sign a = T.sign a := congrFun signs a
  have bd : X.band a = T.band a := congrFun bands a
  refine ⟨fun zero => ?_, fun l => ?_, ?_⟩
  · obtain ⟨T'', freeLog'', ordinary'', lift'', reps, dom'', bgv'', logs''⟩ :=
      column a served₂ (by rw [bd]; exact zero)
    have refAt : T''.ordinary.real_reference (T.point a).re = T.curve a (T.point a).re := by
      rw [ordinary'', X.tests.test_reference]
      exact references a
    have source : packetRealSourcePath T'' (X.point a).re =
        freePathInput (A.test (T.member a)).path (T.curve a) (T.point a).re := by
      rw [pt]
      simp only [packetRealSourcePath, freePathInput, refAt, freeLog'']
      rfl
    have stripReal : (((X.point a).re : ℝ) : ℂ) ∈ T''.ordinary.domain := by
      rw [ordinary'', X.tests.test_domain]
      simp [interpolationStrip, X.tests.width_positive]
    have inputAt : T''.input (((X.point a).re : ℝ) : ℂ) = Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
        (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j)) := by
      simp only [PacketTest.input]
      rw [T''.ordinary.real_agreement _ stripReal, freeLog'', pt, refAt]
      rfl
    rw [← sg, ← bd]
    refine ⟨fun sign => (lift'' sign).trans (congrArg C.realLift source), fun l => ?_,
      T''.path, T''.geometry.determination (X.sign a) (X.band a), freeLog'', ?_, fun l r tag mem => ?_, fun l => ?_⟩
    · obtain ⟨r, tag, mem⟩ := reps l
      refine ⟨r, tag, ?_⟩
      rw [← inputAt]
      exact mem
    · rw [← pt]
      exact dom''
    · rw [← inputAt] at mem ⊢
      rw [← pt]
      exact bgv'' l r tag mem
    · obtain ⟨r, tag, mem, val⟩ := logs'' l
      refine ⟨r, tag, ?_, ?_⟩
      · rw [← inputAt]
        exact mem
      · rw [← inputAt, ← pt]
        exact val
  rotate_left
  · obtain ⟨T', freeLog, place, ordinary, usable, refs, rest, logs⟩ := served a served₁
    have inRoomPt : X.point a ∈ (T'.geometry.room (X.sign a) (X.band a)).domain := usable.1
    have joined : pathInputAlong (A.test (T.member a)).path (Φ a) (X.point a) = T'.input (X.point a) := by
      rw [place, inputs a, pt]
      unfold pathInputAlong
      rw [value a]
    rw [← sg, ← bd, ← pt]
    refine ⟨T'.path, T'.geometry.determination (X.sign a) (X.band a), freeLog,
      T'.geometry.domain_inside _ _ inRoomPt, fun l r tag mem => ?_, fun l => ?_⟩
    · obtain ⟨⟨V, r₀, openV, inV, tag₀, rep⟩, -⟩ := rest l
      have at₀ := rep (X.point a) ⟨inV, inRoomPt⟩
      rw [joined] at mem ⊢
      rw [← at₀.2]
      exact (C.background (X.sign a) (X.band a) l).overlap r r₀ (tag.trans tag₀.symm) ⟨mem, at₀.1⟩
    · obtain ⟨V, r, openV, inV, tag, rep⟩ := logs l
      have at₀ := rep (X.point a) ⟨inV, inRoomPt⟩
      refine ⟨r, tag, ?_, ?_⟩
      · rw [joined]
        exact at₀.1
      · rw [joined]
        exact at₀.2
  obtain ⟨T', freeLog, place, ordinary, usable, refs, rest, -⟩ := served a served₁
  obtain ⟨⟨V, r, openV, inV, tag, rep⟩, cmp⟩ := rest l
  rw [← sg, ← bd, ← pt]
  set Q := (A.test (T.member a)).path
  set u := (X.point a).re
  set v := (X.point a).im
  have onLine : (u : ℂ) + Complex.I * (v : ℂ) = X.point a := by
    rw [mul_comm]
    exact Complex.re_add_im _
  have inRoomPt : X.point a ∈ (T'.geometry.room (X.sign a) (X.band a)).domain := usable.1
  -- the served input and the joined input agree at the point
  have joined : pathInputAlong Q (Φ a) (X.point a) = T'.input (X.point a) := by
    rw [place, inputs a, pt]
    unfold pathInputAlong
    rw [value a]
  have inDom : T'.input (X.point a) ∈ (C.background (X.sign a) (X.band a) l).domain r :=
    (rep (X.point a) ⟨inV, inRoomPt⟩).1
  refine ⟨r, tag, joined ▸ inDom, fun q hq => ?_⟩
  -- smoothness of the two curves along the vertical line
  have inStrip : X.point a ∈ T'.ordinary.domain := by
    rw [ordinary, X.tests.test_domain]
    exact strip a
  have pathDom : X.point a ∈ T'.path.domain := T'.geometry.path_domain _ _ inRoomPt
  have analyticΨ : AnalyticAt ℂ T'.input ((u : ℂ) + Complex.I * v) := by
    rw [onLine]
    exact analyticAt_finAppend (T'.ordinary.holomorphic _ inStrip) (analyticAt_freeScales T'.path pathDom)
  have smoothΨ : ContDiffAt ℝ K (fun w : ℝ => T'.input ((u : ℂ) + Complex.I * w)) v :=
    contDiffAt_vertical_of_analyticAt_pi u analyticΨ
  have freeSame : Q.freeLog = T'.path.freeLog := freeLog.symm
  have smoothFree : ContDiffAt ℝ K (fun w : ℝ => (fun l => Complex.exp (Q.freeLog ((u : ℂ) + Complex.I * w) l) :
      ComplexSpace k)) v := by
    rw [freeSame]
    refine contDiffAt_vertical_of_analyticAt_pi (Ψ := fun z => fun l => Complex.exp (T'.path.freeLog z l)) u ?_
    rw [onLine]
    exact analyticAt_freeScales T'.path pathDom
  have smoothΦ' : ContDiffAt ℝ K (fun w : ℝ => pathInputAlong Q (Φ a) ((u : ℂ) + Complex.I * w)) v := by
    have h := smoothΦ a
    rw [← pt] at h
    exact contDiffAt_finAppend h smoothFree
  have valueEq : pathInputAlong Q (Φ a) ((u : ℂ) + Complex.I * v) = T'.input ((u : ℂ) + Complex.I * v) := by
    rw [onLine]
    exact joined
  have jetsEq : ∀ e, 0 < e → e ≤ K → ∀ j,
      realJet e (fun w : ℝ => pathInputAlong Q (Φ a) ((u : ℂ) + Complex.I * w) j) v =
        realJet e (fun w : ℝ => T'.input ((u : ℂ) + Complex.I * w) j) v := by
    intro e e0 eK j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [pathInputAlong, PacketTest.input, Fin.append_left]
      rw [ordinary, X.tests.test_value]
      have h := vertical a e e0 eK i
      simp only [d] at h
      rw [← pt] at h
      exact h.symm
    · simp only [pathInputAlong, PacketTest.input, Fin.append_right]
      rw [freeSame]
  have eqJets := realJet_represented_eq_of_le ((C.background (X.sign a) (X.band a) l).domain_open r)
    ((C.background (X.sign a) (X.band a) l).smooth r) (Ψ := T'.input) (Φ := pathInputAlong Q (Φ a))
    (D := fun z => (T'.geometry.determination (X.sign a) (X.band a)).background z l)
    (openV.inter (T'.geometry.room (X.sign a) (X.band a)).isOpen_domain) (by rw [onLine]; exact ⟨inV, inRoomPt⟩)
    (fun w hw => rep w hw) smoothΨ smoothΦ' valueEq jetsEq
  have qK : q ≤ K := hq.trans (min_le_left _ _)
  have qN : q ≤ W.taylorOrder := hq.trans (min_le_right _ _)
  -- the reference of the served test has the reference jets of the family at the point
  have cut : T'.workingAnchor - W.backstep < u := T'.cut_lt_re_of_mem_room inRoomPt
  have source : (fun t => packetRealSourcePath T' t) = fun t => freePathInput Q (X.tests.reference a) t := by
    funext t
    have e : T'.ordinary.real_reference = X.tests.reference a := by
      rw [ordinary, X.tests.test_reference]
    simp only [packetRealSourcePath, freePathInput, e, freeSame]
  have refJets : ∀ e ≤ W.taylorOrder, realJet e (fun t => (T'.path.referenceBackground t l : ℂ)) u =
      realJet e (fun t => (Q.referenceBackground t l : ℂ)) u := by
    intro e he
    have near : (fun t => (T'.path.referenceBackground t l : ℂ)) =ᶠ[𝓝 u]
        fun t => (C.realBackgroundFunction (freePathInput Q (X.tests.reference a) t) l : ℂ) := by
      filter_upwards [lt_mem_nhds cut] with t ht
      rw [(refs t ht).2]
      exact congrArg (fun x => ((C.realBackgroundFunction x l : ℝ) : ℂ)) (congrFun source t)
    rw [realJet_congr_nhds near e]
    exact X.background_jets a l e (he.trans taylor)
  have taylorEq : realTaylor W.taylorOrder (fun t => (T'.path.referenceBackground t l : ℂ)) u =
      realTaylor W.taylorOrder (fun t => (Q.referenceBackground t l : ℂ)) u := by
    funext w
    unfold realTaylor
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [refJets h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))]
  have c := cmp q qN
  rw [← eqJets q qK, taylorEq] at c
  exact c

/-- Along smooth curves of ordinary inputs which follow the Taylor polynomials of real curves with the reference
background jets, the backgrounds of a served chart have, at every far point, one representative at the mark of the
path whose vertical jets follow the Taylor polynomial of the reference background, with one bound for all points.
Source: `04-calculus.tex:46–77,95–127,663–709,729–786,795–855,940–1004`. -/
theorem JointGrowth.ServesRequestIn.solvedJets_at {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near room : Set (ComplexSpace n)} {W : PacketRequest m n k b} {jets : ℕ}
    (serve : JointGrowth.ServesRequestWith C mark order power near jets W) (taylor : W.taylorOrder ≤ order)
    (inside : room ⊆ W.ordinary.larger) {N : Set (Space n)} (trials : HigherJetTrials C (near ∩ near) room N) :
    ∃ side lead : ℝ, 0 ≤ lead ∧
      ∀ (keep K : ℕ), order ≤ keep + 1 → ∀ M E : ℝ, 0 < M → 0 ≤ E → ∃ least : ℝ, 0 < least ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ (κ : Type) (T : TargetData C order (higherOrder keep K) M E N A κ), T.SlowAll →
        (∀ a, |(T.point a).im| ≤ least) →
        ∀ Φ : κ → ℂ → ComplexSpace n,
        (∀ a, ContDiffAt ℝ K (fun w : ℝ => Φ a (((T.point a).re : ℂ) + Complex.I * w)) (T.point a).im) →
        (∀ a, Φ a (T.point a) = T.target a) →
        (∀ a k, 0 < k → k ≤ K → ∀ j, ‖realJet k (fun w : ℝ => Φ a (((T.point a).re : ℂ) + Complex.I * w) j)
            (T.point a).im - realJet k (realTaylor (higherOrder keep K) (fun t => (T.curve a t j : ℂ))
              (T.point a).re) (T.point a).im‖ ≤ E * |(T.point a).im| ^ (higherPower keep K + 1)) →
        ∃ (far : RateThreshold m) (bound : ℝ), CommonFar A far ∧
          ∀ a, far.Ready (A.test (T.member a)).path (T.point a).re →
            (A.test (T.member a)).workingAnchor - R₁.backstep < T.lower a →
            far.Ready (A.test (T.member a)).path (T.lower a) → T.lower a + lead < (T.point a).re →
            ((T.band a).val = 0 → (∀ sign, mark (A.test (T.member a)).path.freeLog sign C.firstBand =
                C.realLift (freePathInput (A.test (T.member a)).path (T.curve a) (T.point a).re)) ∧
              (∀ l, ∃ r : (C.background (T.sign a) (T.band a) l).Representative,
                (C.background (T.sign a) (T.band a) l).tag r =
                  mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) ∧
                Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                    (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j)) ∈
                  (C.background (T.sign a) (T.band a) l).domain r) ∧
              ∃ (P' : FreePath F) (D : BandDetermination P'), P'.freeLog = (A.test (T.member a)).path.freeLog ∧
                ((T.point a).re : ℂ) ∈ D.domain ∧
                (∀ l (r : (C.background (T.sign a) (T.band a) l).Representative),
                  (C.background (T.sign a) (T.band a) l).tag r =
                    mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) →
                  Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                      (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j)) ∈
                    (C.background (T.sign a) (T.band a) l).domain r →
                  (C.background (T.sign a) (T.band a) l).value r
                    (Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                      (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j))) =
                    D.background ((T.point a).re : ℂ) l) ∧
                ∀ l, ∃ r : (C.logarithm (T.sign a) (T.band a) l).Representative,
                  (C.logarithm (T.sign a) (T.band a) l).tag r =
                    mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) ∧
                  Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                      (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j)) ∈
                    (C.logarithm (T.sign a) (T.band a) l).domain r ∧
                  (C.logarithm (T.sign a) (T.band a) l).value r
                    (Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                      (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j))) =
                    D.logarithm l ((T.point a).re : ℂ)) ∧
            (∀ l, ∃ r : (C.background (T.sign a) (T.band a) l).Representative,
              (C.background (T.sign a) (T.band a) l).tag r =
                mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) ∧
              pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a) ∈
                (C.background (T.sign a) (T.band a) l).domain r ∧
              ∀ p ≤ min K W.taylorOrder,
                ‖realJet p (fun w : ℝ => (C.background (T.sign a) (T.band a) l).value r
                    (pathInputAlong (A.test (T.member a)).path (Φ a) (((T.point a).re : ℂ) + Complex.I * w)))
                    (T.point a).im -
                  realJet p (realTaylor W.taylorOrder
                    (fun t => ((A.test (T.member a)).path.referenceBackground t l : ℂ)) (T.point a).re)
                    (T.point a).im‖ ≤ bound * |(T.point a).im| ^ (W.taylorOrder + 1 - p)) ∧
            ∃ (P' : FreePath F) (D : BandDetermination P'), P'.freeLog = (A.test (T.member a)).path.freeLog ∧
              T.point a ∈ D.domain ∧
              (∀ l (r : (C.background (T.sign a) (T.band a) l).Representative),
                (C.background (T.sign a) (T.band a) l).tag r =
                  mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) →
                pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a) ∈
                  (C.background (T.sign a) (T.band a) l).domain r →
                (C.background (T.sign a) (T.band a) l).value r
                  (pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a)) = D.background (T.point a) l) ∧
              ∀ l, ∃ r : (C.logarithm (T.sign a) (T.band a) l).Representative,
                (C.logarithm (T.sign a) (T.band a) l).tag r =
                  mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) ∧
                pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a) ∈
                  (C.logarithm (T.sign a) (T.band a) l).domain r ∧
                (C.logarithm (T.sign a) (T.band a) l).value r
                  (pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a)) = D.logarithm l (T.point a) := by
  obtain ⟨side, lead, lead0, families⟩ := serve
  exact ⟨max side side, max lead lead, le_max_of_le_left lead0,
    JointGrowth.ServesRequestAt.solvedJets_at lead0 families taylor inside trials⟩

/-- The vertical jets of the backgrounds of a served chart along smooth curves, for one request. -/
theorem ServesFrame.solvedJets {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} (serve : ServesFrame C mark order power) (T : ℕ) (W : PacketRequest m n k b) (taylor : W.taylorOrder ≤ order)
    (jetW : W.jetOrder ≤ T) (taylorW : W.taylorOrder ≤ T) (below : ∀ j, W.maximumJoinEpsilon j ≤ serve.ceiling T j) :
    ∃ (side lead : ℝ) (jets : ℕ) (N : Set (Space n)), 0 ≤ lead ∧ IsOpen N ∧ b ∈ N ∧
      ∀ (keep K : ℕ), order ≤ keep + 1 → ∀ M E : ℝ, 0 < M → 0 ≤ E → ∃ least : ℝ, 0 < least ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ (κ : Type) (T : TargetData C order (higherOrder keep K) M E N A κ), T.SlowAll →
        (∀ a, |(T.point a).im| ≤ least) →
        ∀ Φ : κ → ℂ → ComplexSpace n,
        (∀ a, ContDiffAt ℝ K (fun w : ℝ => Φ a (((T.point a).re : ℂ) + Complex.I * w)) (T.point a).im) →
        (∀ a, Φ a (T.point a) = T.target a) →
        (∀ a k, 0 < k → k ≤ K → ∀ j, ‖realJet k (fun w : ℝ => Φ a (((T.point a).re : ℂ) + Complex.I * w) j)
            (T.point a).im - realJet k (realTaylor (higherOrder keep K) (fun t => (T.curve a t j : ℂ))
              (T.point a).re) (T.point a).im‖ ≤ E * |(T.point a).im| ^ (higherPower keep K + 1)) →
        ∃ (far : RateThreshold m) (bound : ℝ), CommonFar A far ∧
          ∀ a, far.Ready (A.test (T.member a)).path (T.point a).re →
            (A.test (T.member a)).workingAnchor - R₁.backstep < T.lower a →
            far.Ready (A.test (T.member a)).path (T.lower a) → T.lower a + lead < (T.point a).re →
            ((T.band a).val = 0 → (∀ sign, mark (A.test (T.member a)).path.freeLog sign C.firstBand =
                C.realLift (freePathInput (A.test (T.member a)).path (T.curve a) (T.point a).re)) ∧
              (∀ l, ∃ r : (C.background (T.sign a) (T.band a) l).Representative,
                (C.background (T.sign a) (T.band a) l).tag r =
                  mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) ∧
                Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                    (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j)) ∈
                  (C.background (T.sign a) (T.band a) l).domain r) ∧
              ∃ (P' : FreePath F) (D : BandDetermination P'), P'.freeLog = (A.test (T.member a)).path.freeLog ∧
                ((T.point a).re : ℂ) ∈ D.domain ∧
                (∀ l (r : (C.background (T.sign a) (T.band a) l).Representative),
                  (C.background (T.sign a) (T.band a) l).tag r =
                    mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) →
                  Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                      (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j)) ∈
                    (C.background (T.sign a) (T.band a) l).domain r →
                  (C.background (T.sign a) (T.band a) l).value r
                    (Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                      (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j))) =
                    D.background ((T.point a).re : ℂ) l) ∧
                ∀ l, ∃ r : (C.logarithm (T.sign a) (T.band a) l).Representative,
                  (C.logarithm (T.sign a) (T.band a) l).tag r =
                    mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) ∧
                  Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                      (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j)) ∈
                    (C.logarithm (T.sign a) (T.band a) l).domain r ∧
                  (C.logarithm (T.sign a) (T.band a) l).value r
                    (Fin.append (fun j => ((T.curve a (T.point a).re j : ℝ) : ℂ))
                      (fun j => Complex.exp ((A.test (T.member a)).path.freeLog ((T.point a).re : ℂ) j))) =
                    D.logarithm l ((T.point a).re : ℂ)) ∧
            (∀ l, ∃ r : (C.background (T.sign a) (T.band a) l).Representative,
              (C.background (T.sign a) (T.band a) l).tag r =
                mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) ∧
              pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a) ∈
                (C.background (T.sign a) (T.band a) l).domain r ∧
              ∀ p ≤ min K W.taylorOrder,
                ‖realJet p (fun w : ℝ => (C.background (T.sign a) (T.band a) l).value r
                    (pathInputAlong (A.test (T.member a)).path (Φ a) (((T.point a).re : ℂ) + Complex.I * w)))
                    (T.point a).im -
                  realJet p (realTaylor W.taylorOrder
                    (fun t => ((A.test (T.member a)).path.referenceBackground t l : ℂ)) (T.point a).re)
                    (T.point a).im‖ ≤ bound * |(T.point a).im| ^ (W.taylorOrder + 1 - p)) ∧
            ∃ (P' : FreePath F) (D : BandDetermination P'), P'.freeLog = (A.test (T.member a)).path.freeLog ∧
              T.point a ∈ D.domain ∧
              (∀ l (r : (C.background (T.sign a) (T.band a) l).Representative),
                (C.background (T.sign a) (T.band a) l).tag r =
                  mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) →
                pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a) ∈
                  (C.background (T.sign a) (T.band a) l).domain r →
                (C.background (T.sign a) (T.band a) l).value r
                  (pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a)) = D.background (T.point a) l) ∧
              ∀ l, ∃ r : (C.logarithm (T.sign a) (T.band a) l).Representative,
                (C.logarithm (T.sign a) (T.band a) l).tag r =
                  mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a) ∧
                pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a) ∈
                  (C.logarithm (T.sign a) (T.band a) l).domain r ∧
                (C.logarithm (T.sign a) (T.band a) l).value r
                  (pathInputAlong (A.test (T.member a)).path (Φ a) (T.point a)) = D.logarithm l (T.point a) := by
  obtain ⟨near, side, lead, jets, opened, inside, lead0, families⟩ := (serve.at T W jetW taylorW below).own
  obtain ⟨N, openN, inN, trials⟩ := exists_higherJetTargetTrials C (opened.inter opened) ⟨inside, inside⟩
    W.ordinary.larger_open (W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ))
  obtain ⟨side', lead', lead'0, h⟩ := JointGrowth.ServesRequestIn.solvedJets_at
    (JointGrowth.ServesStartsWith.requestWith (jets := jets) ⟨side, lead, lead0, families⟩) taylor subset_rfl trials
  exact ⟨side', lead', jets, N, lead'0, openN, inN, h⟩

#print axioms JointGrowth.ServesRequestAt.solvedJets_at
#print axioms JointGrowth.ServesRequestIn.solvedJets_at
#print axioms ServesFrame.solvedJets

end Hilbert16.CleanRoom
