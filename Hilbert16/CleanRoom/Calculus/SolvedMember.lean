import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CloseBandsSupply
import Hilbert16.CleanRoom.Calculus.CloseColumns
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.FirstBandTube
import Hilbert16.CleanRoom.Calculus.FrameMembers
import Hilbert16.CleanRoom.Calculus.GapBoundBands
import Hilbert16.CleanRoom.Calculus.MemberControls
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.ProvisionalMember
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SideChartCut
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedEvaluation
import Hilbert16.CleanRoom.Calculus.SolvedGeometry
import Hilbert16.CleanRoom.Calculus.SolvedTest
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialColumnClose
import Hilbert16.CleanRoom.Calculus.TrialPointReads
import Hilbert16.CleanRoom.Calculus.TrialReadiness
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.RequestRooms.AngularRooms
/-! # A member of the serving of the solved chart

At a trial point of the solved chart, the geometry of the solved determinations of the provisional member over the
trial, cut to angular rooms, is the geometry of a test of the request with the ordinary test of the trial. The point
lies in its usable band above the collars which it has passed in the reference member; its backgrounds are
controlled; the pulled chart has a flag evaluation along it at the marks of the path. So it is a member of a serving.
Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:114–147`;
`04-calculus.tex:36–127,223–241,663–694,795–855,905–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- At a trial point of the solved chart, the cut geometry of the solved determinations of the provisional member
over the trial gives a member of a serving of the solved chart, and the point of the trial lies in a room of the
solved geometry.
Source: `02-flags.tex:288–407,581–774`; `04-calculus.tex:36–127,223–241,663–694,795–855,905–1004`. -/
theorem solvedMember {Z : PacketCore G.graph.Lift F n b}
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    {A : ControlledPacketTests F b₁ R₁ ι} (Y : FrameTrials Z near order A) (seven : 7 ≤ order) (i : ι)
    (tuned : TunedFreeRules (A.test i).path)
    (Wq : PacketRequest m n k b) (box : Y.box ⊆ Wq.ordinary.larger)
    {c : ContourSettings m} {R : PacketRequest m n k b} {g : ℝ → Space m} {smooth : ContDiff ℝ ∞ g}
    {N : ℕ} {e M p₂ p₁ thin : ℝ} {error : VanishingModulus} {lower time : ℝ}
    (Pm : ProvisionalMember c R (A.test i).path (A.free_rules i) (Y.tests.test R.jetOrder i) g smooth N e M p₂ p₁
      thin error lower time)
    (agree : ∀ t, lower ≤ t → g t = Z.realBackgroundFunction (freePathInput (A.test i).path (Y.tests.reference i) t))
    (afterStart : Y.start i < lower)
    (jetsG : ∀ t, lower < t → ∀ l r, r ≤ N + 1 → |iteratedDeriv r (fun s => g s l) t| ≤ M)
    (thinOne : thin ≤ 1) (thinWidth : thin ≤ Y.tests.width / 2)
    {s₂ η : ℝ} (η0 : 0 < η) (later₂ : Pm.wide.commonStart ≤ s₂) (beforePoint : s₂ + 2 * η < (Y.point i).re)
    {σ : ℝ → ℝ} {G' : AngularGeometry (curvePath (A.test i).path (A.free_rules i) g smooth)}
    (commonStart : G'.commonStart = s₂ + 2 * η)
    (bgEq : ∀ sign j z l, (G'.determination sign j).background z l =
      (solvedDetermination G Pm.test sign j).background z l)
    (logEq : ∀ sign j z l, (G'.determination sign j).logarithm l z =
      (solvedDetermination G Pm.test sign j).logarithm l z)
    (weightEq : G'.sideWeight = c.weight) (powerEq : G'.sidePower = c.power) (joinEq : G'.epsilon = c.join)
    (constantEq : G'.constant = c.constant + 104) (bufferEq : G'.bufferPower = 8) (errorEq : G'.error = error)
    (jetEq : G'.jetOrder = N) (polylogEq : G'.polylogPower = c.polylog)
    (rooms : ∀ sign j, (G'.room sign j).domain ⊆ (solvedDetermination G Pm.test sign j).domain ∩
        heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
          (Pm.cut.room sign j).side (s₂ + η) sign)
    (classify : ∀ sign j z, z ∈ heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
          (Pm.cut.room sign j).side (s₂ + η) sign →
        (s₂ < z.re ∧ z ∈ usablePacketBand Pm.test sign j ∧ 0 < signedHeight sign z) ∨
          (j = S.context.firstBand ∧ s₂ < z.re ∧
            ∀ v ∈ uIcc 0 z.im, (z.re : ℂ) + Complex.I * (v : ℂ) ∈ G.firstBandRoom Pm.test))
    {Cg : ℝ} {T : ℕ} (Cg0 : 0 ≤ Cg) (deep : 9 ≤ T)
    (gaps : ∀ sign j z, z ∈ heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
          (Pm.cut.room sign j).side (s₂ + η) sign → ∀ l, j ≤ l →
        ‖(solvedDetermination G Pm.test sign j).background z l -
          (curveDetermination (A.test i).path (A.free_rules i) g smooth N).background z l‖ ≤ Cg * |z.im| ^ (T - 1))
    (posUsable : ∀ sign j z, z ∈ heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
          (Pm.cut.room sign j).side (s₂ + η) sign → 0 < signedHeight sign z →
        z ∈ usablePacketBand Pm.test sign j)
    (negFlip : ∀ sign j z, z ∈ heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
          (Pm.cut.room sign j).side (s₂ + η) sign → signedHeight sign z < 0 →
        j = S.context.firstBand ∧ z ∈ usablePacketBand Pm.test (!sign) j ∧
          z ∈ (solvedDetermination G Pm.test sign j).domain ∧
          ∀ s₁ s₃ : Bool, G.old Pm.test.path.freeLog s₁ S.context.firstBand =
            G.old Pm.test.path.freeLog s₃ S.context.firstBand)
    (readsG : ∀ (sign : Bool) (j : Fin m) (z : ℂ) (passed : Set (Fin m)) (join : Fin m → ℝ), s₂ + 2 * η < z.re →
        0 ≤ signedHeight sign z → (∀ i, join i ≤ c.join i) →
        (∀ p, (p = j ∨ p ∈ passed) →
          ∀ D : BandDetermination (curvePath (A.test i).path (A.free_rules i) g smooth),
          CloseOff (curveDetermination (A.test i).path (A.free_rules i) g smooth N)
            (solvedDetermination G Pm.test sign p)
            (heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign p)
              (Pm.cut.room sign p).side (s₂ + η) sign) p D →
          TrialReads D c.weight c.power join sign j z passed) →
        (z ∈ (G'.room sign j).domain ∧ signedHeight sign z ≤ (G'.room sign j).side z.re) ∧
          ∀ p ∈ passed, (G'.room sign p).good z.re + (G'.room sign p).collarWidth z.re < signedHeight sign z)
    (cJoin : c.join = Wq.maximumJoinEpsilon) (cWeight : Wq.minimumSideWeight ≤ c.weight) (cPower : c.power ≤ 6)
    (orders : Wq.jetOrder + Wq.taylorOrder ≤ N)
    (anchorBefore : (A.test i).path.anchor ≤ s₂ + 2 * η + Wq.backstep)
    (hN : order ≤ N) (hK : order ≤ R₁.taylorOrder) (M0 : 0 ≤ M)
    {Lr : ℝ} (hL : Cg + ((((N - order : ℕ) : ℝ) + ((R₁.taylorOrder - order : ℕ) : ℝ)) * max M A.commonBound +
      A.commonBound) ≤ Lr)
    (trial : ∀ (Q : FreePath F) (D : BandDetermination Q), (∀ x : ℂ, |x.im| < 1 → x ∈ D.domain) →
      Q.freeLog = (A.test i).path.freeLog → (∀ l, Q.rate l (Y.point i).re = (A.test i).path.rate l (Y.point i).re) →
      (∀ band x, x.re = (Y.point i).re → x ∈ ((A.test i).geometry.room (Y.sign i) band).domain → |x.im| < 1 →
        ∀ l, band ≤ l → ‖D.background x l - ((A.test i).geometry.determination (Y.sign i) band).background x l‖ ≤
          Lr * |x.im| ^ 8) →
      TrialReads D c.weight c.power c.join (Y.sign i) (Y.band i) (Y.point i)
        {p | ((A.test i).geometry.room (Y.sign i) p).good (Y.point i).re -
          ((A.test i).geometry.room (Y.sign i) p).collarWidth (Y.point i).re < signedHeight (Y.sign i) (Y.point i)})
    {Tc : ℕ} (TcN : Tc ≤ N) (orderTc : Wq.taylorOrder ≤ Tc) {Cc : ℝ} (Cc0 : 0 ≤ Cc)
    (upJets : ∀ sign j z, s₂ < z.re → z ∈ usablePacketBand Pm.test sign j → 0 < signedHeight sign z →
      z ∈ (solvedDetermination G Pm.test sign j).domain ∧
      ∀ l, ∀ p ≤ Wq.taylorOrder, ‖realJet p (fun w : ℝ => (solvedDetermination G Pm.test sign j).background
          ((z.re : ℂ) + Complex.I * w) l) z.im - realJet p (realTaylor Tc (fun t => (g t l : ℂ)) z.re) z.im‖ ≤
        Cc * |z.im| ^ (Tc + 1 - p))
    (upLogs : ∀ sign j z, s₂ < z.re → z ∈ usablePacketBand Pm.test sign j → 0 < signedHeight sign z → ∀ l,
      Pm.test.input z ∈ liftedTagDomain (solvedLogarithms G sign j l)
          (pathMark G.old S.context.firstBand Pm.test.path.freeLog sign j) ∧
        liftedTagValue (solvedLogarithms G sign j l) (pathMark G.old S.context.firstBand Pm.test.path.freeLog sign j)
            (Pm.test.input z) = (solvedDetermination G Pm.test sign j).logarithm l z)
    (realLogs : ∀ sign (t : ℝ), s₂ < t → ∀ l,
      liftedTagValue (solvedLogarithms G sign S.context.firstBand l)
          (pathMark G.old S.context.firstBand Pm.test.path.freeLog sign S.context.firstBand) (Pm.test.input (t : ℂ)) =
        (solvedDetermination G Pm.test sign S.context.firstBand).logarithm l (t : ℂ))
    (root : G.old Pm.test.path.freeLog true S.context.firstBand = G.old Pm.test.path.freeLog false S.context.firstBand)
    (realMark : ∀ sign (t : ℝ), lower < t →
      pathMark G.old S.context.firstBand (A.test i).path.freeLog sign Z.firstBand =
        Z.realLift (freePathInput (A.test i).path (Y.tests.reference i) t)) :
    (∃ Mb : FrameMember Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) c.power Wq Y i c.weight
      (c.constant + 104) (Cc + ((Tc - Wq.taylorOrder : ℕ) : ℝ) * M + M + 1) c.polylog error,
      Mb.test.path = Pm.test.path ∧ (∀ t, packetRealSourcePath Mb.test t = packetRealSourcePath Pm.test t) ∧
      Mb.test.geometry.commonStart = s₂ + 2 * η ∧ Mb.test.geometry.sideWeight = c.weight ∧
      ∀ sign (j : Fin m), j.val = 0 → ∀ u, (Mb.test.geometry.room sign j).lower u =
        max ((G'.room sign j).lower u) (-(1 / max (Pm.test.path.rate j u) (1 / (c.constant + 104))))) ∧
      Y.point i ∈ (G'.room (Y.sign i) (Y.band i)).domain := by
  classical
  -- the cut of the solved geometry to angular rooms
  obtain ⟨G'', cStart, cDet, cWeight', cPower', cEps, cConst, cErr, cJet, cPoly, cBuf, cRooms, cAngular, cFirst,
    cContours, cLower⟩ := exists_sideChartCut G'
  -- the times
  have lowerLt : lower < s₂ := by
    have := Pm.lower_lt
    have := Pm.start_lt
    linarith
  have startEq : G''.commonStart = s₂ + 2 * η := cStart.trans commonStart
  -- the region points are thin
  have regionThin (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
        (Pm.cut.room sign j).side (s₂ + η) sign) : |z.im| < thin := by
    rcases classify sign j z hz with ⟨-, usable, -⟩ | ⟨j0, -, segment⟩
    · exact Pm.thin_rooms sign j z ((Pm.cut_rooms sign j).2 usable.1)
    · subst j0
      have h := segment z.im right_mem_uIcc
      rw [vertical_line_eq] at h
      exact Pm.thin_rooms sign _ z ((Pm.cut_rooms sign _).2 (mem_iInter.mp h sign).2.1)
  have roomsG (sign : Bool) (j : Fin m) : (G''.room sign j).domain ⊆
      (solvedDetermination G Pm.test sign j).domain ∩
        heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
          (Pm.cut.room sign j).side (s₂ + η) sign := fun z hz => rooms sign j ((cRooms sign j).2 hz)
  have thinG (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (G''.room sign j).domain) : |z.im| < thin :=
    regionThin sign j z (roomsG sign j hz).2
  -- the actual test
  let O := Y.tests.test Wq.jetOrder i
  have anchorLe : (curvePath (A.test i).path (A.free_rules i) g smooth).anchor ≤ G''.commonStart + Wq.backstep := by
    change (A.test i).path.anchor ≤ _
    rw [startEq]
    exact anchorBefore
  have orderG : Wq.jetOrder + Wq.taylorOrder ≤ G''.jetOrder := by rw [cJet, jetEq]; exact orders
  have weightG : Wq.minimumSideWeight ≤ G''.sideWeight := by rw [cWeight', weightEq]; exact cWeight
  have epsG : ∀ j, G''.epsilon j ≤ Wq.maximumJoinEpsilon j := fun j => by rw [cEps, joinEq, cJoin]
  have stripOf (z : ℂ) (h : |z.im| < thin) : z ∈ interpolationStrip Y.tests.width := by
    change |z.im| < Y.tests.width
    linarith [Y.tests.width_positive]
  have rangeG : ∀ sign j z, z ∈ (G''.room sign j).domain → z ∈ O.domain ∧ O.value z ∈ Wq.ordinary.larger := by
    intro sign j z hz
    have strip := stripOf z (thinG sign j z hz)
    refine ⟨?_, ?_⟩
    · change z ∈ (Y.tests.test Wq.jetOrder i).domain
      rw [Y.tests.test_domain]
      exact strip
    · change (Y.tests.test Wq.jetOrder i).value z ∈ _
      rw [Y.tests.test_value]
      exact box (Y.range i strip)
  have startG : O.start ≤ G''.commonStart := by
    change (Y.tests.test Wq.jetOrder i).start ≤ _
    rw [Y.tests.test_start, startEq]
    linarith [Y.tests_started i]
  let Tt := geometryTest Wq (curvePath (A.test i).path (A.free_rules i) g smooth) O G'' anchorLe orderG weightG epsG
    rangeG startG
  -- the flag evaluation
  have inputEq : ∀ z, Tt.input z = Pm.test.input z := by
    intro z
    have values : Tt.ordinary.value = Pm.test.ordinary.value := by
      change (Y.tests.test Wq.jetOrder i).value = (Y.tests.test R.jetOrder i).value
      rw [Y.tests.test_value, Y.tests.test_value]
    simp only [PacketTest.input, values]
    rfl
  obtain ⟨ev, evLift⟩ := G.exists_solvedEvaluation bgCover logCover Pm.test Tt inputEq roomsG
    (fun sign j z l => by
      change (G''.determination sign j).background z l = _
      rw [cDet]
      exact bgEq sign j z l)
    (fun sign j z l => by
      change (G''.determination sign j).logarithm l z = _
      rw [cDet]
      exact logEq sign j z l)
    classify upLogs realLogs root
  -- the controlled backgrounds
  have controls := G.member_controls Pm
    (region := fun sign j => heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
      (Pm.cut.room sign j).side (s₂ + η) sign) (s₂ := s₂)
    (fun sign j z hz => by have := hz.1; linarith) (G' := G'')
    (fun sign j z l => by rw [cDet]; exact bgEq sign j z l) roomsG posUsable negFlip orderTc Cc0 M0
    (fun sign j z hz => (thinG sign j z hz).le.trans thinOne)
    (fun t past l a ha => by
      simp only [Hilbert16.ImplicitRoots.realJet_ofReal, Complex.norm_real, Real.norm_eq_abs]
      exact jetsG t (lowerLt.trans past) l a (by omega))
    upJets
  choose Bc hBdom hBval hBref hBconst using controls
  -- the readings at the trial point
  have beforeLower : lower < (Y.point i).re := by linarith
  obtain ⟨⟨inG', heightG'⟩, clearG'⟩ := Y.solved_reads seven i hN hK M0 beforeLower agree jetsG Cg0 deep
    (fun sign p x hx l hl => gaps sign p x hx l hl) readsG hL le_rfl trial (by linarith)
  have usableG : Y.point i ∈ usablePacketBand Tt (Y.sign i) (Y.band i) := by
    have startRoom : (G''.room (Y.sign i) (Y.band i)).start = (G'.room (Y.sign i) (Y.band i)).start := by
      rw [G''.common_start, G'.common_start, cStart]
    have started : (G''.room (Y.sign i) (Y.band i)).start < (Y.point i).re := by rw [startRoom]; exact inG'.1
    have ord := (G''.room (Y.sign i) (Y.band i)).ordered (Y.point i).re started
    have width := (G''.room (Y.sign i) (Y.band i)).side_positive (Y.point i).re started
    have sideEq := congrFun (cContours (Y.sign i) (Y.band i)).1 (Y.point i).re
    refine ⟨⟨started, ?_, ?_⟩, ?_⟩
    · change (G''.room (Y.sign i) (Y.band i)).lower (Y.point i).re < _
      rw [cLower]
      refine max_lt inG'.2.1 ?_
      split_ifs
      · have pos : 0 < max ((curvePath (A.test i).path (A.free_rules i) g smooth).rate (Y.band i) (Y.point i).re)
            (1 / G'.constant) := lt_max_of_lt_right (div_pos one_pos G'.constant_positive)
        have := Y.upward i
        have : -(1 / max ((curvePath (A.test i).path (A.free_rules i) g smooth).rate (Y.band i) (Y.point i).re)
            (1 / G'.constant)) < 0 := neg_lt_zero.mpr (div_pos one_pos pos)
        linarith
      · exact inG'.2.1
    · change _ < (G''.room (Y.sign i) (Y.band i)).upper (Y.point i).re
      linarith [ord.2.2, heightG']
    · change _ ≤ (G''.room (Y.sign i) (Y.band i)).side (Y.point i).re
      rw [sideEq]
      exact heightG'
  have clearG : ∀ p, ((A.test i).geometry.room (Y.sign i) p).good (Y.point i).re -
      ((A.test i).geometry.room (Y.sign i) p).collarWidth (Y.point i).re < signedHeight (Y.sign i) (Y.point i) →
      (Tt.geometry.room (Y.sign i) p).good (Y.point i).re +
        (Tt.geometry.room (Y.sign i) p).collarWidth (Y.point i).re < signedHeight (Y.sign i) (Y.point i) := by
    intro p over
    change (G''.room (Y.sign i) p).good _ + (G''.room (Y.sign i) p).collarWidth _ < _
    rw [(cRooms (Y.sign i) p).1, (cContours (Y.sign i) p).2]
    exact clearG' p over
  -- the real source path of the test
  have inputT (t : ℝ) : packetRealSourcePath Tt t = freePathInput (A.test i).path (Y.tests.reference i) t := by
    show Fin.append ((Y.tests.test Wq.jetOrder i).real_reference t)
        (fun j => (Complex.exp ((A.test i).path.freeLog t j)).re) =
      Fin.append (Y.tests.reference i t) (fun j => (Complex.exp ((A.test i).path.freeLog t j)).re)
    rw [Y.tests.test_reference]
  have inputP (t : ℝ) : packetRealSourcePath Pm.test t = freePathInput (A.test i).path (Y.tests.reference i) t := by
    show Fin.append ((Y.tests.test R.jetOrder i).real_reference t)
        (fun j => (Complex.exp ((A.test i).path.freeLog t j)).re) =
      Fin.append (Y.tests.reference i t) (fun j => (Complex.exp ((A.test i).path.freeLog t j)).re)
    rw [Y.tests.test_reference]
  have lateOf {t : ℝ} (past : Tt.workingAnchor - Wq.backstep < t) : lower < t := by
    change G''.commonStart + Wq.backstep - Wq.backstep < t at past
    rw [add_sub_cancel_right, startEq] at past
    linarith
  refine ⟨⟨{
    test := Tt
    evaluation := ev
    background := Bc
    ordinary := rfl
    free_log := rfl
    anchor := rfl
    rules := (curvePath_tuned tuned).follows
    marks := rfl
    real := fun l => FreePath.withReferenceBackground_log_eq
      (FreePath.entireContinuation (A.test i).path (A.free_rules i)) g smooth (mem_range_self l)
    started := by
      change Y.start i ≤ G''.commonStart
      rw [startEq]
      linarith
    before := by
      change G''.commonStart < _
      rw [startEq]
      exact beforePoint
    values := Y.curve_values (by omega) i (smooth := smooth) beforeLower agree
    usable := usableG
    clear := clearG
    constant_le := by change G''.constant ≤ _; rw [cConst, constantEq]
    power_le := by change G''.polylogPower ≤ _; rw [cPoly, polylogEq]
    buffer_le := by change G''.bufferPower ≤ 8; rw [cBuf, bufferEq]; simp
    error_le := fun u _ => by change G''.error.value u ≤ _; rw [cErr, errorEq]
    side_power := by change G''.sidePower = c.power; rw [cPower', powerEq]
    epsilon_eq := by change G''.epsilon = _; rw [cEps, joinEq, cJoin]
    angular := ⟨fun j => by change G''.epsilon j = Wq.maximumJoinEpsilon j; rw [cEps, joinEq, cJoin],
      by change G''.sideWeight = c.weight; rw [cWeight', weightEq],
      fun sign j u hu => cAngular sign j u (by rw [← G''.common_start sign j]; exact hu),
      by
        change G''.sidePower + 2 ≤ (G''.bufferPower : ℝ)
        rw [cPower', powerEq, cBuf, bufferEq]
        norm_num
        linarith,
      fun sign j hj u hu => cFirst sign j hj u (by rw [← G''.common_start sign j]; exact hu)⟩
    thin := fun sign j z hz => (thinG sign j z hz).trans_le thinWidth
    controls := fun sign j l => ⟨(hBconst sign j l).le, fun u => by rw [hBref sign j l]; rfl,
      fun z hz => ⟨by rw [hBdom sign j l]; exact hz, by rw [hBval sign j l]; rfl⟩⟩
    references := fun t past => by
      have lowerT := lateOf past
      rw [inputT t]
      exact ⟨Y.real_room i t (afterStart.trans lowerT), agree t lowerT.le⟩
    lift := evLift
    real_lift := fun sign t past => by
      have lowerT := lateOf past
      rw [evLift, inputT t]
      exact realMark sign t lowerT }, rfl, fun t => (inputT t).trans (inputP t).symm, startEq, ?_,
    fun sign j hj u => ?_⟩, inG'⟩
  · change G''.sideWeight = c.weight
    rw [cWeight', weightEq]
  · change (G''.room sign j).lower u = _
    rw [cLower, if_pos hj, constantEq]
    rfl

end SheetGraph

end Hilbert16.CleanRoom
