import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularReadLeads
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartGrowth
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GapJets
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.PathDivergence
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.RoomSolvedJets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedFarPoints
import Hilbert16.CleanRoom.Calculus.SolvedThresholds
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Far targets and gaps of the solved determinations over a sheet room

The far upward band points of a family over a sheet room are far targets over the wide branch, from one column on and
beyond one common threshold; there the gaps of the solved determinations to Taylor determinations of a higher order are
of the size of a power of the height, with one constant, as over the room of the graph.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,675–687,795–869,927–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- Beyond some column, the upward points of the usable bands of one member of a family served by the graph are far
targets over the real branch. Source: `04-calculus.tex:46–77,675–687,795–849`. -/
theorem eventually_roomFarUpward {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
    {V : Set (Space n)} {σ : G.SheetRoom} (fam : G.RoomFamily σ A) (fit : RoomBox σ Q V) {far : RateThreshold m} (common : CommonFar A far)
    {Φ : ι → Bool → Fin m → ℂ → Prop} {distance : ℝ}
    (solved : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      ChartTarget σ.oldFree A far i z → (A.test i).workingAnchor + distance ≤ z.re →
      BranchColumn W.chart G.room G.wide V (A.test i) z.re →
      packetRealSourcePath (A.test i) z.re ∈ σ.realDomain → Φ i sign j z) (i : ι) :
    ∃ s₂ : ℝ, ∀ sign j z, s₂ < z.re → z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      Φ i sign j z := by
  obtain ⟨farP, commonP, points⟩ := fam.exists_points fit
  obtain ⟨s₁, beyond⟩ := exists_beyond_of_eventually ((common.eventually_ready i).and
    ((commonP.eventually_ready i).and (eventually_rateReady A A.threshold i)))
  refine ⟨max s₁ ((A.test i).workingAnchor + distance), fun sign j z late usable upward => ?_⟩
  obtain ⟨readyFar, readyP, rate⟩ := beyond z.re ((le_max_left _ _).trans_lt late)
  have farther : (A.test i).workingAnchor + distance ≤ z.re := ((le_max_right _ _).trans_lt late).le
  have cut : (A.test i).workingAnchor - Q.backstep < z.re := (A.test i).cut_lt_re_of_mem_room usable.1
  have range : Blueprint.complexify ((A.test i).ordinary.real_reference z.re) ∈ Q.ordinary.larger := by
    have h := (A.test i).room_ordinary_range
      ((A.test i).root_ray_of_cut_lt S.context.firstBand S.context.firstBand_zero sign cut)
    rw [(A.test i).ordinary.real_agreement z.re h.1] at h
    exact h.2
  have point := points far (distance + Q.backstep) i sign j z usable upward readyP readyFar (by linarith) range
  exact solved i sign j z usable upward ⟨⟨cut.le, rate, readyFar⟩, range, fam.free i z.re cut.le⟩ farther point.column
    point.inside

/-- Beyond one common threshold, the upward points of the usable bands of a family served by the graph are far
targets over the real branch. Source: `04-calculus.tex:46–77,675–687,795–849`. -/
theorem roomFarUpward_threshold {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
    {V : Set (Space n)} {σ : G.SheetRoom} (fam : G.RoomFamily σ A) (fit : RoomBox σ Q V) {far : RateThreshold m} (common : CommonFar A far)
    {Φ : ι → Bool → Fin m → ℂ → Prop} {distance : ℝ}
    (solved : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      ChartTarget σ.oldFree A far i z → (A.test i).workingAnchor + distance ≤ z.re →
      BranchColumn W.chart G.room G.wide V (A.test i) z.re →
      packetRealSourcePath (A.test i) z.re ∈ σ.realDomain → Φ i sign j z) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i sign j z, H.Ready (A.test i).path z.re →
      (A.test i).workingAnchor + distance ≤ z.re →
      z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → Φ i sign j z := by
  obtain ⟨farP, commonP, points⟩ := fam.exists_points fit
  refine ⟨⟨far.comparisons ++ (farP.comparisons ++ (rateGapPart A.threshold).comparisons)⟩,
    common.append (commonP.append (commonFar_rateGapPart A A.threshold)),
    fun i sign j z ready farther usable upward => ?_⟩
  obtain ⟨readyFar, ready'⟩ := (RateThreshold.ready_append far
    ⟨farP.comparisons ++ (rateGapPart A.threshold).comparisons⟩).mp ready
  obtain ⟨readyP, readyRG⟩ := (RateThreshold.ready_append farP (rateGapPart A.threshold)).mp ready'
  have cut : (A.test i).workingAnchor - Q.backstep < z.re := (A.test i).cut_lt_re_of_mem_room usable.1
  have range : Blueprint.complexify ((A.test i).ordinary.real_reference z.re) ∈ Q.ordinary.larger := by
    have h := (A.test i).room_ordinary_range
      ((A.test i).root_ray_of_cut_lt S.context.firstBand S.context.firstBand_zero sign cut)
    rw [(A.test i).ordinary.real_agreement z.re h.1] at h
    exact h.2
  have point := points far (distance + Q.backstep) i sign j z usable upward readyP readyFar (by linarith) range
  exact solved i sign j z usable upward ⟨⟨cut.le, rateGapPart_ready readyRG, readyFar⟩, range, fam.free i z.re cut.le⟩
    farther point.column point.inside

/-- The gaps of the solved determinations to Taylor determinations of a higher order at the far upward band points of
the families which the graph serves over real points of `V`, after the side weight, the joins, the orders and the
backstep of the family. Source: `04-calculus.tex:46–77,795–869,927–1004`. -/
def RoomSolvedGapsIn (σ : G.SheetRoom) (Qold : PacketRequest m (n + q) k (Fin.append b u)) (keep K : ℕ) (β : ℝ)
    (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) : Prop :=
      ∀ {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι),
        side ≤ Q.minimumSideWeight → (∀ j, Q.maximumJoinEpsilon j ≤ join j) →
        (∀ j, 4 * Q.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j) → jets ≤ Q.jetOrder → jets ≤ Q.taylorOrder →
        Q.backstep ≤ β → Q.backstep < Qold.backstep → G.RoomFamily σ A → SlowForward A →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - Q.backstep)) →
        (∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u) →
        RoomBox σ Q V →
        (∃ D : ℝ, 0 ≤ D ∧ ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → ∀ e, 0 < e → e ≤ K → ∀ l,
          ‖realJet e (fun w : ℝ => (A.test i).ordinary.value ((z.re : ℂ) + Complex.I * w) l) z.im -
            realJet e (realTaylor (higherOrder keep K) (fun t => ((A.test i).ordinary.real_reference t l : ℂ)) z.re)
              z.im‖ ≤ D * |z.im| ^ (higherPower keep K + 1)) →
        ∀ {N : ℕ} {M : ℝ}, Qold.taylorOrder ≤ N → 2 ≤ Qold.taylorOrder → 0 ≤ M →
        ∀ D₀ : ∀ i, BandDetermination (A.test i).path,
        (∀ i z l, (D₀ i).background z l =
          realTaylor N (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re z.im) →
        ∃ (far : RateThreshold m) (Cg Kg distance : ℝ), CommonFar A far ∧ 0 ≤ Cg ∧ 0 < Kg ∧ 0 ≤ distance ∧
          ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            ChartTarget σ.oldFree A far i z → (A.test i).workingAnchor + distance ≤ z.re →
            BranchColumn W.chart G.room G.wide V (A.test i) z.re →
            packetRealSourcePath (A.test i) z.re ∈ σ.realDomain →
            (∀ e, Qold.taylorOrder < e → e ≤ N → ∀ l,
              ‖realJet e (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re‖ ≤ M) →
            z ∈ (solvedDetermination G (A.test i) sign j).domain ∧
              (j.val = 0 → ((z.re : ℝ) : ℂ) ∈ (solvedDetermination G (A.test i) sign j).domain ∧
                (∀ s₁ s₂ : Bool, G.old (A.test i).path.freeLog s₁ S.context.firstBand =
                  G.old (A.test i).path.freeLog s₂ S.context.firstBand) ∧
                ∀ l, (A.test i).input ((z.re : ℝ) : ℂ) ∈ liftedTagDomain (solvedLogarithms G sign j l)
                    (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ∧
                  liftedTagValue (solvedLogarithms G sign j l)
                      (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j)
                      ((A.test i).input ((z.re : ℝ) : ℂ)) =
                    (solvedDetermination G (A.test i) sign j).logarithm l ((z.re : ℝ) : ℂ)) ∧ |z.im| ≤ 1 ∧
              (∀ l, ∀ r ≤ 2, ‖iteratedDeriv r (backgroundGap (solvedDetermination G (A.test i) sign j) (D₀ i) z.re l)
                z.im‖ ≤ Cg * |z.im| ^ (Qold.taylorOrder - 1)) ∧
              (∀ l, (A.test i).input z ∈ liftedTagDomain (solvedLogarithms G sign j l)
                  (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ∧
                liftedTagValue (solvedLogarithms G sign j l)
                    (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z) =
                  (solvedDetermination G (A.test i) sign j).logarithm l z) ∧
              (∀ l, ∀ p ≤ min K Qold.taylorOrder,
                ‖realJet p (fun w : ℝ => (solvedDetermination G (A.test i) sign j).background
                    ((z.re : ℂ) + Complex.I * w) l) z.im -
                  realJet p (realTaylor Qold.taylorOrder (fun t => ((A.test i).path.referenceBackground t l : ℂ))
                    z.re) z.im‖ ≤ Cg * |z.im| ^ (Qold.taylorOrder + 1 - p)) ∧
              (j.val = 0 → ∀ s₁ : Bool, G.old (A.test i).path.freeLog s₁ S.context.firstBand = G.tag) ∧
              ∀ r : RepresentativeAt (solvedLogarithms G sign j j)
                  (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z),
                GrowthAt F ((solvedLogarithms G sign j j).value r.representative) ((A.test i).input z) j Kg
                  ((A.test i).path.referenceLog j z.re)

/-- The gaps of the solved determinations as in `RoomSolvedGapsIn`, read from a lead past the cuts of the members, the
lead fixed with the old request before the family and before the backstep of its request. This is the one premise of
the service of a sheet room on the lead (the fixed length loss at the start of a path).
Source: `03-separation.tex:461–482,1380–1389`; `04-calculus.tex:46–77,795–869,927–1004`. -/
def RoomSolvedGapsLed (σ : G.SheetRoom) (Qold : PacketRequest m (n + q) k (Fin.append b u)) (keep K : ℕ) (β : ℝ)
    (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) (lead : ℝ) : Prop :=
      ∀ {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι),
        side ≤ Q.minimumSideWeight → (∀ j, Q.maximumJoinEpsilon j ≤ join j) →
        (∀ j, 4 * Q.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j) → jets ≤ Q.jetOrder → jets ≤ Q.taylorOrder →
        Q.backstep ≤ β → Q.backstep < Qold.backstep → G.RoomFamily σ A → SlowForward A →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - Q.backstep)) →
        (∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u) →
        RoomBox σ Q V →
        (∃ D : ℝ, 0 ≤ D ∧ ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → ∀ e, 0 < e → e ≤ K → ∀ l,
          ‖realJet e (fun w : ℝ => (A.test i).ordinary.value ((z.re : ℂ) + Complex.I * w) l) z.im -
            realJet e (realTaylor (higherOrder keep K) (fun t => ((A.test i).ordinary.real_reference t l : ℂ)) z.re)
              z.im‖ ≤ D * |z.im| ^ (higherPower keep K + 1)) →
        ∀ {N : ℕ} {M : ℝ}, Qold.taylorOrder ≤ N → 2 ≤ Qold.taylorOrder → 0 ≤ M →
        ∀ D₀ : ∀ i, BandDetermination (A.test i).path,
        (∀ i z l, (D₀ i).background z l =
          realTaylor N (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re z.im) →
        ∃ (far : RateThreshold m) (Cg Kg : ℝ), CommonFar A far ∧ 0 ≤ Cg ∧ 0 < Kg ∧
          ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            ChartTarget σ.oldFree A far i z → (A.test i).workingAnchor - Q.backstep + lead ≤ z.re →
            BranchColumn W.chart G.room G.wide V (A.test i) z.re →
            packetRealSourcePath (A.test i) z.re ∈ σ.realDomain →
            (∀ e, Qold.taylorOrder < e → e ≤ N → ∀ l,
              ‖realJet e (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re‖ ≤ M) →
            z ∈ (solvedDetermination G (A.test i) sign j).domain ∧
              (j.val = 0 → ((z.re : ℝ) : ℂ) ∈ (solvedDetermination G (A.test i) sign j).domain ∧
                (∀ s₁ s₂ : Bool, G.old (A.test i).path.freeLog s₁ S.context.firstBand =
                  G.old (A.test i).path.freeLog s₂ S.context.firstBand) ∧
                ∀ l, (A.test i).input ((z.re : ℝ) : ℂ) ∈ liftedTagDomain (solvedLogarithms G sign j l)
                    (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ∧
                  liftedTagValue (solvedLogarithms G sign j l)
                      (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j)
                      ((A.test i).input ((z.re : ℝ) : ℂ)) =
                    (solvedDetermination G (A.test i) sign j).logarithm l ((z.re : ℝ) : ℂ)) ∧ |z.im| ≤ 1 ∧
              (∀ l, ∀ r ≤ 2, ‖iteratedDeriv r (backgroundGap (solvedDetermination G (A.test i) sign j) (D₀ i) z.re l)
                z.im‖ ≤ Cg * |z.im| ^ (Qold.taylorOrder - 1)) ∧
              (∀ l, (A.test i).input z ∈ liftedTagDomain (solvedLogarithms G sign j l)
                  (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ∧
                liftedTagValue (solvedLogarithms G sign j l)
                    (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z) =
                  (solvedDetermination G (A.test i) sign j).logarithm l z) ∧
              (∀ l, ∀ p ≤ min K Qold.taylorOrder,
                ‖realJet p (fun w : ℝ => (solvedDetermination G (A.test i) sign j).background
                    ((z.re : ℂ) + Complex.I * w) l) z.im -
                  realJet p (realTaylor Qold.taylorOrder (fun t => ((A.test i).path.referenceBackground t l : ℂ))
                    z.re) z.im‖ ≤ Cg * |z.im| ^ (Qold.taylorOrder + 1 - p)) ∧
              (j.val = 0 → ∀ s₁ : Bool, G.old (A.test i).path.freeLog s₁ S.context.firstBand = G.tag) ∧
              ∀ r : RepresentativeAt (solvedLogarithms G sign j j)
                  (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z),
                GrowthAt F ((solvedLogarithms G sign j j).value r.representative) ((A.test i).input z) j Kg
                  ((A.test i).path.referenceLog j z.re)

/-- A lead fixed before the family gives the distance chosen with the family. -/
theorem RoomSolvedGapsLed.gapsIn {σ : G.SheetRoom} {Qold : PacketRequest m (n + q) k (Fin.append b u)} {keep K : ℕ}
    {β : ℝ} {V : Set (Space n)} {side : ℝ} {join : Fin m → ℝ} {jets : ℕ} {lead : ℝ}
    (h : G.RoomSolvedGapsLed σ Qold keep K β V side join jets lead) (lead0 : 0 ≤ lead) :
    G.RoomSolvedGapsIn σ Qold keep K β V side join jets := by
  intro Q ι A hside hjoin hjoinOld hjet htaylor hback hshort fam slowA explicit floor fit ordJets N M TN twoT M0 D₀ hD₀
  obtain ⟨far, Cg, Kg, common, Cg0, Kg0, gaps⟩ :=
    h A hside hjoin hjoinOld hjet htaylor hback hshort fam slowA explicit floor fit ordJets TN twoT M0 D₀ hD₀
  exact ⟨far, Cg, Kg, lead, common, Cg0, Kg0, lead0, fun i sign j z usable upward target farther =>
    gaps i sign j z usable upward target (by linarith [Q.backstep_positive])⟩

/-- The lead of the solved gaps over the old service, in the form of `exists_roomSolvedGaps`: a ceiling of the joins,
and for every old request below the ceilings of the old service one lead fixed with its class, from which on the gaps
hold for every request which agrees with it before the ceiling of its angles and has its angles at most those of the old
request, at every backstep. Source: `03-separation.tex:191–204,461–482,1380–1389`; `04-calculus.tex:46–77,795–869`. -/
def RoomSolvedGapsLeads (σ : G.SheetRoom) (keep K : ℕ) (held : Finset (Fin m)) : Prop :=
  ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧ ∀ (Qold : PacketRequest m (n + q) k (Fin.append b u)) {ord : ℕ},
    G.order ≤ ord → Qold.jetOrder ≤ ord → Qold.taylorOrder ≤ ord → ord ≤ keep + 1 →
    (∀ j, Qold.maximumJoinEpsilon j ≤ G.serve.ceiling ord j) →
    ∃ lead : ℝ, 0 ≤ lead ∧ ∀ Q : PacketRequest m (n + q) k (Fin.append b u), Qold.SameBeforeCeiling Q →
      (∀ j, Q.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j) → ∀ (β : ℝ) {ceiling : Fin m → ℝ},
      (∀ j, 0 < ceiling j) → (∀ j, 4 * ceiling j ≤ cap j) →
      ∃ (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
        (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧
        G.RoomSolvedGapsLed σ Q keep K β V side join jets lead

/-- The lead of the solved gaps over an old service of one room with one ceiling, in the form of
`exists_oneRoomSolvedGaps`: one ceiling of the joins fixed before the orders, the ceiling of the request without
derivatives, below which every selected join serves every later order; for each bound of the orders one neighbourhood,
and for every old request below the ceiling of the old service one lead fixed with its class, from which on the gaps hold
for every request which agrees with it before the ceiling of its angles and has its angles at most those of the old
request, at every backstep.
Source: `03-separation.tex:91–94,200–202,461–482,1380–1389`; `04-calculus.tex:46–77,423–427,795–869`. -/
def OneRoomGapsLeads (σ : G.SheetRoom) (ceilingOld : Fin m → ℝ) (roomC : Set (ComplexSpace (n + q)))
    (held : Finset (Fin m)) : Prop :=
  ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧
  ∀ T : ℕ, ∃ V : Set (Space n), IsOpen V ∧ b ∈ V ∧ ∀ keep K : ℕ, 2 ≤ K → keep ≤ T → K ≤ T →
    ∀ {ord : ℕ}, G.order ≤ ord → ord ≤ keep + 1 → ∃ jets : ℕ,
    ∀ Qold : PacketRequest m (n + q) k (Fin.append b u), roomC ⊆ Qold.ordinary.larger → Qold.jetOrder ≤ ord →
    (∀ j, Qold.maximumJoinEpsilon j ≤ ceilingOld j) → Qold.taylorOrder ≤ ord →
    ∃ lead : ℝ, 0 ≤ lead ∧ ∀ Q : PacketRequest m (n + q) k (Fin.append b u), Qold.SameBeforeCeiling Q →
      (∀ j, Q.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j) → ∀ (β : ℝ) {ceiling : Fin m → ℝ},
      (∀ j, 0 < ceiling j) → (∀ j, 4 * ceiling j ≤ cap j) →
      ∃ (side : ℝ) (join : Fin m → ℝ), (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧
        G.RoomSolvedGapsLed σ Q keep K β V side join jets lead

/-- The gaps of the solved determinations from their jets, a lead past the cuts fixed before the family.
Source: `04-calculus.tex:46–77,795–869,927–1004`. -/
theorem exists_roomSolvedGaps_at (σ : G.SheetRoom) (Qold : PacketRequest m (n + q) k (Fin.append b u)) (keep K : ℕ)
    (two : 2 ≤ K) (β : ℝ) {V : Set (Space n)} {side : ℝ} {join : Fin m → ℝ} {jets : ℕ} {lead : ℝ}
    (solved : G.RoomSolvedJetsIn σ Qold keep K β V side join jets lead) :
    G.RoomSolvedGapsLed σ Qold keep K β V side join jets lead := by
  intro Q ι A hside hjoin hjoinOld hjet htaylor hback hshort fam slowA explicit floor fit ordJets N M TN twoT M0 D₀ hD₀
  obtain ⟨far₁, bound, Kg, common₁, Kg0, jetsAt⟩ :=
    solved A hside hjoin hjoinOld hjet htaylor hback hshort fam slowA explicit floor fit ordJets
  let c₀ := A.commonBound
  have shrink : Tendsto (fun t : ℝ => c₀ ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (c₀ ^ 2)
  obtain ⟨U, low⟩ := eventually_atTop.mp (shrink.eventually (eventually_le_nhds one_pos))
  obtain ⟨farU, commonU, late⟩ := exists_commonFar_clock A U
  set T := Qold.taylorOrder with hT
  let bound' : ℝ := max bound 0
  have bound'0 : 0 ≤ bound' := le_max_right _ _
  refine ⟨⟨far₁.comparisons ++ farU.comparisons⟩, bound' + ((N - T : ℕ) : ℝ) * M, Kg, common₁.append commonU,
    add_nonneg bound'0 (mul_nonneg (Nat.cast_nonneg _) M0), Kg0,
    fun i sign j z usable upward target farther column inside refJets => ?_⟩
  obtain ⟨ready₁, readyU⟩ := (RateThreshold.ready_append far₁ farU).mp target.1.2.2
  have target₁ : ChartTarget σ.oldFree A far₁ i z :=
    chartTarget_weaken target fun e he => List.mem_append_left _ he
  obtain ⟨covered, realCovered, close, logsAt, tagAt, growthAt⟩ :=
    jetsAt i sign j z usable upward target₁ farther column inside
  have cut : (A.test i).workingAnchor - Q.backstep < z.re := (A.test i).cut_lt_re_of_mem_room usable.1
  have height : |z.im| ≤ 1 := (roomHeight_le A usable.1).trans (low _ (late i z.re cut readyU))
  have CgBig : bound ≤ bound' + ((N - T : ℕ) : ℝ) * M :=
    (le_max_left _ _).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) M0))
  refine ⟨covered, realCovered, height, fun l r hr => ?_, logsAt, fun l p hp =>
    (close l p hp).trans (mul_le_mul_of_nonneg_right CgBig (pow_nonneg (abs_nonneg _) _)), tagAt, growthAt⟩
  have insideLine : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ (solvedDetermination G (A.test i) sign j).domain := by
    rw [vertical_line_eq]
    exact covered
  have vertical (w : ℝ) : (D₀ i).background ((z.re : ℂ) + Complex.I * (w : ℂ)) l =
      realTaylor N (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re w := by
    rw [hD₀]
    simp
  have closeLe : ∀ p ≤ 2, ‖realJet p (fun w : ℝ => (solvedDetermination G (A.test i) sign j).background
      ((z.re : ℂ) + Complex.I * (w : ℂ)) l) z.im -
        realJet p (realTaylor T (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re) z.im‖ ≤
        bound' * |z.im| ^ (T + 1 - p) := fun p hp =>
    (close l p (le_min (hp.trans two) (hp.trans twoT))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) _))
  exact backgroundGap_jets_le twoT insideLine vertical TN height bound'0 M0 (fun e lo hi => refJets e lo hi l) closeLe
    r hr

/-- The gaps of the solved determinations to Taylor determinations of a higher order, at the far upward band points
of a family which the graph serves, with one lead for the class of every old request: the lead of the solved gaps over
the old service. Source: `03-separation.tex:191–204,461–482,1380–1389`; `04-calculus.tex:46–77,795–869,927–1004`. -/
theorem exists_roomSolvedGaps (σ : G.SheetRoom) (weight0 : 0 ≤ weight) (leads : ∀ c, ChartReadLeads (S.tuple.core c) W.chart G.power G.old)
    (grow : FrameGrowth W.chart G.old G.order G.power)
    (keep K : ℕ) (two : 2 ≤ K) (held : Finset (Fin m)) : G.RoomSolvedGapsLeads σ keep K held := by
  unfold RoomSolvedGapsLeads
  obtain ⟨cap, cap0, solvedAll⟩ := G.exists_roomSolvedJets σ weight0 leads grow keep K held
  refine ⟨cap, cap0, fun Qold {ord} raised jetOld taylorOld orders cappedQ => ?_⟩
  obtain ⟨lead, lead0, solvedLed⟩ := solvedAll Qold raised jetOld taylorOld orders cappedQ
  refine ⟨lead, lead0, fun Q same below β ceiling ceiling0 capped => ?_⟩
  obtain ⟨V, side, join, jets, openV, inV, join0, solved⟩ := solvedLed Q same below β ceiling0 capped
  exact ⟨V, side, join, jets, openV, inV, join0, G.exists_roomSolvedGaps_at σ Q keep K two β solved⟩

/-- Over a square read in one room up to each order, an old chart which serves every request in one neighbourhood with
the starts of the trials and has one floor of its ceilings, and angular laws of one room, the gaps of the solved
determinations have their leads over the old service of one ceiling: one cap of the join ceilings fixed before the
orders; for each bound of the orders one neighbourhood for every old request below the floor whose ordinary room
contains a fixed room and every higher order up to the bound, with one lead for every request of the class of an old
request with angles at most its own and every backstep.
Source: `03-separation.tex:91–94,191–204`; `04-calculus.tex:46–77,423–427,795–869,927–1004`. -/
theorem exists_oneRoomSolvedGaps (σ : G.SheetRoom) (weight0 : 0 ≤ weight) (oneRoom : X.square.OneRoomReads)
    {near₀ : Set (ComplexSpace (n + q))}
    (serves : OrderJetCeilings (JointGrowth.ServesStartsLed W.chart G.old G.order G.power near₀))
    (opened₀ : IsOpen near₀)
    (inside₀ : complexify (Fin.append b u) ∈ near₀) (leads : ∀ c, RoomReadLeads (S.tuple.core c) W.chart G.power G.old)
    {roomC : Set (ComplexSpace (n + q))} (openRoom : IsOpen roomC) (inRoom : complexify (Fin.append b u) ∈ roomC)
    (held : Finset (Fin m)) {ceilingOld : Fin m → ℝ} (ceilingOld0 : ∀ j, 0 < ceilingOld j)
    (floorServes : ∀ T : ℕ, ∃ jets : ℕ, ∀ Wf : PacketRequest m (n + q) k (Fin.append b u), Wf.jetOrder ≤ T →
      Wf.taylorOrder ≤ T → (∀ j, Wf.maximumJoinEpsilon j ≤ ceilingOld j) →
      JointGrowth.ServesStartsLed W.chart G.old G.order G.power near₀ jets Wf) :
    G.OneRoomGapsLeads σ ceilingOld roomC held := by
  unfold OneRoomGapsLeads
  obtain ⟨cap, cap0, solvedAll⟩ := G.exists_oneRoomSolvedJets σ weight0 oneRoom serves opened₀ inside₀ leads openRoom
    inRoom held ceilingOld0 floorServes
  refine ⟨cap, cap0, fun T => ?_⟩
  obtain ⟨V, openV, inV, solvedT⟩ := solvedAll T
  refine ⟨V, openV, inV, fun keep K two keepT KT {ord} raised orders => ?_⟩
  obtain ⟨jets, solvedO⟩ := solvedT keep K keepT KT raised orders
  refine ⟨jets, fun Qold inside jetOld cappedQ taylorOld => ?_⟩
  obtain ⟨lead, lead0, solvedLed⟩ :=
    solvedO Qold inside jetOld cappedQ taylorOld
  refine ⟨lead, lead0, fun Q same belowQ β ceiling ceiling0 capped => ?_⟩
  obtain ⟨side, join, join0, solved⟩ := solvedLed Q same belowQ β ceiling0 capped
  exact ⟨side, join, join0, G.exists_roomSolvedGaps_at σ Q keep K two β solved⟩
end SheetGraph

#print axioms SheetGraph.RoomSolvedGapsLed.gapsIn
#print axioms SheetGraph.eventually_roomFarUpward
#print axioms SheetGraph.roomFarUpward_threshold
#print axioms SheetGraph.exists_roomSolvedGaps_at
#print axioms SheetGraph.exists_roomSolvedGaps
#print axioms SheetGraph.exists_oneRoomSolvedGaps

end Hilbert16.CleanRoom
