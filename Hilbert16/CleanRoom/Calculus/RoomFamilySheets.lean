import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularReadLeads
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.BroadTaylorFit
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FamilySheets
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.FreeColumnAllOrders
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RecordedSheets
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.SheetSeams
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TubeRootWith
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.RequestRooms.AngularRooms
/-! # The recorded sheets of a tuned family over a real source set

The recorded sheet at a far target of a tuned family comes from the contracted root of the equations of the square at
the branch of the square itself; no room of the system is read. So the recorded sheets, their bounds and their seams
exist over any real source set on which the real determination of the wide frame is one tag, in particular over the
whole wide room. A sheet point of a room of the system is a sheet point of its source.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,223–241,663–709,825–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open Hilbert16.OneRateLayers.PathSupply Hilbert16.ExponentialMonomial
open scoped Topology ContDiff

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- A far target of a band above the real ray, whose column lies on the real branch of a core square, over a real
source set. Source: `04-calculus.tex:46–77,675–687,795–849`. -/
structure RoomSheetPoint (src : Set (Space (n + k))) {S₀ : CoreSquare P}
    (D : PacketCore Tag F (n + q) (Fin.append b u)) (room : CoreRoom S₀) (B : RealOrdinaryBranch room.problem)
    (V : Set (Space n)) {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι)
    (far : RateThreshold m) (distance : ℝ) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) : Prop where
  usable : z ∈ usablePacketBand (A.test i) sign j
  upward : 0 < signedHeight sign z
  ready : far.Ready (A.test i).path z.re
  farther : (A.test i).workingAnchor - Q.backstep + distance ≤ z.re
  column : BranchColumn D room B V (A.test i) z.re
  inside : packetRealSourcePath (A.test i) z.re ∈ src

theorem RoomSheetPoint.weaken {src : Set (Space (n + k))} {S₀ : CoreSquare P}
    {D : PacketCore Tag F (n + q) (Fin.append b u)} {room : CoreRoom S₀} {B : RealOrdinaryBranch room.problem}
    {V V' : Set (Space n)} {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
    {far far' : RateThreshold m} {distance distance' : ℝ} {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (h : RoomSheetPoint src D room B V A far distance i sign j z) (sub : V ⊆ V')
    (less : ∀ e ∈ far'.comparisons, e ∈ far.comparisons) (nearer : distance' ≤ distance) :
    RoomSheetPoint src D room B V' A far' distance' i sign j z :=
  ⟨h.usable, h.upward, fun e he => h.ready e (less e he), (add_le_add le_rfl nearer).trans h.farther,
    ⟨sub h.column.near, h.column.source, h.column.frame⟩, h.inside⟩

/-- A sheet point of a room of the system is a sheet point of its source. -/
theorem SheetPoint.toRoom {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S} {S₀ : CoreSquare P}
    {D : PacketCore Tag F (n + q) (Fin.append b u)} {room : CoreRoom S₀} {B : RealOrdinaryBranch room.problem}
    {V : Set (Space n)} {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
    {far : RateThreshold m} {distance : ℝ} {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (h : SheetPoint R D room B V A far i sign j z) (farther : (A.test i).workingAnchor - Q.backstep + distance ≤ z.re) :
    RoomSheetPoint R.problem.sourceDomain D room B V A far distance i sign j z :=
  ⟨h.usable, h.upward, h.ready, farther, h.column, h.inside⟩

theorem TubeRootWith.weaken {S : RealSquarePacketSystem P} {branch : Space (n + k) → Space q}
    {linearization : Space q ≃L[ℝ] Space q} {W : PacketRequest m n k b} {test : PacketTest F n b W} {sign : Bool}
    {band : Fin m} {z : ℂ} {mark : Tag} {N broad : ℕ} {broadRadius C C' : ℝ}
    {value : ComplexSpace (n + k) → ComplexSpace q}
    (h : TubeRootWith S branch linearization test sign band z mark N broad broadRadius C value) (le : C ≤ C') :
    TubeRootWith S branch linearization test sign band z mark N broad broadRadius C' value := by
  obtain ⟨E, jacobian, trial, residual, root, chart, source, ball_, linear, real, reference, anchor, height, radius,
    small, germ, fixed, wide⟩ := h
  exact ⟨E, jacobian, trial, residual, root, chart, source, ball_, linear, real, reference, anchor, height,
    radius.trans le, small.trans le, germ, fixed, wide⟩

/-- The recorded sheets of a family at its far targets over a real source set: at each target the contracted root of the broad tube is
recorded at the mark of the path, and all recorded sheets with this mark have common derivative bounds, decay in the
free directions, and seams against the next band and against the limiting root.
Source: `04-calculus.tex:663–709,825–1004`. -/
structure RoomFamilySheets (S : RealSquarePacketSystem P) (src : Set (Space (n + k))) {S₀ : CoreSquare P} (D : PacketCore Tag F (n + q) (Fin.append b u)) (room : CoreRoom S₀)
    (B : RealOrdinaryBranch room.problem) (Y : CentreScheme F n q) (old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag)
    (tag : Tag) (V : Set (Space n)) {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι)
    (weight₀ power₀ : ℝ) (N broad M : ℕ) (ρ broadRadius C p lead : ℝ) : Prop where
  root : ∃ far : RateThreshold m, CommonFar A far ∧
    ∀ i sign j z, RoomSheetPoint src D room B V A far lead i sign j z →
    (∀ sign, old (A.test i).path.freeLog sign S.context.firstBand = tag) ∧
    (∀ a ≤ N, ∀ l, ‖realJet a (fun s => (B.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re‖ ≤ C) ∧
    ∃ sheet : TestedSheet P sign j ((A.test i).input z),
      RecordedSheet S Y (pathRule S old tag weight₀ power₀) sign j
        (pathMark old S.context.firstBand (A.test i).path.freeLog sign j) sheet ∧
      TubeRootWith S B.value (squareRealLinearization P) (A.test i) sign j z (old (A.test i).path.freeLog sign j) N broad
        broadRadius C sheet.graph
  bounds : ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
    ∀ i sign j z, RoomSheetPoint src D room B V A far lead i sign j z → ∀ sheet : TestedSheet P sign j ((A.test i).input z),
      RecordedSheet S Y (pathRule S old tag weight₀ power₀) sign j
        (pathMark old S.context.firstBand (A.test i).path.freeLog sign j) sheet →
      SheetBounds sheet M C weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) ∧
      (((A.test i).geometry.room sign j).good z.re - ((A.test i).geometry.room sign j).collarWidth z.re <
          signedHeight sign z →
        ∀ f : RepresentativeAt (S.context.logarithm sign j j) (old (A.test i).path.freeLog sign j)
            (ordinaryGraphInput ((A.test i).input z) (sheet.graph ((A.test i).input z))),
          (∀ h : j.val + 1 < m, ∀ sheet' : TestedSheet P sign ⟨j.val + 1, h⟩ ((A.test i).input z),
            RecordedSheet S Y (pathRule S old tag weight₀ power₀) sign ⟨j.val + 1, h⟩
              (pathMark old S.context.firstBand (A.test i).path.freeLog sign ⟨j.val + 1, h⟩) sheet' →
            ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ M →
              ‖complexVectorJet word sheet.graph ((A.test i).input z) -
                complexVectorJet word sheet'.graph ((A.test i).input z)‖ ≤
                  min (C * Real.exp (-p * (Complex.exp f.value).re))
                    (ε * Real.exp (-weight * (A.test i).path.referenceLog j z.re))) ∧
          (j.val + 1 = m → ∀ v : ComplexSpace (n + k) → ComplexSpace q,
            ContDiffAt ℝ (⊤ : ℕ∞) v ((A.test i).input z) →
            (∀ᶠ w in 𝓝 ((A.test i).input z), limitField P (ordinaryGraphInput w (v w)) = 0) →
            (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput ((A.test i).input z) (v ((A.test i).input z))) ∈
              ball (Blueprint.complexify (Fin.append b u)) ρ →
            ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ M →
              ‖complexVectorJet word sheet.graph ((A.test i).input z) -
                complexVectorJet word v ((A.test i).input z)‖ ≤ C * Real.exp (-p * (Complex.exp f.value).re)) ∧
          (Fin q → 0 ≤ (Complex.exp f.value).re))

/-- The recorded sheets of the tuned families over real points of `V` and a real source set, after the side weight, the
join ceilings, the orders and the backstep of the family.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,223–241,663–709,825–1004`. -/
def RoomFamilySheetsIn {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem) (Y : CentreScheme F n q)
    (old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (src : Set (Space (n + k))) (tag : Tag) (weight₀ power₀ outer β : ℝ)
    (N broad M : ℕ) (ρ : ℝ) (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) (lead : ℝ) : Prop :=
      ∀ {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι),
        side ≤ Q.minimumSideWeight → (∀ j, Q.maximumJoinEpsilon j ≤ join j) → jets ≤ Q.jetOrder →
        jets ≤ Q.taylorOrder → Q.backstep ≤ β → A.InAngularRooms → (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - Q.backstep)) → SlowForward A →
        (∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u) →
        Nonempty (OrdinaryTaylorControl A Q.taylorOrder) → (∀ i, (A.test i).geometry.sidePower ≤ outer) →
        ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
          RoomFamilySheets S src W.chart room B Y old tag V A weight₀ power₀ N broad M ρ broadRadius C p lead

/-- Take the recorded sheets and their common estimates on a chosen reading
family. Source: `04-calculus.tex:825–1004`. -/
theorem exists_roomFamilySheetsForFamily {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {J : ℕ} {Y : CentreScheme F n q}
    (scheme : SchemeOf room B Y) {broad N : ℕ} (low : J + 3 ≤ broad) (mid : broad < N)
    {weight₀ power₀ outer : ℝ} {M : ℕ} (src : Set (Space (n + k)))
    {tag : Tag} (tagged : ∀ y ∈ src, W.chart.realLift (realOrdinaryGraphInput y (B.value y)) = tag)
    {V₁ V₂ : Set (Space n)} {ρ lead₁ lead₂ : ℝ}
    {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι)
    (weight : weight₀ ≤ Q.minimumSideWeight) (powers : ∀ i, (A.test i).geometry.sidePower ≤ outer)
    (tuned : ∀ i, TunedFreeRules (A.test i).path)
    (roots : TestRootsForFamily X room B old N broad Y weight₀ power₀ outer V₁ lead₁ A)
    (reads : SheetReadsForFamily X room B old J M ρ V₂ lead₂ A) :
    ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
      RoomFamilySheets S src W.chart room B Y old tag (V₁ ∩ V₂) A weight₀ power₀ N broad M ρ
        broadRadius C p (max lead₁ lead₂) := by
  classical
  obtain ⟨broadRadius, C₁, far₁, broad0, C₁0, common₁, roots⟩ := roots
  let E : ℝ := C₁ + C₁ * N
  have E0 : 0 ≤ E := by positivity
  obtain ⟨C₂, p, C₂0, p0, reads⟩ := reads E E0
  obtain ⟨farS, commonS, small⟩ := exists_lowRooms A one_pos
  let C := max C₁ C₂
  have first : W.chart.firstBand = S.context.firstBand := Fin.ext (W.chart.firstBand_zero.trans S.context.firstBand_zero.symm)
  -- one recorded sheet at each target, near the Taylor centre
  have rooted (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (point : RoomSheetPoint src W.chart room B (V₁ ∩ V₂) A ⟨far₁.comparisons ++ farS.comparisons⟩ (max lead₁ lead₂) i sign j z) :
      (∀ sign, old (A.test i).path.freeLog sign S.context.firstBand = tag) ∧
      (∀ a ≤ N, ∀ l, ‖realJet a (fun s => (B.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re‖ ≤ C) ∧
      ∃ sheet : TestedSheet P sign j ((A.test i).input z),
        RecordedSheet S Y (pathRule S old tag weight₀ power₀) sign j
          (pathMark old S.context.firstBand (A.test i).path.freeLog sign j) sheet ∧
        TubeRootWith S B.value (squareRealLinearization P) (A.test i) sign j z (old (A.test i).path.freeLog sign j) N
          broad broadRadius C sheet.graph ∧
        ‖sheet.graph ((A.test i).input z) - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) := by
    let T := A.test i
    have ready₁ : far₁.Ready T.path z.re := fun e he => point.ready e (List.mem_append_left _ he)
    have readyS : farS.Ready T.path z.re := fun e he => point.ready e (List.mem_append_right _ he)
    have cut : T.workingAnchor - Q.backstep < z.re := T.cut_lt_re_of_mem_room point.usable.1
    obtain ⟨marks, jetsB, test⟩ := roots i sign j z point.usable point.upward ready₁
      ((add_le_add le_rfl (le_max_left lead₁ lead₂)).trans point.farther)
      ⟨point.column.near.1, point.column.source, point.column.frame⟩
    have marks' (sign : Bool) : old T.path.freeLog sign S.context.firstBand = tag := by
      have h := marks sign
      rw [first] at h
      exact h.trans (tagged _ point.inside)
    obtain ⟨sheet, lift, side, root, near_⟩ := test.sheetRoot
    have side' := side ⟨weight.trans (T.side_weight_guard), powers i⟩
    have continuous : ContinuousAt sheet.graph (T.input z) :=
      sheet.graph_smooth.continuousOn.continuousAt (sheet.domain_open.mem_nhds sheet.contains)
    have kept := pathRule_of_test (S := S) (old := old) (tag := tag) (weight := weight₀) (power := power₀) T (tuned i) (sign := sign)
      (band := j) test.low test.inner marks' continuous side'
    obtain ⟨chosen, recorded, graph, _⟩ := recordedSheet_of_near (S := S) sheet
      (pathMark old S.context.firstBand T.path.freeLog sign j) lift (fun h => by simp only [pathMark, if_pos h]) near_ kept
    refine ⟨marks', fun a ha l => ?_, chosen, recorded, ?_, ?_⟩
    · exact (jetsB a ha l).trans (le_max_left _ _)
    · rw [graph]
      exact root.weaken (le_max_left _ _)
    · rw [graph]
      have unit : |z.im| ≤ 1 := small i sign j z point.usable.1 readyS
      have close := root.close
      have gap := branchTaylor_gap B.value T z C₁ (lo := J + 3) (hi := N) (by omega) (by omega) unit C₁0.le
        fun a ha l => jetsB a (Finset.mem_Ico.mp ha).2.le l
      have triangle := norm_add_le (sheet.graph (T.input z) - branchTaylor B.value T (N - 1) z)
        (branchTaylor B.value T (N - 1) z - branchTaylor B.value T (J + 3 - 1) z)
      rw [sub_add_sub_cancel] at triangle
      have power_ : |z.im| ^ N ≤ |z.im| ^ (J + 3) := pow_le_pow_of_le_one (abs_nonneg _) unit (by omega)
      have count : ((N - (J + 3) : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
      calc ‖sheet.graph (T.input z) - branchTaylor B.value T (J + 2) z‖
          ≤ C₁ * |z.im| ^ N + C₁ * ((N - (J + 3) : ℕ) : ℝ) * |z.im| ^ (J + 3) := triangle.trans (add_le_add close gap)
        _ ≤ C₁ * |z.im| ^ (J + 3) + C₁ * N * |z.im| ^ (J + 3) := by gcongr
        _ = E * |z.im| ^ (J + 3) := by ring
  -- every recorded sheet at the mark has the same germ
  have close (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (point : RoomSheetPoint src W.chart room B (V₁ ∩ V₂) A ⟨far₁.comparisons ++ farS.comparisons⟩ (max lead₁ lead₂) i sign j z)
      (sheet : TestedSheet P sign j ((A.test i).input z))
      (recorded : RecordedSheet S Y (pathRule S old tag weight₀ power₀) sign j
        (pathMark old S.context.firstBand (A.test i).path.freeLog sign j) sheet) :
      ‖sheet.graph ((A.test i).input z) - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) := by
    obtain ⟨_, _, sheet₀, recorded₀, _, close⟩ := rooted i sign j z point
    rw [(recorded.germ scheme.unique recorded₀).eq_of_nhds]
    exact close
  refine ⟨broadRadius, C, p, broad0, C₁0.trans_le (le_max_left _ _), p0, ⟨⟨far₁.comparisons ++ farS.comparisons⟩,
    common₁.append commonS, fun i sign j z point => ?_⟩, fun weight' ε ε0 => ?_⟩
  · obtain ⟨marks, jets, sheet, recorded, root, _⟩ := rooted i sign j z point
    exact ⟨marks, jets, sheet, recorded, root⟩
  · obtain ⟨far₂, common₂, reads⟩ := reads weight' ε ε0
    refine ⟨⟨(far₁.comparisons ++ farS.comparisons) ++ far₂.comparisons⟩,
      (common₁.append commonS).append common₂, ?_⟩
    intro i sign j z point sheet recorded
    have point₁ := RoomSheetPoint.weaken point (far' := ⟨far₁.comparisons ++ farS.comparisons⟩) Subset.rfl
      (fun e he => List.mem_append_left _ he) le_rfl
    have ready₂ : far₂.Ready (A.test i).path z.re := fun e he => point.ready e (List.mem_append_right _ he)
    obtain ⟨bound, seam⟩ := reads i sign j z point.usable point.upward ready₂
      ((add_le_add le_rfl (le_max_right lead₁ lead₂)).trans point.farther) ⟨point.column.near.2, point.column.source, point.column.frame⟩ sheet recorded.lift (close i sign j z point₁ sheet recorded)
    refine ⟨{ bound with jets := fun word short => (bound.jets word short).trans (le_max_right _ _) }, fun high f => ?_⟩
    have transport : ∀ {G : Bool → Fin m → Fin m → LiftedFunction Tag ((n + q) + k)}, S.context.logarithm = G →
        ∃ f' : RepresentativeAt (G sign j j) (old (A.test i).path.freeLog sign j)
          (ordinaryGraphInput ((A.test i).input z) (sheet.graph ((A.test i).input z))), f'.value = f.value := by
      rintro _ rfl
      exact ⟨f, rfl⟩
    obtain ⟨f', value⟩ := transport W.logarithm.symm
    obtain ⟨next, last, scale_nonneg⟩ := seam high f'
    rw [value] at next last scale_nonneg
    refine ⟨fun h sheet' recorded' word short => ?_, fun top v smooth zero near' word short => ?_, scale_nonneg⟩
    · have point' : RoomSheetPoint src W.chart room B (V₁ ∩ V₂) A ⟨far₁.comparisons ++ farS.comparisons⟩
          (max lead₁ lead₂) i sign
          ⟨j.val + 1, h⟩ z :=
        ⟨usablePacketBand_next (A.test i) point.usable high h, point.upward, point₁.ready, point₁.farther,
          point.column, point.inside⟩
      refine (next h sheet' recorded'.lift (close i sign _ z point' sheet' recorded') word short).trans
        (min_le_min ?_ le_rfl)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    · exact (last top v smooth zero near' word short).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- The recorded sheets of the tuned families from the recorded roots of the equations and the reads of the sheets.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,223–241,663–709,825–1004`. -/
theorem exists_roomFamilySheets_at {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {J : ℕ} {Y : CentreScheme F n q}
    (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power) (fine : J + 3 ≤ Y.broad)
    (centred : Y.broad ≤ Y.order) {broad N : ℕ} (low : J + 3 ≤ broad) (mid : broad < N) (deep : Y.broad < N)
    {weight₀ power₀ outer : ℝ} (less : outer < power) {M : ℕ} (M1 : 1 ≤ M) {β : ℝ} (src : Set (Space (n + k)))
    {tag : Tag} (tagged : ∀ y ∈ src, W.chart.realLift (realOrdinaryGraphInput y (B.value y)) = tag)
    {V₁ : Set (Space n)} {side₁ : ℝ} {join₁ : Fin m → ℝ} {jets₁ : ℕ} {lead₁ : ℝ}
    (roots : TestRootsIn X room B old power N broad Y weight₀ power₀ outer β V₁ side₁ join₁ jets₁ lead₁)
    {V₂ : Set (Space n)} {side₂ : ℝ} {join₂ : Fin m → ℝ} {jets₂ : ℕ} {ρ lead₂ : ℝ}
    (reads : SheetReadsIn X room B old power J M β ρ V₂ side₂ join₂ jets₂ lead₂) :
    RoomFamilySheetsIn X room B Y old src tag weight₀ power₀ outer β N broad M ρ (V₁ ∩ V₂)
      (max weight₀ (max side₁ side₂)) (fun j => min (join₁ j) (join₂ j)) (max jets₁ jets₂) (max lead₁ lead₂) := by
  intro Q ι A weight joins jet taylor back angular tuned explicit slowA floor control powers
  have weights := max_le_iff.mp weight
  have weights' := max_le_iff.mp weights.2
  exact exists_roomFamilySheetsForFamily X room B scheme low mid src tagged A weights.1 powers tuned
    (roots A weights'.1 (fun j => (joins j).trans (min_le_left _ _)) ((le_max_left _ _).trans jet)
      ((le_max_left _ _).trans taylor) back angular tuned explicit slowA floor control outer less powers)
    (reads A weights'.2 (fun j => (joins j).trans (min_le_right _ _)) ((le_max_right _ _).trans jet)
      ((le_max_right _ _).trans taylor) back angular tuned explicit slowA floor control outer less powers)

/-- The recorded sheets of the tuned families of a request with small joins, large side weight and enough jets,
over any real source set on which the real determination of the wide frame is one tag, with one lead for every
backstep and every join ceilings below a cap.
Source: `03-separation.tex:91–147,191–204`; `04-calculus.tex:46–77,95–109,223–241,663–709,825–1004`. -/
theorem exists_roomFamilySheets {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    {power : ℝ} {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} (leads : ∀ c, ChartReadLeads (S.tuple.core c) W.chart power old)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order : ℕ} (serve : ServesFrame W.chart old order power) {J : ℕ} (orders : order ≤ J)
    {Y : CentreScheme F n q} (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power)
    (fine : J + 3 ≤ Y.broad) (centred : Y.broad ≤ Y.order) {broad N : ℕ} (low : J + 3 ≤ broad) (mid : broad < N)
    (deep : Y.broad < N) (sharp : 7 ≤ order) {weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀)
    (top : power₀ ≤ 4) (lowPower : 2 ≤ power₀) (less : outer < power) {M : ℕ} (M1 : 1 ≤ M)
    (held : Finset (Fin m)) (src : Set (Space (n + k))) {tag : Tag}
    (tagged : ∀ y ∈ src, W.chart.realLift (realOrdinaryGraphInput y (B.value y)) = tag) :
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧ ∃ lead : ℝ, 0 ≤ lead ∧ ∀ (β : ℝ) {ceiling : Fin m → ℝ}
    (ceiling0 : ∀ j, 0 < ceiling j), (∀ j, 4 * ceiling j ≤ cap j) →
    ∃ (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) (ρ : ℝ), IsOpen V ∧ b ∈ V ∧
      (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧ 0 < ρ ∧
      RoomFamilySheetsIn X room B Y old src tag weight₀ power₀ outer β N broad M ρ V side join jets lead := by
  classical
  obtain ⟨cap₁, cap₁0, rootsAll⟩ := exists_testRoots X leads anchors room B serve
    orders scheme exponent fine centred low mid deep sharp weight0 strict top lowPower held
  obtain ⟨cap₂, cap₂0, readsAll⟩ := exists_sheetReads X leads anchors room B serve orders M1 sharp held
  obtain ⟨lead₁, lead₁0, rootsLed⟩ := rootsAll
  obtain ⟨lead₂, lead₂0, readsLed⟩ := readsAll
  refine ⟨fun j => min (cap₁ j) (cap₂ j), fun j => lt_min (cap₁0 j) (cap₂0 j), max lead₁ lead₂,
    le_max_of_le_left lead₁0, fun β ceiling ceiling0 capped => ?_⟩
  obtain ⟨V₁, side₁, join₁, jets₁, openV₁, inV₁, join0₁, roots⟩ :=
    rootsLed β ceiling0 fun j => (capped j).trans (min_le_left _ _)
  obtain ⟨V₂, side₂, join₂, jets₂, ρ, openV₂, inV₂, join0₂, ρ0, reads⟩ :=
    readsLed β ceiling0 fun j => (capped j).trans (min_le_right _ _)
  exact ⟨V₁ ∩ V₂, max weight₀ (max side₁ side₂), fun j => min (join₁ j) (join₂ j), _, ρ,
    openV₁.inter openV₂, ⟨inV₁, inV₂⟩, fun j => ⟨lt_min (join0₁ j).1 (join0₂ j).1, fun h =>
      le_min ((join0₁ j).2 h) ((join0₂ j).2 h)⟩, ρ0,
    (exists_roomFamilySheets_at X anchors room B scheme exponent fine centred low mid deep less M1 src tagged roots reads)⟩

/-- Over a square read in one room up to each order and a chart which serves every request in one neighbourhood with the
starts of the trials and one lead per class, with angular laws of one room, the tuned families have recorded sheets
within one radius, below one cap of the join ceilings fixed before the orders and a floor of the ceilings of the service,
and for each bound of the orders in one neighbourhood for every sheet order up to the bound, with one lead for every
backstep.
Source: `03-separation.tex:91–147,191–204`; `04-calculus.tex:46–77,95–109,223–241,663–709,825–1004`. -/
theorem exists_oneRoomFamilySheets {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (oneRoom : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near₀ : Set (ComplexSpace (n + q))}
    (serves : OrderJetCeilings (JointGrowth.ServesStartsLed W.chart old order power near₀))
    (opened₀ : IsOpen near₀) (inside₀ : complexify (Fin.append b u) ∈ near₀)
    (leads : ∀ c, RoomReadLeads (S.tuple.core c) W.chart power old) {J : ℕ} (orders : order ≤ J)
    {Y : CentreScheme F n q} (scheme : SchemeOf room B Y) (exponent : crudeExponent m (Y.order + 1) m ≤ Y.power)
    (fine : J + 3 ≤ Y.broad) (centred : Y.broad ≤ Y.order) {broad : ℕ} (low : J + 3 ≤ broad) (sharp : 7 ≤ order)
    {weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀) (top : power₀ ≤ 4)
    (lowPower : 2 ≤ power₀) (less : outer < power) (held : Finset (Fin m)) (src : Set (Space (n + k))) {tag : Tag}
    (tagged : ∀ y ∈ src, W.chart.realLift (realOrdinaryGraphInput y (B.value y)) = tag) {floor : Fin m → ℝ}
    (floor0 : ∀ j, 0 < floor j)
    (floorServes : ∀ T : ℕ, ∃ jets : ℕ, ∀ Wf : PacketRequest m (n + q) k (Fin.append b u), Wf.jetOrder ≤ T →
      Wf.taylorOrder ≤ T → (∀ j, Wf.maximumJoinEpsilon j ≤ floor j) →
      JointGrowth.ServesStartsLed W.chart old order power near₀ jets Wf) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧
    ∀ T : ℕ, ∃ V : Set (Space n), IsOpen V ∧ b ∈ V ∧ ∀ {N M : ℕ}, broad < N → Y.broad < N → 1 ≤ M →
      N ≤ T → M + 1 ≤ T → ∃ jets : ℕ, ∃ lead : ℝ, 0 ≤ lead ∧
      ∀ (β : ℝ) {ceiling : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j), (∀ j, 4 * ceiling j ≤ cap j) →
      ∃ (side : ℝ) (join : Fin m → ℝ), (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧
      RoomFamilySheetsIn X room B Y old src tag weight₀ power₀ outer β N broad M ρ V side join jets lead := by
  classical
  obtain ⟨ρ, ρ0, cap₂, cap₂0, readsAll⟩ := exists_roomSheetReads X oneRoom anchors room B serves opened₀ inside₀
    leads orders sharp held floor0 floorServes
  obtain ⟨cap₁, cap₁0, rootsAllT⟩ := exists_roomTestRoots X oneRoom anchors room B serves opened₀ inside₀ leads
    orders scheme exponent fine centred low sharp weight0 strict top lowPower held floor0 floorServes
  refine ⟨ρ, ρ0, fun j => min (cap₁ j) (cap₂ j), fun j => lt_min (cap₁0 j) (cap₂0 j), fun T => ?_⟩
  obtain ⟨V₁, openV₁, inV₁, rootsAll⟩ := rootsAllT T
  obtain ⟨V₂, openV₂, inV₂, readsT⟩ := readsAll T
  refine ⟨V₁ ∩ V₂, openV₁.inter openV₂, ⟨inV₁, inV₂⟩, fun {N M} mid deep M1 belowN belowM => ?_⟩
  obtain ⟨jets₁, rootsN⟩ := rootsAll mid deep belowN
  obtain ⟨jets₂, readsM⟩ := readsT M1 belowM
  obtain ⟨lead₁, lead₁0, rootsLed⟩ := rootsN
  obtain ⟨lead₂, lead₂0, readsLed⟩ := readsM
  refine ⟨max jets₁ jets₂, max lead₁ lead₂, le_max_of_le_left lead₁0, fun β ceiling ceiling0 capped => ?_⟩
  obtain ⟨side₁, join₁, join0₁, roots⟩ := rootsLed β ceiling0 fun j => (capped j).trans (min_le_left _ _)
  obtain ⟨side₂, join₂, join0₂, reads⟩ := readsLed β ceiling0 fun j => (capped j).trans (min_le_right _ _)
  exact ⟨max weight₀ (max side₁ side₂), fun j => min (join₁ j) (join₂ j),
    fun j => ⟨lt_min (join0₁ j).1 (join0₂ j).1, fun h => le_min ((join0₁ j).2 h) ((join0₂ j).2 h)⟩,
    (exists_roomFamilySheets_at X anchors room B scheme exponent fine centred low mid deep less M1 src tagged roots reads)⟩
#print axioms exists_roomFamilySheetsForFamily
#print axioms exists_roomFamilySheets_at
#print axioms exists_roomFamilySheets
#print axioms exists_oneRoomFamilySheets

end Hilbert16.CleanRoom
