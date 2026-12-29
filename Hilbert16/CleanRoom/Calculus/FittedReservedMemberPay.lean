import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.PreparedMemberReads
import Hilbert16.CleanRoom.Calculus.WindowSolvedMemberAssembly
import Hilbert16.CleanRoom.Calculus.SolvedPreparedColumnReply
import Hilbert16.CleanRoom.Calculus.SolvedMarkedMembers
import Hilbert16.CleanRoom.Calculus.ReservedMemberSheetReadData
/-! # The fitted numerical reply of a reserved solved member. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OrdinaryPacketPackages (ProductRoom)

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (law : PreparedListAnswerData (V.restrict frameCut) old g) (short : law.ShortWindows)
  {Gx : SheetGraph Xw L weight} {C' : PacketCore Gx.graph.Lift F n b} {X : SolvedMembers Gx.graph old C'}
  {V' : ServedChart C'} {g' : Fin v → PacketRequest m n k b → ℝ} {e : Fin v}

/-- The selected primary sheet supplies the member's marked estimates,
its cleaned transitions and the auxiliary safe-column reply.
Source: `04-calculus.tex:101–127,223–241,494–537,839–869`. -/
structure ReservedMemberReplies (short : law.ShortWindows) {a : law.Answer}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Gx.graph.Lift} {ρ : ℝ} {d : ℕ}
    (Y : WindowSheetService Gx.graph V mark Gx.wide.value (limitJacobian P) ρ
      (law.working a).controls A (d + 1))
    (clean : Bool) (e : Fin v) (equations : Fin q → Fin v)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (sourceFloor : Option ℝ := none) : Prop where
  ordinary : match sourceFloor with
    | none => Y.MarkedMemberReplies frameCut old g (W := law.working a)
    | some floor => Y.MarkedMemberRepliesAtFloor frameCut old g (W := law.working a) floor
  main : clean = true →
    Y.CleanedWindowSteps (old e).core.toPacketAtlas (zeroPrefixTransitions (need e).transitions) d
  equationsRead : ∀ r, Y.CleanedWindowSteps (P.equation r).toPacketAtlas
    (zeroPrefixTransitions (need (equations r)).transitions) d
  columns :
    (∀ φ sign j, Gx.graph.erase (mark φ sign j) = V.mark φ sign j) →
    (∀ r, (old (equations r)).core.toPacketAtlas = (P.equation r).toPacketAtlas) →
    ∀ {ctx : Fin v} (contextRoom : ProductRoom S.context), (old ctx).core = contextRoom.core →
    ∀ {t : Finset (OldItem m q)}, MemberColumnDemands (S := S) old (law.working a) g e ctx equations clean t d →
    ∀ {Hs Hp : RateThreshold m}, CommonFar A Hs → CommonFar A Hp →
    (∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      Hs.Ready (A.test i).path z.re → Nonempty (MarkedColumnSheet Y i sign j z)) →
    ∀ {c K p : ℝ}, 0 ≤ K →
    (∀ s, BandsRead (G := Gx.graph) (SheetService.memberAtlas (rootCore (old e).core) s)
      (SheetService.memberClean clean s) A (fun i => mark (A.test i).path.freeLog) t d Hp c K (bandSize A K) (bandMass A K p)) →
    ∀ {δ width : ℝ}, 0 < δ →
    SelectedSolvedSafeReadWithin (G := Gx.graph) (e := e) (clean := clean) (t := t) (d := d) (c := c)
      (mark := mark) (A := A) (.admitted law a short) Gx.wide.value δ width

/-- The auxiliary reply uses the same primary sheet after a change of
presentation of its mark function. -/
theorem ReservedMemberReplies.withEqualMarks
    {a : law.Answer} {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {ρ : ℝ} {d : ℕ} {clean : Bool} {equations : Fin q → Fin v} {need : Fin v → PacketRequest m (n + q) k (Fin.append b u)}
    {mark mark' : (ℂ → Fin k → ℂ) → Bool → Fin m → Gx.graph.Lift}
    {Y : WindowSheetService Gx.graph V mark Gx.wide.value (limitJacobian P) ρ (law.working a).controls A (d + 1)}
    {sourceFloor : Option ℝ}
    (read : ReservedMemberReplies law short Y clean e equations need sourceFloor) (same : mark = mark') :
    ReservedMemberReplies law short (Y.atEqualMarks same) clean e equations need sourceFloor := by
  subst mark'
  exact read

namespace MemberSetting

variable (M : MemberSetting (X.withOperandRoot true) e) (equation : Fin q → Fin v) (ctx : Fin v)

local notation "Jacobian" => limitJacobian P

local notation "needAt" => M.need Jacobian equation ctx
  (M.paidSymbolSet Jacobian) (M.paidSymbolSet_free Jacobian) (M.paidSymbolSet_band Jacobian)

local notation "pathMarks" => fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j

set_option quotPrecheck false in
local notation "safeAt" =>
  fun a c {_} A => graphSafeColumnTimes (law.good a) Gx.wide.value
    (letI := (law.good a).finite; (law.good a).sweeps.columnDetuning) (R := c) A

set_option quotPrecheck false in
local notation "goodAt" =>
  fun a δ (_ : Bool → Fin m → Gx.graph.Lift) o =>
    {y | realOrdinaryGraphInput y (Gx.wide.value y) ∈ (law.good a).sets δ o}

/-- At the selected working controls, the member payment plan consumes
its ordinary, cleaned and safe-column replies on the same primary sheet.
Source: `04-calculus.tex:101–127,223–241,494–537,839–869`. -/
theorem memberFittedPlanOfReplies (ρ : ℝ) (window : PacketRequest m n k b → ℝ)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (growthPrice : ∀ Q, g' e Q = M.growthPrice (limitJacobian P) equation ctx (M.paidSymbolSet (limitJacobian P))
      (M.paidSymbolSet_free (limitJacobian P)) (M.paidSymbolSet_band (limitJacobian P)) g (M.growthTails (limitJacobian P)).growthRequest Q)
    -- the sheets of the graph
    (rules : GraphRules Gx.graph) (erased : ∀ φ sign j, Gx.graph.erase (V'.mark φ sign j) = V.mark φ sign j)
    (markNames : V'.mark = pathMarks)
    (background : ∀ sign (j : Fin m), C'.background sign j j =
      (Gx.graph.atDepth sign j.castSucc).pullback Gx.graph.erase (S.context.background sign j j))
    (wideRoom : V'.chart.realDomain ⊆ Gx.wideChartCore.realDomain)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    -- the equation members and the context member
    (atlasE : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    {η : ℝ} (η0 : 0 < η) (regular : RegularBelow S Jacobian M.c₀ η)
    (ρ0 : 0 < ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ Metric.closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    (items : Fin v → PacketRequest m n k b) :
    ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ) (d : ℕ),
      (∀ x, (M.memberKept Jacobian equation ctx (M.paidSymbolSet Jacobian)
        (M.paidSymbolSet_free Jacobian) (M.paidSymbolSet_band Jacobian)).Holds (items e) x (need x)) ∧
      (∀ x, DemandsIn (needAt (items e) d x) (need x)) ∧
      ∀ scheduled : Option (ScheduledReplyControls (V.restrict frameCut)),
      let sourceFloor := (scheduled.map ScheduledReplyControls.sourcePrecision).getD 0
      ∃ bandFloor : ℝ, (0 < sourceFloor → 0 < bandFloor) ∧
      ∀ (fittedRooms : PacketRequest m n k b → ℕ → ℕ → law.Answer → Set (ComplexSpace n))
    (orders : PacketRequest m n k b → ℕ → ℕ → law.Answer → ℕ)
    (settled : PacketRequest m n k b → ℕ → ℕ → law.Answer → PacketRequest m n k b → Prop)
    (Admitted : PacketRequest m n k b → ℕ → ℕ → law.Answer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop)
    (serves : ∀ (Wi : PacketRequest m n k b) (d B : ℕ) (a : law.Answer), law.On a univ →
      (law.working a).controls.jetOrder ≤ B → (law.working a).controls.taylorOrder ≤ B →
      ∃ side : ℝ, ∀ c : PacketRequest m n k b, TrialControls Gx.graph (fittedRooms Wi d B a) (law.working a).controls side (orders Wi d B a) c → settled Wi d B a c →
        ∀ (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A → Admitted Wi d B a A →
        ∃ Y : WindowSheetService Gx.graph V V'.mark Gx.wide.value Jacobian ρ (law.working a).controls A (d + 1),
          ReservedMemberReplies law short Y (X.clean e) e equation (needAt Wi d)
            (scheduled.map ScheduledReplyControls.sourcePrecision))
    (graphNear : ∀ Wi d B a, ∀ t ∈ fittedRooms Wi d B a, t ∈ Gx.graph.ordinary.complexDomain →
      Gx.graph.ordinary.complexInput t ∈ Metric.ball (Blueprint.complexify (Fin.append b u)) ρ),
        MemberPaysAtOldControls (G := Gx.graph) V' g' law.working (fun a => law.On a univ) goodAt safeAt (X.withOperandRoot true).atom
          e window items need level powers d fittedRooms orders settled Admitted False
            (scheduled.map fun _ => bandFloor) := by
  obtain ⟨need, level, powers, depth, holds, covers, plan⟩ :=
    MemberSetting.memberPayPlanAtOldControls true M Jacobian equation ctx law.working (fun a => law.On a univ)
      (fun a e on => law.fits a e (law.on_subset a univ {e} (subset_univ _) on))
      goodAt safeAt ρ window False gShape growthPrice rules erased firstMarks atlasE Dc ctxCore
      η0 η0.le regular regular ρ0 limitMargin items
  refine ⟨need, level, powers, depth, holds, covers, fun scheduled => ?_⟩
  let sourceFloor := (scheduled.map ScheduledReplyControls.sourcePrecision).getD 0
  obtain ⟨bandFloor, bandPositive, pay⟩ := plan sourceFloor
  refine ⟨bandFloor, bandPositive, fun fittedRooms orders settled Admitted serves graphNear => ?_⟩
  have mode : (if 0 < sourceFloor then some bandFloor else none) = scheduled.map (fun _ => bandFloor) := by
    cases scheduled with
    | none => exact ite_eq_right (lt_irrefl (0 : ℝ))
    | some controls => exact ite_eq_left controls.sourcePrecision_positive
  rw [mode] at pay
  refine pay fittedRooms orders settled Admitted
    (fun Wi a d {_ _ _} Y => ReservedMemberReplies law short Y (X.clean e) e equation (needAt Wi d)
      (scheduled.map ScheduledReplyControls.sourcePrecision))
    serves ?_ (fun impossible => Bool.noConfusion impossible) ?_ graphNear ?_ ?_
  · intro Wi a d on c ι A Y read
    cases scheduled with
    | none => simpa only [sourceFloor, Option.map_none, Option.getD_none, ite_eq_right (lt_irrefl (0 : ℝ))] using read.ordinary
    | some controls =>
      simpa only [sourceFloor, Option.map_some, Option.getD_some, ite_eq_left controls.sourcePrecision_positive] using read.ordinary
  · intro Wi d a on c ι A Y read
    refine Y.exists_trimmed_steps_of_cleaned (C := (old e).core) (needAt Wi d) e equation
      (memberSymbolAsk (M.β Jacobian) (M.oldItems Jacobian) Wi) d ?_ ?_
    · intro active
      exact (read.main active).of_selectedZeroPrefixTransitions
    · intro i
      exact (read.equationsRead i).of_selectedZeroPrefixTransitions
  · intro Wi lists c ι A _ carried seed _
    exact Gx.solvedMemberGerms (X.withOperandRoot true) V' background markNames wideRoom (fun _ => lists) e A carried seed
  · intro Wi d a on request δ δ0 lists c ι A _ _ Y seed read Hp Hs commonPrior commonSheet K p K0 prior marked
    exact read.columns erased atlasE Dc ctxCore request commonSheet commonPrior marked K0 prior δ0

end MemberSetting

end Hilbert16.CleanRoom.Series
