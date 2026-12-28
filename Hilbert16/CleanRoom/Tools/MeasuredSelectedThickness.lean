import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.CompositeCoarseThickness
import Hilbert16.CleanRoom.Tools.CompositeControlledProfile
import Hilbert16.CleanRoom.Tools.CompositeMeasuredMember
import Hilbert16.CleanRoom.Tools.CompositeMeasuredPowers
import Hilbert16.CleanRoom.Tools.CompositeReferenceWidth
import Hilbert16.CleanRoom.Tools.FixedProfileBoundaries
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
import Hilbert16.CleanRoom.Tools.InverseTangentRoom
import Hilbert16.CleanRoom.Tools.MeasuredThicknessSuffix
import Hilbert16.CleanRoom.Tools.MeasuredWidthCalibration
import Hilbert16.CleanRoom.Tools.PrefixWidthTransfer
import Hilbert16.CleanRoom.Tools.ReferenceTransverseTransport
import Hilbert16.CleanRoom.Tools.RegularPrefixPositions
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The measured member of a selected thickness

The selected corrected suffix carries the measured lower member
and the prescribed lift. The measured conclusions of the composite
member use only the lower measured member, not its nested replay,
and no literal start of the composite segment.
Source: `05-elimination.tex:636–685,870–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination LiftRequest
open scoped Topology

variable {T : Type} {m n k e count order tolerance accuracy precision pw : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I V J K U Z E : Endpoint source} {center : ActiveCenter source}
  {centers : List (ActiveCenter source)} {rest : CenterRequests centers}
  {B : Segment X I V} {A₀ : Segment X X Y} {G : Segment X J K}
  {C : Segment center.physical U Z} {L : Layout C e center.count}
  {R : LiftRequest Y K L} {S : Segment Y K E} {M : Layout S e center.count}
  {i : Fin (X.d+1)} {refs : Fin center.count ↪ Fin (I.n+I.k)}
  {plan : List (PendingStep I.m I.k)} {p : Retention I J} {t : ℕ → ℕ} {w : StageWidth J}
  {q : Retention center.augmented U} {s : ℕ → ℕ} {u : StageWidth U}
  {fixed : PrefixData U} {firstData : PrefixData J} {profile : PrefixData K} {N : ℕ → ℕ}
  {fieldTolerance st : ℕ}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- One selected thickness pays the measured member at the original
accuracy from the measured lower member alone. -/
theorem measured_member_of_selected_thickness (calculus : Packages.FormulaPacketClosure source)
    (dim : J.n=K.n) (ordinary : X.n=Y.n) (free : X.k=Y.k)
    (pass : S.retention.Passive) (ins : S.retention.sameInsertion G.retention)
    (structural : ∀ c ∈ G.changes, c.Structural)
    (keepOrd : ∀ a < J.n-X.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary a) (.ordinary a))
    (keep : ∀ i ∉ range G.retention.position, ∀ sh ∈ G.shape, sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i))
    (reg : w.Regular J) (kept : J.AnchorsKept K G.earlier)
    (first : firstData.agrees G) (firstGen : G.GeneratorsAt K (w.current J ∘ J.anchors.point) firstData)
    (physical : A₀.Hits) (plain : A₀.Plain)
    (clock : (G.extend S.suffix).index=A₀.index ∘ S.index)
    (map : ∀ x ∈ E.field.core.realDomain, (G.extend S.suffix).input x=A₀.input (S.input x))
    (global : (G.extend S.suffix).Hits)
    (back : Space (X.n+X.k) → Space Y.n)
    (backRead : ∀ x ∈ Y.field.core.realDomain, back (A₀.input x)=Y.field.ordinaryInput x)
    (backBound : ∃ K : ℝ, 0<K ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (X.anchors.point (A₀.index i)) ∧ ‖fderiv ℝ back (X.anchors.point (A₀.index i))‖≤K)
    (one : 1≤order) (power : 1≤pw) (large : pw<precision) (enough : accuracy≤precision)
    (initialRoom : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
      (frozenSlice G.retention.free J.anchors.point) J.field.core.realDomain)
    (lowerReg : u.Regular U)
    (lower : MeasuredMember center.slot center.block center.pending center.references q s u
       fieldTolerance (max order 2+1) (2*(4*precision)) fixed C L st)
    (lowerError : L.RecordError (C.hitScale (u.current U ∘ U.anchors.point))
      (fun a j => U.anchors.point (U.indexAt Z C.earlier a) (L.records j)) (2*(4*precision)))
    (largeLower : max 1 (fixed.powers 0).availableSource < 2*(4*precision))
    (largeReplay : ((fixed.weakenWidth 2).powers fixed.shape.length).tangentSource < 2*(4*precision))
    (loss : 4*accuracy + ((fixed.weakenWidth 2).powers fixed.shape.length).record 1 +
      ((fixed.weakenWidth 2).powers fixed.shape.length).inverseDerivative 1 +
      (profile.powers profile.shape.length).inverseDerivative 1 ≤ 4*precision)
    (member : R.FixedThicknessSelection S M (fixed.weakenWidth 2) profile N order (2*(4*precision)) (2*(4*precision)))
    (records : M.records=R.liftSlots L.records) (extra : M.exogenous=R.liftSlots L.exogenous)
    (recordOrder : List.ofFn M.records=profile.recordOrder profile.shape.length)
    (exoOrder : List.ofFn M.exogenous=profile.exogenousOrder profile.shape.length)
    (recordPosition : ∀ j, M.records j=Fin.cast (congrArg₂ Nat.add dim G.sameFree) (p.position (refs j)))
    (active : 0<S.shape.length)
    (thick : R.mode.fresh=1)
    (globalWidth : EqOn (R.width.current K) (w.current J ∘ G.atStart) K.field.core.realDomain)
    (centerWidth : EqOn (u.current U) (R.width.current K ∘ K.inputAt U R.augmented.2.2.2.1) U.field.core.realDomain)
    (small : ∀ N : ℕ, ∀ᶠ a in atTop, |R.physicalWidth a| ≤ (R.width.current K (K.anchors.point a))^N)
    (valid : ∀ j c, (G.extend S.suffix).changes[j]?=some c → (G.extend S.suffix).validChange j c)
    (boundary : KeepsActive B plan p t w (G.extend S.suffix))
    (aligned : ∀ v' : ℕ → ℕ, t = I.indexAt V B.earlier ∘ v' → I.AnchorsKeptAlong V B.earlier v') (start : p.Starts t)
    (v : ℕ → ℕ) (hv : StrictMono v) (initialClock : t=I.indexAt V B.earlier ∘ v)
    (references : References B refs)
    (field : ∀ x ∈ E.field.core.realDomain, let ρ := w.current J ((G.extend S.suffix).atStart x)
      0<ρ ∧ |(E.slots ((G.extend S.suffix).outputSlot i global.slots)).value x| ≤ ρ^tolerance) :
    ∃ Q : Layout (G.extend S.suffix) e center.count,
      MeasuredMember i B plan refs p t w tolerance order accuracy
        ((G.compositeSchema firstData profile dim).withBoundaryPowers
          (Layout.compositeMeasuredPowers (measuredSuffixPowers fixed profile N) 4 order)) (G.extend S.suffix) Q ∧
      HEq Q.perm M.perm ∧ (∀ x, Q.record x = M.record x) ∧
      (let ρ := (G.extend S.suffix).hitScale (w.current J ∘ J.anchors.point)
       let η := S.hitScale R.ambientReferenceWidth
       ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1 ∧ 0 < η a ∧ ρ a ^ 4 ≤ η a ∧ η a ^ 4 ≤ ρ a) := by
  obtain ⟨_,_,_,_,_,_,lowerControl,lowerExo,_⟩ := id lower
  have lowerBound := lowerControl.2.2.2.2
  have lowerShape : C.shape=fixed.shape := lowerControl.2.1.1.1
  have logError := R.reference_width_error_of_accurate_member_of_start calculus lowerReg centerWidth lower lowerError lowerExo
    largeLower
  have ⟨measured,err,exo⟩ := member.measured_suffix (lowerPrecision := 4*precision) (inverseAccuracy := 4*accuracy) (recordPrecision := 4*precision) calculus thick records extra one lowerShape lowerReg logError
    lowerBound lowerError lowerExo largeReplay (by omega : 4*precision≤2*(4*precision)) le_rfl loss
  have compWidth := member.1.composite_reference_comparison reg kept globalWidth
    (reference_anchor_width_comparison calculus lowerReg centerWidth small logError)
  obtain ⟨Q,perm,recs,exos,rec⟩ := M.of_retested_regular_prefix ordinary free dim pass ins structural keepOrd
  have positions (j : Fin center.count) : Q.records j=p.position (refs j) := by
    apply Fin.cast_injective (congrArg₂ Nat.add dim G.sameFree)
    exact (recs j).trans (recordPosition j)
  have regular := member.2.1.1
  have localControl : M.Controlled profile R.ambientReferenceWidth order none :=
    ⟨regular.1,member.2.2.2.1,recordOrder,exoOrder,member.2.2.2.2.1⟩
  have bound : ∃ K : ℝ, 0<K ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (X.anchors.point ((G.extend S.suffix).index i)) ∧
      ‖fderiv ℝ back (X.anchors.point ((G.extend S.suffix).index i))‖≤K := by
    obtain ⟨K,hK,ev⟩ := backBound
    refine ⟨K,hK,?_⟩
    rw [clock]
    exact S.index_strict.tendsto_atTop.eventually ev
  have globalMember := Layout.measured_member_of_composite (L := Q) calculus dim ordinary free pass ins structural keepOrd keep
    reg kept first firstGen localControl regular active physical plain perm rec recs exos clock map global
    (Layout.regular_prefix_oldFree free ins) back backRead bound one power large enough initialRoom compWidth measured err exo valid
    boundary aligned start v hv initialClock references positions field
  exact ⟨Q,globalMember,perm,rec,compWidth⟩

#print axioms measured_member_of_selected_thickness

end Hilbert16.CleanRoom
