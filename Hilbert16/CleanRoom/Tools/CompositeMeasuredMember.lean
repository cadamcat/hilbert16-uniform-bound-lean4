import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ActualWidthComparison
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.CompletedLayoutAssembly
import Hilbert16.CleanRoom.Tools.CompositeControlledProfile
import Hilbert16.CleanRoom.Tools.CompositeMeasuredPowers
import Hilbert16.CleanRoom.Tools.CompositeRecordError
import Hilbert16.CleanRoom.Tools.CompositeRegular
import Hilbert16.CleanRoom.Tools.ConsumedRecordAssignment
import Hilbert16.CleanRoom.Tools.ExogenousPrefixCompose
import Hilbert16.CleanRoom.Tools.FixedProfileBoundaries
import Hilbert16.CleanRoom.Tools.MatchedLayoutReferences
import Hilbert16.CleanRoom.Tools.MeasuredFromAlignedReference
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.WidthScale
/-! # The measured member with its fixed composite profile

The actual measured lift of the center supplies its record error
and its inverse-record precision. The regular physical prefix
composes with this lift, retaining the exact initial references
and the field estimate. The fixed schemas and the composite inverse
powers then pay all chronological controls. The record request may
increase to pay the already fixed initial width room.
Source: `05-elimination.tex:636–685,870–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r order precision accuracy tolerance pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I V J K E : Endpoint source} {B : Segment X I V} {A₀ : Segment X X Y}
  {C : Segment X J K} {S : Segment Y K E} {M : Layout S e r} {L : Layout (C.extend S.suffix) e r}
  {i : Fin (X.d+1)} {refs : Fin r ↪ Fin (I.n+I.k)} {p : Retention I J} {t : ℕ → ℕ}
  {plan : List (PendingStep I.m I.k)} {w : StageWidth J} {η : ℕ → ℝ}
  {D : PrefixData J} {H : PrefixData K} {powers : Powers}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compose one actual measured lift with the completed regular
prefix to obtain the whole measured member, at the common profile
chosen before the record request. -/
theorem measured_member_of_composite (calculus : Packages.FormulaPacketClosure source)
    (dim : J.n=K.n) (ordinary : X.n=Y.n) (free : X.k=Y.k)
    (pass : S.retention.Passive) (ins : S.retention.sameInsertion C.retention)
    (structural : ∀ c ∈ C.changes, c.Structural)
    (keepOrd : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a))
    (keep : ∀ i ∉ range C.retention.position, ∀ sh ∈ C.shape, sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i))
    (reg : w.Regular J) (kept : J.AnchorsKept K C.earlier)
    (first : D.agrees C) (firstGen : C.GeneratorsAt K (w.current J ∘ J.anchors.point) D)
    (localControl : M.Controlled H η order none) (regular : M.Regular) (active : 0 < S.shape.length)
    (physical : A₀.Hits) (plain : A₀.Plain) (perm : HEq L.perm M.perm)
    (record : ∀ x, L.record x = M.record x)
    (rec : ∀ j, Fin.cast (congrArg₂ Nat.add dim C.sameFree) (L.records j) = M.records j)
    (exo : ∀ j, Fin.cast (congrArg₂ Nat.add dim C.sameFree) (L.exogenous j) = M.exogenous j)
    (clock : (C.extend S.suffix).index = A₀.index ∘ S.index)
    (map : ∀ x ∈ E.field.core.realDomain, (C.extend S.suffix).input x = A₀.input (S.input x))
    (global : (C.extend S.suffix).Hits)
    (fixedFree : ∀ j, S.oldFree (Fin.cast free j) = (C.extend S.suffix).oldFree j)
    (back : Space (X.n+X.k) → Space Y.n)
    (backRead : ∀ x ∈ Y.field.core.realDomain, back (A₀.input x) = Y.field.ordinaryInput x)
    (backBound : ∃ K : ℝ, 0<K ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (X.anchors.point ((C.extend S.suffix).index i)) ∧
        ‖fderiv ℝ back (X.anchors.point ((C.extend S.suffix).index i))‖ ≤ K)
    (one : 1 ≤ order) (power : 1 ≤ pw) (large : pw < precision) (enough : accuracy≤precision)
    (initialRoom : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
      (frozenSlice C.retention.free J.anchors.point) J.field.core.realDomain)
    (compare : ∀ᶠ a in atTop, let ρ := (C.extend S.suffix).hitScale (w.current J ∘ J.anchors.point) a
      let σ := S.hitScale η a
      0 < ρ ∧ ρ ≤ 1 ∧ 0 < σ ∧ ρ^4 ≤ σ ∧ σ^4 ≤ ρ)
    (measured : M.Bounds (S.hitScale η) order powers (some (4*accuracy)))
    (localError : M.RecordError (S.hitScale η)
      (fun a j => K.anchors.point (K.indexAt E S.earlier a) (M.records j)) (4*precision))
    (localExo : M.ExogenousAnchorsKept)
    (valid : ∀ j c, (C.extend S.suffix).changes[j]?=some c → (C.extend S.suffix).validChange j c)
    (keeps : KeepsActive B plan p t w (C.extend S.suffix))
    (aligned : ∀ v' : ℕ → ℕ, t = I.indexAt V B.earlier ∘ v' → I.AnchorsKeptAlong V B.earlier v') (start : p.Starts t)
    (u : ℕ → ℕ) (hu : StrictMono u) (initialClock : t=I.indexAt V B.earlier ∘ u)
    (references : References B refs) (records : ∀ j, L.records j=p.position (refs j))
    (field : ∀ x ∈ E.field.core.realDomain, let ρ := w.current J ((C.extend S.suffix).atStart x)
      0<ρ ∧ |(E.slots ((C.extend S.suffix).outputSlot i global.slots)).value x| ≤ ρ^tolerance) :
    MeasuredMember i B plan refs p t w tolerance order accuracy
      ((C.compositeSchema D H dim).withBoundaryPowers (compositeMeasuredPowers powers 4 order)) (C.extend S.suffix) L := by
  let Q := C.extend S.suffix
  let ρ := w.current J ∘ J.anchors.point
  have lim : Tendsto (Q.hitScale ρ) atTop (𝓝 0) :=
    reg.vanishes.2.comp (Endpoint.indexAt_strictMono Q.earlier).tendsto_atTop
  have bounds := measured_bounds_of_regular_prefix (L := L) (M := M) physical plain ordinary free perm record clock map
    regular.1 global fixedFree back backRead backBound one lim compare measured
  have actualReg := regular_composite regular structural dim global valid bounds
  have traceR (x : Space (K.n+K.k)) (_hx : x ∈ K.field.core.realDomain) (j : Fin r) :
      C.atStart x (L.records j) = x (M.records j) := by
    apply C.read_retained
    exact C.added_trace_at_regular_prefix dim keep ((L.added _).mp (.inl ⟨j,rfl⟩)) (rec j)
  have traceE (x : Space (K.n+K.k)) (_hx : x ∈ K.field.core.realDomain) (j : Fin e) :
      C.atStart x (L.exogenous j) = x (M.exogenous j) := by
    apply C.read_retained
    exact C.added_trace_at_regular_prefix dim keep ((L.added _).mp (.inr ⟨j,rfl⟩)) (exo j)
  have exogenous := L.exogenous_kept_extend (M := M) rfl id kept localExo traceE
  have error := L.record_error_of_regular_prefix (M := M) kept record traceR
    (compare.mono fun _ h => ⟨h.2.2.1.le,h.2.2.2.2⟩) localError
  have width := L.actual_width_comparison (w := w) calculus reg global exogenous power large error initialRoom
  have controlled := controlled_composite (L := L) calculus D H (compositeMeasuredPowers powers 4 order) dim
    ordinary free pass ins structural keepOrd keep reg kept first firstGen localControl active rec exo global 2 4
    (width.mono fun _ h => ⟨h.1,h.2.2.1⟩) (compare.mono fun _ h => ⟨h.1,h.2.2.2.1⟩) bounds
  have err : L.RecordError (Q.hitScale ρ)
      (fun a j => J.anchors.point (J.indexAt E Q.earlier a) (L.records j)) accuracy := by
    obtain ⟨K,hK,ev⟩ := error
    refine ⟨K,hK,?_⟩
    filter_upwards [ev,compare] with a he hu
    exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2.1 enough) hK.le)
  exact measured_member_of_aligned_reference actualReg keeps (L.consumes_of_regular actualReg) aligned start u hu initialClock
    records (keeps.exogenous_range references records) field controlled exogenous err

#print axioms measured_member_of_composite

end Hilbert16.CleanRoom.Layout
