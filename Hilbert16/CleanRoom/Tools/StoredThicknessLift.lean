import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AdmittedThicknessMember
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ComposedRecipeReceipts
import Hilbert16.CleanRoom.Tools.FullPendingList
import Hilbert16.CleanRoom.Tools.PendingPlanLift
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedThicknessRoom
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.SectionLiftReferences
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StageTrace
import Hilbert16.CleanRoom.Tools.StoredCenterRead
import Hilbert16.CleanRoom.Tools.StoredLiftComparison
import Hilbert16.CleanRoom.Tools.StoredLiftFacts
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.WidthScale
/-! # The geometry of one lower member on the stored replay

A lower member of the thickness on the zero section of the stored replay
is lifted by the start of the physical chart at the active chart followed
by the replay of the active block with its stored width and selection.
The lift reads the inputs, names and clock of the member, the physical
inputs of the matched prefix, the stored width and the plan of the member,
and its transverse input is negligible against every power of the width.
Source: `05-elimination.tex:233–262,383–400,425–432,636–685,870–926`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Retention (storeClock rightStored storeClock_strict)

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Two free maps reading the same free inputs freeze the same slice. -/
theorem frozenSlice_congr_val {N K k₀ k₀' : ℕ} (f : Fin k₀ → Fin K) (f' : Fin k₀' → Fin K) (hk : k₀ = k₀')
    (same : ∀ j, (f' (Fin.cast hk j)).val = (f j).val) (a : ℕ → Space (N + K)) :
    frozenSlice f a = frozenSlice f' a := by
  subst hk
  have : f' = f := funext fun j => Fin.ext (by simpa using same j)
  rw [this]

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A lower member on the zero section of the stored replay is lifted with
every field of the admitted thickness lift. -/
theorem stored_admitted_lift [flag : Retention.StoreFlag] (solved : SolvedRoomCofinal source) (center : ActiveCenter source)
    {X W W' J K U₀ U E : Endpoint source} {e : ℕ} (i : Fin (X.d+1))
    (Q : Segment X W W') (A₀ : Segment X X U₀) (plain₀ : A₀.Plain)
    (G : Segment X J K) (p : Retention W J) {t₀ : ℕ → ℕ} (w : StageWidth J)
    {refs : Fin center.count ↪ Fin (W.n+W.k)} {pw : ℕ}
    -- the store and the selection of the replaying chart
    (f : PacketFormula (K.d+1) K.n K.m K.k) (adm₀ : Stage.wellFormed K.slots K.anchors f)
    (ok : (K.history.packet f).isSome) (pos : ((K.history.packet f).get ok).Positive)
    (can : Stage.canStore K.slots K.anchors f ok) {t : ℕ → ℕ} (ht : StrictMono t)
    (S₀ : Segment K K ((rightStored f adm₀ ok pos can).selectAnchors t ht)) (plainS : S₀.Plain) (hitsS : S₀.Hits)
    (hS : HEq S₀.atStart (@id (Space (K.n + K.k))))
    {data : PrefixData J}
    (matched : AdmittedThicknessPrefix Q A₀ (G.extend S₀) p t₀ w data refs pw)
    (hret : G.retention = Q.retention.compose p)
    -- the replay
    (out : Retention W' K) {sub : ℕ → ℕ} (replays : out.Replays sub)
    (closed' : ((out.storeRight f adm₀ ok pos can).selectRight ht).Closed ((sub ∘ storeClock f ok can) ∘ t) false)
    {is js : List Instruction}
    (trace : p.Trace out is js) (insOut : out.sameInsertion p)
    (slotsOut : ∀ j : Fin (W.d+1), (out.slot (Fin.castLE (Nat.succ_le_succ Q.earlier.d_le) j)).val = (p.slot j).val)
    -- the sections and the lower start
    (sec₀ : SectionOf U₀ center.physical) (secClock : U₀.indexAt center.physical sec₀.2.2.2.1 = id)
    (hW' : W'.Earlier center.augmented) (restrictClock : W'.indexAt center.augmented hW' = id)
    (strictB : StrictMono center.block.clock)
    (insQ : center.block.retention.sameInsertion Q.retention)
    (Qslots : ∀ j : Fin (X.d+1), ∃ j' : Fin (center.physical.d+1), j'.val = j.val ∧
      (center.block.retention.slot j').val = (Q.retention.slot j).val)
    (g : Retention U₀ W') {sg : ℕ → ℕ} (gclosed : g.Closed (flag := .keep) sg false) (gins : center.block.retention.sameInsertion g)
    (gslots : ∀ j : Fin (U₀.d+1), ∃ j' : Fin (center.physical.d+1), j'.val = j.val ∧
      (center.block.retention.slot j').val = (g.slot j).val)
    (gclock : ∀ᶠ a in atTop, sg (W'.indexAt center.augmented hW' a) =
      U₀.indexAt center.physical sec₀.2.2.2.1 (center.block.clock a))
    (start_of_closed : (g.compose ((out.storeRight f adm₀ ok pos can).selectRight ht)).Closed
      (sg ∘ ((sub ∘ storeClock f ok can) ∘ t)) false →
      (g.compose ((out.storeRight f adm₀ ok pos can).selectRight ht)).Starts
        (sg ∘ ((sub ∘ storeClock f ok can) ∘ t)))
    (galong : g.AlongFree (fun y => Q.retention.project (W.inputAt W' Q.earlier y) =
      X.inputAt U₀ A₀.earlier (g.project y)))
    (longer : U₀.path.length < ((rightStored f adm₀ ok pos can).selectAnchors t ht).path.length)
    -- the zero section of the stored chart
    (cut : SectionOf ((rightStored f adm₀ ok pos can).selectAnchors t ht) U)
    (cutClock : ((rightStored f adm₀ ok pos can).selectAnchors t ht).indexAt U cut.2.2.2.1 = id)
    (q : Retention center.augmented U) (qPass : q.Passive) (qins : q.sameInsertion out)
    (qslots : ∀ (j : Fin (center.augmented.d+1)) (j' : Fin (W'.d+1)), j.val = j'.val → (q.slot j).val = (out.slot j').val)
    -- the widths
    (vK : StageWidth K) (readK : EqOn (vK.current K) (w.current J ∘ G.atStart) K.field.core.realDomain)
    (v : StageWidth ((rightStored f adm₀ ok pos can).selectAnchors t ht)) (regV : v.Regular _) (paidV : v.moderateUnit _)
    (readV : EqOn (v.current _) (vK.current K ∘ S₀.atStart) ((rightStored f adm₀ ok pos can).selectAnchors t ht).field.core.realDomain)
    (expV : HEq v.exponent w.exponent)
    (u : StageWidth U) (readU : EqOn (u.current U) (v.current _ ∘
      ((rightStored f adm₀ ok pos can).selectAnchors t ht).inputAt U cut.2.2.2.1) U.field.core.realDomain)
    (expU : HEq u.exponent w.exponent)
    -- the references, the plan and the center
    (hn : center.augmented.n + 1 = W.n) (hk : center.augmented.k = W.k)
    (hrefs : refs = center.references.trans (sectionLift hn hk))
    (im : center.augmented.m = W.m) (ik : center.augmented.k = W.k)
    (plan : List (PendingStep W.m W.k)) (tolerance : ℕ)
    (hplan : plan = .thickness :: .reorder 0 ::
      ((center.block.shape.map PendingStep.active ++ center.pending).map
        (cast (congrArg₂ PendingStep im ik))).map PendingStep.underThickness)
    (centerRead : Endpoint.RegularCenterRead U₀ center.physical (A₀.outputSlot i matched.physical.slots).val
      center.slot center.multiple sec₀)
    -- the physical width
    {a₀ : ℕ} (dimU : U₀.n = a₀+1) {wc δ : ℕ → ℝ}
    (lastU : ∀ᶠ c in atTop, U₀.anchors.point ((center.block.clock ∘ ((sub ∘ storeClock f ok can) ∘ t)) c)
      (Fin.castAdd U₀.k (Fin.cast dimU.symm (Fin.last a₀))) = wc c)
    (compV : ComparableLogs (v.current _ ∘ ((rightStored f adm₀ ok pos can).selectAnchors t ht).anchors.point) δ)
    (neg : ∀ N : ℕ, ∀ᶠ c in atTop, |wc c| ≤ δ c ^ N) (hδ : ∀ᶠ c in atTop, 0 < δ c ∧ δ c ≤ 1)
    -- the member
    {M order accuracy : ℕ} {fixed : PrefixData U} (C : Segment center.physical U E) (L : Layout C e center.count)
    {st : ℕ}
    (member : MeasuredMember center.slot center.block center.pending center.references q
      ((sub ∘ storeClock f ok can) ∘ t) u M order accuracy fixed C L st)
    (firstC : List.Forall₂ (Shape.extended q.node q.free) center.block.shape
      ((C.changes.take st).filterMap Change.shape)) :
    ∃ R : LiftRequest U₀ ((rightStored f adm₀ ok pos can).selectAnchors t ht) L,
      AdmittedThicknessLift R matched i u plan tolerance ∧
      R.retention = g.compose ((out.storeRight f adm₀ ok pos can).selectRight ht) ∧ R.width = v ∧
      R.mode = .thickness (0 : Space U.n) 0
        (⟨cast (congrArg (fun l => Width (((rightStored f adm₀ ok pos can).selectAnchors t ht).d+1)
          l ((rightStored f adm₀ ok pos can).selectAnchors t ht).m
          ((rightStored f adm₀ ok pos can).selectAnchors t ht).k) cut.1) v,tolerance+3,by omega⟩ :
          ThicknessFloor (((rightStored f adm₀ ok pos can).selectAnchors t ht).d+1) U.n
            ((rightStored f adm₀ ok pos can).selectAnchors t ht).m
            ((rightStored f adm₀ ok pos can).selectAnchors t ht).k) := by
  let K' := (rightStored f adm₀ ok pos can).selectAnchors t ht
  let out' := (out.storeRight f adm₀ ok pos can).selectRight ht
  have start := start_of_closed (Retention.Closed.compose_closed (flag := flag) solved gclosed closed')
  obtain ⟨_,keeps,_,records,_⟩ := member
  obtain ⟨clockC,_,freeC,_,slotC,_⟩ := id keeps
  have hs : StrictMono ((sub ∘ storeClock f ok can) ∘ t) :=
    (replays.strict.comp (storeClock_strict f ok can)).comp ht
  obtain ⟨R,hcenter,haug,hret',hclock,hwidth,hmode⟩ :=
    LiftRequest.of_stored_replay sec₀ secClock hW' restrictClock center.block strictB g gins gslots
      gclock out replays.room f adm₀ ok pos can ht start longer cut cutClock q qins qslots C L hs clockC rfl
      freeC slotC v regV paidV (tolerance+3) (by omega)
  -- the comparisons
  have outPass : out.Passive := replays.passive
  have ins' : out'.sameInsertion p := Retention.sameInsertion.of_storeSelect f adm₀ ok pos can ht insOut
  have gQ : g.sameInsertion Q.retention := Retention.sameInsertion.of_common gins insQ
  have both : (g.compose out').sameInsertion (Q.retention.compose p) :=
    Retention.sameInsertion.compose (p := g) (q := out') gQ ins' A₀.earlier Q.earlier (G.extend S₀).earlier
  have qp : q.sameInsertion p := Retention.sameInsertion_trans qins insOut
  have Rpass : (g.compose out').Passive := g.compose_passive out' gins.2.2.1 outPass
  -- the physical map
  have admission : g.AdmitsThrough out' :=
    (Retention.Closed.admitsAll solved _ le_rfl closed').admitsThrough g
  have along := Retention.stored_lift_comparison A₀.earlier Q.earlier G.earlier Q.retention g
    galong p out replays trace f adm₀ ok pos can ht admission
  have physical := Retention.physical_map_of_stored A₀ plain₀ G Q.retention p hret f adm₀ ok pos can ht S₀ hS
    (g.compose out') along
  refine ⟨R,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,hret',hwidth,hmode⟩
  · rw [hcenter]
    exact centerRead
  · rw [hret']
    exact Rpass
  · rw [hret']
    change (g.compose out').sameInsertion G.retention
    rw [hret]
    exact both
  · intro j
    rw [hret']
    change (G.retention.slot j).val = ((g.compose out').slot (Fin.castLE _ (A₀.retention.slot j))).val
    rw [hret,plain₀.1]
    exact Retention.composed_slot_through Q.earlier center.block.retention Q.retention p g out Qslots gslots slotsOut
      j _ (by simp [Retention.identity])
  · rw [hret']
    exact physical
  · rw [hwidth]
    exact Retention.ambient_width_of_stored G w vK readK S₀ plainS hitsS v readV
  · rw [hwidth,haug]
    exact readU
  · intro N
    have hits := (Retention.Starts.hits R.starts).2
    have unit : ∀ᶠ c in atTop, 0 < R.width.current _ (K'.anchors.point c) ∧ R.width.current _ (K'.anchors.point c) ≤ 1 := by
      rw [hwidth]
      filter_upwards [regV.vanishes.1,regV.vanishes.2.eventually (gt_mem_nhds zero_lt_one)] with a ha hb
      exact ⟨ha,hb.le⟩
    refine LiftRequest.small_of_hits R dimU (hret' ▸ Rpass) hits ?_ (hwidth ▸ compV) neg unit hδ N
    rw [hclock]
    exact lastU
  · refine ⟨_,_,_,_,hmode,?_⟩
    exact (Width.cast_exponent cut.1 v).trans expV
  · rw [hmode]
    rfl
  · intro j
    change R.ambientSlot (L.records j) = _
    have hj : refs j = Hilbert16.CleanRoom.sectionLift hn hk (center.references j) := by
      rw [hrefs]
      rfl
    rw [records j,hj]
    exact LiftRequest.ambientSlot_position R q p qPass insOut.2.2.1 hn hk matched.dimension
      (G.extend S₀).sameFree qp.2.1.symm (center.references j)
  · refine ⟨(center.block.shape.map PendingStep.active ++ center.pending).map (cast (congrArg₂ PendingStep im ik)),
      hplan,?_⟩
    have c₁ := cut.2.2.2.1.counts
    have c₂ := (G.extend S₀).earlier.counts
    exact PendingStep.permits_list_cast im ik (by omega) (by omega) qp.1.symm qp.2.1.symm expU
      (keeps.permits_all firstC)

#print axioms frozenSlice_congr_val
#print axioms stored_admitted_lift

end Hilbert16.CleanRoom
