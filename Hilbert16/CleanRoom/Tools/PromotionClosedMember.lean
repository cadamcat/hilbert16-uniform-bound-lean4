import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.ChartRecursion
import Hilbert16.CleanRoom.Tools.ClosedPromotedLift
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.FamilyChartCases
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.ProjectedAxisLine
import Hilbert16.CleanRoom.Tools.ProjectedCenterZero
import Hilbert16.CleanRoom.Tools.ProjectedDerivativeStore
import Hilbert16.CleanRoom.Tools.ProjectedNormalization
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ProjectedSignedTaylorLimit
import Hilbert16.CleanRoom.Tools.PromotionChosenPhysicalMember
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionSignedOriginal
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StartRoomWith
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.Retest.PrefixSupport
/-! # The visible mode of the promotion from a closed calibrated member

The signed Taylor limit of the original scalar on the full clock, the
physical center with its axis, and one calibrated lower member over the
physical section whose request starts on a strict closed start without quiet
stores give the visible chart through the promoted lift. So the visible mode
of the promotion reduces to the production of such a member from the coarse
family of the center. Source: `05-elimination.tex:383–401,636–673,836–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set LiftRequest Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

set_option maxHeartbeats 2400000 in
/-- The signed transverse normalization of a negligible center has a nonzero
limit on the whole original clock. Source: `05-elimination.tex:836–869`. -/
theorem signed_limit_of_center {origin : RootCertificate P A} {X Z : Endpoint origin.prepared}
    {i₀ : Fin (X.d+1)} {r : ℕ} {mode : Mode} {j : Fin (Z.d+1)} {l : ℕ} {clock : ℕ → ℕ}
    {w : ℕ → ℝ} {θ : NumericalWidth} (center : centerCall X i₀ r mode Z j l clock w θ)
    (negligible : FloorNegligible θ (Z.samples j)) (trans : transverse mode clock w θ)
    (large : 1 < r) :
    ∃ (nz : ¬ (X.slots i₀).core.tree.array.IsZero) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun a => (X.samples i₀ (clock a) / X.leadingSize i₀ nz (clock a)) / w a ^ r) atTop (𝓝 c) := by
  obtain ⟨_,hs,tick,lpos,multiple,_,raw⟩ := center.1
  let v : ℕ → ℕ := id
  have hv : StrictMono v := strictMono_id
  apply Reached.elim raw
  intro Y hY
  apply Reached.elim hY
  intro W hW
  apply Reached.elim hW
  intro J hJ
  obtain ⟨z,j₀,a,b,u,start,step,pick,axis,center,dim,ambient,slot,slot',stored,sectionEq,⟨tail,tailEq,only⟩,read⟩ := hJ
  let h := (start.trans step).trans pick
  let s := Y.indexAt Z h ∘ v
  have sStrict : StrictMono s := (Endpoint.indexAt_strictMono h).comp hv
  let x := Y.inputAt Z h ∘ Z.anchors.point ∘ v
  have t := h.tracks_anchors
  have track : Tracks Y.anchors.point Y.b x s :=
    ⟨t.1.comp hv.tendsto_atTop,t.2.1.comp hv.tendsto_atTop,fun ε he => hv.tendsto_atTop.eventually (t.2.2 ε he)⟩
  have inside : ∀ᶠ i in atTop, x i ∈ Y.field.core.realDomain := Eventually.of_forall fun i => h.inside _ (Z.anchors.admissible _)
  obtain ⟨noAdjust,keep⟩ := projected_suffix_keeps b u start step pick stored sectionEq tail tailEq only
  have last : z.val = a := by have := axis.2.2.2.1; omega
  have same (i : ℕ) (j : Fin (Y.n+Y.k)) (ne : j ≠ Fin.castAdd Y.k z) : x i j = Y.anchors.point (s i) j :=
    projected_pullback_off_axis h ambient last noAdjust keep (v i) j ne
  have allInstructions : Z.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)) ++ [.restrict a] ++ tail := by
    rw [tailEq,sectionEq,stored]
  have sumRead : Z.instructions[Y.instructions.length]? = some (.absorb
      ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))) := by
    rw [allInstructions]
    simp only [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,List.singleton_append]
    rfl
  have derivativeRead : Z.instructions[Y.instructions.length+1]? = some (.absorb
      ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) := by
    rw [allInstructions]
    simp only [List.append_assoc,List.getElem?_append_right (by omega : Y.instructions.length ≤ Y.instructions.length+1),Nat.add_sub_cancel_left]
    rfl
  obtain ⟨dslot,idx,zero⟩ := Endpoint.projected_center_derivative_zero b u step pick stored sectionEq
  have gap (i : ℕ) : ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
      (Y.slots (Fin.last Y.d)).value (x i) = 0 := by
    have eq := Endpoint.projected_derivative_store h ambient last sumRead derivativeRead dslot idx
      (Z.anchors.point (v i)) (Z.anchors.admissible _)
    exact eq.symm.trans (zero _ (Z.anchors.admissible _))
  have bound : ∀ᶠ i in atTop, Y.history.value ((PacketFormula.base (Fin.last Y.d)).centerSum z r l (r-1)) (x i)
      ≤ (alongFloor θ v hv).value i ^ (2*(2*l)) := by
    filter_upwards [hv.tendsto_atTop.eventually (negligible (2*(2*l)))] with i hi
    have get := h.stored ((PacketFormula.base (Fin.last Y.d)).centerSum z r l (r-1)) sumRead j
      (slot'.trans slot) (Z.anchors.point (v i)) (Z.anchors.admissible _)
    change Z.samples j (v i) = Y.history.value _ (x i) at get
    rw [← get]
    change Z.samples j (v i) ≤ θ.value (v i) ^ (2*(2*l))
    exact (le_abs_self _).trans hi
  have hInput (i : ℕ) : derivativeValues Y z r (s i) = w (v i) := by
    rw [read (v i)]
    congr 1
    apply Y.history.strict.injective
    calc Y.index (s i) = Z.index (v i) := (congrFun h.index_eq (v i)).symm
      _ = J.index (J.indexAt Z pick (v i)) := congrFun pick.index_eq _
      _ = W.index (W.indexAt J step (J.indexAt Z pick (v i))) := congrFun step.index_eq _
      _ = Y.index (Y.indexAt W start (W.indexAt J step (J.indexAt Z pick (v i)))) := congrFun start.index_eq _
  obtain ⟨c,hc,lim⟩ := signed_limit_of_projected_line axis.2.2.1 large multiple lpos s sStrict x track inside same
    (alongFloor θ v hv) gap bound (w ∘ v) (fun i => (trans.1 (v i)).symm) hInput
  let hX := axis.1.trans h
  have sameClock (i : ℕ) : X.indexAt Z hX i = clock i := by
    apply X.history.strict.injective
    exact (congrFun hX.index_eq i).symm.trans (tick i)
  obtain ⟨nz,factor⟩ := axis_factor axis
  have exactFactor (i : ℕ) : X.samples i₀ (clock (v i)) = X.leadingSize i₀ nz (clock (v i)) * Y.samples (Fin.last Y.d) (s i) := by
    have eq := factor (s i)
    have readClock : X.indexAt Y axis.1 (s i) = clock (v i) := by
      apply X.history.strict.injective
      calc X.index (X.indexAt Y axis.1 (s i)) = Y.index (s i) := (congrFun axis.1.index_eq (s i)).symm
        _ = Z.index (v i) := (congrFun h.index_eq (v i)).symm
        _ = X.index (clock (v i)) := tick (v i)
    rwa [readClock] at eq

  refine ⟨nz,c,hc,lim.congr fun i => ?_⟩
  change Y.samples (Fin.last Y.d) (s i) / w (v i)^r =
    (X.samples i₀ (clock (v i)) / X.leadingSize i₀ nz (clock (v i))) / w (v i)^r
  have leadNZ : X.leadingSize i₀ nz (clock (v i)) ≠ 0 := Real.exp_ne_zero _
  rw [exactFactor,mul_div_cancel_left₀ _ leadNZ]

section

variable {source : RootCertificate P A}

/-- The selected physical section has the distinguished slot of the center. -/
def ProjectedPhysicalCenter.slot {X Z : Endpoint source} {clock : ℕ → ℕ} {w : ℕ → ℝ}
    (H : ProjectedPhysicalCenter X Z clock w) (j : Fin (Z.d+1)) : Fin (H.lower.d+1) :=
  ⟨j.val,by
    obtain ⟨_,_,eq,_,_,_⟩ := H.fields
    have count := congrArg Endpoint.d eq.symm
    change H.lower.d = Z.d at count
    rw [count]
    exact j.isLt⟩

/-- One calibrated lower member over the physical section of the center: its
lift request starts on a strict closed start without quiet stores, has the
promotion mode with its fixed conditioning powers, the distinguished output of
the member is bounded by its width to the power of the center at the points with
the free inputs of an anchor and ordinary inputs near the base, and the request
has a start room bounded below by a power of the promoted scale with its ambient
hit closer to the reference anchor than a power beyond the room, to which power
past its threshold it is calibrated. Source: `05-elimination.tex:383–401,636–673,836–869,984–1015`. -/
def ClosedVisibleMember (X : Endpoint source) (i : Fin (X.d+1)) (r : ℕ) (Z : Endpoint source)
    (j : Fin (Z.d+1)) (l : ℕ) (clock : ℕ → ℕ) (w : ℕ → ℝ) : Prop :=
  ∃ (H : ProjectedPhysicalCenter X Z clock w), H.HasAxis i r j l ∧
    ∃ (I J D : Endpoint source) (q : ℕ) (C : Segment H.lower J D) (L : Layout C 1 q)
      (R : LiftRequest H.ambient I L) (d a : ℕ) (c : Space a) (p : Promotion a I.m I.k)
      (ξ : Fin 1) (old : Powers) (member : ℕ) (hits : C.Hits) (u : StageWidth J),
      R.retention.Closed R.clock ∧ R.retention.NoQuietStores ∧ R.mode = .promotion d c p ξ ∧
      R.Moderate old 2 ∧ R.SchurAt old 3 member ∧ promotionThreshold old 2 ≤ member ∧
      R.Calibrated ∧
      (∀ x ∈ J.field.core.realDomain,
        u.current J x = R.width.current I (I.inputAt J R.augmented.2.2.2.1 x)) ∧
      C.OutputNear (C.outputSlot (H.slot j) hits.slots) u (1*(2*l)) ∧
      R.NearStartRoom (promotionThreshold old 2)

private theorem segment_active_of_affine {X E : Endpoint source} (C : Segment X X E)
    {a : ℕ} {u v : Space a} {linear : Space a ≃L[ℝ] Space a}
    (mem : Instruction.affine u v linear ∈ C.changes.flatMap Change.instructions) : 0 < C.shape.length := by
  by_contra! h
  have empty : C.shape = [] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨c,hc,step⟩ := List.mem_flatMap.mp mem
  have no : c.shape = none := by
    cases e : c.shape with
    | none => rfl
    | some sh =>
      have hit : sh ∈ C.shape := List.mem_filterMap.mpr ⟨c,hc,e⟩
      rw [empty] at hit
      exact (List.not_mem_nil hit).elim
  obtain ⟨i,eq,keeps⟩ : ∃ i, c.instructions = [i] ∧ i.keepsInputs := by
    cases c <;> simp [Change.shape] at no <;> exact ⟨_,rfl,trivial⟩
  rw [eq,List.mem_singleton] at step
  rw [← step] at keeps
  exact keeps

end

/-- The closed calibrated members of the visible mode of the promotion, for
every call of it with the coarse family of the center.
Source: `05-elimination.tex:636–673,836–869,984–1015`. -/
def ClosedVisibleMembers (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r δ, 1 < r →
    active X i (.visible δ) r → ∀ Z j l s w θ,
    centerCall X i r (.visible δ) Z j l s w θ → FloorNegligible θ (Z.samples j) →
    CoarseFamily Z j θ → transverse (.visible δ) s w θ →
    ClosedVisibleMember X i r Z j l s w

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- A closed calibrated member over the physical center gives the visible
chart through the promoted lift. Source: `05-elimination.tex:233–245,710–748,836–869`. -/
theorem visible_chart_of_closed_member {origin : RootCertificate P A}
    (lift : ClosedPromotedLiftNear origin.prepared) (given : available origin)
    {X Z : Endpoint origin.prepared} {i : Fin (X.d+1)} {r : ℕ} {mode : Mode} {j : Fin (Z.d+1)}
    {l : ℕ} {clock : ℕ → ℕ} {w : ℕ → ℝ} {θ : NumericalWidth} (high : 1 < r)
    (center : centerCall X i r mode Z j l clock w θ) (negligible : FloorNegligible θ (Z.samples j))
    (trans : transverse mode clock w θ) {δ : NumericalWidth} (act : active X i (.visible δ) r)
    (member : ClosedVisibleMember X i r Z j l clock w) :
    VisibleChart X i := by
  obtain ⟨nz,cLimit,hLimit,limit⟩ := signed_limit_of_center (origin := origin) center negligible trans high
  obtain ⟨_,_,_,lpos,multiple,small,_⟩ := center.1
  obtain ⟨H,axisReceipt,I,J,D,q,C,L,R,d,a,c,p,ξ,old,prec,hits,u,closed,quiet,mode',moderate,schur,
    threshold,cal,width,field,nearRoom⟩ := member
  obtain ⟨s,t,hs,ht,eq,receipt⟩ := axisReceipt
  obtain ⟨fields,Y,W,J₀,z,start,step,pick,physical,axisH,sect,frame,input,⟨tail,steps,only⟩,b,g,dim,
    jSlot,stored,adjusted⟩ := receipt
  rcases H with ⟨ambient,lower,B,zero,plain,bh,structural,selection,strict,time,selected,transverse⟩
  dsimp only at frame fields physical adjusted input
  obtain ⟨BW,HW,rfl⟩ := frame
  obtain ⟨BZ,HZ,rfl,_,_,_⟩ := fields
  have physicalInput : W.inputAt HW.endpoint physical = id := eq_of_heq input
  have active : 0 < B.shape.length := by
    obtain ⟨_,_,_,_,nz',c',L',normalize⟩ := axisH
    have split : B.changes.flatMap Change.instructions =
        [.absorb (X.division i nz'),.affine X.b c' L'] ++
        [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
        Replacement.regular b g 0 ((PacketFormula.deriv (Fin.last J₀.n))^[r-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J₀.n+1) Y.m Y.k)) ++ [.select,.select,.adjust] := by
      apply List.append_cancel_left (as := X.instructions)
      rw [B.expands,adjusted,stored,normalize]
      simp only [List.append_assoc]
    exact segment_active_of_affine B (linear := L') (u := X.b) (v := c') (by rw [split]; simp)
  let j' : Fin ((Z.select s hs).d+1) := ⟨j.val,j.isLt⟩
  have jEq : j'.val = Y.d+1 := jSlot
  have widthRef (a : ℕ) : HW.endpoint.anchors.point a R.center.transverseIndex = w (selection a) :=
    transverse a
  exact lift given.1 i r l high lpos multiple clock w small nz hLimit limit HW HZ R physical
    physicalInput sect pick tail steps only axisH b g dim j' jEq start stored adjusted B bh plain
    active structural selection strict time widthRef closed quiet mode' moderate schur threshold cal
    hits u width field δ act nearRoom

/-- The visible mode of the promotion from the promoted lift and the closed
calibrated members. Source: `05-elimination.tex:818–869,984–1015`. -/
theorem promote_visible_chart_of_members {origin : RootCertificate P A}
    (lift : ClosedPromotedLiftNear origin.prepared) (members : ClosedVisibleMembers origin) :
    PromoteVisibleChart origin := by
  intro given X i r δ high act Z j l s w θ call neg fam trans _
  exact visible_chart_of_closed_member lift given high call neg trans act
    (members given X i r δ high act Z j l s w θ call neg fam trans)

#print axioms signed_limit_of_center
#print axioms visible_chart_of_closed_member
#print axioms promote_visible_chart_of_members

end Hilbert16.CleanRoom.InductionCases
