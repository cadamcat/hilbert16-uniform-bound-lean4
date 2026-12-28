import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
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
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.CenterChartCases
import Hilbert16.CleanRoom.Tools.ClosedPromotedLift
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.PhysicalAxisSelectedExit
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StartRoomWith
import Hilbert16.CleanRoom.Tools.UnboundedResponse
import Hilbert16.CleanRoom.Tools.UnboundedSignedLimit
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.Retest.PrefixSupport
/-! # The visible center at unbounded ratio from a closed calibrated member

At unbounded ratio the transverse value dominates the center scale, so the floor
of the center call is the transverse value itself, and the signed Taylor limit of
the original scalar holds along the hits of the response. One calibrated lower
member over the physical section of the center, selected along those hits, whose
request starts on a strict closed start without quiet stores, keeps the anchors of
its response and has a start room in a power of the promoted scale, gives the
visible chart through the promoted lift.
Source: `05-elimination.tex:233–262,383–401,818–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set LiftRequest Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

section

variable {source : RootCertificate P A}

/-- At unbounded ratio the floor of the center call is the transverse value: the
other alternative, a negligible transverse value, would make the visible center
negligible on the hits of its response. Source: `05-elimination.tex:818–834`. -/
theorem transverse_of_unboundedRatio {Z I E : Endpoint source} (j : Fin (Z.d+1)) (l : ℕ) (hl : 0 < l)
    (mode : Mode) (s : ℕ → ℕ) (w : ℕ → ℝ) (θ : NumericalWidth)
    (floor : floorChoice mode s w θ) (visible : Visible θ (Z.samples j))
    (C : Segment Z I E) (hits : C.Hits) (unit : E.UnitAt (C.outputSlot j hits.slots))
    (nz : ¬ (E.slots (C.outputSlot j hits.slots)).core.tree.array.IsZero)
    (unbounded : UnboundedRatio C hits j l w nz) :
    transverse mode s w θ := by
  rcases floor with direct | ⟨_,small⟩
  · exact direct
  exfalso
  let i := C.outputSlot j hits.slots
  let σ := centerScale E i nz l
  let θ' := alongFloor θ C.index hits.strict
  have samples (a : ℕ) : E.samples i a = Z.samples j (C.index a) := Segment.samples_hit C hits j a
  have visible' : Visible θ' (E.samples i) := by
    obtain ⟨N,hN,bound⟩ := visible.reindex C.index hits.strict
    refine ⟨N,hN,?_⟩
    filter_upwards [bound] with a ha
    rw [samples]
    exact ha
  have small' := negligible_reindex small C.index hits.strict
  have large : ∀ᶠ a in atTop, σ a < |w (C.index a)| := by
    filter_upwards [unbounded 1 one_pos] with a ha
    have h : 1 * σ a < |w (C.index a)| := ha
    rwa [one_mul] at h
  obtain ⟨B,hB,bound⟩ := unit_center_bound E i l hl unit nz
  have loss : Tendsto (fun a => B * θ'.value a) atTop (𝓝 0) := by
    simpa using θ'.tends_zero.const_mul B
  apply visible'.not_negligible
  intro N
  filter_upwards [large,bound,small' (N+1),small' 1,
    loss.eventually (gt_mem_nhds zero_lt_one)] with a hlarge hbound hsmall hunit hloss
  rw [Real.norm_eq_abs] at hsmall hunit
  change |w (C.index a)| ≤ θ'.value a ^ (N+1) at hsmall
  change |w (C.index a)| ≤ θ'.value a ^ 1 at hunit
  rw [Real.norm_eq_abs]
  have hw : |w (C.index a)| ≤ 1 := (by simpa using hunit : |w (C.index a)| ≤ θ'.value a).trans (θ'.small a)
  calc
    |E.samples i a| ≤ B * σ a ^ (2*l) := hbound
    _ ≤ B * |w (C.index a)| ^ (2*l) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (centerScale_pos E i nz l a).le hlarge.le _) (by linarith)
    _ ≤ B * |w (C.index a)| := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      simpa only [pow_one] using pow_le_pow_of_le_one (abs_nonneg _) hw (by omega : 1 ≤ 2*l)
    _ ≤ B * θ'.value a ^ (N+1) := mul_le_mul_of_nonneg_left hsmall (by linarith)
    _ = (B * θ'.value a) * θ'.value a ^ N := by rw [pow_succ]; ring
    _ ≤ θ'.value a ^ N := mul_le_of_le_one_left (pow_nonneg (θ'.positive a).le _) hloss.le

/-- One calibrated lower member over the physical section of the center, selected
along a given clock of hits: its request starts on a strict closed start without
quiet stores, has the promotion mode with fixed conditioning powers, has a start
room bounded below by a power of the promoted scale with its ambient hit closer to
the reference anchor than a power beyond the room, to which power past its
threshold it is calibrated, and the distinguished output of the member is bounded
by its width to the power of the center at the points with the free inputs of an
anchor and ordinary inputs near the base.
Source: `05-elimination.tex:84–98,383–401,636–673,818–869,984–1015`. -/
def ClosedUnboundedMember (X : Endpoint source) (i : Fin (X.d+1)) (r : ℕ) (Z : Endpoint source)
    (j : Fin (Z.d+1)) (l : ℕ) (clock : ℕ → ℕ) (w : ℕ → ℝ) (hits : ℕ → ℕ) : Prop :=
  ∃ (H : ProjectedPhysicalCenter X Z clock w), H.HasAxis i r j l ∧
    (∃ v : ℕ → ℕ, StrictMono v ∧ H.selection = hits ∘ v) ∧
    ∃ (I J D : Endpoint source) (q : ℕ) (C : Segment H.lower J D) (L : Layout C 1 q)
      (R : LiftRequest H.ambient I L) (d a : ℕ) (c : Space a) (p : Promotion a I.m I.k)
      (ξ : Fin 1) (old : Powers) (member : ℕ) (ch : C.Hits) (u : StageWidth J),
      R.retention.Closed R.clock ∧ R.retention.NoQuietStores ∧ R.mode = .promotion d c p ξ ∧
      R.Moderate old 2 ∧ R.SchurAt old 3 member ∧ promotionThreshold old 2 ≤ member ∧
      R.Calibrated ∧
      (∀ x ∈ J.field.core.realDomain,
        u.current J x = R.width.current I (I.inputAt J R.augmented.2.2.2.1 x)) ∧
      C.OutputNear (C.outputSlot (H.selectedSlot j) ch.slots) u (1*(2*l)) ∧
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

/-- The closed calibrated members of the visible center at unbounded ratio, selected
along the hits of the response. Source: `05-elimination.tex:818–869,984–1015`. -/
def ClosedUnboundedMembers (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r δ, 1 < r →
    active X i (.visible δ) r → ∀ Z j l s w θ,
    centerCall X i r (.visible δ) Z j l s w θ → Visible θ (Z.samples j) →
    ∀ (I E : Endpoint origin.prepared) (C : Segment Z I E) (q : ℕ) (L : Layout C 0 q)
      (response : C.VisibleResponse j L)
      (nz : ¬ (E.slots (C.outputSlot j response.regular.1.slots)).core.tree.array.IsZero),
      UnboundedRatio C response.regular.1 j l w nz → ClosedUnboundedMember X i r Z j l s w C.index

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- The visible center at unbounded ratio from the promoted lift and the closed
calibrated members. Source: `05-elimination.tex:233–262,383–401,818–869,984–1015`. -/
theorem unboundedVisible_of_members {origin : RootCertificate P A}
    (lift : ClosedPromotedLiftNear origin.prepared) (members : ClosedUnboundedMembers origin) :
    UnboundedVisible origin := by
  intro given X i r δ high run Z j l s w θ call seen I E C q L response nz unbounded
  have hits := response.regular.1
  have hl : 0 < l := call.1.2.2.2.1
  have trans : transverse (.visible δ) s w θ :=
    transverse_of_unboundedRatio j l hl (.visible δ) s w θ call.2.1 seen C hits response.unit nz unbounded
  obtain ⟨nzX,cLimit,hLimit,limit⟩ :=
    signed_limit_of_unbounded (origin := origin) call trans high C hits response.unit nz unbounded
  obtain ⟨H,axisReceipt,⟨v,hv,sel⟩,I',J,D,q',C',L',R,d,a,c,p,ξ,old,member,ch,u,closed,quiet,mode',
    moderate,schur,threshold,cal,width,field,nearRoom⟩ :=
    members given X i r δ high run Z j l s w θ call seen I E C q L response nz unbounded
  obtain ⟨_,_,_,lpos,multiple,small,_⟩ := call.1
  obtain ⟨s₀,t,hs₀,ht,eq,receipt⟩ := axisReceipt
  obtain ⟨fields,Y,W,J₀,z,start,step,pick,physical,axisH,sect,frame,input,⟨tail,steps,only⟩,b,g,dim,
    jSlot,stored,adjusted⟩ := receipt
  rcases H with ⟨ambient,lower',B,zero,plain,bh,structural,selection,strict,time,selected,transverse⟩
  dsimp only at frame fields physical adjusted input sel
  obtain ⟨BW,HW,rfl⟩ := frame
  obtain ⟨BZ,HZ,rfl,_,_,_⟩ := fields
  have physicalInput : W.inputAt HW.endpoint physical = id := eq_of_heq input
  have active : 0 < B.shape.length := by
    obtain ⟨_,_,_,_,nz',c',L₀,normalize⟩ := axisH
    have split : B.changes.flatMap Change.instructions =
        [.absorb (X.division i nz'),.affine X.b c' L₀] ++
        [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
        Replacement.regular b g 0 ((PacketFormula.deriv (Fin.last J₀.n))^[r-1]
          (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J₀.n+1) Y.m Y.k)) ++ [.select,.select,.adjust] := by
      apply List.append_cancel_left (as := X.instructions)
      rw [B.expands,adjusted,stored,normalize]
      simp only [List.append_assoc]
    exact segment_active_of_affine B (linear := L₀) (u := X.b) (v := c') (by rw [split]; simp)
  let j' : Fin ((Z.select s₀ hs₀).d+1) := ⟨j.val,j.isLt⟩
  have jEq : j'.val = Y.d+1 := jSlot
  subst sel
  have widthRef (a : ℕ) : HW.endpoint.anchors.point a R.center.transverseIndex = (w ∘ C.index) (v a) :=
    transverse a
  have timeB : B.index = (s ∘ C.index) ∘ v := time
  exact lift given.1 i r l high lpos multiple (s ∘ C.index) (w ∘ C.index)
    (small.comp hits.strict.tendsto_atTop) nzX hLimit limit HW HZ R physical physicalInput sect pick tail
    steps only axisH b g dim j' jEq start stored adjusted B bh plain active structural v hv timeB widthRef
    closed quiet mode' moderate schur threshold cal ch u width field δ run nearRoom

#print axioms transverse_of_unboundedRatio
#print axioms unboundedVisible_of_members

end Hilbert16.CleanRoom.InductionCases
