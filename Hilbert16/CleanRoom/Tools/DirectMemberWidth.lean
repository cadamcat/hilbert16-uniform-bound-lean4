import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ClosedIncrementalRetention
import Hilbert16.CleanRoom.Tools.ClosedIncrementalScales
import Hilbert16.CleanRoom.Tools.ClosedLiftParent
import Hilbert16.CleanRoom.Tools.ClosedPhysicalMemberWidth
import Hilbert16.CleanRoom.Tools.ClosedSectionParent
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.MemberSectionParents
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionFinalNumericalValue
import Hilbert16.CleanRoom.Tools.PromotionFinalRowModels
import Hilbert16.CleanRoom.Tools.PromotionFinalTransverse
import Hilbert16.CleanRoom.Tools.PromotionLowerCoordinates
import Hilbert16.CleanRoom.Tools.PromotionPassiveFiberReanchor
import Hilbert16.CleanRoom.Tools.PromotionPassiveFibers
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.Tools.PromotionPhysicalRetainedScales
import Hilbert16.CleanRoom.Tools.PromotionRetainedCalculated
import Hilbert16.CleanRoom.Tools.PromotionSectionIndex
import Hilbert16.CleanRoom.Tools.PromotionSectionParentUnique
import Hilbert16.CleanRoom.Tools.PromotionSectionReconstruction
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The exact physical width on the section parent of a realization

A strict closed start without quiet stores realizes the lower plan of a block
whose start has the physical section of the plan as an ancestor section. When
the realized chart is itself the section of a parent whose transverse anchor
value is, on a tail, the signed physical value of the plan along the realized
clock, that parent carries the whole physical numerical flag: the retained
scales are read from the strict closed comparison of the parents before the
sections, the ordinary and free inputs are the realized lower flag, and the
prescribed primitive rows determine the new dependent scales. The comparison of
the parents retains the full active flag with its local fibers.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:120–155,383–401,636–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open scoped Topology
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Z I V G D : Endpoint source} {θ : NumericalWidth} {B : Segment Z I V} {v : ℕ → ℕ}
  (S : FloorPlan.PhysicalLowerPlan (G := G) B θ v)
  {Y : Fin (I.d+1) → RealPacketField U S.lower.extension.signature S.lower.extension.ordinaryCount S.lower.extension.flag.ordinaryLimit}
  {W : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y W)

private theorem direct_selected_frame {U V : Endpoint source} {s : ℕ → ℕ}
    (h : U.SelectedFields V s) : U.n = V.n ∧ U.k = V.k ∧ U.d = V.d ∧ U.frame = V.frame := by
  obtain ⟨_,_,rfl,_,_,_⟩ := h
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem direct_same_frame {U V : Endpoint source} (h : U.SameCalculatedFields V) : U.m = V.m := by
  obtain ⟨_,_,rfl⟩ := h
  rfl

private theorem direct_signature_of_frame {a b a' b' : ℕ} {F : FlagSignature a b} {G : FlagSignature a' b'}
    (h : (⟨a,b,F⟩ : Σ a b : ℕ, FlagSignature a b) = ⟨a',b',G⟩) : HEq F G := by
  cases h
  rfl

private theorem direct_frame_eq_of_heq {a b a' b' : ℕ} {F : FlagSignature a b} {G : FlagSignature a' b'}
    (ha : a = a') (hb : b = b') (same : HEq F G) :
    (⟨a,b,F⟩ : Σ a b : ℕ, FlagSignature a b) = ⟨a',b',G⟩ := by
  subst a' b'
  rw [eq_of_heq same]

private theorem direct_embedding_val {a a' b b' : ℕ} (dom : a = a') (cod : b = b')
    {f : Fin a ↪o Fin b} {g : Fin a' ↪o Fin b'} (same : HEq f g)
    (i : Fin a) (j : Fin a') (eq : i.val = j.val) : (f i).val = (g j).val := by
  subst a'
  subst b'
  rw [eq_of_heq same,Fin.ext eq]

private theorem direct_read_scale {U G : Endpoint source} (same : U.SameCalculatedFields G)
    {x : Space (U.n+U.k)} {y : Space (G.n+G.k)} (points : HEq y x)
    (i : Fin U.m) (j : Fin G.m) (eq : i.val = j.val) :
    G.field.scale y j = U.field.scale x i := by
  obtain ⟨_,_,rfl⟩ := same
  have point : y = x := eq_of_heq points
  rw [point,← Fin.ext eq]
  rfl

private theorem direct_ord_heq {n n' m : ℕ} (size : n = n') {a : Fin m ↪ Fin n} {b : Fin m ↪ Fin n'}
    (eq : ∀ j, (a j).val = (b j).val) : HEq a b := by
  subst n'
  apply heq_of_eq
  ext j
  exact eq j

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The section parent of a strict closed realization of the lower plan, whose
transverse anchor value is the signed physical value on a tail, realizes the
exact physical numerical width of the plan, and the strict closed comparison of
the parents before the sections retains the full active flag. -/
theorem direct_physical_width {w₀ : ℕ → ℝ} (oldSec : SectionOf G D) (hv : StrictMono v)
    (oldFields : I.SelectedFields D v)
    (signed : ∀ a, G.anchors.point a oldSec.transverseIndex = w₀ (B.clock (v a)))
    (small : Tendsto (w₀ ∘ B.clock ∘ v) atTop (𝓝 0))
    (ancestor : ∃ (U K : Endpoint source) (_ : K.Earlier I) (_ : SectionOf U K)
      (tail : List Instruction), I.instructions = K.instructions ++ tail ∧
      (∀ i ∈ tail, i = .select) ∧ U.SameCalculatedFields G ∧ U.Earlier G)
    (p : Retention I H.endpoint) (t : ℕ → ℕ) (ht : StrictMono t)
    (node : p.node = S.lower.extension.oldNode) (free : p.free = S.lower.free)
    (primitive : ∃ (g : Retention I.first H.endpoint.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (points : ∀ᶠ a in atTop, W.point a = Refinement.point S.lower.extension (t a))
    (closed : p.Closed (S.lower.extension.subsequence ∘ t)) (quiet : p.NoQuietStores)
    (tailJ : Instruction.SelectTail I.instructions → Instruction.SelectTail H.endpoint.instructions)
    (primitiveRows : S.lower.PrimitiveRowsAtStart H.endpoint)
    {Um : Endpoint source} (sec : SectionOf Um H.endpoint)
    (height : ∀ᶠ i in atTop, Um.anchors.point i sec.transverseIndex =
      w₀ (B.clock (S.lower.extension.subsequence (t i)))) :
    ∃ (w : StageWidth Um) (ret : Retention G Um), HEq w S.physical.width ∧ w.Regular Um ∧
      w.moderateUnit Um ∧ w.logRemainder Um ∧ S.physical.ReferenceRowModels Um ∧
      (∀ᶠ i in atTop, w.current Um (Um.anchors.point i) =
        θ.value (B.clock (S.lower.extension.subsequence (t i)))) ∧
      HEq ret.node S.physical.extension.oldNode ∧ HEq ret.free S.physical.free ∧
      HEq ret.ordinary S.physical.extension.retainedOrdinary ∧ ret.Passive ∧ ret.LocalFibers ∧
      HEq ret.node p.node ∧ HEq ret.free p.free ∧
      Um.m = S.physical.extension.scaleCount ∧ Um.k = S.physical.extension.freeCount ∧
      Um.n = S.physical.extension.ordinaryCount ∧ Um.d = G.d ∧
      HEq Um.F S.physical.extension.signature := by
  let s := S.lower.extension.subsequence ∘ t
  let a := S.physical.extension.subsequence ∘ S.time ∘ t
  have ha : StrictMono a := S.physical.extension.strictMono.comp (S.strict.comp ht)
  have clock' : v ∘ a = s := by
    funext i
    exact congrFun S.clock.symm (t i)
  obtain ⟨U₀,K₀,before,sec₀,tail,steps,only,sameOld,oldEarlier⟩ := ancestor
  -- the parents before the sections
  obtain ⟨N,L,earlier,q,time,sect,qclosed,ins,_,names,pos,matchClock,_,rest,restSteps,restFront⟩ :=
    closed.parent_before_section quiet sec₀ before tail steps only
  have tailI : Instruction.SelectTail I.instructions :=
    ⟨U₀.instructions, tail, K₀.n, by rw [steps, sec₀.2.2.2.2], only⟩
  have restOnly : ∀ i ∈ rest, i = .select :=
    (tailJ tailI).rest_selects (pre := N.instructions) (l := L.n) (by rw [restSteps, sect.2.2.2.2]) restFront
  obtain ⟨sameParent,sameSection⟩ := sect.selected_parent_unique sec earlier (Or.inl rfl) rest []
    restSteps (List.append_nil _).symm restOnly (fun _ h => (List.not_mem_nil h).elim)
  subst N
  subst L
  -- the dimensions of the parent
  have sigEq : Um.frame =
      ⟨S.physical.extension.scaleCount,S.physical.extension.freeCount,S.physical.extension.signature⟩ := by
    rw [sec.2.2.2.1.frame_eq]
    exact direct_frame_eq_of_heq S.scaleCount S.freeCount S.signature
  have hm : Um.m = S.physical.extension.scaleCount :=
    congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.1) sigEq
  have hk : Um.k = S.physical.extension.freeCount :=
    congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.2.1) sigEq
  have sig' : HEq Um.F S.physical.extension.signature := direct_signature_of_frame sigEq
  have hn : Um.n = S.physical.extension.ordinaryCount := sec.1.trans S.ordinaryCount
  have hd : Um.d = G.d :=
    sec.2.2.1.trans ((direct_selected_frame oldFields).2.2.1.trans oldSec.2.2.1.symm)
  -- the retained flag of the comparison of the parents
  obtain ⟨ret,retNode,retFree,retOrd,retSlot,retPass⟩ :=
    q.on_calculated_fields sameOld (Endpoint.SameCalculatedFields.refl Um) oldEarlier (Or.inl rfl)
  have pass := retPass qclosed.passive
  have ord : HEq ret.ordinary S.physical.extension.retainedOrdinary := by
    apply direct_ord_heq hn
    intro j
    rw [pass.1,S.physical.retained,hn]
  obtain ⟨g,u,prim,pins⟩ := primitive
  have qins : q.sameInsertion g :=
    ⟨pins.1.trans ins.1.symm, pins.2.1.trans ins.2.1.symm, pins.2.2.1, pins.2.2.2.trans ins.2.2.2.symm⟩
  have fibers : q.LocalFibers :=
    qclosed.localFibers_of_first (q.noQuietStores_of_count names) names
      (sec₀.2.2.2.1.trans before).first_eq (sect.2.2.2.1.trans earlier).first_eq prim qins
  have final := fibers.reanchored sameOld (Endpoint.SameCalculatedFields.refl Um) retNode retFree retOrd retSlot
  -- the retained scales at the anchors of the parent
  have hOld : StrictMono (U₀.indexAt I (sec₀.2.2.2.1.trans before) ∘ v ∘ a) :=
    (Endpoint.indexAt_strictMono _).comp (hv.comp ha)
  have hNew : StrictMono (Um.indexAt H.endpoint (sect.2.2.2.1.trans earlier)) :=
    Endpoint.indexAt_strictMono _
  have sync : ∀ᶠ i in atTop, time (Um.indexAt H.endpoint (sect.2.2.2.1.trans earlier) i) =
      (U₀.indexAt I (sec₀.2.2.2.1.trans before) ∘ v ∘ a) i := by
    filter_upwards [matchClock] with i hi
    exact hi.trans (congrArg (U₀.indexAt I (sec₀.2.2.2.1.trans before)) (congrFun clock' i).symm)
  let j := Fin.cast sec₀.1.symm (Fin.last K₀.n)
  have zero : U₀.b j = 0 := by rw [sec₀.zero_parent_base]; rfl
  have lim : Tendsto ((w₀ ∘ B.clock ∘ v) ∘ a) atTop (𝓝 (U₀.b j)) := by
    rw [zero]
    exact small.comp ha.tendsto_atTop
  have newPos : Fin.castAdd Um.k (q.ordinary j) = sec.transverseIndex := Fin.ext pos
  have scales := q.matched_ordinary_physical_scales qclosed.sameStage hOld hNew sync j lim
  have oldPoint := sec₀.reference_point_of_selected_section oldSec sameOld before tail steps only oldFields signed
  have scalesOut : ∀ᶠ i in atTop, ∀ (z : Fin U₀.m) (oldNode : Fin G.m) (newNode : Fin Um.m),
      oldNode.val = z.val → newNode.val = (q.node z).val →
      Um.field.scale (Um.anchors.point i) newNode = G.field.scale (G.anchors.point (a i)) oldNode := by
    filter_upwards [scales, height] with i hi hh z oldNode newNode ho hn'
    have oldRead := direct_read_scale sameOld (oldPoint (a i)) z oldNode ho.symm
    have right : Um.anchors.point i = Function.update
        (Um.anchors.point (Um.indexAt H.endpoint (sect.2.2.2.1.trans earlier) i))
        (Fin.castAdd Um.k (q.ordinary j)) ((w₀ ∘ B.clock ∘ v) (a i)) := by
      have e1 : Um.indexAt H.endpoint (sect.2.2.2.1.trans earlier) i = i := congrFun sect.index_id i
      rw [e1, newPos]
      symm
      apply Function.update_eq_self_iff.mpr
      rw [hh]
      exact congrArg (fun x => w₀ (B.clock x)) (congrFun clock' i)
    have nodeEq : newNode = q.node z := Fin.ext hn'
    rw [nodeEq, right]
    exact (hi z).trans oldRead.symm
  have oldM : U₀.m = G.m := direct_same_frame sameOld
  have embeddings : HEq q.node S.physical.extension.oldNode := ins.1.trans ((heq_of_eq node).trans S.node)
  have oldScale : ∀ᶠ i in atTop, ∀ (j : Fin G.m) (l : Fin Um.m),
      l.val = (S.physical.extension.oldNode j).val →
      Um.field.scale (Um.anchors.point i) l =
        S.physical.extension.flag.sequence.scale (S.time (t i)) (S.physical.extension.oldNode j) := by
    filter_upwards [scalesOut] with i hi j l eq
    let j₀ := Fin.cast oldM.symm j
    have pos := direct_embedding_val oldM hm embeddings j₀ j rfl
    have read := hi j₀ j l rfl (eq.trans pos.symm)
    have num := S.physical.extension.old_scale (S.time (t i)) j
    change S.physical.extension.flag.sequence.scale (S.time (t i)) (S.physical.extension.oldNode j) =
      G.anchors.flag.scale (a i) j at num
    have gscale : G.field.scale (G.anchors.point (a i)) j = G.anchors.flag.scale (a i) j := by
      rw [RealPacketField.scale_eq_real G.field _ (G.anchors.admissible _)]
      rw [G.field.core.realScale_identity _ (G.anchors.admissible _)]
      exact (G.anchors.flag_scale (a i) j).symm
    exact read.trans (gscale.trans num.symm)
  -- the rows of the new dependent scales
  have qsize : Um.n - U₀.n = S.lower.extension.ordinaryCount - I.n := ins.2.2.2
  have keep : ∀ y ∈ Um.path, KeepsFirst (S.lower.extension.ordinaryCount - I.n) y.instruction := by
    rw [← qsize]
    exact qclosed.keeps
  have rows := FloorPlan.final_row_models S oldSec oldFields sec primitiveRows sec.2.2.2.1.first_eq keep
  -- the ordinary and free inputs at the anchors
  have ordinary : ∀ᶠ i in atTop, ∀ (x : Fin Um.n) (y : Fin S.physical.extension.ordinaryCount),
      x.val = y.val →
      Um.anchors.point i (Fin.castAdd Um.k x) = S.physical.extension.flag.ordinary (S.time (t i)) y := by
    filter_upwards [points, ht.tendsto_atTop.eventually S.ordinaryInputs, height] with i hp values hh x y eq
    by_cases last : x.val = H.endpoint.n
    · have h : Fin.castAdd Um.k x = sec.transverseIndex := Fin.ext last
      rw [h, hh]
      exact (FloorPlan.transverse_of_physical_reference S oldSec signed (t i) y (eq.symm.trans last)).symm
    · have lt : x.val < H.endpoint.n := by
        have := x.isLt
        have := sec.1
        omega
      let iD : Fin H.endpoint.n := ⟨x.val, lt⟩
      have h : Fin.cast sec.1.symm iD.castSucc = x := Fin.ext rfl
      calc
        _ = H.endpoint.anchors.point i (Fin.castAdd H.endpoint.k iD) := by
          rw [← h]
          exact (sec.anchor_ordinary i iD).symm
        _ = S.lower.extension.flag.ordinary (t i) iD := (congrFun hp _).trans (Fin.append_left _ _ _)
        _ = _ := values iD y eq
  have freeIn : ∀ᶠ i in atTop, ∀ (x : Fin Um.k) (y : Fin S.physical.extension.freeCount),
      x.val = y.val →
      Um.anchors.point i (Fin.natAdd Um.n x) =
        S.physical.extension.flag.sequence.scale (S.time (t i)) (S.physical.extension.signature.freeNode y) := by
    filter_upwards [points, ht.tendsto_atTop.eventually S.freeInputs] with i hp values x y eq
    let iD := Fin.cast sec.2.1 x
    have retained : Um.anchors.point i (Fin.natAdd Um.n x) =
        H.endpoint.anchors.point i (Fin.natAdd H.endpoint.n iD) := by
      have r := sec.anchor_free_scale i iD
      rw [H.endpoint.anchors.flag_scale,Um.anchors.flag_scale,packet_real_free_scale,packet_real_free_scale] at r
      exact r.symm
    calc
      _ = H.endpoint.anchors.point i (Fin.natAdd H.endpoint.n iD) := retained
      _ = S.lower.extension.flag.sequence.scale (t i) (S.lower.extension.signature.freeNode iD) :=
        (congrFun hp _).trans (Fin.append_right _ _ _)
      _ = _ := values iD y eq
  -- the exact numerical width
  obtain ⟨w,eq,reg,moderate,log,value,_⟩ := S.physical.final_numerical_value (S.time ∘ t)
    (S.strict.comp ht) hm hk hn hd sig' ordinary freeIn oldScale rows
  refine ⟨w, ret, eq, reg, moderate, log, rows, ?_,
    retNode.trans (ins.1.trans ((heq_of_eq node).trans S.node)),
    retFree.trans (ins.2.1.trans ((heq_of_eq free).trans S.free)), ord, pass, final,
    retNode.trans ins.1, retFree.trans ins.2.1, hm, hk, hn, hd, sig'⟩
  filter_upwards [value, ht.tendsto_atTop.eventually S.exactPhysical] with i hv' he
  exact hv'.trans he

#print axioms direct_physical_width

end Hilbert16.CleanRoom.InductionCases
