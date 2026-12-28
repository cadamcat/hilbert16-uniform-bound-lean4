import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionFinalNumericalValue
import Hilbert16.CleanRoom.Tools.PromotionFinalReferenceInputs
import Hilbert16.CleanRoom.Tools.PromotionFinalRowModels
import Hilbert16.CleanRoom.Tools.PromotionFinalTransverse
import Hilbert16.CleanRoom.Tools.PromotionIncrementalPhysicalScales
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFamily
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Exact calibrated ambient width of the selected lower member

The measured member uses the prescribed numerical lower plan.
Its physical parents recover its entire original numerical flag:
the retained scales are read from the incremental actual parent,
the independent inputs are identical, and the prescribed primitive
row models determine the new dependent scales. Source:
`05-elimination.tex:120–155,383–401,636–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open scoped Topology
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Z I V G D : Endpoint source} {i : Fin (X.d+1)} {r : ℕ} {j : Fin (Z.d+1)} {l : ℕ}
  {s₀ : ℕ → ℕ} {w₀ : ℕ → ℝ} {θ : NumericalWidth} {B : Segment Z I V} {v : ℕ → ℕ}
  (S : FloorPlan.PhysicalLowerPlan (G := G) B θ v)
  {Y : Fin (I.d+1) → RealPacketField U S.lower.extension.signature S.lower.extension.ordinaryCount S.lower.extension.flag.ordinaryLimit}
  {W : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y W)
  {E : Endpoint source} {C : Segment Z H.endpoint E}
  (M : ProjectedPhysicalMember C i r j l s₀ w₀)

private theorem selected_frame {U V : Endpoint source} {s : ℕ → ℕ}
    (h : U.SelectedFields V s) : U.n = V.n ∧ U.k = V.k ∧ U.d = V.d ∧ U.frame = V.frame := by
  obtain ⟨_,_,rfl,_,_,_⟩ := h
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem same_frame {U V : Endpoint source} (h : U.SameCalculatedFields V) : U.m = V.m := by
  obtain ⟨_,_,rfl⟩ := h
  rfl

private theorem signature_of_frame {a b a' b' : ℕ} {F : FlagSignature a b} {G : FlagSignature a' b'}
    (h : (⟨a,b,F⟩ : Σ a b : ℕ, FlagSignature a b) = ⟨a',b',G⟩) : HEq F G := by
  cases h
  rfl

private theorem frame_eq_of_heq {a b a' b' : ℕ} {F : FlagSignature a b} {G : FlagSignature a' b'}
    (ha : a = a') (hb : b = b') (same : HEq F G) :
    (⟨a,b,F⟩ : Σ a b : ℕ, FlagSignature a b) = ⟨a',b',G⟩ := by
  subst a' b'
  rw [eq_of_heq same]

private theorem embedding_val {a a' b b' : ℕ} (dom : a = a') (cod : b = b')
    {f : Fin a ↪o Fin b} {g : Fin a' ↪o Fin b'} (same : HEq f g)
    (i : Fin a) (j : Fin a') (eq : i.val = j.val) : (f i).val = (g j).val := by
  subst a'
  subst b'
  rw [eq_of_heq same,Fin.ext eq]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- The measured physical parent realizes the exact original
physical numerical value, with its prescribed row library and
the complete affine logarithmic width. -/
theorem ProjectedPhysicalMember.physical_width_of_selected_member_on_hits
    (projection : projected X i r Z j l s₀ w₀) (oldSec : SectionOf G D) (hv : StrictMono v)
    (oldFields : I.SelectedFields D v)
    (signed : ∀ a, G.anchors.point a oldSec.transverseIndex = w₀ (B.clock (v a)))
    (ancestor : ∃ (U K : Endpoint source) (before : K.Earlier I) (sec : SectionOf U K)
      (tail : List Instruction), I.instructions = K.instructions ++ tail ∧
      (∀ i ∈ tail, i = .select) ∧ U.SameCalculatedFields G ∧ U.Earlier G)
    (p : Retention I H.endpoint) (t : ℕ → ℕ) (ht : StrictMono t)
    (node : p.node = S.lower.extension.oldNode)
    (points : ∀ᶠ a in atTop, W.point a = Refinement.point S.lower.extension (t a))
    (start : p.LiteralStart (S.lower.extension.subsequence ∘ t))
    (primitiveRows : S.lower.PrimitiveRowsAtStart H.endpoint)
    (clock : ∀ a, C.index a = B.clock
      (S.lower.extension.subsequence (t (H.endpoint.indexAt E C.earlier a)))) :
    ∃ w : StageWidth M.ambient, HEq w S.physical.width ∧ w.Regular M.ambient ∧
      w.moderateUnit M.ambient ∧ w.logRemainder M.ambient ∧
      S.physical.ReferenceRowModels M.ambient ∧
      (∀ᶠ i in atTop, w.current M.ambient (M.ambient.anchors.point i) = θ.value (C.index (M.a i))) ∧
      ∀ᶠ i in atTop, HEq (M.ambient.anchors.flag.scale i)
        (S.physical.extension.flag.sequence.scale (S.time (t (H.endpoint.indexAt E C.earlier (M.a i))))) := by
  let J := H.endpoint
  let s := S.lower.extension.subsequence ∘ t
  let u := J.indexAt E C.earlier ∘ M.a
  have hu : StrictMono u := (Endpoint.indexAt_strictMono C.earlier).comp M.strictA
  let a := S.physical.extension.subsequence ∘ S.time ∘ t ∘ u
  have ha : StrictMono a := S.physical.extension.strictMono.comp (S.strict.comp (ht.comp hu))
  have clock' : v ∘ a = s ∘ u := by
    funext i
    exact congrFun S.clock.symm (t (u i))
  have tick (i : ℕ) : C.index (M.a i) = B.clock (S.lower.extension.subsequence (t (u i))) :=
    clock (M.a i)
  have height (i : ℕ) : M.ambient.anchors.point i M.zeroSection.transverseIndex = (w₀ ∘ B.clock ∘ v) (a i) := by
    rw [M.physicalValue,tick]
    exact congrArg (w₀ ∘ B.clock) (congrFun clock' i).symm
  have oldHeight : ∀ i, G.anchors.point i oldSec.transverseIndex = (w₀ ∘ B.clock ∘ v) i := signed
  have small : Tendsto (w₀ ∘ B.clock ∘ v) atTop (𝓝 0) := by
    obtain ⟨_,_,_,_,_,lim,_⟩ := projection
    exact lim.comp (B.clock_strict.comp hv).tendsto_atTop
  have neq : I ≠ J := by
    intro eq
    have dn := congrArg Endpoint.n eq
    have dk := congrArg Endpoint.k eq
    change I.n = S.lower.extension.ordinaryCount at dn
    change I.k = S.lower.extension.freeCount at dk
    have balance := S.lowerOne
    change S.lower.extension.ordinaryCount + S.lower.extension.freeCount = I.n+I.k+1 at balance
    omega
  obtain ⟨chron,_,_,prim⟩ := start.resolve_left (fun ⟨eq,_,_⟩ => neq eq)
  obtain ⟨U₀,K₀,before,sec,tail,steps,only,sameOld,oldEarlier⟩ := ancestor
  obtain ⟨U₁,K₁,before',sec',R',tail',steps',only',sameNew,adjusted,_⟩ := M.parent
  obtain ⟨q,time,qchron,qprim,ins,scales⟩ :=
    p.incremental_physical_scales chron prim sec before tail steps only sec' before' tail' steps' only'
      oldSec sameOld M.zeroSection sameNew hv ha hu oldFields M.lowerFields clock' small oldHeight height
  have qsize : U₁.n-U₀.n = S.lower.extension.ordinaryCount-I.n := ins.2.2.2
  have keep : ∀ q ∈ M.ambient.path, KeepsFirst (S.lower.extension.ordinaryCount-I.n) q.instruction := by
    apply KeepsFirst.reanchored_parent adjusted
    rw [← qsize]
    exact qchron.keeps
  have first : M.ambient.first = J.first :=
    R'.earlier.first_eq.symm.trans ((sec'.2.2.2.1.trans before').first_eq)
  have rows := FloorPlan.final_row_models S oldSec oldFields M.zeroSection primitiveRows first keep
  have shape := selected_frame (source := source) M.lowerFields
  have oldShape := selected_frame (source := source) oldFields
  have sig : M.ambient.frame = ⟨S.physical.extension.scaleCount,S.physical.extension.freeCount,S.physical.extension.signature⟩ := by
    have h := M.zeroSection.2.2.2.1.frame_eq
    rw [← shape.2.2.2] at h
    change M.ambient.frame = ⟨S.lower.extension.scaleCount,S.lower.extension.freeCount,S.lower.extension.signature⟩ at h
    have same : (⟨S.lower.extension.scaleCount,S.lower.extension.freeCount,S.lower.extension.signature⟩ :
        Σ a b : ℕ, FlagSignature a b) = ⟨S.physical.extension.scaleCount,S.physical.extension.freeCount,S.physical.extension.signature⟩ := by
      exact frame_eq_of_heq S.scaleCount S.freeCount S.signature
    exact h.trans same
  have hm : M.ambient.m = S.physical.extension.scaleCount := congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.1) sig
  have hk : M.ambient.k = S.physical.extension.freeCount := congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.2.1) sig
  have hn : M.ambient.n = S.physical.extension.ordinaryCount := by rw [M.zeroSection.1,← shape.1]; exact S.ordinaryCount
  have hd : M.ambient.d = G.d := by
    rw [M.zeroSection.2.2.1,← shape.2.2.1,oldSec.2.2.1,← oldShape.2.2.1]
    rfl
  have finalHeight : ∀ i (j : Fin S.physical.extension.ordinaryCount), j.val = M.lower.n →
      M.ambient.anchors.point i M.zeroSection.transverseIndex = S.physical.extension.flag.ordinary (S.time (t (u i))) j := by
    intro i j eq
    have dim : M.lower.n = S.lower.extension.ordinaryCount := shape.1.symm
    rw [M.physicalValue,tick]
    exact (FloorPlan.transverse_of_physical_reference S oldSec signed (t (u i)) j (eq.trans dim)).symm
  obtain ⟨ordinary,free⟩ := FloorPlan.final_reference_inputs S H t u ht hu points M.lowerFields M.zeroSection finalHeight
  have oldM : U₀.m = G.m := same_frame (source := source) sameOld
  have newM : U₁.m = S.physical.extension.scaleCount := (same_frame (source := source) sameNew).trans hm
  have embeddings : HEq q.node S.physical.extension.oldNode := ins.1.trans ((heq_of_eq node).trans S.node)
  have oldScale : ∀ᶠ i in atTop, ∀ (j : Fin G.m) (l : Fin M.ambient.m),
      l.val = (S.physical.extension.oldNode j).val →
      M.ambient.field.scale (M.ambient.anchors.point i) l =
        S.physical.extension.flag.sequence.scale (S.time (t (u i))) (S.physical.extension.oldNode j) := by
    filter_upwards [scales] with i hi j l eq
    let j₀ := Fin.cast oldM.symm j
    have pos := embedding_val oldM newM embeddings j₀ j rfl
    have read := hi j₀ j l rfl (eq.trans pos.symm)
    have num := S.physical.extension.old_scale (S.time (t (u i))) j
    change S.physical.extension.flag.sequence.scale (S.time (t (u i))) (S.physical.extension.oldNode j) =
      G.anchors.flag.scale (a i) j at num
    have gscale : G.field.scale (G.anchors.point (a i)) j = G.anchors.flag.scale (a i) j := by
      rw [RealPacketField.scale_eq_real G.field _ (G.anchors.admissible _)]
      rw [G.field.core.realScale_identity _ (G.anchors.admissible _)]
      exact (G.anchors.flag_scale (a i) j).symm
    exact read.trans (gscale.trans num.symm)
  obtain ⟨w,eq,reg,moderate,log,value,allScales⟩ := S.physical.final_numerical_value (S.time ∘ t ∘ u)
    (S.strict.comp (ht.comp hu)) hm hk hn hd (signature_of_frame sig) ordinary free oldScale rows
  refine ⟨w,eq,reg,moderate,log,rows,?_,allScales⟩
  filter_upwards [value,(ht.comp hu).tendsto_atTop.eventually S.exactPhysical] with i hv' he
  exact hv'.trans (he.trans (congrArg θ.value (tick i).symm))

theorem ProjectedPhysicalMember.physical_width_of_selected_member
    (projection : projected X i r Z j l s₀ w₀) (oldSec : SectionOf G D) (hv : StrictMono v)
    (oldFields : I.SelectedFields D v)
    (signed : ∀ a, G.anchors.point a oldSec.transverseIndex = w₀ (B.clock (v a)))
    (ancestor : ∃ (U K : Endpoint source) (before : K.Earlier I) (sec : SectionOf U K)
      (tail : List Instruction), I.instructions = K.instructions ++ tail ∧
      (∀ i ∈ tail, i = .select) ∧ U.SameCalculatedFields G ∧ U.Earlier G)
    (p : Retention I H.endpoint) (t : ℕ → ℕ) (ht : StrictMono t)
    (node : p.node = S.lower.extension.oldNode)
    (points : ∀ᶠ a in atTop, W.point a = Refinement.point S.lower.extension (t a))
    (start : p.LiteralStart (S.lower.extension.subsequence ∘ t))
    (primitiveRows : S.lower.PrimitiveRowsAtStart H.endpoint)
    (clock : C.clock = B.clock ∘ S.lower.extension.subsequence ∘ t) :
    ∃ w : StageWidth M.ambient, HEq w S.physical.width ∧ w.Regular M.ambient ∧
      w.moderateUnit M.ambient ∧ w.logRemainder M.ambient ∧
      S.physical.ReferenceRowModels M.ambient ∧
      (∀ᶠ i in atTop, w.current M.ambient (M.ambient.anchors.point i) = θ.value (C.index (M.a i))) ∧
      ∀ᶠ i in atTop, HEq (M.ambient.anchors.flag.scale i)
        (S.physical.extension.flag.sequence.scale (S.time (t (H.endpoint.indexAt E C.earlier (M.a i))))) := by
  apply M.physical_width_of_selected_member_on_hits S H projection oldSec hv oldFields signed
    ancestor p t ht node points start primitiveRows
  intro a
  change C.clock (H.endpoint.indexAt E C.earlier a) = _
  rw [clock]
  rfl

#print axioms ProjectedPhysicalMember.physical_width_of_selected_member_on_hits
#print axioms ProjectedPhysicalMember.physical_width_of_selected_member

namespace PromotionCall

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Q : PromotionCall origin} {I V G D : Endpoint origin.prepared} {B : Segment Q.Z I V} {v : ℕ → ℕ}
  (S : FloorPlan.PhysicalLowerPlan (G := G) B Q.θ v)
  {Y : Fin (I.d+1) → RealPacketField U S.lower.extension.signature S.lower.extension.ordinaryCount S.lower.extension.flag.ordinaryLimit}
  {W : PacketRegimeWitness (Y 0).core} (H : StageHistory origin.prepared Y W)
  {E : Endpoint origin.prepared} {C : Segment Q.Z H.endpoint E}
  (M : Q.PhysicalMemberReplay C)

theorem physical_width_of_selected_member (oldSec : SectionOf G D) (hv : StrictMono v)
    (oldFields : I.SelectedFields D v)
    (signed : ∀ a, G.anchors.point a oldSec.transverseIndex = Q.w (B.clock (v a)))
    (ancestor : ∃ (U K : Endpoint origin.prepared) (before : K.Earlier I) (sec : SectionOf U K)
      (tail : List Instruction), I.instructions = K.instructions ++ tail ∧
      (∀ i ∈ tail, i = .select) ∧ U.SameCalculatedFields G ∧ U.Earlier G)
    (p : Retention I H.endpoint) (t : ℕ → ℕ) (ht : StrictMono t)
    (node : p.node = S.lower.extension.oldNode)
    (points : ∀ᶠ a in atTop, W.point a = Refinement.point S.lower.extension (t a))
    (start : p.LiteralStart (S.lower.extension.subsequence ∘ t))
    (primitiveRows : S.lower.PrimitiveRowsAtStart H.endpoint)
    (clock : C.clock = B.clock ∘ S.lower.extension.subsequence ∘ t) :
    ∃ w : StageWidth M.ambient, HEq w S.physical.width ∧ w.Regular M.ambient ∧
      w.moderateUnit M.ambient ∧ w.logRemainder M.ambient ∧
      S.physical.ReferenceRowModels M.ambient ∧
      (∀ᶠ i in atTop, w.current M.ambient (M.ambient.anchors.point i) = Q.θ.value (C.index (M.a i))) ∧
      ∀ᶠ i in atTop, HEq (M.ambient.anchors.flag.scale i)
        (S.physical.extension.flag.sequence.scale (S.time (t (H.endpoint.indexAt E C.earlier (M.a i))))) :=
  ProjectedPhysicalMember.physical_width_of_selected_member S H M Q.center.1 oldSec hv oldFields signed
    ancestor p t ht node points start primitiveRows clock

#print axioms physical_width_of_selected_member

end PromotionCall

end Hilbert16.CleanRoom.InductionCases
