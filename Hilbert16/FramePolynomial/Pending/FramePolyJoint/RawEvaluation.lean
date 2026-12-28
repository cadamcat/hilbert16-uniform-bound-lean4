import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawAgreement
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Input and output evaluations for polynomial raw jets

Source: 03-separation.tex:174–204; 04-calculus.tex:305–313,407–452.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

section Overlay

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) {ι : Type}
  (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)
  (Bin : ∀ e, DifferentiatedPacketBounds
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e))

include hsrc in
/-- Source labels of a requested polynomial raw are present on the larger overlay. -/
theorem frameRawSourceLabel (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : (sign, ⟨j.castSucc, α⟩) ∈ R.labels) (β : Space j.val)
    (hβ : β ∈ polyRawSourcePrefixes A sign p j.castSucc α) :
    (sign, ⟨j.castSucc, β⟩) ∈ X.labels := by
  have hsource : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ polySourceLabels A p R :=
    Finset.mem_biUnion.mpr ⟨(sign, ⟨j.castSucc, α⟩), hα, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
  apply hsrc.1
  exact Finset.mem_union_right _
    (polySourceLabels_mono A p (polyTransitionClosure_refines A p R).1 hsource)

include hsrc in
/-- Each prefix in a raw product has the occurrence of its output,
including the case of an owned use only.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,245–313. -/
theorem frameRawSourceRequested (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩) (β : Space j.val)
    (hβ : β ∈ polyRawSourcePrefixes A sign p j.castSucc α) :
    X.RequestedMainLabel sign ⟨j.castSucc, β⟩ := by
  rcases hα with label | ⟨v,hv,hb,hs,hl,ho⟩
  · exact Or.inl (frameRawSourceLabel A p R X hsrc sign j α label β hβ)
  let w := { v with label := (⟨j.castSucc, β⟩ : PacketLabel m) }
  have hw : w ∈ polySourceDomainUses A p R.domainUses := by
    refine List.mem_flatMap.mpr ⟨v,hv,?_⟩
    rw [hb,hs,hl]
    exact List.mem_map.mpr ⟨β,Finset.mem_toList.mpr hβ,by simp only [w,hs,hb]⟩
  refine Or.inr ⟨w,hsrc.2.2.2.1 w (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (polySourceDomainUses_mono A p
      (polyTransitionClosure_refines A p R).2.2.2.1 w hw)))),
    hb,hs,rfl,?_⟩
  unfold PacketDomainUse.Owned at ho
  rw [hl] at ho
  exact ho

/-- All listed band inputs needed for the finite transition expansion
are read on the intersection of their evaluation domains.
Source: 04-calculus.tex:95–109,141–158,280–313. -/
def frameRawBandDomain (i : ι) (sign : Bool) (j : Fin m) : Set ℂ :=
  {z | ∀ e β, (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ X.labels →
      z ∈ (source e i).domain sign ⟨j.castSucc, β⟩}

/-- The chosen family covers the joint band domain at each admitted point.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109. -/
theorem frameRawBandDomain_mem (i : ι) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ ((T.test i).geometry.room sign j).belowSide)
    (cover : ∀ e, ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).CoverAt
      (source e i).domain (source e i).backgroundRawDomain z) :
    z ∈ frameRawBandDomain A X O hXO T source i sign j :=
  fun e β hβ => (cover e).1 sign _
    (mainDemandAt_same_backstep (T.test i) (PacketRequest.frameOverlay_refines_right hXO) rfl
      (Or.inl ⟨j, β, rfl, hβ, hz⟩))

/-- The band restrictions keep the jets of the actual evaluations.
Source: 04-calculus.tex:95–109,245–313. -/
def frameRawBandInputs (i : ι) (sign : Bool) (j : Fin m) :
    ∀ e β, (sign, ⟨j.castSucc, β⟩) ∈ X.labels →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩)
        (frameRawBandDomain A X O hXO T source i sign j) (T.test i).input :=
  fun e β hβ => liftedEvaluation_restrict ((source e i).raw sign ⟨j.castSucc, β⟩)
    (fun _ hz => hz e β hβ)

include bands in
/-- The band restrictions have the context's lift. -/
theorem frameRawBandInputs_lift (i : ι) (sign : Bool) (j : Fin m) (e : Fin s)
    (β : Space j.val) (hβ : (sign, ⟨j.castSucc, β⟩) ∈ X.labels) :
    (frameRawBandInputs A X O hXO T source i sign j e β hβ).lift = (context i).lift sign j := by
  change ((source e i).raw sign ⟨j.castSucc, β⟩).lift = (context i).lift sign j
  rw [(source e i).raw_lift sign j β]
  exact congrFun (congrFun (bands e i) sign) j

/-- The output evaluation whose raw defects are decomposed. -/
abbrev frameRawOutput (i : ι) :=
  framePolyOverlayEvaluation A p R X O hsrc hXO hRO (T.test i) (context i)
    (fun e => source e i) (fun e => bands e i)

/-- The nonterminal output domain retains precisely the required
operand intersection as a conjunct.
Source: 04-calculus.tex:95–109,245–313. -/
theorem frameRawOutput_operands (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val) :
    (frameRawOutput A p R X O hsrc hXO hRO T context source bands i).domain
      sign ⟨j.castSucc, α⟩ ⊆
      polyOperandRegion A p (fun e => source e i) sign ⟨j.castSucc, α⟩ :=
  fun _ hz => hz.2

/-- For a single raw product the chosen prefixes suffice. This restriction
preserves the original jets, also on the preceding fringe.
Source: 04-calculus.tex:95–109,245–313. -/
def frameRawOperands (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (e : Fin s) (β : Space j.val) (hβ : β ∈ polyRawSourcePrefixes A sign p j.castSucc α) :
    LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩)
      (polyOperandRegion A p (fun e => source e i) sign ⟨j.castSucc, α⟩) (T.test i).input :=
  liftedEvaluation_restrict ((source e i).raw sign ⟨j.castSucc, β⟩)
    (fun _ hz => polyOperandRegion_factor A p (fun e => source e i) hz e β hβ)

include bands in
/-- Restriction to a factor domain keeps the original band determination.
Source: 04-calculus.tex:95–109,245–313. -/
theorem frameRawOperands_lift (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (e : Fin s) (β : Space j.val) (hβ : β ∈ polyRawSourcePrefixes A sign p j.castSucc α) :
    (frameRawOperands A p X O hXO T source i sign j α e β hβ).lift = (context i).lift sign j :=
  ((source e i).raw_lift sign j β).trans (congrFun (congrFun (bands e i) sign) j)

end Overlay

end Hilbert16.FramePolynomial
