import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Pointwise polynomial coverage on the selected frame -/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- An operand in a growth estimate occurs on the very same part of
the band as the output. A main use retains its owner and region.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,245–313. -/
theorem frameRawGrowthRequest_input (A : PacketTuple C s) (p : PacketPolynomial s)
    {R L : PacketRequest m n k b} {T : PacketTest F n b R}
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (use : T.MainDemandAt L sign α z)
    (β : Space α.1.val) (hb : β ∈ polyRawSourcePrefixes A sign p α.1 α.2) :
    T.MainDemandAt (frameRawGrowthRequest A p L) sign ⟨α.1, β⟩ z := by
  rcases use with ⟨j,v,rfl,hl,hz⟩ | ⟨u,hu,main,rfl,rfl,own,hz⟩
  · have hs : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ polySourceLabels A p L :=
      Finset.mem_biUnion.mpr ⟨(sign, ⟨j.castSucc,v⟩),hl,Finset.mem_image.mpr ⟨β,hb,rfl⟩⟩
    exact .inl ⟨j,β,rfl,Finset.mem_union_right _ hs,hz⟩
  · let v := {u with label := (⟨u.label.1, β⟩ : PacketLabel m)}
    have hv : v ∈ polySourceDomainUses A p L.domainUses := by
      refine List.mem_flatMap.mpr ⟨u,hu,?_⟩
      rw [main]
      exact List.mem_map.mpr ⟨β,Finset.mem_toList.mpr hb,by simp only [v,main]⟩
    exact .inr ⟨v,List.mem_append_right _ hv,main,rfl,rfl,own,hz⟩

/-- Main reads pass to a prepared request on the same test.
Source: 04-calculus.tex:46–77,95–109,245–313. -/
theorem frameMainDemand_mono {R L Q : PacketRequest m n k b} {T : PacketTest F n b R}
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (h : L.Refines Q)
    (use : T.MainDemandAt L sign α z) : T.MainDemandAt Q sign α z := by
  rcases use with ⟨j,v,key,hl,hz⟩ | ⟨u,hu,rest⟩
  · exact .inl ⟨j,v,key,h.1 hl,hz⟩
  · exact .inr ⟨u,h.2.2.2.1 u hu,rest⟩

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) {ι : Type}
  (T : ControlledPacketTests F b O ι) {u : ℕ} (Z : Fin u → FrameAtom C)
  (seed : ∀ e i, PacketEvaluation (Z e).core
    ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i))
  (B : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) u Z seed
    (fun _ _ _ _ => True))
  (c₀ : Fin u) (hc₀ : (Z c₀).core = C)
  (inp : Fin s → Fin u) (hinp : ∀ e, (Z (inp e)).core = A.core e)
  (hseed : ∀ x i sign j, (seed x i).lift sign j = (seed c₀ i).lift sign j)

local notation "Ctx" => frameJointContext B c₀ hc₀
local notation "Inputs" => frameJointInputs A B inp hinp
local notation "Bins" => frameJointInputBounds A B inp hinp
local notation "Bands" => frameJointInputBands A B c₀ hc₀ inp hinp hseed
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T Ctx Inputs Bands
local notation "Tout" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl

local notation "Tin" => T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl

/-- Every input is covered at the common family threshold of the frame.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109. -/
theorem frameJointInputCoverage (i : ι) (z : ℂ)
    (time : ((Tin).test i).InWindow B.commonThreshold z.re) :
    ∀ e, ((Tin).test i).CoverAt (Inputs e i).domain (Inputs e i).backgroundRawDomain z := by
  intro e
  apply (Bins e).coverage
  refine ⟨time.1,?_⟩
  change (boundsCastCore (hinp e) (B.bounds (inp e))).threshold.Ready (T.test i).path z.re
  rw [boundsCastCore_threshold]
  exact B.bounds_ready (inp e) i _ time.2

/-- All the displayed factors and the context live at one and the same
time. The two overlays use the working backstep of the common test.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158,245–313. -/
theorem frameJointOutputCoverage (i : ι) (z : ℂ)
    (time : ((Tout).test i).InWindow B.commonThreshold z.re) :
    ((Tout).test i).CoverAt (Output i).domain (Output i).backgroundRawDomain z := by
  apply framePolyOverlay_coverAt A p R X O hsrc hXO hRO (T.test i) (Ctx i)
    (fun e => Inputs e i) (fun e => Bands e i)
  · apply (boundsCastCore hc₀ (B.bounds c₀)).coverage
    refine ⟨time.1,?_⟩
    rw [boundsCastCore_threshold]
    exact B.bounds_ready c₀ i _ time.2
  · exact frameJointInputCoverage A X O hXO T Z seed B inp hinp i z time

end Hilbert16.FramePolynomial
