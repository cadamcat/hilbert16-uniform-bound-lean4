import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalJointAssembly
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberConstructors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Selected numerical frame estimates

Source: 03-separation.tex:149–204; 04-calculus.tex:407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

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

local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T
  (frameJointContext B c₀ hc₀) (frameJointInputs A B inp hinp)
  (frameJointInputBands A B c₀ hc₀ inp hinp hseed)
local notation "OutTests" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl
local notation "Prep" => FrameJointPreparation A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed

local notation "Member" => FrameJointNumericalMemberData A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
/-- Equality of frame atoms transports all member data. -/
def FrameJointNumericalMemberData.cast (P : Prep)  {y y' : FrameAtom C}
    (h : y = y') (D : Member P y) : Member P y' := h ▸ D

/-- Transport along atom equality preserves the prescribed growth function. -/
theorem FrameJointNumericalMemberData.cast_growthBound (P : Prep)  {y y' : FrameAtom C}
    (h : y = y') (D : Member P y) :
    (FrameJointNumericalMemberData.cast A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P h D).growthBound =
      D.growthBound := by
  cases h
  rfl


local notation "Cast" => FrameJointNumericalMemberData.cast A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed

/-- Original growth functions are retained literally. -/
theorem frameJointNumericalOriginalMember_growthBound (P : Prep)  (e : Fin u) :
    (frameJointNumericalOriginalMember A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P e).growthBound =
      B.growthBound e := rfl

/-- All actual original cutoff lifts are retained literally. -/
theorem frameJointNumericalOriginalMember_cutoff_lifts (P : Prep)  (e : Fin u) (i : ι) :
    HEq (fun c => (((frameJointNumericalOriginalMember A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      P e).evaluation i).cutoff c).lift)
      (fun c => ((B.evaluation e i).cutoff c).lift) := HEq.rfl

/-- The polynomial's growth bound is the one computed from the given input and context bounds. -/
theorem frameJointNumericalPolynomialMember_growthBound (P : Prep) 
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hG : ∀ e, B.growthBound (inp e) = G e) (hG₀ : B.growthBound c₀ = G₀) :
    (frameJointNumericalPolynomialMember A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      P G G₀ hG hG₀).growthBound = framePolyGrowthBound A p G G₀ := rfl

/-- Atom equality preserves the whole family of actual cutoff lifts. -/
theorem FrameJointNumericalMemberData.cast_cutoff_lifts (P : Prep) 
    {y y' : FrameAtom C} (h : y = y') (D : Member P y) (i : ι) :
    HEq (fun c => (((Cast P h D).evaluation i).cutoff c).lift)
      (fun c => ((D.evaluation i).cutoff c).lift) := by
  cases h
  exact HEq.rfl

/-- Atom equality preserves a canonical raw source truncation. -/
theorem FrameJointNumericalMemberData.cast_transition_canonical (P : Prep) 
    {y y' : FrameAtom C} (h : y = y') (D : Member P y)
    (t : TransitionRequest m) (ht : t ∈ (R.frameOverlay O).transitions)
    (hc : (D.bounds.transition t ht).truncation =
      sourcePrefixTruncation y.core.tree t.sign t.band t.prefixValues t.budget) :
    ((Cast P h D).bounds.transition t ht).truncation =
      sourcePrefixTruncation y'.core.tree t.sign t.band t.prefixValues t.budget := by
  cases h
  exact hc

/-- Atom equality preserves a canonical background source truncation. -/
theorem FrameJointNumericalMemberData.cast_background_transition_canonical (P : Prep) 
    {y y' : FrameAtom C} (h : y = y') (D : Member P y)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ (R.frameOverlay O).transitions)
    (matchAt : t.Matches sign j 0)
    (hc : (D.bounds.background_transition l sign j t ht matchAt).truncation =
      sourcePrefixTruncation (y.core.backgroundAtlas l).tree sign j 0 t.budget) :
    ((Cast P h D).bounds.background_transition l sign j t ht matchAt).truncation =
      sourcePrefixTruncation (y'.core.backgroundAtlas l).tree sign j 0 t.budget := by
  cases h
  exact hc

/-- Choose the actual original member or actual polynomial, transported along its atom equality. -/
def frameJointNumericalSelectedMember
    (P : Prep) 
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hG : ∀ e, B.growthBound (inp e) = G e) (hG₀ : B.growthBound c₀ = G₀)
    {t : ℕ} (Y : Fin t → FrameAtom C) (pick : Fin t → Option (Fin u))
    (hpick : ∀ e x, pick e = some x → Y e = Z x)
    (hnone : ∀ e, pick e = none → Y e = framePolyAtom A p) (e : Fin t) : Member P (Y e) :=
  match h : pick e with
  | none => Cast P (hnone e h).symm
      (frameJointNumericalPolynomialMember A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
        P G G₀ hG hG₀)
  | some x => Cast P (hpick e x h).symm
      (frameJointNumericalOriginalMember A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P x)

local notation "Selected" => frameJointNumericalSelectedMember A p R X O hsrc hXO hRO T Z seed B
  c₀ hc₀ inp hinp hseed

/-- A selected original member is the actual original member under its atom equality. -/
theorem frameJointNumericalSelectedMember_some
    (P : Prep) 
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hG : ∀ e, B.growthBound (inp e) = G e) (hG₀ : B.growthBound c₀ = G₀)
    {t : ℕ} (Y : Fin t → FrameAtom C) (pick : Fin t → Option (Fin u))
    (hpick : ∀ e x, pick e = some x → Y e = Z x)
    (hnone : ∀ e, pick e = none → Y e = framePolyAtom A p) (e : Fin t) (x : Fin u) (hp : pick e = some x) :
    Selected P G G₀ hG hG₀ Y pick hpick hnone e = Cast P (hpick e x hp).symm
      (frameJointNumericalOriginalMember A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P x) := by
  unfold frameJointNumericalSelectedMember
  split
  next h => cases (h.symm.trans hp)
  next x' h =>
    have hx : x' = x := Option.some.inj (h.symm.trans hp)
    subst x'
    rfl

/-- A selected polynomial member is the actual polynomial under its atom equality. -/
theorem frameJointNumericalSelectedMember_none
    (P : Prep) 
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hG : ∀ e, B.growthBound (inp e) = G e) (hG₀ : B.growthBound c₀ = G₀)
    {t : ℕ} (Y : Fin t → FrameAtom C) (pick : Fin t → Option (Fin u))
    (hpick : ∀ e x, pick e = some x → Y e = Z x)
    (hnone : ∀ e, pick e = none → Y e = framePolyAtom A p) (e : Fin t) (hp : pick e = none) :
    Selected P G G₀ hG hG₀ Y pick hpick hnone e = Cast P (hnone e hp).symm
      (frameJointNumericalPolynomialMember A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
        P G G₀ hG hG₀) := by
  unfold frameJointNumericalSelectedMember
  split
  next h => rfl
  next x h => cases (h.symm.trans hp)

/-- A picked member keeps its original growth function. -/
theorem frameJointNumericalSelectedMember_growth_some
    (P : Prep) 
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hG : ∀ e, B.growthBound (inp e) = G e) (hG₀ : B.growthBound c₀ = G₀)
    {t : ℕ} (Y : Fin t → FrameAtom C) (pick : Fin t → Option (Fin u))
    (hpick : ∀ e x, pick e = some x → Y e = Z x)
    (hnone : ∀ e, pick e = none → Y e = framePolyAtom A p) (e : Fin t) (x : Fin u) (hp : pick e = some x) :
    (Selected P G G₀ hG hG₀ Y pick hpick hnone e).growthBound = B.growthBound x := by
  rw [frameJointNumericalSelectedMember_some A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P G G₀ hG hG₀ Y pick hpick hnone e x hp]
  simp only [FrameJointNumericalMemberData.cast_growthBound, frameJointNumericalOriginalMember_growthBound]

/-- A polynomial member has the prescribed polynomial growth function. -/
theorem frameJointNumericalSelectedMember_growth_none
    (P : Prep) 
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hG : ∀ e, B.growthBound (inp e) = G e) (hG₀ : B.growthBound c₀ = G₀)
    {t : ℕ} (Y : Fin t → FrameAtom C) (pick : Fin t → Option (Fin u))
    (hpick : ∀ e x, pick e = some x → Y e = Z x)
    (hnone : ∀ e, pick e = none → Y e = framePolyAtom A p) (e : Fin t) (hp : pick e = none) :
    (Selected P G G₀ hG hG₀ Y pick hpick hnone e).growthBound = framePolyGrowthBound A p G G₀ := by
  rw [frameJointNumericalSelectedMember_none A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P G G₀ hG hG₀ Y pick hpick hnone e hp]
  simp only [FrameJointNumericalMemberData.cast_growthBound, frameJointNumericalPolynomialMember_growthBound]

/-- A selected polynomial keeps its canonical raw source truncations. -/
theorem frameJointNumericalSelectedMember_transition_canonical
    (P : Prep) 
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hG : ∀ e, B.growthBound (inp e) = G e) (hG₀ : B.growthBound c₀ = G₀)
    {t : ℕ} (Y : Fin t → FrameAtom C) (pick : Fin t → Option (Fin u))
    (hpick : ∀ e x, pick e = some x → Y e = Z x)
    (hnone : ∀ e, pick e = none → Y e = framePolyAtom A p) (e : Fin t) (hp : pick e = none)
    (v : TransitionRequest m) (hv : v ∈ (R.frameOverlay O).transitions) :
    ((Selected P G G₀ hG hG₀ Y pick hpick hnone e).bounds.transition v hv).truncation =
      sourcePrefixTruncation (Y e).core.tree v.sign v.band v.prefixValues v.budget := by
  rw [frameJointNumericalSelectedMember_none A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P G G₀ hG hG₀ Y pick hpick hnone e hp]
  apply FrameJointNumericalMemberData.cast_transition_canonical
  exact P.transition_canonical v hv

/-- A selected polynomial keeps its canonical background source truncations. -/
theorem frameJointNumericalSelectedMember_background_transition_canonical
    (P : Prep) 
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hG : ∀ e, B.growthBound (inp e) = G e) (hG₀ : B.growthBound c₀ = G₀)
    {t : ℕ} (Y : Fin t → FrameAtom C) (pick : Fin t → Option (Fin u))
    (hpick : ∀ e x, pick e = some x → Y e = Z x)
    (hnone : ∀ e, pick e = none → Y e = framePolyAtom A p)
    (e : Fin t) (hp : pick e = none) (l : Fin m) (sign : Bool) (j : Fin m)
    (v : TransitionRequest m) (hv : v ∈ (R.frameOverlay O).transitions)
    (matchAt : v.Matches sign j 0) :
    ((Selected P G G₀ hG hG₀ Y pick hpick hnone e).bounds.background_transition l sign j v hv matchAt).truncation =
      sourcePrefixTruncation ((Y e).core.backgroundAtlas l).tree sign j 0 v.budget := by
  rw [frameJointNumericalSelectedMember_none A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P G G₀ hG hG₀ Y pick hpick hnone e hp]
  apply FrameJointNumericalMemberData.cast_background_transition_canonical
  exact P.background_transition_canonical l sign j v hv matchAt

/-- Every selected original member retains the actual original cutoff lifts. -/
theorem frameJointNumericalSelectedMember_cutoff_lifts
    (P : Prep) 
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hG : ∀ e, B.growthBound (inp e) = G e) (hG₀ : B.growthBound c₀ = G₀)
    {t : ℕ} (Y : Fin t → FrameAtom C) (pick : Fin t → Option (Fin u))
    (hpick : ∀ e x, pick e = some x → Y e = Z x)
    (hnone : ∀ e, pick e = none → Y e = framePolyAtom A p) (e : Fin t) (x : Fin u)
    (hp : pick e = some x) (i : ι) :
    HEq (fun c => (((Selected P G G₀ hG hG₀ Y pick hpick hnone e).evaluation i).cutoff c).lift)
      (fun c => ((B.evaluation x i).cutoff c).lift) := by
  rw [frameJointNumericalSelectedMember_some A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P G G₀ hG hG₀ Y pick hpick hnone e x hp]
  exact (FrameJointNumericalMemberData.cast_cutoff_lifts A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
    P (hpick e x hp).symm
    (frameJointNumericalOriginalMember A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P x) i).trans
      (frameJointNumericalOriginalMember_cutoff_lifts A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P x i)

/-- Joint estimates for every selected tuple, with the original growth functions and actual
cutoff lifts, and with both polynomial transitions at the canonical source truncations. -/
theorem frameJointNumericalSelectedEstimates_exists
    (P : Prep) 
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hG : ∀ e, B.growthBound (inp e) = G e) (hG₀ : B.growthBound c₀ = G₀)
    {t : ℕ} (Y : Fin t → FrameAtom C) (pick : Fin t → Option (Fin u))
    (hpick : ∀ e x, pick e = some x → Y e = Z x)
    (hnone : ∀ e, pick e = none → Y e = framePolyAtom A p)
    (seed' : ∀ e i, PacketEvaluation (Y e).core ((OutTests).test i))
    (hs : ∀ e i sign j, (seed' e i).lift sign j = (seed c₀ i).lift sign j) :
    ∃ B' : FrameEstimates OutTests t Y seed' (fun _ _ _ _ => True),
      (∀ e x, pick e = some x → B'.growthBound e = B.growthBound x) ∧
      (∀ e, pick e = none → B'.growthBound e = framePolyGrowthBound A p G G₀) ∧
      (∀ e, pick e = none → ∀ v hv, ((B'.bounds e).transition v hv).truncation =
        sourcePrefixTruncation (Y e).core.tree v.sign v.band v.prefixValues v.budget) ∧
      (∀ e, pick e = none → ∀ l sign j v hv matchAt,
        ((B'.bounds e).background_transition l sign j v hv matchAt).truncation =
          sourcePrefixTruncation ((Y e).core.backgroundAtlas l).tree sign j 0 v.budget) ∧
      ∀ e x, pick e = some x → ∀ i, HEq (fun c => ((B'.evaluation e i).cutoff c).lift)
        (fun c => ((B.evaluation x i).cutoff c).lift) := by
  refine ⟨frameJointNumericalEstimatesOfMembers A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
    P Y (Selected P G G₀ hG hG₀ Y pick hpick hnone) seed' hs, ?_, ?_, ?_, ?_, ?_⟩
  · exact frameJointNumericalSelectedMember_growth_some A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      P G G₀ hG hG₀ Y pick hpick hnone
  · exact frameJointNumericalSelectedMember_growth_none A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      P G G₀ hG hG₀ Y pick hpick hnone
  · exact frameJointNumericalSelectedMember_transition_canonical A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      P G G₀ hG hG₀ Y pick hpick hnone
  · exact frameJointNumericalSelectedMember_background_transition_canonical A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      P G G₀ hG hG₀ Y pick hpick hnone
  · exact frameJointNumericalSelectedMember_cutoff_lifts A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      P G G₀ hG hG₀ Y pick hpick hnone


end Hilbert16.FramePolynomial
