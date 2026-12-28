import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.OverlayMonoLeft
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedBandOccurrence
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Polynomial representatives at the selected occurrences -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.Retest
open private packetLabel_eq_leaf raw_lift_of_ne_last from
  Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}
  (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
  (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
  (h : (polyPrepReq A evalMap p R).Refines Q)
  {T : PacketTest F n b Q} (E : PacketEvaluation C T)

/-- A polynomial uses only the operand representatives for the prefixes of
its own occurrence. Terminal leaves use the chosen ordinary coefficient room.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,245–313. -/
theorem polyEvalOfBase_main {z : ℂ} (reads : PolyOperandReadsAt A evalMap p R Q h E z)
    {sign : Bool} {α : PacketLabel m}
    (used : T.MainDemandAt (polyTransitionClosure A p R) sign α z) :
    z ∈ (polyEvalOfBase A evalMap p h E).domain sign α := by
  let W := polyTransitionClosure A p R
  let S := polyOrdinarySourceRequest A p W
  let P := commonSourcePreparation { A with evaluationMap := evalMap } S
  let hSO := PacketRequest.overlay_refines_right (P.refines.trans h)
  let T₀ := T.weaken hSO
  let source : ∀ i, PacketEvaluation (A.core i) T₀ :=
    fun i => polyOperandEvaluation A evalMap p R Q h E i
  have bands : ∀ i, (source i).lift = (E.weaken hSO).lift :=
    fun i => (evalMap i).evaluateOverlay_lift ((P.source i).trans h) E
  have hRS : R.Refines S := (polyTransitionClosure_refines A p R).trans
    (polyOrdinarySourceRequest_refines A p W)
  have hRO := polyOverlay_refines_right A evalMap p h
  exact polyOrdinaryOccurrence A p W (PacketRequest.overlay_mono_left Q hRS)
    (P.refines.trans h).2.2.2.2.2.2.2.2.2.2.2.2.1 (E.weaken hSO) source bands
    (fun i side label used' =>
      reads i side label (PacketTest.mainDemandAt_mono (T.ownerRegion_weaken_subset hSO) used'))
    (mainDemandAt_same_backstep T hRO rfl used)

/-- At each admitted point the main reads are inherited from the finite
input tuple. The background representatives are the original ones.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,245–313. -/
theorem polyEvalOfBase_coverAt {z : ℂ} (reads : PolyOperandReadsAt A evalMap p R Q h E z)
    (base : T.CoverAt E.domain E.backgroundRawDomain z) :
    (T.weaken (polyOverlay_refines_right A evalMap p h)).CoverAt
      (polyEvalOfBase A evalMap p h E).domain (polyEvalOfBase A evalMap p h E).backgroundRawDomain z := by
  have ho := polyOverlay_refines_right A evalMap p h
  constructor
  · intro sign α used
    apply polyEvalOfBase_main A evalMap p h E reads
    have old := PacketTest.mainDemandAt_mono (T.ownerRegion_weaken_subset ho) used
    rcases old with ⟨j, v, rfl, hl, hz⟩ | ⟨u, hu, hb, hs, he, own, hz⟩
    · exact Or.inl ⟨j, v, rfl, Finset.mem_union_left _ hl, hz⟩
    · exact Or.inr ⟨u, List.mem_append_left _ hu, hb, hs, he, own, hz⟩
  · exact (base.weaken ho).2

/-- The selected operand bounds already cover every input read of a
polynomial at their common threshold. Overlaying the request preserves
the evaluation domains, the owner regions and the base backstep.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,245–313. -/
theorem polyOperandReadsOfBounds {ι : Type} (family : ControlledPacketTests F b Q ι)
    (base : ∀ i, PacketEvaluation C (family.test i)) :
    let S := polyOrdinarySourceRequest A p (polyTransitionClosure A p R)
    let P := commonSourcePreparation { A with evaluationMap := evalMap } S
    ∀ B : ∀ e : Fin s, DifferentiatedPacketBounds
        (family.weaken (PacketRequest.overlay_refines_right
          (((evalMap e).refines S).trans ((P.source e).trans h))) rfl)
        (fun i => (evalMap e).evaluateOverlay ((P.source e).trans h) (base i)),
      ∀ (H : RateThreshold m),
      (∀ (e : Fin s) (i : ι) (u : ℝ), H.Ready (family.test i).path u →
        (B e).threshold.Ready (family.test i).path u) →
      ∀ i (z : ℂ), (family.test i).InWindow H z.re →
        PolyOperandReadsAt A evalMap p R Q h (base i) z := by
  intro S P B H ready i z hw e sign α demand
  have ho := PacketRequest.overlay_refines_right (((evalMap e).refines S).trans ((P.source e).trans h))
  exact ((B e).coverage i z ⟨hw.1, ready e i z.re hw.2⟩).1 sign α
    (mainDemandAt_same_backstep (family.test i) ho rfl demand)

/-- Membership of the selected output domain supplies all the operand
representatives in this particular finite convolution.
Source: 04-calculus.tex:95–109,245–313,407–429. -/
theorem polyEvalOfBase_factor {sign : Bool} {j : Fin m} {α : Space j.val}
    (i : Fin s) (β : Space j.val) (hβ : β ∈ polyRawSourcePrefixes A sign p j.castSucc α) :
    (polyEvalOfBase A evalMap p h E).domain sign ⟨j.castSucc, α⟩ ⊆
      (polyOperandEvaluation A evalMap p R Q h E i).domain sign ⟨j.castSucc, β⟩ := by
  let W := polyTransitionClosure A p R
  let S := polyOrdinarySourceRequest A p W
  let P := commonSourcePreparation { A with evaluationMap := evalMap } S
  let hSO := PacketRequest.overlay_refines_right (P.refines.trans h)
  let T₀ := T.weaken hSO
  let source : ∀ i, PacketEvaluation (A.core i) T₀ :=
    fun i => polyOperandEvaluation A evalMap p R Q h E i
  exact fun z hz => polyOperandRegion_factor A p source
    (sign := sign) (j := j) (α := α) hz.2 i β hβ

/-- Only the numerical growth bound reads the extension of a jet by
zero off the operand domains. Source: 04-calculus.tex:95–109,245–313. -/
theorem polyEvalOfBase_jet_off (sign : Bool) (α : PacketLabel m)
    (w : List (ComplexDerivativeSlot (n+k))) {z : ℂ}
    (hz : z ∉ (polyEvalOfBase A evalMap p h E).domain sign α) :
    ((polyEvalOfBase A evalMap p h E).raw sign α).jet w z = 0 := by
  let W := polyTransitionClosure A p R
  let S := polyOrdinarySourceRequest A p W
  let P := commonSourcePreparation { A with evaluationMap := evalMap } S
  let hSO := PacketRequest.overlay_refines_right (P.refines.trans h)
  let T₀ := T.weaken hSO
  let source : ∀ i, PacketEvaluation (A.core i) T₀ :=
    fun i => polyOperandEvaluation A evalMap p R Q h E i
  let depth : Bool → Fin (m + 1) → Tag :=
    fun side => Fin.lastCases (E.terminalLift side) (fun j => E.lift side j)
  let V := T.weaken (polyOverlay_refines_right A evalMap p h)
  let dom := polyOrdinaryCoveredDomain A p V depth sign α ∩ polyOperandRegion A p source sign α
  have opened : IsOpen dom := (polyOrdinaryCoveredDomain_open A p V depth sign α).inter
    (polyOperandRegion_open A p source sign α)
  have cont : ContinuousOn T.input dom :=
    (polyOrdinaryCoveredDomain_continuous A p V depth sign α).mono Set.inter_subset_left
  change z ∉ dom at hz
  change (((polyOrdinaryTerminalCore A p).raw sign α).evaluationOfPointCoverage dom opened
    T.input cont (depth sign α.1) (fun _ hx => hx.1.2)).jet w z = 0
  simp only [LiftedFunction.evaluationOfPointCoverage, evaluationOfLocalCoverage, dif_neg hz]

end Hilbert16.PacketCalculus
