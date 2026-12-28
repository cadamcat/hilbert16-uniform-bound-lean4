import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Local sample transport for prepared evaluations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

open Filter Hilbert16.Blueprint Hilbert16.CleanRoom
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C P Q : PacketCore Tag F n b}

/-- The actual target evaluation covers the sample at its new mark, and its
representatives transfer the germ from the original independent input.
Source: `04-calculus.tex:95–109,223–241`. -/
def AtomSample {U V : PacketRequest m n k b}
    {t : PacketTest F n b U} {u : PacketTest F n b V}
    (E : PacketEvaluation C t) (G : PacketEvaluation C u) (z : ℂ) (a : PacketAtom C) : Prop :=
  z ∈ a.domain G ∧ Transfers a.function (t.input z) (a.evaluation E).lift (a.evaluation G).lift

/-- An operation carries its actual finite local source atoms through the
prepared map. Their owning rooms are retained at the common sample.
Source: `04-calculus.tex:95–109,223–241,245–354`. -/
structure MapSampleTransport (M : LooseEvaluationMap C P) where
  reads : PacketAtom P → List (PacketAtom C)
  occurs : ∀ {R : PacketRequest m n k b} (t : PacketTest F n b R) (a : PacketAtom P) (z : ℂ),
    a.OccursAt t z → ∀ e ∈ reads a, e.OccursAt t z
  paid : ∀ {R U : PacketRequest m n k b} (prepares : (M.prepare R).Refines U)
    {t : PacketTest F n b U} (E : PacketEvaluation C t) (a : PacketAtom P) (z : ℂ),
    z ∈ a.domain (M.evaluateOverlay prepares E) → ∀ e ∈ reads a, z ∈ e.domain E
  matchSample : ∀ {R S U V : PacketRequest m n k b}
    (old : (M.prepare R).Refines U) (next : (M.prepare S).Refines V)
    {t : PacketTest F n b U} {u : PacketTest F n b V}
    (E : PacketEvaluation C t) (G : PacketEvaluation C u) (a : PacketAtom P) (z : ℂ),
    u.input z = t.input z → z ∈ u.ordinary.domain →
    (∀ s j, z ∈ (t.geometry.room s j).domain → z ∈ (u.geometry.room s j).domain) →
    z ∈ a.domain (M.evaluateOverlay old E) →
    (∀ e ∈ reads a, AtomSample E G z e) →
    AtomSample (M.evaluateOverlay old E) (M.evaluateOverlay next G) z a

namespace MapSampleTransport

/-- The identity map keeps every atom at its original source. -/
def identity (C : PacketCore Tag F n b) :
    MapSampleTransport (LooseEvaluationMap.identity C) where
  reads a := [a]
  occurs := by
    intro R t a z occurrence e member
    obtain rfl : e = a := List.mem_singleton.mp member
    exact occurrence
  paid := by
    intro R U ref t E a z old e member
    have eq : e = a := List.mem_singleton.mp member
    subst e
    exact PacketAtom.domain_weaken_subset E
      (PacketRequest.overlay_refines_right ref) a old
  matchSample := by
    intro R S U V old next t u E G a z input ordinary rooms covered atoms
    obtain ⟨there,germ⟩ := atoms a List.mem_cons_self
    let h := PacketRequest.overlay_refines_right next
    refine ⟨?_, ?_⟩
    · cases a with
      | raw => exact there
      | backgroundRaw => exact there
      | cutoff => exact there
      | background side j l => exact u.mem_weaken_domain_of_backstep h rfl there
      | logarithm side j l => exact u.mem_weaken_domain_of_backstep h rfl there
    · cases a <;> exact germ

/-- Composing operations concatenates their actual source reads. Both
overlays keep the base input, backstep and room determinations.
Source: `04-calculus.tex:95–109,223–241,245–354`. -/
def comp {M : LooseEvaluationMap C P} {N : LooseEvaluationMap P Q}
    (first : MapSampleTransport M) (second : MapSampleTransport N)
    (words : PreparationReadsWords N.prepare) : MapSampleTransport (M.comp N words) where
  reads a := (second.reads a).flatMap first.reads
  occurs := by
    intro R t a z occurrence e member
    obtain ⟨middle, seen, needed⟩ := List.mem_flatMap.mp member
    exact first.occurs t middle z (second.occurs t a z occurrence middle seen) e needed
  paid := by
    intro R U prepares t E a z old e member
    obtain ⟨middle,seen,needed⟩ := List.mem_flatMap.mp member
    let pay : (N.prepare R).Refines ((N.prepare R).overlay U) :=
      PacketRequest.overlay_refines_left (PacketRequest.refines_refl _)
        ((M.refines (N.prepare R)).trans prepares)
    have used := second.paid pay (M.evaluateOverlay prepares E) a z old middle seen
    exact first.paid prepares E middle z used e needed
  matchSample := by
    intro R S U V old next t u E G a z input ordinary rooms covered known
    let pay : (N.prepare R).Refines ((N.prepare R).overlay U) :=
      PacketRequest.overlay_refines_left (PacketRequest.refines_refl _) ((M.refines _).trans old)
    let payNext : (N.prepare S).Refines ((N.prepare S).overlay V) :=
      PacketRequest.overlay_refines_left (PacketRequest.refines_refl _) ((M.refines _).trans next)
    let oldRoom := PacketRequest.overlay_refines_right ((M.refines (N.prepare R)).trans old)
    let newRoom := PacketRequest.overlay_refines_right ((M.refines (N.prepare S)).trans next)
    have nested (s : Bool) (j : Fin m) (hz : z ∈ ((t.weaken oldRoom).geometry.room s j).domain) :
        z ∈ ((u.weaken newRoom).geometry.room s j).domain :=
      u.mem_weaken_domain_of_backstep newRoom rfl (rooms s j (t.weaken_domain_subset oldRoom hz))
    apply second.matchSample pay payNext (M.evaluateOverlay old E) (M.evaluateOverlay next G)
      a z input ordinary nested covered
    intro e used
    apply first.matchSample old next E G e z input ordinary rooms
      (second.paid pay (M.evaluateOverlay old E) a z covered e used)
    intro c needed
    exact known c (List.mem_flatMap.mpr ⟨e,used,needed⟩)

end MapSampleTransport

#print axioms MapSampleTransport.identity
#print axioms MapSampleTransport.comp

end Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
