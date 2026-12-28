import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.SourceMargins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.SourceGapMargin
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.BackgroundLeaves
import Hilbert16.FramePolynomial.BackgroundRooms
import Hilbert16.FramePolynomial.Pending.BackgroundFittedRoomCompact
import Hilbert16.FramePolynomial.Pending.BackgroundFittedRoomContained
import Hilbert16.OneRateLayers.InitialPlanUses
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# Fixed background children, positive margins and ordinary coefficient rooms

Source: 04-calculus.tex:46–49,101–109,141–158,288–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set
open Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (R : PacketRequest m n k b)

/-- The finite differences needed by background children, including their distance from zero. -/
def frameBackgroundGaps : List ℝ :=
  (List.finRange m).flatMap fun l => [true, false].flatMap fun sign =>
    (List.finRange m).flatMap fun j => R.transitions.flatMap fun t =>
      (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms.toList.flatMap
        fun a => [a - t.budget, a]

/-- One positive margin is fixed before any family or its background truncations. -/
def frameBackgroundMargin : ℝ := positiveSourceGapMargin (frameBackgroundGaps C R)

/-- Positive child exponents and positive budget differences dominate the same finite margin. -/
theorem frameBackgroundMargin_spec :
    0 < frameBackgroundMargin C R ∧ frameBackgroundMargin C R ≤ 1 ∧
      ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m),
        t ∈ R.transitions → ∀ a ∈
          (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms,
          (t.budget < a → frameBackgroundMargin C R ≤ a - t.budget) ∧
          (0 < a → frameBackgroundMargin C R ≤ a) := by
  have hmargin := positiveSourceGapMargin_spec (frameBackgroundGaps C R)
  refine ⟨hmargin.1, hmargin.2.1, ?_⟩
  intro l sign j t ht a ha
  have hmem : ∀ d ∈ [a - t.budget, a], d ∈ frameBackgroundGaps C R := by
    intro d hd
    unfold frameBackgroundGaps
    exact List.mem_flatMap.mpr ⟨l, List.mem_finRange l,
      List.mem_flatMap.mpr ⟨sign, by cases sign <;> simp,
        List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
          List.mem_flatMap.mpr ⟨t, ht,
            List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr ha, hd⟩⟩⟩⟩⟩
  constructor
  · intro hlt
    exact hmargin.2.2 _ (hmem _ (by simp)) (sub_pos.mpr hlt)
  · intro hpos
    exact hmargin.2.2 _ (hmem _ (by simp)) hpos

/-- Source preparation requests each selected background child on its parent's fringe,
and intersects both ordinary boxes with fixed rooms inside their finitely many coefficient domains.
The fixed smaller coefficient boxes are recorded alongside the actual coefficient domains. -/
def frameBackgroundSourceRequest : PacketRequest m n k b :=
  { (buildInitialSourcePlan C R).working with
    ordinary := frameBackgroundFittedRoom C R
    ordinaryDomainRequirements := (buildInitialSourcePlan C R).working.ordinaryDomainRequirements ++
      ((frameBackgroundTerminalLeaves C R).map fun x =>
        ((C.backgroundAtlas x.1).coefficient x.2.1 x.2.2).domain) ++
      frameBackgroundRoomRequirements C R }

/-- Background preparation refines the original request. -/
theorem frameBackgroundSourceRequest_refines : R.Refines (frameBackgroundSourceRequest C R) := by
  rcases (buildInitialSourcePlan C R).refines with
    ⟨hl, hd, hj, hu, hw, he, ht, hn, hjo, hto, hb, _, _, hr⟩
  have hroom := frameBackgroundFittedRoom_contained C R
  refine ⟨hl, hd, hj, hu, hw, he, ht, hn, hjo, hto, hb, hroom.1, hroom.2.1, ?_⟩
  intro U hU
  exact List.mem_append_left _ (List.mem_append_left _ (hr U hU))

/-- Background preparation retains all three join controls verbatim. -/
theorem frameBackgroundSourceRequest_controls :
    (frameBackgroundSourceRequest C R).retainedJoins = R.retainedJoins ∧
    (frameBackgroundSourceRequest C R).maximumJoinEpsilon = R.maximumJoinEpsilon ∧
    (frameBackgroundSourceRequest C R).normalizations = R.normalizations := ⟨rfl, rfl, rfl⟩

/-- The prepared labels, domains, transitions and words depend only on the original shape. -/
theorem frameBackgroundSourceRequest_sameShape
    {R' : PacketRequest m n k b} (h : R.SameGrowthShape R') :
    (frameBackgroundSourceRequest C R).SameGrowthShape (frameBackgroundSourceRequest C R') := by
  cases R
  cases R'
  rcases h with ⟨hlabels, huses, htrans, hwords⟩
  dsimp only at hlabels huses htrans hwords
  cases hlabels
  cases huses
  cases htrans
  cases hwords
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The ordinary range lies in one compact set inside every required terminal coefficient domain. -/
theorem frameBackgroundSourceRequest_terminal_compact :
    ∃ K : Set (ComplexSpace n), IsCompact K ∧
      (frameBackgroundSourceRequest C R).ordinary.larger ⊆ K ∧
      ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m),
        t ∈ R.transitions → ∀ (hlast : j.val + 1 = m) a,
          a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms →
          K ⊆ ((C.backgroundAtlas l).coefficient sign
            (castLeaf (PacketLabel.child j 0 a) hlast)).domain := by
  obtain ⟨K, hK, hroom, hcoeff⟩ := frameBackgroundFittedRoom_compact C R
  refine ⟨K, hK, hroom, ?_⟩
  intro l sign j t ht hlast a ha
  exact hcoeff _ (frameBackgroundTerminalLeaves_mem C R l sign j t ht hlast a ha)

/-- Every canonical background child is requested on its parent's fringe.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–158,288–313. -/
theorem frameBackgroundSourceRequest_child_use
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0) (a : ℝ)
    (ha : a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms) :
    ({sign := sign, label := PacketLabel.child j 0 a, backgroundNode := some l,
      owner := j, region := .fringe} : PacketDomainUse m) ∈
      (frameBackgroundSourceRequest C R).domainUses :=
  Hilbert16.OneRateLayers.initialPlan_backgroundUse C R l sign j t ht matchAt a ha

/-- Each nonterminal child is requested at the fringe of its parent. -/
theorem frameBackgroundSourceRequest_child_requested
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0) (a : ℝ)
    (ha : a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms)
    (hj : j.val + 1 < m) :
    RequestedBackgroundLabel (frameBackgroundSourceRequest C R) sign
      ⟨j.val + 1, hj⟩ (Fin.snoc (0 : Space j.val) a) l := by
  exact ⟨_, frameBackgroundSourceRequest_child_use C R l sign j t ht matchAt a ha,
    rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

/-- At a covered point, the original child is present on the actual fringe.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–158,288–313. -/
theorem frameBackgroundSourceRequest_child_domain
    {X : PacketRequest m n k b} (hX : (frameBackgroundSourceRequest C R).Refines X)
    {T : PacketTest F n b X} (E : PacketEvaluation C T)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0) (a : ℝ)
    (ha : a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).fringe)
    (cover : T.CoverAt E.domain E.backgroundRawDomain z) :
    z ∈ E.backgroundRawDomain l sign (PacketLabel.child j 0 a) :=
  cover.2 _ (hX.2.2.2.1 _
    (frameBackgroundSourceRequest_child_use C R l sign j t ht matchAt a ha)) l rfl
    (Or.inr (Or.inl ⟨rfl,rfl⟩)) hz

variable {s : ℕ}

/-- The polynomial source and its matching background cuts preserve the
held items while fitting their ordinary rooms.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,291–313. -/
theorem framePolynomialSource_heldItems (A : PacketTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q) :
    HeldItemsCovered
      (frameBackgroundSourceRequest C
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)))
      (frameBackgroundSourceRequest C
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p Q))) := by
  have raw := polySourceRequest_heldItemsCovered A p (polyTransitionClosure_heldItemsCovered A p kept)
  have source : HeldItemsCovered
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p Q)) :=
    ⟨raw.labels, raw.uses, raw.normalizations, raw.transitions, raw.earlierTransitions⟩
  have background := buildInitialSourcePlan_heldItemsCovered C source
  exact ⟨background.labels, background.uses, background.normalizations,
    background.transitions, background.earlierTransitions⟩

#print axioms framePolynomialSource_heldItems

end Hilbert16.FramePolynomial
