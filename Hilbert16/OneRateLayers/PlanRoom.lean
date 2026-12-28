import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.FormalArray
/-!
# Finite plans inside a prescribed ordinary room

A finite plan can shrink its working ordinary room into any open set around
the germ point without changing its labels, uses, truncations or controls.
For a raw jet the room is put inside the chart backgrounds' domain, the
model's ordinary domains and the domains of the finitely many terminal
coefficients used by the request.

Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace FlagChartExtension

variable {D : RealFlagCoordinates F n b}

/-- The germ point has a ball of twice a positive radius in the chart domain. -/
theorem exists_innerRadius (E : FlagChartExtension D) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (fun j => (b j : ℂ)) (2 * ρ) ⊆ E.domain := by
  have germ : (fun j => (b j : ℂ)) ∈ E.domain :=
    E.ball_domain b (Metric.mem_ball_self E.radius_positive)
  obtain ⟨ε, hε, inside⟩ := Metric.isOpen_iff.mp E.domain_open _ germ
  exact ⟨ε / 2, by positivity, by rw [show 2 * (ε / 2) = ε by ring]; exact inside⟩

/-- A fixed ordinary ball with closure in the chart domain. The finite plans
work inside it, so the chart backgrounds are analytic around every planned
closed room. Source: 04-calculus.tex:46–53. -/
def innerRoom (E : FlagChartExtension D) : Set (ComplexSpace n) :=
  Metric.ball (fun j => (b j : ℂ)) (Classical.choose E.exists_innerRadius)

theorem innerRoom_open (E : FlagChartExtension D) : IsOpen E.innerRoom := Metric.isOpen_ball

theorem germ_mem_innerRoom (E : FlagChartExtension D) : (fun j => (b j : ℂ)) ∈ E.innerRoom :=
  Metric.mem_ball_self (Classical.choose_spec E.exists_innerRadius).1

theorem closure_innerRoom (E : FlagChartExtension D) : closure E.innerRoom ⊆ E.domain := by
  obtain ⟨positive, inside⟩ := Classical.choose_spec E.exists_innerRadius
  exact Metric.closure_ball_subset_closedBall.trans
    ((Metric.closedBall_subset_ball (by linarith)).trans inside)

end FlagChartExtension

/-- Shrink the working ordinary room of a plan into an open set around the
germ point and raise its minimal side weight to at least `w`; everything else
is unchanged.
See 03-separation.tex:91–112 and 04-calculus.tex:34–39,46–57,73–77. -/
def shrinkPlanRoom {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) (w : ℝ) : PlannedPacketRequest C R :=
  let room := P.working.ordinary.bounded_refinement_within U hU hb
  let Q := room.choose
  have hQ : Q.larger ⊆ P.working.ordinary.smaller := room.choose_spec.1
  { working := { P.working with
      ordinary := Q
      minimumSideWeight := max P.working.minimumSideWeight w
      minimumSideWeight_positive :=
        lt_max_of_lt_left P.working.minimumSideWeight_positive }
    refines := by
      rcases P.refines with ⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm,
        hjet, htaylor, hback, hsmall, _, hreq⟩
      refine ⟨hlabels, hjoins, hder, huse, le_max_of_le_left hside, heps, htrans, hnorm, hjet,
        htaylor, hback, ?_, ?_, hreq⟩
      · intro x hx
        exact hsmall (hQ (Q.closure_inside (subset_closure hx)))
      · intro x hx
        exact R.ordinary.closure_inside (subset_closure (hsmall (hQ hx)))
    comparisons := P.comparisons
    comparisons_clockFree := P.comparisons_clockFree
    buffer_requests := P.buffer_requests
    safe_interval := P.safe_interval
    collar_window := P.collar_window
    truncation := P.truncation
    child_use := P.child_use
    backgroundTruncation := P.backgroundTruncation
    background_child_use := P.background_child_use
    truncation_terms := P.truncation_terms
    backgroundTruncation_terms := P.backgroundTruncation_terms }

/-- Raise the working jet order of a plan to at least `q`; everything else is unchanged.
See 03-separation.tex:91–112 and 04-calculus.tex:34–39,46–57,73–77. -/
def raisePlanJetOrder {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (q : ℕ) : PlannedPacketRequest C R :=
  { working := { P.working with jetOrder := max P.working.jetOrder q }
    refines := by
      rcases P.refines with ⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm,
        hjet, htaylor, hback, hsmall, hlarge⟩
      exact ⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm, le_max_of_le_left hjet,
        htaylor, hback, hsmall, hlarge⟩
    comparisons := P.comparisons
    comparisons_clockFree := P.comparisons_clockFree
    buffer_requests := P.buffer_requests
    safe_interval := P.safe_interval
    collar_window := P.collar_window
    truncation := P.truncation
    child_use := P.child_use
    backgroundTruncation := P.backgroundTruncation
    background_child_use := P.background_child_use
    truncation_terms := P.truncation_terms
    backgroundTruncation_terms := P.backgroundTruncation_terms }

theorem raisePlanJetOrder_jetOrder {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (q : ℕ) : q ≤ (raisePlanJetOrder P q).working.jetOrder :=
  le_max_right _ _

theorem raisePlanJetOrder_later {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (q : ℕ) (h : LaterRequestExtension O P.working) :
    LaterRequestExtension O (raisePlanJetOrder P q).working := by
  rcases h with ⟨⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm, hjet, htaylor, hback,
    hsmall, hlarge⟩, hepsilon, hsafe, hcollar, hnormal⟩
  exact ⟨⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm, le_max_of_le_left hjet,
    htaylor, hback, hsmall, hlarge⟩, hepsilon, hsafe, hcollar, hnormal⟩

/-- The raised side weight of a shrunk plan. -/
theorem shrinkPlanRoom_sideWeight {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) (w : ℝ) :
    w ≤ (shrinkPlanRoom P U hU hb w).working.minimumSideWeight :=
  le_max_right _ _

theorem shrinkPlanRoom_inside {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) {w : ℝ} :
    (shrinkPlanRoom P U hU hb w).working.ordinary.larger ⊆ U :=
  (P.working.ordinary.bounded_refinement_within U hU hb).choose_spec.2.1

theorem shrinkPlanRoom_old {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) {w : ℝ} :
    (shrinkPlanRoom P U hU hb w).working.ordinary.larger ⊆ P.working.ordinary.larger := fun _ hx =>
  P.working.ordinary.closure_inside
    (subset_closure ((P.working.ordinary.bounded_refinement_within U hU hb).choose_spec.1 hx))

/-- Shrinking the working room keeps every later extension of the working
request. -/
theorem shrinkPlanRoom_later {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) {w : ℝ} (h : LaterRequestExtension O P.working) :
    LaterRequestExtension O (shrinkPlanRoom P U hU hb w).working := by
  have hQ := (P.working.ordinary.bounded_refinement_within U hU hb).choose_spec.1
  rcases h with ⟨⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm, hjet, htaylor, hback,
    hsmall, hlarge, hreq⟩, hepsilon, hsafe, hcollar, hnormal⟩
  refine ⟨⟨hlabels, hjoins, hder, huse, le_max_of_le_left hside, heps, htrans, hnorm, hjet,
    htaylor, hback, ?_, ?_, hreq⟩, hepsilon, hsafe, hcollar, hnormal⟩
  · intro x hx
    exact hsmall (hQ ((P.working.ordinary.bounded_refinement_within U hU hb).choose.closure_inside
      (subset_closure hx)))
  · intro x hx
    exact hlarge (P.working.ordinary.closure_inside (subset_closure (hQ hx)))

/-- The ordinary room of a request can be kept inside an open set: its larger set lies in
the set and its real points lie in the core's ordinary domain. -/
def RoomKeepable (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (U : Set (ComplexSpace n)) : Prop :=
  R.ordinary.larger ⊆ U ∧
    ∀ t : Space n, (fun j => (t j : ℂ)) ∈ R.ordinary.larger → t ∈ C.ordinaryDomain

open scoped Classical in
/-- The request's own ordinary room when it can be kept inside `U`, and `O` otherwise. -/
def fitRoom (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (U : Set (ComplexSpace n)) (O : OrdinaryRoom n b) : OrdinaryRoom n b :=
  if RoomKeepable C R U then R.ordinary else O

theorem fitRoom_of_keepable {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {U : Set (ComplexSpace n)} {O : OrdinaryRoom n b} (h : RoomKeepable C R U) :
    fitRoom C R U O = R.ordinary :=
  if_pos h

theorem fitRoom_of_not {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {U : Set (ComplexSpace n)} {O : OrdinaryRoom n b} (h : ¬ RoomKeepable C R U) :
    fitRoom C R U O = O :=
  if_neg h

/-- Fit the working ordinary room of a plan into an open set around the germ point and raise
its minimal side weight to at least `w`: the request's own room when it can be kept inside the
set, and otherwise the room of `shrinkPlanRoom`; everything else is unchanged. A later request
keeping a fitting room is then planned on that same room.
Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–77`. -/
def fitPlanRoom {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) (w : ℝ) : PlannedPacketRequest C R :=
  { working := { (shrinkPlanRoom P U hU hb w).working with
      ordinary := fitRoom C R U (shrinkPlanRoom P U hU hb w).working.ordinary }
    refines := by
      rcases (shrinkPlanRoom P U hU hb w).refines with ⟨hlabels, hjoins, hder, huse, hside, heps,
        htrans, hnorm, hjet, htaylor, hback, hsmall, hlarge, hreq⟩
      refine ⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm, hjet, htaylor, hback, ?_, ?_,
        hreq⟩
      · by_cases h : RoomKeepable C R U
        · exact (congrArg OrdinaryRoom.smaller (fitRoom_of_keepable h)).subset
        · exact (congrArg OrdinaryRoom.smaller (fitRoom_of_not h)).subset.trans hsmall
      · by_cases h : RoomKeepable C R U
        · exact (congrArg OrdinaryRoom.larger (fitRoom_of_keepable h)).subset
        · exact (congrArg OrdinaryRoom.larger (fitRoom_of_not h)).subset.trans hlarge
    comparisons := (shrinkPlanRoom P U hU hb w).comparisons
    comparisons_clockFree := (shrinkPlanRoom P U hU hb w).comparisons_clockFree
    buffer_requests := (shrinkPlanRoom P U hU hb w).buffer_requests
    safe_interval := (shrinkPlanRoom P U hU hb w).safe_interval
    collar_window := (shrinkPlanRoom P U hU hb w).collar_window
    truncation := (shrinkPlanRoom P U hU hb w).truncation
    child_use := (shrinkPlanRoom P U hU hb w).child_use
    backgroundTruncation := (shrinkPlanRoom P U hU hb w).backgroundTruncation
    background_child_use := (shrinkPlanRoom P U hU hb w).background_child_use
    truncation_terms := (shrinkPlanRoom P U hU hb w).truncation_terms
    backgroundTruncation_terms := (shrinkPlanRoom P U hU hb w).backgroundTruncation_terms }

theorem fitPlanRoom_ordinary {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) (w : ℝ) :
    (fitPlanRoom P U hU hb w).working.ordinary =
      fitRoom C R U (shrinkPlanRoom P U hU hb w).working.ordinary :=
  rfl

theorem fitPlanRoom_sideWeight {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) (w : ℝ) :
    w ≤ (fitPlanRoom P U hU hb w).working.minimumSideWeight :=
  le_max_right _ _

theorem fitPlanRoom_inside {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) {w : ℝ} :
    (fitPlanRoom P U hU hb w).working.ordinary.larger ⊆ U := by
  rw [fitPlanRoom_ordinary]
  by_cases h : RoomKeepable C R U
  · rw [fitRoom_of_keepable h]
    exact h.1
  · rw [fitRoom_of_not h]
    exact shrinkPlanRoom_inside P U hU hb

/-- The real points of a fitted room lie in the core's ordinary domain when those of the old
working room do. -/
theorem fitPlanRoom_source {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) {w : ℝ}
    (hP : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ P.working.ordinary.larger → t ∈ C.ordinaryDomain)
    (t : Space n) (ht : (fun j => (t j : ℂ)) ∈ (fitPlanRoom P U hU hb w).working.ordinary.larger) :
    t ∈ C.ordinaryDomain := by
  rw [fitPlanRoom_ordinary] at ht
  by_cases h : RoomKeepable C R U
  · rw [fitRoom_of_keepable h] at ht
    exact h.2 t ht
  · rw [fitRoom_of_not h] at ht
    exact hP t (shrinkPlanRoom_old P U hU hb ht)

theorem fitPlanRoom_keeps {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) {w : ℝ} (h : RoomKeepable C R U) :
    (fitPlanRoom P U hU hb w).working.ordinary = R.ordinary := by
  rw [fitPlanRoom_ordinary, fitRoom_of_keepable h]

theorem fitPlanRoom_later {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (U : Set (ComplexSpace n)) (hU : IsOpen U)
    (hb : (fun j => (b j : ℂ)) ∈ U) {w : ℝ} (hR : LaterRequestExtension O R)
    (h : LaterRequestExtension O P.working) :
    LaterRequestExtension O (fitPlanRoom P U hU hb w).working := by
  rcases shrinkPlanRoom_later P U hU hb (w := w) h with ⟨⟨hlabels, hjoins, hder, huse, hside, heps,
    htrans, hnorm, hjet, htaylor, hback, hsmall, hlarge, hreq⟩, hepsilon, hsafe, hcollar, hnormal⟩
  refine ⟨⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm, hjet, htaylor, hback, ?_, ?_,
    hreq⟩, hepsilon, hsafe, hcollar, hnormal⟩
  · by_cases hk : RoomKeepable C R U
    · exact (congrArg OrdinaryRoom.smaller (fitRoom_of_keepable hk)).subset.trans
        hR.1.2.2.2.2.2.2.2.2.2.2.2.1
    · exact (congrArg OrdinaryRoom.smaller (fitRoom_of_not hk)).subset.trans hsmall
  · by_cases hk : RoomKeepable C R U
    · exact (congrArg OrdinaryRoom.larger (fitRoom_of_keepable hk)).subset.trans
        hR.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact (congrArg OrdinaryRoom.larger (fitRoom_of_not hk)).subset.trans hlarge

/-- The common domain of the terminal coefficients used by a request: those of its terminal
domain uses and those of its terminal label pairs. -/
def leafCoefficientRoom (A : PacketAtlas Tag F n b) (W : PacketRequest m n k b) :
    Set (ComplexSpace n) := by
  classical
  exact (⋂ u ∈ W.domainUses,
    if h : u.label.1 = Fin.last m then (A.coefficient u.sign (leafExponent u.label h)).domain
    else univ) ∩
    ⋂ l ∈ W.labels,
      if h : l.2.1 = Fin.last m then (A.coefficient l.1 (l.2.terminalExponent h)).domain
      else univ

/-- The connected terminal coefficient room of a request inside an open set:
for every terminal use and every terminal label pair, the connected component of the germ
point in the coefficient's domain intersected with the set. Two holomorphic functions with
the same germ agree on such a component. -/
def leafComponentRoom (A : PacketAtlas Tag F n b) (W : PacketRequest m n k b)
    (U : Set (ComplexSpace n)) : Set (ComplexSpace n) := by
  classical
  exact (⋂ u ∈ W.domainUses,
    if h : u.label.1 = Fin.last m then
      connectedComponentIn ((A.coefficient u.sign (leafExponent u.label h)).domain ∩ U)
        (fun j => (b j : ℂ))
    else univ) ∩
    ⋂ l ∈ W.labels,
      if h : l.2.1 = Fin.last m then
        connectedComponentIn ((A.coefficient l.1 (l.2.terminalExponent h)).domain ∩ U)
          (fun j => (b j : ℂ))
      else univ

end Hilbert16.OneRateLayers
