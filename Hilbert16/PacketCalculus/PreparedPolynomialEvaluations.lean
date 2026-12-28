import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.PacketCalculus.Pending.RawSourcePrefixes
import Hilbert16.PacketCalculus.Pending.SourceRequestRefinement
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Polynomial evaluation from finitely prepared original sources

One actual common test supplies original evaluations for the finite source
request. The polynomial is evaluated on that same test after forgetting the
auxiliary demands. Every source use retains the consumer's actual region.
Source: 04-calculus.tex:95–127,245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set Filter

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Actual common evaluations on the finite prepared source request give
exactly the requested polynomial coverage. Lift agreement is required only
at the finite source occurrences, including any requested terminal uses.
Source: 04-calculus.tex:95–127,245–313. -/
theorem polyRequestedCoverageOfPreparedSources
    (A : PacketTuple C s) (p : PacketPolynomial s) (R : PacketRequest m n k b)
    (T : PacketTest F n b (polySourceRequest A p R))
    (source : ∀ i, PacketEvaluation (A.core i) T)
    (depthLift : Bool → Fin (m + 1) → Tag)
    (lifts : ∀ i sign α, (sign, α) ∈ polySourceOccurrences A p R →
      ((source i).raw sign α).lift = depthLift sign α.1) :
    ∀ sign α z, (∀ i, T.InWindow (source i).coverageThreshold z.re) →
      T.MainDemandAt R sign α z → z ∈ polyRawCoveredDomain A p T depthLift sign α := by
  intro sign α z windows demand
  rcases demand with ⟨j, α, rfl, hlabel, hz⟩ | ⟨v, hv, hbg, rfl, rfl, hvalid, hz⟩
  · refine ⟨polyTestBandSource T sign j z hz.1, ?_⟩
    change polyRawSourceCoverage A sign (depthLift sign j.castSucc) (T.input z)
      p ⟨j.castSucc, α⟩
    apply (polyRawSourceCoverage_iff_prefixes A p sign j.castSucc α
      (depthLift sign j.castSucc) (T.input z)).mpr
    intro β hβ i
    have hsource : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ polySourceLabels A p R := by
      apply Finset.mem_biUnion.mpr
      exact ⟨(sign, ⟨j.castSucc, α⟩), hlabel, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
    have hrequested : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈
        (polySourceRequest A p R).labels :=
      Finset.mem_union_right _ hsource
    have hdomain := (source i).requested_band sign j β hrequested ⟨hz, windows i⟩
    obtain ⟨r, _⟩ := ((source i).raw sign ⟨j.castSucc, β⟩).sample_representative hdomain
    exact ⟨⟨r.representative, r.contains,
      r.same_lift.trans (lifts i sign _ (Finset.mem_union_left _ hsource))⟩⟩
  · refine ⟨polyTestBandSource T v.sign v.owner z (T.ownerRegion_subset_domain _ _ _ hz), ?_⟩
    change polyRawSourceCoverage A v.sign (depthLift v.sign v.label.1) (T.input z) p v.label
    apply (polyRawSourceCoverage_iff_prefixes A p v.sign v.label.1 v.label.2
      (depthLift v.sign v.label.1) (T.input z)).mpr
    intro β hβ i
    let u : PacketDomainUse m := { v with label := ⟨v.label.1, β⟩ }
    have hsource : u ∈ polySourceDomainUses A p R.domainUses := by
      apply List.mem_flatMap.mpr
      refine ⟨v, hv, ?_⟩
      rw [hbg]
      exact List.mem_map.mpr ⟨β, Finset.mem_toList.mpr hβ, by simp only [u, hbg]⟩
    have hrequested : u ∈ (polySourceRequest A p R).domainUses :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hsource))
    have hup : u.backgroundNode = none := hbg
    have hdomain := (source i).requested_domains u hrequested
    rw [hup] at hdomain
    have hmem : z ∈ (source i).domain v.sign ⟨v.label.1, β⟩ := hdomain hvalid ⟨hz, windows i⟩
    have hoccurrence : (v.sign, (⟨v.label.1, β⟩ : PacketLabel m)) ∈
        polySourceOccurrences A p R := by
      apply Finset.mem_union_right
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hsource, rfl⟩)
    obtain ⟨r, _⟩ := ((source i).raw v.sign ⟨v.label.1, β⟩).sample_representative hmem
    exact ⟨⟨r.representative, r.contains, r.same_lift.trans (lifts i v.sign _ hoccurrence)⟩⟩

/-- Finite preparation and actual same-input source evaluations construct
the polynomial evaluation, retaining the original shared sources and all
independent jets. On this path a single later time suffices for the
finite tuple and its original backgrounds.
Source: 03-separation.tex:91–112 and 04-calculus.tex:95–127,245–313. -/
def polyEvaluationOfPreparedSources
    (A : PacketTuple C s) (p : PacketPolynomial s) (R : PacketRequest m n k b)
    (T : PacketTest F n b (polySourceRequest A p R)) (E : PacketEvaluation C T)
    (source : ∀ i, PacketEvaluation (A.core i) T)
    (depthLift : Bool → Fin (m + 1) → Tag)
    (bandLift : ∀ sign j, depthLift sign j.castSucc = E.lift sign j)
    (terminal_eq : ∀ sign, depthLift sign (Fin.last m) = E.terminalLift sign)
    (lifts : ∀ i sign α, (sign, α) ∈ polySourceOccurrences A p R →
      ((source i).raw sign α).lift = depthLift sign α.1) :
    PacketEvaluation (polyPacketCore A p) (T.weaken (polySourceRequest_refines A p R)) :=
  let U := T.weaken (polySourceRequest_refines A p R)
  let base := E.weaken (polySourceRequest_refines A p R)
  have ready : ∀ᶠ u in atTop, E.coverageThreshold.Ready T.path u ∧
      ∀ i, (source i).coverageThreshold.Ready T.path u :=
    E.coverage_ready.and (eventually_all.mpr fun i => (source i).coverage_ready)
  let cut := (eventually_atTop.mp ready).choose
  let H : RateThreshold m := ⟨[(.sinceAnchor, cut - T.path.anchor)]⟩
  have reached : ∀ u, U.InWindow H u → U.InWindow base.coverageThreshold u ∧
      ∀ i, T.InWindow (source i).coverageThreshold u := by
    intro u hu
    have hc := hu.2 _ (List.mem_singleton_self _)
    change cut - T.path.anchor ≤ u - T.path.anchor at hc
    have gates := (eventually_atTop.mp ready).choose_spec u ((sub_le_sub_iff_right _).mp hc)
    exact ⟨⟨hu.1, gates.1⟩, fun i => ⟨hu.1, gates.2 i⟩⟩
  let dom := polyRawCoveredDomain A p U depthLift
  let cov := polyRequestedCoverageOfPreparedSources A p R T source depthLift lifts
  { base with
    domain := dom
    domain_open := polyRawCoveredDomain_open A p U depthLift
    raw := fun sign α => ((polyPacketCore A p).raw sign α).evaluationOfPointCoverage
      (dom sign α) (polyRawCoveredDomain_open A p U depthLift sign α) U.input
      (polyRawCoveredDomain_continuous A p U depthLift sign α)
      (depthLift sign α.1) (fun z hz => (polyRawSourceCoverage_iff A p sign α
        (depthLift sign α.1) (T.input z)).mp hz.2)
    raw_lift := fun sign j _ => bandLift sign j
    raw_terminal_lift := fun sign _ => terminal_eq sign
    coverageThreshold := H
    coverage_ready := by
      filter_upwards [eventually_ge_atTop cut] with u hu
      intro e he
      obtain rfl := List.mem_singleton.mp he
      exact sub_le_sub_right hu T.path.anchor
    requested_band := fun sign j α hl z hz =>
      cov sign _ z (reached z.re hz.2).2 (Or.inl ⟨j, α, rfl, hl,
        T.ownerRegion_weaken_subset (polySourceRequest_refines A p R) _ _ _ hz.1⟩)
    requested_domains := by
      intro v hv
      cases hb : v.backgroundNode <;> simp only [hb]
      · intro ho z hz
        exact cov v.sign _ z (reached z.re hz.2).2 (Or.inr ⟨v, hv, hb, rfl, rfl, ho,
          T.ownerRegion_weaken_subset (polySourceRequest_refines A p R) _ _ _ hz.1⟩)
      · intro ho z hz
        exact (base.coverAtOfWindow (reached z.re hz.2).1).2 v hv _ hb ho hz.1 }

/-- Band lift agreement automatically gives every nonterminal source lift.
Only the finitely requested terminal lifts need separate agreement.
Source: 04-calculus.tex:95–127,245–313. -/
def polyEvaluationOfPreparedBandSources
    (A : PacketTuple C s) (p : PacketPolynomial s) (R : PacketRequest m n k b)
    (T : PacketTest F n b (polySourceRequest A p R)) (E : PacketEvaluation C T)
    (source : ∀ i, PacketEvaluation (A.core i) T)
    (bands : ∀ i, (source i).lift = E.lift) (terminalLift : Bool → Tag)
    (terminal_base : ∀ sign, terminalLift sign = E.terminalLift sign)
    (terminal : ∀ i sign ν,
      (sign, PacketLabel.leaf m ν) ∈ polySourceOccurrences A p R →
      ((source i).raw sign (PacketLabel.leaf m ν)).lift = terminalLift sign) :
    PacketEvaluation (polyPacketCore A p) (T.weaken (polySourceRequest_refines A p R)) := by
  let depthLift : Bool → Fin (m + 1) → Tag :=
    fun sign => Fin.lastCases (terminalLift sign) (fun j => E.lift sign j)
  refine polyEvaluationOfPreparedSources A p R T E source depthLift ?_ ?_ ?_
  · intro sign j
    simp [depthLift]
  · intro sign
    simpa [depthLift] using terminal_base sign
  · intro i sign α hα
    rcases α with ⟨d, a⟩
    revert a
    refine Fin.lastCases ?_ (fun j => ?_) d
    · intro a hα
      simpa [depthLift, PacketLabel.leaf] using terminal i sign a hα
    · intro a _
      simp only [depthLift, Fin.lastCases_castSucc, (source i).raw_lift sign j a]
      exact congrFun (congrFun (bands i) sign) j

/-- A common preparation refines each actual source preparation of the
fixed request; no monotonicity of the preparation maps is required.
Source: 04-calculus.tex:95–127,245–313. -/
structure CommonSourcePreparation (A : LooseSourceTuple C s)
    (R : PacketRequest m n k b) where
  request : PacketRequest m n k b
  refines : R.Refines request
  source : ∀ i, ((A.evaluationMap i).prepare R).Refines request
  controlsLoose : RequestControlsLoose request R

/-- The ordinary set common to a request and finitely many prepared requests. -/
def commonOrdinarySet (R : PacketRequest m n k b) (reqs : Fin s → PacketRequest m n k b) :
    Set (ComplexSpace n) :=
  R.ordinary.smaller ∩ ⋂ i, (reqs i).ordinary.smaller

theorem commonOrdinarySet_open (R : PacketRequest m n k b)
    (reqs : Fin s → PacketRequest m n k b) : IsOpen (commonOrdinarySet R reqs) :=
  R.ordinary.smaller_open.inter (isOpen_iInter_of_finite fun i => (reqs i).ordinary.smaller_open)

theorem germ_mem_commonOrdinarySet (R : PacketRequest m n k b)
    (reqs : Fin s → PacketRequest m n k b) :
    (fun j => (b j : ℂ)) ∈ commonOrdinarySet R reqs :=
  ⟨R.ordinary.contains_germ, mem_iInter.mpr fun i => (reqs i).ordinary.contains_germ⟩

/-- The larger rooms common to a request and finitely many prepared requests. -/
def commonLargerSet (R : PacketRequest m n k b) (reqs : Fin s → PacketRequest m n k b) :
    Set (ComplexSpace n) :=
  R.ordinary.larger ∩ ⋂ i, (reqs i).ordinary.larger

private theorem joinSlack_pos {l : List ℝ} {a : ℝ} (ha : 0 < a) (hl : ∀ x ∈ l, 0 < x) :
    0 < l.foldr min a := by
  induction l with
  | nil => exact ha
  | cons x xs ih =>
      exact lt_min (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))

private theorem joinSlack_le {l : List ℝ} {a : ℝ} : ∀ x ∈ l, l.foldr min a ≤ x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih x hx)

private theorem joinSlack_le_init {l : List ℝ} {a : ℝ} : l.foldr min a ≤ a := by
  induction l with
  | nil => exact le_rfl
  | cons y ys ih => exact (min_le_right _ _).trans ih

/-- The room common to a request and finitely many prepared requests: the intersection of their
smaller rooms inside the intersection of their larger rooms, with the least slack. It reads no
radius from the rooms, so a room inside each of them lies inside it.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def joinRoom (R : PacketRequest m n k b) (reqs : Fin s → PacketRequest m n k b) :
    OrdinaryRoom n b where
  smaller := commonOrdinarySet R reqs
  larger := commonLargerSet R reqs
  smaller_open := commonOrdinarySet_open R reqs
  larger_open :=
    R.ordinary.larger_open.inter (isOpen_iInter_of_finite fun i => (reqs i).ordinary.larger_open)
  smaller_convex :=
    R.ordinary.smaller_convex.inter (convex_iInter fun i => (reqs i).ordinary.smaller_convex)
  larger_convex :=
    R.ordinary.larger_convex.inter (convex_iInter fun i => (reqs i).ordinary.larger_convex)
  contains_germ := germ_mem_commonOrdinarySet R reqs
  compact_closure :=
    R.ordinary.compact_closure.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  larger_compact_closure :=
    R.ordinary.larger_compact_closure.of_isClosed_subset isClosed_closure
      (closure_mono inter_subset_left)
  closure_inside := fun z hz =>
    ⟨R.ordinary.closure_inside (closure_mono inter_subset_left hz),
      mem_iInter.mpr fun i => (reqs i).ordinary.closure_inside
        (closure_mono (inter_subset_right.trans (iInter_subset _ i)) hz)⟩
  slack := ((List.finRange s).map fun i => (reqs i).ordinary.slack).foldr min R.ordinary.slack
  slack_positive := joinSlack_pos R.ordinary.slack_positive fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact (reqs i).ordinary.slack_positive
  slack_ball := fun z hz => by
    refine subset_inter ((Metric.ball_subset_ball joinSlack_le_init).trans
      (R.ordinary.slack_ball z (closure_mono inter_subset_left hz))) (subset_iInter fun i => ?_)
    exact (Metric.ball_subset_ball
      (joinSlack_le _ (List.mem_map_of_mem (List.mem_finRange i)))).trans
      ((reqs i).ordinary.slack_ball z
        (closure_mono (inter_subset_right.trans (iInter_subset _ i)) hz))

/-- Sublist closure of a finite union of sublist-closed word sets. -/
theorem sublistClosed_biUnion {α : Type} [DecidableEq α] {ι : Type} (S : Finset ι)
    (D : ι → Finset (List α)) (hD : ∀ i, SublistClosed (D i)) : SublistClosed (S.biUnion D) := by
  intro w hw v hv
  obtain ⟨i, hi, hwi⟩ := Finset.mem_biUnion.mp hw
  exact Finset.mem_biUnion.mpr ⟨i, hi, hD i w hwi v hv⟩

/-- Join a request with finitely many prepared requests: union of their
labels, uses, transitions, derivative words and ordinary domain requirements, the largest jet
and Taylor orders, the other controls of `R`, and the room common to all their rooms
(`joinRoom`). The join is monotone in its inputs. -/
def joinPreparedRequests (R : PacketRequest m n k b) (reqs : Fin s → PacketRequest m n k b) :
    PacketRequest m n k b :=
  { R with
    labels := R.labels ∪ Finset.univ.biUnion fun i => (reqs i).labels
    domainUses := R.domainUses ++ (List.finRange s).flatMap fun i => (reqs i).domainUses
    transitions := R.transitions ++ (List.finRange s).flatMap fun i => (reqs i).transitions
    derivatives := R.derivatives ∪ Finset.univ.biUnion fun i => (reqs i).derivatives
    derivatives_sublist := R.derivatives_sublist.union
      (sublistClosed_biUnion _ _ fun i => (reqs i).derivatives_sublist)
    jetOrder := max R.jetOrder (Finset.univ.sup fun i => (reqs i).jetOrder)
    taylorOrder := max R.taylorOrder (Finset.univ.sup fun i => (reqs i).taylorOrder)
    ordinary := joinRoom R reqs
    ordinaryDomainRequirements := R.ordinaryDomainRequirements ++
      (List.finRange s).flatMap fun i => (reqs i).ordinaryDomainRequirements }

theorem joinPreparedRequests_larger_subset (R : PacketRequest m n k b)
    (reqs : Fin s → PacketRequest m n k b) :
    (joinPreparedRequests R reqs).ordinary.larger ⊆ commonLargerSet R reqs :=
  Subset.rfl

theorem joinPreparedRequests_smaller_subset (R : PacketRequest m n k b)
    (reqs : Fin s → PacketRequest m n k b) :
    (joinPreparedRequests R reqs).ordinary.smaller ⊆ commonOrdinarySet R reqs :=
  Subset.rfl

theorem joinPreparedRequests_smaller_subset_larger (R : PacketRequest m n k b)
    (reqs : Fin s → PacketRequest m n k b) :
    (joinPreparedRequests R reqs).ordinary.smaller ⊆ (joinPreparedRequests R reqs).ordinary.larger :=
  subset_closure.trans (joinPreparedRequests R reqs).ordinary.closure_inside

theorem joinPreparedRequests_refines_base (R : PacketRequest m n k b)
    (reqs : Fin s → PacketRequest m n k b) : R.Refines (joinPreparedRequests R reqs) := by
  refine ⟨Finset.subset_union_left, Subset.rfl, Finset.subset_union_left,
    fun _ hu => List.mem_append_left _ hu, le_rfl, fun _ => le_rfl,
    fun _ ht => List.mem_append_left _ ht, Subset.rfl, le_max_left _ _, le_max_left _ _, le_rfl,
    ?_, ?_, fun _ hU => List.mem_append_left _ hU⟩
  · exact (joinPreparedRequests_smaller_subset R reqs).trans inter_subset_left
  · exact (joinPreparedRequests_larger_subset R reqs).trans inter_subset_left

theorem joinPreparedRequests_refines_member (R : PacketRequest m n k b)
    (reqs : Fin s → PacketRequest m n k b) (hctrl : ∀ i, RequestControlsLoose (reqs i) R)
    (i : Fin s) :
    (reqs i).Refines (joinPreparedRequests R reqs) := by
  have hin : commonOrdinarySet R reqs ⊆ (reqs i).ordinary.smaller :=
    inter_subset_right.trans (iInter_subset _ i)
  have hinL : commonLargerSet R reqs ⊆ (reqs i).ordinary.larger :=
    inter_subset_right.trans (iInter_subset _ i)
  have h := hctrl i
  refine ⟨?_, h.retainedJoins.subset,
    fun w hw => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hw⟩), ?_,
    h.minimumSideWeight.le, fun j => (congrFun h.maximumJoinEpsilon j).ge, ?_,
    h.normalizations.subset,
    le_max_of_le_right (Finset.le_sup (f := fun i => (reqs i).jetOrder) (Finset.mem_univ i)),
    le_max_of_le_right (Finset.le_sup (f := fun i => (reqs i).taylorOrder) (Finset.mem_univ i)),
    h.backstep.le, ?_, ?_,
    fun U hU => List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hU⟩)⟩
  · exact fun a ha => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩)
  · exact fun u hu => List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hu⟩)
  · exact fun t ht => List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ht⟩)
  · exact (joinPreparedRequests_smaller_subset R reqs).trans hin
  · exact (joinPreparedRequests_larger_subset R reqs).trans hinL

theorem joinPreparedRequests_controlsLoose (R : PacketRequest m n k b)
    (reqs : Fin s → PacketRequest m n k b) : RequestControlsLoose (joinPreparedRequests R reqs) R :=
  ⟨rfl, Finset.subset_union_left, rfl, rfl, rfl, le_max_left _ _, le_max_left _ _, rfl, rfl, rfl,
    rfl⟩

/-- With prepared requests of the same controls the join keeps the controls. -/
theorem joinPreparedRequests_controlsSame (R : PacketRequest m n k b)
    (reqs : Fin s → PacketRequest m n k b) (hctrl : ∀ i, (reqs i).ControlsSame R) :
    (joinPreparedRequests R reqs).ControlsSame R := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · change R.derivatives ∪ Finset.univ.biUnion (fun i => (reqs i).derivatives) = R.derivatives
    refine Finset.union_eq_left.mpr fun w hw => ?_
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hw
    rw [(hctrl i).derivatives] at hi
    exact hi
  · change max R.jetOrder (Finset.univ.sup fun i => (reqs i).jetOrder) = R.jetOrder
    exact max_eq_left (Finset.sup_le fun i _ => (hctrl i).jetOrder.le)
  · change max R.taylorOrder (Finset.univ.sup fun i => (reqs i).taylorOrder) = R.taylorOrder
    exact max_eq_left (Finset.sup_le fun i _ => (hctrl i).taylorOrder.le)

theorem joinPreparedRequests_raiseSideWeight (R : PacketRequest m n k b)
    (reqs : Fin s → PacketRequest m n k b) (W : ℝ) :
    joinPreparedRequests (R.raiseSideWeight W) (fun i => (reqs i).raiseSideWeight W) =
      (joinPreparedRequests R reqs).raiseSideWeight W := rfl

theorem joinPreparedRequests_growthExtension {L R : PacketRequest m n k b}
    {reqsL reqsR : Fin s → PacketRequest m n k b} (h : L.GrowthExtension R)
    (hreqs : ∀ i, (reqsL i).GrowthExtension (reqsR i)) :
    (joinPreparedRequests L reqsL).GrowthExtension (joinPreparedRequests R reqsR) := by
  have href := h.refines
  rcases href with ⟨hl, hj, hd, huses, hw, he, htr, hn, hjet, hT, hb, hs, hg, hreq⟩
  have hset : commonOrdinarySet R reqsR ⊆ commonOrdinarySet L reqsL := by
    rintro z ⟨hzR, hzi⟩
    refine ⟨hs hzR, mem_iInter.mpr fun i => ?_⟩
    exact (hreqs i).refines.2.2.2.2.2.2.2.2.2.2.2.1 (mem_iInter.mp hzi i)
  have hsetL : commonLargerSet R reqsR ⊆ commonLargerSet L reqsL := by
    rintro z ⟨hzR, hzi⟩
    refine ⟨hg hzR, mem_iInter.mpr fun i => ?_⟩
    exact (hreqs i).refines.2.2.2.2.2.2.2.2.2.2.2.2.1 (mem_iInter.mp hzi i)
  have hder : (joinPreparedRequests L reqsL).derivatives ⊆
      (joinPreparedRequests R reqsR).derivatives := by
    change L.derivatives ∪ Finset.univ.biUnion (fun i => (reqsL i).derivatives) ⊆
      R.derivatives ∪ Finset.univ.biUnion (fun i => (reqsR i).derivatives)
    exact Finset.union_subset_union h.derivatives
      (Finset.biUnion_mono fun i _ => (hreqs i).derivatives)
  have hjo : (joinPreparedRequests R reqsR).jetOrder = (joinPreparedRequests L reqsL).jetOrder := by
    change max R.jetOrder (Finset.univ.sup fun i => (reqsR i).jetOrder) =
      max L.jetOrder (Finset.univ.sup fun i => (reqsL i).jetOrder)
    rw [h.jetOrder]
    simp only [fun i => (hreqs i).jetOrder]
  have hto : (joinPreparedRequests R reqsR).taylorOrder =
      (joinPreparedRequests L reqsL).taylorOrder := by
    change max R.taylorOrder (Finset.univ.sup fun i => (reqsR i).taylorOrder) =
      max L.taylorOrder (Finset.univ.sup fun i => (reqsL i).taylorOrder)
    rw [h.taylorOrder]
    simp only [fun i => (hreqs i).taylorOrder]
  refine ⟨⟨?_, hj, hder, ?_, hw, he, ?_, hn, hjo.ge, hto.ge, hb, hset, hsetL, ?_⟩,
    h.retainedJoins, hder, h.maximumJoinEpsilon, h.normalizations, hjo,
    hto, h.backstep, h.angularBufferPowers, h.safeIntervalLength,
    h.collarWindowConstant⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (hl ha)
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hreqs i).refines.1 hi⟩)
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ (huses u hu)
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hu
      exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, (hreqs i).refines.2.2.2.1 u hi⟩)
  · intro t htm
    rcases List.mem_append.mp htm with htm | htm
    · exact List.mem_append_left _ (htr t htm)
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp htm
      exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, (hreqs i).refines.2.2.2.2.2.2.1 t hi⟩)
  · intro U hU
    rcases List.mem_append.mp hU with hU | hU
    · exact List.mem_append_left _ (hreq U hU)
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hU
      exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, (hreqs i).refines.2.2.2.2.2.2.2.2.2.2.2.2.2 U hi⟩)

/-- Finitely many source maps are prepared together before tests are
chosen; the join is monotone and commutes with raising the side weight.
Source: 04-calculus.tex:95–127,245–313. -/
def commonSourcePreparation (A : LooseSourceTuple C s) (R : PacketRequest m n k b) :
    CommonSourcePreparation A R where
  request := joinPreparedRequests R (fun i => (A.evaluationMap i).prepare R)
  refines := joinPreparedRequests_refines_base R (fun i => (A.evaluationMap i).prepare R)
  source i := joinPreparedRequests_refines_member R
    (fun j => (A.evaluationMap j).prepare R) (fun j => (A.evaluationMap j).controlsLoose R) i
  controlsLoose := joinPreparedRequests_controlsLoose R (fun i => (A.evaluationMap i).prepare R)

theorem commonSourcePreparation_raiseSideWeight (A : LooseSourceTuple C s)
    (R : PacketRequest m n k b) (W : ℝ) :
    (commonSourcePreparation A (R.raiseSideWeight W)).request =
      (commonSourcePreparation A R).request.raiseSideWeight W := by
  change joinPreparedRequests (R.raiseSideWeight W)
      (fun i => (A.evaluationMap i).prepare (R.raiseSideWeight W)) = _
  simp only [LooseEvaluationMap.prepare_raiseSideWeight]
  exact joinPreparedRequests_raiseSideWeight R _ W

theorem commonSourcePreparation_growthExtension (A : LooseSourceTuple C s)
    {L R : PacketRequest m n k b} (h : L.GrowthExtension R) :
    (commonSourcePreparation A L).request.GrowthExtension (commonSourcePreparation A R).request :=
  joinPreparedRequests_growthExtension h
    (fun i => (A.evaluationMap i).prepare_growthExtension L R h)

/-- The original evaluation supplies every input packet on one literal
common test after finite weakening. Source: 04-calculus.tex:95–127,245–313. -/
def sourceTupleEvaluations (A : LooseSourceTuple C s) (R : PacketRequest m n k b)
    (P : CommonSourcePreparation A R) (T : PacketTest F n b P.request)
    (E : PacketEvaluation C T) :
    ∀ i, PacketEvaluation (A.core i) (T.weaken P.refines) := by
  intro i
  simpa only [PacketTest.weaken_trans] using
    (A.evaluationMap i).evaluate R (T.weaken (P.source i)) (E.weaken (P.source i))

/-- All jointly prepared input evaluations retain the original band lifts.
Source: 04-calculus.tex:95–127,245–313. -/
theorem sourceTupleEvaluations_lifts (A : LooseSourceTuple C s)
    (R : PacketRequest m n k b) (P : CommonSourcePreparation A R)
    (T : PacketTest F n b P.request) (E : PacketEvaluation C T) (i : Fin s) :
    (sourceTupleEvaluations A R P T E i).lift = E.lift := by
  change ((A.evaluationMap i).evaluate R (T.weaken (P.source i))
    (E.weaken (P.source i))).lift = E.lift
  exact (A.evaluationMap i).lifts R (T.weaken (P.source i)) (E.weaken (P.source i))

/-- Explicit original source maps construct the polynomial evaluation on
the same actual inputs, with only finite terminal lift agreement remaining.
Source: 04-calculus.tex:95–127,245–313. -/
def polyEvaluationOfSourceTuple (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b)
    (P : CommonSourcePreparation A (polySourceRequest A.toPacketTuple p R))
    (T : PacketTest F n b P.request) (E : PacketEvaluation C T)
    (terminalLift : Bool → Tag)
    (terminal_base : ∀ sign, terminalLift sign = E.terminalLift sign)
    (terminal : ∀ i sign ν,
      (sign, PacketLabel.leaf m ν) ∈ polySourceOccurrences A.toPacketTuple p R →
      ((sourceTupleEvaluations A (polySourceRequest A.toPacketTuple p R) P T E i).raw sign
        (PacketLabel.leaf m ν)).lift = terminalLift sign) :
    PacketEvaluation (polyPacketCore A.toPacketTuple p)
      (T.weaken ((polySourceRequest_refines A.toPacketTuple p R).trans P.refines)) := by
  simpa only [PacketTest.weaken_trans] using
    polyEvaluationOfPreparedBandSources A.toPacketTuple p R (T.weaken P.refines)
      (E.weaken P.refines)
      (sourceTupleEvaluations A (polySourceRequest A.toPacketTuple p R) P T E)
      (fun i => sourceTupleEvaluations_lifts A (polySourceRequest A.toPacketTuple p R) P T E i)
      terminalLift terminal_base terminal

#print axioms polyRequestedCoverageOfPreparedSources
#print axioms polyEvaluationOfPreparedSources
#print axioms polyEvaluationOfPreparedBandSources
#print axioms commonSourcePreparation
#print axioms sourceTupleEvaluations
#print axioms sourceTupleEvaluations_lifts
#print axioms polyEvaluationOfSourceTuple

end Hilbert16.PacketCalculus
