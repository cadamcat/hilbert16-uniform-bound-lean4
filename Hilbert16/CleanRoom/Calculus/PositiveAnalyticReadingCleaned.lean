import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The members' cleaned transitions read on the reading family

A reading of the members (`PositiveAnalytic.MemberReading`) has the inputs, the rooms and the band lifts of the members'
family. So on the rooms the members' logarithms read on both families are one lifted function at one point, with all
their jets; the scales of the determinations, which are the exponentials of the logarithms, agree; and so do the
weights of the transitions. At a zero-prefix transition below the last band the parent is a zero label and the
children are labels of the next band, so their raws read on both families agree where the members' family pays their
domains. Hence the remainder of a cleaned transition is the same on both families, and a cleaned transition of the
reading family at the points at least `D₀` past its cuts gives the cleaned transition of the members' family on its
whole admitted fringe once the cuts of the reading family lie at least `D₀` before those of the members' family
(`PositiveAnalytic.MemberReading.cleanedTransition`). At the members' own cuts the domains are paid by their bounds
(`PositiveAnalytic.MemberReading.cleanedTransition_of_bounds`).
Source: `04-calculus.tex:46–77,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Hilbert16.AnalyticOperations

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {H : RegularOperation A B} {O : PacketRequest m n k b} {ι : Type}
  {fam : ControlledPacketTests F b O ι} {Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)} {β : ℝ} {N : ℕ}

namespace MemberReading

/-- On the rooms the members' logarithms read on the reading family have the jets of the members' logarithms. -/
theorem logarithm_jet_eq (reading : MemberReading H fam Em β N) (i : ι) (e : Fin s) (sign : Bool) (j l : Fin m)
    (u : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ ((fam.test i).geometry.room sign j).domain) :
    ((reading.evaluation i e).logarithm sign j l).jet u z = ((Em i e).logarithm sign j l).jet u z :=
  liftedEvaluation_jet_eq _ _
    (by rw [(reading.evaluation i e).logarithm_lift, (Em i e).logarithm_lift, reading.lift])
    (reading.room i sign j hz) hz (reading.input i z).symm u

/-- On the rooms the scales of the determinations of the reading family are those of the members' family. -/
theorem scale_eq (reading : MemberReading H fam Em β N) (i : ι) (e : Fin s) (sign : Bool) (j l : Fin m) {z : ℂ}
    (hz : z ∈ ((fam.test i).geometry.room sign j).domain) :
    ((reading.family.test i).geometry.determination sign j).scale l z =
      ((fam.test i).geometry.determination sign j).scale l z := by
  unfold BandDetermination.scale
  rw [← (reading.evaluation i e).logarithm_identity sign j l z (reading.room i sign j hz),
    ← (Em i e).logarithm_identity sign j l z hz, reading.logarithm_jet_eq i e sign j l [] hz]

/-- On the rooms the weights of the transitions read on the reading family are those of the members' family. -/
theorem weightJet_eq (reading : MemberReading H fam Em β N) (i : ι) (e : Fin s) (sign : Bool) (j : Fin m) (c : ℝ)
    (q : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ ((fam.test i).geometry.room sign j).domain) :
    transitionWeightJet (reading.evaluation i e) sign j c q z = transitionWeightJet (Em i e) sign j c q z := by
  have h := fun u => reading.logarithm_jet_eq i e sign j j u hz
  simp only [transitionWeightJet, expScaleJet, h]

/-- **The remainder of a zero-prefix transition on both families.** Below the last band, at a point of a room of the
members' family in the window of the reading where the members' parent and the retained children are evaluated, the
remainder of the transition read on the reading family is the members' remainder. -/
theorem remainderJet_eq (reading : MemberReading H fam Em β N) (i : ι) (e : Fin s) {sign : Bool} {j : Fin m}
    (hj : j.val + 1 < m) (M : ℝ) (terms : Finset ℝ) (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ ((fam.test i).geometry.room sign j).domain) (hwin : (fam.test i).workingAnchor - β ≤ z.re)
    (hparent : z ∈ (Em i e).domain sign ⟨j.castSucc, 0⟩)
    (hchild : ∀ c ∈ terms, z ∈ (Em i e).domain sign (PacketLabel.child j 0 c)) :
    transitionRemainderJet (reading.evaluation i e) ⟨sign, j, 0, M⟩ terms word z =
      transitionRemainderJet (Em i e) ⟨sign, j, 0, M⟩ terms word z := by
  have hp : ((reading.evaluation i e).raw sign ⟨j.castSucc, 0⟩).jet word z =
      ((Em i e).raw sign ⟨j.castSucc, 0⟩).jet word z :=
    liftedEvaluation_jet_eq _ _ (reading.zero_lift i e sign j.castSucc).symm
      (reading.domain i e sign j.castSucc z hwin hparent) hparent (reading.input i z).symm word
  have hc : ∀ c ∈ terms, ∀ u, ((reading.evaluation i e).raw sign (PacketLabel.child j 0 c)).jet u z =
      ((Em i e).raw sign (PacketLabel.child j 0 c)).jet u z := by
    intro c hcm u
    have l1 : ((reading.evaluation i e).raw sign (PacketLabel.child j 0 c)).lift =
        (reading.evaluation i e).lift sign ⟨j.val + 1, hj⟩ :=
      (reading.evaluation i e).raw_lift sign ⟨j.val + 1, hj⟩ (Fin.snoc (0 : Space j.val) c)
    have l2 : ((Em i e).raw sign (PacketLabel.child j 0 c)).lift = (Em i e).lift sign ⟨j.val + 1, hj⟩ :=
      (Em i e).raw_lift sign ⟨j.val + 1, hj⟩ (Fin.snoc (0 : Space j.val) c)
    exact liftedEvaluation_jet_eq _ _ (by rw [l1, l2, reading.lift])
      (reading.child_domain i e sign j hj c z hwin (hchild c hcm)) (hchild c hcm) (reading.input i z).symm u
  unfold transitionRemainderJet
  congr 1
  refine Finset.sum_congr rfl fun c hcm => congrArg List.sum (List.map_congr_left fun qp _ => ?_)
  exact congrArg₂ (· * ·) (reading.weightJet_eq i e sign j c qp.1 hz) (hc c hcm qp.2)

/-- **The members' cleaned transition from the reading family.** Below the last band, a cleaned transition of a
member on the reading family at the points at least `D₀ ≥ 0` past its cuts, along every word of the reading's request,
gives the member's cleaned transition with the same terms and constant on the whole admitted fringe of the members'
family, past a threshold in the expressions of that family, once the reading speaks from the members' cuts on
(`O.backstep ≤ β`), the cuts of the reading family lie at least `D₀` before the members' cuts
(`O.backstep + D₀ ≤ β + backstep`), the members' words are at most `N` long, and the members' parent and retained
children are evaluated on the admitted fringe past a threshold of the members' family. -/
theorem cleanedTransition (reading : MemberReading H fam Em β N) (e : Fin s) {sign : Bool} {j : Fin m}
    (hj : j.val + 1 < m) {M : ℝ} {terms : Finset ℝ} {K D₀ : ℝ} {Hx Hp : RateThreshold m}
    (hD : 0 ≤ D₀) (hβ : O.backstep ≤ β) (hcut : O.backstep + D₀ ≤ β + reading.request.backstep)
    (hwords : ∀ w ∈ O.derivatives, w.length ≤ N)
    (hx : ∀ c ∈ Hx.comparisons, ∃ u ∈ reading.family.threshold.comparisons, c.1 = u.1)
    (past : ∀ i, ∀ z ∈ (reading.family.test i).admittedRegion Hx sign j .fringe,
      (reading.family.test i).workingAnchor - reading.request.backstep + D₀ ≤ z.re →
      ∀ word ∈ reading.request.derivatives,
        ‖transitionRemainderJet (reading.evaluation i e) ⟨sign, j, 0, M⟩ (terms.filter (0 ≤ ·)) word z‖ ≤
          K * Real.exp (-M * (((reading.family.test i).geometry.determination sign j).scale j z).re))
    (hp : ∀ c ∈ Hp.comparisons, ∃ u ∈ fam.threshold.comparisons, c.1 = u.1)
    (paid : ∀ i, ∀ z ∈ (fam.test i).admittedRegion Hp sign j .fringe,
      z ∈ (Em i e).domain sign ⟨j.castSucc, 0⟩ ∧ ∀ c ∈ terms, z ∈ (Em i e).domain sign (PacketLabel.child j 0 c)) :
    ∃ Hc : RateThreshold m, (∀ c ∈ Hc.comparisons, ∃ u ∈ fam.threshold.comparisons, c.1 = u.1) ∧
      Cleanup.CleanedTransition fam (fun i => Em i e) ⟨sign, j, 0, M⟩ terms K Hc := by
  obtain ⟨Hy, hy, ready⟩ := reading.threshold Hx hx
  refine ⟨⟨Hy.comparisons ++ Hp.comparisons⟩, fun c hc => ?_, fun i z hz word hword => ?_⟩
  · rcases List.mem_append.mp hc with h | h
    · exact hy c h
    · exact hp c h
  obtain ⟨fringe, back, rdy⟩ := hz
  have rY : Hy.Ready (fam.test i).path z.re := fun c hc => rdy c (List.mem_append_left _ hc)
  have rP : Hp.Ready (fam.test i).path z.re := fun c hc => rdy c (List.mem_append_right _ hc)
  have hpaid := paid i z ⟨fringe, back, rP⟩
  have hanchor := reading.anchor i
  have hwin : (fam.test i).workingAnchor - β ≤ z.re := by linarith
  have hzR : z ∈ (reading.family.test i).admittedRegion Hx sign j .fringe :=
    ⟨reading.fringe i sign j fringe, by linarith, ready i z.re rY⟩
  have bound := past i z hzR (by linarith) word (reading.words word (hwords word hword))
  have hdom : z ∈ ((fam.test i).geometry.room sign j).domain :=
    BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ fringe)
  rw [reading.remainderJet_eq i e hj M (terms.filter (0 ≤ ·)) word hdom hwin hpaid.1
      (fun c hc => hpaid.2 c (Finset.mem_filter.mp hc).1),
    reading.scale_eq i e sign j j hdom] at bound
  exact bound

/-- **The members' cleaned transition at their own cut from the reading family.** As
`MemberReading.cleanedTransition` at the terms of the member's own cut at a requested zero-prefix transition below the
last band, whose parent and retained children are paid by the member's bounds. -/
theorem cleanedTransition_of_bounds (reading : MemberReading H fam Em β N) (e : Fin s)
    (Bd : DifferentiatedPacketBounds fam (fun i => Em i e)) {sign : Bool} {j : Fin m} (hj : j.val + 1 < m) {M : ℝ}
    (ht : (⟨sign, j, 0, M⟩ : TransitionRequest m) ∈ O.transitions) {K D₀ : ℝ} {Hx : RateThreshold m}
    (hD : 0 ≤ D₀) (hβ : O.backstep ≤ β) (hcut : O.backstep + D₀ ≤ β + reading.request.backstep)
    (hwords : ∀ w ∈ O.derivatives, w.length ≤ N)
    (hx : ∀ c ∈ Hx.comparisons, ∃ u ∈ reading.family.threshold.comparisons, c.1 = u.1)
    (past : ∀ i, ∀ z ∈ (reading.family.test i).admittedRegion Hx sign j .fringe,
      (reading.family.test i).workingAnchor - reading.request.backstep + D₀ ≤ z.re →
      ∀ word ∈ reading.request.derivatives,
        ‖transitionRemainderJet (reading.evaluation i e) ⟨sign, j, 0, M⟩
            ((Bd.transition _ ht).truncation.terms.filter (0 ≤ ·)) word z‖ ≤
          K * Real.exp (-M * (((reading.family.test i).geometry.determination sign j).scale j z).re)) :
    ∃ Hc : RateThreshold m, (∀ c ∈ Hc.comparisons, ∃ u ∈ fam.threshold.comparisons, c.1 = u.1) ∧
      Cleanup.CleanedTransition fam (fun i => Em i e) ⟨sign, j, 0, M⟩ (Bd.transition _ ht).truncation.terms K Hc :=
  reading.cleanedTransition e hj hD hβ hcut hwords hx past Bd.threshold_expressions
    (fun i z hz => transition_paid_domains _ _ ((Bd.transition _ ht).evaluation i) hz)

end MemberReading

/-- A cleaned transition read after a fixed lead on the longer family
holds from the cut of its restriction when the extra backstep covers
the lead. The same cutoff terms, raw jets and logarithm jets are retained.
Source: `04-calculus.tex:46–77,494–537`. -/
theorem cleanedTransition_of_earlierCut {Kc : PacketCore Tag F n b} {R Q : PacketRequest m n k b}
    (family : ControlledPacketTests F b Q ι) (evaluation : ∀ i, PacketEvaluation Kc (family.test i))
    (fit : R.Refines Q) (order : R.taylorOrder = Q.taylorOrder) {lead bound : ℝ} (reserve : R.backstep + lead ≤ Q.backstep)
    {t : TransitionRequest m} {terms : Finset ℝ} {far : RateThreshold m}
    (read : ∀ i, ∀ z ∈ (family.test i).admittedRegion far t.sign t.band .fringe,
      (family.test i).workingAnchor - Q.backstep + lead ≤ z.re →
      ∀ word ∈ Q.derivatives,
        ‖transitionRemainderJet (evaluation i) t (terms.filter (0 ≤ ·)) word z‖ ≤
          bound * Real.exp (-t.budget * (((family.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    Cleanup.CleanedTransition (family.weaken fit order) (fun i => (evaluation i).weaken fit) t terms bound far := by
  intro i z hz word asked
  obtain ⟨fringe, backstep, ready⟩ := hz
  have past : (family.test i).workingAnchor - R.backstep ≤ z.re := backstep
  have back := (JointGrowth.refines_iff.mp fit).1.backstep
  exact read i z
    ⟨(family.test i).weaken_fringe_subset fit fringe, (sub_le_sub_left back _).trans past, ready⟩
    (by linarith) word ((JointGrowth.refines_iff.mp fit).2.words asked)

/-- Two evaluations of one family with the same band lifts have the same
nonterminal transition remainder where both bounds pay the same retained
terms. The common threshold uses the two receipts for coverage.
Source: `04-calculus.tex:95–109,494–499`. -/
theorem cleanedTransition_of_aligned_bounds {Kc : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (family : ControlledPacketTests F b R ι) {E E' : ∀ i, PacketEvaluation Kc (family.test i)}
    (B : DifferentiatedPacketBounds family E) (B' : DifferentiatedPacketBounds family E')
    (lifts : ∀ i, (E i).lift = (E' i).lift) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (next : t.band.val + 1 < m)
    (terms : (B.transition t ht).truncation.terms = (B'.transition t ht).truncation.terms)
    {bound : ℝ} {far : RateThreshold m}
    (named : ∀ c ∈ far.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1)
    (read : Cleanup.CleanedTransition family E t (B.transition t ht).truncation.terms bound far) :
    ∃ cut : RateThreshold m,
      (∀ c ∈ cut.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1) ∧
      Cleanup.CleanedTransition family E' t (B'.transition t ht).truncation.terms bound cut := by
  let cut : RateThreshold m := ⟨far.comparisons ++ (B.threshold.comparisons ++ B'.threshold.comparisons)⟩
  refine ⟨cut, fun c hc => ?_, ?_⟩
  · rcases List.mem_append.mp hc with h | h
    · exact named c h
    rcases List.mem_append.mp h with h | h
    · exact B.threshold_expressions c h
    · exact B'.threshold_expressions c h
  intro i z hz word asked
  obtain ⟨fringe, past, ready⟩ := hz
  obtain ⟨readyFar, more⟩ := (RateThreshold.ready_append far
    (⟨B.threshold.comparisons ++ B'.threshold.comparisons⟩ : RateThreshold m)).mp ready
  obtain ⟨readyB, readyB'⟩ := (RateThreshold.ready_append B.threshold B'.threshold).mp more
  obtain ⟨parent, children⟩ := transition_paid_domains t _ ((B.transition t ht).evaluation i)
    ⟨fringe, past, readyB⟩
  obtain ⟨parent', children'⟩ := transition_paid_domains t _ ((B'.transition t ht).evaluation i)
    ⟨fringe, past, readyB'⟩
  have room := BandRoom.belowSide_subset_domain _
    (BandRoom.fringe_subset_belowSide _ fringe)
  have raw (j : Fin m) (a : Space j.val) (w : List (ComplexDerivativeSlot (n + k)))
      (h : z ∈ (E i).domain t.sign ⟨j.castSucc, a⟩)
      (h' : z ∈ (E' i).domain t.sign ⟨j.castSucc, a⟩) :
      ((E i).raw t.sign ⟨j.castSucc, a⟩).jet w z =
        ((E' i).raw t.sign ⟨j.castSucc, a⟩).jet w z :=
    liftedEvaluation_jet_eq _ _ (by rw [(E i).raw_lift, (E' i).raw_lift, lifts i]) h h' rfl w
  have logarithm (w : List (ComplexDerivativeSlot (n + k))) :
      ((E i).logarithm t.sign t.band t.band).jet w z =
        ((E' i).logarithm t.sign t.band t.band).jet w z :=
    liftedEvaluation_jet_eq _ _ (by rw [(E i).logarithm_lift, (E' i).logarithm_lift, lifts i])
      room room rfl w
  rw [← terms]
  have remainder : transitionRemainderJet (E i) t ((B.transition t ht).truncation.terms.filter (0 ≤ ·)) word z =
      transitionRemainderJet (E' i) t ((B.transition t ht).truncation.terms.filter (0 ≤ ·)) word z := by
    unfold transitionRemainderJet
    congr 1
    · exact raw t.band t.prefixValues word parent parent'
    · apply Finset.sum_congr rfl
      intro c hc
      have mem := (Finset.mem_filter.mp hc).1
      refine congrArg List.sum (List.map_congr_left fun qp _ => ?_)
      exact congrArg₂ (· * ·)
        (transitionWeightJet_congr_logarithm (E i) (E' i) t.sign t.band c qp.1 z logarithm)
        (raw ⟨t.band.val + 1, next⟩ (Fin.snoc t.prefixValues c) qp.2
          (children c mem) (children' c (terms ▸ mem)))
  rw [← remainder]
  exact read i z ⟨fringe, past, readyFar⟩ word asked

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.MemberReading.logarithm_jet_eq
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.MemberReading.scale_eq
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.MemberReading.weightJet_eq
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.MemberReading.remainderJet_eq
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.MemberReading.cleanedTransition
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.MemberReading.cleanedTransition_of_bounds
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.cleanedTransition_of_earlierCut
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.cleanedTransition_of_aligned_bounds
