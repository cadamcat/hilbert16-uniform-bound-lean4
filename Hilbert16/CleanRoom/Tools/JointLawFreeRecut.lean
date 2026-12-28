import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.PacketStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawAppendRecut
import Hilbert16.CleanRoom.Tools.JointLawFreeRecutData
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecutLaw
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecutResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.RestrictionTransport.EvaluationRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.RestrictionTransport.ResponseInputs
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Family
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Test
import Hilbert16.OrdinaryPacketPackages.Restriction.Availability
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.Retest.FormalArray
/-! # Joint laws on smaller free rooms with an unchanged ordinary request -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.ProductRoom

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates

open private rebaseSourceRequestEq rebaseSourceTestEq rebaseSelected rebaseSelected_certificate
  rebaseSelected_growthAt from Hilbert16.CleanRoom.Tools.JointLawFreeRecutData

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} (D : ProductRoom C)
  (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
  {V : PacketAvailability C plan}

private theorem freeSourceLiftEq {rate : ℝ} {R : PacketRequest m n k b}
    {S : SelectedHistoryFamily (D.freeAvailability plan V) rate R}
    {A : SelectedHistoryFamily V rate R}
    (himage : SelectedHistoryFamily.ImageAlong
      (V := V) (V' := D.freeAvailability plan V) id A S) (i : ℕ) :
    (S.evaluation i).lift = (A.evaluation i).lift := by
  calc
    (S.evaluation i).lift =
        (((D.freeAvailability plan V).state (S.history i)).evaluation ()).lift :=
      (S.lifts i).symm
    _ = ((V.state (A.history i)).evaluation ()).lift := by
      have hh : S.history i = A.history i := himage.1 i
      rw [hh]
      rfl
    _ = (A.evaluation i).lift := A.lifts i

/-- Prescribed later cuts retain the same source, lifts and literal
threshold in the restricted production.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122. -/
theorem freeForward_startRestrictions (U : UniformForwardAnchorProduction C plan V)
    (W : PacketRegimeWitness D.core) (cuts : CertifiedFamilyStartRestrictions U) :
    CertifiedFamilyStartRestrictions (D.freeForward plan U W) := by
  intro R S s anchor hcert hs ha hslack
  rcases hcert with ⟨⟨B, A, himage, hAcert⟩, hgrowth⟩
  have hBR : B = R := rebaseSourceRequestEq (D := D) (plan := plan) himage
  subst B
  have htests := fun i => rebaseSourceTestEq (D := D) (plan := plan) himage rfl i
  have hlifts := freeSourceLiftEq D plan himage
  obtain ⟨A', hA'cert, hcuts, hcutLifts, hthreshold⟩ := cuts R A s anchor hAcert
    (fun i => by rw [← htests i]; exact hs i)
    (fun i => by rw [← htests i]; exact ha i) hslack
  obtain ⟨Q⟩ := packet_start_restriction_proof D.core R ℕ
    S.family S.evaluation S.bounds s anchor hs ha (fun i => by linarith [hslack i])
  have hcutTests (i : ℕ) : A'.family.test i = Q.controlled.family.test i := by
    apply CoordinateStartRestrictionTransport.restriction_unique (T := S.family.test i)
    · rw [htests i]
      exact hcuts i
    · exact Q.controlled.tests i
  let history := A'.history
  have hhistoryTests (i : ℕ) :
      HEq (((D.freeAvailability plan V).state (history i)).family.test ())
        (Q.controlled.family.test i) :=
    (A'.tests i).trans (heq_of_eq (hcutTests i))
  have hhistoryLifts (i : ℕ) :
      (((D.freeAvailability plan V).state (history i)).evaluation ()).lift =
        (Q.evaluation i).lift :=
    (A'.lifts i).trans ((hcutLifts i).trans ((hlifts i).symm.trans (Q.agreement i).lifts.symm))
  let S' := CoordinateStartRestrictionTransport.restrictedFamily S Q hs ha hslack
    history A'.request hhistoryTests hhistoryLifts
  refine ⟨S', ?_, Q.controlled.tests, fun i => (Q.agreement i).lifts,
    Q.controlled.threshold⟩
  constructor
  · refine ⟨R, A', ⟨fun _ => rfl, ?_, ?_⟩, hA'cert⟩
    · intro ex hex
      have hA : ex ∈ A.family.threshold.comparisons := by rw [← hthreshold]; exact hex
      obtain ⟨t, ht, het⟩ := himage.2.1 ex hA
      refine ⟨t, ?_, het⟩
      change t ∈ Q.controlled.family.threshold.comparisons
      rw [Q.controlled.threshold]
      exact ht
    · intro ex hex
      have hS : ex ∈ S.family.threshold.comparisons := by
        change ex ∈ Q.controlled.family.threshold.comparisons at hex
        rwa [Q.controlled.threshold] at hex
      obtain ⟨t, ht, het⟩ := himage.2.2 ex hS
      exact ⟨t, by rw [hthreshold]; exact ht, het⟩
  · intro R' hR'
    exact Q.growth R' _ (hgrowth R' hR')

/-- The same selected source supplies a domain-preserving rebase in the
restricted production, under the original range and room-fit premises.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122. -/
theorem freeForward_rebaseDomains (U : UniformForwardAnchorProduction C plan V)
    (W : PacketRegimeWitness D.core) (domains : CertifiedFamilyRebaseDomains U) :
    CertifiedFamilyRebaseDomains (D.freeForward plan U W) := by
  intro R S hcert R' hLater held hsmall hFit background
  rcases hcert.1 with ⟨B, A, himage, hAcert⟩
  have hBR : B = R := rebaseSourceRequestEq (D := D) (plan := plan) himage
  subst B
  have htests := fun i => rebaseSourceTestEq (D := D) (plan := plan) himage rfl i
  have hlifts := freeSourceLiftEq D plan himage
  have hFitC : OrdinaryRoomFits C (R.withRoom R'.ordinary) R' := by
    refine ⟨?_, hFit.2⟩
    intro sign α hterm hnew
    exact hFit.1 sign α hterm (by simpa [PacketRequest.NewLabel, ProductRoom.core] using hnew)
  have hBackC : BackgroundRoomFits C (R.withRoom R'.ordinary) R' :=
    fun l sign α last added => background l sign α last added
  obtain ⟨R'', href, hlater, hfit, hjoins, hcollar, shift₀, hshift₀, hback, hcontinue⟩ :=
    domains R A hAcert R' hLater held
      (fun i sign j z hz => by rw [← htests i] at hz ⊢; exact hsmall i sign j z hz) hFitC hBackC
  refine ⟨R'', href, hlater, hfit, hjoins, hcollar, shift₀, hshift₀, hback, ?_⟩
  intro shift hshift
  obtain ⟨A', hexact, hfloor, hsuccessor, hexpressions, hclock, hphase, hcert',
    hgrowth, hdomains⟩ := hcontinue shift hshift
  refine ⟨rebaseSelected D plan V A', ?_, hfloor, ?_, ?_, hclock, hphase,
    rebaseSelected_certificate D plan V U A' hcert',
    rebaseSelected_growthAt D plan V A' hgrowth, ?_⟩
  · intro i
    obtain ⟨bounds, hb⟩ := hexact i
    refine ⟨D.toDifferentiatedBounds bounds, ?_⟩
    change D.toState (V.state (A'.history i)) = _
    rw [hb]
    rfl
  · intro i
    obtain ⟨hpath, hanchor, hlift, hjoin⟩ := hsuccessor i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [htests i]
      exact hpath
    · rw [htests i]
      exact hanchor
    · rw [hlifts i]
      exact hlift
    · rw [htests i]
      exact hjoin
  · intro ex hex
    obtain ⟨base, hbase, heq⟩ := himage.2.2 ex hex
    obtain ⟨out, hout, heq'⟩ := hexpressions base hbase
    exact ⟨out, hout, heq.trans heq'⟩
  · intro i sign j
    rw [htests i]
    exact hdomains i sign j

end Hilbert16.OrdinaryPacketPackages.ProductRoom

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

def freeEvaluationRooms (D : ProductRoom C) (P : PacketData C)
    (W : PacketRegimeWitness D.core) (ordinary : ∀ t, t ∈ D.ordinary) (rooms : DatumEvaluationRooms C P) :
    DatumEvaluationRooms D.core (D.freeData P W ordinary) where
  accepts R ι A E := rooms.accepts R ι A (fun i => D.ofEval (E i))

private def free_restriction_lift {C : PacketCore Tag F n b} (D : ProductRoom C)
    (P : PacketData C) (W : PacketRegimeWitness D.core)
    (ordinary : ∀ t, t ∈ D.ordinary)
    {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (P.plan Q).working ι}
    {E : ∀ i, PacketEvaluation D.core (A.test i)}
    {atoms : List (PacketAtom D.core)} {points : ι → ℂ} {K : ComplexPathLiftControl}
    (L : ComplexPacketLiftFamily (D := P) A (fun i => D.ofEval (E i))
      (atoms.map D.ofAtom) points K)
    (T : PacketRequest m n k b) (hT : L.request = T) :
    ComplexPacketLiftFamily (D := D.freeData P W ordinary) (R := Q) A E atoms points K := by
  rcases L with ⟨request, family, evaluation, covers, order, supply, history,
    history_request, history_test, history_lifts, freeLog, jets, input, anchor, ready,
    common_bound, small_jets, geometry_error, polylog_bound, buffer_bound, domains, germs⟩
  dsimp only at hT
  subst request
  exact {
    request := T
    family := family
    evaluation := fun i => D.toEval (evaluation i)
    covers := covers
    order := order
    supply := D.freeAvailability P.plan supply
    history := history
    history_request := history_request
    history_test := history_test
    history_lifts := history_lifts
    freeLog := freeLog
    jets := jets
    input := input
    anchor := anchor
    ready := ready
    common_bound := common_bound
    small_jets := small_jets
    geometry_error := geometry_error
    polylog_bound := polylog_bound
    buffer_bound := buffer_bound
    domains := by
      intro i a ha
      have h := domains i (D.ofAtom a) (List.mem_map_of_mem ha)
      cases a <;> exact h
    germs := by
      intro i a ha r r'
      cases a <;> exact germs i _ (List.mem_map_of_mem ha) r r' }

set_option maxHeartbeats 600000 in
theorem free_complexSupply {C : PacketCore Tag F n b} (D : ProductRoom C)
    (P : PacketData C) (W : PacketRegimeWitness D.core) (ordinary : ∀ t, t ∈ D.ordinary)
    (V : RoomComplexPathSupply C P) :
    Nonempty (RoomComplexPathSupply D.core (D.freeData P W ordinary)) := by
  let rooms : SupplyRooms D.core (D.freeData P W ordinary) := {
    holds := fun R => V.rooms.holds R
    family_of := fun R ι A => V.rooms.family_of R ι A
    selected_angular := fun R ι A admission E =>
      V.rooms.selected_angular R ι A admission (fun i => D.ofFlagEval (E i)) }
  refine ⟨{
    rooms := rooms
    evaluations := freeEvaluationRooms D P W ordinary V.evaluations
    ready := fun R Q => V.ready R Q
    ready_exists := V.ready_exists
    ready_enlarge := V.ready_enlarge
    refines := V.refines
    retained_joins := fun R Q h => V.retained_joins R Q h
    buffer_requests := fun R Q h => V.buffer_requests R Q h
    safe_interval := fun R Q h => V.safe_interval R Q h
    collar_window := fun R Q h => V.collar_window R Q h
    order := fun R Q h => V.order _ _ h
    planned := V.planned
    controlled_response := fun R Q hQ ι A seed hA hr hT => by
      obtain ⟨Rs, hacc, hrooms, htaylor, hordinary, hanchor, hcuts, hgrowth, hkeeps⟩ :=
        V.controlled_response R Q hQ ι A
          (fun i => D.ofFlagEval (seed i)) hA hr hT
      exact ⟨restrictionResponse D Rs, hacc, hrooms, htaylor,
        restrictionResponse_ordinary D Rs hordinary,
        restrictionResponse_anchor_later D Rs hanchor, hcuts,
        fun L hL => D.toLabelGrowth (hgrowth L hL), hkeeps⟩
    lifts := ?_ }⟩
  intro R Q hQ ι A E hE hA hr hTaylor atoms horder μ
  obtain ⟨K, H, hH, lift⟩ := V.lifts R Q hQ ι A
    (fun i => D.ofEval (E i)) hE hA hr hTaylor (atoms.map D.ofAtom) horder μ
  refine ⟨K, H, hH, ?_⟩
  intro points hanchor sampled hready hdomains hatoms hoccurs hnonreal hangular hsamples
  have hatoms' : ∀ i a, a ∈ atoms.map D.ofAtom →
      points i ∈ a.domain (D.ofEval (E i)) := by
    intro i a ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    rw [D.ofAtom_domain]
    exact hatoms i a' ha'
  have hoccurs' : ∀ i a, a ∈ (atoms.map D.ofAtom) → a.OccursAt (A.test i) (points i) := by
    intro i a ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    cases a' <;> exact hoccurs i _ ha'
  obtain ⟨L, hrequest, hrooms, hadmitted, hpref, hzero, hconstraints⟩ :=
    lift points hanchor sampled hready hdomains hatoms' hoccurs' hnonreal hangular hsamples
  rcases L with ⟨request, family, evaluation, covers, order, supply, history,
    history_request, history_test, history_lifts, freeLog, jets, input, anchor, ready,
    common_bound, small_jets, geometry_error, polylog_bound, buffer_bound, domains, germs⟩
  dsimp only at hrequest
  subst request
  refine ⟨free_restriction_lift D P W ordinary
    ⟨R, family, evaluation, covers, order, supply, history, history_request,
      history_test, history_lifts, freeLog, jets, input, anchor, ready, common_bound,
      small_jets, geometry_error, polylog_bound, buffer_bound, domains, germs⟩ R rfl, rfl, hrooms, hadmitted,
      ⟨fun h U hU => D.toLabelGrowth (hpref.growth h U hU), hpref.bands⟩, hzero, hconstraints⟩

end Hilbert16.InversePackets.DatumEstimates

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.InversePackets.DatumEstimates

open private restrict_numericalSourceLoss from Hilbert16.CleanRoom.Tools.JointLawAppendRecut
open private productOfInside from Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
open private frame_recut_regime from Hilbert16.CleanRoom.Tools.JointLawGrowthRecutLaw

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin s → FrameAtom C}

private theorem fullForward_freeData (D : ProductRoom C) (P : PacketData C)
    (points : PacketRegimeWitness D.core) (ordinary : ∀ t, t ∈ D.ordinary)
    (full : FullForwardData P) : FullForwardData (D.freeData P points ordinary) := by
  refine ⟨full.1, ?_⟩
  intro R ι A covers rooms seed caps taylor
  obtain ⟨H, far, targets, losses⟩ := full.2 R ι A covers rooms
    (fun i => D.ofFlagEval (seed i)) caps taylor
  refine ⟨H, far, targets, ?_⟩
  intro η positive
  obtain ⟨c, K, hc, numerical, losses⟩ := losses η positive
  exact ⟨c, K, hc, numerical, restrict_numericalSourceLoss D _ losses⟩

/-- Keeping the ordinary room of every request lets the original joint plan
serve the entire list after restriction of its free rooms. -/
theorem jointLaw_on_free_product (D : ProductRoom C)
    (room : ∀ e, ProductRoom (Y e).core) (free : ∀ e, (room e).free = D.free)
    (points : ∀ e, PacketRegimeWitness (room e).core)
    (ordinary : ∀ e t, t ∈ (room e).ordinary) (old : JointLaw C Y) :
    JointLaw D.core (fun e => productAtom (Y e) D (room e) (free e)) := by
  obtain ⟨P, receipts, oldPlan⟩ := old
  let P' := fun e => (room e).freeData (P e) (points e) (ordinary e)
  have receipt' (e : Fin s) : DatumReceipts (P' e) := by
    obtain ⟨⟨path⟩, cuts, rebase, growth, full⟩ := receipts e
    refine ⟨free_complexSupply (room e) (P e) (points e) (ordinary e) path,
      (room e).freeForward_startRestrictions (P e).plan _ (points e) cuts,
      (room e).freeForward_rebaseDomains (P e).plan _ (points e) rebase,
      ?_, fullForward_freeData (room e) (P e) (points e) (ordinary e) full⟩
    intro history label refined
    exact (room e).toLabelGrowth (growth history label refined)
  refine ⟨P', receipt', fun R => ?_⟩
  obtain ⟨W, Q, fits, order, hW, hQ, complete, respond⟩ := oldPlan R
  refine ⟨W, Q, fits, order, hW, hQ, complete, ?_⟩
  intro ι A covers rooms seed aligned cutoffs cap taylor
  obtain ⟨far, hfar, joint⟩ :=
    respond ι A covers rooms (fun e i => (room e).ofFlagEval (seed e i)) aligned cutoffs cap taylor
  exact ⟨far, hfar, product_jointResponse D room free (R.refines_refl) joint⟩

/-- The recut law uses the retained regime on the context's room in every dimension. -/
theorem jointLaw_recut_all {U : Set (Space n)} {V : Set (Space k)}
    (context : Inside C U V) (inside : ∀ e, Inside (Y e).core U V)
    (B : PacketRegimeWitness (recut C U V context)) (old : JointLaw C Y) :
    JointLaw (recut C U V context) (fun e => recutAtom (Y e) context (inside e)) := by
  cases n with
  | zero =>
    have nonempty : V.Nonempty := ⟨_, (B.admissible 0).2⟩
    let D := productOfInside context nonempty
    let room := fun e => productOfInside (inside e) nonempty
    have ordinary (e : Fin s) (t : Space 0) : t ∈ (room e).ordinary := by
      rw [Subsingleton.elim t b]
      exact (room e).ordinary_contains
    exact jointLaw_on_free_product D room (fun _ => rfl)
      (fun e => frame_recut_regime (Y e) context (inside e) B) ordinary old
  | succ n =>
    exact jointLaw_recut_of_context_regime 0 context inside B old

#print axioms jointLaw_on_free_product
#print axioms jointLaw_recut_all

end Hilbert16.CleanRoom.JointGrowth
