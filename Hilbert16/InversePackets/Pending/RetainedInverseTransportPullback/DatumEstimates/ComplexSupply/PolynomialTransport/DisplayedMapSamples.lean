import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BandTerms
import Hilbert16.CleanRoom.ExponentialAtoms
import Hilbert16.CleanRoom.ExponentialTransfer
import Hilbert16.CleanRoom.FactorAtoms
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.CleanRoom.TaylorTerms
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialOutputBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LateralMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.FormalArray
/-! # Local samples of the displayed monomial map -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom
  Hilbert16.CleanRoom.Calculation Hilbert16.ExponentialMonomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (γ : Space m)
  (coeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (rep : ∀ s j l, OrdinaryCoefficient n b (coeff s j l))

private def displayedReads : PacketAtom (displayedCore F C γ coeff rep) → List (PacketAtom C)
  | .raw side a => bandAtoms C side a.1 ++ Exponential.domainAtoms C γ side a
  | .backgroundRaw l side a => [.backgroundRaw l side a]
  | .background side j l => [.background side j l]
  | .logarithm side j l => [.logarithm side j l]
  | .cutoff c => [.cutoff c]

private theorem displayedFactorRead (s : Bool) (j : Fin m) (α : Space j.val)
    (later : j.val ≠ 0) (different : ¬ labelAgrees γ ⟨j.castSucc, α⟩)
    (f : termFactors (labelTerms C γ s j.val j.isLt.le α)) :
    .backgroundRaw f.val.1 s ⟨j.castSucc,f.val.2⟩ ∈
      Exponential.domainAtoms C γ s ⟨j.castSucc, α⟩ := by
  classical
  unfold Exponential.domainAtoms
  simp only [Fin.val_castSucc, ite_eq_right (not_or.mpr ⟨later, not_or.mpr ⟨j.isLt.ne,different⟩⟩)]
  let v : PacketDomainUse m := ⟨s,⟨j.castSucc,f.val.2⟩,some f.val.1,j,.band⟩
  apply List.mem_flatMap.mpr
  refine ⟨v,?_,by simp [v]⟩
  unfold taylorFactorUses
  simp only [Fin.val_castSucc, dite_eq_left j.isLt]
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨f.val,Finset.mem_toList.mpr f.property,rfl⟩

section Samples

variable {R S U V : PacketRequest m n k b}
    (old : (displayedSourceRequest F C γ coeff rep R).Refines U)
    (next : (displayedSourceRequest F C γ coeff rep S).Refines V)
    {t : PacketTest F n b U} {u : PacketTest F n b V}
    (E : PacketEvaluation C t) (G : PacketEvaluation C u) (z : ℂ)

private theorem displayedBandAgreement (side : Bool) (j : Fin m)
    (known : ∀ a ∈ bandAtoms C side j.castSucc, AtomSample E G z a) :
    BandAgreement C side j.castSucc (t.input z) (E.lift side j) (G.lift side j) := by
  intro l eq i
  have eqj : l = j := Fin.ext (congrArg (fun a : Fin (m + 1) => a.val) eq)
  subst l
  obtain ⟨bg,lg⟩ := bandAtoms_mem (C := C) side j i
  constructor
  · rw [← E.background_lift side j i, ← G.background_lift side j i]
    exact (known _ bg).2
  · rw [← E.logarithm_lift side j i, ← G.logarithm_lift side j i]
    exact (known _ lg).2

private theorem displayedBandRawCopies (side : Bool) (j : Fin m) (α : Space j.val)
    (inside : z ∈ (t.geometry.room side j).domain)
    (known : ∀ a ∈ displayedReads C γ coeff rep (.raw side ⟨j.castSucc, α⟩), AtomSample E G z a) :
    Transfers (displayedRaw F C γ coeff rep side ⟨j.castSucc, α⟩)
      (t.input z) (E.lift side j) (G.lift side j) := by
  have agree := displayedBandAgreement C E G z side j
    (fun c hc => known c (List.mem_append_left _ hc))
  by_cases root : j.val = 0
  · have eq : j = C.firstBand := Fin.ext (root.trans C.firstBand_zero.symm)
    subst j
    rw [displayedRaw_of_root F C γ coeff rep side _ root]
    obtain ⟨_,r,_,hz,tag,room⟩ := bandMonomial_local_coverage E side C.firstBand γ _ inside
    have hr := room _ ⟨hz,inside⟩
    obtain ⟨v,same⟩ := agree.monomial γ ⟨r,hr,tag⟩
    intro w
    exact ⟨⟨⟨side,v.representative⟩,v.contains,v.same_lift⟩,
      (w.same_germ ⟨⟨side,r⟩,hr,tag⟩).trans same⟩
  have notLast : (⟨j.castSucc,α⟩ : PacketLabel m).1.val ≠ m := j.isLt.ne
  by_cases onPath : labelAgrees γ ⟨j.castSucc,α⟩
  · rw [displayedRaw_of_tail F C γ coeff rep side _ root notLast onPath]
    exact agree.monomial (tailExponent γ j)
  · rw [displayedRaw_of_offPath F C γ coeff rep side _ root notLast onPath]
    apply Transfers.taylor
    · intro R hx mark
      obtain ⟨S,hs,tag,scale⟩ := agree.room R hx mark
      exact ⟨S,hs,tag,scale.and (agree.background_germs R hx mark S hs tag)⟩
    · intro f
      have ha := displayedFactorRead C γ side j α root onPath f
      have germ := (known (.backgroundRaw f.val.1 side ⟨j.castSucc,f.val.2⟩)
        (List.mem_append_right _ ha)).2
      rw [← E.backgroundRaw_lift f.val.1 side j f.val.2, ← G.backgroundRaw_lift f.val.1 side j f.val.2]
      exact germ

private theorem displayedSampleRaw (side : Bool) (a : PacketLabel m)
    (inside : z ∈ (displayedEvaluationOfBase F C γ coeff rep old E).domain side a)
    (input : u.input z = t.input z)
    (rooms : ∀ s j, z ∈ (t.geometry.room s j).domain → z ∈ (u.geometry.room s j).domain)
    (known : ∀ e ∈ displayedReads C γ coeff rep (.raw side a), AtomSample E G z e) :
    AtomSample (displayedEvaluationOfBase F C γ coeff rep old E)
      (displayedEvaluationOfBase F C γ coeff rep next G) z (.raw side a) := by
  let h := displayedMergeRequest_refines_right F C γ coeff rep R U old
  let h' := displayedMergeRequest_refines_right F C γ coeff rep S V next
  have oldRoom : z ∈ displayedLabelRoom (t.weaken h) side a := inside.1.1.2
  have move (j : Fin m) (here : z ∈ ((t.weaken h).geometry.room side j).domain) :=
    rooms side j (t.weaken_domain_subset h here)
  have both : z ∈ displayedLabelRoom (u.weaken h') side a ∧
      ∃ j, z ∈ (u.geometry.room side j).domain := by
    by_cases band : a.1.val < m
    · simp only [displayedLabelRoom,dite_eq_left band] at oldRoom ⊢
      have there := move _ oldRoom
      exact ⟨u.mem_weaken_domain_of_backstep h' rfl there,_,there⟩
    · simp only [displayedLabelRoom,dite_eq_right band] at oldRoom ⊢
      obtain ⟨j,hj⟩ := mem_iUnion.mp oldRoom
      have there := move j hj
      exact ⟨mem_iUnion.mpr ⟨j,u.mem_weaken_domain_of_backstep h' rfl there⟩,j,there⟩
  obtain ⟨targetRoom,j,inRoom⟩ := both
  let E' := displayedEvaluationOfBase F C γ coeff rep old E
  let G' := displayedEvaluationOfBase F C γ coeff rep next G
  have copy : Transfers ((displayedCore F C γ coeff rep).raw side a) (t.input z)
      (E'.raw side a).lift (G'.raw side a).lift := by
    obtain ⟨d,v⟩ := a
    induction d using Fin.lastCases with
    | last =>
      have positive : 0 < m := C.firstBand_zero ▸ C.firstBand.isLt
      change Transfers (displayedRaw F C γ coeff rep side (PacketLabel.leaf m v)) _ _ _
      rw [displayedRaw_of_leaf F C γ coeff rep side _ rfl positive.ne']
      intro r
      exact ⟨⟨(G'.raw side (PacketLabel.leaf m v)).lift,r.contains,rfl⟩,EventuallyEq.rfl⟩
    | cast j =>
      rw [E'.raw_lift, G'.raw_lift]
      rw [displayedLabelRoom_band] at oldRoom
      exact displayedBandRawCopies C γ coeff rep E G z side j v (t.weaken_domain_subset h oldRoom) known
  obtain ⟨r,_⟩ := (E'.raw side a).sample_representative inside
  obtain ⟨q,_⟩ := copy r
  have factors : z ∈ displayedFactorRegion G γ side a :=
    (Exponential.domainAtoms_iff γ G).mpr fun e used => (known e (List.mem_append_right _ used)).1
  exact ⟨⟨⟨⟨⟨(u.room_ordinary_range inRoom).1,u.geometry.path_domain side j inRoom⟩,targetRoom⟩,
    ⟨q.representative,input.symm ▸ q.contains,q.same_lift⟩⟩,factors⟩,copy⟩

end Samples

/-- The displayed monomial transports its logarithms and the finite
Taylor factors of each requested raw mark.
Source: `04-calculus.tex:95–109,223–241,315–354`. -/
def displayedMapSamples :
    MapSampleTransport (displayedPreparedEvaluationMap F C γ coeff rep).toLoose where
  reads := displayedReads C γ coeff rep
  occurs := by
    intro R t a z occurrence e member
    cases a with
    | raw side a =>
      rcases List.mem_append.mp member with band | factors
      · exact bandAtoms_occursAt band _
      · exact Exponential.domainAtoms_occursAt C γ occurrence e factors
    | backgroundRaw l side a =>
      obtain rfl : e = .backgroundRaw l side a := List.mem_singleton.mp member
      exact occurrence
    | background side j l =>
      obtain rfl : e = .background side j l := List.mem_singleton.mp member
      exact occurrence
    | logarithm side j l =>
      obtain rfl : e = .logarithm side j l := List.mem_singleton.mp member
      exact occurrence
    | cutoff c =>
      obtain rfl : e = .cutoff c := List.mem_singleton.mp member
      exact occurrence
  paid := by
    intro R U prepares t E a z old e member
    let h := displayedMergeRequest_refines_right F C γ coeff rep R U prepares
    let overlay := PacketRequest.overlay_refines_right
      ((displayedSourceRequest_refines F C γ coeff rep R).trans prepares)
    cases a with
    | raw side a =>
      have inside : z ∈ displayedLabelRoom (t.weaken h) side a := old.1.1.2
      rcases List.mem_append.mp member with band | factors
      · unfold bandAtoms at band
        split at band
        · rename_i depth
          simp only [displayedLabelRoom,dite_eq_left depth] at inside
          obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp band
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
          rcases hl with rfl | rfl <;> exact t.weaken_domain_subset h inside
        · simp at band
      · exact (Exponential.domainAtoms_iff γ E).mp old.2 e factors
    | backgroundRaw l s a =>
      have eq := List.mem_singleton.mp member
      subst e
      exact old
    | background s j l =>
      have eq := List.mem_singleton.mp member
      subst e
      exact t.weaken_domain_subset overlay old
    | logarithm s j l =>
      have eq := List.mem_singleton.mp member
      subst e
      exact t.weaken_domain_subset overlay old
    | cutoff c =>
      have eq := List.mem_singleton.mp member
      subst e
      exact old
  matchSample := by
    intro R S U V old next t u E G a z input ordinary rooms covered known
    let overlay := PacketRequest.overlay_refines_right
      ((displayedSourceRequest_refines F C γ coeff rep S).trans next)
    cases a with
    | raw side a =>
      exact displayedSampleRaw C γ coeff rep old next E G z side a covered input rooms known
    | backgroundRaw l s a => exact known _ List.mem_cons_self
    | background s j l =>
      obtain ⟨inside,germ⟩ := known (.background s j l) List.mem_cons_self
      exact ⟨u.mem_weaken_domain_of_backstep overlay rfl inside,germ⟩
    | logarithm s j l =>
      obtain ⟨inside,germ⟩ := known (.logarithm s j l) List.mem_cons_self
      exact ⟨u.mem_weaken_domain_of_backstep overlay rfl inside,germ⟩
    | cutoff c => exact known _ List.mem_cons_self

#print axioms displayedMapSamples

end Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
