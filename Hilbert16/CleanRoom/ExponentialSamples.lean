import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ExponentialAtoms
import Hilbert16.CleanRoom.ExponentialDatum
import Hilbert16.CleanRoom.ExponentialFactors
import Hilbert16.CleanRoom.ExponentialTransfer
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Retest.FormalArray
/-! # Evaluation of displayed coefficients at the interpolated points -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (γ : Space m) {D : PacketData C}
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (D.plan Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {items : List (PacketAtom C)} {points : ι → ℂ} {cost : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily A E items points cost) (q : ι)

theorem label_target (held : LiftedPrefix L) (s : Bool) (a : PacketLabel m)
    (old : points q ∈ displayedLabelRoom (A.test q) s a) :
    points q ∈ displayedLabelRoom (L.family.test q) s a ∧
    ∃ j, points q ∈ ((L.family.test q).geometry.room s j).domain := by
  by_cases h : a.1.val < m
  · simp only [displayedLabelRoom,dite_eq_left h] at old ⊢
    have next := held.bands q s _ old
    exact ⟨next,_,next⟩
  · simp only [displayedLabelRoom,dite_eq_right h,mem_iUnion] at old ⊢
    obtain ⟨j,hj⟩ := old
    exact ⟨⟨j,held.bands q s j hj⟩,j,held.bands q s j hj⟩

theorem factor_target (s : Bool) (a : PacketLabel m)
    (listed : ∀ c ∈ rawList C γ s a, c ∈ items) :
    points q ∈ factorDomain γ (L.evaluation q) s a := by
  obtain ⟨d,v⟩ := a
  induction d using Fin.lastCases with
  | last => simp [factorDomain]
  | cast j =>
    simp only [factorDomain,Fin.val_castSucc,dite_eq_left j.isLt]
    exact mem_iInter.mpr fun f => L.domains q _ (listed _ (factor_mem C γ s j v f))

variable {R S : PacketRequest m n k b}
  (h : (displayedSourceRequest F C γ (coeff C) (rep C) R).Refines (D.plan Q).working)
  (h' : (displayedSourceRequest F C γ (coeff C) (rep C) S).Refines (D.plan L.request).working)

/-- At the terminal level only the ordinary leaf remains.
At all other levels we use the lift on the precise owning band.
Source: `04-calculus.tex:95–109,245–264,315–354`. -/
theorem raw_transfer (s : Bool) (a : PacketLabel m)
    (old : points q ∈ displayedLabelRoom (A.test q) s a)
    (listed : ∀ c ∈ rawList C γ s a, c ∈ items) :
    Transfers ((currentCore C γ).raw s a) ((A.test q).input (points q))
      ((evaluate γ (E q) h).raw s a).lift ((evaluate γ (L.evaluation q) h').raw s a).lift := by
  obtain ⟨d,v⟩ := a
  induction d using Fin.lastCases with
  | last =>
    have positive : 0 < m := C.firstBand_zero ▸ C.firstBand.isLt
    change Transfers (displayedRaw F C γ (coeff C) (rep C) s (PacketLabel.leaf m v)) _ _ _
    rw [displayedRaw_of_leaf F C γ (coeff C) (rep C) s _ rfl positive.ne']
    intro r
    exact ⟨⟨((evaluate γ (L.evaluation q) h').raw s ⟨Fin.last m,v⟩).lift,
      r.contains,rfl⟩,EventuallyEq.rfl⟩
  | cast j =>
    rw [displayedLabelRoom_band] at old
    rw [(evaluate γ (E q) h).raw_lift s j v,(evaluate γ (L.evaluation q) h').raw_lift s j v]
    exact band_value γ L q s j v old listed

/-- All representatives on the returned mark give the same germ
at the exact lifted input. Every Taylor factor is taken on this
one lift before the comparison is made.
Source: `04-calculus.tex:95–109,223–241,315–354,692–705`. -/
theorem matched (held : LiftedPrefix L) (u : PacketAtom (currentCore C γ))
    (old : points q ∈ u.domain (evaluate γ (E q) h))
    (listed : ∀ a ∈ atoms C γ u, a ∈ items) :
    points q ∈ u.domain (evaluate γ (L.evaluation q) h') ∧
    ∀ (r : RepresentativeAt u.function (u.evaluation (evaluate γ (E q) h)).lift
          ((A.test q).input (points q)))
      (v : RepresentativeAt u.function (u.evaluation (evaluate γ (L.evaluation q) h')).lift
          ((L.family.test q).input (points q))),
      u.function.value r.representative =ᶠ[𝓝 ((A.test q).input (points q))]
        u.function.value v.representative := by
  let original := displayedMergeRequest_refines_right F C γ (coeff C) (rep C) R _ h
  let next := displayedMergeRequest_refines_right F C γ (coeff C) (rep C) S _ h'
  cases u with
  | raw s a =>
    have factors : ∀ c ∈ rawList C γ s a, c ∈ items :=
      fun c hc => listed c (List.mem_append_left _ hc)
    have domain : points q ∈ displayedFactorRegion (L.evaluation q) γ s a :=
      (domainAtoms_iff γ (L.evaluation q)).mpr fun c hc =>
        L.domains q c (listed c (List.mem_append_right _ hc))
    have label : points q ∈ displayedLabelRoom (A.test q) s a := by
      have room : points q ∈ displayedLabelRoom ((A.test q).weaken original) s a := old.1.1.1.2
      simpa only [displayedLabelRoom, (A.test q).weaken_room_of_backstep original rfl] using room
    obtain ⟨room,j,inside⟩ := label_target L q held s a label
    obtain ⟨r,_⟩ := ((evaluate γ (E q) h).raw s a).sample_representative old
    obtain ⟨v,hv⟩ := raw_transfer γ L q h h' s a label factors r
    have nextRoom : points q ∈ displayedLabelRoom ((L.family.test q).weaken next) s a := by
      simpa only [displayedLabelRoom, (L.family.test q).weaken_room_of_backstep next rfl] using room
    have base : points q ∈ (displayedEvaluationOfBase F C γ (coeff C) (rep C) h'
        (L.evaluation q)).domain s a :=
      ⟨⟨⟨⟨((L.family.test q).room_ordinary_range inside).1,
          (L.family.test q).geometry.path_domain s j inside⟩,nextRoom⟩,
        ⟨v.representative,(L.input q).symm ▸ v.contains,v.same_lift⟩⟩,domain⟩
    refine ⟨⟨base,base,factor_target γ L q s a factors⟩,?_⟩
    intro x y
    exact (x.same_germ r).trans (hv.trans (v.same_germ
      ⟨y.representative,L.input q ▸ y.contains,y.same_lift⟩))
  | backgroundRaw j s a =>
    have ha := listed (.backgroundRaw j s a) List.mem_cons_self
    exact ⟨⟨L.domains q _ ha,L.domains q _ ha⟩,L.germs q _ ha⟩
  | background s j l =>
    have ha := listed (.background s j l) List.mem_cons_self
    exact ⟨(L.family.test q).mem_weaken_domain_of_backstep next rfl
      (sign := s) (j := j) (L.domains q _ ha), L.germs q _ ha⟩
  | logarithm s j l =>
    have ha := listed (.logarithm s j l) List.mem_cons_self
    exact ⟨(L.family.test q).mem_weaken_domain_of_backstep next rfl
      (sign := s) (j := j) (L.domains q _ ha), L.germs q _ ha⟩
  | cutoff v =>
    have ha := listed (.cutoff v) List.mem_cons_self
    exact ⟨L.domains q _ ha,L.germs q _ ha⟩

#print axioms raw_transfer
#print axioms matched

end Hilbert16.CleanRoom.Calculation.Exponential
