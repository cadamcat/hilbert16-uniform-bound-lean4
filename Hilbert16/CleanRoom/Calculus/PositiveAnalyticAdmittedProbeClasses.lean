import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeAdmission
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeKeys
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReservedProbeSelection
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Finite cleanup probe classes with admission bounds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}

/-- Reserve the cleanup class of every operand at each finite output demand.
The nominal probe keeps the operand words and cuts. The selected ceiling
keeps its prescribed lower bound at every retained join.
Source: `03-separation.tex:91–147` and `04-calculus.tex:34–77,494–537,795–855`. -/
theorem exists_admittedAnalyticCleanupProbeClasses_above {Key : Type} [Fintype Key]
    (H : RegularOperation T coeff) (O Q : Key → PacketRequest m n k b)
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (datum : ∀ e, PacketData (T.core e)) (continuation : ∀ e, RoomComplexPathSupply (T.core e) (datum e))
    (floor : Fin s × Key → Fin m → ℝ)
    (native : ∀ i : Fin s × Key,
      ReservedCleanupReplyClassesAbove (datum i.1) (continuation i.1) mark (memberDemand H (O i.2) (Q i.2))
        (memberDemand H (O i.2) (Q i.2)).derivatives (floor i)) :
    ∃ (nominal selected : Fin s × Key → PacketRequest m n k b) (orderBound : Fin s × Key → ℕ)
      (ceiling : Fin s × Key → Fin m → ℝ) (lead reserveBound : Fin s × Key → ℝ),
      (∀ i, 0 ≤ lead i) ∧ (∀ i, IsOpen (selected i).ordinary.larger) ∧
      (∀ i, Blueprint.complexify b ∈ (selected i).ordinary.larger) ∧ (∀ i j, 0 < ceiling i j) ∧
      (∀ i, ∀ j ∈ (O i.2).retainedJoins, floor i j ≤ ceiling i j) ∧
      (∀ i, (selected i).jetOrder ≤ orderBound i) ∧ (∀ i, (selected i).taylorOrder ≤ orderBound i) ∧
      (∀ i, 0 ≤ reserveBound i) ∧
      (∀ i, CleanupProbeReplyWithReserve (datum i.1) (continuation i.1) mark (nominal i) (selected i)
        (ceiling i) (lead i) (datum i.1).familyReserve (reserveBound i)) ∧
      ∀ key, AnalyticProbeKeysFit H Finset.univ nominal (O key) (Q key) := by
  classical
  let base (i : Fin s × Key) := memberDemand H (O i.2) (Q i.2)
  choose minimum lead lead0 chooseClass using native
  let nominal (i : Fin s × Key) : PacketRequest m n k b :=
    { base i with
      jetOrder := max (base i).jetOrder (minimum i)
      taylorOrder := max (base i).taylorOrder (minimum i) }
  have keeps (i : Fin s × Key) : KeepsLabels (base i).withBandGapTransitions (nominal i).withBandGapTransitions :=
    ⟨rfl, rfl, rfl, fun _ hw => hw, rfl, rfl, le_max_left _ _, le_max_left _ _, rfl, rfl, rfl, rfl, rfl⟩
  choose selected orderBound ceiling reserveBound opened contains positive above reserve0 respond using
    fun i : Fin s × Key =>
      chooseClass i (nominal i) (keeps i) (fun _ hw => hw) (le_max_right _ _) (le_max_right _ _)
  have probes (i : Fin s × Key) := cleanupProbeWithReserve_of_reservedClass (positive i) (respond i)
  exact ⟨nominal, selected, orderBound, ceiling, lead, reserveBound, lead0, opened, contains, positive, above,
    fun i => (probes i).1, fun i => (probes i).2.1, reserve0, fun i => (probes i).2.2,
    fun key => ⟨fun _ => key, fun _ => Finset.mem_univ _, fun _ => rfl, fun _ => subset_rfl, fun _ _ ht => ht⟩⟩

/-- Reserve a cleanup class at each finite output demand from the
bounded prepared replies. The classes bound the orders and admission
distances of the actual replies.
Source: `03-separation.tex:91–147` and `04-calculus.tex:34–77,494–537,795–855`. -/
theorem exists_admittedAnalyticCleanupProbeClasses {Key : Type} [Fintype Key]
    (H : RegularOperation T coeff) (O Q : Key → PacketRequest m n k b)
    (germ : ∀ key, OrdinaryRequirementsAtGerm (memberDemand H (O key) (Q key)))
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (datum : ∀ e, PacketData (T.core e)) (continuation : ∀ e, RoomComplexPathSupply (T.core e) (datum e))
    (native : ∀ e, SelectedBoundedPreparedRepliesInReservedClasses (datum e) (continuation e) mark) :
    ∃ (nominal selected : Fin s × Key → PacketRequest m n k b) (orderBound : Fin s × Key → ℕ)
      (ceiling : Fin s × Key → Fin m → ℝ) (lead reserveBound : Fin s × Key → ℝ),
      (∀ i, 0 ≤ lead i) ∧ (∀ i, IsOpen (selected i).ordinary.larger) ∧
      (∀ i, Blueprint.complexify b ∈ (selected i).ordinary.larger) ∧ (∀ i j, 0 < ceiling i j) ∧
      (∀ i, (selected i).jetOrder ≤ orderBound i) ∧ (∀ i, (selected i).taylorOrder ≤ orderBound i) ∧
      (∀ i, 0 ≤ reserveBound i) ∧
      (∀ i, CleanupProbeReplyWithReserve (datum i.1) (continuation i.1) mark (nominal i) (selected i)
        (ceiling i) (lead i) (datum i.1).familyReserve (reserveBound i)) ∧
      ∀ key, AnalyticProbeKeysFit H Finset.univ nominal (O key) (Q key) := by
  obtain ⟨nominal, selected, orderBound, ceiling, lead, reserveBound, lead0, opened, contains, positive, _,
    jetFit, taylorFit, reserve0, respond, covered⟩ :=
    exists_admittedAnalyticCleanupProbeClasses_above H O Q datum continuation (fun _ _ => 0) fun i =>
      reservedCleanupReplyClassesAbove_zero (native i.1) _ (germ i.2) _
  exact ⟨nominal, selected, orderBound, ceiling, lead, reserveBound, lead0, opened, contains, positive,
    jetFit, taylorFit, reserve0, respond, covered⟩

/-- The selected admitted probes for one initial output demand.
Each operand has one nominal key and its own preparation reserve.
Source: `03-separation.tex:91–112,142–172` and `04-calculus.tex:34–77,494–537`. -/
structure InitialAdmittedCleanupProbes (H : RegularOperation T coeff)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (datum : ∀ e, PacketData (T.core e)) (continuation : ∀ e, RoomComplexPathSupply (T.core e) (datum e))
    (O Q : PacketRequest m n k b) where
  nominal : Fin s × Unit → PacketRequest m n k b
  selected : Fin s × Unit → PacketRequest m n k b
  orderBound : Fin s × Unit → ℕ
  ceiling : Fin s × Unit → Fin m → ℝ
  lead : Fin s × Unit → ℝ
  reserveBound : Fin s × Unit → ℝ
  jet_le : ∀ i, (selected i).jetOrder ≤ orderBound i
  taylor_le : ∀ i, (selected i).taylorOrder ≤ orderBound i
  positive : ∀ i j, 0 < ceiling i j
  reply : ∀ i, CleanupProbeReplyWithReserve (datum i.1) (continuation i.1) mark (nominal i) (selected i)
    (ceiling i) (lead i) (datum i.1).familyReserve (reserveBound i)
  keys : AnalyticProbeKeysFit H Finset.univ nominal O Q

/-- Select the initial probes with their prescribed lower ceilings
at the retained joins of the request.
Source: `03-separation.tex:91–112,142–172` and `04-calculus.tex:34–77,494–537`. -/
theorem initialAdmittedCleanupProbes_exists_above (H : RegularOperation T coeff) (O Q : PacketRequest m n k b)
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (datum : ∀ e, PacketData (T.core e)) (continuation : ∀ e, RoomComplexPathSupply (T.core e) (datum e))
    (floor : Fin s → Fin m → ℝ)
    (native : ∀ e : Fin s,
      let demand := memberDemand H O { Q with ordinaryDomainRequirements := [] }
      ReservedCleanupReplyClassesAbove (datum e) (continuation e) mark demand demand.derivatives (floor e)) :
    ∃ probes : InitialAdmittedCleanupProbes H mark datum continuation O Q,
      ∀ i, ∀ j ∈ O.retainedJoins, floor i.1 j ≤ probes.ceiling i j := by
  let probe : PacketRequest m n k b := { Q with ordinaryDomainRequirements := [] }
  obtain ⟨nominal, selected, orderBound, ceiling, lead, reserveBound, _, _, _, positive, above,
    jetFit, taylorFit, _, reply, covered⟩ :=
    exists_admittedAnalyticCleanupProbeClasses_above H (fun _ : Unit => O) (fun _ => probe)
      datum continuation (fun i => floor i.1) (fun i => native i.1)
  have keys : AnalyticProbeKeysFit H Finset.univ nominal O Q := covered ()
  exact ⟨⟨nominal, selected, orderBound, ceiling, lead, reserveBound, jetFit, taylorFit, positive, reply, keys⟩, above⟩

/-- Select the initial probes at the exact operand words and cuts.
The finite probe demand leaves room fitting to the initial chart service.
Source: `03-separation.tex:91–112,142–172` and `04-calculus.tex:34–77,494–537`. -/
theorem initialAdmittedCleanupProbes_nonempty (H : RegularOperation T coeff) (O Q : PacketRequest m n k b)
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (datum : ∀ e, PacketData (T.core e)) (continuation : ∀ e, RoomComplexPathSupply (T.core e) (datum e))
    (native : ∀ e, SelectedBoundedPreparedRepliesInReservedClasses (datum e) (continuation e) mark) :
    Nonempty (InitialAdmittedCleanupProbes H mark datum continuation O Q) := by
  let probe : PacketRequest m n k b := { Q with ordinaryDomainRequirements := [] }
  have probeGerm : OrdinaryRequirementsAtGerm (memberDemand H O probe) :=
    fun _ listed => (List.not_mem_nil listed).elim
  obtain ⟨nominal, selected, orderBound, ceiling, lead, reserveBound, _, _, _, positive,
    jetFit, taylorFit, _, reply, covered⟩ :=
    exists_admittedAnalyticCleanupProbeClasses H (fun _ : Unit => O) (fun _ => probe) (fun _ => probeGerm)
      datum continuation native
  have keys : AnalyticProbeKeysFit H Finset.univ nominal O Q := covered ()
  exact ⟨⟨nominal, selected, orderBound, ceiling, lead, reserveBound, jetFit, taylorFit, positive, reply, keys⟩⟩

variable {v w : ℕ}

/-- The admitted cleanup probes of the active analytic occurrences in a
finite later request, with the bounds of their actual preparation classes.
Source: `03-separation.tex:91–112,142–147,191–205` and
`04-calculus.tex:34–77,245–313,494–537,795–855`. -/
structure LaterAdmittedCleanupProbes (H : RegularOperation T coeff) (rm : Room T H.domain)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (place : Fin w → Option (Fin v)) (P : Set (Fin w)) (R : ListRequest m n k w b)
    (datum : ∀ e, PacketData (T.core e)) (continuation : ∀ e, RoomComplexPathSupply (T.core e) (datum e)) where
  Key : Type
  keys : Finset (Fin s × Key)
  nominal : Fin s × Key → PacketRequest m n k b
  selected : Fin s × Key → PacketRequest m n k b
  orderBound : Fin s × Key → ℕ
  ceiling : Fin s × Key → Fin m → ℝ
  lead : Fin s × Key → ℝ
  reserveBound : Fin s × Key → ℝ
  jet_le : ∀ i ∈ keys, (selected i).jetOrder ≤ orderBound i
  taylor_le : ∀ i ∈ keys, (selected i).taylorOrder ≤ orderBound i
  positive : ∀ i ∈ keys, ∀ j, 0 < ceiling i j
  reply : ∀ i ∈ keys, CleanupProbeReplyWithReserve (datum i.1) (continuation i.1) mark (nominal i) (selected i)
    (ceiling i) (lead i) (datum i.1).familyReserve (reserveBound i)
  covers : ∀ e ∈ P, place e = none →
    AnalyticProbeKeysFit H keys nominal R.controls ((analyticClosure H rm).next (R.member e))

/-- At the same selected joins and finite items, the actual ask uses the
same cleanup probes and their selected working rooms.
Source: `03-separation.tex:91–147` and `04-calculus.tex:34–77,245–313`. -/
def LaterAdmittedCleanupProbes.forSameItems
    {H : RegularOperation T coeff} {rm : Room T H.domain}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {place : Fin w → Option (Fin v)}
    {P : Set (Fin w)} {R₀ R : ListRequest m n k w b}
    {datum : ∀ e, PacketData (T.core e)} {continuation : ∀ e, RoomComplexPathSupply (T.core e) (datum e)}
    (probes : LaterAdmittedCleanupProbes H rm mark place P R₀ datum continuation)
    (joins : R.controls.retainedJoins = R₀.controls.retainedJoins)
    (items : ∀ e ∈ P, R.items e = R₀.items e) :
    LaterAdmittedCleanupProbes H rm mark place P R datum continuation where
  Key := probes.Key
  keys := probes.keys
  nominal := probes.nominal
  selected := probes.selected
  orderBound := probes.orderBound
  ceiling := probes.ceiling
  lead := probes.lead
  reserveBound := probes.reserveBound
  jet_le := probes.jet_le
  taylor_le := probes.taylor_le
  positive := probes.positive
  reply := probes.reply
  covers e he analytic := AnalyticProbeKeysFit.later H rm e (probes.covers e he analytic) joins rfl (items e he)

/-- The demand for a later cleanup probe uses the trial room and the
words and cuts of its analytic occurrence. The chart service fits the
ordinary-domain requirements of the eventual answer. -/
abbrev laterCleanupProbeDemand (H : RegularOperation T coeff) (rm : Room T H.domain)
    (R : ListRequest m n k w b) (probeRoom : OrdinaryRoom n b) (e : Fin w) : PacketRequest m n k b :=
  memberDemand H (R.controls.withRoom probeRoom)
    { (analyticClosure H rm).next (R.member e) with ordinaryDomainRequirements := [] }

/-- Select one cleanup probe per operand of each active analytic occurrence.
Each selected class retains the prescribed lower ceiling at the held joins.
Source: `03-separation.tex:91–147,191–205` and
`04-calculus.tex:34–77,245–313,494–537,795–855`. -/
theorem LaterAdmittedCleanupProbes.exists_above (H : RegularOperation T coeff) (rm : Room T H.domain)
    (place : Fin w → Option (Fin v)) (P : Set (Fin w)) (R : ListRequest m n k w b)
    (probeRoom : OrdinaryRoom n b) {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (datum : ∀ e, PacketData (T.core e)) (continuation : ∀ e, RoomComplexPathSupply (T.core e) (datum e))
    (floor : Fin m → ℝ)
    (native : ∀ a e, e ∈ P → place e = none →
      let demand := laterCleanupProbeDemand H rm R probeRoom e
      ReservedCleanupReplyClassesAbove (datum a) (continuation a) mark demand demand.derivatives floor) :
    let active := {e : Fin w // e ∈ P ∧ place e = none}
    let _ : Fintype active := Fintype.ofFinite active
    ∃ probes : LaterAdmittedCleanupProbes H rm mark place P R datum continuation,
      probes.keys.card = s * Fintype.card active ∧
      ∀ i ∈ probes.keys, ∀ j ∈ R.controls.retainedJoins, floor j ≤ probes.ceiling i j := by
  classical
  intro active
  let _ : Fintype active := Fintype.ofFinite active
  let probeControls := R.controls.withRoom probeRoom
  let demand (e : active) := (analyticClosure H rm).next (R.member e.val)
  let probeItems (e : active) : PacketRequest m n k b := { demand e with ordinaryDomainRequirements := [] }
  obtain ⟨nominal, selected, orderBound, ceiling, lead, reserveBound, _, _, _, positive, above,
    jetFit, taylorFit, _, reply, covered⟩ :=
    exists_admittedAnalyticCleanupProbeClasses_above H (fun _ => probeControls) probeItems datum continuation
      (fun _ => floor) (fun i => native i.1 i.2.val i.2.property.1 i.2.property.2)
  have actualKeys (e : active) : AnalyticProbeKeysFit H Finset.univ nominal R.controls (demand e) := covered e
  let probes : LaterAdmittedCleanupProbes H rm mark place P R datum continuation :=
    ⟨active, Finset.univ, nominal, selected, orderBound, ceiling, lead, reserveBound,
      fun i _ => jetFit i, fun i _ => taylorFit i, fun i _ => positive i, fun i _ => reply i,
      fun e he analytic => actualKeys ⟨e, he, analytic⟩⟩
  refine ⟨probes, ?_, fun i _ => above i⟩
  change (Finset.univ : Finset (Fin s × active)).card = s * Fintype.card active
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- The bounded native selector yields the active probes with their
actual classes and admission bounds.
Source: `03-separation.tex:91–147,191–205` and
`04-calculus.tex:34–77,245–313,494–537,795–855`. -/
theorem LaterAdmittedCleanupProbes.exists_of_nativeReplies (H : RegularOperation T coeff) (rm : Room T H.domain)
    (place : Fin w → Option (Fin v)) (P : Set (Fin w)) (R : ListRequest m n k w b)
    (probeRoom : OrdinaryRoom n b) {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (datum : ∀ e, PacketData (T.core e)) (continuation : ∀ e, RoomComplexPathSupply (T.core e) (datum e))
    (native : ∀ e, SelectedBoundedPreparedRepliesInReservedClasses (datum e) (continuation e) mark) :
    let active := {e : Fin w // e ∈ P ∧ place e = none}
    let _ : Fintype active := Fintype.ofFinite active
    ∃ probes : LaterAdmittedCleanupProbes H rm mark place P R datum continuation,
      probes.keys.card = s * Fintype.card active := by
  obtain ⟨probes, card, _⟩ :=
    exists_above H rm place P R probeRoom datum continuation (fun _ => 0) fun a _ _ _ =>
      reservedCleanupReplyClassesAbove_zero (native a) _ (fun _ listed => (List.not_mem_nil listed).elim) _
  exact ⟨probes, card⟩

/-- At the canonical append only the last slot asks for analytic cleanup,
so its later demand uses at most one probe per operand and each such
probe retains the prescribed lower ceiling.
Source: `04-calculus.tex:197–241,494–537,623–652`. -/
theorem LaterAdmittedCleanupProbes.exists_append_above (H : RegularOperation T coeff)
    (rm : Room T H.domain) (P : Set (Fin (v + 1))) (R : ListRequest m n k (v + 1) b)
    (probeRoom : OrdinaryRoom n b) {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (datum : ∀ e, PacketData (T.core e)) (continuation : ∀ e, RoomComplexPathSupply (T.core e) (datum e))
    (floor : Fin m → ℝ)
    (native : ∀ a, Fin.last v ∈ P →
      let demand := laterCleanupProbeDemand H rm R probeRoom (Fin.last v)
      ReservedCleanupReplyClassesAbove (datum a) (continuation a) mark demand demand.derivatives floor) :
    ∃ probes : LaterAdmittedCleanupProbes H rm mark (Fin.lastCases (none : Option (Fin v)) some) P R datum continuation,
      probes.keys.card ≤ s ∧
      ∀ i ∈ probes.keys, ∀ j ∈ R.controls.retainedJoins, floor j ≤ probes.ceiling i j := by
  classical
  let slot : Fin (v + 1) → Option (Fin v) := Fin.lastCases none some
  let active := {e : Fin (v + 1) // e ∈ P ∧ slot e = none}
  let _ : Fintype active := Fintype.ofFinite active
  have last : ∀ e, slot e = none → e = Fin.last v := by
    intro e
    refine Fin.lastCases (motive := fun i => slot i = none → i = Fin.last v) (fun _ => rfl) ?_ e
    intro i hi
    simp [slot] at hi
  have one : Fintype.card active ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun x y => Subtype.ext ((last x.val x.property.2).trans (last y.val y.property.2).symm)
  obtain ⟨probes, cardinal, above⟩ :=
    exists_above H rm slot P R probeRoom datum continuation floor fun a e he analytic => by
      have eq := last e analytic
      subst e
      exact native a he
  exact ⟨probes, cardinal.trans_le (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left s one), above⟩

/-- A canonical append uses at most one bounded cleanup probe per operand. -/
theorem LaterAdmittedCleanupProbes.exists_append_of_nativeReplies (H : RegularOperation T coeff)
    (rm : Room T H.domain) (P : Set (Fin (v + 1))) (R : ListRequest m n k (v + 1) b)
    (probeRoom : OrdinaryRoom n b) {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (datum : ∀ e, PacketData (T.core e)) (continuation : ∀ e, RoomComplexPathSupply (T.core e) (datum e))
    (native : ∀ e, SelectedBoundedPreparedRepliesInReservedClasses (datum e) (continuation e) mark) :
    ∃ probes : LaterAdmittedCleanupProbes H rm mark (Fin.lastCases (none : Option (Fin v)) some) P R datum continuation,
      probes.keys.card ≤ s := by
  obtain ⟨probes, cardinal, _⟩ :=
    exists_append_above H rm P R probeRoom datum continuation (fun _ => 0) fun a _ =>
      reservedCleanupReplyClassesAbove_zero (native a) _ (fun _ listed => (List.not_mem_nil listed).elim) _
  exact ⟨probes, cardinal⟩

#print axioms exists_admittedAnalyticCleanupProbeClasses_above
#print axioms exists_admittedAnalyticCleanupProbeClasses
#print axioms initialAdmittedCleanupProbes_exists_above
#print axioms initialAdmittedCleanupProbes_nonempty
#print axioms LaterAdmittedCleanupProbes.forSameItems
#print axioms LaterAdmittedCleanupProbes.exists_above
#print axioms LaterAdmittedCleanupProbes.exists_of_nativeReplies
#print axioms LaterAdmittedCleanupProbes.exists_append_above
#print axioms LaterAdmittedCleanupProbes.exists_append_of_nativeReplies

end Hilbert16.CleanRoom.PositiveAnalytic
