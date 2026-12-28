import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootFamily
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootPacket
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootUniform
/-
Selected first-band couplings along supplied histories.

Each history test is heterogeneously equal to one member of a controlled
family on the same request. Transporting the history evaluation along those
equalities makes the family evaluation use the same raw root jet, so the two
first-band packet values agree. The selected prefix is the first-band
coupling of that history. With no retained join, no join index lies before
the first band.
Source: 03-separation.tex:1211–1224,1335–1354.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- Move a packet evaluation across an equal request and an equal test. -/
def castPacketEvaluation {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    (hR : R₀ = R₁) (hT : HEq T₀ T₁) (E : PacketEvaluation C T₀) :
    PacketEvaluation C T₁ := by
  subst hR
  exact eq_of_heq hT ▸ E

theorem castPacketEvaluation_raw_jet {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    (hR : R₀ = R₁) (hT : HEq T₀ T₁) (E : PacketEvaluation C T₀)
    (sign : Bool) (α : PacketLabel m) :
    ((castPacketEvaluation hR hT E).raw sign α).jet = (E.raw sign α).jet := by
  subst hR
  have hteq : T₀ = T₁ := eq_of_heq hT
  subst hteq
  rfl

theorem castPacketEvaluation_lift {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    (hR : R₀ = R₁) (hT : HEq T₀ T₁) (E : PacketEvaluation C T₀) :
    (castPacketEvaluation hR hT E).lift = E.lift := by
  subst hR
  have hteq : T₀ = T₁ := eq_of_heq hT
  subst hteq
  rfl

/-- The admitted first band lies in the raw root domain once that label is requested. -/
theorem root_room_in_raw {T : PacketTest F n b R} (E : PacketEvaluation C T)
    {p : Fin m} (hp : p.val = 0)
    (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels) (sign : Bool) :
    T.admittedRegion E.coverageThreshold sign p .band ⊆ E.domain sign (PacketLabel.root m) := by
  have hroot : (⟨p.castSucc, prefixCoefficients (0 : Space m) p⟩ : PacketLabel m) =
      PacketLabel.root m := zero_band_raw_label hp (0 : Space m)
  rw [← hroot]
  exact E.requested_band sign p (prefixCoefficients (0 : Space m) p) (by
    rw [hroot]
    exact hlabel sign)

variable {V : PacketPathSupply C D} {A : ControlledPacketTests F b R ℕ}
  (hist : ℕ → V.History)
  (hreq : ∀ q, (V.state (hist q)).request = R)
  (htest : ∀ q, HEq ((V.state (hist q)).family.test ()) (A.test q))

/-- The family evaluation is the history evaluation, transported to the family test. -/
def rootHistoryEvaluation (q : ℕ) : PacketEvaluation C (A.test q) :=
  castPacketEvaluation (hreq q) (htest q) ((V.state (hist q)).evaluation ())

theorem rootHistoryEvaluation_raw_jet (q : ℕ) (sign : Bool) :
    ((rootHistoryEvaluation hist hreq htest q).raw sign (PacketLabel.root m)).jet =
      (((V.state (hist q)).evaluation ()).raw sign (PacketLabel.root m)).jet :=
  castPacketEvaluation_raw_jet (hreq q) (htest q)
    ((V.state (hist q)).evaluation ()) sign (PacketLabel.root m)

theorem rootHistoryEvaluation_lift (q : ℕ) :
    (rootHistoryEvaluation hist hreq htest q).lift =
      ((V.state (hist q)).evaluation ()).lift :=
  castPacketEvaluation_lift (hreq q) (htest q) ((V.state (hist q)).evaluation ())

/-- Each transported admitted band lies in the raw root domain. -/
theorem rootHistoryRaw (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels) :
    ∀ q sign, (A.test q).admittedRegion (rootHistoryEvaluation hist hreq htest q).coverageThreshold
        sign C.firstBand .band ⊆
      (rootHistoryEvaluation hist hreq htest q).domain sign (PacketLabel.root m) :=
  fun q sign =>
    root_room_in_raw (rootHistoryEvaluation hist hreq htest q) C.firstBand_zero hlabel sign

/-- The selected evaluation has the same two root domains and jets after
transport to the equal family test. Source: 03-separation.tex:91–120. -/
theorem rootValue_cast {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    (hR : R₀ = R₁) (hT : HEq T₀ T₁) (E : PacketEvaluation C T₀) :
    rootValue E = rootValue (castPacketEvaluation hR hT E) := by
  subst hR
  cases eq_of_heq hT
  rfl

/-- The first-band coupling of the transported history evaluations. -/
def rootHistoryFamily (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels)
    (B : DifferentiatedPacketBounds A (rootHistoryEvaluation hist hreq htest)) :
    CoupledFamily A (rootHistoryEvaluation hist hreq htest) C.firstBand 0 :=
  rootCoupledFamily A (rootHistoryEvaluation hist hreq htest) C.firstBand_zero
    hlabel B

/-- One selected first-band prefix, using the history's own bounds. -/
def rootHistoryPrefix (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels)
    (hjoins : R.retainedJoins = ∅) (q : ℕ)
    (U0 : FirstBandUniformData ((V.state (hist q)).family)
      ((V.state (hist q)).evaluation) ((V.state (hist q)).bounds)) :
    SelectedCoupledPrefix V C.firstBand 0 :=
  { history := hist q
    coupled := rootCoupledFamily ((V.state (hist q)).family)
      ((V.state (hist q)).evaluation) C.firstBand_zero U0.raw_root
      ((V.state (hist q)).bounds)
    control := rootQuantitativeControl ((V.state (hist q)).family)
      ((V.state (hist q)).evaluation) C.firstBand_zero
      ((V.state (hist q)).bounds) U0
    no_later_joins := by
      intro j hj
      rw [hreq q, hjoins] at hj
      exact (Finset.notMem_empty j hj).elim }

/-- The transported family is the selected first-band coupling of the histories. -/
def rootHistorySelection (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels)
    (hjoins : R.retainedJoins = ∅)
    (B : DifferentiatedPacketBounds A (rootHistoryEvaluation hist hreq htest))
    (U0 : ∀ q, FirstBandUniformData ((V.state (hist q)).family)
      ((V.state (hist q)).evaluation) ((V.state (hist q)).bounds)) :
    SelectedCoupledFamily V (rootHistoryFamily hist hreq htest hlabel B) where
  selected := fun q => rootHistoryPrefix hist hreq hlabel hjoins q (U0 q)
  request := hreq
  tests := htest
  values := by
    intro q sign
    exact rootValue_cast (hreq q) (htest q) ((V.state (hist q)).evaluation ())
  lifts := by
    intro q
    have hleft : (((rootHistoryPrefix hist hreq hlabel hjoins q (U0 q)).evaluation
        ()).lift) = ((V.state (hist q)).evaluation ()).lift := rfl
    rw [hleft]
    exact (rootHistoryEvaluation_lift hist hreq htest q).symm

/-- One selected first-band prefix at a threshold raised past every room start.
The raised side margin is the frozen good-collar margin. The leading buffer is
the empty-join side-weight bound. -/
def rootHistoryPrefixRaised (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels)
    (hjoins : R.retainedJoins = ∅) (q : ℕ)
    (hR : R = (D.plan (rootRequest D)).working) :
    SelectedCoupledPrefix V C.firstBand 0 :=
  let raised := emptyJoinHistoryUniformOn D ((hreq q).trans hR)
    ((V.state (hist q)).family) ((V.state (hist q)).evaluation)
    ((V.state (hist q)).bounds)
  { history := hist q
    coupled := rootCoupledFamily ((V.state (hist q)).family)
      ((V.state (hist q)).evaluation) C.firstBand_zero raised.2.raw_root raised.1
    control := rootQuantitativeControl ((V.state (hist q)).family)
      ((V.state (hist q)).evaluation) C.firstBand_zero raised.1 raised.2
    no_later_joins := by
      intro j hj
      rw [hreq q, hjoins] at hj
      exact (Finset.notMem_empty j hj).elim }

/-- The transported family is the selected coupling of the raised history prefixes.
The same root value is used on the equal tests. -/
def rootHistorySelectionRaised (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels)
    (hjoins : R.retainedJoins = ∅)
    (hR : R = (D.plan (rootRequest D)).working)
    (B : DifferentiatedPacketBounds A (rootHistoryEvaluation hist hreq htest)) :
    SelectedCoupledFamily V (rootHistoryFamily hist hreq htest hlabel B) where
  selected := fun q =>
    rootHistoryPrefixRaised hist hreq hlabel hjoins q hR
  request := hreq
  tests := htest
  values := by
    intro q sign
    exact rootValue_cast (hreq q) (htest q) ((V.state (hist q)).evaluation ())
  lifts := by
    intro q
    have hleft : (((rootHistoryPrefixRaised hist hreq hlabel hjoins q hR).evaluation
        ()).lift) = ((V.state (hist q)).evaluation ()).lift := rfl
    rw [hleft]
    exact (rootHistoryEvaluation_lift hist hreq htest q).symm

#print axioms castPacketEvaluation
#print axioms castPacketEvaluation_raw_jet
#print axioms castPacketEvaluation_lift
#print axioms root_room_in_raw
#print axioms rootHistoryEvaluation_raw_jet
#print axioms rootHistoryEvaluation_lift
#print axioms rootHistorySelection
#print axioms rootHistoryPrefixRaised
#print axioms rootHistorySelectionRaised

end Hilbert16.RootTargets
