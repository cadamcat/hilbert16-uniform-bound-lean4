import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Hilbert16.Blueprint
open Hilbert16.FlagContours (dominanceWeight)

/-- Certified families have a rebase whose angular rooms remain inside the
corresponding original rooms, with all the certified rebase outputs.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def CertifiedFamilyRebaseDomains
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Cr R}
    {V : PacketAvailability Cr plan}
    (U : UniformForwardAnchorProduction Cr plan V) : Prop :=
  ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V U.rateConstant R),
    U.certified R S →
    ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' → HeldDemandsKept R R' →
    (∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger) →
    OrdinaryRoomFits Cr (R.withRoom R'.ordinary) R' →
    BackgroundRoomFits Cr (R.withRoom R'.ordinary) R' →
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧
      OrdinaryRoomFits Cr (R.withRoom R'.ordinary) R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V U.rateConstant R'',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ U.certified R'' S' ∧ S'.GrowthAt R' U.growthBound ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain)

/-- A certified rebase can preserve the side powers on the same successor
whose angular domains lie inside the original domains.
Source: 03-separation.tex:91–112,413–433. -/
def CertifiedFamilyRebaseSidePower
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Cr R}
    {V : PacketAvailability Cr plan}
    (U : UniformForwardAnchorProduction Cr plan V) : Prop :=
  ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V U.rateConstant R),
    U.certified R S →
    ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' → HeldDemandsKept R R' →
    (∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger) →
    OrdinaryRoomFits Cr (R.withRoom R'.ordinary) R' →
    BackgroundRoomFits Cr (R.withRoom R'.ordinary) R' →
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧
      OrdinaryRoomFits Cr (R.withRoom R'.ordinary) R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V U.rateConstant R'',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ U.certified R'' S' ∧ S'.GrowthAt R' U.growthBound ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain) ∧
        (∀ i, (S'.family.test i).geometry.sidePower = (S.family.test i).geometry.sidePower)

/-- The side weight and cosine margins chosen for a continued chart family.
Retained joins keep their margins. Source: 02-flags.tex:581–633;
03-separation.tex:91–112,1065–1116. -/
structure FamilyRebaseMargins
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan : ∀ Q : PacketRequest m n k b, PlannedPacketRequest C Q}
    {V : PacketAvailability C plan} {rate : ℝ} {R W : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rate R) (S' : SelectedHistoryFamily V rate W) : Prop where
  sideWeight : S'.controls.sideWeight =
    max (max W.minimumSideWeight S.controls.sideWeight) (dominanceWeight F)
  epsilon : ∀ j, S'.controls.epsilon j =
    if j ∈ R.retainedJoins then S.controls.epsilon j
    else min (W.maximumJoinEpsilon j) (S.controls.epsilon j)

private def certifiedPlannedFamilyRebase
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (D : PacketData C)
    (finish : ∀ {R W : PacketRequest m n k b},
      SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R →
      SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant W →
      Prop → Prop) : Prop :=
  ∀ (R : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R),
    D.uniform_forward_anchors.certified R S →
    ∀ (Q : PacketRequest m n k b), LaterRequestExtension R Q → HeldDemandsKept R Q →
    (∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ Q.ordinary.larger) →
    OrdinaryRoomFits C (R.withRoom Q.ordinary) Q →
    BackgroundRoomFits C (R.withRoom Q.ordinary) Q →
    let W := (D.plan Q).working
    LaterRequestExtension R W ∧ OrdinaryRoomFits C (R.withRoom Q.ordinary) W ∧
      W.retainedJoins = Q.retainedJoins ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ W.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant W,
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified W S' ∧
        S'.GrowthAt Q D.uniform_forward_anchors.growthBound ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain) ∧
        (∀ i, (S'.family.test i).geometry.sidePower = (S.family.test i).geometry.sidePower) ∧
        S'.family.Covers (D.plan Q).comparisons ∧ finish S S' (D.familyRooms Q ℕ S'.family)

/-- A certified rebase at the plan's working request supplies the same
successor's coverage and room hypotheses for a planned response.
Source: 03-separation.tex:91–112,413–433; 04-calculus.tex:46–77. -/
def CertifiedPlannedFamilyRebase
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (D : PacketData C) : Prop :=
  certifiedPlannedFamilyRebase D (fun _ _ rooms => rooms)

/-- The continued chart family carries the quantitative margins at the
same working request that supplies the planned response.
Source: 02-flags.tex:581–633; 03-separation.tex:91–112,1065–1116. -/
def CertifiedPlannedFamilyRebaseWithMargins
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (D : PacketData C) : Prop :=
  certifiedPlannedFamilyRebase D (fun S S' rooms => rooms ∧ FamilyRebaseMargins S S')

theorem CertifiedPlannedFamilyRebaseWithMargins.toPlannedRebase
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C}
    (h : CertifiedPlannedFamilyRebaseWithMargins D) : CertifiedPlannedFamilyRebase D := by
  intro R S cert Q later held values fit background
  obtain ⟨later', fit', joins, minShift, nonneg, backstep, families⟩ :=
    h R S cert Q later held values fit background
  refine ⟨later', fit', joins, minShift, nonneg, backstep, fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hcert, hgrowth, hdomains, hpowers,
    covers, rooms, _⟩ := families shift hs
  exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hcert, hgrowth, hdomains, hpowers,
    covers, rooms⟩

theorem CertifiedPlannedFamilyRebase.sidePower
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} (h : CertifiedPlannedFamilyRebase D) :
    CertifiedFamilyRebaseSidePower D.uniform_forward_anchors := by
  intro R S cert Q later held values fit background
  obtain ⟨later', fit', joins, minShift, nonneg, backstep, families⟩ :=
    h R S cert Q later held values fit background
  refine ⟨(D.plan Q).working, (D.plan Q).refines, later', fit', joins,
    (D.plan Q).collar_window, minShift, nonneg, backstep, fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hcert, hgrowth, hdomains, hpowers, _, _⟩ :=
    families shift hs
  exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hcert, hgrowth, hdomains, hpowers⟩

theorem CertifiedFamilyRebaseSidePower.domains
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Cr R}
    {V : PacketAvailability Cr plan} {U : UniformForwardAnchorProduction Cr plan V}
    (h : CertifiedFamilyRebaseSidePower U) : CertifiedFamilyRebaseDomains U := by
  intro R S cert R' later held values fit background
  obtain ⟨R'', href, hext, hfit, hjoins, hwindow, σ, hσ, hback, families⟩ :=
    h R S cert R' later held values fit background
  refine ⟨R'', href, hext, hfit, hjoins, hwindow, σ, hσ, hback, fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hcert, hgrowth, hdomains, _⟩ :=
    families shift hs
  exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hcert, hgrowth, hdomains⟩

end Hilbert16.OneRateLayers.PathSupply
