import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
/-! # The angular estimates which a request asks, from the replies of a datum

The replies of a datum and its continuation (`PositiveAngularReplies`) read carried families whose seeds have as lifts
the marks of the free logarithms of their members, and so do the estimates which a request asks
(`TargetAngularEstimatesAsked`, `TargetAngularRoomsAsked`). They follow from the replies when the datum prepares,
for every later request below a ceiling and for the cuts, angles, gap budget and part of the side weight which the replies
choose with it, a ready input whose working request has the inputs which the replies read (`PreparedReplyInputsBelow`;
with one room in the larger boxes, `PreparedReplyInputs`).
Source: `03-separation.tex:91–147,263–265`; `04-calculus.tex:34–77,80–90,128–134,197–205,223–231,494–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The inputs of the replies at one ready input: the demand refines the later request apart from the angles, the
working request of the ready input refines the later request with orders at most the bound, fits the cuts, has its
larger box in the room and the side weight at least the lower bound, the other angles at most the given angle and at
least a quarter of each retained angle, asks the finite demands of each member of `E`, and asks the labels, uses, words and transitions of a request for the kept children and the asked words whose growth is
below the part `η` of the side weight, a gap transition at every band below the gap budget or of the later
request, the coefficients on the closure of its larger box, the zero labels and the fringe uses.
Source: `03-separation.tex:91–147,263–265`; `04-calculus.tex:34–77,128–134,197–205,223–231,494–605`. -/
def ReplyInputsAt {C : PacketCore Tag F n b} (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (request' : PacketRequest m n k b) (cut : CleanupTruncations C request')
    (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n)) (bound : ℕ) (lower angle gapBudget η : ℝ) (demand Q : PacketRequest m n k b) : Prop :=
  let W := (D.plan Q).working
  request'.RefinesExceptAngles demand ∧ continuation.ready demand Q ∧
  request'.Refines W ∧ W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧
  CleanupTermsFit cut W ∧ closure W.ordinary.larger ⊆ room ∧
  lower ≤ W.minimumSideWeight ∧
  (∀ j, j ∉ request'.retainedJoins → W.maximumJoinEpsilon j ≤ angle) ∧
  (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j / 4 ≤ W.maximumJoinEpsilon j) ∧
  (∀ e ∈ E, JointGrowth.DemandsIn e W) ∧
  (∃ L : PacketRequest m n k b, L.labels ⊆ W.labels ∧ (∀ u ∈ L.domainUses, u ∈ W.domainUses) ∧
    L.derivatives ⊆ W.derivatives ∧ (∀ t ∈ L.transitions, t ∈ W.transitions) ∧
    (∀ t ht hzero a, a ∈ (cut t ht hzero).terms → 0 ≤ a →
      (PacketLabel.child t.band t.prefixValues a).1 ≠ Fin.last m →
      ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues a, backgroundNode := none,
        owner := t.band, region := .fringe} : PacketDomainUse m) ∈ L.domainUses) ∧
    (∀ t (ht : t ∈ W.transitions), t ∉ request'.transitions → ∀ a ∈ ((D.plan Q).truncation t ht).terms,
      0 ≤ a → (PacketLabel.child t.band t.prefixValues a).1 ≠ Fin.last m →
      ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues a, backgroundNode := none,
        owner := t.band, region := .fringe} : PacketDomainUse m) ∈ L.domainUses) ∧
    request'.derivatives ⊆ L.derivatives ∧
    2 * (D.uniform_forward_anchors.growthBound L + 1) ≤ η * W.minimumSideWeight) ∧
  (∀ sign (j : Fin m), ∃ t ∈ W.transitions, t.sign = sign ∧ t.band = j ∧
    t.prefixValues = 0 ∧ 0 < t.budget ∧ (t.budget ≤ gapBudget ∨ t ∈ request'.transitions)) ∧
  (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) ∧
  EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) ∧
  (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) ∧
  (∀ sign (j : Fin m) (h : j.val + 1 < m),
    ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
      backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈ W.domainUses)

/-- The datum prepares the inputs of its replies below a ceiling, without one room: `PreparedReplyInputs` without the
smaller room in the larger boxes.
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,128–134,197–205,223–231,417–429,494–605`. -/
def PreparedReplyInputsBelow {C : PacketCore Tag F n b} (D : PacketData C) (continuation : RoomComplexPathSupply C D) :
    Prop :=
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request → GapTransitionsAtBands request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∀ (J : ℕ)
      (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n)),
    IsOpen room → complexify b ∈ room → ∃ J' : ℕ, J ≤ J' ∧
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J' ≤ words.jetOrder → J' ≤ words.taylorOrder → ∃ bound : ℕ, ∀ lower : ℝ,
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        ∀ (cut : CleanupTruncations C request') (angle gapBudget η : ℝ), 0 < angle → 0 < gapBudget → 0 < η →
          (∀ t ht hzero, ∀ a ∈ (cut t ht hzero).terms, a < max 0 t.budget + 1) →
          ∃ demand Q : PacketRequest m n k b,
            ReplyInputsAt D continuation request' cut E room bound lower angle gapBudget η demand Q

end Hilbert16.CleanRoom
