import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.HeldItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.OwningSymbols.FiniteRequestHeld
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolynomialSourceEntries
/-! # Held demands of the polynomial source requests

The finite source request of a polynomial frame passes the whole held guard
on, as soon as the earlier request lists the fixed zeros. The control plan
lists them at every request.

Source: 03-separation.tex:91–112,132–147,191–205;
04-calculus.tex:141–158,245–313.
-/

set_option autoImplicit false

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The paid items of an earlier request read its labels, uses, transitions,
normalizations and joins alone. -/
theorem heldPreparationItems_congrEarlier {L O R : PacketRequest m n k b}
    (labels : O.labels = L.labels) (uses : O.domainUses = L.domainUses)
    (transitions : O.transitions = L.transitions)
    (normalizations : O.normalizations = L.normalizations)
    (joins : O.retainedJoins = L.retainedJoins)
    (paid : HeldPreparationItems L R) : HeldPreparationItems O R := by
  cases L
  cases O
  dsimp only at labels uses transitions normalizations joins
  subst labels uses transitions normalizations joins
  exact ⟨⟨paid.1.labels, paid.1.uses, paid.1.normalizations, paid.1.transitions,
    paid.1.earlierTransitions⟩, paid.2⟩

/-- The items asked by a later request are its labels, uses, transitions and
normalizations. -/
theorem heldPreparationItems_congrLater {L R S : PacketRequest m n k b}
    (labels : S.labels = R.labels) (uses : S.domainUses = R.domainUses)
    (transitions : S.transitions = R.transitions)
    (normalizations : S.normalizations = R.normalizations)
    (paid : HeldPreparationItems L R) : HeldPreparationItems L S := by
  cases R
  cases S
  dsimp only at labels uses transitions normalizations
  subst labels uses transitions normalizations
  exact ⟨⟨paid.1.labels, paid.1.uses, paid.1.normalizations, paid.1.transitions,
    paid.1.earlierTransitions⟩, paid.2⟩

/-- The frame overlay retains exactly the output demands and the actual
context joins. The selected history identifies those joins with the output joins. -/
theorem heldDemandsKept_frameOverlay_working {R O S : PacketRequest m n k b}
    (joins : O.retainedJoins = R.retainedJoins)
    (kept : HeldDemandsKept (R.frameOverlay O) S) : HeldDemandsKept R S := by
  have joined (j : Fin m) (hj : j ∈ R.retainedJoins) : j ∈ (R.frameOverlay O).retainedJoins :=
    joins.symm ▸ hj
  exact ⟨fun nonempty => kept.words (nonempty.imp joined),
    ⟨fun j hj => kept.items.labels j (joined j hj),
      fun j hj => kept.items.uses j (joined j hj),
      fun j hj => kept.items.normalizations j (joined j hj),
      fun j hj => kept.items.transitions j (joined j hj),
      fun j hj => kept.items.earlierTransitions j (joined j hj)⟩,
    fun j hj => kept.entries j (joined j hj)⟩

/-- The joint polynomial request passes the held demands on.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313. -/
theorem frameJointRequest_keepsHeld (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ) :
    PreparationKeepsHeld C (frameJointRequest A p G G₀) := by
  intro R Q zeros kept
  have paid := polyOrdinarySourceRequest_afterClosure_keepsHeld A p zeros kept
  exact ⟨frameJointRequest_heldItems A p G G₀ kept.items,
    buildInitialSourcePlan_entryPrefixes C paid.1 paid.2⟩

/-- Fitting the ordinary room to the context domains keeps the joint law. -/
theorem frameJointRequest_cutKeepsHeld (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ) :
    PreparationKeepsHeld C (fun R => frameContextSourceRequest C (frameJointRequest A p G G₀ R)) :=
  fun zeros kept =>
    have paid := frameJointRequest_keepsHeld A p G G₀ zeros kept
    ⟨frameContextSourceRequest_heldItems C paid.1, paid.2⟩

/-- The whole guard at the joint request of an earlier request with the fixed zeros. -/
theorem frameJointRequest_heldDemandsKept (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    {R Q : PacketRequest m n k b} (zeros : ListsFixedZeros C R) (kept : HeldDemandsKept R Q) :
    HeldDemandsKept (frameJointRequest A p G G₀ R) (frameJointRequest A p G G₀ Q) :=
  PreparationKeepsHeld.demands (frameJointRequest_keepsHeld A p G G₀) (fun _ _ sub => sub)
    (fun _ => rfl) zeros kept

/-- The whole guard at the context cut of the joint request. -/
theorem frameJointRequest_cutHeldDemandsKept (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    {R Q : PacketRequest m n k b} (zeros : ListsFixedZeros C R) (kept : HeldDemandsKept R Q) :
    HeldDemandsKept (frameContextSourceRequest C (frameJointRequest A p G G₀ R))
      (frameContextSourceRequest C (frameJointRequest A p G G₀ Q)) :=
  PreparationKeepsHeld.demands (frameJointRequest_cutKeepsHeld A p G G₀) (fun _ _ sub => sub)
    (fun _ => rfl) zeros kept

/-- Extending a library preparation by its preparation at a source request
keeps the law: the source request lists the zeros of the earlier request, and
both parts of the union are paid at the same joins.
Source: 03-separation.tex:91–112,132–147,191–205; 04-calculus.tex:245–313. -/
theorem preparationKeepsHeld_extension {prepare Q : PacketRequest m n k b → PacketRequest m n k b}
    (law : PreparationKeepsHeld C prepare) (source : PreparationKeepsHeld C Q)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (sourceRefines : ∀ R : PacketRequest m n k b, R.Refines (Q R)) (words : PreparationReadsWords Q)
    (joins : ∀ R : PacketRequest m n k b, (prepare R).retainedJoins = R.retainedJoins)
    (sourceJoins : ∀ R : PacketRequest m n k b, (Q R).retainedJoins = R.retainedJoins) :
    PreparationKeepsHeld C (fun R => OwningSymbols.unionReq (prepare R) (prepare (Q R))) := by
  intro L R zeros kept
  have pad {S T : PacketRequest m n k b} (paid : HeldPreparationItems S T) :
      HeldPreparationItems (withZeros C S) T :=
    paid.monoEarlier (withZeros_refines C S) Finset.Subset.rfl
  exact ((zeros.mono (refines L)).mono (OwningSymbols.unionReq_refines_left _ _)).unpad
    (OwningSymbols.heldPreparationItems_unionReq C
      ((joins L).trans ((joins (Q L)).trans (sourceJoins L)).symm)
      (pad (law zeros kept))
      (pad (PreparationKeepsHeld.comp law source sourceRefines words sourceJoins zeros kept)))

/-- The control plan of a polynomial lists the fixed zeros of its context. -/
theorem framePolyControlPlan_listsFixedZeros (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) :
    ListsFixedZeros C (framePolyControlPlan A p D R).working := by
  have zeros := (listsFixedZeros_withZeros (framePolyCore A p)
    (buildInitialSourcePlan (framePolyCore A p) R).working).mono
      (buildInitialSourcePlan_withZeros_refines (framePolyCore A p) R)
  have planned : ListsFixedZeros (framePolyCore A p) (framePolyControlPlan A p D R).working :=
    ⟨zeros.1, zeros.2⟩
  exact planned.of_core C

/-- Preparing the control plan of a later request again adds no item and no
entering prefix at the joins held by an earlier control plan. -/
theorem framePolyControlPlan_renewedHeld (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) {R Q : PacketRequest m n k b}
    (kept : HeldPreparationItems (framePolyControlPlan A p D R).working Q) :
    HeldPreparationItems (framePolyControlPlan A p D R).working (framePolyControlPlan A p D Q).working := by
  let W := (buildInitialSourcePlan (framePolyCore A p) R).working
  have earlier : HeldPreparationItems W Q :=
    heldPreparationItems_congrEarlier (L := (framePolyControlPlan A p D R).working)
      rfl rfl rfl rfl rfl kept
  have paid : HeldPreparationItems (buildInitialSourcePlan (framePolyCore A p) W).working
      (buildInitialSourcePlan (framePolyCore A p) Q).working :=
    ⟨buildInitialSourcePlan_heldItemsCovered (framePolyCore A p) earlier.1,
      buildInitialSourcePlan_entryPrefixes (framePolyCore A p) earlier.1 earlier.2⟩
  obtain ⟨labels, uses⟩ := buildInitialSourcePlan_items_idempotent (framePolyCore A p) R
  have same : HeldPreparationItems W (buildInitialSourcePlan (framePolyCore A p) Q).working :=
    heldPreparationItems_congrEarlier labels.symm uses.symm rfl rfl rfl paid
  exact heldPreparationItems_congrEarlier (L := W) rfl rfl rfl rfl rfl
    (heldPreparationItems_congrLater
      (R := (buildInitialSourcePlan (framePolyCore A p) Q).working) rfl rfl rfl rfl same)

#print axioms frameJointRequest_keepsHeld
#print axioms frameJointRequest_cutHeldDemandsKept
#print axioms preparationKeepsHeld_extension
#print axioms framePolyControlPlan_listsFixedZeros
#print axioms framePolyControlPlan_renewedHeld

end Hilbert16.FramePolynomial
