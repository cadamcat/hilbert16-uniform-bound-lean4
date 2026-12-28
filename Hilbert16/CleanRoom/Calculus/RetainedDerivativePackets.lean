import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Cleanup.PositiveZeroPrefixDerivatives
import Hilbert16.Blueprint.FlagCalculus.Cleanup.ZeroPrefixDerivativeIdentity
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.CleanRoom.Calculus.RetainedSymbolWordBounds
import Hilbert16.CleanRoom.Calculus.SymbolChildren
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.Data
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.IndependentDerivatives.EvalSpec
import Hilbert16.IndependentDerivatives.Pending.DerivAvailability
import Hilbert16.IndependentDerivatives.Pending.DerivCoherence
import Hilbert16.IndependentDerivatives.Pending.DerivIndependentTests
import Hilbert16.IndependentDerivatives.Pending.DerivPlannedEstimates
import Hilbert16.IndependentDerivatives.Pending.DerivRegime
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.RestrictedCarrier
import Hilbert16.IndependentDerivatives.RetainedTailHeld
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ZeroPrefixFibers
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Derivative packets for every word

Each slot differentiates the packet reached so far by the kept derivative with the retained owning symbols of that packet, and
the derivative keeps full packet data. So every word has a derivative packet with data; the packets stay positive and keep the
primitive lifts of the packet. The root function of the packet of a word is the word jet of the root function of the packet. At a
deeper zero prefix the function of the derivative is the slot derivative of the function of the packet as long as no negative
child at a zero prefix meets a child of a symbol; when this holds at every packet reached, the zero-prefix functions of the packet
of a word are the word jets of those of the packet.
Source: `04-calculus.tex:356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The zero prefixes of a packet are branches of its tree. -/
def ZeroPrefixBranches (C : PacketCore Tag F n b) : Prop :=
  ∀ sign (q : Fin m), (0 : ℝ) ∈ C.tree.children sign q 0

/-- The children of a packet at its zero prefixes are nonnegative. -/
def ZeroPrefixChildrenNonneg (C : PacketCore Tag F n b) : Prop :=
  ∀ sign (q : Fin m) (a : ℝ), a ∈ C.tree.children sign q 0 → 0 ≤ a

/-- The local identities of the zero-prefix functions compose along words. -/
theorem ZeroPrefixDerivativeIdentity.comp {C Q Q' : PacketCore Tag F n b} {word : List (ComplexDerivativeSlot (n + k))}
    {slot : ComplexDerivativeSlot (n + k)} (h : ZeroPrefixDerivativeIdentity C Q word)
    (h' : ZeroPrefixDerivativeIdentity Q Q' [slot]) : ZeroPrefixDerivativeIdentity C Q' (slot :: word) where
  local_identity := by
    intro sign j r x hx
    obtain ⟨W₁, r₁, oW₁, xW₁, W₁sub, tag₁, W₁sub', eq₁⟩ := h'.local_identity sign j r x hx
    obtain ⟨W₀, r₀, oW₀, xW₀, -, tag₀, W₀sub', eq₀⟩ := h.local_identity sign j r₁ x (W₁sub' xW₁)
    refine ⟨W₁ ∩ W₀, r₀, oW₁.inter oW₀, ⟨xW₁, xW₀⟩, fun y hy => W₁sub hy.1, tag₀.trans tag₁,
      fun y hy => W₀sub' hy.2, ?_⟩
    intro y hy
    rw [eq₁ hy.1]
    have hev : (Q.raw sign ⟨j.castSucc, 0⟩).value r₁ =ᶠ[nhds y]
        complexIndependentJet word ((C.raw sign ⟨j.castSucc, 0⟩).value r₀) :=
      Filter.eventuallyEq_of_mem (oW₀.mem_nhds hy.2) fun z hz => eq₀ hz
    obtain ⟨s, im⟩ := slot
    simp only [complexIndependentJet]
    rw [hev.fderiv_eq]

/-- The empty word keeps the zero-prefix functions. -/
theorem ZeroPrefixDerivativeIdentity.refl (C : PacketCore Tag F n b) : ZeroPrefixDerivativeIdentity C C [] where
  local_identity := fun sign j r x hx =>
    ⟨_, r, (C.raw sign ⟨j.castSucc, 0⟩).domain_open r, hx, subset_rfl, rfl, subset_rfl, fun _ _ => rfl⟩

variable (hm : 0 < m)

/-- The retained symbols of a packet keep their sources at every slot. -/
theorem retainedSymbolSources (C : PacketCore Tag F n b) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k)) :
    SymbolSources C (retainedSymbols C D) slot :=
  fun q => retainedSymbols_sources C D q slot

/-- One step: the kept derivative with the retained symbols of the packet. -/
def retainedKept (C : PacketCore Tag F n b) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k)) :
    DerivativeConstruction C (retainedSymbols C D) slot :=
  derivativeKept C D hm (retainedSymbols C D) slot (retainedSymbolSources C D slot)
    (retainedSymbols_derivativeTailHeld C D slot)

theorem retainedKept_cutoffJets (C : PacketCore Tag F n b) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k)) :
    AmbientCutoffJets (retainedKept hm C D slot).evaluationMap (retainedKept hm C D slot).cutoffType :=
  (retainedKept hm C D slot).cutoffJets_of_lifts fun R O h T E c =>
    ⟨((keptEvaluate_spec C D hm _ slot (retainedSymbolSources C D slot)).1.2.2.2.2 R O h T E c).1,
      (keptEvaluate_spec C D hm _ slot (retainedSymbolSources C D slot)).2.2.2.2 R O h T E c⟩

/-- The retained derivative preparation preserves inclusion of the requested words. -/
theorem retainedKept_readsWords (C : PacketCore Tag F n b) (D : PacketData C)
    (slot : ComplexDerivativeSlot (n + k)) :
    PreparationReadsWords (retainedKept hm C D slot).evaluationMap.prepare :=
  fun {_ _} sub => retainedKeptPrepare_words_mono C D hm slot (retainedSymbolSources C D slot) sub

omit hm in
/-- Full packet data of a derivative core: the histories and anchor families of the packet on the base requests, evaluated along
the derivative's evaluation map (`derivAvailability_def`, `derivUniformForwardAnchors`), and the chart of the packet on the
restricted core. Source: `03-separation.tex:78–112`; `04-calculus.tex:34–77,95–127,223–241,245–313`. -/
def derivativeDataOf (C : PacketCore Tag F n b) (D : PacketData C) (S : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n + k)) (K : DerivativeConstruction C S slot)
    (hcover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines K.evaluationMap.evaluateOn)
    (cutoffs : AmbientCutoffJets K.evaluationMap K.cutoffType)
    (reads : PreparationReadsWords K.evaluationMap.prepare) : PacketData K.core where
  regime := Classical.choice (derivRegime D K)
  plan := derivPlan D K
  coherenceOrder := Classical.choose (derivCoherence D K)
  coherence := Classical.choice (Classical.choose_spec (derivCoherence D K))
  availability := derivAvailability_def D K reads
  uniform_forward_anchors := derivUniformForwardAnchors D K reads
  ordinary_room := derivPlan_ordinaryRoom D K
  independent_tests := derivIndependentTests D K
  familyRooms := derivFamilyRooms D K
  carrier := D.carrier.restrict K.restriction
  familyReserve R := D.familyReserve (derivBaseRequest D K R)
  familyReserve_nonnegative R := D.familyReserve_nonnegative (derivBaseRequest D K R)
  familyRooms_angular := derivFamilyRooms_angular D K
  planned_response := Classical.choose (derivPlannedEstimates D K hcover cutoffs)
  planned_transition := (Classical.choose_spec (derivPlannedEstimates D K hcover cutoffs)).1
  planned_background := (Classical.choose_spec (derivPlannedEstimates D K hcover cutoffs)).2.1
  planned_growth := fun R ι A h hr E L hL => (Classical.choose_spec (derivPlannedEstimates D K hcover cutoffs)).2.2 R ι A h hr E L hL

/-- The full packet data of one step. -/
def retainedKeptData (C : PacketCore Tag F n b) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k)) :
    PacketData (retainedKept hm C D slot).core :=
  derivativeDataOf C D (retainedSymbols C D) slot (retainedKept hm C D slot)
    (retainedKept hm C D slot).evaluationMap.coverage (retainedKept_cutoffJets hm C D slot)
    (retainedKept_readsWords hm C D slot)

/-- The chart of the data of one step is that of the packet on the restricted core. -/
theorem retainedKeptData_carrier (C : PacketCore Tag F n b) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k)) :
    (retainedKeptData hm C D slot).carrier = D.carrier.restrict (retainedKept hm C D slot).restriction :=
  rfl

/-- The data of one step carry every family which the data of the packet carry: the restricted chart has the same real room,
real backgrounds and side powers. Source: `04-calculus.tex:36–57,223–241`. -/
theorem retainedKeptData_carries (C : PacketCore Tag F n b) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k))
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι} (h : D.carrier.Carries A) :
    (retainedKeptData hm C D slot).carrier.Carries A := by
  rw [retainedKeptData_carrier]
  exact h

/-- One step as an independent derivative packet. -/
def retainedKeptPacket (C : PacketCore Tag F n b) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k)) :
    IndependentDerivativePacket C (retainedSymbols C D) slot where
  core := (retainedKept hm C D slot).core
  data := retainedKeptData hm C D slot
  path_supply := (retainedKeptData hm C D slot).pathSupply
  restriction := (retainedKept hm C D slot).restriction
  free_domain := (retainedKept hm C D slot).free_domain
  room := (retainedKept hm C D slot).room
  actual := (retainedKept hm C D slot).actual
  formal := (retainedKept hm C D slot).formal
  positive := (retainedKept hm C D slot).positive
  strict_positive := (retainedKept hm C D slot).strict_positive
  evaluationMap := (retainedKept hm C D slot).evaluationMap

theorem retainedKept_children (C : PacketCore Tag F n b) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k)) :
    (retainedKept hm C D slot).core.tree.children =
      derivChildren C.toPacketAtlas (symAtlas C.toPacketAtlas (keptSymbols C hm (retainedSymbols C D) slot)) ⟨0, hm⟩ :=
  (derivAtlas_spec (packetTailCoreOfBase C D hm) slot (keptSymbols C hm (retainedSymbols C D) slot)).1

theorem retainedKept_symAtlas (C : PacketCore Tag F n b) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k)) :
    symAtlas C.toPacketAtlas (keptSymbols C hm (retainedSymbols C D) slot) =
      fun q => (retainedSymbols C D q slot).atlas := by
  funext q
  unfold symAtlas
  rw [dif_pos (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))]
  rfl

theorem retainedKept_raw (C : PacketCore Tag F n b) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k))
    (sign : Bool) (α : PacketLabel m) :
    (retainedKept hm C D slot).core.raw sign α =
      derivRaw C.toPacketAtlas (fun q => (retainedSymbols C D q slot).atlas) ⟨0, hm⟩ 0 slot sign α := by
  rw [← retainedKept_symAtlas hm C D slot]
  exact (derivAtlas_spec (packetTailCoreOfBase C D hm) slot (keptSymbols C hm (retainedSymbols C D) slot)).2.2.2 sign α

theorem retainedKept_root (C : PacketCore Tag F n b) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k))
    (sign : Bool) :
    (retainedKept hm C D slot).core.raw sign (rootLabel hm) = liftedIndependentJet (C.raw sign (rootLabel hm)) [slot] :=
  (derivativeTail C D hm (retainedSymbols C D) slot (retainedSymbolSources C D slot)).root_eq sign

theorem retainedKept_branches {C : PacketCore Tag F n b} (D : PacketData C) (slot : ComplexDerivativeSlot (n + k))
    (h : ZeroPrefixBranches C) : ZeroPrefixBranches (retainedKept hm C D slot).core := by
  intro sign q
  rw [retainedKept_children hm C D slot]
  exact Set.mem_union_left _ (h sign q)

/-- One step keeps the zero-prefix functions up to the slot derivative when no negative child at a zero prefix meets a child of
a symbol. Source: `04-calculus.tex:356–402,494–537`. -/
theorem retainedKept_zeroPrefix {C : PacketCore Tag F n b} (D : PacketData C) (slot : ComplexDerivativeSlot (n + k))
    (hb : ZeroPrefixBranches C) (hc : ZeroPrefixChildrenNonneg C) :
    ZeroPrefixDerivativeIdentity C (retainedKept hm C D slot).core [slot] :=
  derivative_zero_prefix_identity_of_collisions C (retainedKept hm C D slot).core (retainedSymbols C D) slot ⟨0, hm⟩ 0
    (fun sign j => retainedKept_raw hm C D slot sign _)
    (fun sign j i => hb sign ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt j.isLt)⟩)
    (fun sign q a ha c hc' hac => by
      have h₁ := hc sign q a ha
      have h₂ := retainedSymbols_children_nonneg C D q slot sign hc'
      linarith)

/-- The packets of the words with their data. -/
def retainedWordPacket (C : PacketCore Tag F n b) (D : PacketData C) :
    List (ComplexDerivativeSlot (n + k)) → (Q : PacketCore Tag F n b) × PacketData Q
  | [] => ⟨C, D⟩
  | slot :: word =>
    ⟨(retainedKept hm (retainedWordPacket C D word).1 (retainedWordPacket C D word).2 slot).core,
      retainedKeptData hm (retainedWordPacket C D word).1 (retainedWordPacket C D word).2 slot⟩

variable (C : PacketCore Tag F n b) (D : PacketData C)

/-- The root function of the packet of a word is the word jet of the root function of the packet.
Source: `04-calculus.tex:356–402,494–537`. -/
theorem retainedWordPacket_root (word : List (ComplexDerivativeSlot (n + k))) (sign : Bool) :
    (retainedWordPacket hm C D word).1.raw sign (rootLabel hm) = liftedIndependentJet (C.raw sign (rootLabel hm)) word := by
  induction word with
  | nil => rfl
  | cons slot word ih =>
    change (retainedKept hm (retainedWordPacket hm C D word).1 (retainedWordPacket hm C D word).2 slot).core.raw sign
      (rootLabel hm) = _
    rw [retainedKept_root, ih]
    rfl

theorem retainedWordPacket_branches (hb : ZeroPrefixBranches C) (word : List (ComplexDerivativeSlot (n + k))) :
    ZeroPrefixBranches (retainedWordPacket hm C D word).1 := by
  induction word with
  | nil => exact hb
  | cons slot word ih => exact retainedKept_branches hm _ slot ih

/-- The zero-prefix functions of the packet of a word are the word jets of those of the packet, when the zero prefixes of the
packet are branches and every packet reached has nonnegative children at its zero prefixes.
Source: `04-calculus.tex:356–402,494–537`. -/
theorem retainedWordPacket_zeroPrefix (hb : ZeroPrefixBranches C)
    (hc : ∀ word, ZeroPrefixChildrenNonneg (retainedWordPacket hm C D word).1) (word : List (ComplexDerivativeSlot (n + k))) :
    ZeroPrefixDerivativeIdentity C (retainedWordPacket hm C D word).1 word := by
  induction word with
  | nil => exact ZeroPrefixDerivativeIdentity.refl C
  | cons slot word ih =>
    exact ZeroPrefixDerivativeIdentity.comp ih (retainedKept_zeroPrefix hm _ slot (retainedWordPacket_branches hm C D hb word) (hc word))

/-- The data of the packet of every word carry every family which the data of the packet carry.
Source: `04-calculus.tex:36–57,223–241`. -/
theorem retainedWordPacket_carries (word : List (ComplexDerivativeSlot (n + k))) {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} (h : D.carrier.Carries A) : (retainedWordPacket hm C D word).2.carrier.Carries A := by
  induction word with
  | nil => exact h
  | cons slot word ih =>
    change (retainedKeptData hm (retainedWordPacket hm C D word).1 (retainedWordPacket hm C D word).2 slot).carrier.Carries A
    exact retainedKeptData_carries hm _ _ slot ih

theorem retainedWordPacket_positive (positive : C.tree.array.IsPositive) (word : List (ComplexDerivativeSlot (n + k))) :
    (retainedWordPacket hm C D word).1.tree.array.IsPositive := by
  induction word with
  | nil => exact positive
  | cons slot word ih => exact (retainedKept hm _ _ slot).positive ih

/-- The derivative packets of every word, with full data, positive, with the primitive lifts of the packet, and with the
zero-prefix functions differentiated along the word.
Source: `04-calculus.tex:356–402,494–537`. -/
def retainedZeroPrefixDerivatives (positive : C.tree.array.IsPositive) (primitiveType : C.PrimitiveLift = Tag)
    (primitiveMark : ∀ t, HEq (C.primitiveLift t) t) (hb : ZeroPrefixBranches C)
    (hc : ∀ word, ZeroPrefixChildrenNonneg (retainedWordPacket hm C D word).1) :
    PositiveZeroPrefixDerivatives C where
  packet word := (retainedWordPacket hm C D word).1
  data word := (retainedWordPacket hm C D word).2
  primitive_type := fun word => by
    cases word with
    | nil => rfl
    | cons slot word => exact primitiveType.symm
  primitive_lift := fun word t => by
    cases word with
    | nil => rfl
    | cons slot word => exact (primitiveMark t).symm
  empty := rfl
  step := fun word slot =>
    ⟨retainedSymbols (retainedWordPacket hm C D word).1 (retainedWordPacket hm C D word).2,
      retainedKeptPacket hm (retainedWordPacket hm C D word).1 (retainedWordPacket hm C D word).2 slot, rfl⟩
  positive := retainedWordPacket_positive hm C D positive
  zero_prefix := retainedWordPacket_zeroPrefix hm C D hb hc

#print axioms retainedWordPacket_root
#print axioms retainedWordPacket_carries
#print axioms retainedZeroPrefixDerivatives

end Hilbert16.CleanRoom.JointGrowth
