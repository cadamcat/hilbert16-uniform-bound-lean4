import Hilbert16.CleanRoom.Calculus.RetainedSymbolWordBounds
import Hilbert16.CleanRoom.Calculus.SymbolChildren
/-! # Derivative packets for every word

Each slot differentiates the packet reached so far by the kept derivative with the retained owning symbols of that packet, and
the derivative keeps full packet data. So every word has a derivative packet with data; the packets stay positive and keep the
primitive lifts of the packet. The root function of the packet of a word is the word jet of the root function of the packet. At a
deeper zero prefix the function of the derivative is the slot derivative of the function of the packet as long as no negative
child at a zero prefix meets a child of a symbol; when this holds at every packet reached, the zero-prefix functions of the packet
of a word are the word jets of those of the packet.
Source: `04-calculus.tex:356–402,494–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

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

/-- The packets of the words with their data. -/
def retainedWordPacket (C : PacketCore Tag F n b) (D : PacketData C) :
    List (ComplexDerivativeSlot (n + k)) → (Q : PacketCore Tag F n b) × PacketData Q
  | [] => ⟨C, D⟩
  | slot :: word =>
    ⟨(retainedKept hm (retainedWordPacket C D word).1 (retainedWordPacket C D word).2 slot).core,
      retainedKeptData hm (retainedWordPacket C D word).1 (retainedWordPacket C D word).2 slot⟩

variable (C : PacketCore Tag F n b) (D : PacketData C)

theorem retainedWordPacket_positive (positive : C.tree.array.IsPositive) (word : List (ComplexDerivativeSlot (n + k))) :
    (retainedWordPacket hm C D word).1.tree.array.IsPositive := by
  induction word with
  | nil => exact positive
  | cons slot word ih => exact (retainedKept hm _ _ slot).positive ih

end Hilbert16.CleanRoom.JointGrowth
