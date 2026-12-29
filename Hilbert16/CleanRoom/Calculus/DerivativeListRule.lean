import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.CleanRoom.Calculus.RetainedSymbolMarks
/-! # The law of a list with the derivative of a member

The independent derivative of a member in one slot (`derivativeAtom`) is the core of a construction chosen with its
capture. Its tail is the derivative of the root tail of the member with the retained owning symbols of the slot, read at
the fringe requests, with the chosen item lists (`KeptTail`, the field `kept` of the capture). So the derivative is the core
of the explicit construction `derivativeKept`, whose preparation and evaluation are definitions (`keptAtom`,
`KeptTail.atom`). It is computed from the member alone by the loose evaluation map of that construction, with the cutoffs of
the member and with the closure of its demands: a scalar with one operand (`OperandMap`), and the law of a list passes to
the list with the derivative appended (`FiniteListLaw.operand`). Its preparation reads only the items of a request, agrees
before the ceiling and keeps the orders, since the retained symbols do; its coherence and its real room come from the
construction.

The facts which are not proved here are named leaves: of the operand map (`DerivativeRule.Leaves`), that the chosen dependent
owning tails read the items of a list whatever the room (then the preparation keeps the items of a list, the named ordinary
domains among them, `retainedKeptPrepare_listItems`); of the list law (`DerivativeRule.ListLeaves`), that the
terminal raws of the retained symbols keep the marks and that their raws have the germs of the member at the frame (the marks
and the germs of the derivative follow, `DerivativeRule.keptAtom_marksFree`, `DerivativeRule.keptAtom_sameGerms`). Its tree is pruned at its zero prefixes when that of the member is
(`DerivativeRule.keptPruned`).
Source: `03-separation.tex:91–112,132–205,1107–1115`; `04-calculus.tex:34–77,95–158,356–402,407–452`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.OwningSymbols Hilbert16.OrdinaryPacketPackages
open Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive

namespace DerivativeRule

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The construction of the derivative of a member in one slot. -/
abbrev construction (P : FrameAtom C) (law : Hilbert16.LocalElimination.ComplexDatumLaw P.core)
    (slot : ComplexDerivativeSlot (n + k)) :=
  Calculation.derivativeConstruction P.core law slot

/-- The guarded parts of requests with the same items of a list and the same words have the same shape. -/
theorem guardedPart_sameShape {R R' : PacketRequest m n k b} (same : R.SameListItems R')
    (words : R'.derivatives = R.derivatives) :
    (IndependentDerivatives.guardedPart R).SameGrowthShape (IndependentDerivatives.guardedPart R') := by
  refine ⟨congrArg (· ∪ _) same.labels.symm, ?_, same.transitions.symm, words.symm⟩
  change R.domainUses.filter _ = R'.domainUses.filter _
  rw [same.domainUses]

/-- The preparation by a root tail reads, of a request and its words, only the items of a list, except the named ordinary
domains of the demand: the demand of a tail reads only the shape of its request, and keeps its joins and normalizations.
Source: `03-separation.tex:91–112`; `04-calculus.tex:95–127`. -/
theorem rootPrepare_listShape {Q : PacketCore Tag F n b} {D : PacketData Q} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore Q D ⟨0, hm⟩ 0 g) {R R' : PacketRequest m n k b}
    (same : R.SameListItems R') (words : R'.derivatives = R.derivatives) :
    (rootPrepare hm T R').labels = (rootPrepare hm T R).labels ∧
      (rootPrepare hm T R').retainedJoins = (rootPrepare hm T R).retainedJoins ∧
      (rootPrepare hm T R').domainUses = (rootPrepare hm T R).domainUses ∧
      (rootPrepare hm T R').transitions = (rootPrepare hm T R).transitions ∧
      (rootPrepare hm T R').normalizations = (rootPrepare hm T R).normalizations ∧
      (rootPrepare hm T R').derivatives = (rootPrepare hm T R).derivatives := by
  obtain ⟨labels, uses, transitions, derivatives⟩ :=
    T.demand_sameShape _ _ (rootTailRequest hm _) (rootTailRequest hm _) (guardedPart_sameShape same words)
  have loose := T.demand_loose (IndependentDerivatives.guardedPart R) (rootTailRequest hm _)
  have loose' := T.demand_loose (IndependentDerivatives.guardedPart R') (rootTailRequest hm _)
  have joins : (T.demand (IndependentDerivatives.guardedPart R') (rootTailRequest hm _)).retainedJoins =
      (T.demand (IndependentDerivatives.guardedPart R) (rootTailRequest hm _)).retainedJoins :=
    loose'.retainedJoins.trans (same.retainedJoins.trans loose.retainedJoins.symm)
  have normalizations : (T.demand (IndependentDerivatives.guardedPart R') (rootTailRequest hm _)).normalizations =
      (T.demand (IndependentDerivatives.guardedPart R) (rootTailRequest hm _)).normalizations :=
    loose'.normalizations.trans (same.normalizations.trans loose.normalizations.symm)
  exact ⟨congrArg₂ (· ∪ ·) same.labels labels.symm, congrArg₂ (· ∪ ·) same.retainedJoins joins,
    congrArg₂ (· ++ ·) same.domainUses uses.symm, congrArg₂ (· ++ ·) same.transitions transitions.symm,
    congrArg₂ (· ∪ ·) same.normalizations normalizations, congrArg₂ (· ∪ ·) words derivatives.symm⟩

/-- The tail of the chosen derivative: the derivative of the root tail of the member with the retained owning symbols of
the slot, read at the fringe requests, with the chosen item lists of its fringe demand (the field `kept` of the capture of
the construction). Source: `04-calculus.tex:95–127,245–313,356–402`. -/
def KeptTail (P : FrameAtom C) (law : Hilbert16.LocalElimination.ComplexDatumLaw P.core)
    (slot : ComplexDerivativeSlot (n + k)) : Prop :=
  ∃ (hm : 0 < m)
    (hroot : ∀ sign, reachableRawPrefix (packetTailCoreOfBase P.core law.choose hm).atlas.tree sign
      (Nat.le_of_lt (⟨0, hm⟩ : Fin m).isLt) (0 : Space 0))
    (control : DerivativeProductControl (packetTailCoreOfBase P.core law.choose hm) slot
      (fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => Calculation.symbols P.core law q slot)),
    (construction P law slot).core = derivativeTailCore P.core law.choose hm slot
      (derivativeTailCoreOf (packetTailCoreOfBase P.core law.choose hm) slot
        (fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => Calculation.symbols P.core law q slot) hroot control)
      (fringeTailCoreOf hm (derivativeTailCoreOf (packetTailCoreOfBase P.core law.choose hm) slot
        (fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => Calculation.symbols P.core law q slot) hroot control)).demand_itemFits.choose ∧
    (construction P law slot).evaluationMap.prepare = rootPrepare hm (fringeTailCoreOf hm
      (derivativeTailCoreOf (packetTailCoreOfBase P.core law.choose hm) slot
        (fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => Calculation.symbols P.core law q slot) hroot control))

/-- A root tail which keeps the orders keeps them at the fringe requests. -/
theorem fringe_keepsOrders {Q : PacketCore Tag F n b} {D : PacketData Q} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore Q D ⟨0, hm⟩ 0 g} (keeps : T.KeepsOrders) :
    (fringeTailCoreOf hm T).KeepsOrders :=
  fun _ _ => keeps _ _

/-- The preparation by a root tail which keeps the orders keeps the orders of the request. -/
theorem rootPrepare_orders {Q : PacketCore Tag F n b} {D : PacketData Q} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} {T : PacketTailCore Q D ⟨0, hm⟩ 0 g} (keeps : T.KeepsOrders)
    (R : PacketRequest m n k b) :
    (rootPrepare hm T R).jetOrder = R.jetOrder ∧ (rootPrepare hm T R).taylorOrder = R.taylorOrder := by
  have h := keeps (IndependentDerivatives.guardedPart R) (rootTailRequest hm _)
  exact ⟨(congrArg (max R.jetOrder) h.1).trans (max_self _), (congrArg (max R.taylorOrder) h.2).trans (max_self _)⟩

/-- The derivative of the root tail of a member with the retained symbols of a slot keeps the orders: the root tail asks
only the root, and the retained symbols keep the orders. Source: `04-calculus.tex:101–127,245–313,356–402`. -/
theorem retainedTail_keepsOrders (P : FrameAtom C) (D : PacketData P.core)
    (slot : ComplexDerivativeSlot (n + k)) (hm : 0 < m)
    (hroot : ∀ sign, reachableRawPrefix (packetTailCoreOfBase P.core D hm).atlas.tree sign
      (Nat.le_of_lt (⟨0, hm⟩ : Fin m).isLt) (0 : Space 0))
    (control : DerivativeProductControl (packetTailCoreOfBase P.core D hm) slot
      (fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => retainedSymbols P.core D q slot)) :
    (derivativeTailCoreOf (packetTailCoreOfBase P.core D hm) slot
      (fun q (_ : (⟨0, hm⟩ : Fin m) ≤ q) => retainedSymbols P.core D q slot) hroot control).KeepsOrders :=
  (derivativeTailCoreOf_spec _ slot _ hroot control).2 (fun _ _ => ⟨rfl, rfl⟩)
    fun q _ R _ => (retainedOwningTail P.core D q slot).keeps R _

/-- Atoms on one frame with the same core are equal. -/
theorem frameAtom_ext {Z Z' : FrameAtom C} (h : Z.core = Z'.core) : Z = Z' := by
  cases Z
  cases Z'
  cases h
  rfl

/-- With its tail kept, the chosen derivative of a member is the explicit one.
Source: `04-calculus.tex:95–127,245–313,356–402`. -/
theorem KeptTail.atom {P : FrameAtom C} {law : Hilbert16.LocalElimination.ComplexDatumLaw P.core}
    {slot : ComplexDerivativeSlot (n + k)} (kept : KeptTail P law slot) :
    derivativeAtom P law slot = keptAtom P law slot := by
  obtain ⟨hm, hroot, control, core, -⟩ := kept
  exact frameAtom_ext core

/-- The preparation of the explicit derivative reads only the items of a request and agrees before the ceiling for
requests which agree before the ceiling: the retained symbols do. Source: `03-separation.tex:91–112,1107–1116`;
`04-calculus.tex:34–77,95–127,356–402`. -/
theorem retainedPrepare_items (P : FrameAtom C) (D : PacketData P.core)
    (slot : ComplexDerivativeSlot (n + k)) :
    (∀ R R' : PacketRequest m n k b, R.SameItems R' →
      ((retainedKept (bands_positive P) P.core D slot).evaluationMap.prepare R).SameItems
        ((retainedKept (bands_positive P) P.core D slot).evaluationMap.prepare R')) ∧
    (∀ R R' : PacketRequest m n k b, R.SameBeforeCeiling R' →
      ((retainedKept (bands_positive P) P.core D slot).evaluationMap.prepare R).SameBeforeCeiling
        ((retainedKept (bands_positive P) P.core D slot).evaluationMap.prepare R')) :=
  exists_derivativeConstruction_items P.core D (bands_positive P) (retainedSymbols P.core D) slot
    (retainedSymbolSources P.core D slot) (retainedSymbols_derivativeTailHeld P.core D slot)
    (fun q => retainedSymbols_itemsRead P.core D q slot)
    (fun q => retainedSymbols_ceilingRead P.core D q slot)

/-- The preparation of the explicit derivative keeps the orders of the request. -/
theorem retainedPrepare_orders (P : FrameAtom C) (D : PacketData P.core)
    (slot : ComplexDerivativeSlot (n + k)) (R : PacketRequest m n k b) :
    ((retainedKept (bands_positive P) P.core D slot).evaluationMap.prepare R).jetOrder ≤ R.jetOrder ∧
      ((retainedKept (bands_positive P) P.core D slot).evaluationMap.prepare R).taylorOrder ≤ R.taylorOrder := by
  obtain ⟨jet, taylor⟩ := rootPrepare_orders (bands_positive P) (fringe_keepsOrders (bands_positive P)
    (retainedTail_keepsOrders P D slot (bands_positive P) (keptRoot P.core D (bands_positive P))
      (keptControl P.core D (bands_positive P) (retainedSymbols P.core D) slot
        (retainedSymbolSources P.core D slot)))) R
  exact ⟨jet.le, taylor.le⟩

/-- The explicit derivative of a member is computed from the member by the loose evaluation map of its construction, with
the cutoffs of the member and the closure of its demands. Source: `04-calculus.tex:95–127,288–354,356–402,407–452`. -/
def retainedOperandMap {P : FrameAtom C} {D : PacketData P.core}
    {slot : ComplexDerivativeSlot (n + k)} (dependent : DependentListItemsRead P.core D) : OperandMap P (retainedStepAtom P D slot) where
  toDemandClosure := derivativeClosure (retainedKept (bands_positive P) P.core D slot)
  map := (retainedKept (bands_positive P) P.core D slot).evaluationMap
  prepare_items h := (retainedPrepare_items P D slot).1 _ _ h
  prepare_listItems h words := by
    obtain ⟨-, -, -, -, -, derivatives⟩ :=
      rootPrepare_listShape (bands_positive P) (derivativeFringeTail P.core D (bands_positive P)
        (retainedSymbols P.core D) slot (retainedSymbolSources P.core D slot)) h words
    exact ⟨retainedKeptPrepare_listItems P.core D (bands_positive P) slot (retainedSymbolSources P.core D slot)
      dependent h, derivatives⟩
  prepare_before h := (retainedPrepare_items P D slot).2 _ _ h
  prepare_orders := retainedPrepare_orders P D slot
  cutoffs := Equiv.cast (retainedKept (bands_positive P) P.core D slot).cutoffType
  cutoff_same c := (retainedKept (bands_positive P) P.core D slot).cutoff_eq c
  ordinary := subset_rfl
  estimates R O paid A E growth B grows side := by
    obtain ⟨evaluation, estimates, reads⟩ := retainedKeptEstimates (slot := slot) R O paid A E growth B grows side
    exact ⟨evaluation, estimates, reads⟩

/-- The children of the tree of the explicit derivative: those of the member and those of its products with the symbols. -/
theorem keptChildren (P : FrameAtom C) (law : Hilbert16.LocalElimination.ComplexDatumLaw P.core)
    (slot : ComplexDerivativeSlot (n + k)) :
    (keptAtom P law slot).core.tree.children =
      derivChildren P.core.toPacketAtlas (symAtlas P.core.toPacketAtlas
        (keptSymbols P.core (bands_positive P) (Calculation.symbols P.core law) slot)) ⟨0, bands_positive P⟩ :=
  (derivAtlas_spec (packetTailCoreOfBase P.core law.choose (bands_positive P)) slot
    (keptSymbols P.core (bands_positive P) (Calculation.symbols P.core law) slot)).1

/-- The tree of the explicit derivative is pruned at its zero prefixes when that of the member is. A child at a zero
prefix is a child of the member there, whose zero prefix is then reachable in the member and so in the derivative, or a
child of a product of the member with a symbol, and a product is always pruned.
Source: `04-calculus.tex:356–402,494–499,571–573`. -/
theorem keptPruned {P : FrameAtom C} {law : Hilbert16.LocalElimination.ComplexDatumLaw P.core}
    {slot : ComplexDerivativeSlot (n + k)} (pruned : ZeroPrefixPruned P.core) :
    ZeroPrefixPruned (keptAtom P law slot).core := by
  have member : ∀ sign (j : Fin m) (α : Space j.val),
      P.core.tree.children sign j α ⊆ (keptAtom P law slot).core.tree.children sign j α := fun sign j α x hx => by
    rw [keptChildren P law slot]
    exact Set.mem_union_left _ hx
  have product : ∀ q ∈ bandsFrom (⟨0, bands_positive P⟩ : Fin m), ∀ sign (j : Fin m) (α : Space j.val),
      (rawProductTree P.core.tree ((symAtlas P.core.toPacketAtlas
        (keptSymbols P.core (bands_positive P) (Calculation.symbols P.core law) slot)) q).tree).children sign j α ⊆
        (keptAtom P law slot).core.tree.children sign j α := fun q hq sign j α x hx => by
    rw [keptChildren P law slot]
    exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨q, hq, hx⟩)
  intro sign j a ha
  rw [keptChildren P law slot] at ha
  simp only [derivChildren, Set.mem_union, Set.mem_iUnion] at ha
  rcases ha with ha | ⟨q, hq, ha⟩
  · exact fun i => member sign _ _ (pruned sign j a ha i)
  · exact fun i => product q hq sign _ _ (rawProductTree_zero_reachable _ _ sign j ha i)

end DerivativeRule

end Hilbert16.CleanRoom.JointGrowth
