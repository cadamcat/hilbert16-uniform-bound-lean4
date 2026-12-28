import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.PreparationDomainPullbacks
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.OrdinaryPacketPackages.Pending.PolynomialSourceBaseDomainPullback
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
/-! # Domain pullbacks for the actual polynomial evaluation map

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem fold_transition (l : List (Fin s)) (R : PacketRequest m n k b)
    (Q : Fin s → PacketRequest m n k b) (t : TransitionRequest m) :
    t ∈ (l.foldr (fun i acc => OwningSymbols.unionReq (Q i) acc) R).transitions ↔
      t ∈ R.transitions ∨ ∃ i ∈ l, t ∈ (Q i).transitions := by
  induction l with
  | nil => simp
  | cons i l ih =>
    change (t ∈ (Q i).transitions ++
      (l.foldr (fun i acc => OwningSymbols.unionReq (Q i) acc) R).transitions) ↔ _
    rw [List.mem_append, ih]
    simp [or_assoc, or_comm, or_left_comm]

private theorem fold_label (l : List (Fin s)) (R : PacketRequest m n k b)
    (Q : Fin s → PacketRequest m n k b) (x : Bool × PacketLabel m) :
    x ∈ (l.foldr (fun i acc => OwningSymbols.unionReq (Q i) acc) R).labels ↔
      x ∈ R.labels ∨ ∃ i ∈ l, x ∈ (Q i).labels := by
  induction l with
  | nil => simp
  | cons i l ih =>
    change (x ∈ (Q i).labels ∪
      (l.foldr (fun i acc => OwningSymbols.unionReq (Q i) acc) R).labels) ↔ _
    rw [Finset.mem_union, ih]
    simp [or_assoc, or_comm, or_left_comm]

private theorem fold_use (l : List (Fin s)) (R : PacketRequest m n k b)
    (Q : Fin s → PacketRequest m n k b) (u : PacketDomainUse m) :
    u ∈ (l.foldr (fun i acc => OwningSymbols.unionReq (Q i) acc) R).domainUses ↔
      u ∈ R.domainUses ∨ ∃ i ∈ l, u ∈ (Q i).domainUses := by
  induction l with
  | nil => simp
  | cons i l ih =>
    change (u ∈ (Q i).domainUses ++
      (l.foldr (fun i acc => OwningSymbols.unionReq (Q i) acc) R).domainUses) ↔ _
    rw [List.mem_append, ih]
    simp [or_assoc, or_comm, or_left_comm]

/-- The actual finite join has the same item membership as the corresponding
literal union fold. Fixed pullback lists therefore precede both requests,
including when the family is empty or has repeated maps.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
theorem PreparationDomainPullbacks.joinPreparedRequests
    (prepare : Fin s → PacketRequest m n k b → PacketRequest m n k b)
    (hprepare : ∀ i, PreparationDomainPullbacks C (prepare i)) :
    PreparationDomainPullbacks C (fun R =>
      Hilbert16.PacketCalculus.joinPreparedRequests R (fun i => prepare i R)) := by
  classical
  have hfold : ∀ l : List (Fin s), PreparationDomainPullbacks C
      (fun R => l.foldr (fun i acc => OwningSymbols.unionReq (prepare i R) acc) R) := by
    intro l
    induction l with
    | nil => exact fun Y => ⟨Y, fun _ _ _ h => h⟩
    | cons i l ih => exact (hprepare i).union ih
  have ht (R : PacketRequest m n k b) (t : TransitionRequest m) :
      t ∈ (Hilbert16.PacketCalculus.joinPreparedRequests R (fun i => prepare i R)).transitions ↔
      t ∈ ((List.finRange s).foldr
        (fun i acc => OwningSymbols.unionReq (prepare i R) acc) R).transitions := by
    simpa only [Hilbert16.PacketCalculus.joinPreparedRequests, List.mem_append,
      List.mem_flatMap] using (fold_transition (List.finRange s) R (fun i => prepare i R) t).symm
  have hx (R : PacketRequest m n k b) (x : Bool × PacketLabel m) :
      x ∈ (Hilbert16.PacketCalculus.joinPreparedRequests R (fun i => prepare i R)).labels ↔
      x ∈ ((List.finRange s).foldr
        (fun i acc => OwningSymbols.unionReq (prepare i R) acc) R).labels := by
    simpa only [Hilbert16.PacketCalculus.joinPreparedRequests, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, List.mem_finRange, true_and] using
      (fold_label (List.finRange s) R (fun i => prepare i R) x).symm
  have hu (R : PacketRequest m n k b) (u : PacketDomainUse m) :
      u ∈ (Hilbert16.PacketCalculus.joinPreparedRequests R (fun i => prepare i R)).domainUses ↔
      u ∈ ((List.finRange s).foldr
        (fun i acc => OwningSymbols.unionReq (prepare i R) acc) R).domainUses := by
    simpa only [Hilbert16.PacketCalculus.joinPreparedRequests, List.mem_append,
      List.mem_flatMap] using (fold_use (List.finRange s) R (fun i => prepare i R) u).symm
  intro Y
  obtain ⟨Z, hZ⟩ := hfold (List.finRange s) Y
  refine ⟨Z, ?_⟩
  intro K L U hU
  apply hZ K L U
  rcases hU with ⟨t, hmem, hnot, hdom⟩ | ⟨x, hmem, hnot, hdom⟩ | ⟨u, hmem, hnot, hdom⟩
  · exact Or.inl ⟨t, (ht L t).mp hmem, fun h => hnot ((ht K t).mpr h), hdom⟩
  · exact Or.inr (Or.inl ⟨x, (hx L x).mp hmem, fun h => hnot ((hx K x).mpr h), hdom⟩)
  · exact Or.inr (Or.inr ⟨u, (hu L u).mp hmem, fun h => hnot ((hu K u).mpr h), hdom⟩)

/-- The polynomial source request and transition closure have fixed pullback
lists on the original context. Ordinary cuts do not change their item keys.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–313. -/
theorem preparationDomainPullbacks_polynomialSourceStep
    (A : PacketTuple C s) (p : PacketPolynomial s) :
    PreparationDomainPullbacks C (fun R =>
      polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) := by
  intro Y
  obtain ⟨Z, _, _, _, hZ⟩ :=
    Hilbert16.OrdinaryPacketPackages.polynomialSourceStep_pullbackBaseDomains_exists A p Y
  exact ⟨Z, hZ⟩

/-- Construct the polynomial packet from its actual input maps. Their fixed
payload-domain pullbacks supply the certificate for that packet's evaluation
map, including its source step and the common finite preparation.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–313. -/
theorem preparationDomainPullbacks_polynomialPacket
    (A : PacketTuple C s) (evalMap : ∀ i, PreparedPacketEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (hmap : ∀ i, PreparationDomainPullbacks C (evalMap i).prepare) :
    PreparationDomainPullbacks C
      (polyOrdinaryPolynomialPacket A (fun i => (evalMap i).toLoose) p D
        (fun i R => (evalMap i).controlsSame R)
        (fun i => (evalMap i).growthControlInvariant)).evaluationMap.prepare := by
  change PreparationDomainPullbacks C (fun R =>
    Hilbert16.PacketCalculus.joinPreparedRequests
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))
      (fun i => (evalMap i).prepare
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))))
  exact (PreparationDomainPullbacks.joinPreparedRequests
    (fun i R => (evalMap i).prepare R) hmap).comp
      (preparationDomainPullbacks_polynomialSourceStep A p)

end Hilbert16.FramePolynomial
