import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJetsParts
import Hilbert16.CleanRoom.Calculus.PositiveNegativeSubseq
import Hilbert16.CleanRoom.Calculus.PositiveNegativeWordBounds
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedCleanupAngle
import Hilbert16.CleanRoom.Calculus.PreparedNegativeRate
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.Retest.FormalArray
/-! # A common rate for the negative-prefix values -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- One negative-prefix value rate and one angle serve the original
labels and transition budgets through all finite derivative requests.
The finite demands, ordinary room, order, side floor and starting
distance may depend on the requested words.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:34–40,417–429,494–537`. -/
def UniformNegativePrefixValues (hm : 0 < m) (D : PacketData C)
    (S : RoomComplexPathSupply C D) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ (positive : C.tree.array.IsPositive), ZeroPrefixPruned C →
    ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
      ∃ (rate readAngle : ℝ), 0 < rate ∧ 0 < readAngle ∧
        ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))),
          ∃ (E : List (PacketRequest m n k b)) (J : ℕ) (U : Set (ComplexSpace n)) (lead side : ℝ),
            IsOpen U ∧ complexify b ∈ U ∧ 0 ≤ lead ∧
            ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
              J ≤ words.jetOrder → J ≤ words.taylorOrder →
              ∀ c : CoreConfiguration D S U words,
                side ≤ (D.plan c.Q).working.minimumSideWeight → c.AnglesBelow readAngle →
                c.Demands E → c.Asked → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A →
                c.NegativeValuesAtOn (retainedChain hm C D positive) rate (c.PastLead lead)

/-- The uniform value estimate gives one cleanup angle at the fixed
transition budgets, before the words. The additional room only fits the
owning symbol demands. Source: `04-calculus.tex:458–481,494–537`. -/
theorem UniformNegativePrefixValues.normalized
    {hm : 0 < m} {D : PacketData C} {S : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (values : UniformNegativePrefixValues hm D S mark)
    (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (request : PacketRequest m n k b) (germ : OrdinaryRequirementsAtGerm request) :
    ∃ angle, 0 < angle ∧
      ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))),
        ∃ (E : List (PacketRequest m n k b)) (J : ℕ) (U U₁ : Set (ComplexSpace n)) (lead side : ℝ),
          IsOpen U ∧ complexify b ∈ U ∧ IsOpen U₁ ∧ complexify b ∈ U₁ ∧ 0 ≤ lead ∧
          ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
            J ≤ words.jetOrder → J ≤ words.taylorOrder →
            ∀ {T : Set (ComplexSpace n)} (c : CoreConfiguration D S U words),
              (D.plan c.Q).working.ordinary.larger ⊆ U₁ →
              side ≤ (D.plan c.Q).working.minimumSideWeight → c.AnglesBelow angle →
              c.Demands E → c.Asked → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A →
              (∀ sign (j : Fin m) (π : Space j.val) (a : ℝ), π = 0 →
                a ∈ C.tree.children sign j π → a < 0 →
                ∀ terminal : (PacketLabel.child j π a).1 = Fin.last m,
                  T ⊆ (C.coefficient sign ((PacketLabel.child j π a).terminalExponent terminal)).domain) →
              (D.plan c.Q).working.ordinary.larger ⊆ T →
              ∃ q₀ : ℕ, ∀ p : c.Point, c.PastLead lead p →
                ForwardTarget c.A (rateGapLevelThreshold m (q₀ : ℝ)) p.i p.z → c.Bound 1 p := by
  obtain ⟨rate, readAngle, rate0, angle0, wordValues⟩ := values positive pruned request germ
  obtain ⟨angle, anglePositive, below, normalize⟩ :=
    Series.exists_preparedCleanupAngle (D := D) (S := S) hm request positive pruned rate0 angle0
  refine ⟨angle, anglePositive, fun asked => ?_⟩
  let d := asked.sum List.length
  obtain ⟨E, J, U, lead, side, Uopen, Ugerm, lead0, payValues⟩ := wordValues asked
  obtain ⟨E₁, J₁, U₁, side₁, U₁open, U₁germ, reply⟩ := normalize d
  refine ⟨E ++ E₁, max J J₁, U, U₁, lead, max side side₁, Uopen, Ugerm, U₁open, U₁germ, lead0, ?_⟩
  intro words same asks jet taylor T c fit sidePaid anglePaid demands askedPaid marks within terminal inside
  have length : OwningSymbols.wordBound c.request' ≤ d := by
    unfold OwningSymbols.wordBound
    rw [c.before.derivatives]
    exact Finset.sup_le fun word hw =>
      Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) (asks hw)
  have workJet : J₁ ≤ (D.plan c.Q).working.jetOrder := by
    have h := c.working.2.2.2.2.2.2.2.2.1
    rw [c.before.jetOrder] at h
    exact ((le_max_right _ _).trans jet).trans h
  have workTaylor : J₁ ≤ (D.plan c.Q).working.taylorOrder := by
    have h := c.working.2.2.2.2.2.2.2.2.2.1
    rw [c.before.taylorOrder] at h
    exact ((le_max_right _ _).trans taylor).trans h
  have vals := payValues words same asks ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor)
    c ((le_max_left _ _).trans sidePaid) (anglePaid.mono below)
    (fun e he => demands e (List.mem_append_left _ he)) askedPaid marks within
  exact reply words same c length workJet workTaylor fit ((le_max_right _ _).trans sidePaid) askedPaid
    (fun e he => demands e (List.mem_append_right _ he)) c.rateGap terminal inside anglePaid vals

#print axioms UniformNegativePrefixValues.normalized

end Hilbert16.CleanRoom
