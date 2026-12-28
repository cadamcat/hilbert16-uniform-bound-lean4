import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.HistoryDatumSwap
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Calculus.RetestStartingExpression
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-!
# Retesting a finite chart recipe with the same terminal determinations

The refined endpoint has selected complex tests at its prescribed real
anchors. They use the packet datum installed on the endpoint's field, with
its real erasure and chronological replay. The primitive replay keeps the
coefficient table of every primitive, hence both signed terminal arrays,
and the inserted bands contribute identity transitions.
Source: `04-calculus.tex:95–122,1107–1149`; `05-elimination.tex:35–58,254–269`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The first real mark is compared on the common real room. The datum
installed on the refined field has the identity transitions at the unused
nodes. Source: `04-calculus.tex:95–122,141–158,1107–1125,1133–1136`. -/
def Retention.PaidPrimitiveDeterminationsAt {E J : Endpoint source} (p : Retention E J)
   (erase : Fin (E.m + 1) → J.Tag → E.Tag) : Prop :=
 (∀ x ∈ J.field.core.realDomain, p.project x ∈ E.field.core.realDomain →
   erase 0 (J.field.core.realLift x) = E.field.core.realLift (p.project x)) ∧
 ∃ (D : PacketData J.field.core) (paths : PacketPathSupply J.field.core D),
   replaceInstalledDatum J.field D paths = J.field ∧
   Refinement.RetestSelection p.node J.anchors D

/-- The exact initial histories identify their primitive expressions, whose common
coefficient tables give the old terminal germs in both signs. The refined datum has
the identity transitions at the unused nodes.
Source: `04-calculus.tex:95–122,1107–1144`. -/
def Retention.DeterminedRetestReceipt {E J : Endpoint source} (p : Retention E J) : Prop :=
  E.history.chain.retainedStartingExpression ∧ J.history.chain.retainedStartingExpression ∧
  ∃ erase, p.pair erase ∧ p.PaidPrimitiveDeterminationsAt erase

/-- The primitive data can be retested on the refined flag at the corrected old anchored
inputs. The old recipe was constructed before the refinement, and each anchor correction
in it is part of that recipe. For every stage of the old recipe that ends with an anchor
correction, read the corrected anchors on the primitive chart. Their lifts to the refined
chart keep the added refined inputs at the matched refined anchor. Along every matching of
the original anchors, a cofinal part of these lifts carries the refined regime, and the
primitive comparison holds about each lift as it does about a refined anchor. Nothing is
asked away from those inputs.
Source: `04-calculus.tex:1107–1117,1121–1123,1132`;
`05-elimination.tex:238–239,249–251,256–258,310–311,385–400`. -/
def Retention.CorrectedInputsRetested {E J : Endpoint source} (p : Retention E.first J) : Prop :=
  ∀ (u v : ℕ → ℕ), StrictMono u → StrictMono v →
    (∀ a, J.index (u a) = E.index (v a) ∧ ∀ i : Fin k,
      J.field.freeInput (J.anchors.point (u a)) (J.oldFree i) =
        E.field.freeInput (E.anchors.point (v a)) (E.oldFree i)) →
    ∀ (C : Endpoint source) (start : E.first.Earlier C) (later : C.Earlier E),
      C.path.getLast?.map Position.instruction = some .adjust →
      ∃ (s : ℕ → ℕ) (y : ℕ → Space (J.n + J.k)), StrictMono s ∧
        (∀ a, p.project (y a) =
          Endpoint.inputAt E.first C start (C.anchors.point (Endpoint.indexAt C E later (v (s a))))) ∧
        (∀ a (i : Fin J.n), i ∉ Set.range p.ordinary →
          y a (Fin.castAdd J.k i) = J.anchors.point (u (s a)) (Fin.castAdd J.k i)) ∧
        (∀ a (i : Fin J.k), i ∉ Set.range p.free →
          y a (Fin.natAdd J.n i) = J.anchors.point (u (s a)) (Fin.natAdd J.n i)) ∧
        RegimeAt J.field.core y ∧
        ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
          ∀ x, dist (J.field.ordinaryInput x) J.b < r →
          dist (J.field.freeInput x) (J.field.freeInput (y a)) < ε →
          x ∈ J.field.core.realDomain ∧ p.project x ∈ E.first.field.core.realDomain ∧
          J.input x = E.first.input (p.project x) ∧
          (∀ i, J.field.scale x (p.node i) = E.first.field.scale (p.project x) i) ∧
          ∀ i, (J.slots (p.slot i)).value x = (E.first.slots i).value (p.project x)

/-- Retest from the chosen primitive history on the matched old anchors when
the primitive data can be retested at the corrected old anchored inputs.
The completed recipe preserves its real scalar germs, exponent-zero limits
and signed arrays at every retained step on the same enlarged flag.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:35–58,254–269`. -/
def RetestFiniteRecipeDetermined (E J : Endpoint source) (primitive : Retention E.first J)
    (sub : ℕ → ℕ) : Prop :=
  Retention.Matched (E := E) primitive sub → primitive.CorrectedInputsRetested (E := E) →
    primitive.PrimitiveRetestReceipt ∧ Reached source fun D => D.first = J ∧
      ∃ (retained : Retention E D) (anchors : ℕ → ℕ),
        retained.sameInsertion primitive ∧ retained.chronological anchors

/-- The identity transitions belong to the datum installed on the refined field. -/
theorem Retention.PaidPrimitiveDeterminationsAt.selected {E J : Endpoint source}
    {p : Retention E J} {erase : Fin (E.m + 1) → J.Tag → E.Tag} (h : p.PaidPrimitiveDeterminationsAt erase) :
    Refinement.RetestSelection p.node J.anchors h.2.choose :=
  h.2.choose_spec.choose_spec.2

/-- Reinstalling the witnessed data and paths gives the same reached field.
Source: `04-calculus.tex:95–122,1107–1125`. -/
theorem Retention.PaidPrimitiveDeterminationsAt.installed {E J : Endpoint source}
    {p : Retention E J} {erase : Fin (E.m + 1) → J.Tag → E.Tag}
    (h : p.PaidPrimitiveDeterminationsAt erase) :
    ∃ paths : PacketPathSupply J.field.core h.2.choose,
      replaceInstalledDatum J.field h.2.choose paths = J.field :=
  ⟨h.2.choose_spec.choose, h.2.choose_spec.choose_spec.1⟩

/-- The determined receipt contains the earlier receipt. -/
theorem Retention.DeterminedRetestReceipt.receipt {E J : Endpoint source} {p : Retention E J}
    (h : p.DeterminedRetestReceipt) : p.PrimitiveRetestReceipt := by
  obtain ⟨start, start', erase, pair, paid⟩ := h
  exact ⟨start, start', erase, pair, paid.1⟩

/-- With retestable corrected inputs, the replay has the original chronology. -/
theorem RetestFiniteRecipeDetermined.recipe {E J : Endpoint source}
    {primitive : Retention E.first J} {sub : ℕ → ℕ}
    (h : RetestFiniteRecipeDetermined E J primitive sub)
    (retested : primitive.CorrectedInputsRetested (E := E)) : RetestFiniteRecipe E J primitive sub :=
  fun matched => h matched retested

/-- The same real and formal replay is available on the corrected inputs. -/
theorem RetestFiniteRecipe.determined {E J : Endpoint source}
    {primitive : Retention E.first J} {sub : ℕ → ℕ}
    (h : RetestFiniteRecipe E J primitive sub) : RetestFiniteRecipeDetermined E J primitive sub :=
  fun matched _ => h matched

#print axioms Retention.PaidPrimitiveDeterminationsAt
#print axioms Retention.DeterminedRetestReceipt
#print axioms Retention.CorrectedInputsRetested
#print axioms RetestFiniteRecipeDetermined
#print axioms Retention.PaidPrimitiveDeterminationsAt.selected
#print axioms Retention.PaidPrimitiveDeterminationsAt.installed
#print axioms Retention.DeterminedRetestReceipt.receipt
#print axioms RetestFiniteRecipeDetermined.recipe
#print axioms RetestFiniteRecipe.determined

end Hilbert16.CleanRoom
