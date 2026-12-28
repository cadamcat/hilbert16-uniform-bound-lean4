import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredChart
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredValues
import Hilbert16.CleanRoom.Transport
import Hilbert16.LocalElimination.TestLaws
/-! # Exact monomial expansion on the chronological input chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Factors

variable {T S : Type} {m n k d m₀ n₀ k₀ : ℕ} {F : FlagSignature m k} {b : Space n}
  {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀} {P : RealPacketField S F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d+1) → RealPacketField T F n b} {B : PacketRegimeWitness (Y 0).core}

theorem Position.named_append {N : ℕ} {E : Endpoint source}
    (ps : List (Position source (E.n + E.k))) (i : Instruction)
    (f : Space N → Space (E.n + E.k)) (s : ℕ → ℕ) :
    named m ((Position.append E ps i f s).map Position.instruction) =
      remember (named m (ps.map Position.instruction)) i := by
  simp only [Position.append,List.map_append,List.map_map,List.map_cons,List.map_nil,
    Factors.named_append,List.foldl_cons,List.foldl_nil,Function.comp_def]

theorem Move.remember {l : ℕ} {c : Space l} (t : Move b c) (known : ℕ → Option (Space m)) :
    Factors.remember known t.instruction = known := by
  cases t <;> rfl

/-- A stored monomial is always a monomial of the current
backgrounds. All moves and implicit substitutions preserve the
identity at every independent input in their own rooms.
Source: `05-elimination.tex:264–293,419–423,452–461,668–671`. -/
theorem StageChain.describes {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B) :
    Describes Y (named m (H.path.map Position.instruction)) := by
  induction H with
  | start O h =>
    intro x hx i γ no
    contradiction
  | absorb H ready f adm ok pos can ih =>
    erw [path,Position.named_append]
    exact ih.append ready f ok can
  | @move _ _ _ _ _ _ Y _ H M ok _ ih =>
    erw [path,Position.named_append,Move.remember]
    apply ih.transport (M.input k) (fun x hx => (M.actual Y ok 0 hx).1)
    · intro x hx i
      exact (M.actual Y ok i (((M.ready Y ok).2.2.2 i).symm.subset hx)).2
    · intro x hx
      exact ((((M.calculate Y).get ok).property.2 0).2.2.1 x hx).2
  | @implicit _ _ _ _ _ _ Y B H idx r reg ok _ _ _ ih =>
    erw [path,Position.named_append]
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    apply ih.transport J.input (fun x hx => (J.actual 0 hx).1)
    · intro x hx i
      exact (J.actual i ((J.scalar_ready.2.2.2 i).symm.subset hx)).2
    · intro x hx
      exact ((J.2.2.2.property.2.1 0).real x hx).2.2
  | @narrow _ _ _ _ Y _ H U W h _ ih =>
    erw [path,Position.named_append]
    intro x hx i γ eq
    have cut := recutField_restriction U W (Y 0) (h.choose 0) (h.choose_spec.complex 0)
    erw [cut.scale x hx]
    exact ih x (cut.domain_subset hx) i γ eq
  | adjust _ _ _ _ _ ih | subsequence _ _ _ ih =>
    erw [path,Position.named_append]
    exact ih

theorem Endpoint.exposed_value (E : Endpoint source)
    (f : PacketFormula (E.d+1) E.n E.m E.k) :
    EqOn (E.history.value (f.exposed E.instructions)) (E.history.value f)
      E.field.core.realDomain :=
  f.expose_value _ _ _ _ E.field.core.realDomain_open E.history.chain.describes

#print axioms StageChain.describes
#print axioms Endpoint.exposed_value

end Hilbert16.CleanRoom
