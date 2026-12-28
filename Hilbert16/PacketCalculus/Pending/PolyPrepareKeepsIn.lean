import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyPrepareRoomFit
import Hilbert16.PacketCalculus.Pending.PolySourceKeepsIn
import Hilbert16.PacketCalculus.Pending.PolySourceRoomFit
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PreparationRooms.Kept
/-! # Fitted-room retention by the polynomial preparation -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/- Proof sketch. Write `A' := A.toPacketTuple`, `S R := polyOrdinarySourceRequest A' p
(polyTransitionClosure A' p R)`, `M e := A.evaluationMap e`, `Q := polyOrdinaryTerminalCore A' p`.
The preparation is `R ↦ joinPreparedRequests (S R) (fun e => (M e).prepare (S R))`
(`polyOrdinaryEvaluationMap`, `commonSourcePreparation`; `rfl`), whose rooms are
`commonOrdinarySet` and `commonLargerSet` of `S R` and the `(M e).prepare (S R)` (`joinRoom`;
`joinPreparedRequests_smaller_subset`, `_larger_subset` are `rfl`). Introduce `K L O`,
`hKL : K.Refines L`, the two room inclusions in `L`, `hfit : OrdinaryRoomFits Q (K.overlay O) L`,
and `hJ` : the join at `K` refines `O`.
(0) `(S K).Refines O` (`joinPreparedRequests_refines_base`, `.trans hJ`) and each
`((M e).prepare (S K)).Refines O` (`joinPreparedRequests_refines_member` with
`fun j => (M j).controlsLoose _`, `.trans hJ`), as in `polyOrdinaryEvaluationMap_roomFit`
(Pending/PolyPrepareRoomFit.lean).
(1) Source part: `polySource_keepsIn A' p K L O hKL _ _ hfit (0)` puts both rooms of `O` in `S L`.
(2) Input `e`: `hS := polySource_roomFit A' p (hE e)` with `hE e : A.core e ∈ polyBaseCores A'`
(`List.mem_cons_of_mem`, `List.mem_map`, `List.mem_finRange`). Put `O'' := (S K).overlay O`;
`(S K).Refines O''` (items of `S K`, the rest of `O`; reprove the private `refines_overlay_self` of
PolyPrepareRoomFit.lean by destructuring the refinement) and `K.overlay O'' = K.overlay O`
(`PacketRequest.overlay`; the fit passes unchanged, as in PolyPrepareRoomFit). So
`hS.prepare_roomFits K L O'' hKL hfit _ : OrdinaryRoomFits (A.core e) ((S K).overlay O) (S L)`.
With `hS.prepare_refines K L hKL : (S K).Refines (S L)` and the inclusions of (1), `hM e (S K) (S L) O`
puts both rooms of `O` in `(M e).prepare (S L)`.
(3) The rooms of the join at `L` are the intersections: (1) and (2) give `O.smaller ⊆
commonOrdinarySet` and `O.larger ⊆ commonLargerSet` (`Set.mem_iInter`).
source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313.
constants: none. -/
/-- The first two steps of the polynomial preparation: the transition closure, then the source
request. -/
private abbrev polySourceStep (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  polyOrdinarySourceRequest A p (polyTransitionClosure A p R)

/-- A request refines its overlay onto a request it refines. -/
private theorem refines_overlay_self {S O : PacketRequest m n k b} (h : S.Refines O) :
    S.Refines (S.overlay O) := by
  rcases h with ⟨-, hj, -, -, hw, he, -, hn, hjet, hT, hb, hs, hg, hreq⟩
  exact ⟨Finset.Subset.refl _, hj, Finset.Subset.refl _, fun _ hu => hu, hw, he, fun _ ht => ht,
    hn, hjet, hT, hb, hs, hg, hreq⟩

/-- The polynomial preparation retains every fitted room contained in the later input room when
every input preparation does.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313. -/
theorem polyOrdinaryEvaluationMap_keepsIn (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (hM : ∀ e, PreparationKeepsFittedRoomsIn (A.core e) (A.evaluationMap e).prepare) :
    PreparationKeepsFittedRoomsIn (polyOrdinaryTerminalCore A.toPacketTuple p)
      (polyOrdinaryEvaluationMap A p).prepare := by
  intro K L O hKL hOL_smaller hOL_larger hfit hJ
  have hC : C ∈ polyBaseCores A.toPacketTuple := List.mem_cons_self
  have hE : ∀ e, A.core e ∈ polyBaseCores A.toPacketTuple := fun e =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩)
  have hSKL := (polySource_roomFit A.toPacketTuple p hC).prepare_refines K L hKL
  have hSO : (polySourceStep A.toPacketTuple p K).Refines O :=
    (joinPreparedRequests_refines_base (polySourceStep A.toPacketTuple p K)
      (fun j => (A.evaluationMap j).prepare (polySourceStep A.toPacketTuple p K))).trans hJ
  have hMO : ∀ e, ((A.evaluationMap e).prepare (polySourceStep A.toPacketTuple p K)).Refines O :=
    fun e => (joinPreparedRequests_refines_member (polySourceStep A.toPacketTuple p K)
      (fun j => (A.evaluationMap j).prepare (polySourceStep A.toPacketTuple p K))
      (fun j => (A.evaluationMap j).controlsLoose (polySourceStep A.toPacketTuple p K)) e).trans hJ
  have ⟨hSL_smaller, hSL_larger⟩ :=
    polySource_keepsIn A.toPacketTuple p K L O hKL hOL_smaller hOL_larger hfit hSO
  have hMe : ∀ e,
      O.ordinary.smaller ⊆ ((A.evaluationMap e).prepare (polySourceStep A.toPacketTuple p L)).ordinary.smaller ∧
      O.ordinary.larger ⊆ ((A.evaluationMap e).prepare (polySourceStep A.toPacketTuple p L)).ordinary.larger := fun e =>
    hM e (polySourceStep A.toPacketTuple p K) (polySourceStep A.toPacketTuple p L) O hSKL hSL_smaller hSL_larger
      ((polySource_roomFit A.toPacketTuple p (hE e)).prepare_roomFits K L
        ((polySourceStep A.toPacketTuple p K).overlay O) hKL hfit (refines_overlay_self hSO))
      (hMO e)
  refine ⟨fun z hz => ⟨hSL_smaller hz, Set.mem_iInter.mpr fun e => (hMe e).1 hz⟩,
    fun z hz => ⟨hSL_larger hz, Set.mem_iInter.mpr fun e => (hMe e).2 hz⟩⟩

end Hilbert16.PacketCalculus
