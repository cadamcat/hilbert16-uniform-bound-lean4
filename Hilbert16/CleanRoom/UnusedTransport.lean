import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrdinaryColumns
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreStep
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.UnusedFree
import Hilbert16.CleanRoom.UnusedMonomials
import Hilbert16.CleanRoom.UnusedScales
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Transport of independence at a store or an ordinary change

The initial scalar reads the original free inputs only. A store
reads a raised formula. On the common room of a coordinate change,
each old scalar and scale is read at the corresponding old input.
Source: `04-calculus.tex:95–127,1107–1137`, `05-elimination.tex:138–155,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag Tag' : Type} {m₀ k₀ n₀ m n k d l D : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {c : Space l}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {kept : Set (Fin k)} {S : Set ℕ}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {Z : Fin (D + 1) → RealPacketField Tag' F l c}

theorem Origin.unused {X : RealPacketField Tag F n b} {V : PacketRegimeWitness X.core}
    (O : Origin source X V) (original : range O.oldFree ⊆ kept) :
    UnusedInputs (d := 0) (fun _ => X) kept := by
  constructor
  · intro _ x hx y hy pair
    let H := StageChain.start O rfl
    have same : O.input x = O.input y := by
      cases O with
      | initial =>
        funext i
        exact Fin.addCases pair.ordinary (fun t => pair.free t (original ⟨t, rfl⟩)) i
      | expanded _ R free _ _ =>
        funext i
        refine Fin.addCases (fun t => ?_) (fun t => ?_) i
        · simp only [input, Refinement.project, Fin.append_left, pair.ordinary]
        · simp only [input, Refinement.project, Fin.append_right]
          exact pair.free _ (original ⟨t, rfl⟩)
    exact (H.evaluation x hx).2.trans
      ((congrArg P.value same).trans (H.evaluation y hy).2.symm)
  · obtain ⟨G, _, _, _, _, _, eq⟩ := O.frame
    intro i _ x hx y hy pair
    have same : packetOrdinaryInput x = packetOrdinaryInput y := funext pair.ordinary
    exact congrFun (((eq x hx).2.trans (congrArg G.background same)).trans (eq y hy).2.symm) i

theorem UnusedInputs.transport (h : UnusedInputs Y kept)
    (f : Space (l + k) → Space (n + k))
    (old : ∀ x ∈ (Z 0).core.realDomain, f x ∈ (Y 0).core.realDomain)
    (scale : ∀ x ∈ (Z 0).core.realDomain, (Z 0).core.realScaleFunction x = (Y 0).scale (f x))
    (pres : ∀ x ∈ (Z 0).core.realDomain, ∀ y ∈ (Z 0).core.realDomain, FreePair kept x y →
      FreePair kept (f x) (f y))
    (slots : ∀ i, UnusedFree kept (Z 0).core.realDomain (Z i).value) : UnusedInputs Z kept := by
  refine ⟨slots, ?_⟩
  intro i dep x hx y hy pair
  have eq (z) (hz : z ∈ (Z 0).core.realDomain) :=
    dependent_background (old z hz) hz dep
      ((scale z hz).trans (RealPacketField.scale_eq_real _ _ (old z hz)))
  exact (eq x hx).trans ((h.2 i dep _ (old _ hx) _ (old _ hy) (pres _ hx _ hy pair)).trans
    (eq y hy).symm)

theorem UnusedInputs.store (h : UnusedInputs Y kept) (closed : ClosedRows F S kept)
    (H : StageHistory source Y B) (f : PacketFormula (d + 1) n m k)
    (support : f.supportedBy S) (adm : Stage.wellFormed Y B f)
    (ok : (f.interpret Y B).isSome) (pos : ((f.interpret Y B).get ok).Positive)
    (can : Stage.canStore Y B f ok) : UnusedInputs (Stage.store Y B f ok can) kept := by
  have cut := Stage.store_restriction Y B f ok H.ready can
  refine h.transport id (fun _ hx => cut.real_subset hx) ?_ (fun _ _ _ _ pair => pair) ?_
  · intro x hx
    exact (RealPacketField.scale_eq_real _ _ hx).symm.trans (Stage.store_scale Y B f ok can hx)
  · intro i x hx y hy pair
    induction i using Fin.lastCases with
    | last =>
      rw [H.store_last_value f adm ok pos can x hx, H.store_last_value f adm ok pos can y hy]
      exact support.unused (Y 0).core.realDomain_open h.1 (h.retained_scale closed)
        _ (cut.real_subset hx) _ (cut.real_subset hy) pair
    | cast t =>
      rw [Stage.store_value_castSucc]
      exact h.1 t _ (cut.real_subset hx) _ (cut.real_subset hy) pair

theorem FreePair.move {x y : Space (l + k)} (pair : FreePair kept x y) (M : Move b c) :
    FreePair kept (M.input k x) (M.input k y) := by
  refine FreePair.of_blocks ?_ ?_
  · intro i
    cases M with
    | affine => simp only [Move.input, affinePacketInput_ordinary, pair.ordinary]
    | passive => simp only [Move.input, passiveInputProjection, coordinateSelector_apply,
        passiveInputIndex, Fin.addCases_left, pair.ordinary]
    | «section» => simp only [Move.input, Move.insert, Fin.append_left, pair.ordinary]
  · intro i ne
    rw [M.free, M.free, pair.free _ ne]

theorem UnusedInputs.move (h : UnusedInputs Y kept) (M : Move b c) (ok : (M.calculate Y).isSome) :
    UnusedInputs (M.slots Y ok) kept := by
  refine h.transport (M.input k) (fun _ hx => (M.actual Y ok 0 hx).1)
    (fun x hx => ((((M.calculate Y).get ok).property.2 0).2.2.1 x hx).2)
    (fun _ _ _ _ pair => pair.move M) ?_
  intro i x hx y hy pair
  have dom := (M.ready Y ok).2.2.2 i
  rw [(M.actual Y ok i (dom.symm.subset hx)).2, (M.actual Y ok i (dom.symm.subset hy)).2]
  exact h.1 i _ (M.actual Y ok 0 hx).1 _ (M.actual Y ok 0 hy).1 (pair.move M)

#print axioms Origin.unused
#print axioms UnusedInputs.transport
#print axioms UnusedInputs.store
#print axioms UnusedInputs.move

end Hilbert16.CleanRoom
