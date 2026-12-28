import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyFamilyState
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus Set
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Extend data known at the unique index `()` to every index of `Unit`. -/
private def extendUnitIndex.{u} {α : Unit → Sort u} (a : α ()) (u : Unit) : α u :=
  match u with
  | () => a

/- Derive R.Refines O by the original transition/source refinements, hQ,
refines and hPO. Extract L.contextSeeds and L.seeds at this history.
Extend their evaluations and certificates from () to Unit by elimination.
Apply framePolyFamilyState_exists on that SAME family using hstates. -/
/-- Library state seeds produce polynomial bounds on the same context history.
Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:95–127,245–313. -/
theorem framePolySeededHistoryState_exists {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (R : PacketRequest m n k b) (h : D.availability.History)
    (hPO : (prepare (Q R)).Refines (D.availability.state h).request) :
  ∃ hRO : R.Refines (D.availability.state h).request,
    ∃ E' : ∀ u, PacketEvaluation (framePolyCore A p)
        (((D.availability.state h).family.weaken
          (PacketRequest.frameOverlay_refines_right hRO) rfl).test u),
      Nonempty (DifferentiatedPacketBounds
        ((D.availability.state h).family.weaken
          (PacketRequest.frameOverlay_refines_right hRO) rfl) E') ∧
      (∀ u sign j, (E' u).lift sign j =
        ((D.availability.state h).evaluation u).lift sign j) ∧
      ∀ K : PacketRequest m n k b,
        K.Refines (R.frameOverlay (D.availability.state h).request) →
        PacketLabelGrowth ((D.availability.state h).family.weaken
          (PacketRequest.frameOverlay_refines_right hRO) rfl) E' K (g K) := by
  let S := D.availability.state h
  let hRO : R.Refines S.request :=
    ((((polyTransitionClosure_refines A p R).trans
          (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans
        (hQ R)).trans (refines (Q R))).trans hPO
  have hplanned : ∃ R₀ : PacketRequest m n k b, S.request = (D.plan R₀).working :=
    hstates h
  obtain ⟨ctxEs, hctxGood0, hctxLift0⟩ := L.contextSeeds h
  let ctxIndex : Fin (SeedRecipe.context Src prepare refines L.contextSource).sourceCount :=
    ⟨0, by simp [SeedRecipe.context]⟩
  let ctx0 : PacketEvaluation (Src L.contextSource).core (S.family.test ()) :=
    ctxEs ctxIndex
  have hctx0 : (Src L.contextSource).Good S.request (S.family.test ()) ctx0 :=
    hctxGood0 ctxIndex
  have hctxLift0' : ∀ sign j, ctx0.lift sign j = (S.evaluation ()).lift sign j :=
    hctxLift0 ctxIndex
  let Ectx : ∀ u : Unit, PacketEvaluation (Src L.contextSource).core (S.family.test u) :=
    extendUnitIndex (α := fun u =>
      PacketEvaluation (Src L.contextSource).core (S.family.test u)) ctx0
  have hctx : ∀ u, (Src L.contextSource).Good S.request (S.family.test u) (Ectx u) :=
    extendUnitIndex (α := fun u =>
      (Src L.contextSource).Good S.request (S.family.test u) (Ectx u)) hctx0
  have hctxLift : ∀ u sign j, (Ectx u).lift sign j = (S.evaluation u).lift sign j :=
    extendUnitIndex (α := fun u =>
      ∀ sign j, (Ectx u).lift sign j = (S.evaluation u).lift sign j) hctxLift0'
  let seedEs (e : Fin s) : ∀ x : Fin (L.recipe (index e)).sourceCount,
      PacketEvaluation (Src ((L.recipe (index e)).source x)).core (S.family.test ()) :=
    Classical.choose (L.seeds (index e) h)
  have seedSpec (e : Fin s) :
      (∀ x, (Src ((L.recipe (index e)).source x)).Good S.request (S.family.test ())
        (seedEs e x)) ∧
      ∀ x sign j, (seedEs e x).lift sign j = (S.evaluation ()).lift sign j :=
    Classical.choose_spec (L.seeds (index e) h)
  let Es : ∀ (e : Fin s) (x : Fin (L.recipe (index e)).sourceCount) (u : Unit),
      PacketEvaluation (Src ((L.recipe (index e)).source x)).core (S.family.test u) :=
    fun e x => extendUnitIndex (α := fun u =>
      PacketEvaluation (Src ((L.recipe (index e)).source x)).core (S.family.test u))
      (seedEs e x)
  have hEs : ∀ e x u,
      (Src ((L.recipe (index e)).source x)).Good S.request (S.family.test u) (Es e x u) :=
    fun e x => extendUnitIndex (α := fun u =>
      (Src ((L.recipe (index e)).source x)).Good S.request (S.family.test u) (Es e x u))
      ((seedSpec e).1 x)
  have hEsLift : ∀ e x u sign j, (Es e x u).lift sign j = (S.evaluation u).lift sign j :=
    fun e x => extendUnitIndex (α := fun u =>
      ∀ sign j, (Es e x u).lift sign j = (S.evaluation u).lift sign j)
      ((seedSpec e).2 x)
  exact ⟨hRO,
    framePolyFamilyState_exists D Src prepare refines W L A index hindex p Q g hQ hrule
      R S.request hPO hRO hplanned Unit S.family S.evaluation
      Ectx hctx hctxLift Es hEs hEsLift⟩

end Hilbert16.FramePolynomial
