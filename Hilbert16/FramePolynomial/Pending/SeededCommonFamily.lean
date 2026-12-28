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

private def packetEvaluationTransport
    {C' : PacketCore Tag F n b}
    {R' : PacketRequest m n k b} {T' : PacketTest F n b R'}
    {R'' : PacketRequest m n k b} {T'' : PacketTest F n b R''}
    (hR : R' = R'') (hT : HEq T' T'')
    (Ev : PacketEvaluation C' T') : PacketEvaluation C' T'' := by
  cases hR
  cases eq_of_heq hT
  exact Ev

private lemma packetEvaluationTransport_lift
    {C' : PacketCore Tag F n b}
    {R' : PacketRequest m n k b} {T' : PacketTest F n b R'}
    {R'' : PacketRequest m n k b} {T'' : PacketTest F n b R''}
    (hR : R' = R'') (hT : HEq T' T'')
    (Ev : PacketEvaluation C' T') :
    (packetEvaluationTransport hR hT Ev).lift = Ev.lift := by
  cases hR
  cases eq_of_heq hT
  rfl

private lemma packetEvaluationTransport_Good
    {C' : PacketCore Tag F n b}
    (Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R), PacketEvaluation C' T → Prop)
    {R' : PacketRequest m n k b} {T' : PacketTest F n b R'}
    {R'' : PacketRequest m n k b} {T'' : PacketTest F n b R''}
    (hR : R' = R'') (hT : HEq T' T'')
    (Ev : PacketEvaluation C' T') (hG : Good R' T' Ev) :
    Good R'' T'' (packetEvaluationTransport hR hT Ev) := by
  cases hR
  cases eq_of_heq hT
  exact hG

/- Derive R.Refines O from hQ, refines and hPO as for a single history.
Choose L.contextSeeds and L.seeds at every supplied actual history.
Transport each seed evaluation and Good certificate along that history's
request equality and test HEq, keeping its lift equal to the common E.
Apply framePolyFamilyState_exists ONCE on the supplied common T and E.
No common differentiated bound is inferred from separate state bounds. -/
/-- Actual corresponding context histories supply seeds on one controlled family.
Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:95–127,245–313. -/
theorem framePolySeededCommonFamily_exists {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (R O : PacketRequest m n k b) (hPO : (prepare (Q R)).Refines O)
    (hplanned : ∃ R₀ : PacketRequest m n k b, O = (D.plan R₀).working)
    (κ : Type) (T : ControlledPacketTests F b O κ)
    (E : ∀ i, PacketEvaluation C (T.test i))
    (histories : κ → D.availability.History)
    (hrequest : ∀ i, (D.availability.state (histories i)).request = O)
    (htests : ∀ i, HEq ((D.availability.state (histories i)).family.test ()) (T.test i))
    (hlifts : ∀ i, ((D.availability.state (histories i)).evaluation ()).lift = (E i).lift) :
    ∃ hRO : R.Refines O,
      ∃ E' : ∀ i, PacketEvaluation (framePolyCore A p)
          ((T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl).test i),
        Nonempty (DifferentiatedPacketBounds
          (T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl) E') ∧
        (∀ i sign j, (E' i).lift sign j = (E i).lift sign j) ∧
        ∀ K : PacketRequest m n k b, K.Refines (R.frameOverlay O) →
          PacketLabelGrowth (T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl) E' K (g K) := by
  let hRO : R.Refines O :=
    ((((polyTransitionClosure_refines A p R).trans
          (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans
        (hQ R)).trans (refines (Q R))).trans hPO
  let ctxIndex : Fin (SeedRecipe.context Src prepare refines L.contextSource).sourceCount :=
    ⟨0, by simp [SeedRecipe.context]⟩
  let Ectx (i : κ) : PacketEvaluation (Src L.contextSource).core (T.test i) :=
    packetEvaluationTransport (hrequest i) (htests i)
      (Classical.choose (L.contextSeeds (histories i)) ctxIndex)
  have hctx (i : κ) : (Src L.contextSource).Good O (T.test i) (Ectx i) :=
    packetEvaluationTransport_Good (Src L.contextSource).Good (hrequest i) (htests i) _
      ((Classical.choose_spec (L.contextSeeds (histories i))).1 ctxIndex)
  have hctxLift (i : κ) sign j : (Ectx i).lift sign j = (E i).lift sign j := by
    have h1 := congrFun (congrFun (packetEvaluationTransport_lift (hrequest i) (htests i)
      (Classical.choose (L.contextSeeds (histories i)) ctxIndex)) sign) j
    have h2 := (Classical.choose_spec (L.contextSeeds (histories i))).2 ctxIndex sign j
    have h3 := congrFun (congrFun (hlifts i) sign) j
    exact h1.trans (h2.trans h3)
  let Es (e : Fin s) (x : Fin (L.recipe (index e)).sourceCount) (i : κ) :
      PacketEvaluation (Src ((L.recipe (index e)).source x)).core (T.test i) :=
    packetEvaluationTransport (hrequest i) (htests i)
      (Classical.choose (L.seeds (index e) (histories i)) x)
  have hEs (e : Fin s) (x : Fin (L.recipe (index e)).sourceCount) (i : κ) :
      (Src ((L.recipe (index e)).source x)).Good O (T.test i) (Es e x i) :=
    packetEvaluationTransport_Good (Src ((L.recipe (index e)).source x)).Good (hrequest i) (htests i) _
      ((Classical.choose_spec (L.seeds (index e) (histories i))).1 x)
  have hEsLift (e : Fin s) (x : Fin (L.recipe (index e)).sourceCount) (i : κ) sign j :
      (Es e x i).lift sign j = (E i).lift sign j := by
    have h1 := congrFun (congrFun (packetEvaluationTransport_lift (hrequest i) (htests i)
      (Classical.choose (L.seeds (index e) (histories i)) x)) sign) j
    have h2 := (Classical.choose_spec (L.seeds (index e) (histories i))).2 x sign j
    have h3 := congrFun (congrFun (hlifts i) sign) j
    exact h1.trans (h2.trans h3)
  exact ⟨hRO,
    framePolyFamilyState_exists D Src prepare refines W L A index hindex p Q g hQ hrule
      R O hPO hRO hplanned κ T E Ectx hctx hctxLift Es hEs hEsLift⟩


end Hilbert16.FramePolynomial
