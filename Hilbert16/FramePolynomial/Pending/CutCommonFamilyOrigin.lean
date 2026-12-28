import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CanonicalFamilyOrigin
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutFamilyOrigin
import Hilbert16.FramePolynomial.Pending.ContextSourceCutRefines
import Hilbert16.FramePolynomial.Pending.CutFamilyOrigin
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Common polynomial origins at the actual source-domain cut

Source: 03-separation.tex:78–112,149–204,1211–1287; 04-calculus.tex:34–77,95–127.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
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

/- As in the common-family state-seed construction, extract L.contextSeeds
and L.seeds at each supplied history. Transport the evaluations and Good
certificates along hrequest and htests, and their lifts along hlifts.
Pack the context and input sources by Fin.cases. Apply the cut-family
origin supplier ONCE on T/E, retaining its actual base and preparation.
No common differentiated bound is inferred from separate singleton bounds. -/
/-- Actual corresponding histories supply one cut-origin witness on
one given controlled context family. Its joint estimates and preparation
are chosen for the entire family before its members are read.
Source: 03-separation.tex:78–112,149–204,1211–1287; 04-calculus.tex:34–77,95–127. -/
theorem framePolyCutCommonFamilyOrigin_exists {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (R O : PacketRequest m n k b)
    (hPO : (prepare (frameContextSourceRequest C (frameJointRequest A p (fun e => L.growthBound (index e))
      L.contextGrowthBound R))).Refines O)
    (hplanned : ∃ R₀ : PacketRequest m n k b, O = (D.plan R₀).working)
    {κ : Type} (T : ControlledPacketTests F b O κ)
    (E : ∀ i, PacketEvaluation C (T.test i))
    (histories : κ → D.availability.History)
    (hrequest : ∀ i, (D.availability.state (histories i)).request = O)
    (htests : ∀ i, HEq ((D.availability.state (histories i)).family.test ()) (T.test i))
    (hlifts : ∀ i, ((D.availability.state (histories i)).evaluation ()).lift = (E i).lift) :
    ∃ hRO : R.Refines O,
      ∃ E₀ : ∀ e x i, PacketEvaluation (Src ((SeedRecipe.withContext
          (SeedRecipe.context Src prepare refines L.contextSource) L.recipe
          (framePolyCanonicalFamilyIndex index e)).source x)).core (T.test i),
        ∃ hE₀ : ∀ e x i sign j, (E₀ e x i).lift sign j = (E i).lift sign j,
          Nonempty (FramePolyCutFamilyOrigin D Src prepare refines W L
            A index hindex p R (frameContextSourceRequest C (frameJointRequest A p (fun e => L.growthBound (index e))
              L.contextGrowthBound R)) O hPO hRO T E E₀ hE₀) := by
  let X := frameContextSourceRequest C
    (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R)
  have hRO : R.Refines O :=
    (polyTransitionClosure_refines A p R).trans
      ((polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R)).trans
        (((frameJointRequest_refines_source A p (fun e => L.growthBound (index e))
          L.contextGrowthBound R).trans (frameContextSourceRequest_refines C _)).trans
          ((refines X).trans hPO)))
  let ctxEval (i : κ) : ∀ x, PacketEvaluation (Src ((SeedRecipe.context Src prepare refines L.contextSource).source x)).core
      ((D.availability.state (histories i)).family.test ()) :=
    Classical.choose (L.contextSeeds (histories i))
  have hctxGood (i : κ) x :
      (Src ((SeedRecipe.context Src prepare refines L.contextSource).source x)).Good
        (D.availability.state (histories i)).request ((D.availability.state (histories i)).family.test ()) (ctxEval i x) :=
    (Classical.choose_spec (L.contextSeeds (histories i))).1 x
  have hctxLift (i : κ) x sign j :
      (ctxEval i x).lift sign j = ((D.availability.state (histories i)).evaluation ()).lift sign j :=
    (Classical.choose_spec (L.contextSeeds (histories i))).2 x sign j
  let inputEval (e' : Fin s) (i : κ) : ∀ x, PacketEvaluation (Src ((L.recipe (index e')).source x)).core
      ((D.availability.state (histories i)).family.test ()) :=
    Classical.choose (L.seeds (index e') (histories i))
  have hinputGood (e' : Fin s) (i : κ) x :
      (Src ((L.recipe (index e')).source x)).Good
        (D.availability.state (histories i)).request ((D.availability.state (histories i)).family.test ()) (inputEval e' i x) :=
    (Classical.choose_spec (L.seeds (index e') (histories i))).1 x
  have hinputLift (e' : Fin s) (i : κ) x sign j :
      (inputEval e' i x).lift sign j = ((D.availability.state (histories i)).evaluation ()).lift sign j :=
    (Classical.choose_spec (L.seeds (index e') (histories i))).2 x sign j
  let E₀ : ∀ (e : Fin (s + 1))
      (x : Fin (SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
        L.recipe (framePolyCanonicalFamilyIndex index e)).sourceCount)
      (i : κ),
      PacketEvaluation (Src ((SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
        L.recipe (framePolyCanonicalFamilyIndex index e)).source x)).core (T.test i) :=
    fun e => Fin.cases
      (fun x i => packetEvaluationTransport (hrequest i) (htests i) (ctxEval i x))
      (fun e' x i => packetEvaluationTransport (hrequest i) (htests i) (inputEval e' i x))
      e
  have hE₀ : ∀ (e : Fin (s + 1))
      (x : Fin (SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
        L.recipe (framePolyCanonicalFamilyIndex index e)).sourceCount)
      (i : κ) (sign : Bool) (j : Fin m),
      (E₀ e x i).lift sign j = (E i).lift sign j := by
    intro e
    refine Fin.cases ?_ ?_ e
    · intro x i sign j
      have h1 := congrFun (congrFun (packetEvaluationTransport_lift (hrequest i) (htests i) (ctxEval i x)) sign) j
      have h2 := hctxLift i x sign j
      have h3 := congrFun (congrFun (hlifts i) sign) j
      exact h1.trans (h2.trans h3)
    · intro e' x i sign j
      have h1 := congrFun (congrFun (packetEvaluationTransport_lift (hrequest i) (htests i) (inputEval e' i x)) sign) j
      have h2 := hinputLift e' i x sign j
      have h3 := congrFun (congrFun (hlifts i) sign) j
      exact h1.trans (h2.trans h3)
  have hgood : ∀ (e : Fin (s + 1))
      (x : Fin (SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
        L.recipe (framePolyCanonicalFamilyIndex index e)).sourceCount)
      (i : κ),
      (Src ((SeedRecipe.withContext (SeedRecipe.context Src prepare refines L.contextSource)
        L.recipe (framePolyCanonicalFamilyIndex index e)).source x)).Good O (T.test i) (E₀ e x i) := by
    intro e
    refine Fin.cases ?_ ?_ e
    · intro x i
      exact packetEvaluationTransport_Good _ (hrequest i) (htests i) _ (hctxGood i x)
    · intro e' x i
      exact packetEvaluationTransport_Good _ (hrequest i) (htests i) _ (hinputGood e' i x)
  exact ⟨hRO, E₀, hE₀, framePolyCutFamilyOrigin_exists D Src prepare refines W L A index hindex p
    R O hPO hRO hplanned T E E₀ hgood hE₀⟩

end Hilbert16.FramePolynomial
