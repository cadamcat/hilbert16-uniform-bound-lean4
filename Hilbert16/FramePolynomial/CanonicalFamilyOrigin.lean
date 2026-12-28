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
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberConstructors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Plan
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Actual evaluations in a canonical polynomial family

Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:95–127,407–429.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- The context followed by the requested input members.
Source: 03-separation.tex:149–172; 04-calculus.tex:95–127. -/
def framePolyCanonicalFamilyIndex {ι : Type} (index : Fin s → ι) :
    Fin (s + 1) → Option ι := Fin.cons none (fun e => some (index e))

variable {C : PacketCore Tag F n b} (D : PacketData C)
  {β : Type} (Src : β → SeededFrameAtom C)
  (prepare : PacketRequest m n k b → PacketRequest m n k b)
  (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
  {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
  (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
  (p : PacketPolynomial s)

local notation "Q" => frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound
local notation "G" => fun e : Fin s => L.growthBound (index e)
local notation "idx" => framePolyCanonicalFamilyIndex index
local notation "Z" => fun e : Fin (s + 1) => Option.elim (idx e) (FrameAtom.context C) W
local notation "ρ" => fun e : Fin (s + 1) => SeedRecipe.withContext
  (SeedRecipe.context Src prepare refines L.contextSource) L.recipe (idx e)

variable (R X O : PacketRequest m n k b) (hPO : (prepare X).Refines O)
  (hRO : R.Refines O) {κ : Type} (T : ControlledPacketTests F b O κ)
  (E : ∀ i, PacketEvaluation C (T.test i))
  (E₀ : ∀ e x i, PacketEvaluation (Src ((SeedRecipe.withContext
    (SeedRecipe.context Src prepare refines L.contextSource) L.recipe
    (framePolyCanonicalFamilyIndex index e)).source x)).core (T.test i))
  (hE₀ : ∀ e x i sign j, (E₀ e x i).lift sign j = (E i).lift sign j)

local notation "hXO" => PacketRequest.Refines.trans (refines X) hPO
/-- The recipe targets on the common prepared overlay, before joint
re-evaluation. Source: 03-separation.tex:78–112; 04-calculus.tex:95–127. -/
def framePolyCanonicalFamilySeed : ∀ (e : Fin (s + 1)) (i : κ),
    PacketEvaluation (Z e).core
      ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i) :=
  fun e i => SeedRecipe.target (ρ e) X O hPO (T.test i) (E i)
    (fun x => E₀ e x i) (fun x => hE₀ e x i)

local notation "seed" => framePolyCanonicalFamilySeed D Src prepare refines W L
  index X O hPO T E E₀ hE₀
local notation "hseed" => fun (e : Fin (s + 1)) (i : κ) (sign : Bool) (j : Fin m) =>
  Eq.trans (SeedRecipe.target_lifts (ρ e) X O hPO (T.test i) (E i) (fun x => E₀ e x i)
    (fun x => hE₀ e x i) sign j)
    (Eq.symm (SeedRecipe.target_lifts (ρ 0) X O hPO (T.test i) (E i) (fun x => E₀ 0 x i)
      (fun x => hE₀ 0 x i) sign j))

/-- Keep the actual joint re-evaluation and its canonical quantitative
preparation on one given context family. Recipe targets are the seeds;
the joint re-evaluations remain separate, with their actual cutoff domains
and jets. The stored request equality fixes X to the canonical request; the
preparation uses these same re-evaluations.
Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:95–127,407–429. -/
structure FramePolyCanonicalFamilyOrigin where
  canonical_request : X = Q R
  source_refines : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X
  source_good : ∀ e x i, (Src ((ρ e).source x)).Good O (T.test i) (E₀ e x i)
  base : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl)
    (s + 1) Z seed (fun _ _ _ _ => True)
  base_growth : ∀ e, base.growthBound e =
    Option.elim (idx e) L.contextGrowthBound L.growthBound
  base_context_cutoffs : ∀ i c, ((base.evaluation 0 i).cutoff c).lift =
    ((seed 0 i).cutoff c).lift
  preparation : FrameJointPreparation A p R X O source_refines hXO hRO T Z seed base
    0 rfl Fin.succ hindex hseed

variable {D Src prepare refines W L A index hindex p R X O hPO hRO T E E₀ hE₀}

variable (H : FramePolyCanonicalFamilyOrigin D Src prepare refines W L
  A index hindex p R X O hPO hRO T E E₀ hE₀)

local notation "hsrc" => H.source_refines

/-- The polynomial is evaluated at the actual joint members. Its cutoff
domains and jets are the components of those joint evaluations; its formula
does not depend on the preparation’s quantitative choices.
Source: 03-separation.tex:174–204; 04-calculus.tex:95–127,407–429. -/
def FramePolyCanonicalFamilyOrigin.evaluation : ∀ i, PacketEvaluation (framePolyCore A p)
    ((T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl).test i) :=
  frameRawOutput A p R X O hsrc hXO hRO T
    (frameJointContext H.base 0 rfl) (frameJointInputs A H.base Fin.succ hindex)
    (frameJointInputBands A H.base 0 rfl Fin.succ hindex hseed)

/-- The numerical member retains its actual source origins, factor transport,
join reserve and columns at that same polynomial evaluation.
Source: 03-separation.tex:149–204; 04-calculus.tex:407–429. -/
def FramePolyCanonicalFamilyOrigin.member :
    FrameJointNumericalMemberData A p R X O hsrc hXO hRO T Z seed H.base
      0 rfl Fin.succ hindex hseed H.preparation (framePolyAtom A p) :=
  frameJointNumericalPolynomialMember A p R X O hsrc hXO hRO T Z seed H.base
    0 rfl Fin.succ hindex hseed H.preparation G L.contextGrowthBound
    (fun e => H.base_growth e.succ) (H.base_growth 0)

/-- Differentiated bounds of the literal polynomial evaluation.
Source: 03-separation.tex:149–204; 04-calculus.tex:407–429. -/
def FramePolyCanonicalFamilyOrigin.bounds : DifferentiatedPacketBounds
    (T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl) H.evaluation :=
  H.member.bounds

/-- The same numerical member gives the canonical growth bound at every
refinement of the output overlay.
Source: 03-separation.tex:93–103,149–172; 04-calculus.tex:245–313. -/
theorem FramePolyCanonicalFamilyOrigin.growth :
    ∀ K : PacketRequest m n k b, K.Refines (R.frameOverlay O) →
      PacketLabelGrowth (T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
        H.evaluation K (framePolyGrowthBound A p G L.contextGrowthBound K) :=
  H.member.growth

/-- The actual polynomial evaluation keeps the supplied context's main lifts.
Its cutoff data remain the literal context and input components of the
polynomial evaluation above.
Source: 03-separation.tex:78–112,174–204; 04-calculus.tex:95–127. -/
theorem FramePolyCanonicalFamilyOrigin.lifts :
    ∀ i sign j, (H.evaluation i).lift sign j = (E i).lift sign j :=
  fun i sign j => (H.member.same_lifts i sign j).trans
    ((ρ 0).target_lifts X O hPO (T.test i) (E i) (fun x => E₀ 0 x i)
      (fun x => hE₀ 0 x i) sign j)

end Hilbert16.FramePolynomial
