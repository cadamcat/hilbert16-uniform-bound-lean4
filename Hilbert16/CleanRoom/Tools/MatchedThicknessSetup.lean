import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.MatchedHigherThicknessPrefix
import Hilbert16.CleanRoom.Tools.MatchedThicknessFamily
/-! # The common geometric setup of a higher-order thickness

The fixed regular prefixes, literal paired zero sections and
reference order determine each lift of the common lower family.
The setup is selected for the realization and derivative order,
before the lifted profile or record accuracy is requested.
Source: `05-elimination.tex:636–685,870–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination LiftRequest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V J : Endpoint source} {center : ActiveCenter source} {centers : List (ActiveCenter source)}
  {B : Segment X I V} {i : Fin (X.d+1)} {refs : Fin center.count ↪ Fin (I.n+I.k)}
  {plan : List (PendingStep I.m I.k)} {p : Retention I J} {t : ℕ → ℕ} {w : StageWidth J}
  {tolerance order : ℕ}

/-- The matched regular prefix and all lower requests have their
actual shared geometry on one fixed chart and width. -/
def HasMatchedThicknessFamily (i : Fin (X.d+1)) (B : Segment X I V)
    (refs : Fin center.count ↪ Fin (I.n+I.k)) (plan : List (PendingStep I.m I.k))
    (centers : List (ActiveCenter source)) (p : Retention I J) (t : ℕ → ℕ) (w : StageWidth J)
    (tolerance order : ℕ) : Prop :=
  ∃ (Y K : Endpoint source) (A₀ : Segment X X Y) (G : Segment X J K) (data : PrefixData J) (pw : ℕ)
    (matched : MatchedThicknessPrefix B A₀ G p t w data refs pw)
    (U : Endpoint source) (q : Retention center.augmented U) (s : ℕ → ℕ) (u : StageWidth U)
    (_lowerReg : u.Regular U) (_lowerAligned : center.augmented.AnchorsKept center.completed center.block.earlier)
    (_lowerStart : q.Starts s) (fixed : PrefixData U) (rest : CenterRequests centers) (base e : ℕ)
    (E : ℕ → Endpoint source) (C : ∀ a, Segment center.physical U (E a))
    (L : ∀ a, Layout (C a) e center.count) (R : ∀ a, LiftRequest Y K (L a)),
    max 1 (fixed.powers 0).availableSource < 2*(4*base) ∧
    (∀ a, (MeasuredMember center.slot center.block center.pending center.references q s u
       ((tolerance+3)*(2*center.multiple)) (max order 2+1) (2*(4*(a+base))) fixed (C a) (L a) ∧
      NestedReplay rest ((tolerance+3)*(2*center.multiple)) (max order 2+1) (2*(4*(a+base))) (C a) u center.block.changes.length)) ∧
    (∀ a, MatchedThicknessLift (R a) matched i u plan tolerance) ∧
    (∀ a, (R a).mode=(R 0).mode) ∧ (∀ a, (R a).width=(R 0).width) ∧
    (∀ a, (R a).retention=(R 0).retention)

/-- All analytic and quantitative conclusions of the coarse
assertion follow from this fixed geometric setup. -/
theorem HasMatchedThicknessFamily.coarse (calculus : Packages.FormulaPacketClosure source)
    (h : HasMatchedThicknessFamily i B refs plan centers p t w tolerance order) (one : 1≤order) :
    ∃ (D : PrefixData J) (family : CenterRequests (center :: centers)), ∀ accuracy : ℕ,
      Reached source fun Z => ∃ (Q : Segment X J Z) (e : ℕ) (M : Layout Q e center.count),
        CoarseMember i B plan family refs p t w tolerance order accuracy D Q M := by
  obtain ⟨Y,K,A₀,G,data,pw,matched,U,q,s,u,reg,aligned,start,fixed,rest,base,e,E,C,L,R,large,lower,geometry,mode,width,retention⟩ := h
  obtain ⟨D,family,produce⟩ := matched.coarse_family calculus E C L R geometry reg aligned start large lower mode width retention one
  refine ⟨D,family,fun accuracy => ?_⟩
  apply Reached.elim (produce accuracy)
  intro Z hZ
  obtain ⟨Q,M,member⟩ := hZ
  exact Z.reached _ ⟨Q,e,M,member⟩

#print axioms HasMatchedThicknessFamily.coarse

end Hilbert16.CleanRoom
