import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.ReindexedTests
import Hilbert16.Blueprint.FlagCalculus.TargetFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketDesign.Bridge
/-!
# Controlled successor families (consumer side, region-local names)

A controlled family of selected histories carries one request, an ℕ-indexed controlled test
family with family-level bounds, clock-free forward thresholds (every threshold expression is
clock-free or the anchor clock), common angular controls and the packet's rate comparison,
realized member by member on actual histories of the path supply: the packet record
`SelectedHistoryFamily` of the path supply at the rate constant of the uniform forward anchor
production. The packet clause `ForwardFamilyClauses.successors` reaches every later finite
request keeping the ordinary room along the whole family at once, on the same paths, at one
request chosen first and then for every prescribed common shift of the working anchors
(03-separation.tex:91–105,1380–1392); the uniform version of the separation chain uses it
(03-separation.tex:1336–1427).

The clauses are asked along the families that the production certifies and return certified
families (`ForwardFamilyClauses` at `UniformForwardAnchorProduction.certified`). The probe input of
the first-leaf probe supply (`CertifiedProbeClause`) and the aimed slow families through targets
(`CertifiedAimedFamilyClause`) put the targets one receding lead after the
working anchors (03-separation.tex:1148–1166; 04-calculus.tex:704–790).
This file only names the packet records and clauses for the region.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Common angular controls of an ℕ-indexed controlled test family (the packet record
`UniformFamilyControls`): a common start relative to the anchors and the request's backstep,
common powers, side-weight bound and the same `ε` for every member.
Source: 03-separation.tex:91–112,1335–1374; 02-flags.tex:286–291,581–727. -/
abbrev UniformFamilyGeometry {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ) :=
  UniformFamilyControls A

/-- A controlled family of selected histories at one request: the packet record
`SelectedHistoryFamily` of the actual path supply at the rate constant of the uniform forward
anchor production. Its `forward` field covers the clock-free thresholds; every threshold
expression is clock-free or the anchor clock (`clock_split`).
Source: 03-separation.tex:78–112,1211–1287,1335–1374,1380–1392; 04-calculus.tex:34–77. -/
abbrev ControlledHistoryFamily (D : PacketData C) (R : PacketRequest m n k b) :=
  SelectedHistoryFamily D.pathSupply D.uniform_forward_anchors.rateConstant R

/-- The common angular controls of a controlled history family. -/
abbrev ControlledHistoryFamily.geometry {D : PacketData C} {R : PacketRequest m n k b}
    (S : ControlledHistoryFamily D R) : UniformFamilyGeometry S.family :=
  S.controls

/-- Controlled successor families of the actual packet data (the packet clause
`CertifiedSuccessorFamilyClause` at the production's rate constant and certificate): along a
family that the production certifies, a later finite request keeping the ordinary room is reached
at one request `R''` refining it, chosen first with a common shift threshold `minShift ≥ 0` that pays
the backstep the refinement adds (`R''.backstep ≤ R.backstep + minShift`), and then for every
common shift `shift ≥ minShift` of the working anchors,
by one controlled family of selected histories on the same paths and lifts
(`SelectedHistoryFamily.Successor`), exact, with the start floor, the kept and the clock
expressions, one horizontal phase bound, and certified again.
Source: 03-separation.tex:91–105,278–290,911–919,1211–1287,1336–1354,1380–1392;
04-calculus.tex:34–77; 02-flags.tex:352–364,401–407. -/
abbrev PacketSuccessorFamilies (D : PacketData C) : Prop :=
  CertifiedSuccessorFamilyClause D.pathSupply D.uniform_forward_anchors.rateConstant
    D.uniform_forward_anchors.certified

/-- Ordinary probes inside `K` (the packet clause `CertifiedProbeClause` at the production's rate
constant and certificate), along every regime sequence of the core and inside every real affine
ordinary subspace through the germ point: actual receding targets one receding lead `Λ_q` after the
working anchors, through which runs a certified controlled history family, path anchors at the
working anchors, whose ordinary tests lie in the subspace and approach the probed value uniformly on
every fixed window about `a_q + Λ_q` (the exponential
return `b + (t − b) e^{−δ_q (z − (a_q + Λ_q))}` is one such family); the free parts of the targets
are points of the regime sequence.
Source: 03-separation.tex:1148–1166,1288–1299,1335–1374. -/
abbrev PacketExponentialProbes (D : PacketData C) (K : Set (ComplexSpace n)) : Prop :=
  CertifiedProbeClause D.pathSupply D.uniform_forward_anchors.rateConstant
    D.uniform_forward_anchors.certified K

/-- Aimed slow families through targets (the packet clause `CertifiedAimedFamilyClause` at the
production's rate constant and certificate): along a subsequence of every target sequence of a
planned request whose ordinary parts lie in a real affine ordinary subspace through the germ point,
a certified controlled history family whose paths are anchored at the working anchors and pass
through the targets one receding lead later, with ordinary tests slow on a common strip and inside
the subspace.
Source: 04-calculus.tex:704–790; 03-separation.tex:78–112,1131–1166,1288–1299,1335–1374. -/
abbrev PacketSlowTargetFamilies (D : PacketData C) : Prop :=
  CertifiedAimedFamilyClause D.pathSupply D.uniform_forward_anchors.rateConstant
    D.uniform_forward_anchors.certified

/-- A refined request's larger ordinary room lies in the coarser request's (the ordinary
enlargement conjunct of `PacketRequest.Refines`, before the domain-requirement conjunct):
successor requests may shrink the ordinary room, never enlarge it.
Source: 03-separation.tex:91–112. -/
theorem refines_ordinary_larger {A B : PacketRequest m n k b} (h : A.Refines B) :
    B.ordinary.larger ⊆ A.ordinary.larger :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

end Hilbert16.Separation
