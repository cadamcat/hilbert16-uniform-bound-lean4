import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Core clauses of a passive ordinary extension

Added ordinary inputs are passive: the whole atlas of the old core is pulled
back literally along the coordinate projection that forgets them. These are
the clauses of `OrdinaryPacketTransport` that only concern the packet core,
together with the real function and the real scales at the projected point.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-- The core clauses of the passive extension by `q` inputs at `r`: literal
pullbacks along the projection `(t, t', s) ↦ (t, s)` of every raw, central,
background, logarithm, background-atlas and cutoff function; the ordinary
germs pulled back along `(t, t') ↦ t`; the same trees, lifts and primitive
lifts. Source: 04-calculus.tex:34–42,95–109,141–158,210–241,1089–1144;
05-elimination.tex:35–39,878–941. -/
def PassiveCoreClauses {b : Space n} (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (C : PacketCore Tag F (n + q) (Fin.append b r)) : Prop :=
  let input : Space ((n + q) + k) →L[ℝ] Space (n + k) := passiveInputProjection n q k
  let complexInput : ComplexSpace ((n + q) + k) →L[ℂ] ComplexSpace (n + k) :=
    passiveInputProjection n q k
  let ordinary : Space (n + q) →L[ℝ] Space n := passiveOrdinaryProjection n q
  let pull := fun f : LiftedFunction Tag (n + k) => f.linearPullback complexInput
  let germ := ComplexOrdinaryGerm.pullback ordinary (ordinary.analyticAt _)
    (passiveOrdinaryProjection_point b r)
  C.freeDomain = P.core.freeDomain ∧
  C.ordinaryDomain = ordinary ⁻¹' P.core.ordinaryDomain ∧
  (∀ x, x ∈ C.realDomain ↔ input x ∈ P.core.realDomain) ∧
  C.central = pull P.core.central ∧
  (∀ sign α, C.raw sign α = pull (P.core.raw sign α)) ∧
  (∀ sign j l, C.background sign j l = pull (P.core.background sign j l)) ∧
  (∀ sign j l, C.logarithm sign j l = pull (P.core.logarithm sign j l)) ∧
  (∀ l sign α, (C.backgroundAtlas l).raw sign α =
    pull ((P.core.backgroundAtlas l).raw sign α)) ∧
  (∀ l, (C.backgroundAtlas l).central = pull (P.core.backgroundAtlas l).central) ∧
  (∀ sign ν, (C.tree.array sign).coeff ν = germ ((P.core.tree.array sign).coeff ν)) ∧
  (∀ l sign ν, ((C.backgroundAtlas l).tree.array sign).coeff ν =
    germ (((P.core.backgroundAtlas l).tree.array sign).coeff ν)) ∧
  (∀ l sign ν,
    (∀ z, z ∈ ((C.backgroundAtlas l).coefficient sign ν).domain ↔
      (fun j => complexInput (Fin.append z 0) (Fin.castAdd k j)) ∈
        ((P.core.backgroundAtlas l).coefficient sign ν).domain) ∧
    ∀ z, ((C.backgroundAtlas l).coefficient sign ν).value z =
      ((P.core.backgroundAtlas l).coefficient sign ν).value
        (fun j => complexInput (Fin.append z 0) (Fin.castAdd k j))) ∧
  (∀ x ∈ C.realDomain, C.realLift x = P.core.realLift (input x)) ∧
  (∀ x ∈ C.realDomain, C.realFunction x = P.core.realFunction (input x)) ∧
  (∀ x ∈ C.realDomain, C.realScaleFunction x = P.core.realScaleFunction (input x)) ∧
  C.PrimitiveLift = P.core.PrimitiveLift ∧
  (∀ t, HEq (C.primitiveLift t) (P.core.primitiveLift t)) ∧
  (∀ sign j α, C.tree.children sign j α = P.core.tree.children sign j α) ∧
  (∀ l sign j α, (C.backgroundAtlas l).tree.children sign j α =
    (P.core.backgroundAtlas l).tree.children sign j α) ∧
  (∃ cutoff : C.Cutoff ≃ P.core.Cutoff, ∀ c, C.cutoff c = pull (P.core.cutoff (cutoff c)))

end Hilbert16.OrdinaryPacketPackages
