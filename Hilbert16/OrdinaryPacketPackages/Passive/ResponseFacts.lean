import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Differentiated
import Hilbert16.OrdinaryPacketPackages.Passive.Push
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
/-!
# Planned responses of the passive extension: data

A new controlled family `A` of a working request is pushed to an old family,
whose old planned response `O` is lifted member by member: the lifted member
keeps `O`'s path, geometry and evaluations and takes the MIXED ordinary test,
with `A`'s value function on the common domain of both ordinary tests, from
the later start, with the later working anchor. Bounds never mention the
ordinary test beyond its domain, and the inputs of the lifted member are
those of `A`, as the response requires.
Source: 03-separation.tex:78–105; 04-calculus.tex:46–77,93–96,108–122,
1089–1144.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}

/-- The sum of two vanishing moduli. -/
def passiveSumModulus (V V' : VanishingModulus) : VanishingModulus where
  value u := V.value u + V'.value u
  nonnegative u := add_nonneg (V.nonnegative u) (V'.nonnegative u)
  tends_zero := (add_zero (0 : ℝ)) ▸ V.tends_zero.add V'.tends_zero

/-- The mixed ordinary test: the value function of an extended ordinary test on
the common domain with an old ordinary test, from the later start, with the
smaller half width. -/
def passiveMixedOrdinary {b : Space n} {r : Space q} {N : ℕ}
    (A : OrdinaryTest (n + q) (Fin.append b r) N) (O : OrdinaryTest n b N) :
    OrdinaryTest (n + q) (Fin.append b r) N where
  domain := A.domain ∩ O.domain
  domain_open := A.domain_open.inter O.domain_open
  value := A.value
  holomorphic := A.holomorphic.mono Set.inter_subset_left
  real_symmetric z hz hz' := A.real_symmetric z hz.1 hz'.1
  start := max A.start O.start
  halfWidth := min A.halfWidth O.halfWidth
  halfWidth_positive := lt_min A.halfWidth_positive O.halfWidth_positive
  forward_domain z h1 h2 :=
    ⟨A.forward_domain z ((le_max_left _ _).trans_lt h1) (h2.trans_le (min_le_left _ _)),
      O.forward_domain z ((le_max_right _ _).trans_lt h1) (h2.trans_le (min_le_right _ _))⟩
  real_reference := A.real_reference
  real_agreement u hu := A.real_agreement u hu.1
  return_to_germ := A.return_to_germ
  slow_jets := A.slow_jets

/-- Facts of a lifted planned response: the old response's rooms lie in the
common ordinary domain and `A` maps them into the working room; the later
start and anchor keep the backstep; `A`'s values project to the old response's
values (`O.same_inputs`); passive-free words of the new request are old words
of the old working request (the push of the new request refines it); the
lifted old cutoff jets are the seed's cutoff jets (lifted words:
`O.cutoff_overlap`; passive words: both are `0`, the seed evaluating a
function pulled back along the projection).
Source: 03-separation.tex:78–105; 04-calculus.tex:46–77,93–96,108–122,
1089–1144. -/
structure PassiveResponseFacts {b : Space n} {r : Space q} {P : RealPacketField Tag F n b}
    {W : PacketRequest m n k b} {R : PacketRequest m (n + q) k (Fin.append b r)}
    (_hW : (passivePushRequest r R).Refines W) {ι : Type}
    (A : ControlledPacketTests F (Fin.append b r) (passiveWorkingRequest r R W) ι)
    (E : ∀ i, PacketFlagEvaluation (passiveCore P q r) (A.test i))
    (O : FlagPacketResponse (passivePushControlled A) (fun i => passivePushFlagEvaluation (E i))) :
    Prop where
  range : ∀ i sign j z, z ∈ ((O.family.test i).geometry.room sign j).domain →
    z ∈ (A.test i).ordinary.domain ∩ (O.family.test i).ordinary.domain ∧
      (A.test i).ordinary.value z ∈ (passiveWorkingRequest r R W).ordinary.larger
  start_le : ∀ i, max (A.test i).ordinary.start (O.family.test i).ordinary.start ≤
    max (A.test i).workingAnchor (O.family.test i).workingAnchor - W.backstep
  value_eq : ∀ i z, passiveOrdinaryProjection (𝕜 := ℂ) n q ((A.test i).ordinary.value z) =
    (O.family.test i).ordinary.value z
  words_le : ∀ v, passiveLiftWord n q k v ∈ R.derivatives → v ∈ W.derivatives
  cutoff_overlap : ∀ i c word z, z ∈ (O.evaluation i).cutoffDomain c →
    z ∈ (E i).cutoffDomain c →
      passiveLiftedJet n q k ((O.evaluation i).cutoff c).jet word z = ((E i).cutoff c).jet word z

end Hilbert16.OrdinaryPacketPackages
