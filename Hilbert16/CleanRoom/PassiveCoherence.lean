import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.SectionCoherence
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.EliminationCharts.PacketPerturbationRegimes
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.RecordedCalculation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine
import Hilbert16.CleanRoom.BackgroundNeighborhood
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ProjectedRoom
import Hilbert16.OrdinaryPacketPackages.Pending.ProfiledOrdinaryFamily
import Hilbert16.CleanRoom.PassivePull
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.OrdinaryPacketPackages.Pending.ProfiledRoomGrowth
/-! # Coherence of a passive extension

A request of the extended core projects to an old request with the same controls, the passive-free
words and the image of its ordinary room. A test of the request projects to a test of the old
request, and an evaluation of the extended core along it is an evaluation of the old core along the
projected test, reading the lifted words. A plan of the extended core gives a plan of the old core
at the projected working request, with the same truncations and no comparisons. Two projected
tests with equivalent jets have equivalent jets, so the old coherence identifies the germs of every
old atom at the projected inputs, and the germs of the pulled atoms agree. The old plans are indexed
by the projected working requests themselves, so the projection need not be injective.
Source: `03-separation.tex:101–103`; `04-calculus.tex:46–77,90–109,223–232,1089–1144`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PassiveLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n} {r : Space q}

/-! ### Projected requests and tests -/

/-- The push of a request of the extended germ with the image of its ordinary room. -/
def projectRequest (r : Space q) (Q : PacketRequest m (n + q) k (Fin.append b r)) : PacketRequest m n k b :=
  (passivePushRequest r Q).withRoom (passiveProjectedRoom r Q.ordinary)

/-! ### Projected evaluations -/

section Evaluations

variable {P : RealPacketField Tag F n b} {Q : PacketRequest m (n + q) k (Fin.append b r)}
  {T : PacketTest F (n + q) (Fin.append b r) Q}

end Evaluations

/-! ### Germs and jets -/

/-! ### Old plans -/

/-! ### Coherence of pairs -/

/-- The coherence of a core on families of two working requests with given comparisons. -/
def PairCoherentAt {b : Space n} (C : PacketCore Tag F n b) (order : ℕ) (W : PacketRequest m n k b)
    (c : List (RateExpression m)) (W' : PacketRequest m n k b) (c' : List (RateExpression m)) : Prop :=
  ∀ (ι ι' : Type) (A : ControlledPacketTests F b W ι) (A' : ControlledPacketTests F b W' ι')
    (E : ∀ i, PacketEvaluation C (A.test i)) (E' : ∀ i, PacketEvaluation C (A'.test i)),
    A.Covers c → A'.Covers c' →
    ∃ H H' : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i i' z (a : PacketAtom C),
      order ≤ W.jetOrder → order ≤ W'.jetOrder →
      ((z.re : ℂ) ∈ (A.test i).ordinary.domain) → ((z.re : ℂ) ∈ (A'.test i').ordinary.domain) →
      TestsJetEquivalent order (A.test i) (A'.test i') z →
      C.primitiveLift ((a.evaluation (E i)).lift) = C.primitiveLift ((a.evaluation (E' i')).lift) →
      z ∈ a.domain (E i) → z ∈ a.domain (E' i') →
      H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
      ∀ (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input z))
        (r' : RepresentativeAt a.function ((a.evaluation (E' i')).lift) ((A'.test i').input z)),
        a.function.value r.representative =ᶠ[𝓝 ((A.test i).input z)] a.function.value r'.representative

/-- The flag coherence of a core on families of two working requests with given comparisons. -/
def PairFlagCoherentAt {b : Space n} (C : PacketCore Tag F n b) (order : ℕ) (W : PacketRequest m n k b)
    (c : List (RateExpression m)) (W' : PacketRequest m n k b) (c' : List (RateExpression m)) : Prop :=
  ∀ (ι ι' : Type) (A : ControlledPacketTests F b W ι) (A' : ControlledPacketTests F b W' ι')
    (E : ∀ i, PacketFlagAtomEvaluation C (A.test i)) (E' : ∀ i, PacketFlagAtomEvaluation C (A'.test i)),
    A.Covers c → A'.Covers c' →
    ∃ H H' : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i i' z (a : PacketFlagAtom C),
      order ≤ W.jetOrder → order ≤ W'.jetOrder →
      ((z.re : ℂ) ∈ (A.test i).ordinary.domain) → ((z.re : ℂ) ∈ (A'.test i').ordinary.domain) →
      TestsJetEquivalent order (A.test i) (A'.test i') z →
      C.primitiveLift ((a.evaluation (E i)).lift) = C.primitiveLift ((a.evaluation (E' i')).lift) →
      z ∈ a.domain (E i) → z ∈ a.domain (E' i') →
      H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
      ∀ (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input z))
        (r' : RepresentativeAt a.function ((a.evaluation (E' i')).lift) ((A'.test i').input z)),
        a.function.value r.representative =ᶠ[𝓝 ((A.test i).input z)] a.function.value r'.representative

section Pairs

variable {b : Space n} {C : PacketCore Tag F n b} {order : ℕ} {X Y Y' : PacketRequest m n k b}

theorem pairCoherent_iff {P : PlannedPacketRequest C X} {P' : PlannedPacketRequest C Y} :
    SectionLaw.PairCoherent C order P P' ↔ PairCoherentAt C order P.working P.comparisons P'.working P'.comparisons :=
  Iff.rfl

theorem pairFlagCoherent_iff {P : PlannedPacketRequest C X} {P' : PlannedPacketRequest C Y} :
    SectionLaw.PairFlagCoherent C order P P' ↔
      PairFlagCoherentAt C order P.working P.comparisons P'.working P'.comparisons :=
  Iff.rfl

/-- The coherence of a pair of plans reads only the second working request and its comparisons. -/
theorem pairCoherent_congr {P : PlannedPacketRequest C X} {P₁ : PlannedPacketRequest C Y}
    {P₂ : PlannedPacketRequest C Y'} (hw : P₁.working = P₂.working) (hc : P₁.comparisons = P₂.comparisons)
    (h : SectionLaw.PairCoherent C order P P₁ ∧ SectionLaw.PairFlagCoherent C order P P₁) :
    SectionLaw.PairCoherent C order P P₂ ∧ SectionLaw.PairFlagCoherent C order P P₂ := by
  rw [pairCoherent_iff, pairFlagCoherent_iff] at h ⊢
  rw [← hw, ← hc]
  exact h

end Pairs

section Passive

variable {P : RealPacketField Tag F n b} {order : ℕ} {R R' : PacketRequest m (n + q) k (Fin.append b r)}
  {Pl : PlannedPacketRequest (passiveCore P q r) R} {Pl' : PlannedPacketRequest (passiveCore P q r) R'}

end Passive

/-! ### Coherence -/

end Hilbert16.CleanRoom.PassiveLaw
