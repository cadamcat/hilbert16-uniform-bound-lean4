import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.CleanRoom.SectionRequests
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.SectionFormulas
import Hilbert16.CleanRoom.Tools.JointLawLaterDomainSlack
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
/-! # Coherence on the zero section

A plan of the section core gives an old plan of the thickened request: its working request is the
thickening of the working request in the room of the thickened request, with the same comparisons
and truncations. A family of the working request is a family of the pulled-back old working request
and pushes to the old one; its evaluations push with the old cutoffs read on the empty domain, and
its jet equivalences push. A pulled atom of the section has the germ of the old atom at the section
of the input, composed with the section; the visible cutoff has one value for every representative.
Thickening is injective, so the coherence of one old plan at two thickened requests gives the
coherence of every plan of the section core at the two requests.
Source: `04-calculus.tex:95–109,223–241,663–694,927–939,1089–1105`. -/

noncomputable section

namespace Hilbert16.CleanRoom.SectionLaw

open Set Filter Hilbert16.Blueprint Hilbert16.OrdinaryProducers
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-! ### Thickening is injective -/

/-! ### Old plans of thickened requests -/

variable {K : PacketCore Tag F (n + 1) 0}

/-! ### Families and evaluations -/

section Push

variable {Q : PacketRequest m n k (0 : Space n)} {O : OrdinaryRoom n 0}

end Push

/-! ### Germs and jets -/

/-! ### Coherence of a pair of plans -/

/-- The coherence of a core at two planned requests. -/
def PairCoherent {b : Space n} (C : PacketCore Tag F n b) (order : ℕ) {R R' : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (P' : PlannedPacketRequest C R') : Prop :=
  ∀ (ι ι' : Type) (A : ControlledPacketTests F b P.working ι) (A' : ControlledPacketTests F b P'.working ι')
    (E : ∀ i, PacketEvaluation C (A.test i)) (E' : ∀ i, PacketEvaluation C (A'.test i)),
    A.Covers P.comparisons → A'.Covers P'.comparisons →
    ∃ H H' : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i i' z (a : PacketAtom C),
      order ≤ P.working.jetOrder → order ≤ P'.working.jetOrder →
      ((z.re : ℂ) ∈ (A.test i).ordinary.domain) → ((z.re : ℂ) ∈ (A'.test i').ordinary.domain) →
      TestsJetEquivalent order (A.test i) (A'.test i') z →
      C.primitiveLift ((a.evaluation (E i)).lift) = C.primitiveLift ((a.evaluation (E' i')).lift) →
      z ∈ a.domain (E i) → z ∈ a.domain (E' i') →
      H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
      ∀ (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input z))
        (r' : RepresentativeAt a.function ((a.evaluation (E' i')).lift) ((A'.test i').input z)),
        a.function.value r.representative =ᶠ[𝓝 ((A.test i).input z)] a.function.value r'.representative

/-- The flag coherence of a core at two planned requests. -/
def PairFlagCoherent {b : Space n} (C : PacketCore Tag F n b) (order : ℕ) {R R' : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (P' : PlannedPacketRequest C R') : Prop :=
  ∀ (ι ι' : Type) (A : ControlledPacketTests F b P.working ι) (A' : ControlledPacketTests F b P'.working ι')
    (E : ∀ i, PacketFlagAtomEvaluation C (A.test i)) (E' : ∀ i, PacketFlagAtomEvaluation C (A'.test i)),
    A.Covers P.comparisons → A'.Covers P'.comparisons →
    ∃ H H' : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i i' z (a : PacketFlagAtom C),
      order ≤ P.working.jetOrder → order ≤ P'.working.jetOrder →
      ((z.re : ℂ) ∈ (A.test i).ordinary.domain) → ((z.re : ℂ) ∈ (A'.test i').ordinary.domain) →
      TestsJetEquivalent order (A.test i) (A'.test i') z →
      C.primitiveLift ((a.evaluation (E i)).lift) = C.primitiveLift ((a.evaluation (E' i')).lift) →
      z ∈ a.domain (E i) → z ∈ a.domain (E' i') →
      H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
      ∀ (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input z))
        (r' : RepresentativeAt a.function ((a.evaluation (E' i')).lift) ((A'.test i').input z)),
        a.function.value r.representative =ᶠ[𝓝 ((A.test i).input z)] a.function.value r'.representative

theorem pairCoherent_of_eq {b : Space n} {C : PacketCore Tag F n b} {order : ℕ}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} (h : PacketCoherence C order plan)
    {X X' : PacketRequest m n k b} {P : PlannedPacketRequest C X} {P' : PlannedPacketRequest C X'}
    (e : plan X = P) (e' : plan X' = P') : PairCoherent C order P P' ∧ PairFlagCoherent C order P P' := by
  subst e
  subst e'
  exact ⟨h.identifies X X', h.identifies_flag X X'⟩

/-! ### Coherence -/

end Hilbert16.CleanRoom.SectionLaw
