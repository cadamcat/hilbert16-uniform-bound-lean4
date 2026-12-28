import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
/-! # Old equation germs at an anchored comparison overlap -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem realInput_eq_of_testJets {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (U : PacketTest F n b R') {order : ℕ} {z : ℂ}
    (jets : TestsJetEquivalent order T U z) :
    packetRealSourcePath T z.re = packetRealSourcePath U z.re := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · have value := jets.2.2 0 (Nat.zero_le order) l
    simpa only [packetRealSourcePath, Fin.append_left] using
      Complex.ofReal_injective (by simpa [realJet] using value :
        (T.ordinary.real_reference z.re l : ℂ) = (U.ordinary.real_reference z.re l : ℂ))
  · simp only [packetRealSourcePath, Fin.append_right, jets.1]

/-- Old trials at the same independent target and with the identifying real jets read
one old equation germ. Their primitive determinations are obtained from the two actual
real reference inputs; the numerical conditions are those of the old datum's
coherence. Source: `04-calculus.tex:223–241,663–694,839–869,927–939`. -/
theorem zeroPrefix_germ_on_anchored_overlap (D : PacketData C)
    (R R' : PacketRequest m n k b) {ι ι' : Type}
    (A : ControlledPacketTests F b (D.plan R).working ι)
    (A' : ControlledPacketTests F b (D.plan R').working ι')
    (E : ∀ i, PacketEvaluation C (A.test i)) (E' : ∀ i, PacketEvaluation C (A'.test i))
    (covers : A.Covers (D.plan R).comparisons) (covers' : A'.Covers (D.plan R').comparisons) :
    ∃ H H' : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
      ∀ i i' sign (band : Fin m) (z : ℂ),
        D.coherenceOrder ≤ (D.plan R).working.jetOrder →
        D.coherenceOrder ≤ (D.plan R').working.jetOrder →
        ((z.re : ℂ) ∈ (A.test i).ordinary.domain) → ((z.re : ℂ) ∈ (A'.test i').ordinary.domain) →
        TestsJetEquivalent D.coherenceOrder (A.test i) (A'.test i') z →
        C.primitiveLift ((E i).lift sign band) =
          C.primitiveLift (C.realLift (packetRealSourcePath (A.test i) z.re)) →
        C.primitiveLift ((E' i').lift sign band) =
          C.primitiveLift (C.realLift (packetRealSourcePath (A'.test i') z.re)) →
        z ∈ (E i).domain sign ⟨band.castSucc, 0⟩ →
        z ∈ (E' i').domain sign ⟨band.castSucc, 0⟩ →
        H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
        ∀ (r : RepresentativeAt (C.raw sign ⟨band.castSucc, 0⟩) ((E i).lift sign band) ((A.test i).input z))
          (r' : RepresentativeAt (C.raw sign ⟨band.castSucc, 0⟩) ((E' i').lift sign band) ((A'.test i').input z)),
          (C.raw sign ⟨band.castSucc, 0⟩).value r.representative =ᶠ[𝓝 ((A.test i).input z)]
            (C.raw sign ⟨band.castSucc, 0⟩).value r'.representative := by
  obtain ⟨H, H', names, names', coherent⟩ :=
    D.coherence.identifies R R' ι ι' A A' E E' covers covers'
  refine ⟨H, H', names, names', ?_⟩
  intro i i' sign band z order order' real real' jets anchored anchored' inside inside' ready ready' r r'
  let atom : PacketAtom C := .raw sign ⟨band.castSucc, 0⟩
  have onLeft : (atom.evaluation (E i)).lift = (E i).lift sign band :=
    (E i).raw_lift sign band 0
  have onRight : (atom.evaluation (E' i')).lift = (E' i').lift sign band :=
    (E' i').raw_lift sign band 0
  have primitive : C.primitiveLift ((atom.evaluation (E i)).lift) =
      C.primitiveLift ((atom.evaluation (E' i')).lift) := by
    rw [onLeft, onRight, anchored, anchored', realInput_eq_of_testJets _ _ jets]
  let left : RepresentativeAt atom.function ((atom.evaluation (E i)).lift) ((A.test i).input z) :=
    ⟨r.representative, r.contains, r.same_lift.trans onLeft.symm⟩
  let right : RepresentativeAt atom.function ((atom.evaluation (E' i')).lift) ((A'.test i').input z) :=
    ⟨r'.representative, r'.contains, r'.same_lift.trans onRight.symm⟩
  exact coherent i i' z atom order order' real real' jets primitive inside inside' ready ready' left right

#print axioms zeroPrefix_germ_on_anchored_overlap

end Hilbert16.CleanRoom
